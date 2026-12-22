module

public import PaperLib.NumberTheory.Transcendental.PeriodicSum.FourierLog
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Lagrange

/-!
# Partial-Fraction Reduction and the Adhikari–Saradha–Shorey–Tijdeman Theorem

Reduced rational denominators, Lagrange partial-fraction decomposition, Tijdeman's shift reduction
to ordered periodic harmonic sums, and the Adhikari–Saradha–Shorey–Tijdeman (2001) transcendence
dichotomy for convergent rational series $\sum_{n=0}^{\infty} P(n)/Q(n)$.

## Main declarations

- `PaperLib.NumberTheory.IsReducedRationalDenom`,
  `PaperLib.NumberTheory.isReducedRationalDenom_iff_exists_prod`,
  `PaperLib.NumberTheory.IsReducedRationalDenom.exists_scaled_prod`: reduced denominators and
  scaled integer factorizations.
- `PaperLib.NumberTheory.lagrangePartialFractionCoeff`,
  `PaperLib.NumberTheory.eq_sum_C_lagrangePartialFractionCoeff_mul_prod`,
  `PaperLib.NumberTheory.eval_div_prod_eq_sum_lagrangePartialFractionCoeff`,
  `PaperLib.NumberTheory.sum_lagrangePartialFractionCoeff_eq_zero`,
  `PaperLib.NumberTheory.summable_eval_div_prod_iff`,
  `PaperLib.NumberTheory.exists_tendsto_sum_range_eval_div_prod_iff`,
  `PaperLib.NumberTheory.exists_tendsto_sum_Icc_eval_div_prod_iff`,
  `PaperLib.NumberTheory.isCoprime_prod_iff_forall_lagrangePartialFractionCoeff_ne_zero`,
  `PaperLib.NumberTheory.adjoin_range_lagrangePartialFractionCoeff_eq`: Lagrange partial fractions,
  zero-sum/convergence criteria, coprimality, and generated-field equality.
- `PaperLib.NumberTheory.tijdemanPeriodicFun`, `PaperLib.NumberTheory.tijdemanShift`,
  `PaperLib.NumberTheory.tsum_eval_div_prod_eq_tijdemanShift_add_periodicHarmonicSum`: Tijdeman
  shift reduction $T = A + S(q, f)$.
- `PaperLib.NumberTheory.eq_zero_or_transcendental_tsum_div_of_isReducedRationalDenom`,
  `PaperLib.NumberTheory.exists_tijdeman_decomp_tsum_div_of_squarefree_splits`: the
  Adhikari–Saradha–Shorey–Tijdeman (2001) transcendence dichotomy.

## References

* Pingzhi Yuan, Juan Li, *On the transcendence of some infinite sums*, arXiv:0909.2387 (2009)
  (source licensed under CC BY 3.0).
-/

public section

open Filter Polynomial
open scoped Topology

namespace PaperLib.NumberTheory

/-! ### Reduced Rational Denominators -/

/-- A rational polynomial $Q \in \mathbb{Q}[X]$ is a *reduced rational denominator* if it is
nonzero, squarefree, splits over $\mathbb{Q}$, and has all roots in $[-1, 0)$. -/
def IsReducedRationalDenom (Q : ℚ[X]) : Prop :=
  Q ≠ 0 ∧ Squarefree Q ∧ Q.Splits ∧ ∀ r : ℚ, Q.IsRoot r → -1 ≤ r ∧ r < 0

/-- Characterization of `IsReducedRationalDenom`. -/
@[grind =]
theorem isReducedRationalDenom_iff (Q : ℚ[X]) :
    IsReducedRationalDenom Q ↔
      Q ≠ 0 ∧ Squarefree Q ∧ Q.Splits ∧ ∀ r : ℚ, Q.IsRoot r → -1 ≤ r ∧ r < 0 :=
  Iff.rfl

/-- A reduced rational denominator is nonzero. -/
theorem IsReducedRationalDenom.ne_zero {Q : ℚ[X]} (hQ : IsReducedRationalDenom Q) : Q ≠ 0 := hQ.1

/-- A reduced rational denominator is squarefree. -/
theorem IsReducedRationalDenom.squarefree {Q : ℚ[X]} (hQ : IsReducedRationalDenom Q) :
    Squarefree Q := hQ.2.1

/-- A reduced rational denominator splits over `ℚ`. -/
theorem IsReducedRationalDenom.splits {Q : ℚ[X]} (hQ : IsReducedRationalDenom Q) :
    Q.Splits := hQ.2.2.1

/-- Every root of a reduced rational denominator lies in `[-1, 0)`. -/
theorem IsReducedRationalDenom.root_mem_Ico {Q : ℚ[X]} (hQ : IsReducedRationalDenom Q)
    {r : ℚ} (hr : Q.IsRoot r) : -1 ≤ r ∧ r < 0 := hQ.2.2.2 r hr

/-- A reduced rational denominator has no nonnegative integer roots. -/
theorem IsReducedRationalDenom.eval_nat_ne_zero {Q : ℚ[X]} (hQ : IsReducedRationalDenom Q)
    (n : ℕ) : Q.eval (n : ℚ) ≠ 0 := by
  intro h0
  exact not_lt_of_ge (Nat.cast_nonneg n) (hQ.root_mem_Ico h0).2

/-- Any nonzero squarefree splitting polynomial over `ℚ` factors as a nonzero constant times a
product of distinct linear factors `X - C (ρ i)`. -/
theorem exists_prod_of_squarefree_of_splits {Q : ℚ[X]} (hQ0 : Q ≠ 0)
    (hQsq : Squarefree Q) (hQsp : Q.Splits) :
    ∃ (c : ℚ) (ρ : Fin Q.natDegree → ℚ),
      c ≠ 0 ∧ Function.Injective ρ ∧ (∀ i, Q.IsRoot (ρ i)) ∧
        Q = Polynomial.C c *
          ∏ i : Fin Q.natDegree, (Polynomial.X - Polynomial.C (ρ i)) := by
  classical
  have hsep : Q.Separable := PerfectField.separable_iff_squarefree.mpr hQsq
  have hnodup : Q.roots.Nodup := (Polynomial.nodup_roots_iff_of_splits hQ0 hQsp).mpr hsep
  have hcard : Q.roots.toFinset.card = Q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hQsp.natDegree_eq_card_roots]
  let e : Fin Q.natDegree ≃ Q.roots.toFinset :=
    (Q.roots.toFinset.equivFinOfCardEq hcard).symm
  let ρ : Fin Q.natDegree → ℚ := fun i ↦ (e i).val
  refine ⟨Q.leadingCoeff, ρ, Polynomial.leadingCoeff_ne_zero.mpr hQ0,
    fun i j hij ↦ e.injective (Subtype.ext hij),
    fun i ↦ (Polynomial.mem_roots hQ0).mp (Multiset.mem_toFinset.mp (e i).property), ?_⟩
  conv_lhs => rw [hQsp.eq_prod_roots]
  congr 1
  have hfinset :
      ∏ i : Fin Q.natDegree, (Polynomial.X - Polynomial.C (ρ i)) =
        ∏ r ∈ Q.roots.toFinset, (Polynomial.X - Polynomial.C r) :=
    (Fintype.prod_equiv e _ (fun x ↦ Polynomial.X - Polynomial.C x.val) fun _ ↦ rfl).trans
      (Finset.prod_coe_sort Q.roots.toFinset (fun r ↦ Polynomial.X - Polynomial.C r))
  rw [hfinset, Finset.prod_eq_multiset_prod]
  simp [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]

/-- Clearing denominators from the rational roots of a nonzero squarefree splitting polynomial
over `ℚ` expresses it as `C (c / q ^ m) * ∏ i, (C q * X + C (s i))` with `q > 0` and injective
`s : Fin m → ℤ`. -/
theorem exists_scaled_prod_int_of_squarefree_of_splits {Q : ℚ[X]} (hQ0 : Q ≠ 0)
    (hQsq : Squarefree Q) (hQsp : Q.Splits) :
    ∃ (c : ℚ) (q : ℕ) (s : Fin Q.natDegree → ℤ),
      c ≠ 0 ∧ 0 < q ∧ Function.Injective s ∧
        (∀ i, Q.IsRoot (-(s i : ℚ) / (q : ℚ))) ∧
        Q = Polynomial.C (c / (q : ℚ) ^ Q.natDegree) *
          ∏ i : Fin Q.natDegree,
            (Polynomial.C (q : ℚ) * Polynomial.X + Polynomial.C (s i : ℚ)) := by
  obtain ⟨c, ρ, hc, hρ_inj, hρ_root, hQ_eq⟩ :=
    exists_prod_of_squarefree_of_splits hQ0 hQsq hQsp
  let q : ℕ := ∏ i : Fin Q.natDegree, (ρ i).den
  have hq : 0 < q := Finset.prod_pos fun i _ ↦ (ρ i).pos
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let s : Fin Q.natDegree → ℤ := fun i ↦ -(ρ i).num * ((q / (ρ i).den : ℕ) : ℤ)
  have hs_eq : ∀ i, (s i : ℚ) = -(ρ i * (q : ℚ)) := fun i ↦ by
    have hdvd : (ρ i).den ∣ q :=
      Finset.dvd_prod_of_mem (fun j ↦ (ρ j).den) (Finset.mem_univ i)
    have hq_split : (q : ℚ) = ((ρ i).den : ℚ) * ((q / (ρ i).den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hnum : ((ρ i).num : ℚ) = ρ i * ((ρ i).den : ℚ) := (Rat.mul_den_eq_num (ρ i)).symm
    simp only [s, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    rw [hq_split, hnum]; ring
  have hρ_eq : ∀ i, ρ i = -(s i : ℚ) / (q : ℚ) := fun i ↦ by rw [hs_eq i]; field_simp [hqQ]
  refine ⟨c, q, s, hc, hq, fun i j hij ↦ hρ_inj (by rw [hρ_eq i, hρ_eq j, hij]),
    fun i ↦ (hρ_eq i) ▸ hρ_root i, ?_⟩
  conv_lhs => rw [hQ_eq]
  have hfactor : ∀ i : Fin Q.natDegree,
      Polynomial.X - Polynomial.C (ρ i) =
        Polynomial.C (q : ℚ)⁻¹ *
          (Polynomial.C (q : ℚ) * Polynomial.X + Polynomial.C (s i : ℚ)) := fun i ↦ by
    rw [hρ_eq i, mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hqQ, C_1, one_mul, ← C_mul,
      neg_div, map_neg, sub_neg_eq_add]
    congr 2; ring
  have hprod_eq :
      ∏ i : Fin Q.natDegree, (Polynomial.X - Polynomial.C (ρ i)) =
        Polynomial.C ((q : ℚ) ^ Q.natDegree)⁻¹ * ∏ i : Fin Q.natDegree,
          (Polynomial.C (q : ℚ) * Polynomial.X + Polynomial.C (s i : ℚ)) := by
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← inv_pow, ← map_pow]
  rw [hprod_eq, ← mul_assoc, ← C_mul, div_eq_mul_inv]

/-- Equivalence between `IsReducedRationalDenom Q` and explicit factorization into distinct linear
factors with roots in `[-1, 0)`. -/
theorem isReducedRationalDenom_iff_exists_prod (Q : ℚ[X]) :
    IsReducedRationalDenom Q ↔
      ∃ (c : ℚ) (ρ : Fin Q.natDegree → ℚ),
        c ≠ 0 ∧ Function.Injective ρ ∧ (∀ i, -1 ≤ ρ i ∧ ρ i < 0) ∧
          Q = Polynomial.C c *
            ∏ i : Fin Q.natDegree, (Polynomial.X - Polynomial.C (ρ i)) := by
  constructor
  · intro hQ
    obtain ⟨c, ρ, hc, hρ_inj, hρ_root, hQ_eq⟩ :=
      exists_prod_of_squarefree_of_splits hQ.ne_zero hQ.squarefree hQ.splits
    exact ⟨c, ρ, hc, hρ_inj, fun i ↦ hQ.root_mem_Ico (hρ_root i), hQ_eq⟩
  · rintro ⟨c, ρ, hc, hρ_inj, hρ_Ico, hQ_eq⟩
    have hQ0 : Q ≠ 0 := by
      rw [hQ_eq]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (ρ i))
    have hQsp : Q.Splits := by
      rw [hQ_eq]
      exact (Polynomial.Splits.C c).mul (Polynomial.Splits.prod fun i _ ↦ Splits.X_sub_C (ρ i))
    have hroots : Q.roots = Finset.univ.val.map ρ := by
      conv_lhs => rw [hQ_eq]
      rw [Polynomial.roots_C_mul _ hc, Finset.prod_eq_multiset_prod,
        show (Finset.univ.val.map fun i ↦ Polynomial.X - Polynomial.C (ρ i)) =
          (Finset.univ.val.map ρ).map fun r ↦ Polynomial.X - Polynomial.C r by
            rw [Multiset.map_map]; rfl,
        Polynomial.roots_multiset_prod_X_sub_C]
    have hQsq : Squarefree Q := PerfectField.separable_iff_squarefree.mp
      ((Polynomial.nodup_roots_iff_of_splits hQ0 hQsp).mp
        (by rw [hroots]; exact Finset.univ.nodup.map_on fun i _ j _ hij ↦ hρ_inj hij))
    refine ⟨hQ0, hQsq, hQsp, fun r hr ↦ ?_⟩
    rcases Multiset.mem_map.mp (by rwa [← hroots, Polynomial.mem_roots hQ0]) with ⟨i, _, rfl⟩
    exact hρ_Ico i

/-- Clearing denominators for a reduced rational denominator `Q` writes
`Q = C (c / q ^ m) * ∏ i, (C q * X + C (s i))` with `c ≠ 0`, `q > 0`, and pairwise distinct
integers `s i ∈ {1, ..., q}`. -/
theorem IsReducedRationalDenom.exists_scaled_prod {Q : ℚ[X]}
    (hQ : IsReducedRationalDenom Q) :
    ∃ (c : ℚ) (q : ℕ) (s : Fin Q.natDegree → ℕ),
      c ≠ 0 ∧ 0 < q ∧ Function.Injective s ∧ (∀ i, 1 ≤ s i ∧ s i ≤ q) ∧
        Q = Polynomial.C (c / (q : ℚ) ^ Q.natDegree) *
          ∏ i : Fin Q.natDegree,
            (Polynomial.C (q : ℚ) * Polynomial.X + Polynomial.C (s i : ℚ)) := by
  obtain ⟨c, q, sZ, hc, hq, hsZ_inj, hsZ_root, hQ_eq⟩ :=
    exists_scaled_prod_int_of_squarefree_of_splits hQ.ne_zero hQ.squarefree hQ.splits
  have hsZ_range : ∀ i, 1 ≤ sZ i ∧ sZ i ≤ (q : ℤ) := fun i ↦ by
    have hIco := hQ.root_mem_Ico (hsZ_root i)
    have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
    have hs_pos : (0 : ℚ) < (sZ i : ℚ) := (div_pos_iff_of_pos_right hqQ).mp
      (by have := hIco.2; rw [neg_div, neg_lt_zero] at this; exact this)
    have hs_le : (sZ i : ℚ) ≤ (q : ℚ) := (div_le_one hqQ).mp
      (by have := hIco.1; rw [neg_div, neg_le] at this; linarith)
    exact ⟨by exact_mod_cast hs_pos, by exact_mod_cast hs_le⟩
  let s : Fin Q.natDegree → ℕ := fun i ↦ (sZ i).toNat
  have hs_cast : ∀ i, (s i : ℤ) = sZ i :=
    fun i ↦ Int.toNat_of_nonneg (by have := (hsZ_range i).1; omega)
  refine ⟨c, q, s, hc, hq, fun i j hij ↦ hsZ_inj (by rw [← hs_cast i, ← hs_cast j, hij]),
    fun i ↦ by have := hsZ_range i; rw [← hs_cast i] at this; omega, ?_⟩
  convert hQ_eq using 2
  exact Finset.prod_congr rfl fun i _ ↦ by simp only [← hs_cast i, Int.cast_natCast]

/-! ### Lagrange Partial-Fraction Decomposition -/

/-- The `i`-th Lagrange partial-fraction residue
$A_i = P(-s_i / q) / \prod_{j \neq i} (s_j - s_i)$ associated to a numerator polynomial `P`,
positive scale `q`, and nodes `s : Fin m → ℤ`. -/
noncomputable def lagrangePartialFractionCoeff {F : Type*} [Field F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (P : Polynomial F) (i : Fin m) : F :=
  P.eval (-(s i : F) / (q : F)) / ∏ j ∈ Finset.univ.erase i, ((s j : F) - (s i : F))

/-- Definitional unfolding of `lagrangePartialFractionCoeff`. -/
theorem lagrangePartialFractionCoeff_def {F : Type*} [Field F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (P : Polynomial F) (i : Fin m) :
    lagrangePartialFractionCoeff q s P i =
      P.eval (-(s i : F) / (q : F)) / ∏ j ∈ Finset.univ.erase i, ((s j : F) - (s i : F)) := by
  rfl

/-- The Lagrange partial-fraction coefficients of the zero polynomial vanish. -/
@[simp]
theorem lagrangePartialFractionCoeff_zero {F : Type*} [Field F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (i : Fin m) :
    lagrangePartialFractionCoeff q s (0 : Polynomial F) i = 0 := by
  simp [lagrangePartialFractionCoeff_def]

/-- Additivity of `lagrangePartialFractionCoeff` in the numerator polynomial. -/
@[simp]
theorem lagrangePartialFractionCoeff_add {F : Type*} [Field F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (P₁ P₂ : Polynomial F) (i : Fin m) :
    lagrangePartialFractionCoeff q s (P₁ + P₂) i =
      lagrangePartialFractionCoeff q s P₁ i + lagrangePartialFractionCoeff q s P₂ i := by
  simp [lagrangePartialFractionCoeff_def, add_div]

/-- Constant scalar homogeneity of `lagrangePartialFractionCoeff` in the numerator polynomial. -/
@[simp]
theorem lagrangePartialFractionCoeff_C_mul {F : Type*} [Field F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (c : F) (P : Polynomial F) (i : Fin m) :
    lagrangePartialFractionCoeff q s (Polynomial.C c * P) i =
      c * lagrangePartialFractionCoeff q s P i := by
  simp [lagrangePartialFractionCoeff_def, mul_div_assoc]

/-- Equivalence between `P.degree + 1 < (m : WithBot ℕ)` and
`P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)`. -/
theorem polynomial_degree_add_one_lt_iff {F : Type*} [Semiring F] (P : Polynomial F) (m : ℕ) :
    P.degree + 1 < (m : WithBot ℕ) ↔ P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  · rw [Polynomial.degree_eq_natDegree hP0]
    norm_cast
    exact ⟨fun h ↦ Or.inr ⟨by omega, by omega⟩, by
      rintro (rfl | ⟨_, _⟩)
      · exact absurd rfl hP0
      · omega⟩

private lemma prod_sub_int_ne_zero {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {s : Fin m → ℤ} (hs : Function.Injective s) (i : Fin m) :
    ∏ j ∈ Finset.univ.erase i, ((s j : F) - (s i : F)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  rw [sub_ne_zero]
  exact fun hcast ↦ (Finset.mem_erase.mp hj).1 (hs (Int.cast_injective hcast))

private lemma node_injective {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ} (hs : Function.Injective s) :
    Function.Injective (fun i : Fin m ↦ -(s i : F) / (q : F)) := by
  have hqF : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  intro i j hij
  have hneg : -(s i : F) = -(s j : F) := by
    simpa [div_mul_cancel₀ _ hqF] using congrArg (· * (q : F)) hij
  exact hs (Int.cast_injective (neg_inj.mp hneg))

private lemma natDegree_linear_int {F : Type*} [Field F] [CharZero F]
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (a : F)).natDegree = 1 :=
  Polynomial.natDegree_linear (Nat.cast_ne_zero.mpr hq.ne')

private lemma leadingCoeff_linear_int {F : Type*} [Field F] [CharZero F]
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (a : F)).leadingCoeff = (q : F) := by
  rw [Polynomial.leadingCoeff, natDegree_linear_int hq a, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C_of_ne_zero one_ne_zero, add_zero]

private lemma degree_prod_linear_erase_lt {F : Type*} [Field F] [CharZero F] {m : ℕ}
    {q : ℕ} (hq : 0 < q) (s : Fin m → ℤ) (i : Fin m) :
    (∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s j : F))).degree
      < (m : WithBot ℕ) := by
  let Q : Polynomial F :=
    ∏ j ∈ Finset.univ.erase i, (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s j : F))
  have hle : Q.natDegree ≤ m - 1 := by
    calc Q.natDegree
      _ ≤ ∑ j ∈ Finset.univ.erase i,
            (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s j : F)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = m - 1 := by
          simp_rw [natDegree_linear_int hq]
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hm0 : 0 < m := Fin.pos i
  calc Q.degree
    _ ≤ (Q.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
    _ ≤ ((m - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hle
    _ < (m : WithBot ℕ) := by exact_mod_cast (by omega : m - 1 < m)

/-- **Lagrange partial-fraction polynomial identity**: any polynomial `P : F[X]` with
`P.degree < m` decomposes uniquely as
`∑ i, C (A i) * ∏ j ∈ Finset.univ.erase i, (C q * X + C (s j))`, where
`A i = lagrangePartialFractionCoeff q s P i`. -/
theorem eq_sum_C_lagrangePartialFractionCoeff_mul_prod {F : Type*} [Field F] [CharZero F]
    {m : ℕ} {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ} (hs : Function.Injective s)
    {P : Polynomial F} (hP : P.degree < (m : WithBot ℕ)) :
    P = ∑ i : Fin m, Polynomial.C (lagrangePartialFractionCoeff q s P i) *
      ∏ j ∈ Finset.univ.erase i,
        (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s j : F)) := by
  have hqF : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hH_deg :
      (∑ i : Fin m, Polynomial.C (lagrangePartialFractionCoeff q s P i) *
        ∏ j ∈ Finset.univ.erase i,
          (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s j : F))).degree
        < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun i _ ↦ ?_
    by_cases hAi : lagrangePartialFractionCoeff q s P i = 0
    · simp [hAi, WithBot.bot_lt_coe]
    · rw [Polynomial.degree_C_mul hAi]; exact degree_prod_linear_erase_lt hq s i
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ (node_injective hq hs).injOn
    (by simpa only [Finset.card_univ, Fintype.card_fin] using hP) hH_deg fun l _ ↦ ?_
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
  have hfactor : ∀ j : Fin m,
      (q : F) * (-(s l : F) / (q : F)) + (s j : F) = (s j : F) - (s l : F) := fun j ↦ by
    field_simp [hqF]; ring
  rw [Finset.sum_eq_single l]
  · simp_rw [hfactor]
    simp only [lagrangePartialFractionCoeff_def]
    exact (div_mul_cancel₀ _ (prod_sub_int_ne_zero hs l)).symm
  · intro i _ hil
    have hl_mem : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩
    rw [Finset.prod_eq_zero hl_mem (by rw [hfactor l, sub_self]), mul_zero]
  · exact fun hl_not ↦ absurd (Finset.mem_univ l) hl_not

/-- Uniqueness of the Lagrange partial-fraction coefficients in the polynomial decomposition. -/
theorem eq_lagrangePartialFractionCoeff_of_eq_sum {F : Type*} [Field F] [CharZero F]
    {m : ℕ} {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ} (hs : Function.Injective s)
    {P : Polynomial F} {B : Fin m → F}
    (hP : P = ∑ i : Fin m, Polynomial.C (B i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s j : F))) :
    B = lagrangePartialFractionCoeff q s P := by
  have hqF : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  ext l
  let v : F := -(s l : F) / (q : F)
  have hfactor : ∀ j : Fin m, (q : F) * v + (s j : F) = (s j : F) - (s l : F) := fun j ↦ by
    simp only [v]; field_simp [hqF]; ring
  have heval := congrArg (Polynomial.eval v) hP
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X] at heval
  rw [Finset.sum_eq_single l] at heval
  · simp_rw [hfactor] at heval
    rw [lagrangePartialFractionCoeff_def]
    exact eq_div_of_mul_eq (prod_sub_int_ne_zero hs l) heval.symm
  · intro i _ hil
    have hl_mem : l ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hil.symm, Finset.mem_univ l⟩
    rw [Finset.prod_eq_zero hl_mem (by rw [hfactor l, sub_self]), mul_zero]
  · exact fun hl_not ↦ absurd (Finset.mem_univ l) hl_not

/-- Pointwise rational partial-fraction identity: at any point `x : F` where the denominator
`∏ i, (q * x + s i)` is nonzero, `P.eval x / ∏ i, (q * x + s i)` equals
`∑ i, lagrangePartialFractionCoeff q s P i / (q * x + s i)`. -/
theorem eval_div_prod_eq_sum_lagrangePartialFractionCoeff {F : Type*} [Field F] [CharZero F]
    {m : ℕ} {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ} (hs : Function.Injective s)
    {P : Polynomial F} (hP : P.degree < (m : WithBot ℕ)) {x : F}
    (hx : ∏ i : Fin m, ((q : F) * x + (s i : F)) ≠ 0) :
    P.eval x / ∏ i : Fin m, ((q : F) * x + (s i : F)) =
      ∑ i : Fin m, lagrangePartialFractionCoeff q s P i / ((q : F) * x + (s i : F)) := by
  have hfac_ne : ∀ i : Fin m, (q : F) * x + (s i : F) ≠ 0 :=
    fun i ↦ Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i)
  conv_lhs => rw [eq_sum_C_lagrangePartialFractionCoeff_mul_prod hq hs hP]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit :
      ∏ j : Fin m, ((q : F) * x + (s j : F)) =
        ((q : F) * x + (s i : F)) * ∏ j ∈ Finset.univ.erase i, ((q : F) * x + (s j : F)) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (q : F) * x + (s j : F)) (Finset.mem_univ i)).symm
  have herase_ne : ∏ j ∈ Finset.univ.erase i, ((q : F) * x + (s j : F)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne j
  rw [hsplit]
  field_simp [hfac_ne i, herase_ne]

/-- The `(m - 1)`-st coefficient of `P` equals `q ^ (m - 1) * ∑ i, A i` whenever
`P.degree < m`. -/
theorem coeff_sub_one_eq_pow_mul_sum_lagrangePartialFractionCoeff
    {F : Type*} [Field F] [CharZero F] {m : ℕ} {q : ℕ} (hq : 0 < q)
    {s : Fin m → ℤ} (hs : Function.Injective s) {P : Polynomial F}
    (hP : P.degree < (m : WithBot ℕ)) :
    P.coeff (m - 1) = (q : F) ^ (m - 1) * ∑ i : Fin m, lagrangePartialFractionCoeff q s P i := by
  conv_lhs => rw [eq_sum_C_lagrangePartialFractionCoeff_mul_prod hq hs hP]
  rw [Polynomial.finsetSum_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul, mul_comm]
  congr 1
  let Q : Polynomial F :=
    ∏ j ∈ Finset.univ.erase i, (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s j : F))
  have hne_lin : ∀ j ∈ Finset.univ.erase i,
      Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s j : F) ≠ 0 := fun j _ h0 ↦ by
    have hd := congrArg Polynomial.natDegree h0
    rw [natDegree_linear_int hq (s j), Polynomial.natDegree_zero] at hd; omega
  have hQ_deg : Q.natDegree = m - 1 := by
    dsimp only [Q]; rw [Polynomial.natDegree_prod _ _ hne_lin]
    simp_rw [natDegree_linear_int hq]; simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hQ_lc : Q.leadingCoeff = (q : F) ^ (m - 1) := by
    dsimp only [Q]; rw [Polynomial.leadingCoeff_prod]
    simp_rw [leadingCoeff_linear_int hq]; simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  conv_lhs => rw [← hQ_deg, Polynomial.coeff_natDegree]
  exact hQ_lc

/-- **Zero-sum identity**: when `P.degree + 1 < (m : WithBot ℕ)` (equivalently `P = 0` or
`2 ≤ m ∧ P.natDegree ≤ m - 2`), the Lagrange partial-fraction coefficients sum to `0`. -/
theorem sum_lagrangePartialFractionCoeff_eq_zero {F : Type*} [Field F] [CharZero F]
    {m : ℕ} {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ} (hs : Function.Injective s)
    {P : Polynomial F} (hP : P.degree + 1 < (m : WithBot ℕ)) :
    ∑ i : Fin m, lagrangePartialFractionCoeff q s P i = 0 := by
  rcases (polynomial_degree_add_one_lt_iff P m).mp hP with rfl | ⟨hm, hdeg⟩
  · simp
  · have hP_lt : P.degree < (m : WithBot ℕ) := by
      rcases eq_or_ne P 0 with rfl | hP0
      · exact WithBot.bot_lt_coe m
      · rw [Polynomial.degree_eq_natDegree hP0]; exact_mod_cast (by omega : P.natDegree < m)
    have hcoeff := coeff_sub_one_eq_pow_mul_sum_lagrangePartialFractionCoeff hq hs hP_lt
    have hc0 : P.coeff (m - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc0] at hcoeff
    exact (mul_eq_zero.mp hcoeff.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne'))

/-- Zero-sum identity formulated in terms of `P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)`. -/
theorem sum_lagrangePartialFractionCoeff_eq_zero_of_natDegree_le
    {F : Type*} [Field F] [CharZero F] {m : ℕ} {q : ℕ} (hq : 0 < q)
    {s : Fin m → ℤ} (hs : Function.Injective s) {P : Polynomial F}
    (hP : P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)) :
    ∑ i : Fin m, lagrangePartialFractionCoeff q s P i = 0 :=
  sum_lagrangePartialFractionCoeff_eq_zero hq hs ((polynomial_degree_add_one_lt_iff P m).mpr hP)

private lemma norm_eval_le_const_mul_pow {P : ℂ[X]} :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ‖P.eval (n : ℂ)‖ ≤ C * (n : ℝ) ^ P.natDegree := by
  let C : ℝ := ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖
  refine ⟨C, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun n hn ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (n : ℂ) ^ k‖
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k * (n : ℂ) ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * (n : ℝ) ^ P.natDegree := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (norm_nonneg _)
    _ = C * (n : ℝ) ^ P.natDegree := (Finset.sum_mul _ _ _).symm

private lemma norm_prod_linear_lower_bound {m : ℕ} {q : ℕ} (hq : 0 < q) (s : Fin m → ℤ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ n : ℕ, N₀ ≤ n → (1 / 2 : ℝ) ^ m * (n : ℝ) ^ m ≤
        ‖∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))‖ := by
  let S : ℕ := Finset.univ.sup (fun i : Fin m ↦ (s i).natAbs)
  refine ⟨2 * S + 1, by omega, fun n hn ↦ ?_⟩
  have hconst : (1 / 2 : ℝ) ^ m * (n : ℝ) ^ m = ∏ _i : Fin m, ((1 / 2 : ℝ) * (n : ℝ)) := by
    rw [← mul_pow]; simp
  rw [norm_prod, hconst]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
  have hsi_le : ((s i).natAbs : ℝ) ≤ (S : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun j : Fin m ↦ (s j).natAbs) (Finset.mem_univ i)
  have hn_ge : 2 * (S : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * S ≤ n)
  have hqn_ge : (n : ℝ) ≤ (q : ℝ) * (n : ℝ) := by
    have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hnorm_s : ‖(s i : ℂ)‖ = ((s i).natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hrev := norm_sub_norm_le ((q : ℂ) * (n : ℂ)) (-(s i : ℂ))
  rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hrev
  linarith

private lemma summable_eval_div_denom_of_bound (R : ℂ[X]) (denom : ℕ → ℂ) (k : ℕ)
    (hk : R.natDegree + 2 ≤ k) {c : ℝ} (hc : 0 < c) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hdenom : ∀ n : ℕ, N₀ ≤ n → c * (n : ℝ) ^ k ≤ ‖denom n‖) :
    Summable (fun n : ℕ ↦ R.eval (n : ℂ) / denom n) := by
  rw [← summable_nat_add_iff N₀]
  obtain ⟨C, hC0, hC⟩ := norm_eval_le_const_mul_pow (P := R)
  have hinv_sq : Summable (fun n : ℕ ↦ ((n + N₀ : ℝ) ^ 2)⁻¹) := by
    simpa [Nat.cast_add] using
      (summable_nat_add_iff N₀).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (C / c) * ((n + N₀ : ℝ) ^ 2)⁻¹)
    (hinv_sq.mul_left (C / c)) fun n ↦ ?_
  have hn1 : 1 ≤ n + N₀ := by omega
  have hnum : ‖R.eval ((n + N₀ : ℕ) : ℂ)‖ ≤ C * (n + N₀ : ℝ) ^ R.natDegree := by
    simpa [Nat.cast_add] using hC (n + N₀) hn1
  have hden : c * (n + N₀ : ℝ) ^ k ≤ ‖denom (n + N₀)‖ := by
    simpa [Nat.cast_add] using hdenom (n + N₀) (by omega)
  rw [norm_div]
  calc ‖R.eval ((n + N₀ : ℕ) : ℂ)‖ / ‖denom (n + N₀)‖
    _ ≤ (C * (n + N₀ : ℝ) ^ R.natDegree) / (c * (n + N₀ : ℝ) ^ k) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = (C / c) * ((n + N₀ : ℝ) ^ R.natDegree / (n + N₀ : ℝ) ^ k) := by ring
    _ ≤ (C / c) * ((n + N₀ : ℝ) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC0 hc.le)
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        exact pow_le_pow_right₀ (by exact_mod_cast hn1) hk

private lemma not_tendsto_eval_div_prod_zero_of_natDegree_ge {m : ℕ} {q : ℕ} (hq : 0 < q)
    {s : Fin m → ℤ} (hne : ∀ (n : ℕ) (i : Fin m), (q : ℂ) * (n : ℂ) + (s i : ℂ) ≠ 0)
    {P : ℂ[X]} (hP0 : P ≠ 0) (hm : m ≤ P.natDegree) :
    ¬ Tendsto (fun n : ℕ ↦ P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)))
      atTop (𝓝 0) := by
  intro htend
  have ha0 : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  let S : ℕ := Finset.univ.sup (fun i : Fin m ↦ (s i).natAbs)
  have hden_ub : ∀ n : ℕ, S ≤ n →
      ‖∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))‖ ≤ ((q + 1 : ℝ) * (n : ℝ)) ^ m := by
    intro n hn
    have hconst : ((q + 1 : ℝ) * (n : ℝ)) ^ m = ∏ _i : Fin m, ((q + 1 : ℝ) * (n : ℝ)) := by simp
    rw [norm_prod, hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
    have hsi : ((s i).natAbs : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun j : Fin m ↦ (s j).natAbs) (Finset.mem_univ i)).trans
        hn
    have hnorm_s : ‖(s i : ℂ)‖ = ((s i).natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    calc ‖(q : ℂ) * (n : ℂ) + (s i : ℂ)‖
      _ ≤ ‖(q : ℂ) * (n : ℂ)‖ + ‖(s i : ℂ)‖ := norm_add_le _ _
      _ = (q : ℝ) * (n : ℝ) + ((s i).natAbs : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, hnorm_s]
      _ ≤ (q + 1 : ℝ) * (n : ℝ) := by linarith
  have hnum_lb : ∃ N₁ : ℕ, 1 ≤ N₁ ∧
      ∀ n : ℕ, N₁ ≤ n → (‖P.leadingCoeff‖ / 2) * (n : ℝ) ^ P.natDegree ≤ ‖P.eval (n : ℂ)‖ := by
    by_cases hd0 : P.natDegree = 0
    · refine ⟨1, le_rfl, fun n _ ↦ ?_⟩
      have hPc : P = Polynomial.C P.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hd0]; exact Polynomial.eq_C_of_natDegree_eq_zero hd0
      conv_rhs => rw [hPc, Polynomial.eval_C]
      rw [hd0, pow_zero, mul_one]; linarith
    · let R : ℂ[X] := P - Polynomial.C P.leadingCoeff * Polynomial.X ^ P.natDegree
      have hR_deg : R.natDegree < P.natDegree := by
        have hlt : R.degree < (P.natDegree : WithBot ℕ) := by
          refine (Polynomial.degree_sub_lt_left ?_ hP0 ?_).trans_eq
            (Polynomial.degree_eq_natDegree hP0)
          · rw [Polynomial.degree_eq_natDegree hP0, Polynomial.degree_C_mul_X_pow P.natDegree
              (Polynomial.leadingCoeff_ne_zero.mpr hP0)]
          · rw [Polynomial.leadingCoeff_C_mul_X_pow]
        rcases eq_or_ne R 0 with hR0 | hR0
        · rw [hR0, Polynomial.natDegree_zero]; omega
        · rw [Polynomial.degree_eq_natDegree hR0] at hlt; exact_mod_cast hlt
      obtain ⟨C, hC0, hC⟩ := norm_eval_le_const_mul_pow (P := R)
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ‖P.leadingCoeff‖)
      refine ⟨max N₁ 1, le_max_right _ _, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hN₁' : 2 * C / ‖P.leadingCoeff‖ < (n : ℝ) :=
        lt_of_lt_of_le hN₁ (by exact_mod_cast ((le_max_left N₁ 1).trans hn))
      have h2C : 2 * C ≤ ‖P.leadingCoeff‖ * (n : ℝ) := by
        have := (div_lt_iff₀ ha0).mp hN₁'; linarith
      have hd_eq : (n : ℝ) ^ P.natDegree = (n : ℝ) ^ (P.natDegree - 1) * (n : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ P.natDegree)]
      have hR_le : ‖R.eval (n : ℂ)‖ ≤ (‖P.leadingCoeff‖ / 2) * (n : ℝ) ^ P.natDegree := by
        refine (hC n hn1).trans ((mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega : R.natDegree ≤ P.natDegree - 1))
          hC0).trans ?_)
        rw [hd_eq]; nlinarith [pow_nonneg hn_pos.le (P.natDegree - 1)]
      have hP_eq : P = Polynomial.C P.leadingCoeff * Polynomial.X ^ P.natDegree + R := by
        dsimp only [R]; ring
      conv_rhs => rw [hP_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hrev := norm_sub_norm_le (P.leadingCoeff * (n : ℂ) ^ P.natDegree) (-R.eval (n : ℂ))
      rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow, Complex.norm_natCast] at hrev; linarith
  obtain ⟨N₁, _, hnum⟩ := hnum_lb
  let c₀ : ℝ := (‖P.leadingCoeff‖ / 2) / ((q + 1 : ℝ) ^ m)
  have hc₀_pos : 0 < c₀ := by positivity
  have hlim_norm := htend.norm; rw [norm_zero, Metric.tendsto_atTop] at hlim_norm
  obtain ⟨N₂, hN₂⟩ := hlim_norm c₀ hc₀_pos
  let N : ℕ := max (max (S + 1) N₁) (max N₂ 1)
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hden_pos : 0 < ‖∏ i : Fin m, ((q : ℂ) * (N : ℂ) + (s i : ℂ))‖ :=
    norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne N i)
  have hterm_ge : c₀ ≤ ‖P.eval (N : ℂ) / ∏ i : Fin m, ((q : ℂ) * (N : ℂ) + (s i : ℂ))‖ := by
    rw [norm_div]
    calc c₀
      _ = ((‖P.leadingCoeff‖ / 2) * (N : ℝ) ^ m) / ((q + 1 : ℝ) ^ m * (N : ℝ) ^ m) := by
          dsimp only [c₀]; field_simp [pow_ne_zero m hN_pos.ne']
      _ ≤ ((‖P.leadingCoeff‖ / 2) * (N : ℝ) ^ P.natDegree) / (((q + 1 : ℝ) * (N : ℝ)) ^ m) := by
          rw [mul_pow]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hN1) hm)
              (by positivity)) (by positivity)
      _ ≤ ‖P.eval (N : ℂ)‖ / ‖∏ i : Fin m, ((q : ℂ) * (N : ℂ) + (s i : ℂ))‖ :=
          div_le_div₀ (by positivity)
            (hnum N (le_trans (le_max_right _ _) (le_max_left _ _)))
            hden_pos (hden_ub N (by omega))
  have hlt := hN₂ N (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt; linarith

private lemma not_exists_tendsto_sum_range_eval_div_prod_of_natDegree_eq_sub_one
    {m : ℕ} (hm : 1 ≤ m) {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ}
    (hne : ∀ (n : ℕ) (i : Fin m), (q : ℂ) * (n : ℂ) + (s i : ℂ) ≠ 0)
    {P : ℂ[X]} (hP0 : P ≠ 0) (hdeg : P.natDegree = m - 1) :
    ¬ ∃ L : ℂ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)))
      atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let a : ℂ := P.leadingCoeff
  have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  let D : ℂ[X] := ∏ i : Fin m, (Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C (s i : ℂ))
  let Qdiff : ℂ[X] := (Polynomial.X + 1) * P - Polynomial.C (a / (q : ℂ) ^ m) * D
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hD_ne : ∀ i ∈ Finset.univ,
      Polynomial.C (q : ℂ) * Polynomial.X + Polynomial.C (s i : ℂ) ≠ 0 := fun i _ h0 ↦ by
    have hd := congrArg Polynomial.natDegree h0
    rw [natDegree_linear_int hq (s i), Polynomial.natDegree_zero] at hd; omega
  have hD_deg : D.natDegree = m := by
    dsimp only [D]; rw [Polynomial.natDegree_prod _ _ hD_ne]
    simp_rw [natDegree_linear_int hq]; simp
  have hD_lc : D.leadingCoeff = (q : ℂ) ^ m := by
    dsimp only [D]; rw [Polynomial.leadingCoeff_prod]
    simp_rw [leadingCoeff_linear_int hq]; simp
  have hX1_ne : (Polynomial.X + 1 : ℂ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; simp at this
  have hQdiff_deg_lt : Qdiff.natDegree + 2 ≤ m + 1 := by
    by_cases hQ0 : Qdiff = 0
    · rw [hQ0, Polynomial.natDegree_zero]; omega
    · have hXP_deg : ((Polynomial.X + 1) * P).natDegree = m := by
        rw [Polynomial.natDegree_mul hX1_ne hP0, ← Polynomial.C_1, Polynomial.natDegree_X_add_C,
          hdeg]; omega
      have hCD_ne : Polynomial.C (a / (q : ℂ) ^ m) * D ≠ 0 := by
        refine mul_ne_zero (Polynomial.C_ne_zero.mpr (div_ne_zero ha0 (pow_ne_zero m hqC))) ?_
        intro h0; have hd := congrArg Polynomial.natDegree h0
        rw [hD_deg, Polynomial.natDegree_zero] at hd; omega
      have h1 : ((Polynomial.X + 1) * P).degree = (m : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero hX1_ne hP0), hXP_deg]
      have h2 : (Polynomial.C (a / (q : ℂ) ^ m) * D).degree = (m : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hCD_ne,
          Polynomial.natDegree_C_mul (div_ne_zero ha0 (pow_ne_zero m hqC)), hD_deg]
      have hlt : Qdiff.degree < (m : WithBot ℕ) :=
        (Polynomial.degree_sub_lt_left (h1.trans h2.symm) (mul_ne_zero hX1_ne hP0) (by
          rw [Polynomial.leadingCoeff_mul, ← Polynomial.C_1, Polynomial.leadingCoeff_X_add_C,
            one_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hD_lc,
            div_mul_cancel₀ _ (pow_ne_zero m hqC)])).trans_eq h1
      rw [Polynomial.degree_eq_natDegree hQ0] at hlt
      have hlt' : Qdiff.natDegree < m := by exact_mod_cast hlt
      omega
  obtain ⟨N₀, hN₀, hD_lb⟩ := norm_prod_linear_lower_bound hq s
  let denom : ℕ → ℂ := fun n ↦ (n + 1 : ℂ) * ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))
  have hdiff_sum : Summable (fun n : ℕ ↦ Qdiff.eval (n : ℂ) / denom n) := by
    refine summable_eval_div_denom_of_bound Qdiff denom (m + 1) hQdiff_deg_lt
      (c := (1 / 2 : ℝ) ^ m) (by positivity) hN₀ fun n hn ↦ ?_
    dsimp only [denom]; rw [norm_mul]
    have hn_le : (n : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
      have : ((n + 1 : ℕ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
      rw [← this, Complex.norm_natCast]; push_cast; linarith
    calc (1 / 2 : ℝ) ^ m * (n : ℝ) ^ (m + 1)
      _ = (n : ℝ) * ((1 / 2 : ℝ) ^ m * (n : ℝ) ^ m) := by ring
      _ ≤ ‖(n + 1 : ℂ)‖ * ‖∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))‖ :=
          mul_le_mul hn_le (hD_lb n hn) (by positivity) (norm_nonneg _)
  let g : ℕ → ℂ := fun n ↦ P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))
  let h : ℕ → ℂ := fun n ↦ Qdiff.eval (n : ℂ) / denom n
  let N₁ : ℕ := max N₀ 1
  have hagree : ∀ n : ℕ, N₁ ≤ n → g n - h n = (a / (q : ℂ) ^ m) * (n + 1 : ℂ)⁻¹ := fun n _ ↦ by
    have hDn_ne : (∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne n i
    have hn1_ne : (n + 1 : ℂ) ≠ 0 := by
      have : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simpa [Nat.cast_add, Nat.cast_one] using this
    have hDeval : D.eval (n : ℂ) = ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)) := by
      simp [D, Polynomial.eval_prod]
    dsimp only [g, h, denom, Qdiff]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hDeval]
    field_simp [hDn_ne, hn1_ne]; ring
  have hfin_sum : Summable (fun n : ℕ ↦ (g n - h n) - (a / (q : ℂ) ^ m) * (n + 1 : ℂ)⁻¹) :=
    summable_of_ne_finset_zero (s := Finset.range N₁) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn; rw [hagree n hn, sub_self]
  have hS_tend :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (n + 1 : ℂ)⁻¹) atTop
        (𝓝 ((a / (q : ℂ) ^ m)⁻¹ *
          ((L - ∑' n, h n) - ∑' n, ((g n - h n) - (a / (q : ℂ) ^ m) * (n + 1 : ℂ)⁻¹)))) := by
    have hgh_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (g n - h n)) atTop
        (𝓝 (L - ∑' n, h n)) := by
      simpa only [Finset.sum_sub_distrib] using hL.sub hdiff_sum.hasSum.tendsto_sum_nat
    have haq_ne : a / (q : ℂ) ^ m ≠ 0 := div_ne_zero ha0 (pow_ne_zero m hqC)
    refine ((hgh_tend.sub hfin_sum.hasSum.tendsto_sum_nat).const_mul (a / (q : ℂ) ^ m)⁻¹).congr
      fun N ↦ ?_
    simp only [← Finset.sum_sub_distrib, sub_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ haq_ne, one_mul]
  have hre : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n + 1 : ℝ))⁻¹) atTop
      (𝓝 ((a / (q : ℂ) ^ m)⁻¹ *
        ((L - ∑' n, h n) - ∑' n, ((g n - h n) - (a / (q : ℂ) ^ m) * (n + 1 : ℂ)⁻¹))).re) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp hS_tend).congr fun N ↦ ?_
    simp only [Function.comp_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcast : (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hmono : Monotone (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ((n + 1 : ℝ))⁻¹) :=
    fun _ _ hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦
      by positivity
  have hs_real : Summable (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) (fun n ↦ hmono.ge_of_tendsto hre n)
  exact ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).not.mpr
    Real.not_summable_one_div_natCast)
      (by simpa [one_div, Nat.cast_add, Nat.cast_one] using hs_real)

private lemma summable_eval_div_prod_of_deg {m : ℕ} {q : ℕ} (hq : 0 < q) (s : Fin m → ℤ)
    {P : ℂ[X]} (hP : P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)) :
    Summable (fun n : ℕ ↦ P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) := by
  rcases hP with rfl | ⟨hm2, hdeg⟩
  · simp
  · obtain ⟨N₀, hN₀, hD_lb⟩ := norm_prod_linear_lower_bound hq s
    exact summable_eval_div_denom_of_bound P
      (fun n ↦ ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)))
      m (by omega) (by positivity) hN₀ hD_lb

/-- **Convergence criterion (ordered partial sums)**: when `q > 0` and `(q : ℂ) * n + s i ≠ 0`
for all `n, i`, the ordered partial sums `∑ n ∈ Finset.range N, P(n) / ∏ i, (q * n + s i)`
converge if and only if `P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)`. -/
theorem exists_tendsto_sum_range_eval_div_prod_iff {m : ℕ} {q : ℕ} (hq : 0 < q)
    {s : Fin m → ℤ} (hne : ∀ (n : ℕ) (i : Fin m), (q : ℂ) * (n : ℂ) + (s i : ℂ) ≠ 0)
    (P : ℂ[X]) :
    (∃ L : ℂ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)))
      atTop (𝓝 L)) ↔ P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2) := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra hnot; push Not at hnot
    have hP0 : P ≠ 0 := hnot.1
    have hge : m ≤ P.natDegree + 1 := by
      by_cases hm2 : 2 ≤ m
      · have := hnot.2 hm2; omega
      · omega
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact not_exists_tendsto_sum_range_eval_div_prod_of_natDegree_eq_sub_one
        (by omega) hq hne hP0 (by omega) ⟨L, hL⟩
    · have htend0 :
          Tendsto
            (fun n : ℕ ↦ P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)))
            atTop (𝓝 0) := by
        have hL1 : Tendsto
            (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
              P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)))
            atTop (𝓝 L) := (tendsto_add_atTop_iff_nat 1).mpr hL
        have hsub := hL1.sub hL; rw [sub_self] at hsub
        refine hsub.congr fun N ↦ ?_
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      exact not_tendsto_eval_div_prod_zero_of_natDegree_ge hq hne hP0 (by omega) htend0
  · intro hP; exact ⟨_, (summable_eval_div_prod_of_deg hq s hP).hasSum.tendsto_sum_nat⟩

/-- **Convergence criterion (`Summable`)**: when `q > 0` and `(q : ℂ) * n + s i ≠ 0` for all
`n, i`, the series `n ↦ P(n) / ∏ i, (q * n + s i)` is summable if and only if
`P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)`. -/
theorem summable_eval_div_prod_iff {m : ℕ} {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ}
    (hne : ∀ (n : ℕ) (i : Fin m), (q : ℂ) * (n : ℂ) + (s i : ℂ) ≠ 0) (P : ℂ[X]) :
    Summable (fun n : ℕ ↦ P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) ↔
      P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2) :=
  ⟨fun hsum ↦ (exists_tendsto_sum_range_eval_div_prod_iff hq hne P).mp
      ⟨_, hsum.hasSum.tendsto_sum_nat⟩,
    fun hP ↦ summable_eval_div_prod_of_deg hq s hP⟩

/-- **Convergence criterion (`Icc 0 N` partial sums)**: when `q > 0` and `(q : ℂ) * n + s i ≠ 0`
for all `n, i`, the partial sums `∑ n ∈ Finset.Icc 0 N, P(n) / ∏ i, (q * n + s i)` converge if
and only if `P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)`. -/
theorem exists_tendsto_sum_Icc_eval_div_prod_iff {m : ℕ} {q : ℕ} (hq : 0 < q)
    {s : Fin m → ℤ} (hne : ∀ (n : ℕ) (i : Fin m), (q : ℂ) * (n : ℂ) + (s i : ℂ) ≠ 0)
    (P : ℂ[X]) :
    (∃ L : ℂ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 0 N,
        P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)))
      atTop (𝓝 L)) ↔ P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2) := by
  have hIcc : ∀ N : ℕ, Finset.Icc 0 N = Finset.range (N + 1) := fun N ↦ by
    ext n; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  simp_rw [hIcc]
  refine (exists_congr fun L ↦ tendsto_add_atTop_iff_nat
    (f := fun N ↦ ∑ n ∈ Finset.range N,
      P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) 1).trans ?_
  exact exists_tendsto_sum_range_eval_div_prod_iff hq hne P

/-- **Coprimality criterion**: `P` is coprime to `∏ i, (C q * X + C (s i))` in `F[X]` if and
only if every Lagrange partial-fraction coefficient `lagrangePartialFractionCoeff q s P i` is
nonzero. -/
theorem isCoprime_prod_iff_forall_lagrangePartialFractionCoeff_ne_zero
    {F : Type*} [Field F] [CharZero F] {m : ℕ} {q : ℕ} (hq : 0 < q)
    {s : Fin m → ℤ} (hs : Function.Injective s) (P : Polynomial F) :
    IsCoprime P (∏ i : Fin m, (Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s i : F))) ↔
      ∀ i : Fin m, lagrangePartialFractionCoeff q s P i ≠ 0 := by
  have hqF : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [IsCoprime.prod_right_iff]
  simp_rw [Finset.mem_univ, true_implies]
  refine forall_congr' fun i ↦ ?_
  have hfac :
      Polynomial.C (q : F) * Polynomial.X + Polynomial.C (s i : F) =
        Polynomial.C (q : F) * (Polynomial.X - Polynomial.C (-(s i : F) / (q : F))) := by
    rw [mul_sub, ← C_mul,
      show (q : F) * (-(s i : F) / (q : F)) = -(s i : F) by field_simp [hqF],
      map_neg, sub_neg_eq_add]
  have hu : IsUnit (Polynomial.C (q : F)) := (isUnit_iff_ne_zero.mpr hqF).map Polynomial.C
  rw [hfac, isCoprime_mul_unit_left_right hu, isCoprime_comm,
    (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot,
    Polynomial.IsRoot]
  have hden : ∏ j ∈ Finset.univ.erase i, ((s j : F) - (s i : F)) ≠ 0 :=
    prod_sub_int_ne_zero hs i
  rw [lagrangePartialFractionCoeff_def, ne_eq, div_eq_zero_iff, not_or]
  exact ⟨fun h ↦ ⟨h, hden⟩, fun h ↦ h.1⟩

/-- **Field equality**: over any field `F` of characteristic zero (`[Algebra ℚ F]`), when
`P.degree < m`, the field generated over `ℚ` by the Lagrange partial-fraction coefficients equals
the field generated over `ℚ` by the coefficients of `P`. -/
theorem adjoin_range_lagrangePartialFractionCoeff_eq
    {F : Type*} [Field F] [Algebra ℚ F] {m : ℕ} {q : ℕ} (hq : 0 < q)
    {s : Fin m → ℤ} (hs : Function.Injective s) {P : Polynomial F}
    (hP : P.degree < (m : WithBot ℕ)) :
    IntermediateField.adjoin ℚ (Set.range (lagrangePartialFractionCoeff q s P)) =
      IntermediateField.adjoin ℚ (Set.range P.coeff) := by
  have : CharZero F :=
    (RingHom.charZero_iff (RingHom.injective (algebraMap ℚ F))).mp inferInstance
  let L₁ : IntermediateField ℚ F :=
    IntermediateField.adjoin ℚ (Set.range (lagrangePartialFractionCoeff q s P))
  let L₂ : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range P.coeff)
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [lagrangePartialFractionCoeff_def, Polynomial.eval_eq_sum_range]
    have hq_mem : (q : F) ∈ L₂ := by simpa only [map_natCast] using L₂.algebraMap_mem (q : ℚ)
    have hsi_mem : (s i : F) ∈ L₂ := by simpa only [map_intCast] using L₂.algebraMap_mem (s i : ℚ)
    have hx_mem : -(s i : F) / (q : F) ∈ L₂ := L₂.div_mem (L₂.neg_mem hsi_mem) hq_mem
    refine L₂.div_mem (L₂.sum_mem fun k _ ↦ L₂.mul_mem
      (IntermediateField.subset_adjoin ℚ (Set.range P.coeff) ⟨k, rfl⟩)
      (L₂.toSubalgebra.pow_mem hx_mem k))
      (L₂.prod_mem fun j _ ↦ L₂.sub_mem
        (by simpa only [map_intCast] using L₂.algebraMap_mem (s j : ℚ)) hsi_mem)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    let aL₁ : Fin m → L₁ := fun i ↦ ⟨lagrangePartialFractionCoeff q s P i,
      IntermediateField.subset_adjoin ℚ (Set.range (lagrangePartialFractionCoeff q s P)) ⟨i, rfl⟩⟩
    let P₀ : Polynomial L₁ := ∑ i : Fin m, Polynomial.C (aL₁ i) *
      ∏ j ∈ Finset.univ.erase i, (Polynomial.C (q : L₁) * Polynomial.X + Polynomial.C (s j : L₁))
    have hmap : P₀.map L₁.subtype = P := by
      conv_rhs => rw [eq_sum_C_lagrangePartialFractionCoeff_mul_prod hq hs hP]
      simp only [P₀, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod,
        Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
      rfl
    have hk_eq : P.coeff k = L₁.subtype (P₀.coeff k) := by rw [← hmap, Polynomial.coeff_map]
    rw [hk_eq]
    exact (P₀.coeff k).property

/-- Preservation of algebraicity over `ℚ` for `lagrangePartialFractionCoeff`. -/
theorem isAlgebraic_lagrangePartialFractionCoeff {m : ℕ} {q : ℕ}
    {s : Fin m → ℤ} {P : ℂ[X]} (hP : ∀ k, IsAlgebraic ℚ (P.coeff k)) (i : Fin m) :
    IsAlgebraic ℚ (lagrangePartialFractionCoeff q s P i) := by
  rw [lagrangePartialFractionCoeff_def, Polynomial.eval_eq_sum_range]
  have hx : IsAlgebraic ℚ (-(s i : ℂ) / (q : ℂ)) :=
    (isAlgebraic_intCast (s i)).neg.mul (isAlgebraic_natCast q).inv
  have hnum : IsAlgebraic ℚ
      (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (-(s i : ℂ) / (q : ℂ)) ^ k) :=
    Finset.sum_induction _ (fun z ↦ IsAlgebraic ℚ z)
      (fun _ _ hz₁ hz₂ ↦ hz₁.add hz₂) isAlgebraic_zero
      fun k _ ↦ (hP k).mul (hx.pow k)
  have hden : IsAlgebraic ℚ (∏ j ∈ Finset.univ.erase i, ((s j : ℂ) - (s i : ℂ))) :=
    Finset.prod_induction _ (fun z ↦ IsAlgebraic ℚ z)
      (fun _ _ hz₁ hz₂ ↦ hz₁.mul hz₂) isAlgebraic_one
      fun j _ ↦ (isAlgebraic_intCast (s j)).sub (isAlgebraic_intCast (s i))
  exact hnum.mul hden.inv

/-! ### Tijdeman Shift Reduction -/

/-- The `q`-periodic function `f : ℕ → F` induced by partial-fraction coefficients `A : Fin m → F`
at integer shifts `s : Fin m → ℤ`, defined by `f n = ∑ i with n ≡ s i (mod q), A i`. -/
def tijdemanPeriodicFun {F : Type*} [AddCommMonoid F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (A : Fin m → F) (n : ℕ) : F :=
  ∑ i : Fin m, if (n : ℤ) % (q : ℤ) = s i % (q : ℤ) then A i else 0

/-- Definitional unfolding of `tijdemanPeriodicFun`. -/
theorem tijdemanPeriodicFun_def {F : Type*} [AddCommMonoid F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (A : Fin m → F) (n : ℕ) :
    tijdemanPeriodicFun q s A n =
      ∑ i : Fin m, if (n : ℤ) % (q : ℤ) = s i % (q : ℤ) then A i else 0 := by
  rfl

/-- `tijdemanPeriodicFun q s A` is `q`-periodic on `ℕ`. -/
theorem tijdemanPeriodicFun_add_period {F : Type*} [AddCommMonoid F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (A : Fin m → F) (n : ℕ) :
    tijdemanPeriodicFun q s A (n + q) = tijdemanPeriodicFun q s A n := by
  simp only [tijdemanPeriodicFun_def, Nat.cast_add, Int.add_emod_right]

private lemma int_shift_decomp {q : ℕ} (hq : 0 < q) (a : ℤ) :
    let c : ℤ := (a - 1) / (q : ℤ)
    let r : ℕ := ((a - 1) % (q : ℤ)).toNat + 1
    1 ≤ r ∧ r ≤ q ∧ a = (q : ℤ) * c + (r : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hmod_lt : (a - 1) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hqZ
  have htoNat : (((a - 1) % (q : ℤ)).toNat : ℤ) = (a - 1) % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hr_le : ((a - 1) % (q : ℤ)).toNat + 1 ≤ q := by
    have : (((a - 1) % (q : ℤ)).toNat : ℤ) < (q : ℤ) := htoNat.symm ▸ hmod_lt; omega
  have hdiv := Int.mul_ediv_add_emod (a - 1) (q : ℤ)
  exact ⟨by omega, hr_le, by push_cast; omega⟩

private lemma int_emod_eq_iff_of_mem_Icc {q a b : ℕ}
    (ha1 : 1 ≤ a) (haq : a ≤ q) (hb1 : 1 ≤ b) (hbq : b ≤ q) :
    (a : ℤ) % (q : ℤ) = (b : ℤ) % (q : ℤ) ↔ a = b := by
  refine ⟨fun h ↦ ?_, by rintro rfl; rfl⟩
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, h, sub_self, Int.zero_emod]
  have hk0 : k = 0 := by
    by_contra hk_ne
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · have : (q : ℤ) * k ≤ -(q : ℤ) := by nlinarith
      omega
    · have : (q : ℤ) ≤ (q : ℤ) * k := by nlinarith
      omega
  have : (a : ℤ) - (b : ℤ) = 0 := by rw [hk, hk0, mul_zero]
  omega

private lemma int_emod_eq_int_emod_iff_res {q : ℕ} (hq : 0 < q) (a : ℤ)
    {r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    (r : ℤ) % (q : ℤ) = a % (q : ℤ) ↔ ((a - 1) % (q : ℤ)).toNat + 1 = r := by
  obtain ⟨hr_1, hr_q, ha_eq⟩ := int_shift_decomp hq a
  set r₀ : ℕ := ((a - 1) % (q : ℤ)).toNat + 1
  have ha_mod : a % (q : ℤ) = (r₀ : ℤ) % (q : ℤ) := by
    conv_lhs => rw [ha_eq]
    rw [Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_right]
  rw [ha_mod, int_emod_eq_iff_of_mem_Icc hr1 hrq hr_1 hr_q, eq_comm]

/-- Explicit residue formula for `tijdemanPeriodicFun` on `{1, ..., q}`: for `1 ≤ r ≤ q`,
`tijdemanPeriodicFun q s A r` sums `A i` over those `i` whose residue `((s i - 1) % q).toNat + 1`
equals `r`. -/
theorem tijdemanPeriodicFun_apply_Icc {F : Type*} [AddCommMonoid F] {m : ℕ}
    {q : ℕ} (hq : 0 < q) (s : Fin m → ℤ) (A : Fin m → F)
    {r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) :
    tijdemanPeriodicFun q s A r =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ((s i - 1) % (q : ℤ)).toNat + 1 = r), A i := by
  rw [tijdemanPeriodicFun_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [int_emod_eq_int_emod_iff_res hq (s i) hr1 hrq]

/-- `tijdemanPeriodicFun q s A` vanishes at every residue `r ∈ {1, ..., q}` not occurring among
`((s i - 1) % q).toNat + 1`. -/
theorem tijdemanPeriodicFun_eq_zero_of_forall_ne {F : Type*} [AddCommMonoid F] {m : ℕ}
    {q : ℕ} (hq : 0 < q) (s : Fin m → ℤ) (A : Fin m → F)
    {r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q)
    (hnone : ∀ i : Fin m, ((s i - 1) % (q : ℤ)).toNat + 1 ≠ r) :
    tijdemanPeriodicFun q s A r = 0 := by
  rw [tijdemanPeriodicFun_apply_Icc hq s A hr1 hrq]
  exact Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.mp hi).2 (hnone i)

/-- The period sum of `tijdemanPeriodicFun q s A` over `{1, ..., q}` equals `∑ i, A i`. -/
theorem sum_tijdemanPeriodicFun_Icc {F : Type*} [AddCommMonoid F] {m : ℕ}
    {q : ℕ} (hq : 0 < q) (s : Fin m → ℤ) (A : Fin m → F) :
    ∑ r ∈ Finset.Icc 1 q, tijdemanPeriodicFun q s A r = ∑ i : Fin m, A i := by
  simp_rw [tijdemanPeriodicFun_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hr1, hrq, _⟩ := int_shift_decomp hq (s i)
  let r₀ : ℕ := ((s i - 1) % (q : ℤ)).toNat + 1
  rw [Finset.sum_eq_single r₀]
  · rw [ite_eq_left_iff.mpr fun hne ↦
      absurd ((int_emod_eq_int_emod_iff_res hq (s i) hr1 hrq).mpr rfl) hne]
  · intro r hr hne
    rcases Finset.mem_Icc.mp hr with ⟨h1, hq'⟩
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    rw [int_emod_eq_int_emod_iff_res hq (s i) h1 hq'] at heq
    exact absurd heq.symm hne
  · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hr1, hrq⟩) hnot

/-- When `∑ i, A i = 0`, `tijdemanPeriodicFun q s A` has mean zero over `{1, ..., q}`. -/
theorem sum_tijdemanPeriodicFun_Icc_eq_zero {F : Type*} [AddCommMonoid F] {m : ℕ}
    {q : ℕ} (hq : 0 < q) (s : Fin m → ℤ) {A : Fin m → F}
    (hA : ∑ i : Fin m, A i = 0) :
    ∑ r ∈ Finset.Icc 1 q, tijdemanPeriodicFun q s A r = 0 := by
  rw [sum_tijdemanPeriodicFun_Icc hq, hA]

/-- For `q = 1` and `∑ i, A i = 0`, `tijdemanPeriodicFun 1 s A` is identically zero. -/
theorem tijdemanPeriodicFun_one {F : Type*} [AddCommMonoid F] {m : ℕ}
    (s : Fin m → ℤ) {A : Fin m → F} (hA : ∑ i : Fin m, A i = 0) (n : ℕ) :
    tijdemanPeriodicFun 1 s A n = 0 := by
  simpa [tijdemanPeriodicFun_def] using hA

/-- Membership of `tijdemanPeriodicFun q s A n` in the field generated over `ℚ` by `A`. -/
theorem tijdemanPeriodicFun_mem_adjoin {F : Type*} [Field F] [Algebra ℚ F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (A : Fin m → F) (n : ℕ) :
    tijdemanPeriodicFun q s A n ∈ IntermediateField.adjoin ℚ (Set.range A) := by
  rw [tijdemanPeriodicFun_def]
  refine (IntermediateField.adjoin ℚ (Set.range A)).sum_mem fun i _ ↦ ?_
  split_ifs
  · exact IntermediateField.subset_adjoin ℚ (Set.range A) ⟨i, rfl⟩
  · exact (IntermediateField.adjoin ℚ (Set.range A)).zero_mem

/-- Algebraicity over `ℚ` of values of `tijdemanPeriodicFun`. -/
theorem isAlgebraic_tijdemanPeriodicFun {m : ℕ} (q : ℕ) (s : Fin m → ℤ) {A : Fin m → ℂ}
    (hA : ∀ i, IsAlgebraic ℚ (A i)) (n : ℕ) :
    IsAlgebraic ℚ (tijdemanPeriodicFun q s A n) := by
  rw [tijdemanPeriodicFun_def]
  refine Finset.sum_induction _ (fun z ↦ IsAlgebraic ℚ z)
    (fun _ _ hz₁ hz₂ ↦ hz₁.add hz₂) isAlgebraic_zero fun i _ ↦ ?_
  split_ifs
  · exact hA i
  · exact isAlgebraic_zero

/-- The finite algebraic Tijdeman shift
$A = \sum_{c_i < 0} A_i \sum_{n=0}^{-c_i - 1} (qn + s_i)^{-1}
   - \sum_{c_i > 0} A_i \sum_{t=0}^{c_i - 1} (qt + r_i)^{-1}$,
where $s_i = q c_i + r_i$ with $1 \le r_i \le q$. -/
def tijdemanShift {F : Type*} [Field F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (A : Fin m → F) : F :=
  ∑ i : Fin m,
    let c : ℤ := (s i - 1) / (q : ℤ)
    let r : ℕ := ((s i - 1) % (q : ℤ)).toNat + 1
    if c < 0 then
      A i * ∑ n ∈ Finset.range (-c).toNat, ((q : F) * (n : F) + (s i : F))⁻¹
    else
      -(A i * ∑ t ∈ Finset.range c.toNat, ((q : F) * (t : F) + (r : F))⁻¹)

/-- Definitional unfolding of `tijdemanShift`. -/
theorem tijdemanShift_def {F : Type*} [Field F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (A : Fin m → F) :
    tijdemanShift q s A =
      ∑ i : Fin m,
        let c : ℤ := (s i - 1) / (q : ℤ)
        let r : ℕ := ((s i - 1) % (q : ℤ)).toNat + 1
        if c < 0 then
          A i * ∑ n ∈ Finset.range (-c).toNat, ((q : F) * (n : F) + (s i : F))⁻¹
        else
          -(A i * ∑ t ∈ Finset.range c.toNat, ((q : F) * (t : F) + (r : F))⁻¹) := by
  rfl

/-- When all shifts lie in `{1, ..., q}`, `tijdemanShift` vanishes identically. -/
theorem tijdemanShift_eq_zero_of_mem_Icc {F : Type*} [Field F] {m : ℕ}
    {q : ℕ} {s : Fin m → ℤ} (hs : ∀ i, 1 ≤ s i ∧ s i ≤ (q : ℤ)) (A : Fin m → F) :
    tijdemanShift q s A = 0 := by
  rw [tijdemanShift_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsi := hs i
  simp [Int.ediv_eq_zero_of_lt (by omega : 0 ≤ s i - 1) (by omega : s i - 1 < (q : ℤ))]

/-- `tijdemanShift q s A` lies in the field generated over `ℚ` by `A`. -/
theorem tijdemanShift_mem_adjoin {F : Type*} [Field F] [Algebra ℚ F] {m : ℕ}
    (q : ℕ) (s : Fin m → ℤ) (A : Fin m → F) :
    tijdemanShift q s A ∈ IntermediateField.adjoin ℚ (Set.range A) := by
  let L : IntermediateField ℚ F := IntermediateField.adjoin ℚ (Set.range A)
  rw [tijdemanShift_def]
  refine L.sum_mem fun i _ ↦ ?_
  have hAi : A i ∈ L := IntermediateField.subset_adjoin ℚ (Set.range A) ⟨i, rfl⟩
  have hqL : (q : F) ∈ L := by simpa only [map_natCast] using L.algebraMap_mem (q : ℚ)
  have hsiL : (s i : F) ∈ L := by simpa only [map_intCast] using L.algebraMap_mem (s i : ℚ)
  dsimp only
  split_ifs
  · refine L.mul_mem hAi (L.sum_mem fun n _ ↦ L.inv_mem (L.add_mem (L.mul_mem hqL ?_) hsiL))
    simpa only [map_natCast] using L.algebraMap_mem (n : ℚ)
  · refine L.neg_mem (L.mul_mem hAi (L.sum_mem fun t _ ↦
        L.inv_mem (L.add_mem (L.mul_mem hqL ?_) ?_)))
    · simpa only [map_natCast] using L.algebraMap_mem (t : ℚ)
    · simpa only [map_natCast] using
        L.algebraMap_mem ((((s i - 1) % (q : ℤ)).toNat + 1 : ℕ) : ℚ)

/-- Algebraicity over `ℚ` of `tijdemanShift q s A` whenever each `A i` is algebraic over `ℚ`. -/
theorem isAlgebraic_tijdemanShift {m : ℕ} (q : ℕ) (s : Fin m → ℤ) {A : Fin m → ℂ}
    (hA : ∀ i, IsAlgebraic ℚ (A i)) :
    IsAlgebraic ℚ (tijdemanShift q s A) := by
  rw [tijdemanShift_def]
  refine Finset.sum_induction _ (fun z ↦ IsAlgebraic ℚ z)
    (fun _ _ hz₁ hz₂ ↦ hz₁.add hz₂) isAlgebraic_zero fun i _ ↦ ?_
  dsimp only
  split_ifs
  · refine (hA i).mul (Finset.sum_induction _ (fun z ↦ IsAlgebraic ℚ z)
      (fun _ _ hz₁ hz₂ ↦ hz₁.add hz₂) isAlgebraic_zero fun n _ ↦ ?_)
    exact (((isAlgebraic_natCast q).mul (isAlgebraic_natCast n)).add
      (isAlgebraic_intCast (s i))).inv
  · refine ((hA i).mul (Finset.sum_induction _ (fun z ↦ IsAlgebraic ℚ z)
      (fun _ _ hz₁ hz₂ ↦ hz₁.add hz₂) isAlgebraic_zero fun t _ ↦ ?_)).neg
    exact (((isAlgebraic_natCast q).mul (isAlgebraic_natCast t)).add
      (isAlgebraic_natCast (((s i - 1) % (q : ℤ)).toNat + 1))).inv

private lemma partial_sum_inv_linear_nonneg_shift {q r k N : ℕ} :
    ∑ n ∈ Finset.range (N + 1), ((q : ℂ) * (n : ℂ) + ((q * k + r : ℕ) : ℂ))⁻¹ =
      -(∑ t ∈ Finset.range k, ((q : ℂ) * (t : ℂ) + (r : ℂ))⁻¹) +
        (∑ t ∈ Finset.range (N + 1), ((q : ℂ) * (t : ℂ) + (r : ℂ))⁻¹) +
        ∑ t ∈ Finset.range k, ((q : ℂ) * ((N + 1 + t : ℕ) : ℂ) + (r : ℂ))⁻¹ := by
  let g : ℕ → ℂ := fun t ↦ ((q : ℂ) * (t : ℂ) + (r : ℂ))⁻¹
  have hshift : ∀ n : ℕ, ((q : ℂ) * (n : ℂ) + ((q * k + r : ℕ) : ℂ))⁻¹ = g (k + n) := fun n ↦ by
    simp only [g, Nat.cast_add, Nat.cast_mul]; ring_nf
  simp_rw [hshift]
  have h1 := Finset.sum_range_add g k (N + 1)
  have h2 := Finset.sum_range_add g (N + 1) k
  rw [add_comm k (N + 1)] at h1
  exact (eq_sub_of_add_eq' (h1.symm.trans h2)).trans (by ring)

private lemma partial_sum_inv_linear_neg_shift {q r k N : ℕ} (hk : k ≤ N + 1) (s : ℤ)
    (hs : s = -(q : ℤ) * (k : ℤ) + (r : ℤ)) :
    ∑ n ∈ Finset.range (N + 1), ((q : ℂ) * (n : ℂ) + (s : ℂ))⁻¹ =
      (∑ n ∈ Finset.range k, ((q : ℂ) * (n : ℂ) + (s : ℂ))⁻¹) +
        (∑ t ∈ Finset.range (N + 1), ((q : ℂ) * (t : ℂ) + (r : ℂ))⁻¹) -
        ∑ t ∈ Finset.range k, ((q : ℂ) * ((N + 1 - k + t : ℕ) : ℂ) + (r : ℂ))⁻¹ := by
  let g : ℕ → ℂ := fun t ↦ ((q : ℂ) * (t : ℂ) + (r : ℂ))⁻¹
  have hsplit_lhs :
      ∑ n ∈ Finset.range (N + 1), ((q : ℂ) * (n : ℂ) + (s : ℂ))⁻¹ =
        (∑ n ∈ Finset.range k, ((q : ℂ) * (n : ℂ) + (s : ℂ))⁻¹) +
          ∑ t ∈ Finset.range (N + 1 - k), ((q : ℂ) * ((k + t : ℕ) : ℂ) + (s : ℂ))⁻¹ := by
    conv_lhs => rw [← Nat.add_sub_of_le hk, Finset.sum_range_add]
  have htail_eq :
      ∑ t ∈ Finset.range (N + 1 - k), ((q : ℂ) * ((k + t : ℕ) : ℂ) + (s : ℂ))⁻¹ =
        ∑ t ∈ Finset.range (N + 1 - k), g t := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsC : (s : ℂ) = -(q : ℂ) * (k : ℂ) + (r : ℂ) := by exact_mod_cast hs
    simp only [g, Nat.cast_add, hsC]; ring_nf
  have hsplit_rhs := Finset.sum_range_add g (N + 1 - k) k
  rw [Nat.sub_add_cancel hk] at hsplit_rhs
  rw [hsplit_lhs, htail_eq, eq_sub_of_add_eq hsplit_rhs.symm]; ring

private lemma norm_sum_inv_linear_le {q r k M N₀ : ℕ} (hq : 0 < q) (hr : 1 ≤ r)
    (hM : N₀ ≤ M) (hN₀ : 0 < N₀) :
    ‖∑ t ∈ Finset.range k, ((q : ℂ) * ((M + t : ℕ) : ℂ) + (r : ℂ))⁻¹‖ ≤ (k : ℝ) / (N₀ : ℝ) := by
  have hN₀R : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  calc ‖∑ t ∈ Finset.range k, ((q : ℂ) * ((M + t : ℕ) : ℂ) + (r : ℂ))⁻¹‖
    _ ≤ ∑ t ∈ Finset.range k, ‖((q : ℂ) * ((M + t : ℕ) : ℂ) + (r : ℂ))⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _t ∈ Finset.range k, (N₀ : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hnat : ((q * (M + t) + r : ℕ) : ℂ) =
            (q : ℂ) * ((M + t : ℕ) : ℂ) + (r : ℂ) := by push_cast; rfl
        rw [norm_inv, ← hnat, Complex.norm_natCast]
        refine inv_anti₀ hN₀R ?_
        have hle : N₀ ≤ q * (M + t) + r := by
          have := Nat.le_mul_of_pos_left (M + t) hq; omega
        exact_mod_cast hle
    _ = (k : ℝ) / (N₀ : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]

/-- **Tijdeman shift reduction**: when `0 < q`, `s : Fin m → ℤ` is injective,
`(q : ℤ) * n + s i ≠ 0` for all `n, i`, and `P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)`, the
infinite series `∑' n, P(n) / ∏ i, (q * n + s i)` equals
`tijdemanShift q s A + periodicHarmonicSum f`, where `A = lagrangePartialFractionCoeff q s P`
and `f = tijdemanPeriodicFun q s A`. -/
theorem tsum_eval_div_prod_eq_tijdemanShift_add_periodicHarmonicSum
    {m : ℕ} {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ} (hs : Function.Injective s)
    (hne : ∀ (n : ℕ) (i : Fin m), (q : ℤ) * (n : ℤ) + s i ≠ 0)
    {P : ℂ[X]} (hP : P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)) :
    (∑' n : ℕ, P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) =
      tijdemanShift q s (lagrangePartialFractionCoeff q s P) +
        periodicHarmonicSum (tijdemanPeriodicFun q s (lagrangePartialFractionCoeff q s P)) := by
  let A : Fin m → ℂ := lagrangePartialFractionCoeff q s P
  let f : ℕ → ℂ := tijdemanPeriodicFun q s A
  have hneC : ∀ (n : ℕ) (i : Fin m), (q : ℂ) * (n : ℂ) + (s i : ℂ) ≠ 0 :=
    fun n i h0 ↦ hne n i (by exact_mod_cast h0)
  have hP_deg_lt : P.degree < (m : WithBot ℕ) := by
    rcases eq_or_ne P 0 with rfl | hP0
    · exact WithBot.bot_lt_coe m
    · rw [Polynomial.degree_eq_natDegree hP0]
      exact_mod_cast hP.elim (fun h ↦ absurd h hP0) fun ⟨hm, h⟩ ↦
        Nat.lt_of_le_of_lt h (Nat.sub_lt (Nat.lt_of_lt_of_le two_pos hm) two_pos)
  have hLHS : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
      P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) atTop
      (𝓝 (∑' n : ℕ, P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)))) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      ((summable_eval_div_prod_iff hq hneC P).mpr hP).hasSum.tendsto_sum_nat
  have hf_per : ∀ n, f (n + q) = f n := tijdemanPeriodicFun_add_period q s A
  have hf_mean : ∑ r ∈ Finset.Icc 1 q, f r = 0 := sum_tijdemanPeriodicFun_Icc_eq_zero hq s
    (sum_lagrangePartialFractionCoeff_eq_zero_of_natDegree_le hq hs hP)
  have hblocks_tend : Tendsto (fun N : ℕ ↦ ∑ t ∈ Finset.range (N + 1),
      ∑ r ∈ Finset.Icc 1 q, f r / ((q * t + r : ℕ) : ℂ)) atTop (𝓝 (periodicHarmonicSum f)) := by
    rw [periodicHarmonicSum_eq_tsum_block hq hf_per hf_mean]
    exact (tendsto_add_atTop_iff_nat 1).mpr
      (summable_periodic_block hq hf_mean).hasSum.tendsto_sum_nat
  let C : ℕ := Finset.univ.sup (fun i : Fin m ↦ ((s i - 1) / (q : ℤ)).natAbs)
  let rem : ℕ → Fin m → ℂ := fun N i ↦
    let c : ℤ := (s i - 1) / (q : ℤ); let r : ℕ := ((s i - 1) % (q : ℤ)).toNat + 1
    if c < 0 then -(A i * ∑ t ∈ Finset.range (-c).toNat,
      ((q : ℂ) * ((N + 1 - (-c).toNat + t : ℕ) : ℂ) + (r : ℂ))⁻¹)
    else A i * ∑ t ∈ Finset.range c.toNat, ((q : ℂ) * ((N + 1 + t : ℕ) : ℂ) + (r : ℂ))⁻¹
  have hrem_tend : Tendsto (fun N : ℕ ↦ ∑ i : Fin m, rem N i) atTop (𝓝 0) := by
    let B : ℝ := ∑ i : Fin m, ‖A i‖ * (((s i - 1) / (q : ℤ)).natAbs : ℝ)
    have hden : Tendsto (fun N : ℕ ↦ ((N + 1 - C : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + C, fun _ h ↦ by omega⟩)
    refine squeeze_zero_norm' ?_
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul B)
    rw [eventually_atTop]
    refine ⟨C, fun N hN ↦ ?_⟩
    have hNC_pos : 0 < N + 1 - C := by omega
    calc ‖∑ i : Fin m, rem N i‖
      _ ≤ ∑ i : Fin m, ‖rem N i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ‖A i‖ * (((s i - 1) / (q : ℤ)).natAbs : ℝ) / ((N + 1 - C : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hci_le : ((s i - 1) / (q : ℤ)).natAbs ≤ C :=
            Finset.le_sup (f := fun j : Fin m ↦ ((s j - 1) / (q : ℤ)).natAbs) (Finset.mem_univ i)
          have hr_ge : 1 ≤ ((s i - 1) % (q : ℤ)).toNat + 1 := (int_shift_decomp hq (s i)).1
          dsimp only [rem]
          split_ifs with hneg
          · rw [norm_neg, norm_mul, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have htoNat : (-((s i - 1) / (q : ℤ))).toNat =
                ((s i - 1) / (q : ℤ)).natAbs := by omega
            simpa [htoNat] using norm_sum_inv_linear_le (k := (-((s i - 1) / (q : ℤ))).toNat)
              hq hr_ge (by omega : N + 1 - C ≤ N + 1 - (-((s i - 1) / (q : ℤ))).toNat) hNC_pos
          · rw [norm_mul, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have htoNat : ((s i - 1) / (q : ℤ)).toNat = ((s i - 1) / (q : ℤ)).natAbs := by omega
            simpa [htoNat] using norm_sum_inv_linear_le (k := ((s i - 1) / (q : ℤ)).natAbs)
              hq hr_ge (by omega : N + 1 - C ≤ N + 1) hNC_pos
      _ = B / ((N + 1 - C : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
  have hRHS_tend : Tendsto (fun N : ℕ ↦ tijdemanShift q s A +
      (∑ t ∈ Finset.range (N + 1), ∑ r ∈ Finset.Icc 1 q, f r / ((q * t + r : ℕ) : ℂ)) +
      ∑ i : Fin m, rem N i) atTop (𝓝 (tijdemanShift q s A + periodicHarmonicSum f)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hblocks_tend).add hrem_tend
  have heq_ev : ∀ᶠ N in atTop,
      (∑ n ∈ Finset.range (N + 1),
        P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) =
        tijdemanShift q s A +
          (∑ t ∈ Finset.range (N + 1), ∑ r ∈ Finset.Icc 1 q, f r / ((q * t + r : ℕ) : ℂ)) +
          ∑ i : Fin m, rem N i := by
    rw [eventually_atTop]
    refine ⟨C, fun N hN ↦ ?_⟩
    have hsplit_P : ∑ n ∈ Finset.range (N + 1),
          P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)) =
        ∑ i : Fin m, A i * ∑ n ∈ Finset.range (N + 1), ((q : ℂ) * (n : ℂ) + (s i : ℂ))⁻¹ := by
      have hterm : ∀ n : ℕ, P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)) =
            ∑ i : Fin m, A i * ((q : ℂ) * (n : ℂ) + (s i : ℂ))⁻¹ := fun n ↦ by
        rw [eval_div_prod_eq_sum_lagrangePartialFractionCoeff hq hs hP_deg_lt
          (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hneC n i)]
        simp_rw [div_eq_mul_inv]; rfl
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have hblocks_eq :
        (∑ t ∈ Finset.range (N + 1), ∑ r ∈ Finset.Icc 1 q, f r / ((q * t + r : ℕ) : ℂ)) =
          ∑ i : Fin m, A i * ∑ t ∈ Finset.range (N + 1),
            ((q : ℂ) * (t : ℂ) + ((((s i - 1) % (q : ℤ)).toNat + 1 : ℕ) : ℂ))⁻¹ := by
      have hinner : ∀ t : ℕ, (∑ r₀ ∈ Finset.Icc 1 q, f r₀ / ((q * t + r₀ : ℕ) : ℂ)) =
          ∑ i : Fin m, A i *
            ((q : ℂ) * (t : ℂ) + ((((s i - 1) % (q : ℤ)).toNat + 1 : ℕ) : ℂ))⁻¹ := fun t ↦ by
        simp_rw [f, tijdemanPeriodicFun_def, Finset.sum_div]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        obtain ⟨hr1, hrq, _⟩ := int_shift_decomp hq (s i)
        let r₀ : ℕ := ((s i - 1) % (q : ℤ)).toNat + 1
        rw [Finset.sum_eq_single r₀]
        · rw [ite_eq_left_iff.mpr fun hne ↦
            absurd ((int_emod_eq_int_emod_iff_res hq (s i) hr1 hrq).mpr rfl) hne, div_eq_mul_inv]
          dsimp only [r₀]; push_cast; rfl
        · intro r' hr' hne_r
          rcases Finset.mem_Icc.mp hr' with ⟨h1, hq'⟩
          rw [ite_eq_right_iff.mpr fun heq ↦ absurd
            ((int_emod_eq_int_emod_iff_res hq (s i) h1 hq').mp heq).symm hne_r, zero_div]
        · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨hr1, hrq⟩) hnot
      simp_rw [hinner]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hsplit_P, hblocks_eq, tijdemanShift_def]; simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨_, _, hs_eq⟩ := int_shift_decomp hq (s i)
    have hci_le : ((s i - 1) / (q : ℤ)).natAbs ≤ N := le_trans
      (Finset.le_sup (f := fun j : Fin m ↦ ((s j - 1) / (q : ℤ)).natAbs) (Finset.mem_univ i)) hN
    dsimp only [rem]
    split_ifs with hneg
    · have hk : (-((s i - 1) / (q : ℤ))).toNat ≤ N + 1 := by omega
      have hs_neg : s i = -(q : ℤ) * (((-((s i - 1) / (q : ℤ))).toNat : ℕ) : ℤ) +
          ((((s i - 1) % (q : ℤ)).toNat + 1 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (by omega)]; linarith
      rw [partial_sum_inv_linear_neg_shift hk (s i) hs_neg]; ring
    · have hk : ((s i - 1) / (q : ℤ)).toNat = (s i - 1) / (q : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      have hsi_nat : s i = ((q * ((s i - 1) / (q : ℤ)).toNat +
          (((s i - 1) % (q : ℤ)).toNat + 1) : ℕ) : ℤ) := by push_cast; rw [hk]; exact hs_eq
      have hcast_eq : ∀ n : ℕ, ((q : ℂ) * (n : ℂ) + (s i : ℂ))⁻¹ =
          ((q : ℂ) * (n : ℂ) + ((q * ((s i - 1) / (q : ℤ)).toNat +
            (((s i - 1) % (q : ℤ)).toNat + 1) : ℕ) : ℂ))⁻¹ := fun n ↦ by
        conv_lhs => rw [hsi_nat, Int.cast_natCast]
      conv_lhs => rw [Finset.sum_congr rfl fun n _ ↦ hcast_eq n]
      rw [partial_sum_inv_linear_nonneg_shift]; ring
  exact tendsto_nhds_unique hLHS (hRHS_tend.congr' (heq_ev.mono fun _ h ↦ h.symm))

/-- Specialization of Tijdeman shift reduction when `q = 1`: the periodic harmonic sum vanishes
identically, so the series equals `tijdemanShift 1 s (lagrangePartialFractionCoeff 1 s P)`. -/
theorem tsum_eval_div_prod_eq_tijdemanShift_of_one
    {m : ℕ} {s : Fin m → ℤ} (hs : Function.Injective s)
    (hne : ∀ (n : ℕ) (i : Fin m), (n : ℤ) + s i ≠ 0)
    {P : ℂ[X]} (hP : P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)) :
    (∑' n : ℕ, P.eval (n : ℂ) / ∏ i : Fin m, ((n : ℂ) + (s i : ℂ))) =
      tijdemanShift 1 s (lagrangePartialFractionCoeff 1 s P) := by
  have hne1 : ∀ (n : ℕ) (i : Fin m), (1 : ℤ) * (n : ℤ) + s i ≠ 0 :=
    fun n i ↦ by simpa using hne n i
  have hmain := tsum_eval_div_prod_eq_tijdemanShift_add_periodicHarmonicSum
    (by omega : 0 < 1) hs hne1 hP
  have hA0 : ∑ i : Fin m, lagrangePartialFractionCoeff 1 s P i = 0 :=
    sum_lagrangePartialFractionCoeff_eq_zero_of_natDegree_le (by omega : 0 < 1) hs hP
  have hf0 : periodicHarmonicSum (tijdemanPeriodicFun 1 s (lagrangePartialFractionCoeff 1 s P)) =
      0 := by
    rw [periodicHarmonicSum_congr (fun n _ ↦ tijdemanPeriodicFun_one s hA0 n),
      periodicHarmonicSum_zero]
  simpa [hf0] using hmain

/-- Specialization of Tijdeman shift reduction when `1 ≤ s i ≤ q` for all `i`: the Tijdeman
shift vanishes and the series equals `periodicHarmonicSum f`. -/
theorem tsum_eval_div_prod_eq_periodicHarmonicSum_of_mem_Icc
    {m : ℕ} {q : ℕ} (hq : 0 < q) {s : Fin m → ℤ} (hs : Function.Injective s)
    (hs_range : ∀ i, 1 ≤ s i ∧ s i ≤ (q : ℤ))
    {P : ℂ[X]} (hP : P = 0 ∨ (2 ≤ m ∧ P.natDegree ≤ m - 2)) :
    (∑' n : ℕ, P.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) =
      periodicHarmonicSum (tijdemanPeriodicFun q s (lagrangePartialFractionCoeff q s P)) := by
  have hne : ∀ (n : ℕ) (i : Fin m), (q : ℤ) * (n : ℤ) + s i ≠ 0 := fun n i ↦ by
    have := (hs_range i).1; nlinarith
  rw [tsum_eval_div_prod_eq_tijdemanShift_add_periodicHarmonicSum hq hs hne hP,
    tijdemanShift_eq_zero_of_mem_Icc hs_range, zero_add]

/-! ### Adhikari–Saradha–Shorey–Tijdeman Theorem (2001) -/

private lemma transcendental_add_algebraic {A S : ℂ} (hA : IsAlgebraic ℚ A)
    (hS : Transcendental ℚ S) : Transcendental ℚ (A + S) := fun hAS ↦
  hS ((show S = (A + S) - A by ring) ▸ hAS.sub hA)

private lemma periodicHarmonicSum_eq_zero_of_period_one {f : ℕ → ℂ}
    (hper : ∀ n, f (n + 1) = f n) (hmean : ∑ r ∈ Finset.Icc 1 1, f r = 0) :
    periodicHarmonicSum f = 0 := by
  have hzero : ∀ n : ℕ, 1 ≤ n → f n = 0 := fun n hn ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction k with
    | zero => simpa using hmean
    | succ k ih => simpa [Nat.add_assoc, hper] using ih
  rw [periodicHarmonicSum_congr hzero, periodicHarmonicSum_zero]

private lemma exists_tijdeman_decomp_of_scaled_prod
    {P : ℂ[X]} (hP : ∀ k, IsAlgebraic ℚ (P.coeff k))
    {Q : ℚ[X]} {c : ℚ} {q : ℕ} {s : Fin Q.natDegree → ℤ}
    (hc : c ≠ 0) (hq : 0 < q) (hs : Function.Injective s)
    (hne : ∀ (n : ℕ) (i : Fin Q.natDegree), (q : ℤ) * (n : ℤ) + s i ≠ 0)
    (hQ_eq : Q = Polynomial.C (c / (q : ℚ) ^ Q.natDegree) *
      ∏ i : Fin Q.natDegree, (Polynomial.C (q : ℚ) * Polynomial.X + Polynomial.C (s i : ℚ)))
    (hsum : Summable (fun n : ℕ ↦ P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ))) :
    ∃ (A : ℂ) (f : ℕ → ℂ),
      IsAlgebraic ℚ A ∧
      ((∀ k, P.coeff k ∈ Set.range (algebraMap ℚ ℂ)) → A ∈ Set.range (algebraMap ℚ ℂ)) ∧
      (∀ n, f (n + q) = f n) ∧
      (∑ r ∈ Finset.Icc 1 q, f r = 0) ∧
      (∀ r, IsAlgebraic ℚ (f r)) ∧
      ((∀ i, 1 ≤ s i ∧ s i ≤ (q : ℤ)) → A = 0) ∧
      (∑' n : ℕ, P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ)) = A + periodicHarmonicSum f := by
  let m : ℕ := Q.natDegree
  let α : ℚ := (q : ℚ) ^ m / c
  let Ptilde : ℂ[X] := Polynomial.C (α : ℂ) * P
  have hneC : ∀ (n : ℕ) (i : Fin m), (q : ℂ) * (n : ℂ) + (s i : ℂ) ≠ 0 :=
    fun n i h0 ↦ hne n i (by exact_mod_cast h0)
  have hterm_eq : ∀ n : ℕ,
      P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ) =
        Ptilde.eval (n : ℂ) / ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)) := fun n ↦ by
    have hQn : ((Q.eval (n : ℚ) : ℚ) : ℂ) =
        ((c / (q : ℚ) ^ m : ℚ) : ℂ) * ∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ)) := by
      conv_lhs => rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      push_cast; congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hQn]; dsimp only [Ptilde, α]
    rw [Polynomial.eval_mul, Polynomial.eval_C]; push_cast
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hprod_ne : (∏ i : Fin m, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hneC n i
    field_simp [hcC, hqC, hprod_ne]
  have hdeg : Ptilde = 0 ∨ (2 ≤ m ∧ Ptilde.natDegree ≤ m - 2) :=
    (summable_eval_div_prod_iff hq hneC Ptilde).mp (hsum.congr hterm_eq)
  let B : Fin m → ℂ := lagrangePartialFractionCoeff q s Ptilde
  let A : ℂ := tijdemanShift q s B
  let f : ℕ → ℂ := tijdemanPeriodicFun q s B
  have hPtilde_alg : ∀ k, IsAlgebraic ℚ (Ptilde.coeff k) := fun k ↦ by
    dsimp only [Ptilde]; rw [Polynomial.coeff_C_mul]; exact (isAlgebraic_ratCast ℚ α).mul (hP k)
  have hB_alg : ∀ i, IsAlgebraic ℚ (B i) :=
    fun i ↦ isAlgebraic_lagrangePartialFractionCoeff hPtilde_alg i
  have hPtilde_lt : Ptilde.degree < (m : WithBot ℕ) := by
    rcases eq_or_ne Ptilde 0 with h0 | h0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0]
      exact_mod_cast hdeg.elim (fun h ↦ absurd h h0) fun ⟨hm, h⟩ ↦
        Nat.lt_of_le_of_lt h (Nat.sub_lt (Nat.lt_of_lt_of_le two_pos hm) two_pos)
  have hA_rat : (∀ k, P.coeff k ∈ Set.range (algebraMap ℚ ℂ)) →
      A ∈ Set.range (algebraMap ℚ ℂ) := fun hPrat ↦ by
    have hL₂_bot : IntermediateField.adjoin ℚ (Set.range Ptilde.coeff) = ⊥ := by
      rw [eq_bot_iff, IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      rcases hPrat k with ⟨qk, hqk⟩
      rw [show Ptilde.coeff k = algebraMap ℚ ℂ (α * qk) from by
        dsimp only [Ptilde]; rw [Polynomial.coeff_C_mul, ← hqk, map_mul]; rfl]
      exact (⊥ : IntermediateField ℚ ℂ).algebraMap_mem (α * qk)
    have hA_bot : A ∈ (⊥ : IntermediateField ℚ ℂ) := by
      rw [← hL₂_bot, ← adjoin_range_lagrangePartialFractionCoeff_eq hq hs hPtilde_lt]
      exact tijdemanShift_mem_adjoin q s B
    simpa [IntermediateField.mem_bot] using hA_bot
  refine ⟨A, f, isAlgebraic_tijdemanShift q s hB_alg, hA_rat,
    tijdemanPeriodicFun_add_period q s B,
    sum_tijdemanPeriodicFun_Icc_eq_zero hq s
      (sum_lagrangePartialFractionCoeff_eq_zero_of_natDegree_le hq hs hdeg),
    fun r ↦ isAlgebraic_tijdemanPeriodicFun q s hB_alg r,
    fun hs_Icc ↦ tijdemanShift_eq_zero_of_mem_Icc hs_Icc B, ?_⟩
  simp_rw [hterm_eq]
  exact tsum_eval_div_prod_eq_tijdemanShift_add_periodicHarmonicSum hq hs hne hdeg

/-- **Adhikari–Saradha–Shorey–Tijdeman Theorem (2001), Part (a)**: if `P ∈ ℂ[X]` has algebraic
coefficients over `ℚ`, `Q ∈ ℚ[X]` is a reduced rational denominator (`IsReducedRationalDenom Q`),
and `∑ n, P(n)/Q(n)` converges, then `∑' n, P(n)/Q(n)` is either `0` or transcendental over
`ℚ`. -/
theorem eq_zero_or_transcendental_tsum_div_of_isReducedRationalDenom
    {P : ℂ[X]} (hP : ∀ k, IsAlgebraic ℚ (P.coeff k))
    {Q : ℚ[X]} (hQ : IsReducedRationalDenom Q)
    (hsum : Summable (fun n : ℕ ↦ P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ))) :
    (∑' n : ℕ, P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ)) = 0 ∨
      Transcendental ℚ (∑' n : ℕ, P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ)) := by
  obtain ⟨c, q, sN, hc, hq, hsN_inj, hsN_range, hQ_eq⟩ := hQ.exists_scaled_prod
  let s : Fin Q.natDegree → ℤ := fun i ↦ (sN i : ℤ)
  have hs_Icc : ∀ i, 1 ≤ s i ∧ s i ≤ (q : ℤ) := fun i ↦ by
    have := hsN_range i; dsimp only [s]; omega
  have hQ_eq' : Q = Polynomial.C (c / (q : ℚ) ^ Q.natDegree) *
      ∏ i : Fin Q.natDegree, (Polynomial.C (q : ℚ) * Polynomial.X + Polynomial.C (s i : ℚ)) := by
    convert hQ_eq using 2
  have hne : ∀ (n : ℕ) (i : Fin Q.natDegree), (q : ℤ) * (n : ℤ) + s i ≠ 0 := fun n i ↦ by
    have hqn : (0 : ℤ) ≤ (q : ℤ) * (n : ℤ) :=
      mul_nonneg (Int.natCast_nonneg q) (Int.natCast_nonneg n)
    have hsi : 1 ≤ s i := (hs_Icc i).1
    dsimp only [s] at hsi ⊢; omega
  obtain ⟨A, f, _, _, hf_per, hf_mean, hf_alg, hA0, hT_eq⟩ :=
    exists_tijdeman_decomp_of_scaled_prod hP hc hq (fun i j hij ↦ hsN_inj (Int.ofNat.inj hij))
      hne hQ_eq' hsum
  rw [hA0 hs_Icc, zero_add] at hT_eq; rw [hT_eq]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq1
  · exact Or.inl (periodicHarmonicSum_eq_zero_of_period_one hf_per hf_mean)
  · exact eq_zero_or_transcendental_periodicHarmonicSum hq1 hf_per hf_mean (fun a _ ↦ hf_alg a)

/-- **Adhikari–Saradha–Shorey–Tijdeman Theorem (2001), Part (b)**: if `P ∈ ℂ[X]` has algebraic
coefficients over `ℚ`, `Q ∈ ℚ[X]` has only simple rational zeros none of which lies in `ℕ`, and
`T = ∑' n, P(n)/Q(n)` converges, then `T = A + S(q, f)` for an explicit algebraic number `A`
(rational whenever `P` has rational coefficients) and a `q`-periodic mean-zero algebraic-valued
function `f`; consequently `T = A` or `Transcendental ℚ T`. -/
theorem exists_tijdeman_decomp_tsum_div_of_squarefree_splits
    {P : ℂ[X]} (hP : ∀ k, IsAlgebraic ℚ (P.coeff k))
    {Q : ℚ[X]} (hQ0 : Q ≠ 0) (hQsq : Squarefree Q) (hQsp : Q.Splits)
    (hQnat : ∀ n : ℕ, ¬ Q.IsRoot (n : ℚ))
    (hsum : Summable (fun n : ℕ ↦ P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ))) :
    ∃ (A : ℂ) (q : ℕ) (f : ℕ → ℂ),
      IsAlgebraic ℚ A ∧
      ((∀ k, P.coeff k ∈ Set.range (algebraMap ℚ ℂ)) → A ∈ Set.range (algebraMap ℚ ℂ)) ∧
      0 < q ∧
      (∀ n, f (n + q) = f n) ∧
      (∑ r ∈ Finset.Icc 1 q, f r = 0) ∧
      (∀ r, IsAlgebraic ℚ (f r)) ∧
      (∑' n : ℕ, P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ)) = A + periodicHarmonicSum f ∧
      ((∑' n : ℕ, P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ)) = A ∨
        Transcendental ℚ (∑' n : ℕ, P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ))) := by
  obtain ⟨c, q, s, hc, hq, hs_inj, hs_root, hQ_eq⟩ :=
    exists_scaled_prod_int_of_squarefree_of_splits hQ0 hQsq hQsp
  have hne : ∀ (n : ℕ) (i : Fin Q.natDegree), (q : ℤ) * (n : ℤ) + s i ≠ 0 := by
    intro n i h0
    have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hrat : (n : ℚ) = -(s i : ℚ) / (q : ℚ) := by
      have h0Q : (q : ℚ) * (n : ℚ) + (s i : ℚ) = 0 := by exact_mod_cast h0
      field_simp [hqQ]; linarith
    exact hQnat n (hrat ▸ hs_root i)
  obtain ⟨A, f, hA_alg, hA_rat, hf_per, hf_mean, hf_alg, _, hT_eq⟩ :=
    exists_tijdeman_decomp_of_scaled_prod hP hc hq hs_inj hne hQ_eq hsum
  refine ⟨A, q, f, hA_alg, hA_rat, hq, hf_per, hf_mean, hf_alg, hT_eq, ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq) with rfl | hq1
  · exact Or.inl
      (by rw [hT_eq, periodicHarmonicSum_eq_zero_of_period_one hf_per hf_mean, add_zero])
  · rcases eq_zero_or_transcendental_periodicHarmonicSum hq1 hf_per hf_mean
        (fun a _ ↦ hf_alg a) with hS0 | hStr
    · exact Or.inl (by rw [hT_eq, hS0, add_zero])
    · exact Or.inr (hT_eq ▸ transcendental_add_algebraic hA_alg hStr)

end PaperLib.NumberTheory

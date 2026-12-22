module

public import PaperLib.Combinatorics.CubicalComplex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Finset.NatAntidiagonal

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Cubical `f`-Polynomials, Hetyei's Short Cubical `h`-Vector, and Product Multiplicativity

This module defines the enumerative polynomial invariants of combinatorial cubical complexes
`CubicalComplex ι` over arbitrary coordinate index types `ι`: the cubical `f`-polynomial, Hetyei's
short cubical `h`-polynomial and `h`-numbers, coface alternating Euler sums, and Eulerian cubical
`d`-manifolds. It establishes modular lattice valuations, closed forms on cubes and cube
boundaries, binomial face-count reconstruction, and multiplicativity across Cartesian products
`CubicalComplex.prod`.

## Main declarations

- `CubicalComplex.fPolynomial`: cubical `f`-polynomial `∑ᶠ c : K.Cell, X ^ c.1.dim` in `ℤ[X]`,
  together with coefficient extraction, Euler characteristic and cardinality evaluations, lattice
  valuation, and closed forms on cubes and cube boundaries.
- `CubicalComplex.shortCubicalHPolynomial`, `CubicalComplex.shortCubicalHNumber`: Hetyei's short
  cubical `h`-polynomial and `h`-numbers at dimension parameter `d`, endpoint evaluations, constant
  cube formula `(2 : ℤ[X]) ^ c.dim`, binomial reconstruction of `2 ^ k * K.faceCount k`, and
  product multiplicativity across `CubicalComplex.prod`.
- `CubicalComplex.cofaceEulerSum`, `CubicalComplex.IsEulerianCubicalManifold`: coface alternating
  Euler sums and Eulerian cubical `d`-manifolds, together with empty-complex and finite-filter
  unfolding APIs.
-/

@[expose] public section

namespace CubicalComplex

open Polynomial

/-! ### 1. Cubical `f`-polynomials, short cubical `h`-polynomials, and Eulerian manifolds -/

section Definitions

variable {ι : Type*}

private lemma coeff_C_mul_X_add_C_pow (a b : ℤ) (n m : ℕ) :
    ((C a * X + C b) ^ n).coeff m =
      if m ≤ n then a ^ m * b ^ (n - m) * (n.choose m : ℤ) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((C a * X) ^ k * C b ^ (n - k) * (n.choose k : ℤ[X]))).coeff m =
        if m = k then a ^ k * b ^ (n - k) * (n.choose k : ℤ) else 0 := by
    intro k _
    have heq : (C a * X) ^ k * C b ^ (n - k) * (n.choose k : ℤ[X]) =
        C (a ^ k * b ^ (n - k) * (n.choose k : ℤ)) * X ^ k := by
      rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast]
      simp only [map_mul]
      ring
    rw [heq, coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ≤ n
  · rw [Finset.sum_eq_single m (fun k _ hkm ↦ ite_eq_right hkm.symm)
      (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem), ite_eq_left rfl,
      ite_eq_left hm]
  · rw [ite_eq_right hm, Finset.sum_eq_zero fun k hk ↦ ite_eq_right ?_]
    have := Finset.mem_range.mp hk
    omega

private lemma coeff_one_sub_X_pow (n m : ℕ) :
    ((1 - X : ℤ[X]) ^ n).coeff m =
      if m ≤ n then (-1 : ℤ) ^ m * (n.choose m : ℤ) else 0 := by
  have heq : (1 - X : ℤ[X]) = C (-1) * X + C 1 := by simp [sub_eq_add_neg, add_comm]
  rw [heq, coeff_C_mul_X_add_C_pow, one_pow, mul_one]

private lemma coeff_one_add_X_pow (n m : ℕ) :
    ((1 + X : ℤ[X]) ^ n).coeff m =
      if m ≤ n then (n.choose m : ℤ) else 0 := by
  have heq : (1 + X : ℤ[X]) = C 1 * X + C 1 := by simp [add_comm]
  rw [heq, coeff_C_mul_X_add_C_pow, one_pow, one_pow, mul_one, one_mul]

private lemma sum_toFinset_of_dim_eq_sum_faceCount {M : Type*} [AddCommMonoid M]
    {K : CubicalComplex ι} (hK : K.cells.Finite) {d : ℕ} (hd : ∀ c ∈ K, c.dim ≤ d)
    (g : ℕ → M) :
    ∑ c ∈ hK.toFinset, g c.dim = ∑ k ∈ Finset.range (d + 1), K.faceCount k • g k := by
  classical
  have hmaps : ∀ c ∈ hK.toFinset, c.dim ∈ Finset.range (d + 1) := fun c hc ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hd c (hK.mem_toFinset.mp hc)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [faceCount_eq_card_filter hK k, Finset.sum_congr rfl (fun c hc ↦ by
    rw [(Finset.mem_filter.mp hc).2]), Finset.sum_const]

/-- The cubical `f`-polynomial `F_K(X) = ∑ᶠ c : K.Cell, X ^ c.1.dim` in `ℤ[X]` (taking value `0`
when `K` has infinitely many cells). -/
noncomputable def fPolynomial (K : CubicalComplex ι) : ℤ[X] :=
  ∑ᶠ c : K.Cell, (X : ℤ[X]) ^ c.val.dim

/-- Definitional expansion of `CubicalComplex.fPolynomial`. -/
lemma fPolynomial_def (K : CubicalComplex ι) :
    K.fPolynomial = ∑ᶠ c : K.Cell, (X : ℤ[X]) ^ c.val.dim := rfl

/-- The empty cubical complex `⊥` has `f`-polynomial `0`. -/
@[simp] theorem fPolynomial_bot : (⊥ : CubicalComplex ι).fPolynomial = 0 := by
  have : IsEmpty (⊥ : CubicalComplex ι).Cell := ⟨fun c ↦ c.property⟩
  exact finsum_of_isEmpty _

/-- For a finite cubical complex `K`, `K.fPolynomial` equals the finite sum of `X ^ c.dim` over
`hK.toFinset`. -/
theorem fPolynomial_eq_sum_toFinset {K : CubicalComplex ι} (hK : K.cells.Finite) :
    K.fPolynomial = ∑ c ∈ hK.toFinset, (X : ℤ[X]) ^ c.dim := by
  classical
  let _ : Fintype K.Cell := hK.fintype
  rw [fPolynomial_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun (c : K.Cell) _ ↦ c.val)
    (fun c _ ↦ hK.mem_toFinset.mpr c.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, hK.mem_toFinset.mp hc⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- When `K` has infinitely many cells, `K.fPolynomial` vanishes because every summand `X ^ c.1.dim`
is nonzero in `ℤ[X]`. -/
theorem fPolynomial_eq_zero_of_infinite {K : CubicalComplex ι} (hK : ¬ K.cells.Finite) :
    K.fPolynomial = 0 := by
  have : Infinite K.Cell := Set.infinite_coe_iff.mpr hK
  have hsupp : Function.support (fun c : K.Cell ↦ (X : ℤ[X]) ^ c.val.dim) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ pow_ne_zero _ X_ne_zero
  rw [fPolynomial_def, finsum_of_infinite_support (hsupp ▸ Set.infinite_univ)]

/-- Hetyei's short cubical `h`-polynomial of `K` at dimension parameter `d`:
`∑ k ∈ Finset.range (d + 1), (K.faceCount k : ℤ) • ((2 * X) ^ k * (1 - X) ^ (d - k))`. -/
noncomputable def shortCubicalHPolynomial (K : CubicalComplex ι) (d : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (d + 1), (K.faceCount k : ℤ) • ((2 * X : ℤ[X]) ^ k * (1 - X : ℤ[X]) ^ (d - k))

/-- Definitional expansion of `CubicalComplex.shortCubicalHPolynomial`. -/
lemma shortCubicalHPolynomial_def (K : CubicalComplex ι) (d : ℕ) :
    K.shortCubicalHPolynomial d =
      ∑ k ∈ Finset.range (d + 1),
        (K.faceCount k : ℤ) • ((2 * X : ℤ[X]) ^ k * (1 - X : ℤ[X]) ^ (d - k)) := rfl

/-- The empty cubical complex `⊥` has short cubical `h`-polynomial `0`. -/
@[simp] theorem shortCubicalHPolynomial_bot (d : ℕ) :
    (⊥ : CubicalComplex ι).shortCubicalHPolynomial d = 0 := by
  simp [shortCubicalHPolynomial_def]

/-- Hetyei's `i`-th short cubical `h`-number `h^{\mathrm{sc}}_{K, d}(i)`, defined as the
coefficient of `X ^ i` in `K.shortCubicalHPolynomial d`. -/
noncomputable def shortCubicalHNumber (K : CubicalComplex ι) (d i : ℕ) : ℤ :=
  (K.shortCubicalHPolynomial d).coeff i

/-- Definitional expansion of `CubicalComplex.shortCubicalHNumber`. -/
lemma shortCubicalHNumber_def (K : CubicalComplex ι) (d i : ℕ) :
    K.shortCubicalHNumber d i = (K.shortCubicalHPolynomial d).coeff i := rfl

/-- All short cubical `h`-numbers of the empty cubical complex `⊥` vanish. -/
@[simp] theorem shortCubicalHNumber_bot (d i : ℕ) :
    (⊥ : CubicalComplex ι).shortCubicalHNumber d i = 0 := by
  simp [shortCubicalHNumber_def]

private lemma shortCubicalHPolynomial_summand_eq (K : CubicalComplex ι) (d k : ℕ) :
    (K.faceCount k : ℤ) • ((2 * X : ℤ[X]) ^ k * (1 - X : ℤ[X]) ^ (d - k)) =
      C ((K.faceCount k : ℤ) * (2 : ℤ) ^ k) * (X ^ k * (1 - X : ℤ[X]) ^ (d - k)) := by
  rw [natCast_zsmul, nsmul_eq_mul, mul_pow, map_mul, C_eq_natCast, map_pow, map_ofNat]
  ring

/-- Above degree `d`, every short cubical `h`-number `K.shortCubicalHNumber d i` (`d < i`) is `0`.
-/
theorem shortCubicalHNumber_eq_zero_of_lt {K : CubicalComplex ι} {d i : ℕ} (hdi : d < i) :
    K.shortCubicalHNumber d i = 0 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_def, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [shortCubicalHPolynomial_summand_eq, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_left (hkd.trans hdi.le), coeff_one_sub_X_pow, ite_eq_right (by omega), mul_zero]

/-- Monomial expansion of Hetyei's short cubical `h`-polynomial over `0 ≤ i ≤ d`. -/
theorem shortCubicalHPolynomial_eq_sum (K : CubicalComplex ι) (d : ℕ) :
    K.shortCubicalHPolynomial d =
      ∑ i ∈ Finset.range (d + 1), C (K.shortCubicalHNumber d i) * X ^ i := by
  ext i
  rw [← shortCubicalHNumber_def, finsetSum_coeff]
  by_cases hi : i ≤ d
  · rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [coeff_C_mul, coeff_X_pow, ite_eq_right hji.symm, mul_zero])
      (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hmem),
      coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · rw [shortCubicalHNumber_eq_zero_of_lt (Nat.lt_of_not_ge hi), Finset.sum_eq_zero]
    intro j hj
    have hij : i ≠ j := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right hij, mul_zero]

/-- The coface Euler sum `∑ᶠ e : {e // e ∈ K ∧ c ≤ e}, (-1) ^ e.1.dim` of `K` above a subcube `c`.
-/
noncomputable def cofaceEulerSum (K : CubicalComplex ι) (c : Subcube ι) : ℤ :=
  ∑ᶠ e : {e : Subcube ι // e ∈ K ∧ c ≤ e}, (-1 : ℤ) ^ e.val.dim

/-- Definitional expansion of `CubicalComplex.cofaceEulerSum`. -/
lemma cofaceEulerSum_def (K : CubicalComplex ι) (c : Subcube ι) :
    K.cofaceEulerSum c = ∑ᶠ e : {e : Subcube ι // e ∈ K ∧ c ≤ e}, (-1 : ℤ) ^ e.val.dim := rfl

/-- Every coface Euler sum in the empty cubical complex `⊥` vanishes. -/
@[simp] theorem cofaceEulerSum_bot (c : Subcube ι) :
    (⊥ : CubicalComplex ι).cofaceEulerSum c = 0 := by
  have : IsEmpty {e : Subcube ι // e ∈ (⊥ : CubicalComplex ι) ∧ c ≤ e} := ⟨fun e ↦ e.property.1⟩
  exact finsum_of_isEmpty _

/-- For a finite cubical complex `K`, `K.cofaceEulerSum c` equals the alternating dimension sum over
the cofaces `{e ∈ hK.toFinset | c ≤ e}` (with respect to any `DecidablePred` instance). -/
theorem cofaceEulerSum_eq_sum_filter {K : CubicalComplex ι} (hK : K.cells.Finite) (c : Subcube ι)
    [DecidablePred (fun e : Subcube ι ↦ c ≤ e)] :
    K.cofaceEulerSum c = ∑ e ∈ hK.toFinset.filter (fun e ↦ c ≤ e), (-1 : ℤ) ^ e.dim := by
  have hfin : {e : Subcube ι | e ∈ K ∧ c ≤ e}.Finite := hK.subset fun _ h ↦ h.1
  let _ : Fintype {e : Subcube ι // e ∈ K ∧ c ≤ e} := hfin.fintype
  rw [cofaceEulerSum_def, finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun (e : {e : Subcube ι // e ∈ K ∧ c ≤ e}) _ ↦ e.val)
    (fun e _ ↦ Finset.mem_filter.mpr ⟨hK.mem_toFinset.mpr e.property.1, e.property.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦
      let ⟨heK, hce⟩ := Finset.mem_filter.mp he
      ⟨⟨e, hK.mem_toFinset.mp heK, hce⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- A cubical complex `K` is an Eulerian cubical `d`-manifold if `K` has finitely many cells, is
nonempty (`K ≠ ⊥`), has all cell dimensions bounded by `d`, and satisfies
`K.cofaceEulerSum c = (-1) ^ d` for every cell `c ∈ K`. -/
def IsEulerianCubicalManifold (K : CubicalComplex ι) (d : ℕ) : Prop :=
  K.cells.Finite ∧ K ≠ ⊥ ∧ (∀ c ∈ K, c.dim ≤ d) ∧ ∀ c ∈ K, K.cofaceEulerSum c = (-1 : ℤ) ^ d

/-- Definitional expansion of `CubicalComplex.IsEulerianCubicalManifold`. -/
lemma isEulerianCubicalManifold_def (K : CubicalComplex ι) (d : ℕ) :
    K.IsEulerianCubicalManifold d =
      (K.cells.Finite ∧ K ≠ ⊥ ∧ (∀ c ∈ K, c.dim ≤ d) ∧
        ∀ c ∈ K, K.cofaceEulerSum c = (-1 : ℤ) ^ d) := rfl

/-- Unfolding equivalence for `CubicalComplex.IsEulerianCubicalManifold`. -/
theorem isEulerianCubicalManifold_iff {K : CubicalComplex ι} {d : ℕ} :
    K.IsEulerianCubicalManifold d ↔
      K.cells.Finite ∧ K ≠ ⊥ ∧ (∀ c ∈ K, c.dim ≤ d) ∧
        ∀ c ∈ K, K.cofaceEulerSum c = (-1 : ℤ) ^ d := Iff.rfl

/-- The empty cubical complex `⊥` is never an Eulerian cubical `d`-manifold. -/
@[simp] theorem not_isEulerianCubicalManifold_bot (d : ℕ) :
    ¬ (⊥ : CubicalComplex ι).IsEulerianCubicalManifold d :=
  fun h ↦ h.2.1 rfl

end Definitions

/-! ### 2. Valuation, cube formulas, binomial reconstruction, and product multiplicativity -/

section ValuationAndReconstruction

variable {ι : Type*}

/-- Join `K ⊔ L` of two finite cubical complexes has finitely many cells. -/
theorem Finite.cells_sup {K L : CubicalComplex ι}
    (hK : K.cells.Finite) (hL : L.cells.Finite) : (K ⊔ L).cells.Finite := by
  rw [CubicalComplex.cells_sup]
  exact hK.union hL

/-- Meet `K ⊓ L` of a finite cubical complex on the left with any cubical complex is finite. -/
theorem Finite.cells_inf_left {K : CubicalComplex ι} (hK : K.cells.Finite)
    (L : CubicalComplex ι) : (K ⊓ L).cells.Finite := by
  rw [CubicalComplex.cells_inf]
  exact hK.subset Set.inter_subset_left

/-- Meet `K ⊓ L` of any cubical complex with a finite cubical complex on the right is finite. -/
theorem Finite.cells_inf_right (K : CubicalComplex ι)
    {L : CubicalComplex ι} (hL : L.cells.Finite) : (K ⊓ L).cells.Finite := by
  rw [CubicalComplex.cells_inf]
  exact hL.subset Set.inter_subset_right

/-- For a finite cubical complex `K`, the `k`-th coefficient of `K.fPolynomial` equals
`K.faceCount k`. -/
theorem coeff_fPolynomial {K : CubicalComplex ι} (hK : K.cells.Finite) (k : ℕ) :
    K.fPolynomial.coeff k = K.faceCount k := by
  classical
  rw [fPolynomial_eq_sum_toFinset hK, finsetSum_coeff]
  simp_rw [coeff_X_pow]
  rw [Finset.sum_boole, faceCount_eq_card_filter hK k]
  congr 2
  ext c
  simp only [Finset.mem_filter, eq_comm]

/-- For a finite cubical complex `K` with cell dimensions bounded by `d`, `K.fPolynomial` expands
as `∑ k ∈ Finset.range (d + 1), C (K.faceCount k : ℤ) * X ^ k`. -/
theorem fPolynomial_eq_sum_faceCount {K : CubicalComplex ι} (hK : K.cells.Finite) {d : ℕ}
    (hd : ∀ c ∈ K, c.dim ≤ d) :
    K.fPolynomial = ∑ k ∈ Finset.range (d + 1), C (K.faceCount k : ℤ) * X ^ k := by
  rw [fPolynomial_eq_sum_toFinset hK,
    sum_toFinset_of_dim_eq_sum_faceCount hK hd (fun k ↦ (X : ℤ[X]) ^ k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nsmul_eq_mul, C_eq_natCast]

/-- When `K` has infinitely many cells, `K.eulerChar` vanishes because every summand
`(-1) ^ c.1.dim` is nonzero. -/
theorem eulerChar_eq_zero_of_infinite {K : CubicalComplex ι} (hK : ¬ K.cells.Finite) :
    K.eulerChar = 0 := by
  have : Infinite K.Cell := Set.infinite_coe_iff.mpr hK
  have hsupp : Function.support (fun c : K.Cell ↦ (-1 : ℤ) ^ c.val.dim) = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ pow_ne_zero _ (by decide)
  rw [eulerChar_def, finsum_of_infinite_support (hsupp ▸ Set.infinite_univ)]

/-- Evaluating `K.fPolynomial` at `-1` recovers `K.eulerChar` unconditionally (both sides equal `0`
when `K` has infinitely many cells). -/
theorem eval_neg_one_fPolynomial (K : CubicalComplex ι) :
    K.fPolynomial.eval (-1) = K.eulerChar := by
  by_cases hK : K.cells.Finite
  · rw [fPolynomial_eq_sum_toFinset hK, eulerChar_eq_sum_toFinset hK, eval_finsetSum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · rw [fPolynomial_eq_zero_of_infinite hK, eulerChar_eq_zero_of_infinite hK, eval_zero]

/-- For a finite cubical complex `K`, evaluating `K.fPolynomial` at `1` yields the total cell count
`K.cells.ncard`. -/
theorem eval_one_fPolynomial {K : CubicalComplex ι} (hK : K.cells.Finite) :
    K.fPolynomial.eval 1 = K.cells.ncard := by
  classical
  rw [fPolynomial_eq_sum_toFinset hK, eval_finsetSum]
  simp only [eval_pow, eval_X, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact congrArg Nat.cast (by rw [← Set.ncard_coe_finset, hK.coe_toFinset])

/-- Modular lattice valuation for `fPolynomial` on finite cubical complexes:
`(K ⊔ L).fPolynomial + (K ⊓ L).fPolynomial = K.fPolynomial + L.fPolynomial`. -/
theorem fPolynomial_sup_add_inf {K L : CubicalComplex ι}
    (hK : K.cells.Finite) (hL : L.cells.Finite) :
    (K ⊔ L).fPolynomial + (K ⊓ L).fPolynomial = K.fPolynomial + L.fPolynomial := by
  classical
  have hsup : (K ⊔ L).cells.Finite := Finite.cells_sup hK hL
  have hinf : (K ⊓ L).cells.Finite := Finite.cells_inf_left hK L
  rw [fPolynomial_eq_sum_toFinset hsup, fPolynomial_eq_sum_toFinset hinf,
    fPolynomial_eq_sum_toFinset hK, fPolynomial_eq_sum_toFinset hL]
  have hunion : hsup.toFinset = hK.toFinset ∪ hL.toFinset := by ext c; simp
  have hinter : hinf.toFinset = hK.toFinset ∩ hL.toFinset := by ext c; simp
  rw [hunion, hinter, Finset.sum_union_inter]

/-- Modular lattice valuation for `eulerChar` on finite cubical complexes:
`(K ⊔ L).eulerChar + (K ⊓ L).eulerChar = K.eulerChar + L.eulerChar`. -/
theorem eulerChar_sup_add_inf {K L : CubicalComplex ι}
    (hK : K.cells.Finite) (hL : L.cells.Finite) :
    (K ⊔ L).eulerChar + (K ⊓ L).eulerChar = K.eulerChar + L.eulerChar := by
  have h := congrArg (eval (-1)) (fPolynomial_sup_add_inf hK hL)
  simpa only [eval_add, eval_neg_one_fPolynomial] using h

/-- Closed-form `f`-polynomial of a finite-dimensional closed cube:
`(cube c hc).fPolynomial = (X + 2) ^ c.dim`. -/
theorem fPolynomial_cube (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cube c hc).fPolynomial = (X + 2 : ℤ[X]) ^ c.dim := by
  rw [fPolynomial_eq_sum_faceCount (finite_cells_cube c hc)
    (fun e he ↦ hc.dim_mono (mem_cube_iff.mp he)), add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [faceCount_cube, C_eq_natCast]
  push_cast
  ring

/-- Closed-form `f`-polynomial of a finite-dimensional cube boundary:
`(cubeBoundary c hc).fPolynomial = (X + 2) ^ c.dim - X ^ c.dim`. -/
theorem fPolynomial_cubeBoundary (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cubeBoundary c hc).fPolynomial = (X + 2 : ℤ[X]) ^ c.dim - X ^ c.dim := by
  rw [← fPolynomial_cube c hc,
    fPolynomial_eq_sum_faceCount (finite_cells_cubeBoundary c hc)
      (fun e he ↦ hc.dim_mono (mem_cubeBoundary_iff.mp he).le),
    fPolynomial_eq_sum_faceCount (finite_cells_cube c hc)
      (fun e he ↦ hc.dim_mono (mem_cube_iff.mp he)),
    Finset.sum_range_succ, Finset.sum_range_succ,
    faceCount_cubeBoundary_self hc, faceCount_cube c hc c.dim,
    Nat.choose_self, Nat.sub_self, pow_zero, mul_one, Nat.cast_zero, map_zero, zero_mul, add_zero,
    Nat.cast_one, map_one, one_mul]
  have hsum :
      ∑ k ∈ Finset.range c.dim, C ((cubeBoundary c hc).faceCount k : ℤ) * X ^ k =
        ∑ k ∈ Finset.range c.dim, C ((cube c hc).faceCount k : ℤ) * X ^ k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [faceCount_cubeBoundary_lt hc (Finset.mem_range.mp hk), faceCount_cube]
  rw [hsum, add_sub_cancel_right]

/-- Explicit alternating binomial formula for `K.shortCubicalHNumber d i` when `i ≤ d`. -/
theorem shortCubicalHNumber_eq_sum {K : CubicalComplex ι} {d i : ℕ} (hi : i ≤ d) :
    K.shortCubicalHNumber d i =
      ∑ k ∈ Finset.range (i + 1),
        (K.faceCount k : ℤ) * (2 : ℤ) ^ k * (-1 : ℤ) ^ (i - k) * ((d - k).choose (i - k) : ℤ) := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_def, finsetSum_coeff,
    ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hi 1))]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [shortCubicalHPolynomial_summand_eq, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hki,
      coeff_one_sub_X_pow, ite_eq_left (Nat.sub_le_sub_right hi k)]
    ring
  · intro k _ hki
    have hnot : ¬ k ≤ i := fun h ↦ hki (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [shortCubicalHPolynomial_summand_eq, coeff_C_mul, coeff_X_pow_mul', ite_eq_right hnot,
      mul_zero]

/-- For a finite cubical complex `K` of dimension bounded by `d`, `K.shortCubicalHPolynomial d`
equals the cellwise sum `∑ c ∈ hK.toFinset, (2 * X) ^ c.dim * (1 - X) ^ (d - c.dim)`. -/
theorem shortCubicalHPolynomial_eq_sum_toFinset {K : CubicalComplex ι} (hK : K.cells.Finite)
    {d : ℕ} (hd : ∀ c ∈ K, c.dim ≤ d) :
    K.shortCubicalHPolynomial d =
      ∑ c ∈ hK.toFinset, (2 * X : ℤ[X]) ^ c.dim * (1 - X : ℤ[X]) ^ (d - c.dim) := by
  rw [shortCubicalHPolynomial_def,
    sum_toFinset_of_dim_eq_sum_faceCount hK hd
      (fun k ↦ (2 * X : ℤ[X]) ^ k * (1 - X : ℤ[X]) ^ (d - k))]
  exact Finset.sum_congr rfl fun k _ ↦ (natCast_zsmul _ _).symm

/-- Every closed cube `cube c hc` has constant short cubical `h`-polynomial `(2 : ℤ[X]) ^ c.dim` at
its own dimension `c.dim`. -/
theorem shortCubicalHPolynomial_cube (c : Subcube ι) (hc : c.IsFiniteDim) :
    (cube c hc).shortCubicalHPolynomial c.dim = (2 : ℤ[X]) ^ c.dim := by
  have hsum :
      (cube c hc).shortCubicalHPolynomial c.dim =
        ∑ k ∈ Finset.range (c.dim + 1),
          (2 * X : ℤ[X]) ^ k * (2 * (1 - X) : ℤ[X]) ^ (c.dim - k) *
            (c.dim.choose k : ℤ[X]) := by
    rw [shortCubicalHPolynomial_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [faceCount_cube, zsmul_eq_mul, mul_pow, mul_pow]
    push_cast
    ring
  rw [hsum, ← add_pow, show (2 * X : ℤ[X]) + 2 * (1 - X) = 2 by ring]

/-- Evaluating `K.shortCubicalHPolynomial d` at `0` recovers the vertex count `K.faceCount 0`. -/
@[simp] theorem eval_zero_shortCubicalHPolynomial (K : CubicalComplex ι) (d : ℕ) :
    (K.shortCubicalHPolynomial d).eval 0 = K.faceCount 0 := by
  rw [shortCubicalHPolynomial_def, Finset.sum_range_succ', eval_add, eval_finsetSum]
  simp [zero_pow (Nat.succ_ne_zero _)]

/-- The `0`-th short cubical `h`-number equals the vertex count `K.faceCount 0`. -/
@[simp] theorem shortCubicalHNumber_zero (K : CubicalComplex ι) (d : ℕ) :
    K.shortCubicalHNumber d 0 = K.faceCount 0 := by
  rw [shortCubicalHNumber_def, coeff_zero_eq_eval_zero, eval_zero_shortCubicalHPolynomial]

/-- Evaluating `K.shortCubicalHPolynomial d` at `1` yields `2 ^ d * K.faceCount d`. -/
theorem eval_one_shortCubicalHPolynomial (K : CubicalComplex ι) (d : ℕ) :
    (K.shortCubicalHPolynomial d).eval 1 = 2 ^ d * (K.faceCount d : ℤ) := by
  rw [shortCubicalHPolynomial_def, Finset.sum_range_succ, eval_add, eval_finsetSum]
  have hzero : ∀ k ∈ Finset.range d,
      eval 1 ((K.faceCount k : ℤ) • ((2 * X : ℤ[X]) ^ k * (1 - X : ℤ[X]) ^ (d - k))) = 0 := by
    intro k hk
    have hlt : k < d := Finset.mem_range.mp hk
    simp [zero_pow (by omega : d - k ≠ 0)]
  rw [Finset.sum_eq_zero hzero, zero_add]
  simp [mul_comm]

/-- The sum of Hetyei's short cubical `h`-numbers over `0 ≤ i ≤ d` equals `2 ^ d * K.faceCount d`.
-/
theorem sum_shortCubicalHNumber (K : CubicalComplex ι) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), K.shortCubicalHNumber d i = 2 ^ d * (K.faceCount d : ℤ) := by
  have h := congrArg (eval 1) (shortCubicalHPolynomial_eq_sum K d)
  rw [eval_one_shortCubicalHPolynomial, eval_finsetSum] at h
  simpa using h.symm

/-- Generating polynomial reconstruction of `2 ^ k * K.faceCount k` from Hetyei's short cubical
`h`-numbers:
`∑ i ∈ Finset.range (d + 1), C (K.shortCubicalHNumber d i) * X ^ i * (1 + X) ^ (d - i) =
∑ k ∈ Finset.range (d + 1), C ((2 : ℤ) ^ k * K.faceCount k) * X ^ k`. -/
theorem sum_shortCubicalHNumber_mul_one_add_X_pow (K : CubicalComplex ι) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1),
      C (K.shortCubicalHNumber d i) * X ^ i * (1 + X : ℤ[X]) ^ (d - i) =
    ∑ k ∈ Finset.range (d + 1), C ((2 : ℤ) ^ k * (K.faceCount k : ℤ)) * X ^ k := by
  let g (k i : ℕ) : ℤ[X] :=
    C ((2 : ℤ) ^ k * (K.faceCount k : ℤ)) * X ^ k *
      ((-X : ℤ[X]) ^ (i - k) * (1 + X : ℤ[X]) ^ (d - i) * ((d - k).choose (i - k) : ℤ[X]))
  have hstep : ∀ i ∈ Finset.range (d + 1),
      C (K.shortCubicalHNumber d i) * X ^ i * (1 + X : ℤ[X]) ^ (d - i) =
        ∑ k ∈ Finset.range (d + 1), if k ≤ i then g k i else 0 := fun i hi ↦ by
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [shortCubicalHNumber_eq_sum hid, map_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hid 1))
        (fun k _ hki ↦ ite_eq_right fun h ↦ hki (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [ite_eq_left hki]
    have hX : (X : ℤ[X]) ^ i = X ^ k * X ^ (i - k) := by
      rw [← pow_add, Nat.add_sub_of_le hki]
    have hneg : (-X : ℤ[X]) ^ (i - k) = C ((-1 : ℤ) ^ (i - k)) * X ^ (i - k) := by
      rw [show (-X : ℤ[X]) = C (-1) * X by simp, mul_pow, ← map_pow]
    dsimp only [g]
    rw [hX, hneg, ← C_eq_natCast]
    simp only [map_mul]
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show d + 1 = k + (d - k + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero (fun i hi ↦ ite_eq_right (by have := Finset.mem_range.mp hi; omega)),
    zero_add]
  have htail : (∑ m ∈ Finset.range (d - k + 1), if k ≤ k + m then g k (k + m) else 0) =
      C ((2 : ℤ) ^ k * (K.faceCount k : ℤ)) * X ^ k *
        ∑ m ∈ Finset.range (d - k + 1),
          (-X : ℤ[X]) ^ m * (1 + X : ℤ[X]) ^ (d - k - m) * ((d - k).choose m : ℤ[X]) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right k m)]
    dsimp only [g]
    rw [Nat.add_sub_cancel_left, Nat.sub_add_eq]
  rw [htail, ← add_pow, show (-X : ℤ[X]) + (1 + X) = 1 by ring, one_pow, mul_one]

/-- Binomial reconstruction of `2 ^ k * K.faceCount k` from Hetyei's short cubical `h`-numbers for
`0 ≤ k ≤ d` (requiring no finiteness hypothesis on `K`). -/
theorem two_pow_mul_faceCount_eq_sum_shortCubicalHNumber (K : CubicalComplex ι) {d k : ℕ}
    (hk : k ≤ d) :
    (2 : ℤ) ^ k * (K.faceCount k : ℤ) =
      ∑ i ∈ Finset.range (k + 1), ((d - i).choose (k - i) : ℤ) * K.shortCubicalHNumber d i := by
  have hc := congrArg (fun p ↦ p.coeff k) (sum_shortCubicalHNumber_mul_one_add_X_pow K d).symm
  rw [finsetSum_coeff, Finset.sum_eq_single k
    (fun j _ hjk ↦ by rw [coeff_C_mul, coeff_X_pow, ite_eq_right hjk.symm, mul_zero])
    (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem),
    coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one, finsetSum_coeff] at hc
  rw [hc, ← Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hk 1))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hik, coeff_one_add_X_pow,
      ite_eq_left (Nat.sub_le_sub_right hk i), mul_comm]
  · intro i _ hik
    have hnot : ¬ i ≤ k := fun h ↦ hik (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_right hnot, mul_zero]

end ValuationAndReconstruction

section ProductMultiplicativity

variable {ι κ : Type*}

/-- Multiplicativity of cubical `f`-polynomials across Cartesian products of finite cubical
complexes. -/
theorem fPolynomial_prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    (hK : K.cells.Finite) (hL : L.cells.Finite) :
    (K.prod L).fPolynomial = K.fPolynomial * L.fPolynomial := by
  classical
  let _ : Fintype K.Cell := hK.fintype
  let _ : Fintype L.Cell := hL.fintype
  let _ : Fintype (K.prod L).Cell := (Finite.cells_prod hK hL).fintype
  rw [fPolynomial_def, fPolynomial_def, fPolynomial_def, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Equiv.sum_comp (cellsProdEquiv K L).symm, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦ ?_
  change (X : ℤ[X]) ^ (((cellsProdEquiv K L).symm (c₁, c₂) : Subcube (ι ⊕ κ))).dim =
    X ^ c₁.val.dim * X ^ c₂.val.dim
  rw [coe_cellsProdEquiv_symm,
    (K.isFiniteDim_of_mem c₁.property).dim_sumEquivProd_symm
        (L.isFiniteDim_of_mem c₂.property), pow_add]

/-- Multiplicativity of combinatorial Euler characteristics across Cartesian products of finite
cubical complexes. -/
theorem eulerChar_prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    (hK : K.cells.Finite) (hL : L.cells.Finite) :
    (K.prod L).eulerChar = K.eulerChar * L.eulerChar := by
  have h := congrArg (eval (-1)) (fPolynomial_prod hK hL)
  simpa only [eval_mul, eval_neg_one_fPolynomial] using h

/-- Cauchy convolution formula for `n`-face counts of a Cartesian product of finite cubical
complexes. -/
theorem faceCount_prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    (hK : K.cells.Finite) (hL : L.cells.Finite) (n : ℕ) :
    (K.prod L).faceCount n =
      ∑ p ∈ Finset.antidiagonal n, K.faceCount p.1 * L.faceCount p.2 := by
  have hc := congrArg (fun P ↦ P.coeff n) (fPolynomial_prod hK hL)
  rw [coeff_fPolynomial (Finite.cells_prod hK hL) n, coeff_mul] at hc
  simp_rw [coeff_fPolynomial hK, coeff_fPolynomial hL] at hc
  exact_mod_cast hc

/-- Multiplicativity of Hetyei's short cubical `h`-polynomial across Cartesian products of finite
cubical complexes bounded in dimension by `d₁` and `d₂`. -/
theorem shortCubicalHPolynomial_prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    (hK : K.cells.Finite) (hL : L.cells.Finite) {d₁ d₂ : ℕ}
    (hd₁ : ∀ c ∈ K, c.dim ≤ d₁) (hd₂ : ∀ c ∈ L, c.dim ≤ d₂) :
    (K.prod L).shortCubicalHPolynomial (d₁ + d₂) =
      K.shortCubicalHPolynomial d₁ * L.shortCubicalHPolynomial d₂ := by
  classical
  have hKL : (K.prod L).cells.Finite := Finite.cells_prod hK hL
  have hdKL : ∀ c ∈ K.prod L, c.dim ≤ d₁ + d₂ := by
    intro c hc
    obtain ⟨hc₁, hc₂⟩ := mem_prod_iff.mp hc
    conv_lhs => rw [← Subcube.sumEquivProd.symm_apply_apply c]
    rw [(K.isFiniteDim_of_mem hc₁).dim_sumEquivProd_symm (L.isFiniteDim_of_mem hc₂)]
    exact Nat.add_le_add (hd₁ _ hc₁) (hd₂ _ hc₂)
  rw [shortCubicalHPolynomial_eq_sum_toFinset hKL hdKL,
    shortCubicalHPolynomial_eq_sum_toFinset hK hd₁,
    shortCubicalHPolynomial_eq_sum_toFinset hL hd₂, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij
    (fun c _ ↦ ((Subcube.sumEquivProd c).1, (Subcube.sumEquivProd c).2))
    (fun c hc ↦ ?_)
    (fun c₁ _ c₂ _ h ↦ Subcube.sumEquivProd.injective (Prod.ext (congrArg Prod.fst h)
      (congrArg Prod.snd h)))
    (fun p hp ↦ ?_)
    (fun c hc ↦ ?_)
  · obtain ⟨hc₁, hc₂⟩ := mem_prod_iff.mp (hKL.mem_toFinset.mp hc)
    exact Finset.mem_product.mpr ⟨hK.mem_toFinset.mpr hc₁, hL.mem_toFinset.mpr hc₂⟩
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    refine ⟨Subcube.sumEquivProd.symm p, hKL.mem_toFinset.mpr
      (sumEquivProd_symm_mem_prod_iff.mpr ⟨hK.mem_toFinset.mp hp₁, hL.mem_toFinset.mp hp₂⟩), ?_⟩
    rw [OrderIso.apply_symm_apply]
  · obtain ⟨hc₁, hc₂⟩ := mem_prod_iff.mp (hKL.mem_toFinset.mp hc)
    have hdim : c.dim = (Subcube.sumEquivProd c).1.dim + (Subcube.sumEquivProd c).2.dim := by
      conv_lhs => rw [← Subcube.sumEquivProd.symm_apply_apply c]
      exact (K.isFiniteDim_of_mem hc₁).dim_sumEquivProd_symm (L.isFiniteDim_of_mem hc₂)
    have hle₁ := hd₁ _ hc₁
    have hle₂ := hd₂ _ hc₂
    rw [hdim, show d₁ + d₂ - ((Subcube.sumEquivProd c).1.dim + (Subcube.sumEquivProd c).2.dim) =
      (d₁ - (Subcube.sumEquivProd c).1.dim) + (d₂ - (Subcube.sumEquivProd c).2.dim) by omega,
      pow_add, pow_add]
    ring

/-- Convolution formula for Hetyei's short cubical `h`-numbers of `K.prod L`. -/
theorem shortCubicalHNumber_prod {K : CubicalComplex ι} {L : CubicalComplex κ}
    (hK : K.cells.Finite) (hL : L.cells.Finite) {d₁ d₂ : ℕ}
    (hd₁ : ∀ c ∈ K, c.dim ≤ d₁) (hd₂ : ∀ c ∈ L, c.dim ≤ d₂) (i : ℕ) :
    (K.prod L).shortCubicalHNumber (d₁ + d₂) i =
      ∑ p ∈ Finset.antidiagonal i,
        K.shortCubicalHNumber d₁ p.1 * L.shortCubicalHNumber d₂ p.2 := by
  rw [shortCubicalHNumber_def, shortCubicalHPolynomial_prod hK hL hd₁ hd₂, coeff_mul]
  rfl

end ProductMultiplicativity

end CubicalComplex

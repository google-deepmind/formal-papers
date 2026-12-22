module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Split Nodal Polynomials, Multiplicative Divisor Sums, and Root-Product Bounds

This module develops split nodal polynomial products, multiplicative divisor-sum identities over
monic divisors, and Bernoulli root-product upper bounds under standard Lean axioms:

1. **Split nodal products (`Polynomial.splitPoly`)**: products `∏ j : ι, (X - C (α j)) ^ e j` over
   a field `F`, monicity, nonvanishing, splitting, degree and root-multiplicity formulas,
   divisibility and exact division, and canonical factorization
   `Polynomial.splits_eq_splitPoly_roots` of any monic split polynomial over its root finset.
2. **Multiplicative divisor-sum identities (`Polynomial.sum_splitPoly_divisors_prod`,
   `Polynomial.finite_monicDvd`, `Polynomial.sum_monicDivisors_prod_roots`,
   `Polynomial.sum_monicDivisors_prod_roots_any`)**: finiteness of monic divisors of any nonzero
   polynomial over a field and expansion of Euler-type products over all monic divisors of a monic
   split polynomial, both with `f 0 = 1` and for arbitrary `f : ℕ → ℝ`.
3. **Bernoulli and normalized root-product bounds (`Real.one_sub_mul_le_one_sub_pow`,
   `Real.prod_one_sub_div_one_sub_le`, `Real.prod_one_sub_div_one_sub_rpow_le`)**: the elementary
   inequality `1 - n * x ≤ (1 - x) ^ n` for `x ≤ 2` and upper bounds on
   `∏ j ∈ s, (1 - 1 / q ^ ν j) / (1 - 1 / q ^ b)` for natural and real exponents `b > 0`.

## Main declarations

* `Polynomial.splitPoly`, `Polynomial.splitPoly_def`, `Polynomial.splitPoly_zero`,
  `Polynomial.monic_splitPoly`, `Polynomial.ne_zero_splitPoly`, `Polynomial.splits_splitPoly`,
  `Polynomial.natDegree_splitPoly`, `Polynomial.rootMultiplicity_splitPoly`,
  `Polynomial.mem_roots_splitPoly_iff`, `Polynomial.roots_toFinset_splitPoly`,
  `Polynomial.splitPoly_dvd_splitPoly_iff`, `Polynomial.splitPoly_inj`,
  `Polynomial.splitPoly_div_splitPoly`, `Polynomial.splits_eq_splitPoly_roots`,
  `Polynomial.monic_dvd_splitPoly_iff`.
* `Polynomial.sum_splitPoly_divisors_prod`, `Polynomial.sum_splitPoly_divisors_prod_pi`,
  `Polynomial.finite_monicDvd`, `Polynomial.sum_monicDivisors_prod_roots`,
  `Polynomial.sum_monicDivisors_prod_roots_toFinset`,
  `Polynomial.sum_monicDivisors_prod_roots_any`.
* `Real.one_sub_mul_le_one_sub_pow`, `Real.prod_one_sub_div_one_sub_le`,
  `Real.prod_one_sub_div_one_sub_rpow_le`.

## References

* Matteo Abbondati, Eleonora Guerrini, Romain Lebreton, *Simultaneous Rational Function Codes:
  Improved Analysis Beyond Half the Minimum Distance with Multiplicities and Poles*,
  arXiv:2508.05284 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace Polynomial

section SplitProduct

variable {F ι : Type*} [Field F] [Fintype ι]

/-- Split nodal product `∏ j : ι, (X - C (α j)) ^ e j` over `F[X]`. -/
@[expose]
def splitPoly (α : ι → F) (e : ι → ℕ) : F[X] :=
  ∏ j : ι, (X - C (α j)) ^ e j

/-- Definitional expansion of `Polynomial.splitPoly`. -/
theorem splitPoly_def (α : ι → F) (e : ι → ℕ) :
    splitPoly α e = ∏ j : ι, (X - C (α j)) ^ e j :=
  rfl

/-- Evaluating `Polynomial.splitPoly` at the zero exponent tuple yields `1`. -/
@[simp, grind =]
theorem splitPoly_zero (α : ι → F) : splitPoly α 0 = 1 := by
  simp [splitPoly_def]

/-- Every split nodal product `Polynomial.splitPoly α e` is monic. -/
@[simp]
theorem monic_splitPoly (α : ι → F) (e : ι → ℕ) : (splitPoly α e).Monic :=
  monic_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow (e j)

/-- Every split nodal product `Polynomial.splitPoly α e` is nonzero. -/
@[simp]
theorem ne_zero_splitPoly (α : ι → F) (e : ι → ℕ) : splitPoly α e ≠ 0 :=
  (monic_splitPoly α e).ne_zero

/-- Every split nodal product `Polynomial.splitPoly α e` splits over `F`. -/
theorem splits_splitPoly (α : ι → F) (e : ι → ℕ) : (splitPoly α e).Splits :=
  Splits.prod fun j _ ↦ (Splits.X_sub_C (α j)).pow (e j)

/-- The degree of `Polynomial.splitPoly α e` is `∑ j : ι, e j`. -/
theorem natDegree_splitPoly (α : ι → F) (e : ι → ℕ) :
    (splitPoly α e).natDegree = ∑ j : ι, e j := by
  rw [splitPoly_def, natDegree_prod_of_monic _ _ fun j _ ↦ (monic_X_sub_C (α j)).pow (e j)]
  simp

/-- For injective `α : ι → F`, the root multiplicity of `α j` in `Polynomial.splitPoly α e` is
`e j`. -/
@[simp]
theorem rootMultiplicity_splitPoly {α : ι → F} (hα : Function.Injective α)
    (e : ι → ℕ) (j : ι) :
    (splitPoly α e).rootMultiplicity (α j) = e j := by
  classical
  have hne : (∏ k ∈ Finset.univ.erase j, (X - C (α k)) ^ e k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ ((monic_X_sub_C (α k)).pow (e k)).ne_zero
  rw [splitPoly_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    rootMultiplicity_mul (mul_ne_zero ((monic_X_sub_C (α j)).pow (e j)).ne_zero hne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero]
  · simp
  · rw [IsRoot.def, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [sub_ne_zero.mpr fun h ↦ hkj (hα h.symm)]

/-- Characterization of roots of `Polynomial.splitPoly α e`. -/
theorem mem_roots_splitPoly_iff (α : ι → F) (e : ι → ℕ) (x : F) :
    x ∈ (splitPoly α e).roots ↔ ∃ j : ι, α j = x ∧ 0 < e j := by
  rw [mem_roots (ne_zero_splitPoly α e), IsRoot.def, splitPoly_def, eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff',
    sub_eq_zero, ne_eq, true_and, eq_comm, Nat.pos_iff_ne_zero]

/-- The distinct roots of `Polynomial.splitPoly α e` form the image of `{j | 0 < e j}` under `α`. -/
theorem roots_toFinset_splitPoly [DecidableEq F] (α : ι → F) (e : ι → ℕ) :
    (splitPoly α e).roots.toFinset = (Finset.univ.filter fun j ↦ 0 < e j).image α := by
  ext x
  simp only [Multiset.mem_toFinset, mem_roots_splitPoly_iff, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact exists_congr fun _ ↦ and_comm

/-- For injective `α : ι → F`, `splitPoly α d ∣ splitPoly α e` holds if and only if
`∀ j, d j ≤ e j`. -/
theorem splitPoly_dvd_splitPoly_iff {α : ι → F} (hα : Function.Injective α) (d e : ι → ℕ) :
    splitPoly α d ∣ splitPoly α e ↔ ∀ j : ι, d j ≤ e j := by
  refine ⟨fun hdvd j ↦ ?_, fun h ↦ ?_⟩
  · have hmul := rootMultiplicity_le_rootMultiplicity_of_dvd (ne_zero_splitPoly α e) hdvd (α j)
    simpa [hα] using hmul
  · rw [splitPoly_def, splitPoly_def]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ ↦ pow_dvd_pow (X - C (α j)) (h j)

/-- For injective `α : ι → F`, `splitPoly α` is injective in the exponent tuple `e`. -/
theorem splitPoly_inj {α : ι → F} (hα : Function.Injective α) {d e : ι → ℕ}
    (h : splitPoly α d = splitPoly α e) : d = e := by
  funext j
  have hmul := congr_arg (rootMultiplicity (α j)) h
  simpa [hα] using hmul

/-- Exact division of `splitPoly α e` by `splitPoly α d` when `∀ j, d j ≤ e j`. -/
theorem splitPoly_div_splitPoly (α : ι → F) {d e : ι → ℕ} (hde : ∀ j, d j ≤ e j) :
    splitPoly α e / splitPoly α d = splitPoly α (fun j ↦ e j - d j) := by
  have hmul : splitPoly α d * splitPoly α (fun j ↦ e j - d j) = splitPoly α e := by
    rw [splitPoly_def, splitPoly_def, splitPoly_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← pow_add, Nat.add_sub_cancel' (hde j)]
  rw [← hmul, mul_div_cancel_left₀ _ (ne_zero_splitPoly α d)]

/-- Canonical representation of any monic split polynomial `Λ` as a `Polynomial.splitPoly` over
its root finset `Λ.roots.toFinset`. -/
theorem splits_eq_splitPoly_roots [DecidableEq F] {Λ : F[X]} (hΛm : Λ.Monic) (hΛs : Λ.Splits) :
    Λ = splitPoly (fun a : Λ.roots.toFinset ↦ (a : F))
      (fun a : Λ.roots.toFinset ↦ Λ.rootMultiplicity (a : F)) := by
  conv_lhs =>
    rw [hΛs.eq_prod_roots_of_monic hΛm, prod_multiset_root_eq_finset_root,
      ← Finset.prod_coe_sort Λ.roots.toFinset fun a ↦ (X - C a) ^ Λ.rootMultiplicity a]
  rfl

/-- For injective `α : ι → F`, a monic polynomial `η` divides `splitPoly α e` if and only if
`η = splitPoly α d` for some exponent tuple `d ≤ e`. -/
theorem monic_dvd_splitPoly_iff {α : ι → F} (hα : Function.Injective α) (e : ι → ℕ)
    {η : F[X]} (hη : η.Monic) :
    η ∣ splitPoly α e ↔ ∃ d : ι → ℕ, (∀ j, d j ≤ e j) ∧ η = splitPoly α d := by
  refine ⟨fun hdvd ↦ ?_, ?_⟩
  swap
  · rintro ⟨d, hde, rfl⟩
    exact (splitPoly_dvd_splitPoly_iff hα d e).mpr hde
  classical
  refine ⟨fun j ↦ η.rootMultiplicity (α j), fun j ↦ ?_, ?_⟩
  · have hmul := rootMultiplicity_le_rootMultiplicity_of_dvd (ne_zero_splitPoly α e) hdvd (α j)
    simpa [hα] using hmul
  · have hηs : η.Splits := (splits_splitPoly α e).of_dvd (ne_zero_splitPoly α e) hdvd
    conv_lhs =>
      rw [splits_eq_splitPoly_roots hη hηs, splitPoly_def,
        Finset.prod_coe_sort η.roots.toFinset fun a ↦ (X - C a) ^ η.rootMultiplicity a]
    rw [splitPoly_def]
    have himg : (Finset.univ.filter fun j : ι ↦ α j ∈ η.roots.toFinset).image α =
        η.roots.toFinset := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun ha ↦ ?_⟩
      have ha' : a ∈ (splitPoly α e).roots :=
        Multiset.mem_of_le (roots.le_of_dvd (ne_zero_splitPoly α e) hdvd)
          (Multiset.mem_toFinset.mp ha)
      obtain ⟨j, rfl, _⟩ := (mem_roots_splitPoly_iff α e a).mp ha'
      exact ⟨j, ha, rfl⟩
    rw [← himg, Finset.prod_image (fun j _ k _ hjk ↦ hα hjk)]
    have hfilt : ∏ j ∈ Finset.univ.filter (fun j : ι ↦ α j ∈ η.roots.toFinset),
        (X - C (α j)) ^ η.rootMultiplicity (α j) =
        ∏ j : ι, (X - C (α j)) ^ η.rootMultiplicity (α j) := by
      refine Finset.prod_filter_of_ne fun j _ hj ↦ ?_
      by_contra hmem
      rw [Multiset.mem_toFinset, mem_roots hη.ne_zero] at hmem
      exact hj (by simp [rootMultiplicity_eq_zero hmem])
    rw [hfilt]

end SplitProduct

section DivisorSum

/-- Multiplicative divisor-sum identity over bounded exponent tuples `Fintype.piFinset`:
`∑ d, ∏ j, f (d j) = ∏ j, (1 + ∑ k ∈ Icc 1 (e j), f k)` when `f 0 = 1`. -/
theorem sum_splitPoly_divisors_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 1) :
    ∑ d ∈ Fintype.piFinset (fun j ↦ Finset.Iic (e j)), ∏ j : ι, f (d j) =
      ∏ j : ι, (1 + ∑ k ∈ Finset.Icc 1 (e j), f k) := by
  rw [← Finset.prod_univ_sum (fun j ↦ Finset.Iic (e j)) (fun _ k ↦ f k)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hIic : Finset.Iic (e j) = insert 0 (Finset.Icc 1 (e j)) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hIic, Finset.sum_insert (by simp), hf0]

/-- Multiplicative divisor-sum identity over `Finset.pi Finset.univ`:
`∑ d, ∏ j, f (d j _) = ∏ j, (1 + ∑ k ∈ Icc 1 (e j), f k)` when `f 0 = 1`. -/
theorem sum_splitPoly_divisors_prod_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℕ) (f : ℕ → ℝ) (hf0 : f 0 = 1) :
    ∑ d ∈ Finset.pi Finset.univ (fun j ↦ Finset.Iic (e j)),
        ∏ j : ι, f (d j (Finset.mem_univ j)) =
      ∏ j : ι, (1 + ∑ k ∈ Finset.Icc 1 (e j), f k) := by
  rw [← sum_splitPoly_divisors_prod e f hf0, Finset.sum_univ_pi]

/-- For any nonzero polynomial `Λ : F[X]`, the set of monic divisors `{η | η.Monic ∧ η ∣ Λ}` is
finite. -/
theorem finite_monicDvd {F : Type*} [Field F] {Λ : F[X]} (hΛ : Λ ≠ 0) :
    ({η : F[X] | η.Monic ∧ η ∣ Λ} : Set F[X]).Finite := by
  classical
  let S : Finset F[X] :=
    (UniqueFactorizationMonoid.normalizedFactors Λ).powerset.toFinset.image Multiset.prod
  refine S.finite_toSet.subset fun η ⟨hηm, hηd⟩ ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_powerset, S]
  refine ⟨UniqueFactorizationMonoid.normalizedFactors η, ?_, ?_⟩
  · exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hηm.ne_zero hΛ).mp hηd
  · have hprod := leadingCoeff_mul_prod_normalizedFactors η
    rwa [hηm.leadingCoeff, C_1, one_mul] at hprod

/-- Multiplicative divisor-sum identity over monic divisors of a monic split polynomial `Λ`:
`∑ η ∣ Λ, ∏ a ∈ η.roots.toFinset, f (η.rootMultiplicity a) =
∏ a ∈ Λ.roots.toFinset, (1 + ∑ k ∈ Icc 1 (Λ.rootMultiplicity a), f k)` when `f 0 = 1`. -/
theorem sum_monicDivisors_prod_roots {F : Type*} [Field F] [DecidableEq F] {Λ : F[X]}
    (hΛm : Λ.Monic) (hΛs : Λ.Splits) (f : ℕ → ℝ) (hf0 : f 0 = 1) :
    ∑ η ∈ (finite_monicDvd hΛm.ne_zero).toFinset,
        ∏ a ∈ η.roots.toFinset, f (η.rootMultiplicity a) =
      ∏ a ∈ Λ.roots.toFinset, (1 + ∑ k ∈ Finset.Icc 1 (Λ.rootMultiplicity a), f k) := by
  let α : Λ.roots.toFinset → F := Subtype.val
  let e : Λ.roots.toFinset → ℕ := fun a ↦ Λ.rootMultiplicity a.val
  have hsplit : Λ = splitPoly α e := splits_eq_splitPoly_roots hΛm hΛs
  let φ : (Λ.roots.toFinset → ℕ) → F[X] := fun d ↦ splitPoly α d
  have hdom : (finite_monicDvd hΛm.ne_zero).toFinset =
      (Fintype.piFinset fun a : Λ.roots.toFinset ↦ Finset.Iic (e a)).image φ := by
    ext η
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image,
      Fintype.mem_piFinset, Finset.mem_Iic]
    constructor
    · rintro ⟨hηm, hηd⟩
      rw [hsplit] at hηd
      obtain ⟨d, hde, rfl⟩ := (monic_dvd_splitPoly_iff Subtype.val_injective e hηm).mp hηd
      exact ⟨d, hde, rfl⟩
    · rintro ⟨d, hde, rfl⟩
      refine ⟨monic_splitPoly α d, ?_⟩
      rw [hsplit]
      exact (splitPoly_dvd_splitPoly_iff Subtype.val_injective d e).mpr hde
  rw [hdom, Finset.sum_image (fun d₁ _ d₂ _ h ↦ splitPoly_inj Subtype.val_injective h)]
  have hterm : ∀ d : Λ.roots.toFinset → ℕ,
      (∏ x ∈ (splitPoly α d).roots.toFinset, f ((splitPoly α d).rootMultiplicity x)) =
        ∏ a : Λ.roots.toFinset, f (d a) := by
    intro d
    rw [roots_toFinset_splitPoly α d,
      Finset.prod_image (fun a _ b _ hab ↦ Subtype.val_injective hab)]
    have hcongr : ∀ a ∈ Finset.univ.filter (fun a : Λ.roots.toFinset ↦ 0 < d a),
        f ((splitPoly α d).rootMultiplicity (α a)) = f (d a) := by
      intro a _
      rw [rootMultiplicity_splitPoly Subtype.val_injective d a]
    rw [Finset.prod_congr rfl hcongr]
    refine Finset.prod_filter_of_ne fun a _ ha ↦ ?_
    by_contra ha0
    exact ha (by rw [Nat.eq_zero_of_not_pos ha0, hf0])
  have hsum_eq :
      (∑ d ∈ Fintype.piFinset fun a : Λ.roots.toFinset ↦ Finset.Iic (e a),
        ∏ x ∈ (φ d).roots.toFinset, f ((φ d).rootMultiplicity x)) =
      ∑ d ∈ Fintype.piFinset fun a : Λ.roots.toFinset ↦ Finset.Iic (e a),
        ∏ a : Λ.roots.toFinset, f (d a) :=
    Finset.sum_congr rfl fun d _ ↦ hterm d
  rw [hsum_eq, sum_splitPoly_divisors_prod e f hf0]
  exact Finset.prod_coe_sort Λ.roots.toFinset
    fun a ↦ 1 + ∑ k ∈ Finset.Icc 1 (Λ.rootMultiplicity a), f k

/-- Multiplicative divisor-sum identity over `({η : F[X] | η.Monic ∧ η ∣ Λ} : Set F[X]).toFinset`
for an explicit `Fintype` instance. -/
theorem sum_monicDivisors_prod_roots_toFinset {F : Type*} [Field F] [DecidableEq F] {Λ : F[X]}
    [Fintype {η : F[X] | η.Monic ∧ η ∣ Λ}] (hΛm : Λ.Monic) (hΛs : Λ.Splits)
    (f : ℕ → ℝ) (hf0 : f 0 = 1) :
    ∑ η ∈ ({η : F[X] | η.Monic ∧ η ∣ Λ} : Set F[X]).toFinset,
        ∏ a ∈ η.roots.toFinset, f (η.rootMultiplicity a) =
      ∏ a ∈ Λ.roots.toFinset, (1 + ∑ k ∈ Finset.Icc 1 (Λ.rootMultiplicity a), f k) := by
  rw [← (finite_monicDvd hΛm.ne_zero).toFinset_eq_toFinset]
  exact sum_monicDivisors_prod_roots hΛm hΛs f hf0

/-- Multiplicative divisor-sum identity over monic divisors of a monic split polynomial `Λ` for an
arbitrary weight `f : ℕ → ℝ`, without requiring `f 0 = 1`. -/
theorem sum_monicDivisors_prod_roots_any {F : Type*} [Field F] [DecidableEq F] {Λ : F[X]}
    (hΛm : Λ.Monic) (hΛs : Λ.Splits) (f : ℕ → ℝ) :
    ∑ η ∈ (finite_monicDvd hΛm.ne_zero).toFinset,
        ∏ a ∈ η.roots.toFinset, f (η.rootMultiplicity a) =
      ∏ a ∈ Λ.roots.toFinset, (1 + ∑ k ∈ Finset.Icc 1 (Λ.rootMultiplicity a), f k) := by
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 1 else f k
  have hL : (∑ η ∈ (finite_monicDvd hΛm.ne_zero).toFinset,
        ∏ a ∈ η.roots.toFinset, f (η.rootMultiplicity a)) =
      ∑ η ∈ (finite_monicDvd hΛm.ne_zero).toFinset,
        ∏ a ∈ η.roots.toFinset, g (η.rootMultiplicity a) := by
    refine Finset.sum_congr rfl fun η hη ↦ Finset.prod_congr rfl fun a ha ↦ ?_
    have hηm : η.Monic := ((Set.Finite.mem_toFinset _).mp hη).1
    have hpos : 0 < η.rootMultiplicity a :=
      (rootMultiplicity_pos hηm.ne_zero).mpr
        ((mem_roots hηm.ne_zero).mp (Multiset.mem_toFinset.mp ha))
    simp [g, hpos.ne']
  have hR : (∏ a ∈ Λ.roots.toFinset, (1 + ∑ k ∈ Finset.Icc 1 (Λ.rootMultiplicity a), g k)) =
      ∏ a ∈ Λ.roots.toFinset, (1 + ∑ k ∈ Finset.Icc 1 (Λ.rootMultiplicity a), f k) := by
    refine Finset.prod_congr rfl fun a _ ↦ congr_arg (1 + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    simp [g, hk0]
  rw [hL, sum_monicDivisors_prod_roots hΛm hΛs g rfl, hR]

end DivisorSum

end Polynomial

namespace Real

/-- **Bernoulli's inequality** for `(1 - x) ^ n` when `x ≤ 2`:
`1 - n * x ≤ (1 - x) ^ n` for all `n : ℕ`. -/
theorem one_sub_mul_le_one_sub_pow (n : ℕ) (x : ℝ) (hx : x ≤ 2) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  have hneg : -2 ≤ -x := neg_le_neg hx
  simpa [sub_eq_add_neg] using one_add_mul_le_pow hneg n

/-- Upper bound on the normalized root product `∏ j ∈ s, (1 - 1 / q ^ ν j) / (1 - 1 / q ^ b)` for
a real exponent `b > 0`: when `s.card ≤ n`, `1 < q`, `0 < b`, and `(n : ℝ) < q ^ b`, the product is
at most `1 / (1 - (n : ℝ) / q ^ b)` for every `ν : ι → ℕ`. -/
theorem prod_one_sub_div_one_sub_rpow_le {ι : Type*} (s : Finset ι) (n : ℕ) (hsn : s.card ≤ n)
    (q : ℝ) (hq : 1 < q) (b : ℝ) (hb : 0 < b) (hqb : (n : ℝ) < q ^ b) (ν : ι → ℕ) :
    ∏ j ∈ s, (1 - 1 / q ^ (ν j)) / (1 - 1 / q ^ b) ≤ 1 / (1 - (n : ℝ) / q ^ b) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hqb_gt_one : 1 < q ^ b := Real.one_lt_rpow hq hb
  have hqb_pos : 0 < q ^ b := zero_lt_one.trans hqb_gt_one
  have hden_pos : 0 < 1 - 1 / q ^ b := by
    rw [sub_pos, div_lt_one hqb_pos]
    exact hqb_gt_one
  have hfactor_nonneg : ∀ j ∈ s, 0 ≤ (1 - 1 / q ^ (ν j)) / (1 - 1 / q ^ b) := by
    intro j _
    refine div_nonneg ?_ hden_pos.le
    have hpow_ge : 1 ≤ q ^ (ν j) := one_le_pow₀ hq.le
    have hpow_pos : 0 < q ^ (ν j) := pow_pos hq_pos (ν j)
    have hinv_le : 1 / q ^ (ν j) ≤ 1 := (div_le_one hpow_pos).mpr hpow_ge
    linarith
  have hfactor_le : ∀ j ∈ s,
      (1 - 1 / q ^ (ν j)) / (1 - 1 / q ^ b) ≤ 1 / (1 - 1 / q ^ b) := by
    intro j _
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hinv_pos : 0 ≤ 1 / q ^ (ν j) := by positivity
    linarith
  have hprod_le : ∏ j ∈ s, (1 - 1 / q ^ (ν j)) / (1 - 1 / q ^ b) ≤
      1 / (1 - 1 / q ^ b) ^ s.card := by
    calc
      ∏ j ∈ s, (1 - 1 / q ^ (ν j)) / (1 - 1 / q ^ b)
          ≤ ∏ _ ∈ s, 1 / (1 - 1 / q ^ b) := Finset.prod_le_prod₀ hfactor_nonneg hfactor_le
      _ = (1 / (1 - 1 / q ^ b)) ^ s.card := Finset.prod_const _
      _ = 1 / (1 - 1 / q ^ b) ^ s.card := one_div_pow _ _
  have hrhs_pos : 0 < 1 - (n : ℝ) / q ^ b := by
    rw [sub_pos, div_lt_one hqb_pos]
    exact hqb
  have hbern : 1 - (n : ℝ) / q ^ b ≤ (1 - 1 / q ^ b) ^ s.card := by
    have hx_le : 1 / q ^ b ≤ 2 := by
      have h1 : 1 / q ^ b ≤ 1 := (div_le_one hqb_pos).mpr hqb_gt_one.le
      linarith
    have hb_ineq := one_sub_mul_le_one_sub_pow s.card (1 / q ^ b) hx_le
    have hcard_le : (s.card : ℝ) * (1 / q ^ b) ≤ (n : ℝ) / q ^ b := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hsn) hqb_pos.le
    linarith
  exact hprod_le.trans (one_div_le_one_div_of_le hrhs_pos hbern)

/-- Upper bound on the normalized root product `∏ j ∈ s, (1 - 1 / q ^ ν j) / (1 - 1 / q ^ a)`:
when `s.card ≤ n`, `1 < q`, `0 < a`, and `(n : ℝ) < q ^ a`, the product is at most
`1 / (1 - (n : ℝ) / q ^ a)` for every `ν : ι → ℕ`. -/
theorem prod_one_sub_div_one_sub_le {ι : Type*} (s : Finset ι) (n : ℕ) (hsn : s.card ≤ n)
    (q : ℝ) (hq : 1 < q) (a : ℕ) (ha : 0 < a) (hqa : (n : ℝ) < q ^ a) (ν : ι → ℕ) :
    ∏ j ∈ s, (1 - 1 / q ^ ν j) / (1 - 1 / q ^ a) ≤ 1 / (1 - (n : ℝ) / q ^ a) := by
  simpa only [Real.rpow_natCast] using
    prod_one_sub_div_one_sub_rpow_le s n hsn q hq (a : ℝ) (Nat.cast_pos.mpr ha)
      (by simpa only [Real.rpow_natCast] using hqa) ν

end Real

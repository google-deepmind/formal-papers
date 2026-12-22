module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Rat.Defs
public import PaperLib.InformationTheory.Coding.CyclicCode
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complete Weight Enumerators and Linear-Code Systematic Authentication Codes

Symbol multiplicities in finite-length words, homogeneous and nonzero-symbol (indexed) complete
weight distributions and enumerators of codes, mutual homogenization/dehomogenization recovery and
Hamming specializations, Simmons' operational deception probabilities for systematic Cartesian
authentication codes, and the Ding–Helleseth–Kløve–Wang theorem for linear-code authentication:

1. **Symbol composition (`CodingTheory.wordSymbolCount`)**: coordinate occurrence counts $N_a(v)$,
   constant/zero word formulas, fibre-partition identity $\sum_a N_a(v) = \lvert\iota\rvert$,
   Hamming identities $N_0(v) + \mathrm{wt}_{\mathrm{H}}(v) = \lvert\iota\rvert$ and
   $\sum_{a \neq 0} N_a(v) = \mathrm{wt}_{\mathrm{H}}(v)$, and coordinate, affine/scalar, and
   cyclic-shift symmetries.
2. **Complete weight enumerators (`Set.completeWeightEnumerator`,
   `Set.indexedCompleteWeightEnumerator`)**: homogeneous enumerators in `MvPolynomial α ℤ` and
   indexed nonzero-symbol enumerators in `MvPolynomial κ ℤ`, nonzero-weight decomposition,
   homogeneity, mutual recovery via `CodingTheory.evalToIndexedVar` and `CodingTheory.homogenizeAt`,
   Hamming/binary specializations, and permutation-equivalence invariance.
3. **Systematic authentication (`CodingTheory.impersonationProb`, `CodingTheory.substitutionProb`,
   `CodingTheory.linearCodeAuthRule`)**: Simmons' bound $1 / \lvert T\rvert \le P_I$, exact formulas
   $P_I = 1 / \lvert F\rvert$ and $P_S = \max_{0 \neq c \in C,\, v \in F} N_v(c) / \lvert\iota\rvert
   \ge 1 - d_{\mathrm{H}}(C) / \lvert\iota\rvert$, and optimal / almost-optimal predicates.
4. **Concrete witnesses**: two-dimensional linear codes over `ZMod 3` and `ZMod 2` separating
   optimal, almost-optimal, and non-optimal linear-code authentication codes.

## Main declarations

* `CodingTheory.wordSymbolCount`, `CodingTheory.sum_wordSymbolCount`,
  `CodingTheory.wordSymbolCount_zero_add_hammingNorm`,
  `CodingTheory.sum_nonzero_wordSymbolCount_eq_hammingNorm`,
  `CodingTheory.wordSymbolCount_cyclicShift`.
* `CodingTheory.completeWeightMonomial`, `CodingTheory.indexedCompleteWeight`,
  `CodingTheory.evalToIndexedVar`, `CodingTheory.homogenizeAt`, `Set.completeWeightDistribution`,
  `Set.completeWeightEnumerator`, `Set.indexedCompleteWeightDist`, `Set.nonzeroCompleteWeights`,
  `Set.indexedCompleteWeightEnumerator`, `Set.aeval_evalToIndexedVar_completeWeightEnumerator`,
  `Set.homogenizeAt_indexedCompleteWeightEnumerator`.
* `CodingTheory.impersonationProb`, `CodingTheory.substitutionProb`,
  `CodingTheory.one_div_card_le_impersonationProb`, `CodingTheory.linearCodeAuthRule`,
  `CodingTheory.impersonationProb_linearCodeAuthRule`,
  `CodingTheory.substitutionProb_linearCodeAuthRule`,
  `CodingTheory.one_sub_hammingMinDist_div_le_substitutionProb`,
  `CodingTheory.IsOptimalLinearAuthCode`, `CodingTheory.IsAlmostOptimalLinearAuthCode`,
  `CodingTheory.ternaryAuthOptimalCode`.

## References

* Gerardo Vega, Félix Hernández, *The Complete Weight Distribution of a Family of Irreducible
  Cyclic Codes of Dimension Two*, arXiv:2506.11349 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MvPolynomial TauCeti

/-! ### Symbol composition of words -/

namespace CodingTheory

section WordSymbolCount

variable {ι α : Type*} [Fintype ι]

/-- Number of coordinates `i : ι` at which a word `v : ι → α` takes the symbol `a : α`. -/
noncomputable def wordSymbolCount (v : ι → α) (a : α) : ℕ := by
  classical exact #{i : ι | v i = a}

theorem wordSymbolCount_def (v : ι → α) (a : α) :
    wordSymbolCount v a =
      (@Finset.filter ι (fun i ↦ v i = a) (fun i ↦ Classical.propDecidable (v i = a))
        Finset.univ).card := rfl

theorem wordSymbolCount_eq_card_filter [DecidableEq α] (v : ι → α) (a : α) :
    wordSymbolCount v a = #{i : ι | v i = a} := by
  rw [wordSymbolCount_def]; congr 1; ext i; simp

theorem wordSymbolCount_eq_natCard (v : ι → α) (a : α) :
    wordSymbolCount v a = Nat.card {i : ι // v i = a} := by
  classical
  rw [wordSymbolCount_eq_card_filter, Nat.card_eq_fintype_card,
    Fintype.card_subtype (fun i : ι ↦ v i = a)]

theorem wordSymbolCount_le_card (v : ι → α) (a : α) :
    wordSymbolCount v a ≤ Fintype.card ι := by
  classical rw [wordSymbolCount_eq_card_filter]; exact card_filter_le _ _

theorem wordSymbolCount_pos_iff {v : ι → α} {a : α} :
    0 < wordSymbolCount v a ↔ ∃ i : ι, v i = a := by
  classical rw [wordSymbolCount_eq_card_filter, Finset.card_pos]; simp [Finset.Nonempty]

theorem wordSymbolCount_eq_zero_iff {v : ι → α} {a : α} :
    wordSymbolCount v a = 0 ↔ ∀ i : ι, v i ≠ a := by
  classical rw [wordSymbolCount_eq_card_filter, Finset.card_eq_zero]; simp [Finset.ext_iff]

theorem wordSymbolCount_eq_card_iff {v : ι → α} {a : α} :
    wordSymbolCount v a = Fintype.card ι ↔ ∀ i : ι, v i = a := by
  classical
  rw [wordSymbolCount_eq_card_filter, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]; simp

@[simp]
theorem wordSymbolCount_const [DecidableEq α] (b a : α) :
    wordSymbolCount (fun _ : ι ↦ b) a = if b = a then Fintype.card ι else 0 := by
  rw [wordSymbolCount_eq_card_filter]; split_ifs with h <;> simp [h]

@[simp, grind =]
theorem wordSymbolCount_zero [Zero α] [DecidableEq α] (a : α) :
    wordSymbolCount (0 : ι → α) a = if a = 0 then Fintype.card ι else 0 := by
  rw [wordSymbolCount_eq_card_filter]; split_ifs with ha <;> simp [ha, Ne.symm]

theorem wordSymbolCount_zero_of_ne [Zero α] {a : α} (ha : a ≠ 0) :
    wordSymbolCount (0 : ι → α) a = 0 := by classical simp [ha]

/-- Partition identity: summing symbol multiplicities over a finite alphabet gives `card ι`. -/
@[simp, grind =]
theorem sum_wordSymbolCount [Fintype α] (v : ι → α) :
    ∑ a : α, wordSymbolCount v a = Fintype.card ι := by
  classical
  simp_rw [wordSymbolCount_eq_card_filter]
  exact (Finset.card_eq_sum_card_fiberwise (f := v) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _).symm

/-- Zero-symbol multiplicity plus Hamming weight equals the word length. -/
theorem wordSymbolCount_zero_add_hammingNorm [Zero α] [DecidableEq α] (v : ι → α) :
    wordSymbolCount v 0 + hammingNorm v = Fintype.card ι := by
  rw [wordSymbolCount_eq_card_filter, hammingNorm, Finset.card_filter_add_card_filter_not,
    Finset.card_univ]

theorem wordSymbolCount_zero_eq_card_sub_hammingNorm [Zero α] [DecidableEq α] (v : ι → α) :
    wordSymbolCount v 0 = Fintype.card ι - hammingNorm v := by
  have := wordSymbolCount_zero_add_hammingNorm v; omega

/-- Nonzero symbol multiplicities sum to the Hamming weight. -/
theorem sum_nonzero_wordSymbolCount_eq_hammingNorm [Fintype α] [Zero α] [DecidableEq α]
    (v : ι → α) :
    ∑ a ∈ Finset.univ.filter (· ≠ (0 : α)), wordSymbolCount v a = hammingNorm v := by
  have hsum := sum_wordSymbolCount v
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : α))] at hsum
  have herase : (Finset.univ : Finset α).erase 0 = Finset.univ.filter (· ≠ (0 : α)) := by
    ext a; simp [and_comm]
  rw [herase, ← wordSymbolCount_zero_add_hammingNorm v] at hsum
  exact Nat.add_left_cancel hsum

/-- Reindexing coordinates by an equivalence preserves symbol multiplicities. -/
@[simp]
theorem wordSymbolCount_comp_equiv {κ : Type*} [Fintype κ] (e : κ ≃ ι) (v : ι → α) (a : α) :
    wordSymbolCount (v ∘ e) a = wordSymbolCount v a := by
  classical
  simp only [wordSymbolCount_eq_card_filter, Function.comp_apply]
  exact Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ by simpa using hj)
    (fun _ _ _ _ h ↦ e.injective h) (fun i hi ↦ ⟨e.symm i, by simpa using hi, e.apply_symm_apply i⟩)

theorem wordSymbolCount_comp_left_of_injective {β : Type*} {f : α → β}
    (hf : Function.Injective f) (v : ι → α) (a : α) :
    wordSymbolCount (f ∘ v) (f a) = wordSymbolCount v a := by
  classical simp only [wordSymbolCount_eq_card_filter, Function.comp_apply, hf.eq_iff]

theorem wordSymbolCount_add_const {G : Type*} [AddGroup G] (v : ι → G) (b a : G) :
    wordSymbolCount (fun i ↦ v i + b) a = wordSymbolCount v (a - b) := by
  classical simp only [wordSymbolCount_eq_card_filter, eq_sub_iff_add_eq]

theorem wordSymbolCount_neg {G : Type*} [AddGroup G] (v : ι → G) (a : G) :
    wordSymbolCount (-v) a = wordSymbolCount v (-a) := by
  classical simp only [wordSymbolCount_eq_card_filter, Pi.neg_apply, neg_eq_iff_eq_neg]

theorem wordSymbolCount_smul_of_ne_zero {F : Type*} [DivisionRing F] {c : F} (hc : c ≠ 0)
    (v : ι → F) (a : F) : wordSymbolCount (c • v) a = wordSymbolCount v (c⁻¹ * a) := by
  classical
  have hiff : ∀ i : ι, c * v i = a ↔ v i = c⁻¹ * a := fun i ↦
    ⟨fun h ↦ by rw [← h, inv_mul_cancel_left₀ hc], fun h ↦ by rw [h, mul_inv_cancel_left₀ hc]⟩
  simp only [wordSymbolCount_eq_card_filter, Pi.smul_apply, smul_eq_mul, hiff]

theorem wordSymbolCount_smul_self {F : Type*} [DivisionRing F] {c : F} (hc : c ≠ 0)
    (v : ι → F) (a : F) : wordSymbolCount (c • v) (c * a) = wordSymbolCount v a := by
  rw [wordSymbolCount_smul_of_ne_zero hc, inv_mul_cancel_left₀ hc]
end WordSymbolCount

section CyclicShiftInvariance

variable {R : Type*} [Semiring R]

@[simp]
theorem wordSymbolCount_cyclicShiftEquiv (n : ℕ) (v : Fin n → R) (a : R) :
    wordSymbolCount (cyclicShiftEquiv R n v) a = wordSymbolCount v a := by
  rw [show (cyclicShiftEquiv R n v : Fin n → R) = v ∘ (cyclicShiftPerm n).symm from
    funext fun i ↦ cyclicShiftEquiv_apply n v i, wordSymbolCount_comp_equiv]

@[simp]
theorem wordSymbolCount_cyclicShift (n : ℕ) (v : Fin n → R) (a : R) :
    wordSymbolCount (cyclicShift R n v) a = wordSymbolCount v a := by
  rw [show (cyclicShift R n v : Fin n → R) = v ∘ (cyclicShiftPerm n).symm from
    funext fun i ↦ cyclicShift_apply n v i, wordSymbolCount_comp_equiv]

@[simp]
theorem wordSymbolCount_cyclicShiftEquiv_pow (n k : ℕ) (v : Fin n → R) (a : R) :
    wordSymbolCount (((cyclicShiftEquiv R n) ^ k) v) a = wordSymbolCount v a := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, wordSymbolCount_cyclicShiftEquiv, ih]

end CyclicShiftInvariance

/-! ### Indexed complete weights, monomials, and homogenization operators -/

section IndexedWeightHelpers

/-- Multivariate monomial `∏ j : κ, X j ^ f j` associated with an exponent tuple `f : κ → ℕ`. -/
noncomputable def completeWeightMonomial {κ : Type*} [Fintype κ] (f : κ → ℕ) : MvPolynomial κ ℤ :=
  ∏ j : κ, MvPolynomial.X j ^ f j

theorem completeWeightMonomial_def {κ : Type*} [Fintype κ] (f : κ → ℕ) :
    completeWeightMonomial f = ∏ j : κ, MvPolynomial.X j ^ f j := rfl

@[simp] theorem completeWeightMonomial_zero {κ : Type*} [Fintype κ] :
    completeWeightMonomial (0 : κ → ℕ) = 1 := by simp [completeWeightMonomial_def]

theorem completeWeightMonomial_eq_monomial {κ : Type*} [Fintype κ] (f : κ → ℕ) :
    completeWeightMonomial f = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) 1 := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), completeWeightMonomial_def]; rfl

theorem isHomogeneous_completeWeightMonomial {κ : Type*} [Fintype κ] (f : κ → ℕ) :
    (completeWeightMonomial f).IsHomogeneous (∑ j : κ, f j) :=
  MvPolynomial.IsHomogeneous.prod Finset.univ (fun j ↦ MvPolynomial.X j ^ f j) f
    fun j _ ↦ MvPolynomial.isHomogeneous_X_pow j (f j)

/-- The `u`-indexed complete weight of a word `v : ι → α` along a symbol family `u : κ → α`. -/
noncomputable def indexedCompleteWeight {ι α κ : Type*} [Fintype ι] (u : κ → α) (v : ι → α) :
    κ → ℕ := fun j ↦ wordSymbolCount v (u j)

theorem indexedCompleteWeight_def {ι α κ : Type*} [Fintype ι] (u : κ → α) (v : ι → α) :
    indexedCompleteWeight u v = fun j ↦ wordSymbolCount v (u j) := rfl

@[simp, grind =] theorem indexedCompleteWeight_apply {ι α κ : Type*} [Fintype ι] (u : κ → α)
    (v : ι → α) (j : κ) : indexedCompleteWeight u v j = wordSymbolCount v (u j) := rfl

@[simp] theorem indexedCompleteWeight_comp_equiv {ι ι' α κ : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (u : κ → α) (v : ι → α) :
    indexedCompleteWeight u (v ∘ e) = indexedCompleteWeight u v := by ext j; simp

@[simp] theorem indexedCompleteWeight_cyclicShift {R κ : Type*} [Semiring R] (n : ℕ) (u : κ → R)
    (v : Fin n → R) : indexedCompleteWeight u (cyclicShift R n v) = indexedCompleteWeight u v := by
  ext j; simp

theorem indexedCompleteWeight_zero {ι α κ : Type*} [Fintype ι] [Zero α] {u : κ → α}
    (hu_ne : ∀ j, u j ≠ 0) : indexedCompleteWeight u (0 : ι → α) = 0 :=
  funext fun j ↦ wordSymbolCount_zero_of_ne (hu_ne j)

/-- When `u` enumerates all nonzero elements of `α`, `indexedCompleteWeight u v = 0 ↔ v = 0`. -/
theorem indexedCompleteWeight_eq_zero_iff {ι α κ : Type*} [Fintype ι] [Zero α] {u : κ → α}
    (hu_ne : ∀ j, u j ≠ 0) (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) (v : ι → α) :
    indexedCompleteWeight u v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hv ↦ hv ▸ indexedCompleteWeight_zero hu_ne⟩
  change v i = 0; by_contra hvi
  obtain ⟨j, hj⟩ := hu_surj (v i) hvi
  have hpos : 0 < indexedCompleteWeight u v j := wordSymbolCount_pos_iff.mpr ⟨i, hj.symm⟩
  have hzero : indexedCompleteWeight u v j = 0 := congrFun h j; omega

/-- When `u` bijects onto `{a : α | a ≠ 0}`, `∑ j, indexedCompleteWeight u v j = hammingNorm v`. -/
theorem sum_indexedCompleteWeight_eq_hammingNorm {ι α κ : Type*} [Fintype ι] [Fintype κ]
    [Zero α] [DecidableEq α] {u : κ → α} (hu_ne : ∀ j, u j ≠ 0)
    (hu_inj : Function.Injective u) (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) (v : ι → α) :
    ∑ j : κ, indexedCompleteWeight u v j = hammingNorm v := by
  simp_rw [indexedCompleteWeight_apply, wordSymbolCount_eq_card_filter, Finset.card_filter]
  rw [Finset.sum_comm, hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hvi : v i = 0
  · simp [hvi, (hu_ne _).symm]
  · obtain ⟨j₀, hj₀⟩ := hu_surj (v i) hvi
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀, hvi]
    · intro j _ hj; simp [← hj₀, hu_inj.eq_iff, Ne.symm hj]
    · intro hj₀_mem; exact absurd (Finset.mem_univ j₀) hj₀_mem

/-- Recovering `wordSymbolCount v 0` from `indexedCompleteWeight u v` via `card ι - ∑ j, w j`. -/
theorem zero_count_eq_card_sub_sum_indexedCompleteWeight {ι α κ : Type*} [Fintype ι] [Fintype κ]
    [Zero α] {u : κ → α} (hu_ne : ∀ j, u j ≠ 0) (hu_inj : Function.Injective u)
    (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) (v : ι → α) :
    wordSymbolCount v 0 = Fintype.card ι - ∑ j : κ, indexedCompleteWeight u v j := by
  classical
  rw [sum_indexedCompleteWeight_eq_hammingNorm hu_ne hu_inj hu_surj,
    wordSymbolCount_zero_eq_card_sub_hammingNorm]

/-- Dehomogenization assignment sending `u j ↦ X j` and symbols outside `range u` to `1`. -/
noncomputable def evalToIndexedVar {α κ : Type*} (u : κ → α) (a : α) : MvPolynomial κ ℤ := by
  classical exact if h : ∃ j, u j = a then MvPolynomial.X h.choose else 1

theorem evalToIndexedVar_def {α κ : Type*} (u : κ → α) (a : α) :
    evalToIndexedVar u a =
      @dite _ (∃ j, u j = a) (Classical.propDecidable _)
        (fun h ↦ MvPolynomial.X h.choose) (fun _ ↦ 1) := rfl

theorem evalToIndexedVar_zero {α κ : Type*} [Zero α] {u : κ → α} (hu_ne : ∀ j, u j ≠ 0) :
    evalToIndexedVar u 0 = 1 := by
  rw [evalToIndexedVar_def]; split_ifs with hex
  · obtain ⟨j, hj⟩ := hex; exact absurd hj (hu_ne j)
  · rfl

theorem evalToIndexedVar_apply_u {α κ : Type*} {u : κ → α} (hu_inj : Function.Injective u)
    (j : κ) : evalToIndexedVar u (u j) = MvPolynomial.X j := by
  rw [evalToIndexedVar_def]; split_ifs with hex
  · exact congrArg MvPolynomial.X (hu_inj hex.choose_spec)
  · exact absurd ⟨j, rfl⟩ hex

/-- Degree-`n` homogenization operator embedding `MvPolynomial κ R` into `MvPolynomial α R` along
`u : κ → α` and padding each degree-`m` homogeneous component (`m ≤ n`) with `X a₀ ^ (n - m)`. -/
noncomputable def homogenizeAt {α κ R : Type*} [CommSemiring R] (u : κ → α) (a₀ : α) (n : ℕ) :
    MvPolynomial κ R →ₗ[R] MvPolynomial α R where
  toFun p := ∑ m ∈ Finset.range (n + 1),
    MvPolynomial.homogeneousComponent m (MvPolynomial.rename u p) * MvPolynomial.X a₀ ^ (n - m)
  map_add' _ _ := by simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [AlgHom.map_smul_of_tower, LinearMap.map_smul, smul_mul_assoc, Finset.smul_sum,
      RingHom.id_apply]

theorem homogenizeAt_def {α κ R : Type*} [CommSemiring R] (u : κ → α) (a₀ : α) (n : ℕ)
    (p : MvPolynomial κ R) :
    homogenizeAt u a₀ n p = ∑ m ∈ Finset.range (n + 1),
      MvPolynomial.homogeneousComponent m (MvPolynomial.rename u p) *
        MvPolynomial.X a₀ ^ (n - m) := rfl

@[simp, grind =]
theorem homogenizeAt_apply {α κ R : Type*} [CommSemiring R] (u : κ → α) (a₀ : α) (n : ℕ)
    (p : MvPolynomial κ R) :
    homogenizeAt u a₀ n p = ∑ m ∈ Finset.range (n + 1),
      MvPolynomial.homogeneousComponent m (MvPolynomial.rename u p) *
        MvPolynomial.X a₀ ^ (n - m) := rfl

theorem isHomogeneous_homogenizeAt {α κ R : Type*} [CommSemiring R] (u : κ → α) (a₀ : α) (n : ℕ)
    (p : MvPolynomial κ R) : (homogenizeAt u a₀ n p).IsHomogeneous n := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have h := (MvPolynomial.homogeneousComponent_isHomogeneous m (MvPolynomial.rename u p)).mul
    (MvPolynomial.isHomogeneous_X_pow a₀ (n - m))
  rwa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hm)] at h

theorem homogenizeAt_completeWeightMonomial {α κ : Type*} [Fintype κ] (u : κ → α) (a₀ : α)
    {n : ℕ} {f : κ → ℕ} (hf : ∑ j : κ, f j ≤ n) :
    homogenizeAt u a₀ n (completeWeightMonomial f) =
      MvPolynomial.X a₀ ^ (n - ∑ j : κ, f j) * ∏ j : κ, MvPolynomial.X (u j) ^ f j := by
  have hhom : (MvPolynomial.rename u (completeWeightMonomial f)).IsHomogeneous (∑ j : κ, f j) :=
    (isHomogeneous_completeWeightMonomial f).rename_isHomogeneous
  rw [homogenizeAt_apply, Finset.sum_eq_single (∑ j : κ, f j)]
  · rw [MvPolynomial.homogeneousComponent_eq_self hhom, mul_comm, completeWeightMonomial_def,
      map_prod]; simp
  · intro m _ hm; rw [MvPolynomial.homogeneousComponent_of_mem hhom]; simp [hm]
  · intro hmem; exact absurd (Finset.mem_range_succ_iff.mpr hf) hmem

end IndexedWeightHelpers

end CodingTheory

/-! ### Complete weight distributions and enumerators -/

namespace Set
private lemma univ_erase_zero_eq_image {α κ : Type*} [Fintype α] [Fintype κ] [Zero α]
    [DecidableEq α] {u : κ → α} (hu_ne : ∀ j, u j ≠ 0)
    (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) :
    (Finset.univ : Finset α).erase 0 = Finset.univ.image u := by
  ext a; simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
  exact ⟨fun ha ↦ hu_surj a ha, fun ⟨j, hj⟩ ↦ hj ▸ hu_ne j⟩

private lemma eq_of_card_two_of_ne_zero {α : Type*} [Fintype α] [Zero α]
    (hcard : Fintype.card α = 2) {a₁ : α} (ha₁ : a₁ ≠ 0) (a : α) (ha : a ≠ 0) : a = a₁ := by
  classical
  have huniv : ({0, a₁} : Finset α) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, hcard, Finset.card_pair ha₁.symm]
  rcases Finset.mem_insert.mp (huniv.symm ▸ Finset.mem_univ a) with rfl | hmem
  · exact absurd rfl ha
  · exact Finset.mem_singleton.mp hmem

section IndexedCompleteWeightEnumerator

variable {ι α κ : Type*} [Fintype ι]

/-- Number of codewords in `C` with `u`-indexed complete weight `w : κ → ℕ`. -/
noncomputable def indexedCompleteWeightDist (u : κ → α) (C : Set (ι → α)) (w : κ → ℕ) : ℕ :=
  Nat.card {x : ι → α // x ∈ C ∧ CodingTheory.indexedCompleteWeight u x = w}

theorem indexedCompleteWeightDist_def (u : κ → α) (C : Set (ι → α)) (w : κ → ℕ) :
    C.indexedCompleteWeightDist u w =
      Nat.card {x : ι → α // x ∈ C ∧ CodingTheory.indexedCompleteWeight u x = w} := rfl

theorem indexedCompleteWeightDist_eq_card_filter (u : κ → α) {C : Set (ι → α)} (hC : C.Finite)
    (w : κ → ℕ) :
    C.indexedCompleteWeightDist u w = by
      classical exact #{x ∈ hC.toFinset | CodingTheory.indexedCompleteWeight u x = w} := by
  classical
  refine (Nat.card_eq_card_finite_toFinset
    (hC.subset (t := {x | x ∈ C ∧ CodingTheory.indexedCompleteWeight u x = w})
      fun _ hx ↦ hx.1)).trans ?_
  congr 1; ext x; simp

theorem indexedCompleteWeightDist_eq_zero_of_lt {u : κ → α} {C : Set (ι → α)} {w : κ → ℕ} {j : κ}
    (hw : Fintype.card ι < w j) : C.indexedCompleteWeightDist u w = 0 := by
  rw [indexedCompleteWeightDist_def, Nat.card_eq_zero]; refine .inl ⟨fun x ↦ ?_⟩
  have hle := CodingTheory.wordSymbolCount_le_card x.val (u j)
  have hxj : CodingTheory.wordSymbolCount x.val (u j) = w j := congrFun x.property.2 j; omega

/-- Finite set of `u`-indexed complete weights of nonzero codewords in a finite code `C`. -/
noncomputable def nonzeroCompleteWeights [Zero α] (u : κ → α) {C : Set (ι → α)} (hC : C.Finite) :
    Finset (κ → ℕ) := by
  classical exact (hC.toFinset.filter (· ≠ 0)).image (CodingTheory.indexedCompleteWeight u)

theorem nonzeroCompleteWeights_def [Zero α] (u : κ → α) {C : Set (ι → α)} (hC : C.Finite) :
    C.nonzeroCompleteWeights u hC = by
      classical
      exact (hC.toFinset.filter (· ≠ 0)).image (CodingTheory.indexedCompleteWeight u) := rfl

@[simp, grind =]
theorem mem_nonzeroCompleteWeights_iff [Zero α] (u : κ → α) {C : Set (ι → α)} (hC : C.Finite)
    {w : κ → ℕ} : w ∈ C.nonzeroCompleteWeights u hC ↔
      ∃ c ∈ C, c ≠ 0 ∧ CodingTheory.indexedCompleteWeight u c = w := by
  unfold nonzeroCompleteWeights
  simp only [Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, and_assoc]

/-- The `u`-indexed (nonzero-symbol) complete weight enumerator in `MvPolynomial κ ℤ`. -/
noncomputable def indexedCompleteWeightEnumerator [Fintype κ] (u : κ → α) (C : Set (ι → α)) :
    MvPolynomial κ ℤ := by
  classical exact ∑ w ∈ Fintype.piFinset (fun _ : κ ↦ Finset.range (Fintype.card ι + 1)),
    MvPolynomial.C (C.indexedCompleteWeightDist u w : ℤ) * CodingTheory.completeWeightMonomial w

theorem indexedCompleteWeightEnumerator_def [Fintype κ] (u : κ → α) (C : Set (ι → α)) :
    C.indexedCompleteWeightEnumerator u = by
      classical exact ∑ w ∈ Fintype.piFinset (fun _ : κ ↦ Finset.range (Fintype.card ι + 1)),
        MvPolynomial.C (C.indexedCompleteWeightDist u w : ℤ) *
          CodingTheory.completeWeightMonomial w := rfl

private lemma indexedCompleteWeightEnumerator_eq_sum_piFinset [Fintype κ] [DecidableEq κ]
    (u : κ → α) (C : Set (ι → α)) : C.indexedCompleteWeightEnumerator u =
      ∑ w ∈ Fintype.piFinset (fun _ : κ ↦ Finset.range (Fintype.card ι + 1)),
        MvPolynomial.C (C.indexedCompleteWeightDist u w : ℤ) *
          CodingTheory.completeWeightMonomial w := by
  unfold indexedCompleteWeightEnumerator; congr 1; ext w; simp [Fintype.mem_piFinset]

theorem indexedCompleteWeightEnumerator_eq_sum [Fintype κ] (u : κ → α) {C : Set (ι → α)}
    (hC : C.Finite) :
    C.indexedCompleteWeightEnumerator u =
      ∑ c ∈ hC.toFinset,
        CodingTheory.completeWeightMonomial (CodingTheory.indexedCompleteWeight u c) := by
  classical
  rw [indexedCompleteWeightEnumerator_eq_sum_piFinset, ← Finset.sum_fiberwise_of_maps_to
    (g := CodingTheory.indexedCompleteWeight u)
    (t := Fintype.piFinset (fun _ : κ ↦ Finset.range (Fintype.card ι + 1)))
    (fun x _ ↦ Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_range_succ_iff.mpr (CodingTheory.wordSymbolCount_le_card x (u j)))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ CodingTheory.completeWeightMonomial w)
      (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
    Finset.sum_const, nsmul_eq_mul, indexedCompleteWeightDist_eq_card_filter u hC w, map_natCast]
  congr 3; ext x; simp

@[simp]
theorem coeff_indexedCompleteWeightEnumerator [Fintype κ] (u : κ → α) (C : Set (ι → α))
    (d : κ →₀ ℕ) :
    (C.indexedCompleteWeightEnumerator u).coeff d = C.indexedCompleteWeightDist u d := by
  classical
  rw [indexedCompleteWeightEnumerator_eq_sum_piFinset, MvPolynomial.coeff_sum]
  have hterm : ∀ w : κ → ℕ,
      (MvPolynomial.C (C.indexedCompleteWeightDist u w : ℤ) *
        CodingTheory.completeWeightMonomial w).coeff d =
        if d = Finsupp.equivFunOnFinite.symm w then (C.indexedCompleteWeightDist u w : ℤ) else 0 :=
    fun w ↦ by
      rw [CodingTheory.completeWeightMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial]
  simp_rw [hterm]
  by_cases hd : ∀ j : κ, d j ≤ Fintype.card ι
  · rw [Finset.sum_eq_single (d : κ → ℕ)]
    · simp
    · intro w _ hne; rw [ite_eq_right_iff]
      exact fun heq ↦ absurd (funext fun j ↦ DFunLike.congr_fun heq.symm j) hne
    · intro hmem
      exact absurd (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range_succ_iff.mpr (hd j)) hmem
  · push Not at hd; obtain ⟨j, hj⟩ := hd
    rw [Finset.sum_eq_zero, indexedCompleteWeightDist_eq_zero_of_lt hj, Nat.cast_zero]
    intro w hw; rw [ite_eq_right_iff]; intro heq
    have hwj := Finset.mem_range_succ_iff.mp (Fintype.mem_piFinset.mp hw j)
    have hdj : d j = w j := DFunLike.congr_fun heq j; omega

end IndexedCompleteWeightEnumerator

section CompleteWeightDistribution

variable {ι α : Type*} [Fintype ι] {C : Set (ι → α)}

/-- Number of codewords in `C` with symbol composition `w : α → ℕ`. -/
noncomputable def completeWeightDistribution (C : Set (ι → α)) (w : α → ℕ) : ℕ :=
  Nat.card {x : ι → α // x ∈ C ∧ CodingTheory.wordSymbolCount x = w}

theorem completeWeightDistribution_def (C : Set (ι → α)) (w : α → ℕ) :
    C.completeWeightDistribution w =
      Nat.card {x : ι → α // x ∈ C ∧ CodingTheory.wordSymbolCount x = w} := rfl

theorem completeWeightDistribution_eq_card_filter (hC : C.Finite) (w : α → ℕ) :
    C.completeWeightDistribution w = by
      classical exact #{x ∈ hC.toFinset | CodingTheory.wordSymbolCount x = w} :=
  indexedCompleteWeightDist_eq_card_filter id hC w

theorem completeWeightDistribution_eq_zero_of_sum_ne [Fintype α] {w : α → ℕ}
    (hw : ∑ a : α, w a ≠ Fintype.card ι) : C.completeWeightDistribution w = 0 := by
  rw [completeWeightDistribution_def, Nat.card_eq_zero]
  exact .inl ⟨fun x ↦ hw (by simpa [x.property.2] using CodingTheory.sum_wordSymbolCount x.val)⟩

/-- Homogeneous complete weight enumerator `∑_w A_w(C) ∏_a X_a^(w a)` in `MvPolynomial α ℤ`. -/
noncomputable def completeWeightEnumerator [Fintype α] (C : Set (ι → α)) : MvPolynomial α ℤ := by
  classical
  exact ∑ w ∈ Fintype.piFinset (fun _ : α ↦ Finset.range (Fintype.card ι + 1)),
    MvPolynomial.C (C.completeWeightDistribution w : ℤ) * ∏ a : α, MvPolynomial.X a ^ w a

theorem completeWeightEnumerator_def [Fintype α] (C : Set (ι → α)) :
    C.completeWeightEnumerator = by
      classical
      exact ∑ w ∈ Fintype.piFinset (fun _ : α ↦ Finset.range (Fintype.card ι + 1)),
        MvPolynomial.C (C.completeWeightDistribution w : ℤ) * ∏ a : α, MvPolynomial.X a ^ w a :=
  rfl

theorem completeWeightEnumerator_eq_sum [Fintype α] (hC : C.Finite) :
    C.completeWeightEnumerator =
      ∑ c ∈ hC.toFinset, ∏ a : α, MvPolynomial.X a ^ CodingTheory.wordSymbolCount c a :=
  indexedCompleteWeightEnumerator_eq_sum id hC

@[simp]
theorem coeff_completeWeightEnumerator [Fintype α] (C : Set (ι → α)) (d : α →₀ ℕ) :
    C.completeWeightEnumerator.coeff d = C.completeWeightDistribution d :=
  coeff_indexedCompleteWeightEnumerator id C d

/-- The homogeneous complete weight enumerator is homogeneous of degree `Fintype.card ι`. -/
theorem isHomogeneous_completeWeightEnumerator [Fintype α] (C : Set (ι → α)) :
    C.completeWeightEnumerator.IsHomogeneous (Fintype.card ι) := by
  classical
  change (C.indexedCompleteWeightEnumerator id).IsHomogeneous (Fintype.card ι)
  rw [indexedCompleteWeightEnumerator_eq_sum_piFinset]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ ↦ ?_
  by_cases hsum : ∑ a : α, w a = Fintype.card ι
  · rw [← hsum]; exact (CodingTheory.isHomogeneous_completeWeightMonomial w).C_mul _
  · change IsHomogeneous (MvPolynomial.C (C.completeWeightDistribution w : ℤ) * _) _
    rw [completeWeightDistribution_eq_zero_of_sum_ne hsum, Nat.cast_zero, map_zero, zero_mul]
    exact MvPolynomial.isHomogeneous_zero α ℤ (Fintype.card ι)

/-- Specializing `X 0 ↦ X 0` and `X a ↦ X 1` (`a ≠ 0`) sends `C.completeWeightEnumerator` to
`C.weightEnumerator`. -/
theorem aeval_completeWeightEnumerator_eq_weightEnumerator [Fintype α] [Zero α] [DecidableEq α]
    (C : Set (ι → α)) :
    MvPolynomial.aeval
      (fun a : α ↦ if a = 0 then MvPolynomial.X (0 : Fin 2) else MvPolynomial.X (1 : Fin 2))
      C.completeWeightEnumerator = C.weightEnumerator := by
  have hC : C.Finite := Set.toFinite C
  rw [completeWeightEnumerator_eq_sum hC, Set.weightEnumerator_eq_sum hC, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : α))]
  have herase : (Finset.univ : Finset α).erase 0 = Finset.univ.filter (· ≠ (0 : α)) := by
    ext a; simp [and_comm]
  rw [herase]; simp only [aeval_X, map_pow, ↓reduceIte]
  have hprod : ∏ a ∈ Finset.univ.filter (· ≠ (0 : α)),
      (if a = 0 then (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) else MvPolynomial.X 1) ^
        CodingTheory.wordSymbolCount c a =
      MvPolynomial.X 1 ^ hammingNorm c := by
    rw [Finset.prod_congr rfl (g := fun a ↦ MvPolynomial.X 1 ^ CodingTheory.wordSymbolCount c a)
        (fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]),
      Finset.prod_pow_eq_pow_sum, CodingTheory.sum_nonzero_wordSymbolCount_eq_hammingNorm]
  rw [hprod, CodingTheory.wordSymbolCount_zero_eq_card_sub_hammingNorm]

theorem aeval_completeWeightEnumerator_eq_weightPolynomial [Fintype α] [Zero α] [DecidableEq α]
    (C : Set (ι → α)) : MvPolynomial.aeval
      (fun a : α ↦ if a = 0 then (1 : Polynomial ℤ) else Polynomial.X)
      C.completeWeightEnumerator = C.weightPolynomial := by
  rw [← C.aeval_weightEnumerator, ← C.aeval_completeWeightEnumerator_eq_weightEnumerator,
    ← AlgHom.comp_apply]
  congr 1; ext a; by_cases ha : a = 0 <;> simp [ha]
end CompleteWeightDistribution

section MutualRecoveryAndSpecializations

variable {ι α κ : Type*} [Fintype ι]

/-- Nonzero-weight decomposition `1 + ∑ w ∈ W_C, A_w Z^w` of `C.indexedCompleteWeightEnumerator u`
when `0 ∈ C` and `u` enumerates all nonzero symbols. -/
theorem indexedCompleteWeightEnumerator_eq_one_add_sum_nonzeroCompleteWeights [Fintype κ]
    [Zero α] {u : κ → α} (hu_ne : ∀ j, u j ≠ 0) (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a)
    {C : Set (ι → α)} (hC : C.Finite) (h0 : 0 ∈ C) :
    C.indexedCompleteWeightEnumerator u =
      1 + ∑ w ∈ C.nonzeroCompleteWeights u hC,
        MvPolynomial.C (C.indexedCompleteWeightDist u w : ℤ) *
          CodingTheory.completeWeightMonomial w := by
  classical
  rw [indexedCompleteWeightEnumerator_eq_sum u hC,
    ← Finset.add_sum_erase _ _ (hC.mem_toFinset.mpr h0),
    CodingTheory.indexedCompleteWeight_zero hu_ne,
    CodingTheory.completeWeightMonomial_zero]; congr 1
  have herase : hC.toFinset.erase 0 = hC.toFinset.filter (· ≠ 0) := by ext c; simp [and_comm]
  have himg : C.nonzeroCompleteWeights u hC =
      (hC.toFinset.filter (· ≠ 0)).image (CodingTheory.indexedCompleteWeight u) := by
    ext w; simp [mem_nonzeroCompleteWeights_iff, and_assoc]
  rw [herase, himg, ← Finset.sum_fiberwise_of_maps_to
    (g := CodingTheory.indexedCompleteWeight u) (fun c hc ↦ Finset.mem_image_of_mem _ hc)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨c₀, _, hc₀_ne, rfl⟩ := (mem_nonzeroCompleteWeights_iff u hC).mp (himg ▸ hw)
  have hw_ne := (CodingTheory.indexedCompleteWeight_eq_zero_iff hu_ne hu_surj c₀).not.mpr hc₀_ne
  have hflt_eq : ((hC.toFinset.filter (· ≠ 0)).filter
      (fun c ↦ CodingTheory.indexedCompleteWeight u c = CodingTheory.indexedCompleteWeight u c₀)) =
      hC.toFinset.filter
        (fun c ↦ CodingTheory.indexedCompleteWeight u c =
          CodingTheory.indexedCompleteWeight u c₀) := by
    ext c; simp only [Finset.mem_filter]
    refine ⟨fun ⟨⟨hc, _⟩, heq⟩ ↦ ⟨hc, heq⟩, fun ⟨hc, heq⟩ ↦ ⟨⟨hc, ?_⟩, heq⟩⟩
    rintro rfl; exact hw_ne (heq.symm.trans (CodingTheory.indexedCompleteWeight_zero hu_ne))
  have hcard : #{x ∈ hC.toFinset |
      CodingTheory.indexedCompleteWeight u x = CodingTheory.indexedCompleteWeight u c₀} =
      C.indexedCompleteWeightDist u (CodingTheory.indexedCompleteWeight u c₀) := by
    rw [indexedCompleteWeightDist_eq_card_filter u hC]; congr 1; ext x; simp
  rw [hflt_eq, Finset.sum_congr rfl
      (g := fun _ ↦ CodingTheory.completeWeightMonomial (CodingTheory.indexedCompleteWeight u c₀))
      (fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2]),
    Finset.sum_const, nsmul_eq_mul, hcard, ← MvPolynomial.C_eq_natCast]

/-- Evaluating `C.completeWeightEnumerator` via `CodingTheory.evalToIndexedVar u` recovers
`C.indexedCompleteWeightEnumerator u`. -/
theorem aeval_evalToIndexedVar_completeWeightEnumerator [Fintype α] [Fintype κ] [Zero α]
    {u : κ → α} (hu_ne : ∀ j, u j ≠ 0) (hu_inj : Function.Injective u)
    (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) (C : Set (ι → α)) :
    MvPolynomial.aeval (CodingTheory.evalToIndexedVar u) C.completeWeightEnumerator =
      C.indexedCompleteWeightEnumerator u := by
  classical
  have hC : C.Finite := Set.toFinite C
  rw [completeWeightEnumerator_eq_sum hC, indexedCompleteWeightEnumerator_eq_sum u hC, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : α))]
  simp only [aeval_X, map_pow, CodingTheory.evalToIndexedVar_zero hu_ne, one_pow, one_mul,
    CodingTheory.completeWeightMonomial_def, CodingTheory.indexedCompleteWeight_apply]
  rw [univ_erase_zero_eq_image hu_ne hu_surj, Finset.prod_image (fun _ _ _ _ h ↦ hu_inj h)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [CodingTheory.evalToIndexedVar_apply_u hu_inj]

/-- Homogenizing `C.indexedCompleteWeightEnumerator u` at degree `Fintype.card ι` with `X 0`
recovers `C.completeWeightEnumerator`. -/
theorem homogenizeAt_indexedCompleteWeightEnumerator [Fintype α] [Fintype κ] [Zero α]
    {u : κ → α} (hu_ne : ∀ j, u j ≠ 0) (hu_inj : Function.Injective u)
    (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) (C : Set (ι → α)) :
    CodingTheory.homogenizeAt u (0 : α) (Fintype.card ι) (C.indexedCompleteWeightEnumerator u) =
      C.completeWeightEnumerator := by
  classical
  have hC : C.Finite := Set.toFinite C
  rw [indexedCompleteWeightEnumerator_eq_sum u hC, completeWeightEnumerator_eq_sum hC, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hle : ∑ j : κ, CodingTheory.indexedCompleteWeight u c j ≤ Fintype.card ι := by
    rw [CodingTheory.sum_indexedCompleteWeight_eq_hammingNorm hu_ne hu_inj hu_surj]
    exact hammingNorm_le_card_fintype
  rw [CodingTheory.homogenizeAt_completeWeightMonomial u (0 : α) hle,
    ← CodingTheory.zero_count_eq_card_sub_sum_indexedCompleteWeight hu_ne hu_inj hu_surj c,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : α)),
    univ_erase_zero_eq_image hu_ne hu_surj, Finset.prod_image (fun _ _ _ _ h ↦ hu_inj h)]
  rfl

/-- Equivalence-indexed mutual recovery between homogeneous and nonzero-symbol enumerators. -/
theorem mutual_recovery_completeWeightEnumerator_equiv [Fintype α] [Fintype κ] [Zero α]
    (e : κ ≃ {a : α // a ≠ 0}) (C : Set (ι → α)) :
    MvPolynomial.aeval (CodingTheory.evalToIndexedVar (fun j ↦ (e j : α)))
        C.completeWeightEnumerator = C.indexedCompleteWeightEnumerator (fun j ↦ (e j : α)) ∧
      CodingTheory.homogenizeAt (fun j ↦ (e j : α)) (0 : α) (Fintype.card ι)
        (C.indexedCompleteWeightEnumerator (fun j ↦ (e j : α))) = C.completeWeightEnumerator :=
  have hu_ne : ∀ j, (e j : α) ≠ 0 := fun j ↦ (e j).property
  have hu_inj : Function.Injective (fun j ↦ (e j : α)) := Subtype.val_injective.comp e.injective
  have hu_surj : ∀ a, a ≠ 0 → ∃ j, (e j : α) = a :=
    fun a ha ↦ ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩
  ⟨aeval_evalToIndexedVar_completeWeightEnumerator hu_ne hu_inj hu_surj C,
    homogenizeAt_indexedCompleteWeightEnumerator hu_ne hu_inj hu_surj C⟩

/-- Nonzero-weight expansion of `C.completeWeightEnumerator` with zero-count exponent
`Fintype.card ι - ∑ j, w j`. -/
theorem completeWeightEnumerator_eq_X_zero_pow_add_sum_nonzeroCompleteWeights [Fintype α]
    [Fintype κ] [Zero α] {u : κ → α} (hu_ne : ∀ j, u j ≠ 0) (hu_inj : Function.Injective u)
    (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) {C : Set (ι → α)} (hC : C.Finite) (h0 : 0 ∈ C) :
    C.completeWeightEnumerator =
      MvPolynomial.X (0 : α) ^ Fintype.card ι +
        ∑ w ∈ C.nonzeroCompleteWeights u hC,
          MvPolynomial.C (C.indexedCompleteWeightDist u w : ℤ) *
            MvPolynomial.X (0 : α) ^ (Fintype.card ι - ∑ j : κ, w j) *
            ∏ j : κ, MvPolynomial.X (u j) ^ w j := by
  classical
  rw [← homogenizeAt_indexedCompleteWeightEnumerator hu_ne hu_inj hu_surj C,
    indexedCompleteWeightEnumerator_eq_one_add_sum_nonzeroCompleteWeights hu_ne hu_surj hC h0,
    map_add, map_sum]
  have hone : CodingTheory.homogenizeAt u (0 : α) (Fintype.card ι) (1 : MvPolynomial κ ℤ) =
      MvPolynomial.X (0 : α) ^ Fintype.card ι := by
    rw [← CodingTheory.completeWeightMonomial_zero,
      CodingTheory.homogenizeAt_completeWeightMonomial u (0 : α) (by simp)]; simp
  rw [hone]; congr 1; refine Finset.sum_congr rfl fun w hw ↦ ?_
  obtain ⟨c, _, _, rfl⟩ := (mem_nonzeroCompleteWeights_iff u hC).mp hw
  set wc := CodingTheory.indexedCompleteWeight u c
  have hle : ∑ j : κ, wc j ≤ Fintype.card ι :=
    (CodingTheory.sum_indexedCompleteWeight_eq_hammingNorm hu_ne hu_inj hu_surj c).trans_le
      hammingNorm_le_card_fintype
  have hsmul : MvPolynomial.C (C.indexedCompleteWeightDist u wc : ℤ) *
      CodingTheory.completeWeightMonomial wc =
      (C.indexedCompleteWeightDist u wc : ℤ) • CodingTheory.completeWeightMonomial wc := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hsmul, LinearMap.map_smul, CodingTheory.homogenizeAt_completeWeightMonomial u (0 : α) hle,
    Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]

/-- Evaluating all indexed variables `X j ↦ Polynomial.X` sends
`C.indexedCompleteWeightEnumerator u` to `C.weightPolynomial`. -/
theorem aeval_indexedCompleteWeightEnumerator_eq_weightPolynomial [Fintype κ] [Zero α]
    [DecidableEq α] {u : κ → α} (hu_ne : ∀ j, u j ≠ 0) (hu_inj : Function.Injective u)
    (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) (C : Set (ι → α)) :
    MvPolynomial.aeval (fun _ : κ ↦ Polynomial.X) (C.indexedCompleteWeightEnumerator u) =
      C.weightPolynomial := by
  let _ : Fintype α := Fintype.ofSurjective (Sum.elim (fun _ : Unit ↦ (0 : α)) u) fun a ↦
    if ha : a = 0 then ⟨Sum.inl (), ha.symm⟩ else let ⟨j, hj⟩ := hu_surj a ha; ⟨Sum.inr j, hj⟩
  rw [← aeval_evalToIndexedVar_completeWeightEnumerator hu_ne hu_inj hu_surj C,
    ← C.aeval_completeWeightEnumerator_eq_weightPolynomial]
  have hcomp : (MvPolynomial.aeval (fun _ : κ ↦ (Polynomial.X : Polynomial ℤ))).comp
      (MvPolynomial.aeval (CodingTheory.evalToIndexedVar u)) = MvPolynomial.aeval
        (fun a : α ↦ if a = 0 then (1 : Polynomial ℤ) else Polynomial.X) := by
    ext a; by_cases ha : a = 0
    · simp [ha, CodingTheory.evalToIndexedVar_zero hu_ne]
    · obtain ⟨j, rfl⟩ := hu_surj a ha; simp [ha, CodingTheory.evalToIndexedVar_apply_u hu_inj]
  exact AlgHom.congr_fun hcomp C.completeWeightEnumerator

/-- Binary coincidence: when `κ = Fin 1` enumerates the unique nonzero symbol of `α`, evaluating
`C.weightPolynomial` at `MvPolynomial.X 0` recovers `C.indexedCompleteWeightEnumerator u`. -/
theorem aeval_weightPolynomial_eq_indexedCompleteWeightEnumerator_fin_one [Zero α] [DecidableEq α]
    {u : Fin 1 → α} (hu_ne : ∀ j, u j ≠ 0) (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a)
    (C : Set (ι → α)) : Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) C.weightPolynomial =
      C.indexedCompleteWeightEnumerator u := by
  have hu_inj : Function.Injective u := fun _ _ _ ↦ Subsingleton.elim _ _
  rw [← aeval_indexedCompleteWeightEnumerator_eq_weightPolynomial hu_ne hu_inj hu_surj C]
  have hcomp : (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).comp
      (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℤ))) = AlgHom.id ℤ _ := by
    ext j; fin_cases j; simp
  exact AlgHom.congr_fun hcomp (C.indexedCompleteWeightEnumerator u)

theorem aeval_weightPolynomial_eq_indexedCompleteWeightEnumerator_of_card_two [Fintype α]
    [Zero α] [DecidableEq α] (hcard : Fintype.card α = 2) {a₁ : α} (ha₁ : a₁ ≠ 0)
    (C : Set (ι → α)) : Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) C.weightPolynomial =
      C.indexedCompleteWeightEnumerator (fun _ : Fin 1 ↦ a₁) :=
  aeval_weightPolynomial_eq_indexedCompleteWeightEnumerator_fin_one (fun _ ↦ ha₁)
    (fun a ha ↦ ⟨0, (eq_of_card_two_of_ne_zero hcard ha₁ a ha).symm⟩) C

/-- Binary coincidence for homogeneous enumerators: over `{0, a₁}`, renaming `![0, a₁]` maps
`C.weightEnumerator` to `C.completeWeightEnumerator`. -/
theorem rename_weightEnumerator_eq_completeWeightEnumerator_of_card_two [Fintype α] [Zero α]
    [DecidableEq α] (hcard : Fintype.card α = 2) {a₁ : α} (ha₁ : a₁ ≠ 0) (C : Set (ι → α)) :
    MvPolynomial.rename ![0, a₁] C.weightEnumerator = C.completeWeightEnumerator := by
  rw [← aeval_completeWeightEnumerator_eq_weightEnumerator C]
  have hcomp : (MvPolynomial.rename ![(0 : α), a₁]).comp
      (MvPolynomial.aeval (fun a : α ↦
        if a = 0 then MvPolynomial.X (0 : Fin 2) else MvPolynomial.X (1 : Fin 2))) =
      AlgHom.id ℤ _ := by
    ext a; by_cases ha : a = 0
    · subst ha; simp
    · rw [eq_of_card_two_of_ne_zero hcard ha₁ a ha]; simp [ha₁]
  exact AlgHom.congr_fun hcomp C.completeWeightEnumerator

@[simp] theorem indexedCompleteWeightEnumerator_singleton [Fintype κ] (u : κ → α) (v : ι → α) :
    ({v} : Set (ι → α)).indexedCompleteWeightEnumerator u =
      CodingTheory.completeWeightMonomial (CodingTheory.indexedCompleteWeight u v) := by
  rw [indexedCompleteWeightEnumerator_eq_sum u (Set.finite_singleton v)]; simp

@[simp] theorem completeWeightEnumerator_singleton [Fintype α] (v : ι → α) :
    ({v} : Set (ι → α)).completeWeightEnumerator =
      ∏ a : α, MvPolynomial.X a ^ CodingTheory.wordSymbolCount v a :=
  indexedCompleteWeightEnumerator_singleton id v

@[simp] theorem completeWeightEnumerator_univ [Fintype α] :
    (Set.univ : Set (ι → α)).completeWeightEnumerator =
      (∑ a : α, (MvPolynomial.X a : MvPolynomial α ℤ)) ^ Fintype.card ι := by
  classical
  rw [completeWeightEnumerator_eq_sum (Set.toFinite _)]
  simp only [Set.toFinite_toFinset, Set.toFinset_univ]
  have hprod : ∀ c : ι → α,
      (∏ a : α, (MvPolynomial.X a : MvPolynomial α ℤ) ^ CodingTheory.wordSymbolCount c a) =
        ∏ i : ι, MvPolynomial.X (c i) := fun c ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to (g := c) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Finset.prod_congr rfl (g := fun _ ↦ (MvPolynomial.X a : MvPolynomial α ℤ))
        (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
      Finset.prod_const, CodingTheory.wordSymbolCount_eq_card_filter]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : ι) (a : α) ↦ (MvPolynomial.X a : MvPolynomial α ℤ))]; simp

theorem indexedCompleteWeightEnumerator_univ [Fintype κ] [Zero α] {u : κ → α}
    (hu_ne : ∀ j, u j ≠ 0) (hu_inj : Function.Injective u)
    (hu_surj : ∀ a, a ≠ 0 → ∃ j, u j = a) :
    (Set.univ : Set (ι → α)).indexedCompleteWeightEnumerator u =
      (1 + ∑ j : κ, (MvPolynomial.X j : MvPolynomial κ ℤ)) ^ Fintype.card ι := by
  classical
  let _ : Fintype α := Fintype.ofSurjective (Sum.elim (fun _ : Unit ↦ (0 : α)) u) fun a ↦
    if ha : a = 0 then ⟨Sum.inl (), ha.symm⟩ else let ⟨j, hj⟩ := hu_surj a ha; ⟨Sum.inr j, hj⟩
  rw [← aeval_evalToIndexedVar_completeWeightEnumerator hu_ne hu_inj hu_surj Set.univ,
    completeWeightEnumerator_univ, map_pow, map_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : α)),
    univ_erase_zero_eq_image hu_ne hu_surj, Finset.sum_image (fun _ _ _ _ h ↦ hu_inj h)]
  simp only [aeval_X, CodingTheory.evalToIndexedVar_zero hu_ne]; congr 2
  exact Finset.sum_congr rfl fun j _ ↦ CodingTheory.evalToIndexedVar_apply_u hu_inj j

end MutualRecoveryAndSpecializations

end Set

namespace CodingTheory

section PermutationInvariance

variable {ι ι' R κ : Type*} [Fintype ι] [Fintype ι'] [Semiring R]
  {C : Submodule R (ι → R)} {D : Submodule R (ι' → R)}

/-- Permutation-equivalent linear codes have the same `u`-indexed complete weight enumerator. -/
theorem IsPermutationEquivalent.indexedCompleteWeightEnumerator_eq [Fintype κ] (u : κ → R)
    (h : IsPermutationEquivalent C D) :
    (C : Set (ι → R)).indexedCompleteWeightEnumerator u =
      (D : Set (ι' → R)).indexedCompleteWeightEnumerator u := by
  classical
  obtain ⟨e, rfl⟩ := isPermutationEquivalent_iff.mp h
  have hcard : Fintype.card ι = Fintype.card ι' := Fintype.card_congr e
  have hdist : ∀ w, (C : Set (ι → R)).indexedCompleteWeightDist u w =
      ((LinearEquiv.funCongrLeft R R e.symm '' (C : Set (ι → R)))).indexedCompleteWeightDist u w :=
    fun w ↦ by
      rw [Set.indexedCompleteWeightDist_def, Set.indexedCompleteWeightDist_def]
      exact Nat.card_congr (Equiv.subtypeEquiv (LinearEquiv.funCongrLeft R R e.symm).toEquiv
        fun x ↦ by
          simp only [LinearEquiv.coe_toEquiv, Set.mem_image,
            (LinearEquiv.funCongrLeft R R e.symm).injective.eq_iff, exists_eq_right]
          have hx : (LinearEquiv.funCongrLeft R R e.symm x : ι' → R) = x ∘ e.symm := rfl
          rw [hx, indexedCompleteWeight_comp_equiv])
  rw [Submodule.map_coe, LinearEquiv.coe_toLinearMap]
  simp_rw [Set.indexedCompleteWeightEnumerator_def, hcard, hdist]

/-- Permutation-equivalent linear codes have the same homogeneous complete weight enumerator. -/
theorem IsPermutationEquivalent.completeWeightEnumerator_eq [Fintype R]
    (h : IsPermutationEquivalent C D) :
    (C : Set (ι → R)).completeWeightEnumerator = (D : Set (ι' → R)).completeWeightEnumerator := by
  have hC := Set.toFinite (C : Set (ι → R))
  have hD := Set.toFinite (D : Set (ι' → R))
  rw [Set.completeWeightEnumerator_eq_sum hC, Set.completeWeightEnumerator_eq_sum hD]
  have hid := IsPermutationEquivalent.indexedCompleteWeightEnumerator_eq id h
  rwa [Set.indexedCompleteWeightEnumerator_eq_sum id hC,
    Set.indexedCompleteWeightEnumerator_eq_sum id hD] at hid

end PermutationInvariance

/-! ### Systematic Cartesian authentication codes and Simmons' bound -/

section CartesianAuthentication
private lemma coe_sup_nnrat_eq_sup' {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (f : α → ℚ≥0) : ((s.sup f : ℚ≥0) : ℚ) = s.sup' hs (fun x ↦ (f x : ℚ)) := by
  rw [← Finset.sup'_eq_sup hs]
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun x hx ↦ NNRat.cast_le.mpr (Finset.le_sup' f hx))
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_sup' hs f
  exact heq ▸ Finset.le_sup' (fun x ↦ (f x : ℚ)) hx

variable {K S T : Type*} [Fintype K] [Fintype S] [Fintype T]

/-- Maximum operational impersonation attack success probability under uniform key selection on
`K`: `max_{(s, t) ∈ S × T} |{k ∈ K : e k s = t}| / |K|` (zero if `S`, `T`, or `K` is empty). -/
noncomputable def impersonationProb (e : K → S → T) : ℚ :=
  (((Finset.univ : Finset (S × T)).sup fun st ↦
    (wordSymbolCount (fun k : K ↦ e k st.1) st.2 : ℚ≥0) / (Fintype.card K : ℚ≥0)) : ℚ≥0)

theorem impersonationProb_def (e : K → S → T) :
    impersonationProb e = (((Finset.univ : Finset (S × T)).sup fun st ↦
      (wordSymbolCount (fun k : K ↦ e k st.1) st.2 : ℚ≥0) / (Fintype.card K : ℚ≥0)) : ℚ≥0) := rfl

theorem impersonationProb_nonneg (e : K → S → T) : 0 ≤ impersonationProb e := NNRat.cast_nonneg _

theorem impersonationProb_le_one (e : K → S → T) : impersonationProb e ≤ 1 := by
  rw [impersonationProb_def]
  exact_mod_cast Finset.sup_le fun st _ ↦
    div_le_one_of_le₀ (Nat.cast_le.mpr (wordSymbolCount_le_card _ _)) (Nat.cast_nonneg _)

theorem impersonationProb_eq_sup' [Nonempty S] [Nonempty T] (e : K → S → T) :
    impersonationProb e = (Finset.univ : Finset (S × T)).sup' Finset.univ_nonempty fun st ↦
      (wordSymbolCount (fun k : K ↦ e k st.1) st.2 : ℚ) / (Fintype.card K : ℚ) := by
  rw [impersonationProb_def, coe_sup_nnrat_eq_sup' Finset.univ_nonempty]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun _ _ ↦ by push_cast; rfl

theorem impersonationProb_le_iff [Nonempty S] [Nonempty T] (e : K → S → T) {r : ℚ} :
    impersonationProb e ≤ r ↔ ∀ s : S, ∀ t : T,
      (wordSymbolCount (fun k : K ↦ e k s) t : ℚ) / (Fintype.card K : ℚ) ≤ r := by
  rw [impersonationProb_eq_sup', Finset.sup'_le_iff]
  exact ⟨fun h s t ↦ h (s, t) (Finset.mem_univ _), fun h st _ ↦ h st.1 st.2⟩

/-- Simmons' impersonation lower bound: `1 / |T| ≤ impersonationProb e` whenever `S`, `T`, and `K`
are nonempty. -/
theorem one_div_card_le_impersonationProb [Nonempty S] [Nonempty T] [Nonempty K] (e : K → S → T) :
    (1 : ℚ) / (Fintype.card T : ℚ) ≤ impersonationProb e := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hK : (Fintype.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (0 : ℚ) < Fintype.card T := Nat.cast_pos.mpr Fintype.card_pos
  have hle := Finset.sum_le_sum (s := (Finset.univ : Finset T)) fun t _ ↦
    (impersonationProb_le_iff e).mp le_rfl s₀ t
  simp_rw [div_eq_mul_inv] at hle
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_wordSymbolCount, mul_inv_cancel₀ hK,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  rwa [div_le_iff₀ hT, mul_comm]

/-- Equality in Simmons' impersonation bound holds iff `|{k : e k s = t}| * |T| = |K|` for all
`(s, t)`. -/
theorem impersonationProb_eq_one_div_card_iff [Nonempty S] [Nonempty T] [Nonempty K]
    (e : K → S → T) :
    impersonationProb e = (1 : ℚ) / (Fintype.card T : ℚ) ↔
      ∀ s : S, ∀ t : T,
        wordSymbolCount (fun k : K ↦ e k s) t * Fintype.card T = Fintype.card K := by
  have hK : (Fintype.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hT : (Fintype.card T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun heq s t ↦ ?_, fun h ↦ le_antisymm ((impersonationProb_le_iff e).mpr fun s t ↦ ?_)
    (one_div_card_le_impersonationProb e)⟩
  · have hle : ∀ t' ∈ (Finset.univ : Finset T),
        (wordSymbolCount (fun k : K ↦ e k s) t' : ℚ) / Fintype.card K ≤ 1 / Fintype.card T :=
      fun t' _ ↦ heq ▸ (impersonationProb_le_iff e).mp le_rfl s t'
    have hsum : ∑ t' : T, (wordSymbolCount (fun k : K ↦ e k s) t' : ℚ) / Fintype.card K =
        ∑ _t' : T, (1 : ℚ) / Fintype.card T := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_wordSymbolCount, mul_inv_cancel₀ hK,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul, mul_inv_cancel₀ hT]
    have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp hsum t (Finset.mem_univ t)
    rw [div_eq_div_iff hK hT, one_mul] at hpt; exact_mod_cast hpt
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos),
      one_mul]
    exact_mod_cast (h s t).le

/-- Finite set of valid substitution attack queries `((s, t), (s', t'))` with `∃ k, e k s = t`
and `s' ≠ s`. -/
noncomputable def validSubstitutionQueries (e : K → S → T) : Finset ((S × T) × (S × T)) := by
  classical exact Finset.univ.filter fun q ↦ (∃ k : K, e k q.1.1 = q.1.2) ∧ q.2.1 ≠ q.1.1

theorem validSubstitutionQueries_def (e : K → S → T) :
    validSubstitutionQueries e = by
      classical
      exact Finset.univ.filter fun q ↦ (∃ k : K, e k q.1.1 = q.1.2) ∧ q.2.1 ≠ q.1.1 := rfl

@[simp, grind =]
theorem mem_validSubstitutionQueries_iff {e : K → S → T} {q : (S × T) × (S × T)} :
    q ∈ validSubstitutionQueries e ↔ (∃ k : K, e k q.1.1 = q.1.2) ∧ q.2.1 ≠ q.1.1 := by
  unfold validSubstitutionQueries; simp

theorem validSubstitutionQueries_nonempty [Nontrivial S] [Nonempty K] (e : K → S → T) :
    (validSubstitutionQueries e).Nonempty := by
  obtain ⟨k₀⟩ := ‹Nonempty K›; obtain ⟨s, s', hne⟩ := exists_pair_ne S
  exact ⟨((s, e k₀ s), (s', e k₀ s')),
    mem_validSubstitutionQueries_iff.mpr ⟨⟨k₀, rfl⟩, hne.symm⟩⟩

/-- Maximum operational substitution attack success probability under uniform key selection on `K`
(zero when `|S| ≤ 1` or `K` is empty). -/
noncomputable def substitutionProb (e : K → S → T) : ℚ :=
  (((validSubstitutionQueries e).sup fun q ↦
    (wordSymbolCount (fun k : K ↦ (e k q.1.1, e k q.2.1)) (q.1.2, q.2.2) : ℚ≥0) /
      (wordSymbolCount (fun k : K ↦ e k q.1.1) q.1.2 : ℚ≥0)) : ℚ≥0)

theorem substitutionProb_def (e : K → S → T) :
    substitutionProb e = (((validSubstitutionQueries e).sup fun q ↦
      (wordSymbolCount (fun k : K ↦ (e k q.1.1, e k q.2.1)) (q.1.2, q.2.2) : ℚ≥0) /
        (wordSymbolCount (fun k : K ↦ e k q.1.1) q.1.2 : ℚ≥0)) : ℚ≥0) := rfl

theorem substitutionProb_nonneg (e : K → S → T) : 0 ≤ substitutionProb e := NNRat.cast_nonneg _

theorem substitutionProb_le_one (e : K → S → T) : substitutionProb e ≤ 1 := by
  classical
  rw [substitutionProb_def]
  refine NNRat.cast_le.mpr (Finset.sup_le fun q _ ↦
    div_le_one_of_le₀ (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _))
  rw [wordSymbolCount_eq_card_filter, wordSymbolCount_eq_card_filter]
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hk ⊢; exact hk.1

theorem substitutionProb_eq_sup' [Nontrivial S] [Nonempty K] (e : K → S → T) :
    substitutionProb e =
      (validSubstitutionQueries e).sup' (validSubstitutionQueries_nonempty e) fun q ↦
        (wordSymbolCount (fun k : K ↦ (e k q.1.1, e k q.2.1)) (q.1.2, q.2.2) : ℚ) /
          (wordSymbolCount (fun k : K ↦ e k q.1.1) q.1.2 : ℚ) := by
  rw [substitutionProb_def, coe_sup_nnrat_eq_sup' (validSubstitutionQueries_nonempty e)]
  exact Finset.sup'_congr (validSubstitutionQueries_nonempty e) rfl fun _ _ ↦ by push_cast; rfl

theorem substitutionProb_le_iff [Nontrivial S] [Nonempty K] (e : K → S → T) {r : ℚ} :
    substitutionProb e ≤ r ↔
      ∀ s : S, ∀ t : T, (∃ k : K, e k s = t) → ∀ s' : S, s' ≠ s → ∀ t' : T,
        (wordSymbolCount (fun k : K ↦ (e k s, e k s')) (t, t') : ℚ) /
          (wordSymbolCount (fun k : K ↦ e k s) t : ℚ) ≤ r := by
  rw [substitutionProb_eq_sup', Finset.sup'_le_iff]
  exact ⟨fun h s t hst s' hne t' ↦
      h ((s, t), (s', t')) (mem_validSubstitutionQueries_iff.mpr ⟨hst, hne⟩),
    fun h q hq ↦ by
      obtain ⟨hst, hne⟩ := mem_validSubstitutionQueries_iff.mp hq
      exact h q.1.1 q.1.2 hst q.2.1 hne q.2.2⟩

end CartesianAuthentication

/-! ### Linear-code systematic authentication codes -/

section LinearCodeAuthentication

/-- Encoding rules `E_{(i, u)}(s) = (enc s)_i + u` of the systematic Cartesian authentication code
associated with a linear code `C ≤ (ι → F)` and source bijection `enc : S ≃ C`. -/
def linearCodeAuthRule {ι F S : Type*} [Semiring F] (C : LinearCode F ι) (enc : S ≃ C)
    (k : ι × F) (s : S) : F := (enc s : ι → F) k.1 + k.2

theorem linearCodeAuthRule_def {ι F S : Type*} [Semiring F] (C : LinearCode F ι) (enc : S ≃ C)
    (k : ι × F) (s : S) : linearCodeAuthRule C enc k s = (enc s : ι → F) k.1 + k.2 := rfl

@[simp, grind =]
theorem linearCodeAuthRule_apply {ι F S : Type*} [Semiring F] (C : LinearCode F ι) (enc : S ≃ C)
    (k : ι × F) (s : S) : linearCodeAuthRule C enc k s = (enc s : ι → F) k.1 + k.2 := rfl

/-- Canonical linear-code systematic authentication rules with source state space `C` itself. -/
abbrev canonicalLinearCodeAuthRule {ι F : Type*} [Semiring F] (C : LinearCode F ι) :
    (ι × F) → C → F := linearCodeAuthRule C (Equiv.refl C)

private lemma wordSymbolCount_linearCodeAuthRule {ι F S : Type*} [Ring F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (enc : S ≃ C) (s : S) (t : F) :
    wordSymbolCount (fun k : ι × F ↦ linearCodeAuthRule C enc k s) t = Fintype.card ι := by
  classical
  rw [wordSymbolCount_eq_card_filter, ← Finset.card_univ (α := ι)]
  refine Finset.card_bij (fun (k : ι × F) _ ↦ k.1) (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ hk₁ k₂ hk₂ h1 ↦ ?_) (fun i _ ↦ ⟨(i, t - (enc s : ι → F) i), ?_, rfl⟩)
  · have e1 : (enc s : ι → F) k₁.1 + k₁.2 = t := (Finset.mem_filter.mp hk₁).2
    have e2 : (enc s : ι → F) k₂.1 + k₂.2 = t := (Finset.mem_filter.mp hk₂).2
    rw [h1] at e1; exact Prod.ext h1 (add_left_cancel (e1.trans e2.symm))
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [linearCodeAuthRule_apply]⟩

private lemma wordSymbolCount_pair_linearCodeAuthRule {ι F S : Type*} [Ring F] [Fintype F]
    [Fintype ι] (C : LinearCode F ι) (enc : S ≃ C) (s s' : S) (t t' : F) :
    wordSymbolCount (fun k : ι × F ↦
      (linearCodeAuthRule C enc k s, linearCodeAuthRule C enc k s')) (t, t') =
      wordSymbolCount ((enc s' - enc s : C) : ι → F) (t' - t) := by
  classical
  rw [wordSymbolCount_eq_card_filter, wordSymbolCount_eq_card_filter]
  refine Finset.card_bij (fun (k : ι × F) _ ↦ k.1) (fun k hk ↦ ?_)
    (fun k₁ hk₁ k₂ hk₂ h1 ↦ ?_) (fun i hi ↦ ⟨(i, t - (enc s : ι → F) i), ?_, rfl⟩)
  · have hk' := Prod.mk.inj (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [AddSubgroupClass.coe_sub, Pi.sub_apply]
    simp only [linearCodeAuthRule_apply] at hk'; rw [← hk'.1, ← hk'.2]; abel
  · have e1 := (Prod.mk.inj (Finset.mem_filter.mp hk₁).2).1
    have e2 := (Prod.mk.inj (Finset.mem_filter.mp hk₂).2).1
    simp only [linearCodeAuthRule_apply] at e1 e2
    rw [h1] at e1; exact Prod.ext h1 (add_left_cancel (e1.trans e2.symm))
  · have hi' : (enc s' : ι → F) i - (enc s : ι → F) i = t' - t := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext (by simp) ?_⟩
    simp only [linearCodeAuthRule_apply]
    calc (enc s' : ι → F) i + (t - (enc s : ι → F) i)
        = ((enc s' : ι → F) i - (enc s : ι → F) i) + t := by abel
      _ = (t' - t) + t := by rw [hi']
      _ = t' := sub_add_cancel t' t

/-- Finite set of pairs `(c, u) ∈ (C \ {0}) × F` indexing the substitution-attack maximum of a
linear-code authentication code. -/
noncomputable def nonzeroCodewordSymbolPairs {ι F : Type*} [Semiring F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) : Finset ((ι → F) × F) := by
  classical exact ((Set.toFinite (C : Set (ι → F))).toFinset.filter (· ≠ 0)) ×ˢ Finset.univ

theorem nonzeroCodewordSymbolPairs_def {ι F : Type*} [Semiring F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) : nonzeroCodewordSymbolPairs C = by
      classical
      exact ((Set.toFinite (C : Set (ι → F))).toFinset.filter (· ≠ 0)) ×ˢ Finset.univ := rfl

@[simp, grind =] theorem mem_nonzeroCodewordSymbolPairs_iff {ι F : Type*} [Semiring F]
    [Fintype F] [Fintype ι] {C : LinearCode F ι} {cu : (ι → F) × F} :
    cu ∈ nonzeroCodewordSymbolPairs C ↔ cu.1 ∈ C ∧ cu.1 ≠ 0 := by
  unfold nonzeroCodewordSymbolPairs; simp

theorem nonzeroCodewordSymbolPairs_nonempty {ι F : Type*} [Semiring F] [Fintype F] [Fintype ι]
    (C : LinearCode F ι) (hC : Nontrivial C) : (nonzeroCodewordSymbolPairs C).Nonempty := by
  obtain ⟨c, hc⟩ := exists_ne (0 : C)
  exact ⟨((c : ι → F), 0),
    mem_nonzeroCodewordSymbolPairs_iff.mpr ⟨c.property, ZeroMemClass.coe_eq_zero.not.mpr hc⟩⟩
section FieldAuthBounds

variable {ι F S : Type*} [Field F] [Fintype F] [Fintype ι]

/-- Impersonation probability of `linearCodeAuthRule C enc` achieves Simmons' bound `1 / |F|`. -/
theorem impersonationProb_linearCodeAuthRule [Nonempty ι] [Fintype S] (C : LinearCode F ι)
    (enc : S ≃ C) :
    impersonationProb (linearCodeAuthRule C enc) = (1 : ℚ) / (Fintype.card F : ℚ) := by
  have : Nonempty S := ⟨enc.symm 0⟩
  refine (impersonationProb_eq_one_div_card_iff (linearCodeAuthRule C enc)).mpr fun s t ↦ ?_
  rw [wordSymbolCount_linearCodeAuthRule, Fintype.card_prod]

/-- Substitution probability of `linearCodeAuthRule C enc` equals
`max_{0 ≠ c ∈ C, u ∈ F} wordSymbolCount c u / |ι|` for any nontrivial linear code `C`. -/
theorem substitutionProb_linearCodeAuthRule [Nonempty ι] [Fintype S] (C : LinearCode F ι)
    (enc : S ≃ C) (hC : Nontrivial C) :
    substitutionProb (linearCodeAuthRule C enc) =
      (nonzeroCodewordSymbolPairs C).sup' (nonzeroCodewordSymbolPairs_nonempty C hC) fun cu ↦
        (wordSymbolCount cu.1 cu.2 : ℚ) / (Fintype.card ι : ℚ) := by
  have : Nontrivial C := hC; have : Nontrivial S := enc.nontrivial
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun cu hcu ↦ ?_)
  · rw [substitutionProb_le_iff]; intro s t _ s' hne t'
    rw [wordSymbolCount_pair_linearCodeAuthRule, wordSymbolCount_linearCodeAuthRule]
    have hc_ne : ((enc s' - enc s : C) : ι → F) ≠ 0 :=
      ZeroMemClass.coe_eq_zero.not.mpr (sub_ne_zero.mpr (enc.injective.ne hne))
    exact Finset.le_sup' (s := nonzeroCodewordSymbolPairs C)
      (f := fun cu : (ι → F) × F ↦ (wordSymbolCount cu.1 cu.2 : ℚ) / (Fintype.card ι : ℚ))
      (mem_nonzeroCodewordSymbolPairs_iff (cu := (((enc s' - enc s : C) : ι → F), t' - t)).mpr
        ⟨(enc s' - enc s).property, hc_ne⟩)
  · obtain ⟨hc_mem, hc_ne⟩ := mem_nonzeroCodewordSymbolPairs_iff.mp hcu
    set s := enc.symm 0; set s' := enc.symm ⟨cu.1, hc_mem⟩
    have hs_ne : s' ≠ s := enc.symm.injective.ne (Subtype.ext_iff.not.mpr hc_ne)
    have hq_mem : ((s, (0 : F)), (s', cu.2)) ∈
        validSubstitutionQueries (linearCodeAuthRule C enc) :=
      mem_validSubstitutionQueries_iff.mpr ⟨⟨(i₀, 0), by simp [s]⟩, hs_ne⟩
    rw [substitutionProb_eq_sup']
    have hle := Finset.le_sup' (s := validSubstitutionQueries (linearCodeAuthRule C enc))
      (f := fun q : (S × F) × (S × F) ↦
        (wordSymbolCount (fun k : ι × F ↦
          (linearCodeAuthRule C enc k q.1.1, linearCodeAuthRule C enc k q.2.1))
            (q.1.2, q.2.2) : ℚ) /
          (wordSymbolCount (fun k : ι × F ↦ linearCodeAuthRule C enc k q.1.1) q.1.2 : ℚ)) hq_mem
    rw [wordSymbolCount_pair_linearCodeAuthRule, wordSymbolCount_linearCodeAuthRule] at hle
    have hsub : ((enc s' - enc s : C) : ι → F) = cu.1 := by simp [s, s']
    rwa [hsub, sub_zero] at hle

theorem substitutionProb_linearCodeAuthRule_le_iff [Nonempty ι] [Fintype S] (C : LinearCode F ι)
    (enc : S ≃ C) (hC : Nontrivial C) {r : ℚ} :
    substitutionProb (linearCodeAuthRule C enc) ≤ r ↔
      ∀ c ∈ C, c ≠ 0 → ∀ u : F, (wordSymbolCount c u : ℚ) / (Fintype.card ι : ℚ) ≤ r := by
  rw [substitutionProb_linearCodeAuthRule C enc hC, Finset.sup'_le_iff]
  exact ⟨fun h c hc hc_ne u ↦
      h (c, u) (mem_nonzeroCodewordSymbolPairs_iff (cu := (c, u)).mpr ⟨hc, hc_ne⟩),
    fun h cu hcu ↦ by
      obtain ⟨hc, hc_ne⟩ := mem_nonzeroCodewordSymbolPairs_iff.mp hcu
      exact h cu.1 hc hc_ne cu.2⟩

/-- Exact evaluation `substitutionProb = m / |ι|` from a universal upper bound `m` and an
attaining nonzero codeword and field element. -/
theorem substitutionProb_linearCodeAuthRule_eq_div_of_bounds [Nonempty ι] [Fintype S]
    (C : LinearCode F ι) (enc : S ≃ C) {m : ℕ}
    (hle : ∀ c ∈ C, c ≠ 0 → ∀ u : F, wordSymbolCount c u ≤ m)
    (hex : ∃ c ∈ C, c ≠ 0 ∧ ∃ u : F, wordSymbolCount c u = m) :
    substitutionProb (linearCodeAuthRule C enc) = (m : ℚ) / (Fintype.card ι : ℚ) := by
  obtain ⟨c₀, hc₀, hc₀_ne, u₀, hu₀⟩ := hex
  have hC : Nontrivial C := ⟨⟨c₀, hc₀⟩, 0, Subtype.ext_iff.not.mpr hc₀_ne⟩
  refine le_antisymm ((substitutionProb_linearCodeAuthRule_le_iff C enc hC).mpr fun c hc hc_ne u ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle c hc hc_ne u)) (Nat.cast_nonneg _)) ?_
  by_contra hlt; push Not at hlt
  have h1 := (substitutionProb_linearCodeAuthRule_le_iff C enc hC).mp le_rfl c₀ hc₀ hc₀_ne u₀
  rw [hu₀] at h1; linarith

/-- Lower bound `1 - d_H(C) / |ι| ≤ substitutionProb (linearCodeAuthRule C enc)` for any
nontrivial linear code `C` on a nonempty coordinate set `ι`. -/
theorem one_sub_hammingMinDist_div_le_substitutionProb [DecidableEq F] [Nonempty ι] [Fintype S]
    (C : LinearCode F ι) (enc : S ≃ C) (hC : Nontrivial C) :
    1 - (Set.hammingMinDist (C : Set (ι → F)) : ℚ) / (Fintype.card ι : ℚ) ≤
      substitutionProb (linearCodeAuthRule C enc) := by
  have hbot : C.toAddSubgroup ≠ ⊥ := by
    obtain ⟨c, hc⟩ := exists_ne (0 : C)
    exact fun h ↦ hc (Subtype.ext (AddSubgroup.mem_bot.mp (by rw [← h]; exact c.property)))
  obtain ⟨c₀, hc₀, hc₀_ne, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hbot
  rw [Submodule.coe_toAddSubgroup] at hwt
  have hle := (substitutionProb_linearCodeAuthRule_le_iff C enc hC).mp le_rfl c₀ hc₀ hc₀_ne 0
  have h0 : wordSymbolCount c₀ 0 = Fintype.card ι - Set.hammingMinDist (C : Set (ι → F)) := by
    rw [wordSymbolCount_zero_eq_card_sub_hammingNorm, hwt]
  have hd_le : Set.hammingMinDist (C : Set (ι → F)) ≤ Fintype.card ι := Set.hammingMinDist_le_card
  have hn_ne : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rwa [h0, Nat.cast_sub hd_le, sub_div, div_self hn_ne] at hle

/-- The linear-code authentication code attached to `(C, enc)` is *optimal* if its substitution
probability attains `1 - d_H(C) / |ι|`. -/
def IsOptimalLinearAuthCode [Finite S] (C : LinearCode F ι) (enc : S ≃ C) : Prop := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  exact substitutionProb (linearCodeAuthRule C enc) =
    1 - (Set.hammingMinDist (C : Set (ι → F)) : ℚ) / (Fintype.card ι : ℚ)

theorem isOptimalLinearAuthCode_def [Finite S] (C : LinearCode F ι) (enc : S ≃ C) :
    IsOptimalLinearAuthCode C enc = by
      classical
      let _ : Fintype S := Fintype.ofFinite S
      exact (substitutionProb (linearCodeAuthRule C enc) =
        1 - (Set.hammingMinDist (C : Set (ι → F)) : ℚ) / (Fintype.card ι : ℚ)) := rfl

@[simp, grind =] theorem isOptimalLinearAuthCode_iff [DecidableEq F] [Fintype S]
    {C : LinearCode F ι} {enc : S ≃ C} : IsOptimalLinearAuthCode C enc ↔
      substitutionProb (linearCodeAuthRule C enc) =
        1 - (Set.hammingMinDist (C : Set (ι → F)) : ℚ) / (Fintype.card ι : ℚ) := by
  unfold IsOptimalLinearAuthCode
  have hd : @Set.hammingMinDist ι (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) (C : Set (ι → F)) =
      Set.hammingMinDist (C : Set (ι → F)) :=
    Subsingleton.elim (fun _ : ι ↦ Classical.decEq F) (fun _ : ι ↦ ‹DecidableEq F›) ▸ rfl
  rw [show Fintype.ofFinite S = ‹Fintype S› from Subsingleton.elim _ _, hd]

/-- The linear-code authentication code attached to `(C, enc)` is *almost optimal* if its
substitution probability equals `1 - (d_H(C) - 1) / |ι|`. -/
def IsAlmostOptimalLinearAuthCode [Finite S] (C : LinearCode F ι) (enc : S ≃ C) : Prop := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  exact substitutionProb (linearCodeAuthRule C enc) =
    1 - ((Set.hammingMinDist (C : Set (ι → F)) : ℚ) - 1) / (Fintype.card ι : ℚ)

theorem isAlmostOptimalLinearAuthCode_def [Finite S] (C : LinearCode F ι) (enc : S ≃ C) :
    IsAlmostOptimalLinearAuthCode C enc = by
      classical
      let _ : Fintype S := Fintype.ofFinite S
      exact (substitutionProb (linearCodeAuthRule C enc) =
        1 - ((Set.hammingMinDist (C : Set (ι → F)) : ℚ) - 1) / (Fintype.card ι : ℚ)) := rfl

@[simp, grind =] theorem isAlmostOptimalLinearAuthCode_iff [DecidableEq F] [Fintype S]
    {C : LinearCode F ι} {enc : S ≃ C} : IsAlmostOptimalLinearAuthCode C enc ↔
      substitutionProb (linearCodeAuthRule C enc) =
        1 - ((Set.hammingMinDist (C : Set (ι → F)) : ℚ) - 1) / (Fintype.card ι : ℚ) := by
  unfold IsAlmostOptimalLinearAuthCode
  have hd : @Set.hammingMinDist ι (fun _ ↦ F) _ (fun _ ↦ Classical.decEq F) (C : Set (ι → F)) =
      Set.hammingMinDist (C : Set (ι → F)) :=
    Subsingleton.elim (fun _ : ι ↦ Classical.decEq F) (fun _ : ι ↦ ‹DecidableEq F›) ▸ rfl
  rw [show Fintype.ofFinite S = ‹Fintype S› from Subsingleton.elim _ _, hd]

private lemma subProb_congr {S₂ : Type*} [Nonempty ι] [Fintype S] [Fintype S₂]
    (C : LinearCode F ι) (enc₁ : S ≃ C) (enc₂ : S₂ ≃ C) :
    substitutionProb (linearCodeAuthRule C enc₁) =
      substitutionProb (linearCodeAuthRule C enc₂) := by
  rcases subsingleton_or_nontrivial C with _ | hC
  · have : Subsingleton S := enc₁.injective.subsingleton
    have : Subsingleton S₂ := enc₂.injective.subsingleton
    rw [substitutionProb_def, substitutionProb_def,
      show validSubstitutionQueries (linearCodeAuthRule C enc₁) = ∅ by
        ext q; simp [Subsingleton.elim q.2.1 q.1.1],
      show validSubstitutionQueries (linearCodeAuthRule C enc₂) = ∅ by
        ext q; simp [Subsingleton.elim q.2.1 q.1.1]]; simp
  · rw [substitutionProb_linearCodeAuthRule C enc₁ hC,
      substitutionProb_linearCodeAuthRule C enc₂ hC]

/-- Optimality is independent of the chosen source bijection `enc : S ≃ C`. -/
theorem isOptimalLinearAuthCode_congr {S₂ : Type*} [Nonempty ι] [Finite S] [Finite S₂]
    {C : LinearCode F ι} (enc₁ : S ≃ C) (enc₂ : S₂ ≃ C) :
    IsOptimalLinearAuthCode C enc₁ ↔ IsOptimalLinearAuthCode C enc₂ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S; let _ : Fintype S₂ := Fintype.ofFinite S₂
  rw [isOptimalLinearAuthCode_iff, isOptimalLinearAuthCode_iff, subProb_congr C enc₁ enc₂]

/-- Almost-optimality is independent of the chosen source bijection `enc : S ≃ C`. -/
theorem isAlmostOptimalLinearAuthCode_congr {S₂ : Type*} [Nonempty ι] [Finite S] [Finite S₂]
    {C : LinearCode F ι} (enc₁ : S ≃ C) (enc₂ : S₂ ≃ C) :
    IsAlmostOptimalLinearAuthCode C enc₁ ↔ IsAlmostOptimalLinearAuthCode C enc₂ := by
  classical
  let _ : Fintype S := Fintype.ofFinite S; let _ : Fintype S₂ := Fintype.ofFinite S₂
  rw [isAlmostOptimalLinearAuthCode_iff, isAlmostOptimalLinearAuthCode_iff,
    subProb_congr C enc₁ enc₂]

/-- Symbol-multiplicity characterization of `IsOptimalLinearAuthCode`. -/
theorem isOptimalLinearAuthCode_iff_wordSymbolCount_le [DecidableEq F] [Nonempty ι] [Finite S]
    {C : LinearCode F ι} (enc : S ≃ C) (hC : Nontrivial C) :
    IsOptimalLinearAuthCode C enc ↔ ∀ c ∈ C, c ≠ 0 → ∀ u : F,
      wordSymbolCount c u ≤ Fintype.card ι - Set.hammingMinDist (C : Set (ι → F)) := by
  let _ : Fintype S := Fintype.ofFinite S
  have hd_le : Set.hammingMinDist (C : Set (ι → F)) ≤ Fintype.card ι := Set.hammingMinDist_le_card
  have hn_pos : (0 : ℚ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [isOptimalLinearAuthCode_iff]
  have hlow := one_sub_hammingMinDist_div_le_substitutionProb C enc hC
  have hrhs : 1 - (Set.hammingMinDist (C : Set (ι → F)) : ℚ) / (Fintype.card ι : ℚ) =
      ((Fintype.card ι - Set.hammingMinDist (C : Set (ι → F)) : ℕ) : ℚ) / (Fintype.card ι : ℚ) := by
    rw [Nat.cast_sub hd_le, sub_div, div_self hn_pos.ne']
  refine ⟨fun heq c hc hc_ne u ↦ ?_, fun h ↦ le_antisymm ?_ hlow⟩
  · have h1 := (substitutionProb_linearCodeAuthRule_le_iff C enc hC).mp (heq.trans hrhs).le c hc
      hc_ne u
    rwa [div_le_div_iff_of_pos_right hn_pos, Nat.cast_le] at h1
  · rw [hrhs, substitutionProb_linearCodeAuthRule_le_iff C enc hC]
    exact fun c hc hc_ne u ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr (h c hc hc_ne u)) hn_pos.le

/-- On a nonempty coordinate set, an optimal linear-code authentication code is never
simultaneously almost optimal. -/
theorem IsOptimalLinearAuthCode.not_isAlmostOptimalLinearAuthCode [Nonempty ι] [Finite S]
    {C : LinearCode F ι} {enc : S ≃ C} (hopt : IsOptimalLinearAuthCode C enc) :
    ¬ IsAlmostOptimalLinearAuthCode C enc := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [isOptimalLinearAuthCode_iff] at hopt; rw [isAlmostOptimalLinearAuthCode_iff, hopt]
  have hn : (Fintype.card ι : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  intro heq
  have h1 : (Set.hammingMinDist (C : Set (ι → F)) : ℚ) / Fintype.card ι =
      ((Set.hammingMinDist (C : Set (ι → F)) : ℚ) - 1) / Fintype.card ι := by linarith
  rw [div_eq_div_iff hn hn] at h1
  have h2 : (1 : ℚ) * Fintype.card ι = 0 := by linarith
  simp [hn] at h2

end FieldAuthBounds

end LinearCodeAuthentication

/-! ### Concrete complete-weight and authentication witnesses -/

section ConcreteWitnesses
private lemma hammingMinDist_eq_of_witness {ι F : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) {d : ℕ} {w : ι → F} (hw : w ∈ C) (hw_ne : w ≠ 0)
    (hnorm : hammingNorm w = d) (hle : ∀ v ∈ C, v ≠ 0 → d ≤ hammingNorm v) :
    Set.hammingMinDist (C : Set (ι → F)) = d := by
  have hbot : C.toAddSubgroup ≠ ⊥ := fun h ↦
    hw_ne (AddSubgroup.mem_bot.mp (by rw [← h]; exact hw))
  exact le_antisymm (hnorm ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hw hw_ne)
    ((Set.le_hammingMinDist_iff_hammingNorm hbot).mpr hle)

/-- The cyclic `[4, 2, 2]_3` ternary code `{(a, b, -a, -b) : a, b ∈ ZMod 3}` in `Fin 4 → ZMod 3`. -/
def ternaryAuthOptimalCode : LinearCode (ZMod 3) (Fin 4) :=
  LinearMap.ker ({ toFun := fun v : Fin 4 → ZMod 3 ↦ (v 0 + v 2, v 1 + v 3)
                   map_add' := fun _ _ ↦ by ext <;> simp <;> ring
                   map_smul' := fun _ _ ↦ by ext <;> simp <;> ring } :
    (Fin 4 → ZMod 3) →ₗ[ZMod 3] ZMod 3 × ZMod 3)

@[simp, grind =]
theorem mem_ternaryAuthOptimalCode_iff {v : Fin 4 → ZMod 3} :
    v ∈ ternaryAuthOptimalCode ↔ v 0 + v 2 = 0 ∧ v 1 + v 3 = 0 := by
  simp [ternaryAuthOptimalCode, Prod.ext_iff]

private def ternaryOptVec (a b : ZMod 3) : Fin 4 → ZMod 3 := ![a, b, -a, -b]

private lemma mem_ternaryAuthOptimalCode_iff_exists {v : Fin 4 → ZMod 3} :
    v ∈ ternaryAuthOptimalCode ↔ ∃ a b : ZMod 3, ternaryOptVec a b = v := by
  rw [mem_ternaryAuthOptimalCode_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨v 0, v 1, ?_⟩, fun ⟨a, b, h⟩ ↦ h ▸ by simp [ternaryOptVec]⟩
  ext i; fin_cases i <;>
    simp [ternaryOptVec, eq_neg_of_add_eq_zero_right h0, eq_neg_of_add_eq_zero_right h1]

instance : Nontrivial ternaryAuthOptimalCode :=
  ⟨⟨![1, 0, 2, 0], mem_ternaryAuthOptimalCode_iff.mpr (by decide)⟩, 0, by
    intro h; have := congrFun (congrArg Subtype.val h) 0; revert this; decide⟩

theorem isCyclicCode_ternaryAuthOptimalCode : IsCyclicCode ternaryAuthOptimalCode := by
  intro v hv; obtain ⟨h0, h1⟩ := mem_ternaryAuthOptimalCode_iff.mp hv
  rw [mem_ternaryAuthOptimalCode_iff]; change v 3 + v 1 = 0 ∧ v 0 + v 2 = 0
  rw [add_comm (v 3) (v 1)]; exact ⟨h1, h0⟩

theorem hammingMinDist_ternaryAuthOptimalCode :
    Set.hammingMinDist (ternaryAuthOptimalCode : Set (Fin 4 → ZMod 3)) = 2 :=
  hammingMinDist_eq_of_witness ternaryAuthOptimalCode (w := ![1, 0, 2, 0])
    (mem_ternaryAuthOptimalCode_iff.mpr (by decide)) (by decide) (by decide) fun v hv hne ↦ by
      obtain ⟨a, b, rfl⟩ := mem_ternaryAuthOptimalCode_iff_exists.mp hv
      fin_cases a <;> fin_cases b
      · exact absurd (by decide : ternaryOptVec 0 0 = 0) hne
      all_goals decide

/-- Explicit indexed complete weight enumerator `1 + 4 X_0 X_1 + 4 X_0^2 X_1^2` of
`ternaryAuthOptimalCode` along `![1, 2] : Fin 2 → ZMod 3`. -/
theorem indexedCompleteWeightEnumerator_ternaryAuthOptimalCode :
    (ternaryAuthOptimalCode : Set (Fin 4 → ZMod 3)).indexedCompleteWeightEnumerator ![1, 2] =
      1 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 := by
  have hfin := Set.toFinite (ternaryAuthOptimalCode : Set (Fin 4 → ZMod 3))
  rw [Set.indexedCompleteWeightEnumerator_eq_sum ![1, 2] hfin]
  have hto : hfin.toFinset =
      (Finset.univ : Finset (ZMod 3 × ZMod 3)).image (fun p ↦ ternaryOptVec p.1 p.2) := by
    ext v; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_ternaryAuthOptimalCode_iff_exists]
    simp [Prod.exists]
  rw [hto, Finset.sum_image (fun _ _ _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1))]
  set s₂ : Finset (ZMod 3 × ZMod 3) := {(0, 1), (0, 2), (1, 0), (2, 0)}
  set s₄ : Finset (ZMod 3 × ZMod 3) := {(1, 1), (1, 2), (2, 1), (2, 2)}
  have huniv : (Finset.univ : Finset (ZMod 3 × ZMod 3)) = insert (0, 0) (s₂ ∪ s₄) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_union (by decide)]
  simp only [completeWeightMonomial_def, Fin.prod_univ_two, indexedCompleteWeight_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [wordSymbolCount_eq_card_filter]
  have h0 : #{i : Fin 4 | ternaryOptVec 0 0 i = 1} = 0 ∧
      #{i : Fin 4 | ternaryOptVec 0 0 i = 2} = 0 := by decide
  have hs₂ : ∀ p ∈ s₂, #{i : Fin 4 | ternaryOptVec p.1 p.2 i = 1} = 1 ∧
      #{i : Fin 4 | ternaryOptVec p.1 p.2 i = 2} = 1 := by decide
  have hs₄ : ∀ p ∈ s₄, #{i : Fin 4 | ternaryOptVec p.1 p.2 i = 1} = 2 ∧
      #{i : Fin 4 | ternaryOptVec p.1 p.2 i = 2} = 2 := by decide
  rw [h0.1, h0.2,
    Finset.sum_congr rfl (s₂ := s₂) (g := fun _ ↦ MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1)
      (fun p hp ↦ by rw [(hs₂ p hp).1, (hs₂ p hp).2]),
    Finset.sum_congr rfl (s₂ := s₄) (g := fun _ ↦ MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)
      (fun p hp ↦ by rw [(hs₄ p hp).1, (hs₄ p hp).2]),
    Finset.sum_const, Finset.sum_const, show #s₂ = 4 by decide, show #s₄ = 4 by decide,
    nsmul_eq_mul, nsmul_eq_mul]; ring

/-- `ternaryAuthOptimalCode` yields an *optimal* systematic authentication code (`P_S = 1 / 2`,
and is not almost optimal). -/
theorem isOptimalLinearAuthCode_ternaryAuthOptimalCode :
    IsOptimalLinearAuthCode ternaryAuthOptimalCode (Equiv.refl ternaryAuthOptimalCode) ∧
      ¬ IsAlmostOptimalLinearAuthCode ternaryAuthOptimalCode
        (Equiv.refl ternaryAuthOptimalCode) := by
  let _ : Fintype ternaryAuthOptimalCode := Fintype.ofFinite _
  have hps : substitutionProb (canonicalLinearCodeAuthRule ternaryAuthOptimalCode) = 1 / 2 := by
    have h := substitutionProb_linearCodeAuthRule_eq_div_of_bounds ternaryAuthOptimalCode
      (Equiv.refl _) (m := 2)
      (fun v hv hne u ↦ by
        obtain ⟨a, b, rfl⟩ := mem_ternaryAuthOptimalCode_iff_exists.mp hv
        rw [wordSymbolCount_eq_card_filter]; fin_cases a <;> fin_cases b
        · exact absurd (by decide : ternaryOptVec 0 0 = 0) hne
        all_goals (fin_cases u <;> decide))
      ⟨![1, 0, 2, 0], mem_ternaryAuthOptimalCode_iff.mpr (by decide), by decide, 0, by
        rw [wordSymbolCount_eq_card_filter]; decide⟩
    rw [Fintype.card_fin] at h; norm_num at h; exact h
  have hopt : IsOptimalLinearAuthCode ternaryAuthOptimalCode (Equiv.refl _) := by
    rw [isOptimalLinearAuthCode_iff, hps, hammingMinDist_ternaryAuthOptimalCode, Fintype.card_fin]
    norm_num
  exact ⟨hopt, hopt.not_isAlmostOptimalLinearAuthCode⟩

private def spcVec3 (R : Type*) [AddGroup R] (a b : R) : Fin 3 → R := ![a, b, -(a + b)]

private lemma mem_spc_fin_three_iff {R : Type*} [Ring R] {v : Fin 3 → R} :
    v ∈ singleParityCheckCode R (Fin 3) ↔ ∃ a b : R, spcVec3 R a b = v := by
  rw [mem_singleParityCheckCode, Fin.sum_univ_three]
  refine ⟨fun h ↦ ⟨v 0, v 1, ?_⟩, fun ⟨a, b, h⟩ ↦ h ▸ by simp [spcVec3]⟩
  ext i; fin_cases i <;> simp [spcVec3, eq_neg_of_add_eq_zero_right h]

/-- The binary `[3, 2, 2]_2` single parity-check code yields an *almost-optimal* systematic
authentication code (`P_S = 2 / 3`) that is strictly *not optimal*. -/
theorem isAlmostOptimalLinearAuthCode_singleParityCheckCode_zmod_two :
    let C := singleParityCheckCode (ZMod 2) (Fin 3)
    IsAlmostOptimalLinearAuthCode C (Equiv.refl C) ∧
      ¬ IsOptimalLinearAuthCode C (Equiv.refl C) := by
  intro C; let _ : Fintype C := Fintype.ofFinite C
  have hd : Set.hammingMinDist (C : Set (Fin 3 → ZMod 2)) = 2 :=
    hammingMinDist_eq_of_witness C (w := ![1, 1, 0])
      ((mem_singleParityCheckCode _ _).mpr (by decide)) (by decide) (by decide) fun v hv hne ↦ by
        obtain ⟨a, b, rfl⟩ := mem_spc_fin_three_iff.mp hv
        fin_cases a <;> fin_cases b
        · exact absurd (by decide : spcVec3 (ZMod 2) 0 0 = 0) hne
        all_goals decide
  have hps : substitutionProb (canonicalLinearCodeAuthRule C) = 2 / 3 := by
    have h := substitutionProb_linearCodeAuthRule_eq_div_of_bounds C (Equiv.refl C) (m := 2)
      (fun v hv hne u ↦ by
        obtain ⟨a, b, rfl⟩ := mem_spc_fin_three_iff.mp hv
        rw [wordSymbolCount_eq_card_filter]; fin_cases a <;> fin_cases b
        · exact absurd (by decide : spcVec3 (ZMod 2) 0 0 = 0) hne
        all_goals (fin_cases u <;> decide))
      ⟨![1, 1, 0], (mem_singleParityCheckCode _ _).mpr (by decide), by decide, 1, by
        rw [wordSymbolCount_eq_card_filter]; decide⟩
    rw [Fintype.card_fin] at h; exact h
  exact ⟨by rw [isAlmostOptimalLinearAuthCode_iff, hps, hd, Fintype.card_fin]; norm_num,
    by rw [isOptimalLinearAuthCode_iff, hps, hd, Fintype.card_fin]; norm_num⟩

/-- Explicit indexed complete weight enumerator `1 + 6 X_0 X_1 + X_0^3 + X_1^3` of
`singleParityCheckCode (ZMod 3) (Fin 3)` along `![1, 2]`, distinguishing weight-`3` codewords
`(1, 1, 1)` and `(2, 2, 2)` that collapse in `weightPolynomial`. -/
theorem indexedCompleteWeightEnumerator_singleParityCheckCode_zmod_three :
    (singleParityCheckCode (ZMod 3) (Fin 3) : Set (Fin 3 → ZMod 3)).indexedCompleteWeightEnumerator
        ![1, 2] =
      1 + 6 * MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 := by
  have hfin := Set.toFinite (singleParityCheckCode (ZMod 3) (Fin 3) : Set (Fin 3 → ZMod 3))
  rw [Set.indexedCompleteWeightEnumerator_eq_sum ![1, 2] hfin]
  have hto : hfin.toFinset =
      (Finset.univ : Finset (ZMod 3 × ZMod 3)).image (fun p ↦ spcVec3 (ZMod 3) p.1 p.2) := by
    ext v; rw [Set.Finite.mem_toFinset, SetLike.mem_coe, mem_spc_fin_three_iff]; simp [Prod.exists]
  rw [hto, Finset.sum_image (fun _ _ _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1))]
  set s₁₁ : Finset (ZMod 3 × ZMod 3) := {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)}
  have huniv : (Finset.univ : Finset (ZMod 3 × ZMod 3)) =
      insert (0, 0) (insert (1, 1) (insert (2, 2) s₁₁)) := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide)]
  simp only [completeWeightMonomial_def, Fin.prod_univ_two, indexedCompleteWeight_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [wordSymbolCount_eq_card_filter]
  have h00 : #{i : Fin 3 | spcVec3 (ZMod 3) 0 0 i = 1} = 0 ∧
      #{i : Fin 3 | spcVec3 (ZMod 3) 0 0 i = 2} = 0 := by decide
  have h11 : #{i : Fin 3 | spcVec3 (ZMod 3) 1 1 i = 1} = 3 ∧
      #{i : Fin 3 | spcVec3 (ZMod 3) 1 1 i = 2} = 0 := by decide
  have h22 : #{i : Fin 3 | spcVec3 (ZMod 3) 2 2 i = 1} = 0 ∧
      #{i : Fin 3 | spcVec3 (ZMod 3) 2 2 i = 2} = 3 := by decide
  have hs : ∀ p ∈ s₁₁, #{i : Fin 3 | spcVec3 (ZMod 3) p.1 p.2 i = 1} = 1 ∧
      #{i : Fin 3 | spcVec3 (ZMod 3) p.1 p.2 i = 2} = 1 := by decide
  rw [h00.1, h00.2, h11.1, h11.2, h22.1, h22.2,
    Finset.sum_congr rfl (fun p hp ↦ by rw [(hs p hp).1, (hs p hp).2]),
    Finset.sum_const, show #s₁₁ = 6 by decide, nsmul_eq_mul]; ring

/-- The ternary `[3, 2, 2]_3` single parity-check code has `P_S = 1` (witnessed by `(1, 1, 1)`) and
is *neither optimal nor almost optimal*. -/
theorem not_isOptimal_and_not_isAlmostOptimal_singleParityCheckCode_zmod_three :
    let C := singleParityCheckCode (ZMod 3) (Fin 3)
    ¬ IsOptimalLinearAuthCode C (Equiv.refl C) ∧
      ¬ IsAlmostOptimalLinearAuthCode C (Equiv.refl C) := by
  intro C; let _ : Fintype C := Fintype.ofFinite C
  have hd : Set.hammingMinDist (C : Set (Fin 3 → ZMod 3)) = 2 :=
    hammingMinDist_eq_of_witness C (w := ![1, 2, 0])
      ((mem_singleParityCheckCode _ _).mpr (by decide)) (by decide) (by decide) fun v hv hne ↦ by
        obtain ⟨a, b, rfl⟩ := mem_spc_fin_three_iff.mp hv
        fin_cases a <;> fin_cases b
        · exact absurd (by decide : spcVec3 (ZMod 3) 0 0 = 0) hne
        all_goals decide
  have hps : substitutionProb (canonicalLinearCodeAuthRule C) = 1 := by
    have h := substitutionProb_linearCodeAuthRule_eq_div_of_bounds C (Equiv.refl C) (m := 3)
      (fun v _ _ u ↦ by simpa [Fintype.card_fin] using wordSymbolCount_le_card v u)
      ⟨![1, 1, 1], (mem_singleParityCheckCode _ _).mpr (by decide), by decide, 1, by
        rw [wordSymbolCount_eq_card_filter]; decide⟩
    rw [Fintype.card_fin] at h; norm_num at h; exact h
  exact ⟨by rw [isOptimalLinearAuthCode_iff, hps, hd, Fintype.card_fin]; norm_num,
    by rw [isAlmostOptimalLinearAuthCode_iff, hps, hd, Fintype.card_fin]; norm_num⟩

end ConcreteWitnesses

end CodingTheory

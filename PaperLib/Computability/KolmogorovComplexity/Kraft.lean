module

public import PaperLib.Computability.KolmogorovComplexity.Invariance

/-!
# Canonical Minimal Programs, Sublevel Counting Bounds, and Kraft's Inequality

This module extracts canonical minimal-length halting programs for plain ($C$) and prefix-free ($K$)
Kolmogorov complexity on the normalized universal machines `Computability.univPlainMachine` ($U_C$)
and `Computability.univPrefixMachine` ($U_K$), establishes finiteness and exponential counting
bounds for complexity sublevel sets, proves Kraft's inequality for prefix-free Kolmogorov complexity
in `ℝ≥0∞` and `ℝ`, and derives the existence of incompressible words of every length alongside the
divergence of the plain Kraft series:

- Canonical minimal programs `Computability.minPlainProg` ($p_C^*(x \mid y)$) and
  `Computability.minPrefixProg` ($p_K^*(x \mid y)$) witnessing minimal halting program lengths for
  `Computability.plainComplexityCond` and `Computability.prefixComplexityCond`, together with
  injectivity of `x ↦ minPlainProg x y` and `x ↦ minPrefixProg x y` for every auxiliary word `y`.
- Sublevel finiteness and cardinality bounds
  `Nat.card {x | plainComplexityCond x y < r} ≤ 2 ^ r - 1` and
  `Nat.card {x | prefixComplexityCond x y ≤ r} ≤ 2 ^ r`, together with their unconditional
  specializations to `Computability.plainComplexity` and `Computability.prefixComplexity`.
- Kraft's inequality $\sum_x 2^{-K(x \mid y)} \le 1$ and $\sum_x 2^{-K(x)} \le 1$ in `ℝ≥0∞` and `ℝ`,
  together with `ℝ`-summability of $(2^{-K(x \mid y)})_x$ and $(2^{-K(x)})_x$.
- Existence of conditionally and unconditionally incompressible binary words of every length
  $n \in \mathbb{N}$ ($C(x \mid y) \ge n$ and $C(x) \ge n$ for some $x \in \{0, 1\}^n$), and
  non-summability in `ℝ` of $(2^{-C(x)})_x$.

## Main declarations

- `Computability.minPlainProg`, `Computability.minPrefixProg`,
  `Computability.minPlainProg_injective`, `Computability.minPrefixProg_injective`: canonical
  minimal-length programs on $U_C$ and $U_K$ and their injectivity in the target word.
- `Computability.finite_plainComplexityCond_lt`, `Computability.finite_plainComplexity_lt`,
  `Computability.card_plainComplexityCond_lt`, `Computability.card_plainComplexity_lt`,
  `Computability.finite_prefixComplexityCond_le`, `Computability.finite_prefixComplexity_le`,
  `Computability.card_prefixComplexityCond_le`, `Computability.card_prefixComplexity_le`:
  finiteness and exponential `Nat.card` bounds for plain and prefix-free complexity sublevel sets.
- `Computability.tsum_two_inv_pow_prefixComplexityCond_le_one`,
  `Computability.tsum_two_inv_pow_prefixComplexity_le_one`,
  `Computability.summable_two_inv_pow_prefixComplexityCond`,
  `Computability.summable_two_inv_pow_prefixComplexity`,
  `Computability.tsum_real_two_inv_pow_prefixComplexityCond_le_one`,
  `Computability.tsum_real_two_inv_pow_prefixComplexity_le_one`: Kraft's inequality and
  summability for conditional and unconditional prefix-free Kolmogorov complexity.
- `Computability.exists_length_eq_and_le_plainComplexityCond`,
  `Computability.exists_length_eq_and_le_plainComplexity`,
  `Computability.not_summable_two_inv_pow_plainComplexity`: incompressible binary words of every
  length and divergence of $\sum_x 2^{-C(x)}$ in `ℝ`.
-/

@[expose] public section

namespace Computability

open InformationTheory
open scoped ENNReal

section MinimalPrograms

/-- Chosen minimal-length program on `Computability.univPlainMachine` producing `x` from `y`. -/
noncomputable def minPlainProg (x y : List Bool) : List Bool :=
  Classical.choose (exists_prog_plainComplexityCond x y)

/-- Definitional characterization of `Computability.minPlainProg` via `Classical.choose`. -/
lemma minPlainProg_def (x y : List Bool) :
    minPlainProg x y = Classical.choose (exists_prog_plainComplexityCond x y) := rfl

/-- The length of `Computability.minPlainProg x y` equals
`Computability.plainComplexityCond x y`. -/
@[simp, grind =]
lemma length_minPlainProg (x y : List Bool) :
    (minPlainProg x y).length = plainComplexityCond x y :=
  (Classical.choose_spec (exists_prog_plainComplexityCond x y)).1

/-- `Computability.univPlainMachine` outputs `x` on program `Computability.minPlainProg x y` and
auxiliary input `y`. -/
theorem mem_univPlainMachine_minPlainProg (x y : List Bool) :
    x ∈ univPlainMachine (minPlainProg x y) y :=
  (Classical.choose_spec (exists_prog_plainComplexityCond x y)).2

/-- For every fixed auxiliary input `y`, the minimal-program map
`x ↦ Computability.minPlainProg x y` is injective on `List Bool`. -/
theorem minPlainProg_injective (y : List Bool) :
    Function.Injective (fun x ↦ minPlainProg x y) := by
  intro x₁ x₂ h
  dsimp only at h
  have h₁ := mem_univPlainMachine_minPlainProg x₁ y
  have h₂ := mem_univPlainMachine_minPlainProg x₂ y
  rw [h] at h₁
  exact Part.mem_unique h₁ h₂

/-- Chosen minimal-length program on `Computability.univPrefixMachine` producing `x` from `y`. -/
noncomputable def minPrefixProg (x y : List Bool) : List Bool :=
  Classical.choose (exists_prog_prefixComplexityCond x y)

/-- Definitional characterization of `Computability.minPrefixProg` via `Classical.choose`. -/
lemma minPrefixProg_def (x y : List Bool) :
    minPrefixProg x y = Classical.choose (exists_prog_prefixComplexityCond x y) := rfl

/-- The length of `Computability.minPrefixProg x y` equals
`Computability.prefixComplexityCond x y`. -/
@[simp, grind =]
lemma length_minPrefixProg (x y : List Bool) :
    (minPrefixProg x y).length = prefixComplexityCond x y :=
  (Classical.choose_spec (exists_prog_prefixComplexityCond x y)).1

/-- `Computability.univPrefixMachine` outputs `x` on program `Computability.minPrefixProg x y`
and auxiliary input `y`. -/
theorem mem_univPrefixMachine_minPrefixProg (x y : List Bool) :
    x ∈ univPrefixMachine (minPrefixProg x y) y :=
  (Classical.choose_spec (exists_prog_prefixComplexityCond x y)).2

/-- For every fixed auxiliary input `y`, the minimal-program map
`x ↦ Computability.minPrefixProg x y` is injective on `List Bool`. -/
theorem minPrefixProg_injective (y : List Bool) :
    Function.Injective (fun x ↦ minPrefixProg x y) := by
  intro x₁ x₂ h
  dsimp only at h
  have h₁ := mem_univPrefixMachine_minPrefixProg x₁ y
  have h₂ := mem_univPrefixMachine_minPrefixProg x₂ y
  rw [h] at h₁
  exact Part.mem_unique h₁ h₂

end MinimalPrograms

section SublevelCountingAndKraft

private noncomputable def minPlainProgLt (y : List Bool) (r : ℕ)
    (x : {x : List Bool | plainComplexityCond x y < r}) : {σ : List Bool | σ.length < r} :=
  ⟨minPlainProg x.val y, by rw [Set.mem_ofPred_eq, length_minPlainProg]; exact x.property⟩

private lemma minPlainProgLt_injective (y : List Bool) (r : ℕ) :
    Function.Injective (minPlainProgLt y r) :=
  fun _ _ h ↦ Subtype.ext (minPlainProg_injective y (Subtype.ext_iff.mp h))

/-- For every auxiliary input `y` and bound `r : ℕ`, the sublevel set
`{x : List Bool | plainComplexityCond x y < r}` is finite. -/
theorem finite_plainComplexityCond_lt (y : List Bool) (r : ℕ) :
    {x : List Bool | plainComplexityCond x y < r}.Finite := by
  have : Finite {σ : List Bool | σ.length < r} := (finite_length_lt r).to_subtype
  exact Set.finite_coe_iff.mp
    (Finite.of_injective (minPlainProgLt y r) (minPlainProgLt_injective y r))

/-- For every bound `r : ℕ`, the sublevel set `{x : List Bool | plainComplexity x < r}` is
finite. -/
theorem finite_plainComplexity_lt (r : ℕ) :
    {x : List Bool | plainComplexity x < r}.Finite :=
  finite_plainComplexityCond_lt [] r

/-- For every auxiliary input `y` and bound `r : ℕ`, the finite sublevel set
`{x : List Bool | plainComplexityCond x y < r}` has cardinality at most `2 ^ r - 1` (with
`2 ^ 0 - 1 = 0` at `r = 0`). -/
theorem card_plainComplexityCond_lt (y : List Bool) (r : ℕ) :
    Nat.card {x : List Bool | plainComplexityCond x y < r} ≤ 2 ^ r - 1 := by
  have : Finite {σ : List Bool | σ.length < r} := (finite_length_lt r).to_subtype
  exact (Nat.card_le_card_of_injective (minPlainProgLt y r)
    (minPlainProgLt_injective y r)).trans_eq (natCard_length_lt r)

/-- For every bound `r : ℕ`, the finite sublevel set `{x : List Bool | plainComplexity x < r}`
has cardinality at most `2 ^ r - 1` (with `2 ^ 0 - 1 = 0` at `r = 0`). -/
theorem card_plainComplexity_lt (r : ℕ) :
    Nat.card {x : List Bool | plainComplexity x < r} ≤ 2 ^ r - 1 :=
  card_plainComplexityCond_lt [] r

private noncomputable def minPrefixProgLe (y : List Bool) (r : ℕ)
    (x : {x : List Bool | prefixComplexityCond x y ≤ r}) :
    {σ : List Bool | σ ∈ {p : List Bool | (univPrefixMachine p y).Dom} ∧ σ.length ≤ r} :=
  ⟨minPrefixProg x.val y, (mem_univPrefixMachine_minPrefixProg x.val y).fst,
    by rw [length_minPrefixProg]; exact x.property⟩

private lemma minPrefixProgLe_injective (y : List Bool) (r : ℕ) :
    Function.Injective (minPrefixProgLe y r) :=
  fun _ _ h ↦ Subtype.ext (minPrefixProg_injective y (Subtype.ext_iff.mp h))

/-- For every auxiliary input `y` and bound `r : ℕ`, the sublevel set
`{x : List Bool | prefixComplexityCond x y ≤ r}` is finite. -/
theorem finite_prefixComplexityCond_le (y : List Bool) (r : ℕ) :
    {x : List Bool | prefixComplexityCond x y ≤ r}.Finite := by
  have : Finite {σ : List Bool |
      σ ∈ {p : List Bool | (univPrefixMachine p y).Dom} ∧ σ.length ≤ r} :=
    (finite_mem_and_length_le _ r).to_subtype
  exact Set.finite_coe_iff.mp
    (Finite.of_injective (minPrefixProgLe y r) (minPrefixProgLe_injective y r))

/-- For every bound `r : ℕ`, the sublevel set `{x : List Bool | prefixComplexity x ≤ r}` is
finite. -/
theorem finite_prefixComplexity_le (r : ℕ) :
    {x : List Bool | prefixComplexity x ≤ r}.Finite :=
  finite_prefixComplexityCond_le [] r

/-- For every auxiliary input `y` and bound `r : ℕ`, the finite sublevel set
`{x : List Bool | prefixComplexityCond x y ≤ r}` has cardinality at most `2 ^ r`. -/
theorem card_prefixComplexityCond_le (y : List Bool) (r : ℕ) :
    Nat.card {x : List Bool | prefixComplexityCond x y ≤ r} ≤ 2 ^ r := by
  have : Finite {σ : List Bool |
      σ ∈ {p : List Bool | (univPrefixMachine p y).Dom} ∧ σ.length ≤ r} :=
    (finite_mem_and_length_le _ r).to_subtype
  exact (Nat.card_le_card_of_injective (minPrefixProgLe y r)
    (minPrefixProgLe_injective y r)).trans
    ((isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom y).natCard_length_le r)

/-- For every bound `r : ℕ`, the finite sublevel set `{x : List Bool | prefixComplexity x ≤ r}`
has cardinality at most `2 ^ r`. -/
theorem card_prefixComplexity_le (r : ℕ) :
    Nat.card {x : List Bool | prefixComplexity x ≤ r} ≤ 2 ^ r :=
  card_prefixComplexityCond_le [] r

private noncomputable def minPrefixProgDom (y : List Bool)
    (x : List Bool) : {p : List Bool | (univPrefixMachine p y).Dom} :=
  ⟨minPrefixProg x y, (mem_univPrefixMachine_minPrefixProg x y).fst⟩

private lemma minPrefixProgDom_injective (y : List Bool) :
    Function.Injective (minPrefixProgDom y) :=
  fun _ _ h ↦ minPrefixProg_injective y (Subtype.ext_iff.mp h)

private lemma length_val_minPrefixProgDom (y x : List Bool) :
    (minPrefixProgDom y x).val.length = prefixComplexityCond x y :=
  length_minPrefixProg x y

/-- Kraft's inequality in `ℝ≥0∞` for conditional prefix-free Kolmogorov complexity:
`∑' x : List Bool, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexityCond x y ≤ 1`. -/
theorem tsum_two_inv_pow_prefixComplexityCond_le_one (y : List Bool) :
    (∑' x : List Bool, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexityCond x y) ≤ 1 := by
  have hcomp : (fun x : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ prefixComplexityCond x y) =
      (fun p : {p : List Bool | (univPrefixMachine p y).Dom} ↦
        (2 : ℝ≥0∞)⁻¹ ^ p.val.length) ∘ minPrefixProgDom y := by
    ext x; simp only [Function.comp_apply, length_val_minPrefixProgDom]
  rw [hcomp]
  exact (tsum_comp_le_tsum_of_injective (minPrefixProgDom_injective y) _).trans
    (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom
      y).tsum_ennreal_two_inv_pow_length_le_one

/-- Kraft's inequality in `ℝ≥0∞` for unconditional prefix-free Kolmogorov complexity:
`∑' x : List Bool, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x ≤ 1`. -/
theorem tsum_two_inv_pow_prefixComplexity_le_one :
    (∑' x : List Bool, (2 : ℝ≥0∞)⁻¹ ^ prefixComplexity x) ≤ 1 :=
  tsum_two_inv_pow_prefixComplexityCond_le_one []

/-- For every auxiliary input `y`, the Kraft family `x ↦ (2 : ℝ)⁻¹ ^ prefixComplexityCond x y`
is summable in `ℝ`. -/
theorem summable_two_inv_pow_prefixComplexityCond (y : List Bool) :
    Summable (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ prefixComplexityCond x y) := by
  have hcomp : (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ prefixComplexityCond x y) =
      (fun p : {p : List Bool | (univPrefixMachine p y).Dom} ↦
        (2 : ℝ)⁻¹ ^ p.val.length) ∘ minPrefixProgDom y := by
    ext x; simp only [Function.comp_apply, length_val_minPrefixProgDom]
  rw [hcomp]
  exact (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom
    y).summable_two_inv_pow_length.comp_injective (minPrefixProgDom_injective y)

/-- The unconditional Kraft family `x ↦ (2 : ℝ)⁻¹ ^ prefixComplexity x` is summable in `ℝ`. -/
theorem summable_two_inv_pow_prefixComplexity :
    Summable (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ prefixComplexity x) :=
  summable_two_inv_pow_prefixComplexityCond []

/-- Kraft's inequality in `ℝ` for conditional prefix-free Kolmogorov complexity:
`∑' x : List Bool, (2 : ℝ)⁻¹ ^ prefixComplexityCond x y ≤ 1`. -/
theorem tsum_real_two_inv_pow_prefixComplexityCond_le_one (y : List Bool) :
    (∑' x : List Bool, (2 : ℝ)⁻¹ ^ prefixComplexityCond x y) ≤ 1 := by
  have hpf := isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom y
  refine ((summable_two_inv_pow_prefixComplexityCond y).tsum_le_tsum_of_inj
    (minPrefixProgDom y) (minPrefixProgDom_injective y)
    (fun _ _ ↦ pow_nonneg (inv_nonneg.mpr zero_le_two) _)
    (fun x ↦ by simp only [length_val_minPrefixProgDom, le_refl])
    hpf.summable_two_inv_pow_length).trans hpf.tsum_two_inv_pow_length_le_one

/-- Kraft's inequality in `ℝ` for unconditional prefix-free Kolmogorov complexity:
`∑' x : List Bool, (2 : ℝ)⁻¹ ^ prefixComplexity x ≤ 1`. -/
theorem tsum_real_two_inv_pow_prefixComplexity_le_one :
    (∑' x : List Bool, (2 : ℝ)⁻¹ ^ prefixComplexity x) ≤ 1 :=
  tsum_real_two_inv_pow_prefixComplexityCond_le_one []

end SublevelCountingAndKraft

section IncompressibleAndPlainDivergence

/-- Existence of conditionally incompressible binary words of every length: for every `n : ℕ` and
auxiliary input `y : List Bool`, some word `x` of length `n` satisfies
`n ≤ plainComplexityCond x y`. -/
theorem exists_length_eq_and_le_plainComplexityCond (n : ℕ) (y : List Bool) :
    ∃ x : List Bool, x.length = n ∧ n ≤ plainComplexityCond x y := by
  by_contra h
  have hlt : ∀ x : List Bool, x.length = n → plainComplexityCond x y < n :=
    fun x hx ↦ Nat.lt_of_not_ge fun hge ↦ h ⟨x, hx, hge⟩
  have : Finite {x : List Bool | plainComplexityCond x y < n} :=
    (finite_plainComplexityCond_lt y n).to_subtype
  let f : {x : List Bool // x ∈ stringsOfLength n} →
      {x : List Bool | plainComplexityCond x y < n} :=
    fun x ↦ ⟨x.val, hlt x.val (mem_stringsOfLength.mp x.property)⟩
  have hinj : Function.Injective f := by
    intro x₁ x₂ hxy
    have hval : (f x₁).val = (f x₂).val := congr_arg Subtype.val hxy
    exact Subtype.ext hval
  have hle : Nat.card {x : List Bool // x ∈ stringsOfLength n} ≤ 2 ^ n - 1 :=
    (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexityCond_lt y n)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_stringsOfLength] at hle
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-- Existence of unconditionally incompressible binary words of every length: for every `n : ℕ`,
some word `x` of length `n` satisfies `n ≤ plainComplexity x`. -/
theorem exists_length_eq_and_le_plainComplexity (n : ℕ) :
    ∃ x : List Bool, x.length = n ∧ n ≤ plainComplexity x :=
  exists_length_eq_and_le_plainComplexityCond n []

/-- Divergence of the plain Kolmogorov Kraft series: unlike `Computability.prefixComplexity`, the
family `x ↦ (2 : ℝ)⁻¹ ^ plainComplexity x` is not summable in `ℝ`. -/
theorem not_summable_two_inv_pow_plainComplexity :
    ¬ Summable (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ plainComplexity x) := by
  intro hsum
  obtain ⟨c, hc⟩ := plainComplexity_le_length
  have hinv_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := inv_nonneg.mpr zero_le_two
  have hinv_le_one : (2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_le_two
  have hlevel (n : ℕ) :
      (2 : ℝ)⁻¹ ^ c ≤ ∑ x ∈ stringsOfLength n, (2 : ℝ)⁻¹ ^ plainComplexity x := by
    have hsum_le : ((stringsOfLength n).card : ℝ) * (2 : ℝ)⁻¹ ^ (n + c) ≤
        ∑ x ∈ stringsOfLength n, (2 : ℝ)⁻¹ ^ plainComplexity x := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun x hx ↦ pow_le_pow_of_le_one hinv_nonneg hinv_le_one ?_
      have hxlen : x.length = n := mem_stringsOfLength.mp hx
      exact (hc x).trans (by omega)
    have heq : ((stringsOfLength n).card : ℝ) * (2 : ℝ)⁻¹ ^ (n + c) = (2 : ℝ)⁻¹ ^ c := by
      rw [card_stringsOfLength, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
    exact heq ▸ hsum_le
  have hdisj (r : ℕ) : (↑(Finset.range r) : Set ℕ).PairwiseDisjoint stringsOfLength := by
    intro m _ n _ hmn
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxm hxn
    exact hmn ((mem_stringsOfLength.mp hxm).symm.trans (mem_stringsOfLength.mp hxn))
  have hbound (r : ℕ) :
      (r : ℝ) ≤ (∑' x : List Bool, (2 : ℝ)⁻¹ ^ plainComplexity x) * (2 : ℝ) ^ c := by
    have hbi : (r : ℝ) * (2 : ℝ)⁻¹ ^ c ≤
        ∑ x ∈ stringsLengthLt r, (2 : ℝ)⁻¹ ^ plainComplexity x := by
      rw [stringsLengthLt_def, Finset.sum_biUnion (hdisj r)]
      calc (r : ℝ) * (2 : ℝ)⁻¹ ^ c
          = ∑ _n ∈ Finset.range r, (2 : ℝ)⁻¹ ^ c := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range r, ∑ x ∈ stringsOfLength n, (2 : ℝ)⁻¹ ^ plainComplexity x :=
              Finset.sum_le_sum fun n _ ↦ hlevel n
    have htsum : (r : ℝ) * (2 : ℝ)⁻¹ ^ c ≤ ∑' x : List Bool, (2 : ℝ)⁻¹ ^ plainComplexity x :=
      hbi.trans (hsum.sum_le_tsum (stringsLengthLt r) fun _ _ ↦ pow_nonneg hinv_nonneg _)
    calc (r : ℝ)
        = (r : ℝ) * (2 : ℝ)⁻¹ ^ c * (2 : ℝ) ^ c := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
      _ ≤ (∑' x : List Bool, (2 : ℝ)⁻¹ ^ plainComplexity x) * (2 : ℝ) ^ c :=
            mul_le_mul_of_nonneg_right htsum (pow_nonneg zero_le_two _)
  obtain ⟨r, hr⟩ := exists_nat_gt ((∑' x : List Bool, (2 : ℝ)⁻¹ ^ plainComplexity x) * (2 : ℝ) ^ c)
  exact hr.not_ge (hbound r)

end IncompressibleAndPlainDivergence

end Computability

end

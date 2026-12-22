/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Symmetric Sums, Robin-Hood Transfer, and Maclaurin's Inequality

Building directly on `Finset.powersetCard` and `Multiset.esymm` (`Finset.esymm_map_val`), this
module develops the real-valued elementary symmetric sum `Finset.esymmSum` on arbitrary finite
index sets and proves Maclaurin's arithmetic-mean comparison inequality together with its sharp
equality characterization via two-coordinate Robin-Hood averaging transfers:

1. **Elementary symmetric sums on `Finset ι`**: `Finset.esymmSum`, equivalence with
   `Multiset.esymm` (`Finset.esymmSum_eq_multiset_esymm`), boundary evaluations (`k = 0`, `k = 1`,
   `k = s.card`, `s.card < k`), constant/scaling/congruence laws, positivity, coordinatewise
   monotonicity and strict monotonicity, Pascal insertion (`Finset.esymmSum_insert`), and
   two-coordinate decomposition (`Finset.esymmSum_pair_decomp`).
2. **Two-coordinate Robin-Hood transfer**: exact difference identity
   (`Finset.esymmSum_update_add_sub_sub`), weak monotonicity (`Finset.esymmSum_le_update_add_sub`),
   and strict increase under strict positivity on the remaining coordinates
   (`Finset.esymmSum_lt_update_add_sub`).
3. **Maclaurin's inequality and equality rigidity**: `Finset.esymmSum_le_choose_mul_avg_pow`,
   normalized mean and `1 / k`-power forms (`Finset.esymmSum_div_choose_le_avg_pow`,
   `Finset.esymmSum_div_choose_rpow_le_avg`), strict inequality for non-constant nonnegative tuples
   (`Finset.esymmSum_lt_choose_mul_avg_pow_of_nonneg`), equality characterizations
   (`Finset.esymmSum_eq_choose_mul_avg_pow_iff`,
   `Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg`,
   `Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_one_le`), and `Fin n` specializations.
4. **Concrete witnesses and sharpness**: active `Fin 3` strict inequality and equality witnesses,
   `Fin 2` `k = 1` sharpness for equality rigidity, `Fin 3` `k = 3` sharpness for the strict
   Robin-Hood positivity hypothesis, and `Fin 3` `k = 3` sharpness for nonnegativity.

## Main declarations

* `Finset.esymmSum`, `Finset.esymmSum_def`, `Finset.esymmSum_eq_multiset_esymm`,
  `Finset.esymmSum_zero`, `Finset.esymmSum_one`, `Finset.esymmSum_card`, `Finset.esymmSum_of_gt`,
  `Finset.esymmSum_const`, `Finset.esymmSum_const_one`, `Finset.esymmSum_smul`,
  `Finset.esymmSum_congr`, `Finset.esymmSum_nonneg`, `Finset.esymmSum_pos`,
  `Finset.esymmSum_mono`, `Finset.esymmSum_strictMono`, `Finset.esymmSum_insert`,
  `Finset.esymmSum_erase`, `Finset.esymmSum_pair_decomp`.
* `Finset.esymmSum_update_add_sub_sub`, `Finset.esymmSum_le_update_add_sub`,
  `Finset.esymmSum_lt_update_add_sub`.
* `Finset.esymmSum_le_choose_mul_avg_pow`, `Finset.esymmSum_le_choose_mul_avg_pow_of_pos`,
  `Finset.esymmSum_one_eq_choose_mul_avg_pow`, `Finset.esymmSum_div_choose_le_avg_pow`,
  `Finset.esymmSum_div_choose_rpow_le_avg`, `Finset.esymmSum_lt_choose_mul_avg_pow_of_nonneg`,
  `Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg`,
  `Finset.esymmSum_eq_choose_mul_avg_pow_iff`,
  `Finset.esymmSum_eq_choose_mul_avg_pow_iff_of_one_le`,
  `Finset.esymmSum_univ_le_choose_mul_avg_pow`,
  `Finset.esymmSum_univ_eq_choose_mul_avg_pow_iff`,
  `Finset.esymmSum_univ_eq_choose_mul_avg_pow_iff_of_nonneg`.
* `Finset.esymmSum_fin3_strict_witness`, `Finset.esymmSum_fin3_eq_witness`,
  `Finset.esymmSum_fin2_k1_sharpness_witness`,
  `Finset.esymmSum_fin3_robinHood_pos_sharpness_witness`,
  `Finset.esymmSum_fin3_nonneg_sharpness_witness`.

## References

* Jun Gao, Suyun Jiang, Hong Liu, Maya Sankar, *Generalized Ramsey--Tur\'an density for
  cliques*, arXiv:2403.12919 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Elementary symmetric sums on finite index sets -/

section Basic

variable {ι : Type*}

/-- The `k`-th elementary symmetric sum of a real-valued family `x : ι → ℝ` over a finite index
set `s : Finset ι`, defined as `∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i`. -/
def esymmSum (s : Finset ι) (k : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

theorem esymmSum_def (s : Finset ι) (k : ℕ) (x : ι → ℝ) :
    s.esymmSum k x = ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i :=
  rfl

/-- Bridge identifying `Finset.esymmSum` with Mathlib's `Multiset.esymm` evaluated on `s.val.map x`.
-/
theorem esymmSum_eq_multiset_esymm (s : Finset ι) (k : ℕ) (x : ι → ℝ) :
    s.esymmSum k x = (s.val.map x).esymm k :=
  (Finset.esymm_map_val x s k).symm

@[simp]
theorem esymmSum_zero (s : Finset ι) (x : ι → ℝ) :
    s.esymmSum 0 x = 1 := by
  simp [esymmSum_def]

@[simp]
theorem esymmSum_one (s : Finset ι) (x : ι → ℝ) :
    s.esymmSum 1 x = ∑ i ∈ s, x i := by
  simp [esymmSum_def, powersetCard_one]

@[simp]
theorem esymmSum_card (s : Finset ι) (x : ι → ℝ) :
    s.esymmSum s.card x = ∏ i ∈ s, x i := by
  simp [esymmSum_def]

theorem esymmSum_of_gt (s : Finset ι) {k : ℕ} (hk : s.card < k) (x : ι → ℝ) :
    s.esymmSum k x = 0 := by
  simp [esymmSum_def, powersetCard_eq_empty.mpr hk]

@[simp]
theorem esymmSum_const (s : Finset ι) (k : ℕ) (c : ℝ) :
    s.esymmSum k (fun _ ↦ c) = (Nat.choose s.card k : ℝ) * c ^ k := by
  rw [esymmSum_def]
  have h : ∀ t ∈ s.powersetCard k, ∏ _i ∈ t, c = c ^ k := fun t ht ↦ by
    rw [Finset.prod_const, (mem_powersetCard.mp ht).2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

theorem esymmSum_const_one (s : Finset ι) (k : ℕ) :
    s.esymmSum k (fun _ ↦ 1) = (Nat.choose s.card k : ℝ) := by
  simp

@[simp]
theorem esymmSum_smul (s : Finset ι) (k : ℕ) (c : ℝ) (x : ι → ℝ) :
    s.esymmSum k (c • x) = c ^ k * s.esymmSum k x := by
  rw [esymmSum_def, esymmSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hcard : t.card = k := (mem_powersetCard.mp ht).2
  simp [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hcard]

theorem esymmSum_congr (s : Finset ι) (k : ℕ) {x y : ι → ℝ} (h : ∀ i ∈ s, x i = y i) :
    s.esymmSum k x = s.esymmSum k y := by
  rw [esymmSum_def, esymmSum_def]
  refine Finset.sum_congr rfl fun t ht ↦ Finset.prod_congr rfl fun i hi ↦
    h i ((mem_powersetCard.mp ht).1 hi)

theorem esymmSum_nonneg (s : Finset ι) (k : ℕ) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    0 ≤ s.esymmSum k x := by
  rw [esymmSum_def]
  exact Finset.sum_nonneg fun t ht ↦
    Finset.prod_nonneg fun i hi ↦ hx i ((mem_powersetCard.mp ht).1 hi)

theorem esymmSum_pos (s : Finset ι) {k : ℕ} (hk : k ≤ s.card) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) :
    0 < s.esymmSum k x := by
  rw [esymmSum_def]
  exact Finset.sum_pos
    (fun t ht ↦ Finset.prod_pos fun i hi ↦ hx i ((mem_powersetCard.mp ht).1 hi))
    (powersetCard_nonempty.mpr hk)

/-- Coordinatewise monotonicity of `esymmSum` on the nonnegative orthant. -/
theorem esymmSum_mono (s : Finset ι) (k : ℕ) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hxy : ∀ i ∈ s, x i ≤ y i) :
    s.esymmSum k x ≤ s.esymmSum k y := by
  rw [esymmSum_def, esymmSum_def]
  refine Finset.sum_le_sum fun t ht ↦ Finset.prod_le_prod₀
    (fun i hi ↦ hx i ((mem_powersetCard.mp ht).1 hi))
    (fun i hi ↦ hxy i ((mem_powersetCard.mp ht).1 hi))

/-- Strict coordinatewise monotonicity of `esymmSum` on the positive orthant for `1 ≤ k ≤ s.card`.
-/
theorem esymmSum_strictMono (s : Finset ι) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ s.card)
    {x y : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i) (hxy : ∀ i ∈ s, x i ≤ y i)
    (hlt : ∃ i ∈ s, x i < y i) :
    s.esymmSum k x < s.esymmSum k y := by
  classical
  rcases hlt with ⟨i₀, hi₀, hlt₀⟩
  rw [esymmSum_def, esymmSum_def]
  refine Finset.sum_lt_sum (fun t ht ↦ Finset.prod_le_prod₀
    (fun i hi ↦ (hx i ((mem_powersetCard.mp ht).1 hi)).le)
    (fun i hi ↦ hxy i ((mem_powersetCard.mp ht).1 hi))) ?_
  have hcard : k - 1 ≤ (s.erase i₀).card := by
    rw [card_erase_of_mem hi₀]
    omega
  obtain ⟨t₀, ht₀_sub, ht₀_card⟩ := exists_subset_card_eq hcard
  have hi₀_not : i₀ ∉ t₀ := fun h ↦ (mem_erase.mp (ht₀_sub h)).1 rfl
  refine ⟨insert i₀ t₀, mem_powersetCard.mpr ⟨insert_subset hi₀ (ht₀_sub.trans (erase_subset _ _)),
    by rw [card_insert_of_notMem hi₀_not, ht₀_card]; omega⟩, ?_⟩
  rw [prod_insert hi₀_not, prod_insert hi₀_not]
  have hprod_pos : 0 < ∏ i ∈ t₀, x i :=
    Finset.prod_pos fun i hi ↦ hx i (erase_subset _ _ (ht₀_sub hi))
  have hprod_le : ∏ i ∈ t₀, x i ≤ ∏ i ∈ t₀, y i :=
    Finset.prod_le_prod₀
      (fun i hi ↦ (hx i (erase_subset _ _ (ht₀_sub hi))).le)
      (fun i hi ↦ hxy i (erase_subset _ _ (ht₀_sub hi)))
  calc
    x i₀ * ∏ i ∈ t₀, x i < y i₀ * ∏ i ∈ t₀, x i := mul_lt_mul_of_pos_right hlt₀ hprod_pos
    _ ≤ y i₀ * ∏ i ∈ t₀, y i :=
      mul_le_mul_of_nonneg_left hprod_le ((hx i₀ hi₀).trans hlt₀).le

/-- Pascal recursion for `esymmSum` under element insertion. -/
theorem esymmSum_insert [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s) (k : ℕ)
    (x : ι → ℝ) :
    (insert a s).esymmSum (k + 1) x = s.esymmSum (k + 1) x + x a * s.esymmSum k x := by
  rw [esymmSum_def, powersetCard_succ_insert ha]
  have hdisj : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
    rw [disjoint_left]
    intro t ht₁ ht₂
    rcases mem_image.mp ht₂ with ⟨u, _, rfl⟩
    exact ha ((mem_powersetCard.mp ht₁).1 (mem_insert_self a u))
  rw [sum_union hdisj, ← esymmSum_def]
  congr 1
  have hinj : Set.InjOn (insert a) (s.powersetCard k : Set (Finset ι)) := by
    intro u hu v hv huv
    have hau : a ∉ u := fun h ↦ ha ((mem_powersetCard.mp hu).1 h)
    have hav : a ∉ v := fun h ↦ ha ((mem_powersetCard.mp hv).1 h)
    simpa [erase_insert hau, erase_insert hav] using congrArg (fun w ↦ w.erase a) huv
  rw [sum_image hinj, esymmSum_def, mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hat : a ∉ t := fun h ↦ ha ((mem_powersetCard.mp ht).1 h)
  rw [prod_insert hat]

/-- Expansion of `s.esymmSum (k + 1) x` with respect to a single coordinate `i ∈ s`. -/
theorem esymmSum_erase [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℕ)
    (x : ι → ℝ) :
    s.esymmSum (k + 1) x = (s.erase i).esymmSum (k + 1) x + x i * (s.erase i).esymmSum k x := by
  conv_lhs => rw [← insert_erase hi]
  exact esymmSum_insert (notMem_erase i s) k x

/-- Two-coordinate decomposition of `s.esymmSum k x` for distinct `i, j ∈ s` and `2 ≤ k`. -/
theorem esymmSum_pair_decomp [DecidableEq ι] {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {k : ℕ} (hk : 2 ≤ k) (x : ι → ℝ) :
    s.esymmSum k x =
      ((s.erase i).erase j).esymmSum k x +
      (x i + x j) * ((s.erase i).erase j).esymmSum (k - 1) x +
      (x i * x j) * ((s.erase i).erase j).esymmSum (k - 2) x := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have h1 := esymmSum_erase hi (m + 1) x
  have h2 := esymmSum_erase hj' (m + 1) x
  have h3 := esymmSum_erase hj' m x
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  rw [h1, h2, h3]
  ring

end Basic

/-! ### 2. Two-coordinate Robin-Hood transfer -/

section RobinHood

variable {ι : Type*} [DecidableEq ι]

/-- Exact change in `s.esymmSum k x` under a two-coordinate transfer
`(x i, x j) ↦ (x i + δ, x j - δ)` for `2 ≤ k`. -/
theorem esymmSum_update_add_sub_sub {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {k : ℕ} (hk : 2 ≤ k) (x : ι → ℝ) (δ : ℝ) :
    s.esymmSum k (Function.update (Function.update x i (x i + δ)) j (x j - δ)) -
      s.esymmSum k x =
      δ * (x j - x i - δ) * ((s.erase i).erase j).esymmSum (k - 2) x := by
  let x' : ι → ℝ := Function.update (Function.update x i (x i + δ)) j (x j - δ)
  have hcongr : ∀ r ∈ (s.erase i).erase j, x' r = x r := fun r hr ↦ by
    have hrj : r ≠ j := (mem_erase.mp hr).1
    have hri : r ≠ i := (mem_erase.mp (mem_erase.mp hr).2).1
    simp [x', hrj, hri]
  have hxi' : x' i = x i + δ := by simp [x', hij]
  have hxj' : x' j = x j - δ := by simp [x']
  rw [esymmSum_pair_decomp hi hj hij hk x', esymmSum_pair_decomp hi hj hij hk x,
    esymmSum_congr _ k hcongr, esymmSum_congr _ (k - 1) hcongr, esymmSum_congr _ (k - 2) hcongr,
    hxi', hxj']
  ring

/-- **Weak Robin-Hood transfer**: shifting mass `0 ≤ δ ≤ x j - x i` from a larger coordinate
`x j` to a smaller coordinate `x i` never decreases `s.esymmSum k x` on nonnegative families. -/
theorem esymmSum_le_update_add_sub {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) {x : ι → ℝ} (hx : ∀ r ∈ s, 0 ≤ x r)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : x i + δ ≤ x j) :
    s.esymmSum k x ≤
      s.esymmSum k (Function.update (Function.update x i (x i + δ)) j (x j - δ)) := by
  let x' : ι → ℝ := Function.update (Function.update x i (x i + δ)) j (x j - δ)
  match k with
  | 0 => simp
  | 1 =>
    have hsum : ∑ r ∈ s, x' r = ∑ r ∈ s, x r := by
      rw [← add_sum_erase s x' hi, ← add_sum_erase s x hi]
      have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
      rw [← add_sum_erase (s.erase i) x' hj', ← add_sum_erase (s.erase i) x hj']
      have hcongr : ∀ r ∈ (s.erase i).erase j, x' r = x r := fun r hr ↦ by
        simp [x', (mem_erase.mp hr).1, (mem_erase.mp (mem_erase.mp hr).2).1]
      rw [sum_congr rfl hcongr]
      have hxi' : x' i = x i + δ := by simp [x', hij]
      have hxj' : x' j = x j - δ := by simp [x']
      rw [hxi', hxj']
      ring
    simpa [esymmSum_one, x'] using hsum.ge
  | m + 2 =>
    have hdiff := esymmSum_update_add_sub_sub hi hj hij (by omega : 2 ≤ m + 2) x δ
    have hnonneg : 0 ≤ ((s.erase i).erase j).esymmSum (m + 2 - 2) x :=
      esymmSum_nonneg _ _ fun r hr ↦ hx r (erase_subset _ _ (erase_subset _ _ hr))
    have hmul : 0 ≤ δ * (x j - x i - δ) * ((s.erase i).erase j).esymmSum (m + 2 - 2) x :=
      mul_nonneg (mul_nonneg hδ (by linarith)) hnonneg
    linarith

/-- **Strict Robin-Hood transfer**: for `2 ≤ k ≤ s.card`, shifting mass `0 < δ < x j - x i`
strictly increases `s.esymmSum k x` whenever all remaining coordinates in `(s.erase i).erase j`
are strictly positive. -/
theorem esymmSum_lt_update_add_sub {s : Finset ι} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {k : ℕ} (hk₁ : 2 ≤ k) (hk₂ : k ≤ s.card)
    {x : ι → ℝ} (hx : ∀ r ∈ (s.erase i).erase j, 0 < x r)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : x i + δ < x j) :
    s.esymmSum k x <
      s.esymmSum k (Function.update (Function.update x i (x i + δ)) j (x j - δ)) := by
  have hdiff := esymmSum_update_add_sub_sub hi hj hij hk₁ x δ
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hcard : k - 2 ≤ ((s.erase i).erase j).card := by
    rw [card_erase_of_mem hj', card_erase_of_mem hi]
    omega
  have hpos : 0 < ((s.erase i).erase j).esymmSum (k - 2) x :=
    esymmSum_pos _ hcard hx
  have hmul : 0 < δ * (x j - x i - δ) * ((s.erase i).erase j).esymmSum (k - 2) x :=
    mul_pos (mul_pos hδ (by linarith)) hpos
  linarith

end RobinHood

/-! ### 3. Maclaurin's inequality and equality characterization -/

section Maclaurin

variable {ι : Type*}

/-- Private helper: if a family on a nonempty finset `s` is not constant equal to its average `μ`,
there exist indices `i, j ∈ s` with `x i < μ < x j`. -/
private lemma exists_lt_avg_and_avg_lt {s : Finset ι} (hs : s.Nonempty) {x : ι → ℝ}
    (hne : ∃ r ∈ s, x r ≠ (∑ i ∈ s, x i) / (s.card : ℝ)) :
    ∃ i ∈ s, ∃ j ∈ s,
      x i < (∑ r ∈ s, x r) / (s.card : ℝ) ∧ (∑ r ∈ s, x r) / (s.card : ℝ) < x j := by
  set μ : ℝ := (∑ r ∈ s, x r) / (s.card : ℝ)
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hsum_zero : ∑ r ∈ s, (x r - μ) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hmul : (s.card : ℝ) * μ = ∑ r ∈ s, x r := mul_div_cancel₀ _ hs_pos.ne'
    linarith
  have hi : ∃ i ∈ s, x i < μ := by
    by_contra h
    push Not at h
    have hzero : ∀ r ∈ s, x r - μ = 0 :=
      (sum_eq_zero_iff_of_nonneg fun r hr ↦ sub_nonneg.mpr (h r hr)).mp hsum_zero
    rcases hne with ⟨r, hr, hne_r⟩
    exact hne_r (sub_eq_zero.mp (hzero r hr))
  have hj : ∃ j ∈ s, μ < x j := by
    by_contra h
    push Not at h
    have hsum_zero' : ∑ r ∈ s, (μ - x r) = 0 := by
      have : ∑ r ∈ s, (μ - x r) = -(∑ r ∈ s, (x r - μ)) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun r _ ↦ by ring
      linarith
    have hzero : ∀ r ∈ s, μ - x r = 0 :=
      (sum_eq_zero_iff_of_nonneg fun r hr ↦ sub_nonneg.mpr (h r hr)).mp hsum_zero'
    rcases hne with ⟨r, hr, hne_r⟩
    exact hne_r (sub_eq_zero.mp (hzero r hr)).symm
  rcases hi with ⟨i, hi, hxi⟩
  rcases hj with ⟨j, hj, hxj⟩
  exact ⟨i, hi, j, hj, hxi, hxj⟩

/-- Private helper: one Robin-Hood transfer towards the average `μ` preserves nonnegativity and
the sum, strictly decreases the number of coordinates differing from `μ`, and keeps `esymmSum`
nondecreasing (strictly increasing when `2 ≤ k ≤ s.card` and all other coordinates are positive).
-/
private lemma exists_robinHood_step_towards_avg [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {x : ι → ℝ} (hx : ∀ r ∈ s, 0 ≤ x r)
    (hne : ∃ r ∈ s, x r ≠ (∑ r ∈ s, x r) / (s.card : ℝ)) :
    let μ := (∑ r ∈ s, x r) / (s.card : ℝ)
    ∃ i ∈ s, ∃ j ∈ s, ∃ δ : ℝ,
      i ≠ j ∧ 0 < δ ∧ x i + δ < x j ∧ 0 < μ ∧
      let x' := Function.update (Function.update x i (x i + δ)) j (x j - δ)
      (∀ r ∈ s, 0 ≤ x' r) ∧
      (∑ r ∈ s, x' r = ∑ r ∈ s, x r) ∧
      (s.filter (fun r ↦ x' r ≠ μ)).card < (s.filter (fun r ↦ x r ≠ μ)).card := by
  intro μ
  rcases exists_lt_avg_and_avg_lt hs hne with ⟨i, hi, j, hj, hxi, hxj⟩
  have hij : i ≠ j := fun h ↦ by subst h; linarith
  have hμ_pos : 0 < μ := lt_of_le_of_lt (hx i hi) hxi
  set δ : ℝ := min (μ - x i) (x j - μ)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le₁ : δ ≤ μ - x i := min_le_left _ _
  have hδ_le₂ : δ ≤ x j - μ := min_le_right _ _
  have hδ_lt : x i + δ < x j := by linarith
  let x' : ι → ℝ := Function.update (Function.update x i (x i + δ)) j (x j - δ)
  have hxi' : x' i = x i + δ := by simp [x', hij]
  have hxj' : x' j = x j - δ := by simp [x']
  have hcongr : ∀ r, r ≠ i → r ≠ j → x' r = x r := fun r hri hrj ↦ by simp [x', hri, hrj]
  have hx' : ∀ r ∈ s, 0 ≤ x' r := by
    intro r hr
    by_cases hrj : r = j
    · subst hrj; rw [hxj']; linarith
    · by_cases hri : r = i
      · subst hri; rw [hxi']; linarith [hx r hr]
      · rw [hcongr r hri hrj]; exact hx r hr
  have hsum : ∑ r ∈ s, x' r = ∑ r ∈ s, x r := by
    rw [← add_sum_erase s x' hi, ← add_sum_erase s x hi]
    have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
    rw [← add_sum_erase (s.erase i) x' hj', ← add_sum_erase (s.erase i) x hj']
    rw [sum_congr rfl fun r hr ↦
      hcongr r (mem_erase.mp (mem_erase.mp hr).2).1 (mem_erase.mp hr).1, hxi', hxj']
    ring
  have hssub : s.filter (fun r ↦ x' r ≠ μ) ⊂ s.filter (fun r ↦ x r ≠ μ) := by
    rw [ssubset_iff_subset_ne]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · rcases mem_filter.mp hr with ⟨hrs, hne'⟩
      refine mem_filter.mpr ⟨hrs, fun heq ↦ hne' ?_⟩
      have hri : r ≠ i := fun h ↦ by subst h; linarith
      have hrj : r ≠ j := fun h ↦ by subst h; linarith
      rw [hcongr r hri hrj, heq]
    · intro heq
      rcases min_cases (μ - x i) (x j - μ) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · have hi_mem : i ∈ s.filter (fun r ↦ x r ≠ μ) := mem_filter.mpr ⟨hi, ne_of_lt hxi⟩
        rw [← heq] at hi_mem
        exact (mem_filter.mp hi_mem).2 (by rw [hxi']; dsimp only [δ]; rw [hmin]; ring)
      · have hj_mem : j ∈ s.filter (fun r ↦ x r ≠ μ) := mem_filter.mpr ⟨hj, ne_of_gt hxj⟩
        rw [← heq] at hj_mem
        exact (mem_filter.mp hj_mem).2 (by rw [hxj']; dsimp only [δ]; rw [hmin]; ring)
  exact ⟨i, hi, j, hj, δ, hij, hδ_pos, hδ_lt, hμ_pos, hx', hsum, card_lt_card hssub⟩

private lemma esymmSum_le_choose_mul_avg_pow_aux (s : Finset ι) {k : ℕ}
    (hs : s.Nonempty) :
    ∀ (m : ℕ) (x : ι → ℝ),
      (∀ i ∈ s, 0 ≤ x i) →
      (s.filter (fun i ↦ x i ≠ (∑ r ∈ s, x r) / (s.card : ℝ))).card ≤ m →
      s.esymmSum k x ≤ (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k := by
  classical
  intro m
  induction m with
  | zero =>
    intro x _ hm
    have hempty : s.filter (fun i ↦ x i ≠ (∑ r ∈ s, x r) / (s.card : ℝ)) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    have hconst : ∀ i ∈ s, x i = (∑ r ∈ s, x r) / (s.card : ℝ) := by
      intro i hi
      by_contra hne
      have : i ∈ s.filter (fun r ↦ x r ≠ (∑ j ∈ s, x j) / (s.card : ℝ)) :=
        mem_filter.mpr ⟨hi, hne⟩
      rw [hempty] at this
      exact notMem_empty i this
    rw [esymmSum_congr s k hconst, esymmSum_const]
  | succ m ih =>
    intro x hx hm
    set μ : ℝ := (∑ r ∈ s, x r) / (s.card : ℝ)
    by_cases hall : ∀ i ∈ s, x i = μ
    · rw [esymmSum_congr s k hall, esymmSum_const]
    · push Not at hall
      obtain ⟨i, hi, j, hj, δ, hij, hδ_pos, hδ_lt, _, hx', hsum, hcard_lt⟩ :=
        exists_robinHood_step_towards_avg hs hx hall
      let x' : ι → ℝ := Function.update (Function.update x i (x i + δ)) j (x j - δ)
      have hstep : s.esymmSum k x ≤ s.esymmSum k x' :=
        esymmSum_le_update_add_sub hi hj hij k hx hδ_pos.le hδ_lt.le
      have hm' : (s.filter (fun r ↦ x' r ≠ (∑ r ∈ s, x' r) / (s.card : ℝ))).card ≤ m := by
        rw [hsum]
        exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hcard_lt hm)
      have hih : s.esymmSum k x' ≤
          (Nat.choose s.card k : ℝ) * ((∑ r ∈ s, x' r) / (s.card : ℝ)) ^ k :=
        ih x' hx' hm'
      rw [hsum] at hih
      exact hstep.trans hih

/-- **Maclaurin's inequality (arithmetic-mean comparison)**: for any finite index set `s`, order
`1 ≤ k ≤ s.card`, and nonnegative family `x : ι → ℝ`, the `k`-th elementary symmetric sum is at
most `s.card.choose k` times the `k`-th power of the arithmetic mean of `x` over `s`. -/
theorem esymmSum_le_choose_mul_avg_pow (s : Finset ι) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    s.esymmSum k x ≤ (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k := by
  have hs : s.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega) hk₂)
  exact esymmSum_le_choose_mul_avg_pow_aux s hs _ x hx le_rfl

/-- **Maclaurin's inequality for strictly positive families**: specialization of
`Finset.esymmSum_le_choose_mul_avg_pow` to `∀ i ∈ s, 0 < x i` (equality always holds at `k = 1`).
-/
theorem esymmSum_le_choose_mul_avg_pow_of_pos (s : Finset ι) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i) :
    s.esymmSum k x ≤ (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k :=
  esymmSum_le_choose_mul_avg_pow s hk₁ hk₂ fun i hi ↦ (hx i hi).le

/-- At order `k = 1`, Maclaurin's inequality is always an equality on every nonempty finset `s`. -/
theorem esymmSum_one_eq_choose_mul_avg_pow (s : Finset ι) (hs : 1 ≤ s.card) (x : ι → ℝ) :
    s.esymmSum 1 x = (Nat.choose s.card 1 : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ 1 := by
  have hs_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [esymmSum_one, Nat.choose_one_right, pow_one, mul_div_cancel₀ _ hs_ne]

/-- **Maclaurin's inequality in normalized symmetric-mean form**: for `1 ≤ k ≤ s.card` and
nonnegative `x`, the `k`-th elementary symmetric mean `s.esymmSum k x / s.card.choose k` is at
most the `k`-th power of the arithmetic mean. -/
theorem esymmSum_div_choose_le_avg_pow (s : Finset ι) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    s.esymmSum k x / (Nat.choose s.card k : ℝ) ≤ ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k := by
  have hch_pos : (0 : ℝ) < Nat.choose s.card k := Nat.cast_pos.mpr (Nat.choose_pos hk₂)
  exact (div_le_iff₀ hch_pos).mpr <| by
    simpa [mul_comm] using esymmSum_le_choose_mul_avg_pow s hk₁ hk₂ hx

/-- **Maclaurin's inequality in `1 / k`-power mean form**: for `1 ≤ k ≤ s.card` and nonnegative
`x`, `(s.esymmSum k x / s.card.choose k) ^ (1 / k) ≤ (∑ i ∈ s, x i) / s.card`. -/
theorem esymmSum_div_choose_rpow_le_avg (s : Finset ι) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    (s.esymmSum k x / (Nat.choose s.card k : ℝ)) ^ ((k : ℝ)⁻¹) ≤
      (∑ i ∈ s, x i) / (s.card : ℝ) := by
  have hk_ne : k ≠ 0 := by omega
  have hch_pos : (0 : ℝ) < Nat.choose s.card k := Nat.cast_pos.mpr (Nat.choose_pos hk₂)
  have havg_nonneg : 0 ≤ (∑ i ∈ s, x i) / (s.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg hx) (Nat.cast_nonneg _)
  have hbase_nonneg : 0 ≤ s.esymmSum k x / (Nat.choose s.card k : ℝ) :=
    div_nonneg (esymmSum_nonneg s k hx) hch_pos.le
  have hle := Real.rpow_le_rpow hbase_nonneg
    (esymmSum_div_choose_le_avg_pow s hk₁ hk₂ hx) (inv_nonneg.mpr (Nat.cast_nonneg k))
  rwa [Real.pow_rpow_inv_natCast havg_nonneg hk_ne] at hle

private lemma esymmSum_lt_choose_mul_avg_pow_aux (s : Finset ι) {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : k ≤ s.card) :
    ∀ (m : ℕ) (x : ι → ℝ),
      (∀ i ∈ s, 0 ≤ x i) →
      (∃ r ∈ s, x r ≠ (∑ i ∈ s, x i) / (s.card : ℝ)) →
      (s.filter (fun i ↦ x i ≠ (∑ r ∈ s, x r) / (s.card : ℝ))).card ≤ m →
      s.esymmSum k x < (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k := by
  classical
  have hs : s.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega) hk₂)
  intro m
  induction m with
  | zero =>
    intro x _ hne hm
    have hempty : s.filter (fun i ↦ x i ≠ (∑ r ∈ s, x r) / (s.card : ℝ)) = ∅ :=
      card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    rcases hne with ⟨r, hr, hne_r⟩
    have : r ∈ s.filter (fun i ↦ x i ≠ (∑ j ∈ s, x j) / (s.card : ℝ)) :=
      mem_filter.mpr ⟨hr, hne_r⟩
    rw [hempty] at this
    exact (notMem_empty r this).elim
  | succ m ih =>
    intro x hx hne hm
    set μ : ℝ := (∑ r ∈ s, x r) / (s.card : ℝ)
    obtain ⟨i, hi, j, hj, δ, hij, hδ_pos, hδ_lt, hμ_pos, hx', hsum, hcard_lt⟩ :=
      exists_robinHood_step_towards_avg hs hx hne
    let x' : ι → ℝ := Function.update (Function.update x i (x i + δ)) j (x j - δ)
    by_cases hall' : ∀ r ∈ s, x' r = μ
    · have hpos_rem : ∀ r ∈ (s.erase i).erase j, 0 < x r := by
        intro r hr
        have hrj : r ≠ j := (mem_erase.mp hr).1
        have hri : r ≠ i := (mem_erase.mp (mem_erase.mp hr).2).1
        have hrs : r ∈ s := erase_subset _ _ (erase_subset _ _ hr)
        have hxr : x r = x' r := by simp [x', hrj, hri]
        rw [hxr, hall' r hrs]
        exact hμ_pos
      have hstrict : s.esymmSum k x < s.esymmSum k x' :=
        esymmSum_lt_update_add_sub hi hj hij hk₁ hk₂ hpos_rem hδ_pos hδ_lt
      rw [esymmSum_congr s k hall', esymmSum_const] at hstrict
      exact hstrict
    · push Not at hall'
      have hstep : s.esymmSum k x ≤ s.esymmSum k x' :=
        esymmSum_le_update_add_sub hi hj hij k hx hδ_pos.le hδ_lt.le
      have hne' : ∃ r ∈ s, x' r ≠ (∑ r ∈ s, x' r) / (s.card : ℝ) := by
        rw [hsum]
        exact hall'
      have hm' : (s.filter (fun r ↦ x' r ≠ (∑ r ∈ s, x' r) / (s.card : ℝ))).card ≤ m := by
        rw [hsum]
        exact Nat.lt_succ_iff.mp (lt_of_lt_of_le hcard_lt hm)
      have hih := ih x' hx' hne' hm'
      rw [hsum] at hih
      exact lt_of_le_of_lt hstep hih

/-- **Strict Maclaurin inequality for non-constant nonnegative families**: for `2 ≤ k ≤ s.card`,
if `∀ i ∈ s, 0 ≤ x i` and `x` is not constant on `s`, then Maclaurin's inequality is strict. -/
theorem esymmSum_lt_choose_mul_avg_pow_of_nonneg (s : Finset ι) {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i)
    (hnc : ∃ i ∈ s, ∃ j ∈ s, x i ≠ x j) :
    s.esymmSum k x < (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k := by
  have hne : ∃ r ∈ s, x r ≠ (∑ i ∈ s, x i) / (s.card : ℝ) := by
    by_contra hall
    push Not at hall
    rcases hnc with ⟨i, hi, j, hj, hij⟩
    exact hij ((hall i hi).trans (hall j hj).symm)
  exact esymmSum_lt_choose_mul_avg_pow_aux s hk₁ hk₂ _ x hx hne le_rfl

/-- **Equality characterization for Maclaurin's inequality (nonnegative families)**: for
`2 ≤ k ≤ s.card` and `∀ i ∈ s, 0 ≤ x i`, equality holds if and only if `x` is constant on `s`. -/
theorem esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg (s : Finset ι) {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    s.esymmSum k x = (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k ↔
      ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  constructor
  · intro heq
    by_contra hnc
    push Not at hnc
    exact (esymmSum_lt_choose_mul_avg_pow_of_nonneg s hk₁ hk₂ hx hnc).ne heq
  · intro hconst
    have hs : s.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega) hk₂)
    rcases hs with ⟨i₀, hi₀⟩
    have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum : ∑ i ∈ s, x i = (s.card : ℝ) * x i₀ := by
      rw [sum_congr rfl fun i hi ↦ hconst i hi i₀ hi₀, sum_const, nsmul_eq_mul]
    have havg : (∑ i ∈ s, x i) / (s.card : ℝ) = x i₀ := by
      rw [hsum, mul_div_cancel_left₀ _ hcard_ne]
    rw [havg, esymmSum_congr s k fun i hi ↦ hconst i hi i₀ hi₀, esymmSum_const]

/-- **Equality characterization for Maclaurin's inequality (positive families)**: for
`2 ≤ k ≤ s.card` and `∀ i ∈ s, 0 < x i`, equality holds if and only if `x` is constant on `s`. -/
theorem esymmSum_eq_choose_mul_avg_pow_iff (s : Finset ι) {k : ℕ}
    (hk₁ : 2 ≤ k) (hk₂ : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i) :
    s.esymmSum k x = (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k ↔
      ∀ i ∈ s, ∀ j ∈ s, x i = x j :=
  esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg s hk₁ hk₂ fun i hi ↦ (hx i hi).le

/-- Full equality characterization across all `1 ≤ k ≤ s.card` for positive families: equality holds
if and only if `k = 1` or `x` is constant on `s`. -/
theorem esymmSum_eq_choose_mul_avg_pow_iff_of_one_le (s : Finset ι) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ s.card) {x : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i) :
    s.esymmSum k x = (Nat.choose s.card k : ℝ) * ((∑ i ∈ s, x i) / (s.card : ℝ)) ^ k ↔
      k = 1 ∨ ∀ i ∈ s, ∀ j ∈ s, x i = x j := by
  by_cases hk : k = 1
  · subst hk
    simp [esymmSum_one_eq_choose_mul_avg_pow s hk₂ x]
  · have hk₂' : 2 ≤ k := by omega
    simp [hk, esymmSum_eq_choose_mul_avg_pow_iff s hk₂' hk₂ hx]

/-! #### `Fin n` specializations -/

/-- `Fin n` specialization of Maclaurin's inequality. -/
theorem esymmSum_univ_le_choose_mul_avg_pow {n k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (univ : Finset (Fin n)).esymmSum k x ≤
      (Nat.choose n k : ℝ) * ((∑ i, x i) / (n : ℝ)) ^ k := by
  simpa using esymmSum_le_choose_mul_avg_pow (univ : Finset (Fin n)) hk₁
    (by simpa using hk₂) (fun i _ ↦ hx i)

/-- `Fin n` specialization of the equality characterization for nonnegative tuples. -/
theorem esymmSum_univ_eq_choose_mul_avg_pow_iff_of_nonneg {n k : ℕ} (hk₁ : 2 ≤ k) (hk₂ : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (univ : Finset (Fin n)).esymmSum k x =
      (Nat.choose n k : ℝ) * ((∑ i, x i) / (n : ℝ)) ^ k ↔ ∀ i j, x i = x j := by
  simpa using esymmSum_eq_choose_mul_avg_pow_iff_of_nonneg (univ : Finset (Fin n)) hk₁
    (by simpa using hk₂) (fun i _ ↦ hx i)

/-- `Fin n` specialization of the equality characterization for positive tuples. -/
theorem esymmSum_univ_eq_choose_mul_avg_pow_iff {n k : ℕ} (hk₁ : 2 ≤ k) (hk₂ : k ≤ n)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (univ : Finset (Fin n)).esymmSum k x =
      (Nat.choose n k : ℝ) * ((∑ i, x i) / (n : ℝ)) ^ k ↔ ∀ i j, x i = x j := by
  simpa using esymmSum_eq_choose_mul_avg_pow_iff (univ : Finset (Fin n)) hk₁
    (by simpa using hk₂) (fun i _ ↦ hx i)

end Maclaurin

/-! ### 4. Concrete witnesses and hypothesis sharpness -/

section Witnesses

/-- Active strict-inequality witness on `Fin 3` at `k = 2` for `(1, 2, 3)`:
`e₂(1, 2, 3) = 11 < 12 = 3 · 2²`. -/
theorem esymmSum_fin3_strict_witness :
    let x : Fin 3 → ℝ := ![1, 2, 3]
    (∀ i, 0 < x i) ∧
    (univ : Finset (Fin 3)).esymmSum 2 x = 11 ∧
    (Nat.choose 3 2 : ℝ) * ((∑ i, x i) / (3 : ℝ)) ^ 2 = 12 ∧
    (univ : Finset (Fin 3)).esymmSum 2 x <
      (Nat.choose 3 2 : ℝ) * ((∑ i, x i) / (3 : ℝ)) ^ 2 := by
  intro x
  have hxpos : ∀ i : Fin 3, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have he2 : (univ : Finset (Fin 3)).esymmSum 2 x = 11 := by
    have hdecomp := esymmSum_pair_decomp (s := (univ : Finset (Fin 3)))
      (i := (0 : Fin 3)) (j := (1 : Fin 3)) (mem_univ _) (mem_univ _) (by decide) le_rfl x
    have hrem : ((univ : Finset (Fin 3)).erase 0).erase 1 = {2} := by decide
    rw [hdecomp, hrem, esymmSum_of_gt ({2} : Finset (Fin 3)) (by simp) x,
      esymmSum_one, esymmSum_zero]
    norm_num [x]
  have hrhs : (Nat.choose 3 2 : ℝ) * ((∑ i, x i) / (3 : ℝ)) ^ 2 = 12 := by
    rw [Fin.sum_univ_three]
    norm_num [x, Nat.choose]
  exact ⟨hxpos, he2, hrhs, by linarith⟩

/-- Active equality witness on `Fin 3` at `k = 2` for the constant tuple `(2, 2, 2)`:
`e₂(2, 2, 2) = 12 = 3 · 2²`. -/
theorem esymmSum_fin3_eq_witness :
    let x : Fin 3 → ℝ := ![2, 2, 2]
    (∀ i, 0 < x i) ∧
    (univ : Finset (Fin 3)).esymmSum 2 x = 12 ∧
    (univ : Finset (Fin 3)).esymmSum 2 x =
      (Nat.choose 3 2 : ℝ) * ((∑ i, x i) / (3 : ℝ)) ^ 2 := by
  intro x
  have hxpos : ∀ i : Fin 3, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hconst : ∀ i ∈ (univ : Finset (Fin 3)), x i = 2 := fun i _ ↦ by
    fin_cases i <;> rfl
  have he2 : (univ : Finset (Fin 3)).esymmSum 2 x = 12 := by
    rw [esymmSum_congr _ 2 hconst, esymmSum_const]
    norm_num [Nat.choose]
  have heq : (univ : Finset (Fin 3)).esymmSum 2 x =
      (Nat.choose 3 2 : ℝ) * ((∑ i, x i) / (3 : ℝ)) ^ 2 :=
    (esymmSum_univ_eq_choose_mul_avg_pow_iff (n := 3) (k := 2) le_rfl (by omega) hxpos).mpr
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
  exact ⟨hxpos, he2, heq⟩

/-- Sharpness witness for `2 ≤ k` in equality rigidity: on `Fin 2` at `k = 1`, the non-constant
positive tuple `(1, 2)` achieves equality `e₁(1, 2) = 3 = 2 · (3 / 2)¹`. -/
theorem esymmSum_fin2_k1_sharpness_witness :
    let x : Fin 2 → ℝ := ![1, 2]
    (∀ i, 0 < x i) ∧
    x 0 ≠ x 1 ∧
    (univ : Finset (Fin 2)).esymmSum 1 x =
      (Nat.choose 2 1 : ℝ) * ((∑ i, x i) / (2 : ℝ)) ^ 1 := by
  intro x
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [x], by norm_num [x], ?_⟩
  simpa using esymmSum_one_eq_choose_mul_avg_pow (univ : Finset (Fin 2)) (by decide) x

/-- Sharpness witness for the strict-positivity hypothesis in `Finset.esymmSum_lt_update_add_sub`:
on `Fin 3` at `k = 3`, transferring `δ = 1` from `x 2 = 3` to `x 0 = 0` on `(0, 0, 3)` leaves
`e₃` unchanged at `0` because the untouched coordinate `x 1 = 0` is not strictly positive. -/
theorem esymmSum_fin3_robinHood_pos_sharpness_witness :
    let x : Fin 3 → ℝ := ![0, 0, 3]
    let x' : Fin 3 → ℝ := Function.update (Function.update x 0 (x 0 + 1)) 2 (x 2 - 1)
    (∀ i, 0 ≤ x i) ∧
    x 0 + 1 < x 2 ∧
    (univ : Finset (Fin 3)).esymmSum 3 x = 0 ∧
    (univ : Finset (Fin 3)).esymmSum 3 x' = 0 := by
  intro x x'
  have hx : ∀ i : Fin 3, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hlt : x 0 + 1 < x 2 := by norm_num [x]
  have he : (univ : Finset (Fin 3)).esymmSum 3 x = 0 := by
    have h := esymmSum_card (univ : Finset (Fin 3)) x
    simp only [card_univ, Fintype.card_fin, Fin.prod_univ_three] at h
    rw [h]
    norm_num [x]
  have he' : (univ : Finset (Fin 3)).esymmSum 3 x' = 0 := by
    have h := esymmSum_card (univ : Finset (Fin 3)) x'
    simp only [card_univ, Fintype.card_fin, Fin.prod_univ_three] at h
    rw [h]
    norm_num [x', x]
  exact ⟨hx, hlt, he, he'⟩

/-- Sharpness witness for the nonnegativity hypothesis in Maclaurin's inequality at `k = 3`:
on `Fin 3`, the signed tuple `(-2, -2, 1)` satisfies `e₃(-2, -2, 1) = 4 > -1 = 1 · (-1)³`. -/
theorem esymmSum_fin3_nonneg_sharpness_witness :
    let x : Fin 3 → ℝ := ![-2, -2, 1]
    (univ : Finset (Fin 3)).esymmSum 3 x = 4 ∧
    (Nat.choose 3 3 : ℝ) * ((∑ i, x i) / (3 : ℝ)) ^ 3 = -1 ∧
    (Nat.choose 3 3 : ℝ) * ((∑ i, x i) / (3 : ℝ)) ^ 3 <
      (univ : Finset (Fin 3)).esymmSum 3 x := by
  intro x
  have he3 : (univ : Finset (Fin 3)).esymmSum 3 x = 4 := by
    have h := esymmSum_card (univ : Finset (Fin 3)) x
    simp only [card_univ, Fintype.card_fin, Fin.prod_univ_three] at h
    rw [h]
    norm_num [x]
  have hrhs : (Nat.choose 3 3 : ℝ) * ((∑ i, x i) / (3 : ℝ)) ^ 3 = -1 := by
    rw [Fin.sum_univ_three]
    norm_num [x]
  exact ⟨he3, hrhs, by linarith⟩

end Witnesses

end Finset

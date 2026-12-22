module

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Baker–Schmidt Subgroup Subproducts and Binomial Subproduct Counting

This module develops the finite abelian subset-product machinery underlying constructions of
Carmichael numbers and dense identity-subproduct families (R. C. Baker and W. M. Schmidt, 1980;
W. R. Alford, A. Granville, and C. Pomerance, 1994; K. Matomäki, 2013; T. Wright, 2015), proved
under standard Lean axioms.

Given an indexed family in a finite abelian group $G$, we define the nonempty subset-sum and
nonempty subset-product sets together with the explicit Baker–Schmidt step $T_{\mathrm{BS}}(G)$
and threshold $B_{\mathrm{BS}}(G) = \Omega(|G|)\,T_{\mathrm{BS}}(G)$. Using character
orthogonality on `AddChar H ℂ`, trigonometric root-of-unity bounds, and strong induction on
subgroup order, we prove the Baker–Schmidt subgroup representation theorem: every non-identity
indexed family in $G$ of size at least $B_{\mathrm{BS}}(G)$ contains a nontrivial subgroup $H \le G$
every element of which is a nonempty subproduct of terms already lying in $H$. As a corollary,
Davenport's constant satisfies $D(G) \le B_{\mathrm{BS}}(G) + 1$. Finally, we prove the
Alford–Granville–Pomerance / Matomäki / Wright binomial subproduct counting theorem lower-bounding
the number of bounded-size subproducts equal to $1$ (and to a prescribed target $g$ extending a
base subset $S_0$).

## Main declarations

* **Nonempty subset-sum and subset-product sets**:
  `Finset.nonemptySubsumSet`, `Finset.nonemptySubsumSet_def`, `Finset.mem_nonemptySubsumSet_iff`,
  `Finset.nonemptySubsumSet_empty`, `Finset.nonemptySubsumSet_singleton`,
  `Finset.mem_nonemptySubsumSet_of_mem`, `Finset.nonemptySubsumSet_nonempty_iff`,
  `Finset.nonemptySubsumSet_mono`, `Finset.image_nonemptySubsumSet`,
  `Finset.nonemptySubprodSet`, `Finset.nonemptySubprodSet_def`,
  `Finset.mem_nonemptySubprodSet_iff`, `Finset.nonemptySubprodSet_empty`,
  `Finset.nonemptySubprodSet_singleton`, `Finset.mem_nonemptySubprodSet_of_mem`,
  `Finset.nonemptySubprodSet_nonempty_iff`, `Finset.nonemptySubprodSet_mono`,
  `Finset.image_nonemptySubprodSet`, `Finset.mem_nonemptySubsumSet_ofMul_iff`,
  `Finset.mem_nonemptySubprodSet_ofAdd_iff`, `Finset.preimage_ofMul_nonemptySubsumSet`,
  `Finset.preimage_ofAdd_nonemptySubprodSet`.
* **Baker–Schmidt step and threshold**:
  `AddCommGroup.bakerSchmidtStep`, `AddCommGroup.bakerSchmidtStep_def`,
  `AddCommGroup.two_le_bakerSchmidtStep`, `AddCommGroup.bakerSchmidtStep_pos`,
  `AddCommGroup.bakerSchmidtStep_congr`, `AddCommGroup.bakerSchmidtBound`,
  `AddCommGroup.bakerSchmidtBound_def`, `AddCommGroup.bakerSchmidtBound_eq_zero_of_subsingleton`,
  `AddCommGroup.one_le_bakerSchmidtBound`, `AddCommGroup.bakerSchmidtBound_pos`,
  `AddCommGroup.bakerSchmidtBound_congr`, `AddCommGroup.bakerSchmidtBound_le_real`,
  `CommGroup.bakerSchmidtStep`, `CommGroup.bakerSchmidtStep_def`,
  `CommGroup.two_le_bakerSchmidtStep`, `CommGroup.bakerSchmidtStep_pos`,
  `CommGroup.bakerSchmidtStep_congr`, `CommGroup.bakerSchmidtBound`,
  `CommGroup.bakerSchmidtBound_def`, `CommGroup.bakerSchmidtBound_eq_zero_of_subsingleton`,
  `CommGroup.one_le_bakerSchmidtBound`, `CommGroup.bakerSchmidtBound_pos`,
  `CommGroup.bakerSchmidtBound_congr`, `CommGroup.bakerSchmidtBound_le_real`.
* **Baker–Schmidt subgroup representation theorem**:
  `AddCommGroup.exists_nontrivial_addSubgroup_subset_nonemptySubsumSet`,
  `AddCommGroup.exists_nontrivial_addSubgroup_nonemptySubsumSet_finset`,
  `CommGroup.exists_nontrivial_subgroup_subset_nonemptySubprodSet`,
  `CommGroup.exists_nontrivial_subgroup_forall_mem_subprod_finset`,
  `CommGroup.exists_nontrivial_subgroup_nonemptySubprodSet_finset`.
* **Witnesses, hypothesis sharpness, and Davenport constant bound**:
  `AddCommGroup.bakerSchmidt_witness_zmod_four`,
  `CommGroup.bakerSchmidt_witness_multiplicative_zmod_four`,
  `CommGroup.not_exists_nontrivial_subgroup_subprod_const_one`,
  `CommGroup.bakerSchmidt_sharpness_const_one_multiplicative_zmod_two`,
  `AddCommGroup.not_exists_nontrivial_addSubgroup_subsum_fin_three_zmod_four`,
  `AddCommGroup.davenportConstant_le_bakerSchmidtBound_add_one`,
  `CommGroup.davenportConstant_le_bakerSchmidtBound_add_one`.
* **Binomial subproduct counting theorem**:
  `AddCommGroup.exists_nonempty_subsum_eq_zero_of_davenportConstant_le`,
  `AddCommGroup.pow_le_card_nonempty_subsum_eq_zero`,
  `AddCommGroup.rpow_le_card_subsum_eq_of_subset`,
  `CommGroup.exists_nonempty_subprod_eq_one_of_davenportConstant_le`,
  `CommGroup.pow_le_card_nonempty_subprod_eq_one`,
  `CommGroup.rpow_le_card_subprod_eq_of_subset`.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Nonempty subset-sum and subset-product sets -/

namespace Finset

section AddCommMonoid

variable {ι G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

/-- The set of all elements in an additive commutative monoid $G$ expressible as a nonempty subset
sum $\sum_{j \in J} s_j$ over indices $J \subseteq I$ with $J \neq \emptyset$. -/
def nonemptySubsumSet (I : Finset ι) (s : ι → G) : Set G :=
  {x : G | ∃ J ⊆ I, J.Nonempty ∧ ∑ j ∈ J, s j = x}

/-- Definitional unfolding of `Finset.nonemptySubsumSet`. -/
theorem nonemptySubsumSet_def (I : Finset ι) (s : ι → G) :
    I.nonemptySubsumSet s = {x : G | ∃ J ⊆ I, J.Nonempty ∧ ∑ j ∈ J, s j = x} := by
  rfl

@[simp, grind =]
theorem mem_nonemptySubsumSet_iff {I : Finset ι} {s : ι → G} {x : G} :
    x ∈ I.nonemptySubsumSet s ↔ ∃ J ⊆ I, J.Nonempty ∧ ∑ j ∈ J, s j = x := by
  rfl

@[simp]
theorem nonemptySubsumSet_empty (s : ι → G) : (∅ : Finset ι).nonemptySubsumSet s = ∅ := by
  ext x
  simp only [mem_nonemptySubsumSet_iff, subset_empty, Set.mem_empty_iff_false, iff_false]
  rintro ⟨J, rfl, hne, -⟩
  exact not_nonempty_empty hne

/-- Every individual indexed term $s_i$ for $i \in I$ belongs to `I.nonemptySubsumSet s`. -/
theorem mem_nonemptySubsumSet_of_mem {I : Finset ι} {s : ι → G} {i : ι} (hi : i ∈ I) :
    s i ∈ I.nonemptySubsumSet s := by
  rw [mem_nonemptySubsumSet_iff]
  exact ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty i, sum_singleton s i⟩

@[simp]
theorem nonemptySubsumSet_singleton (i : ι) (s : ι → G) :
    ({i} : Finset ι).nonemptySubsumSet s = {s i} := by
  ext x
  refine ⟨?_, fun hx ↦ hx ▸ mem_nonemptySubsumSet_of_mem (mem_singleton_self i)⟩
  rw [mem_nonemptySubsumSet_iff]
  rintro ⟨J, hJ, hne, rfl⟩
  have hJi : J = {i} := (subset_singleton_iff.mp hJ).resolve_left hne.ne_empty
  simp [hJi]

@[simp]
theorem nonemptySubsumSet_nonempty_iff {I : Finset ι} {s : ι → G} :
    (I.nonemptySubsumSet s).Nonempty ↔ I.Nonempty := by
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨s i, mem_nonemptySubsumSet_of_mem hi⟩⟩
  rcases mem_nonemptySubsumSet_iff.mp hx with ⟨_, hJ, hne, -⟩
  exact hne.mono hJ

/-- Monotonicity of `Finset.nonemptySubsumSet` in the index finset $I$. -/
theorem nonemptySubsumSet_mono {I₁ I₂ : Finset ι} (h : I₁ ⊆ I₂) (s : ι → G) :
    I₁.nonemptySubsumSet s ⊆ I₂.nonemptySubsumSet s := by
  intro _ hx
  rcases mem_nonemptySubsumSet_iff.mp hx with ⟨J, hJ, hne, hsum⟩
  exact mem_nonemptySubsumSet_iff.mpr ⟨J, hJ.trans h, hne, hsum⟩

/-- Pushing `Finset.nonemptySubsumSet` forward along an additive monoid homomorphism. -/
theorem image_nonemptySubsumSet (f : G →+ H) (I : Finset ι) (s : ι → G) :
    f '' I.nonemptySubsumSet s = I.nonemptySubsumSet (f ∘ s) := by
  ext y
  simp only [Set.mem_image, mem_nonemptySubsumSet_iff, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨J, hJ, hne, rfl⟩, rfl⟩
    exact ⟨J, hJ, hne, (map_sum f s J).symm⟩
  · rintro ⟨J, hJ, hne, hy⟩
    exact ⟨∑ j ∈ J, s j, ⟨J, hJ, hne, rfl⟩, (map_sum f s J).trans hy⟩

end AddCommMonoid

section CommMonoid

variable {ι G H : Type*} [CommMonoid G] [CommMonoid H]

/-- The set of all elements in a commutative monoid $G$ expressible as a nonempty subset product
$\prod_{j \in J} s_j$ over indices $J \subseteq I$ with $J \neq \emptyset$. -/
def nonemptySubprodSet (I : Finset ι) (s : ι → G) : Set G :=
  {x : G | ∃ J ⊆ I, J.Nonempty ∧ ∏ j ∈ J, s j = x}

/-- Definitional unfolding of `Finset.nonemptySubprodSet`. -/
theorem nonemptySubprodSet_def (I : Finset ι) (s : ι → G) :
    I.nonemptySubprodSet s = {x : G | ∃ J ⊆ I, J.Nonempty ∧ ∏ j ∈ J, s j = x} := by
  rfl

@[simp, grind =]
theorem mem_nonemptySubprodSet_iff {I : Finset ι} {s : ι → G} {x : G} :
    x ∈ I.nonemptySubprodSet s ↔ ∃ J ⊆ I, J.Nonempty ∧ ∏ j ∈ J, s j = x := by
  rfl

@[simp]
theorem nonemptySubprodSet_empty (s : ι → G) : (∅ : Finset ι).nonemptySubprodSet s = ∅ := by
  ext x
  simp only [mem_nonemptySubprodSet_iff, subset_empty, Set.mem_empty_iff_false, iff_false]
  rintro ⟨J, rfl, hne, -⟩
  exact not_nonempty_empty hne

/-- Every individual indexed term $s_i$ for $i \in I$ belongs to `I.nonemptySubprodSet s`. -/
theorem mem_nonemptySubprodSet_of_mem {I : Finset ι} {s : ι → G} {i : ι} (hi : i ∈ I) :
    s i ∈ I.nonemptySubprodSet s := by
  rw [mem_nonemptySubprodSet_iff]
  exact ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty i, prod_singleton s i⟩

@[simp]
theorem nonemptySubprodSet_singleton (i : ι) (s : ι → G) :
    ({i} : Finset ι).nonemptySubprodSet s = {s i} := by
  ext x
  refine ⟨?_, fun hx ↦ hx ▸ mem_nonemptySubprodSet_of_mem (mem_singleton_self i)⟩
  rw [mem_nonemptySubprodSet_iff]
  rintro ⟨J, hJ, hne, rfl⟩
  have hJi : J = {i} := (subset_singleton_iff.mp hJ).resolve_left hne.ne_empty
  simp [hJi]

@[simp]
theorem nonemptySubprodSet_nonempty_iff {I : Finset ι} {s : ι → G} :
    (I.nonemptySubprodSet s).Nonempty ↔ I.Nonempty := by
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨s i, mem_nonemptySubprodSet_of_mem hi⟩⟩
  rcases mem_nonemptySubprodSet_iff.mp hx with ⟨_, hJ, hne, -⟩
  exact hne.mono hJ

/-- Monotonicity of `Finset.nonemptySubprodSet` in the index finset $I$. -/
theorem nonemptySubprodSet_mono {I₁ I₂ : Finset ι} (h : I₁ ⊆ I₂) (s : ι → G) :
    I₁.nonemptySubprodSet s ⊆ I₂.nonemptySubprodSet s := by
  intro _ hx
  rcases mem_nonemptySubprodSet_iff.mp hx with ⟨J, hJ, hne, hprod⟩
  exact mem_nonemptySubprodSet_iff.mpr ⟨J, hJ.trans h, hne, hprod⟩

/-- Pushing `Finset.nonemptySubprodSet` forward along a monoid homomorphism. -/
theorem image_nonemptySubprodSet (f : G →* H) (I : Finset ι) (s : ι → G) :
    f '' I.nonemptySubprodSet s = I.nonemptySubprodSet (f ∘ s) := by
  ext y
  simp only [Set.mem_image, mem_nonemptySubprodSet_iff, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨J, hJ, hne, rfl⟩, rfl⟩
    exact ⟨J, hJ, hne, (map_prod f s J).symm⟩
  · rintro ⟨J, hJ, hne, hy⟩
    exact ⟨∏ j ∈ J, s j, ⟨J, hJ, hne, rfl⟩, (map_prod f s J).trans hy⟩

/-- Membership bridge between `nonemptySubsumSet` on `Additive G` and `nonemptySubprodSet`. -/
theorem mem_nonemptySubsumSet_ofMul_iff {I : Finset ι} {s : ι → G} {x : G} :
    Additive.ofMul x ∈ I.nonemptySubsumSet (fun i ↦ Additive.ofMul (s i)) ↔
      x ∈ I.nonemptySubprodSet s := by
  simp only [mem_nonemptySubsumSet_iff, mem_nonemptySubprodSet_iff, ← ofMul_prod,
    EmbeddingLike.apply_eq_iff_eq]

/-- Membership bridge between `nonemptySubprodSet` on `Multiplicative A` and `nonemptySubsumSet`. -/
theorem mem_nonemptySubprodSet_ofAdd_iff {A : Type*} [AddCommMonoid A] {I : Finset ι}
    {s : ι → A} {x : A} :
    Multiplicative.ofAdd x ∈ I.nonemptySubprodSet (fun i ↦ Multiplicative.ofAdd (s i)) ↔
      x ∈ I.nonemptySubsumSet s := by
  simp only [mem_nonemptySubprodSet_iff, mem_nonemptySubsumSet_iff, ← ofAdd_sum,
    EmbeddingLike.apply_eq_iff_eq]

/-- Set-level `Additive.ofMul` preimage bridge between `nonemptySubsumSet` and
`nonemptySubprodSet`. -/
theorem preimage_ofMul_nonemptySubsumSet (I : Finset ι) (s : ι → G) :
    Additive.ofMul ⁻¹' I.nonemptySubsumSet (fun i ↦ Additive.ofMul (s i)) =
      I.nonemptySubprodSet s := by
  ext x
  exact mem_nonemptySubsumSet_ofMul_iff

/-- Set-level `Multiplicative.ofAdd` preimage bridge between `nonemptySubprodSet` and
`nonemptySubsumSet`. -/
theorem preimage_ofAdd_nonemptySubprodSet {A : Type*} [AddCommMonoid A] (I : Finset ι)
    (s : ι → A) :
    Multiplicative.ofAdd ⁻¹' I.nonemptySubprodSet (fun i ↦ Multiplicative.ofAdd (s i)) =
      I.nonemptySubsumSet s := by
  ext x
  exact mem_nonemptySubprodSet_ofAdd_iff

end CommMonoid

end Finset

/-! ### 2. Baker–Schmidt step and threshold -/

namespace AddCommGroup

private lemma two_pow_cardFactors_le : ∀ {n : ℕ}, 1 ≤ n →
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm_eq⟩ := hdvd
      have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm_eq; omega
        · exact hpos
      have hm_lt : m < n := by
        have hp2 := hp.two_le
        nlinarith
      rw [hm_eq, ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
        ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
      exact Nat.mul_le_mul hp.two_le (ih m hm_lt hm_pos)

private lemma one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      calc (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ)
        _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ * Real.exp (1 / 2 : ℝ) := by
          gcongr; linarith
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp

private lemma cardFactors_le_two_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.cardFactors n : ℝ) ≤ 2 * Real.log n := by
  have hpow : (2 : ℝ) ^ ArithmeticFunction.cardFactors n ≤ (n : ℝ) := by
    exact_mod_cast two_pow_cardFactors_le hn
  have hlog : Real.log ((2 : ℝ) ^ ArithmeticFunction.cardFactors n) ≤ Real.log n :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 := one_half_le_log_two
  nlinarith

section StepAndBound

variable (G : Type*) [AddCommGroup G] [Fintype G]

/-- The *Baker–Schmidt character step*
$$T_{\mathrm{BS}}(G) = \left\lceil \frac{\mathrm{exp}(G)^2}{2}\log(2|G|)\right\rceil
  + \lceil \log_2(2|G|)\rceil + 2$$
of a finite additive abelian group $G$. -/
noncomputable def bakerSchmidtStep : ℕ :=
  ⌈((AddMonoid.exponent G : ℝ) ^ 2 / 2) * Real.log (2 * Fintype.card G)⌉₊ +
    Nat.clog 2 (2 * Fintype.card G) + 2

/-- Definitional unfolding of `AddCommGroup.bakerSchmidtStep`. -/
theorem bakerSchmidtStep_def :
    bakerSchmidtStep G =
      ⌈((AddMonoid.exponent G : ℝ) ^ 2 / 2) * Real.log (2 * Fintype.card G)⌉₊ +
        Nat.clog 2 (2 * Fintype.card G) + 2 := by
  rfl

/-- Lower bound $2 \le T_{\mathrm{BS}}(G)$ for every finite additive abelian group $G$. -/
theorem two_le_bakerSchmidtStep : 2 ≤ bakerSchmidtStep G := by
  rw [bakerSchmidtStep_def]
  omega

/-- Strict positivity $0 < T_{\mathrm{BS}}(G)$ for every finite additive abelian group $G$. -/
theorem bakerSchmidtStep_pos : 0 < bakerSchmidtStep G :=
  lt_of_lt_of_le zero_lt_two (two_le_bakerSchmidtStep G)

/-- The *Baker–Schmidt subgroup-representation threshold*
$B_{\mathrm{BS}}(G) = \Omega(|G|)\,T_{\mathrm{BS}}(G)$ of a finite additive abelian group $G$,
where $\Omega(|G|)$ is the number of prime factors of $|G|$ counted with multiplicity. -/
noncomputable def bakerSchmidtBound : ℕ :=
  ArithmeticFunction.cardFactors (Fintype.card G) * bakerSchmidtStep G

/-- Definitional unfolding of `AddCommGroup.bakerSchmidtBound`. -/
theorem bakerSchmidtBound_def :
    bakerSchmidtBound G =
      ArithmeticFunction.cardFactors (Fintype.card G) * bakerSchmidtStep G := by
  rfl

@[simp]
theorem bakerSchmidtBound_eq_zero_of_subsingleton [Subsingleton G] :
    bakerSchmidtBound G = 0 := by
  rw [bakerSchmidtBound_def, Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩,
    ArithmeticFunction.cardFactors_one, zero_mul]

/-- For every nontrivial finite additive abelian group $G$, $1 \le B_{\mathrm{BS}}(G)$. -/
theorem one_le_bakerSchmidtBound [Nontrivial G] : 1 ≤ bakerSchmidtBound G := by
  rw [bakerSchmidtBound_def]
  have hΩ : 1 ≤ ArithmeticFunction.cardFactors (Fintype.card G) :=
    ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr Fintype.one_lt_card
  exact Nat.mul_pos hΩ (bakerSchmidtStep_pos G)

/-- Strict positivity of $B_{\mathrm{BS}}(G)$ for nontrivial $G$. -/
theorem bakerSchmidtBound_pos [Nontrivial G] : 0 < bakerSchmidtBound G :=
  one_le_bakerSchmidtBound G

/-- Explicit smooth upper bound on `AddCommGroup.bakerSchmidtBound`:
$$B_{\mathrm{BS}}(G) \le (\mathrm{exp}(G)^2 + 8)\,(\log(2|G|) + 4)^2.$$ -/
theorem bakerSchmidtBound_le_real :
    (bakerSchmidtBound G : ℝ) ≤
      ((AddMonoid.exponent G : ℝ) ^ 2 + 8) * (Real.log (2 * Fintype.card G) + 4) ^ 2 := by
  set N := Fintype.card G
  set L : ℝ := (AddMonoid.exponent G : ℝ)
  set X : ℝ := Real.log (2 * (N : ℝ))
  have hN1 : 1 ≤ N := Fintype.card_pos
  have h2N : 2 ≤ 2 * N := by omega
  have hX_nonneg : 0 ≤ X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * N))
  have hΩ : (ArithmeticFunction.cardFactors N : ℝ) ≤ 2 * X := by
    have h1 := cardFactors_le_two_mul_log hN1
    have hlog_le : Real.log (N : ℝ) ≤ X :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : N ≤ 2 * N))
    linarith
  have hceil : (⌈(L ^ 2 / 2) * X⌉₊ : ℝ) ≤ (L ^ 2 / 2) * X + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hclog : (Nat.clog 2 (2 * N) : ℝ) ≤ 2 * X + 1 := by
    have hc_pos : 1 ≤ Nat.clog 2 (2 * N) := Nat.clog_pos (by norm_num) (by omega)
    have hpow_lt : 2 ^ (Nat.clog 2 (2 * N) - 1) < 2 * N := by
      simpa using Nat.pow_pred_clog_lt_self 2 (x := 2 * N) (by omega)
    have hpow_real : (2 : ℝ) ^ (Nat.clog 2 (2 * N) - 1) ≤ 2 * (N : ℝ) := by
      exact_mod_cast hpow_lt.le
    have hlog_pow : Real.log ((2 : ℝ) ^ (Nat.clog 2 (2 * N) - 1)) ≤ X :=
      Real.log_le_log (by positivity) hpow_real
    rw [Real.log_pow, Nat.cast_sub hc_pos, Nat.cast_one] at hlog_pow
    have hlog2 := one_half_le_log_two
    have hsub_nonneg : 0 ≤ (Nat.clog 2 (2 * N) : ℝ) - 1 :=
      sub_nonneg.mpr (by exact_mod_cast hc_pos)
    nlinarith
  have hstep : (bakerSchmidtStep G : ℝ) ≤ (L ^ 2 / 2 + 2) * X + 4 := by
    rw [bakerSchmidtStep_def]
    push_cast
    linarith
  rw [bakerSchmidtBound_def]
  push_cast
  have hprod : (ArithmeticFunction.cardFactors N : ℝ) * (bakerSchmidtStep G : ℝ) ≤
      (2 * X) * ((L ^ 2 / 2 + 2) * X + 4) := by
    gcongr
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  nlinarith

end StepAndBound

section Congr

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]

/-- Isomorphism invariance of `AddCommGroup.bakerSchmidtStep` across additive equivalences. -/
theorem bakerSchmidtStep_congr (e : G ≃+ H) : bakerSchmidtStep G = bakerSchmidtStep H := by
  rw [bakerSchmidtStep_def, bakerSchmidtStep_def, AddMonoid.exponent_eq_of_addEquiv e,
    Fintype.card_congr e.toEquiv]

/-- Isomorphism invariance of `AddCommGroup.bakerSchmidtBound` across additive equivalences. -/
theorem bakerSchmidtBound_congr (e : G ≃+ H) : bakerSchmidtBound G = bakerSchmidtBound H := by
  rw [bakerSchmidtBound_def, bakerSchmidtBound_def, bakerSchmidtStep_congr e,
    Fintype.card_congr e.toEquiv]

end Congr

/-! ### 3. Baker–Schmidt subgroup representation theorem -/

private lemma bakerSchmidtStep_mono_of_le {K H : Type*} [AddCommGroup K] [AddCommGroup H]
    [Fintype K] [Fintype H] (hexp : AddMonoid.exponent K ≤ AddMonoid.exponent H)
    (hcard : Fintype.card K ≤ Fintype.card H) :
    bakerSchmidtStep K ≤ bakerSchmidtStep H := by
  rw [bakerSchmidtStep_def, bakerSchmidtStep_def]
  have hK1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hlogK_nonneg : 0 ≤ Real.log (2 * (Fintype.card K : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card K))
  have hlog : Real.log (2 * (Fintype.card K : ℝ)) ≤ Real.log (2 * (Fintype.card H : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hcard)
  have hexpR : (AddMonoid.exponent K : ℝ) ^ 2 ≤ (AddMonoid.exponent H : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hexp) 2
  have hceil :
      ⌈((AddMonoid.exponent K : ℝ) ^ 2 / 2) * Real.log (2 * Fintype.card K)⌉₊ ≤
        ⌈((AddMonoid.exponent H : ℝ) ^ 2 / 2) * Real.log (2 * Fintype.card H)⌉₊ := by
    apply Nat.ceil_mono
    gcongr
  have hclog : Nat.clog 2 (2 * Fintype.card K) ≤ Nat.clog 2 (2 * Fintype.card H) :=
    Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hcard)
  omega

private lemma addChar_map_sum {H : Type*} [AddCommGroup H] {ι : Type*} (ψ : AddChar H ℂ)
    (J : Finset ι) (s : ι → H) : ψ (∑ j ∈ J, s j) = ∏ j ∈ J, ψ (s j) := by
  classical
  induction J using Finset.induction with
  | empty => simp
  | insert a J ha ih => rw [Finset.sum_insert ha, ψ.map_add_eq_mul, Finset.prod_insert ha, ih]

private lemma norm_one_add_root_of_unity_le {z : ℂ} {L : ℕ} (hL : 2 ≤ L) (hzL : z ^ L = 1)
    (hz1 : z ≠ 1) : ‖(1 : ℂ) + z‖ ≤ 2 * Real.exp (-2 / (L : ℝ) ^ 2) := by
  have hL_pos : (0 : ℝ) < L := by positivity
  have hz_norm : ‖z‖ = 1 := by
    have hpow : ‖z‖ ^ L = 1 := by rw [← norm_pow, hzL, norm_one]
    exact pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega) |>.mp hpow
  set θ : ℝ := z.arg
  have hθ_pi : |θ| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hz_exp : Complex.exp ((θ : ℂ) * Complex.I) = z := by
    simpa [hz_norm, θ] using Complex.norm_mul_exp_arg_mul_I z
  have hexpL : Complex.exp (((L : ℝ) * θ : ℂ) * Complex.I) = 1 := by
    have h1 : Complex.exp ((L : ℂ) * ((θ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.exp_natCast_mul, hz_exp, hzL]
    simpa [mul_assoc] using h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexpL
  have hk_real : (L : ℝ) * θ = (k : ℝ) * (2 * Real.pi) := by
    simpa [← mul_assoc] using congrArg Complex.im hk
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hk_real
    have hθ0 : θ = 0 := hk_real.resolve_left hL_pos.ne'
    exact hz1 (by simp [← hz_exp, hθ0])
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk_ne
  have hθ_low : 2 * Real.pi / (L : ℝ) ≤ |θ| := by
    rw [div_le_iff₀' hL_pos]
    have habs := congrArg abs hk_real
    rw [abs_mul, abs_of_pos hL_pos, abs_mul, abs_of_pos Real.two_pi_pos] at habs
    nlinarith [Real.two_pi_pos]
  have hsin_low : 2 / (L : ℝ) ≤ Real.sin (|θ| / 2) := by
    have hbound := Real.mul_le_sin (x := |θ| / 2) (by positivity) (by linarith)
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc 2 / (L : ℝ)
      _ = (2 / Real.pi) * ((2 * Real.pi / (L : ℝ)) / 2) := by field_simp
      _ ≤ (2 / Real.pi) * (|θ| / 2) := by gcongr
      _ ≤ Real.sin (|θ| / 2) := hbound
  have hsin_sq : (2 / (L : ℝ)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have habs_sin : Real.sin (|θ| / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
      rcases le_total 0 θ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, neg_div, Real.sin_neg, neg_sq]
    rw [← habs_sin]
    exact pow_le_pow_left₀ (by positivity) hsin_low 2
  have hnorm_sq : ‖(1 : ℂ) + z‖ ^ 2 = 4 * (1 - Real.sin (θ / 2) ^ 2) := by
    rw [← hz_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : ((1 : ℂ) + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).re =
        1 + Real.cos θ := by
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    have him : ((1 : ℂ) + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).im =
        Real.sin θ := by
      simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h1 : Real.cos (2 * (θ / 2)) = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 :=
        Real.cos_two_mul' (θ / 2)
      have h2 := Real.sin_sq_add_cos_sq (θ / 2)
      have h3 : 2 * (θ / 2) = θ := by ring
      rw [h3] at h1
      linarith
    nlinarith
  have hexp_bound : 1 - 4 / (L : ℝ) ^ 2 ≤ Real.exp (-2 / (L : ℝ) ^ 2) ^ 2 := by
    calc 1 - 4 / (L : ℝ) ^ 2
      _ = -(4 / (L : ℝ) ^ 2) + 1 := by ring
      _ ≤ Real.exp (-(4 / (L : ℝ) ^ 2)) := Real.add_one_le_exp _
      _ = Real.exp (-2 / (L : ℝ) ^ 2) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        ring
  have hsq_le : ‖(1 : ℂ) + z‖ ^ 2 ≤ (2 * Real.exp (-2 / (L : ℝ) ^ 2)) ^ 2 := by
    have hdiv_sq : (2 / (L : ℝ)) ^ 2 = 4 / (L : ℝ) ^ 2 := by ring
    rw [hdiv_sq] at hsin_sq
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by linarith)

private lemma norm_prod_one_add_char_le {H : Type*} [AddCommGroup H] [Fintype H] [Nontrivial H]
    {ι : Type*} (I : Finset ι) (s : ι → H) {T : ℕ} (hT : bakerSchmidtStep H ≤ T)
    {ψ : AddChar H ℂ} (hbad : T ≤ (I.filter fun i ↦ ψ (s i) ≠ 1).card) :
    ‖∏ j ∈ I, ((1 : ℂ) + ψ (s j))‖ ≤ (2 : ℝ) ^ I.card / (2 * Fintype.card H) := by
  classical
  have hL2 : 2 ≤ AddMonoid.exponent H := AddMonoid.one_lt_exponent
  set L := AddMonoid.exponent H
  have hL_pos : (0 : ℝ) < L := by positivity
  set B := I.filter fun i ↦ ψ (s i) ≠ 1
  set Gset := I.filter fun i ↦ ¬ ψ (s i) ≠ 1
  have hdisj : Disjoint B Gset := Finset.disjoint_filter_filter_not I I (fun i ↦ ψ (s i) ≠ 1)
  have hunion : B ∪ Gset = I := Finset.filter_union_filter_not_eq (p := fun i ↦ ψ (s i) ≠ 1) I
  have hcard_eq : B.card + Gset.card = I.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hprod_B : ‖∏ j ∈ B, ((1 : ℂ) + ψ (s j))‖ ≤
      (2 * Real.exp (-2 / (L : ℝ) ^ 2)) ^ B.card := by
    rw [norm_prod]
    calc ∏ j ∈ B, ‖(1 : ℂ) + ψ (s j)‖
      _ ≤ ∏ _j ∈ B, (2 * Real.exp (-2 / (L : ℝ) ^ 2)) := by
        gcongr with j hj
        have hj_ne : ψ (s j) ≠ 1 := (Finset.mem_filter.mp hj).2
        have hj_pow : ψ (s j) ^ L = 1 := by
          rw [← ψ.map_nsmul_eq_pow, AddMonoid.exponent_nsmul_eq_zero, ψ.map_zero_eq_one]
        exact norm_one_add_root_of_unity_le hL2 hj_pow hj_ne
      _ = (2 * Real.exp (-2 / (L : ℝ) ^ 2)) ^ B.card := by simp
  have hprod_G : ‖∏ j ∈ Gset, ((1 : ℂ) + ψ (s j))‖ = (2 : ℝ) ^ Gset.card := by
    rw [norm_prod]
    have hcongr : ∀ j ∈ Gset, ‖(1 : ℂ) + ψ (s j)‖ = 2 := by
      intro j hj
      have hj1 : ψ (s j) = 1 := not_not.mp (Finset.mem_filter.mp hj).2
      rw [hj1]
      norm_num
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  have hsplit_prod : ∏ j ∈ I, ((1 : ℂ) + ψ (s j)) =
      (∏ j ∈ B, ((1 : ℂ) + ψ (s j))) * ∏ j ∈ Gset, ((1 : ℂ) + ψ (s j)) := by
    rw [← hunion, Finset.prod_union hdisj]
  have hnorm_total : ‖∏ j ∈ I, ((1 : ℂ) + ψ (s j))‖ ≤
      (2 : ℝ) ^ I.card * Real.exp (-2 * (B.card : ℝ) / (L : ℝ) ^ 2) := by
    rw [hsplit_prod, norm_mul, hprod_G]
    calc ‖∏ j ∈ B, ((1 : ℂ) + ψ (s j))‖ * (2 : ℝ) ^ Gset.card
      _ ≤ (2 * Real.exp (-2 / (L : ℝ) ^ 2)) ^ B.card * (2 : ℝ) ^ Gset.card := by gcongr
      _ = ((2 : ℝ) ^ B.card * (2 : ℝ) ^ Gset.card) *
          (Real.exp (-2 / (L : ℝ) ^ 2)) ^ B.card := by rw [mul_pow]; ring
      _ = (2 : ℝ) ^ I.card * Real.exp (-2 * (B.card : ℝ) / (L : ℝ) ^ 2) := by
        rw [← pow_add, hcard_eq, ← Real.exp_natCast_mul]
        congr 2
        ring
  have hTB : ((L : ℝ) ^ 2 / 2) * Real.log (2 * Fintype.card H) ≤ (B.card : ℝ) := by
    have hceil_step : ⌈((L : ℝ) ^ 2 / 2) * Real.log (2 * Fintype.card H)⌉₊ ≤
        bakerSchmidtStep H := by
      rw [bakerSchmidtStep_def]
      exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
    have hceil_le : ⌈((L : ℝ) ^ 2 / 2) * Real.log (2 * Fintype.card H)⌉₊ ≤ B.card :=
      (hceil_step.trans hT).trans hbad
    exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hexp_le : Real.exp (-2 * (B.card : ℝ) / (L : ℝ) ^ 2) ≤ (2 * (Fintype.card H : ℝ))⁻¹ := by
    have h2H_pos : (0 : ℝ) < 2 * Fintype.card H := by
      have := Fintype.card_pos (α := H)
      positivity
    rw [← Real.exp_log h2H_pos, ← Real.exp_neg, Real.exp_le_exp]
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
    nlinarith
  calc ‖∏ j ∈ I, ((1 : ℂ) + ψ (s j))‖
    _ ≤ (2 : ℝ) ^ I.card * Real.exp (-2 * (B.card : ℝ) / (L : ℝ) ^ 2) := hnorm_total
    _ ≤ (2 : ℝ) ^ I.card * (2 * (Fintype.card H : ℝ))⁻¹ := by gcongr
    _ = (2 : ℝ) ^ I.card / (2 * Fintype.card H) := div_eq_mul_inv _ _

private lemma fourier_dense_case {H : Type*} [AddCommGroup H] [Fintype H] [Nontrivial H]
    {ι : Type*} (I : Finset ι) (s : ι → H) {T : ℕ} (hT : bakerSchmidtStep H ≤ T)
    (hcard : T ≤ I.card)
    (hbad : ∀ ψ : AddChar H ℂ, ψ ≠ 0 → T ≤ (I.filter fun i ↦ ψ (s i) ≠ 1).card) (x : H) :
    ∃ J ⊆ I, J.Nonempty ∧ ∑ j ∈ J, s j = x := by
  classical
  let P := I.powerset.filter fun J ↦ ∑ j ∈ J, s j = x
  have hfour : (P.card : ℂ) * (Fintype.card H : ℂ) =
      ∑ ψ : AddChar H ℂ, ψ (-x) * ∏ j ∈ I, ((1 : ℂ) + ψ (s j)) := by
    have hlhs : (P.card : ℂ) * (Fintype.card H : ℂ) =
        ∑ J ∈ I.powerset, ∑ ψ : AddChar H ℂ, ψ (∑ j ∈ J, s j - x) := by
      have hite : ∀ J ∈ I.powerset, (∑ ψ : AddChar H ℂ, ψ (∑ j ∈ J, s j - x)) =
          if ∑ j ∈ J, s j = x then (Fintype.card H : ℂ) else 0 := by
        intro J _
        rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
      simp [P]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hterm : ∀ J ∈ I.powerset, ψ (∑ j ∈ J, s j - x) = ψ (-x) * ∏ j ∈ J, ψ (s j) := by
      intro J _
      rw [sub_eq_add_neg, ψ.map_add_eq_mul, mul_comm, addChar_map_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_one_add]
  let U : Finset (AddChar H ℂ) := Finset.univ.erase 0
  have hsplit : (∑ ψ : AddChar H ℂ, ψ (-x) * ∏ j ∈ I, ((1 : ℂ) + ψ (s j))) =
      (2 : ℂ) ^ I.card + ∑ ψ ∈ U, ψ (-x) * ∏ j ∈ I, ((1 : ℂ) + ψ (s j)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : AddChar H ℂ))]
    congr 1
    simp only [AddChar.zero_apply, one_mul, Finset.prod_const]
    norm_num
  have hdiff : ((2 : ℂ) ^ I.card - (P.card : ℂ) * (Fintype.card H : ℂ)) =
      -(∑ ψ ∈ U, ψ (-x) * ∏ j ∈ I, ((1 : ℂ) + ψ (s j))) := by
    rw [hfour, hsplit]
    ring
  have hre_le : (2 : ℝ) ^ I.card - (P.card : ℝ) * (Fintype.card H : ℝ) ≤
      ‖∑ ψ ∈ U, ψ (-x) * ∏ j ∈ I, ((1 : ℂ) + ψ (s j))‖ := by
    have hre_eq : ((2 : ℂ) ^ I.card - (P.card : ℂ) * (Fintype.card H : ℂ)).re =
        (2 : ℝ) ^ I.card - (P.card : ℝ) * (Fintype.card H : ℝ) := by norm_cast
    rw [← hre_eq]
    exact (Complex.re_le_norm _).trans_eq (by rw [hdiff, norm_neg])
  have hU_card : U.card = Fintype.card H - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, AddChar.card_eq]
  have hH_pos : 1 ≤ Fintype.card H := Fintype.card_pos
  have herr : ‖∑ ψ ∈ U, ψ (-x) * ∏ j ∈ I, ((1 : ℂ) + ψ (s j))‖ < (2 : ℝ) ^ I.card / 2 := by
    calc ‖∑ ψ ∈ U, ψ (-x) * ∏ j ∈ I, ((1 : ℂ) + ψ (s j))‖
      _ ≤ ∑ ψ ∈ U, ‖ψ (-x) * ∏ j ∈ I, ((1 : ℂ) + ψ (s j))‖ := norm_sum_le _ _
      _ ≤ ∑ _ψ ∈ U, ((2 : ℝ) ^ I.card / (2 * Fintype.card H)) := by
        refine Finset.sum_le_sum fun ψ hψ ↦ ?_
        rw [norm_mul, ψ.norm_apply (-x), one_mul]
        exact norm_prod_one_add_char_le I s hT (hbad ψ (Finset.ne_of_mem_erase hψ))
      _ = (U.card : ℝ) * ((2 : ℝ) ^ I.card / (2 * Fintype.card H)) := by simp
      _ < (Fintype.card H : ℝ) * ((2 : ℝ) ^ I.card / (2 * Fintype.card H)) := by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ I.card / (2 * Fintype.card H) := by positivity
        have hlt : (U.card : ℝ) < (Fintype.card H : ℝ) := by
          rw [hU_card]
          exact_mod_cast Nat.sub_lt hH_pos zero_lt_one
        exact mul_lt_mul_of_pos_right hlt hpos
      _ = (2 : ℝ) ^ I.card / 2 := by
        have hH_ne : (Fintype.card H : ℝ) ≠ 0 := by positivity
        field_simp
  have hP_gt : (1 : ℝ) * (Fintype.card H : ℝ) < (P.card : ℝ) * (Fintype.card H : ℝ) := by
    have hclog_le2 : Nat.clog 2 (2 * Fintype.card H) + 1 ≤ I.card := by
      have hs := hT.trans hcard
      rw [bakerSchmidtStep_def] at hs
      omega
    have hnat : 4 * Fintype.card H ≤ 2 ^ I.card := by
      calc 4 * Fintype.card H = 2 * (2 * Fintype.card H) := by ring
        _ ≤ 2 * 2 ^ Nat.clog 2 (2 * Fintype.card H) :=
          Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by norm_num) _)
        _ = 2 ^ (Nat.clog 2 (2 * Fintype.card H) + 1) := by ring
        _ ≤ 2 ^ I.card := Nat.pow_le_pow_right (by norm_num) hclog_le2
    have hreal : (4 : ℝ) * Fintype.card H ≤ (2 : ℝ) ^ I.card := by exact_mod_cast hnat
    have hH2 : (0 : ℝ) < Fintype.card H := by positivity
    linarith
  have hP_card : 1 < P.card := by
    have hlt_real : (1 : ℝ) < (P.card : ℝ) :=
      lt_of_mul_lt_mul_right hP_gt (by positivity)
    exact_mod_cast hlt_real
  obtain ⟨J₁, hJ₁, J₂, hJ₂, hne12⟩ := Finset.one_lt_card.mp hP_card
  by_cases hJ₁0 : J₁ = ∅
  · subst hJ₁0
    have hJ₂_mem := Finset.mem_filter.mp hJ₂
    exact ⟨J₂, Finset.mem_powerset.mp hJ₂_mem.1,
      Finset.ne_empty_iff_nonempty.mp hne12.symm, hJ₂_mem.2⟩
  · have hJ₁_mem := Finset.mem_filter.mp hJ₁
    exact ⟨J₁, Finset.mem_powerset.mp hJ₁_mem.1,
      Finset.ne_empty_iff_nonempty.mp hJ₁0, hJ₁_mem.2⟩

private lemma bakerSchmidt_aux {ι : Type*} :
    ∀ (n : ℕ) {H : Type*} [AddCommGroup H] [Fintype H], Fintype.card H = n →
      ∀ {T : ℕ}, bakerSchmidtStep H ≤ T →
      ∀ (I : Finset ι) (s : ι → H),
        1 ≤ I.card → (∀ i ∈ I, s i ≠ 0) →
        ArithmeticFunction.cardFactors (Fintype.card H) * T ≤ I.card →
        ∃ K : AddSubgroup H, Nontrivial K ∧
          ∀ x ∈ K, ∃ J ⊆ I, J.Nonempty ∧ (∀ j ∈ J, s j ∈ K) ∧ ∑ j ∈ J, s j = x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H _ _ hn T hT I s hI hs hcard
    classical
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hI
    have hnt : Nontrivial H := ⟨⟨s i₀, 0, hs i₀ hi₀⟩⟩
    by_cases hcase : ∃ ψ : AddChar H ℂ, ψ ≠ 0 ∧ (I.filter fun i ↦ ψ (s i) ≠ 1).card < T
    · obtain ⟨ψ, hψ0, hbad⟩ := hcase
      let K₀ : AddSubgroup H := ψ.toAddMonoidHom.ker
      have hmemK₀ : ∀ y : H, y ∈ K₀ ↔ ψ y = 1 := by
        intro y
        change Additive.ofMul (ψ y) = 0 ↔ ψ y = 1
        exact ofMul_eq_zero
      obtain ⟨y₀, hy₀⟩ := AddChar.ne_zero_iff.mp hψ0
      have hy₀_not : y₀ ∉ Set.range K₀.subtype := by
        rintro ⟨⟨k, hk⟩, rfl⟩
        exact hy₀ ((hmemK₀ k).mp hk)
      have hcard_lt : Fintype.card K₀ < Fintype.card H :=
        Fintype.card_lt_of_injective_of_notMem K₀.subtype K₀.subtype_injective hy₀_not
      have hdvd : Fintype.card K₀ ∣ Fintype.card H := by
        simpa [Nat.card_eq_fintype_card] using K₀.card_addSubgroup_dvd_card
      obtain ⟨q, hq⟩ := hdvd
      have hK₀_pos : 0 < Fintype.card K₀ := Fintype.card_pos
      have hq_gt : 1 < q := by
        have hlt' : Fintype.card K₀ * 1 < Fintype.card K₀ * q := by simpa [← hq] using hcard_lt
        exact lt_of_mul_lt_mul_left hlt' (Nat.zero_le _)
      have hΩ_step : ArithmeticFunction.cardFactors (Fintype.card K₀) + 1 ≤
          ArithmeticFunction.cardFactors (Fintype.card H) := by
        rw [hq, ArithmeticFunction.cardFactors_mul hK₀_pos.ne' (by omega)]
        have hΩq : 1 ≤ ArithmeticFunction.cardFactors q :=
          ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hq_gt
        omega
      let I' := I.filter fun i ↦ s i ∈ K₀
      have hfilter_compl : (I.filter fun i ↦ s i ∉ K₀) = (I.filter fun i ↦ ψ (s i) ≠ 1) := by
        refine Finset.filter_congr fun i _ ↦ ?_
        rw [hmemK₀]
      have hpart : I'.card + (I.filter fun i ↦ ψ (s i) ≠ 1).card = I.card := by
        rw [← hfilter_compl]
        exact Finset.card_filter_add_card_filter_not (fun i ↦ s i ∈ K₀)
      have hT_pos : 1 ≤ T := (bakerSchmidtStep_pos H).trans_le hT
      have hI'_gt : ArithmeticFunction.cardFactors (Fintype.card K₀) * T < I'.card := by
        have hmul_le : (ArithmeticFunction.cardFactors (Fintype.card K₀) + 1) * T ≤ I.card :=
          (Nat.mul_le_mul_right T hΩ_step).trans hcard
        rw [add_mul, one_mul] at hmul_le
        omega
      let s' : ι → K₀ := fun i ↦ if hi : s i ∈ K₀ then ⟨s i, hi⟩ else 0
      have hs'_coe : ∀ i ∈ I', (s' i : H) = s i := by
        intro i hi
        have hiK : s i ∈ K₀ := (Finset.mem_filter.mp hi).2
        simp [s', hiK]
      have hs'_ne : ∀ i ∈ I', s' i ≠ 0 := by
        intro i hi h0
        have hcoe : (s' i : H) = 0 := congrArg Subtype.val h0
        rw [hs'_coe i hi] at hcoe
        exact hs i (Finset.mem_filter.mp hi).1 hcoe
      have hexp_le : AddMonoid.exponent K₀ ≤ AddMonoid.exponent H := by
        have hdvd_exp : AddMonoid.exponent K₀ ∣ AddMonoid.exponent H :=
          AddMonoid.exponent_dvd_of_addMonoidHom K₀.subtype K₀.subtype_injective
        exact Nat.le_of_dvd AddMonoid.ExponentExists.of_finite.exponent_pos hdvd_exp
      have hstep_K₀ : bakerSchmidtStep K₀ ≤ T :=
        (bakerSchmidtStep_mono_of_le hexp_le hcard_lt.le).trans hT
      obtain ⟨K₁, hK₁_nt, hK₁_rep⟩ := ih (Fintype.card K₀) (hn ▸ hcard_lt) rfl hstep_K₀ I' s'
        (by omega) hs'_ne hI'_gt.le
      refine ⟨K₁.map K₀.subtype, ?_, ?_⟩
      · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hK₁_nt
        refine ⟨⟨⟨K₀.subtype a, AddSubgroup.mem_map_of_mem _ ha⟩,
          ⟨K₀.subtype b, AddSubgroup.mem_map_of_mem _ hb⟩, ?_⟩⟩
        intro heq
        exact hab (Subtype.ext (K₀.subtype_injective (Subtype.mk.inj heq)))
      · intro x hx
        rcases AddSubgroup.mem_map.mp hx with ⟨y, hyK₁, rfl⟩
        obtain ⟨J, hJI', hJne, hJs', hJsum⟩ := hK₁_rep y hyK₁
        refine ⟨J, hJI'.trans (Finset.filter_subset _ _), hJne, ?_, ?_⟩
        · intro j hj
          have hjI' : j ∈ I' := hJI' hj
          rw [← hs'_coe j hjI']
          exact AddSubgroup.mem_map_of_mem K₀.subtype (hJs' j hj)
        · calc ∑ j ∈ J, s j
            _ = ∑ j ∈ J, K₀.subtype (s' j) :=
              Finset.sum_congr rfl fun j hj ↦ (hs'_coe j (hJI' hj)).symm
            _ = K₀.subtype (∑ j ∈ J, s' j) := (map_sum K₀.subtype s' J).symm
            _ = K₀.subtype y := congrArg K₀.subtype hJsum
    · push Not at hcase
      have hΩ_pos : 1 ≤ ArithmeticFunction.cardFactors (Fintype.card H) :=
        ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr Fintype.one_lt_card
      have hT_le_card : T ≤ I.card := by
        calc T = 1 * T := (one_mul T).symm
          _ ≤ ArithmeticFunction.cardFactors (Fintype.card H) * T := Nat.mul_le_mul_right T hΩ_pos
          _ ≤ I.card := hcard
      refine ⟨⊤, AddSubgroup.topEquiv.symm.nontrivial, fun x _ ↦ ?_⟩
      obtain ⟨J, hJI, hJne, hJsum⟩ := fourier_dense_case I s hT hT_le_card hcase x
      exact ⟨J, hJI, hJne, fun _ _ ↦ AddSubgroup.mem_top _, hJsum⟩

/-- **Baker–Schmidt Subgroup Representation Theorem** (additive form; R. C. Baker and W. M. Schmidt,
1980, Proposition 1): in a finite additive abelian group $G$, if an indexed family $(s_i)_{i \in I}$
of nonzero elements satisfies $1 \le |I|$ and $B_{\mathrm{BS}}(G) \le |I|$, then $G$ contains a
nontrivial additive subgroup $H \le G$ every element of which is a nonempty subset sum of terms
$s_j$ ($j \in J \subseteq I$) that all lie in $H$. -/
theorem exists_nontrivial_addSubgroup_subset_nonemptySubsumSet
    {G : Type*} [AddCommGroup G] [Fintype G] {ι : Type*} (I : Finset ι) (s : ι → G)
    (hI : 1 ≤ I.card) (hs : ∀ i ∈ I, s i ≠ 0) (hcard : bakerSchmidtBound G ≤ I.card) :
    ∃ H : AddSubgroup G, Nontrivial H ∧
      ∀ x ∈ H, ∃ J ⊆ I, J.Nonempty ∧ (∀ j ∈ J, s j ∈ H) ∧ ∑ j ∈ J, s j = x :=
  bakerSchmidt_aux (Fintype.card G) rfl le_rfl I s hI hs
    (by simpa only [bakerSchmidtBound_def] using hcard)

/-- `Finset G` specialization of
`AddCommGroup.exists_nontrivial_addSubgroup_subset_nonemptySubsumSet` producing $B \subseteq A$
with $(B : \mathrm{Set}\,G) = A \cap H$ and
$(H : \mathrm{Set}\,G) \subseteq B.\mathrm{nonemptySubsumSet}\,\mathrm{id}$. -/
theorem exists_nontrivial_addSubgroup_nonemptySubsumSet_finset
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) (h0 : (0 : G) ∉ A)
    (hA : 1 ≤ A.card) (hcard : bakerSchmidtBound G ≤ A.card) :
    ∃ H : AddSubgroup G, Nontrivial H ∧
      ∃ B ⊆ A, (B : Set G) = (A : Set G) ∩ H ∧ (H : Set G) ⊆ B.nonemptySubsumSet id := by
  classical
  have hs : ∀ a ∈ A, a ≠ 0 := by
    intro a ha rfl
    exact h0 ha
  obtain ⟨H, hHnt, hHrep⟩ :=
    exists_nontrivial_addSubgroup_subset_nonemptySubsumSet A id hA hs hcard
  refine ⟨H, hHnt, A.filter (· ∈ H), Finset.filter_subset _ _, ?_, ?_⟩
  · ext x
    simp
  · intro x hx
    obtain ⟨J, hJA, hJne, hJH, hJsum⟩ := hHrep x hx
    exact Finset.mem_nonemptySubsumSet_iff.mpr
      ⟨J, fun j hj ↦ Finset.mem_filter.mpr ⟨hJA hj, hJH j hj⟩, hJne, hJsum⟩

end AddCommGroup

namespace CommGroup

section StepAndBound

variable (G : Type*) [CommGroup G] [Fintype G]

/-- The *Baker–Schmidt character step* $T_{\mathrm{BS}}(G)$ of a finite multiplicative abelian
group $G$, defined as `AddCommGroup.bakerSchmidtStep (Additive G)`. -/
noncomputable def bakerSchmidtStep : ℕ :=
  AddCommGroup.bakerSchmidtStep (Additive G)

/-- Definitional unfolding of `CommGroup.bakerSchmidtStep`. -/
theorem bakerSchmidtStep_def :
    bakerSchmidtStep G = AddCommGroup.bakerSchmidtStep (Additive G) := by
  rfl

/-- Lower bound $2 \le T_{\mathrm{BS}}(G)$ for every finite multiplicative abelian group $G$. -/
theorem two_le_bakerSchmidtStep : 2 ≤ bakerSchmidtStep G :=
  AddCommGroup.two_le_bakerSchmidtStep (Additive G)

/-- Strict positivity $0 < T_{\mathrm{BS}}(G)$ for every finite multiplicative abelian group $G$. -/
theorem bakerSchmidtStep_pos : 0 < bakerSchmidtStep G :=
  AddCommGroup.bakerSchmidtStep_pos (Additive G)

/-- The *Baker–Schmidt subgroup-representation threshold*
$B_{\mathrm{BS}}(G) = \Omega(|G|)\,T_{\mathrm{BS}}(G)$ of a finite multiplicative abelian group $G$,
defined as `AddCommGroup.bakerSchmidtBound (Additive G)`. -/
noncomputable def bakerSchmidtBound : ℕ :=
  AddCommGroup.bakerSchmidtBound (Additive G)

/-- Definitional unfolding of `CommGroup.bakerSchmidtBound`. -/
theorem bakerSchmidtBound_def :
    bakerSchmidtBound G = AddCommGroup.bakerSchmidtBound (Additive G) := by
  rfl

@[simp]
theorem bakerSchmidtBound_eq_zero_of_subsingleton [Subsingleton G] :
    bakerSchmidtBound G = 0 :=
  AddCommGroup.bakerSchmidtBound_eq_zero_of_subsingleton (Additive G)

/-- For every nontrivial finite multiplicative abelian group $G$, $1 \le B_{\mathrm{BS}}(G)$. -/
theorem one_le_bakerSchmidtBound [Nontrivial G] : 1 ≤ bakerSchmidtBound G :=
  AddCommGroup.one_le_bakerSchmidtBound (Additive G)

/-- Strict positivity of $B_{\mathrm{BS}}(G)$ for nontrivial $G$. -/
theorem bakerSchmidtBound_pos [Nontrivial G] : 0 < bakerSchmidtBound G :=
  AddCommGroup.bakerSchmidtBound_pos (Additive G)

/-- Explicit smooth upper bound on `CommGroup.bakerSchmidtBound`:
$$B_{\mathrm{BS}}(G) \le (\mathrm{exp}(G)^2 + 8)\,(\log(2|G|) + 4)^2.$$ -/
theorem bakerSchmidtBound_le_real :
    (bakerSchmidtBound G : ℝ) ≤
      ((Monoid.exponent G : ℝ) ^ 2 + 8) * (Real.log (2 * Fintype.card G) + 4) ^ 2 := by
  simpa only [bakerSchmidtBound_def, AddMonoid.exponent_additive,
    Fintype.card_congr Additive.toMul] using AddCommGroup.bakerSchmidtBound_le_real (Additive G)

end StepAndBound

section Congr

variable {G H : Type*} [CommGroup G] [CommGroup H] [Fintype G] [Fintype H]

/-- Isomorphism invariance of `CommGroup.bakerSchmidtStep` across multiplicative equivalences. -/
theorem bakerSchmidtStep_congr (e : G ≃* H) : bakerSchmidtStep G = bakerSchmidtStep H :=
  AddCommGroup.bakerSchmidtStep_congr (MulEquiv.toAdditive e)

/-- Isomorphism invariance of `CommGroup.bakerSchmidtBound` across multiplicative equivalences. -/
theorem bakerSchmidtBound_congr (e : G ≃* H) : bakerSchmidtBound G = bakerSchmidtBound H :=
  AddCommGroup.bakerSchmidtBound_congr (MulEquiv.toAdditive e)

end Congr

section BakerSchmidt

/-- **Baker–Schmidt Subgroup Representation Theorem** (multiplicative form; R. C. Baker and
W. M. Schmidt, 1980, Proposition 1): in a finite abelian group $G$, if an indexed family
$(s_i)_{i \in I}$ of non-identity elements satisfies $1 \le |I|$ and $B_{\mathrm{BS}}(G) \le |I|$,
then $G$ contains a nontrivial subgroup $H \le G$ every element of which is a nonempty subset
product of terms $s_j$ ($j \in J \subseteq I$) that all lie in $H$. -/
theorem exists_nontrivial_subgroup_subset_nonemptySubprodSet
    {G : Type*} [CommGroup G] [Fintype G] {ι : Type*} (I : Finset ι) (s : ι → G)
    (hI : 1 ≤ I.card) (hs : ∀ i ∈ I, s i ≠ 1) (hcard : bakerSchmidtBound G ≤ I.card) :
    ∃ H : Subgroup G, Nontrivial H ∧
      ∀ x ∈ H, ∃ J ⊆ I, J.Nonempty ∧ (∀ j ∈ J, s j ∈ H) ∧ ∏ j ∈ J, s j = x := by
  rw [bakerSchmidtBound_def] at hcard
  have hs' : ∀ i ∈ I, Additive.ofMul (s i) ≠ 0 := by
    intro i hi
    rw [ne_eq, ofMul_eq_zero]
    exact hs i hi
  obtain ⟨K, hKnt, hKrep⟩ :=
    AddCommGroup.exists_nontrivial_addSubgroup_subset_nonemptySubsumSet I
      (fun i ↦ Additive.ofMul (s i)) hI hs' hcard
  let H : Subgroup G := AddSubgroup.toSubgroup' K
  have hHnt : Nontrivial H := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hKnt
    refine ⟨⟨⟨Additive.toMul a, ha⟩, ⟨Additive.toMul b, hb⟩, ?_⟩⟩
    intro heq
    apply hab
    exact Subtype.ext (Additive.toMul.injective (congrArg Subtype.val heq))
  refine ⟨H, hHnt, fun x hx ↦ ?_⟩
  obtain ⟨J, hJI, hJne, hJK, hJsum⟩ := hKrep (Additive.ofMul x) hx
  refine ⟨J, hJI, hJne, fun j hj ↦ hJK j hj, ?_⟩
  exact Additive.ofMul.injective ((ofMul_prod J s).trans hJsum)

/-- Subset-form `Finset G` specialization of Baker–Schmidt: for $A \subseteq G \setminus \{1\}$
with $1 \le |A|$ and $B_{\mathrm{BS}}(G) \le |A|$, some nontrivial subgroup $H \le G$ has every
element expressible as a nonempty product of a subset $J \subseteq A$ contained in $H$. -/
theorem exists_nontrivial_subgroup_forall_mem_subprod_finset
    {G : Type*} [CommGroup G] [Fintype G] (A : Finset G) (h1 : (1 : G) ∉ A)
    (hA : 1 ≤ A.card) (hcard : bakerSchmidtBound G ≤ A.card) :
    ∃ H : Subgroup G, Nontrivial H ∧
      ∀ x ∈ H, ∃ J ⊆ A, J.Nonempty ∧ (∀ a ∈ J, a ∈ H) ∧ ∏ a ∈ J, a = x := by
  refine exists_nontrivial_subgroup_subset_nonemptySubprodSet A id hA ?_ hcard
  intro a ha rfl
  exact h1 ha

/-- Set-inclusion `Finset G` specialization of Baker–Schmidt: for $A \subseteq G \setminus \{1\}$
with $1 \le |A|$ and $B_{\mathrm{BS}}(G) \le |A|$, there exist a nontrivial subgroup $H \le G$ and
$B \subseteq A$ with $(B : \mathrm{Set}\,G) = A \cap H$ and
$(H : \mathrm{Set}\,G) \subseteq B.\mathrm{nonemptySubprodSet}\,\mathrm{id}$. -/
theorem exists_nontrivial_subgroup_nonemptySubprodSet_finset
    {G : Type*} [CommGroup G] [Fintype G] (A : Finset G) (h1 : (1 : G) ∉ A)
    (hA : 1 ≤ A.card) (hcard : bakerSchmidtBound G ≤ A.card) :
    ∃ H : Subgroup G, Nontrivial H ∧
      ∃ B ⊆ A, (B : Set G) = (A : Set G) ∩ H ∧ (H : Set G) ⊆ B.nonemptySubprodSet id := by
  classical
  obtain ⟨H, hHnt, hHrep⟩ := exists_nontrivial_subgroup_forall_mem_subprod_finset A h1 hA hcard
  refine ⟨H, hHnt, A.filter (· ∈ H), Finset.filter_subset _ _, ?_, ?_⟩
  · ext x
    simp
  · intro x hx
    obtain ⟨J, hJA, hJne, hJH, hJprod⟩ := hHrep x hx
    exact Finset.mem_nonemptySubprodSet_iff.mpr
      ⟨J, fun a ha ↦ Finset.mem_filter.mpr ⟨hJA ha, hJH a ha⟩, hJne, hJprod⟩

end BakerSchmidt

end CommGroup

/-! ### 4. Concrete witnesses, sharpness counterexamples, and Davenport bound -/

namespace AddCommGroup

/-- Concrete joint-hypothesis inhabitation and nontrivial-subgroup witness for Baker–Schmidt on
$\mathbb{Z}/4\mathbb{Z}$. -/
theorem bakerSchmidt_witness_zmod_four :
    let n := bakerSchmidtBound (ZMod 4)
    let I : Finset (Fin n) := Finset.univ
    let s : Fin n → ZMod 4 := fun _ ↦ 1
    Nontrivial (ZMod 4) ∧ 1 ≤ I.card ∧ (∀ i ∈ I, s i ≠ 0) ∧
      bakerSchmidtBound (ZMod 4) ≤ I.card ∧
      ∃ H : AddSubgroup (ZMod 4), Nontrivial H ∧
        ∀ x ∈ H, ∃ J ⊆ I, J.Nonempty ∧ (∀ j ∈ J, s j ∈ H) ∧ ∑ j ∈ J, s j = x := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have hnt : Nontrivial (ZMod 4) := inferInstance
  have h1 : 1 ≤ (Finset.univ : Finset (Fin (bakerSchmidtBound (ZMod 4)))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact one_le_bakerSchmidtBound (ZMod 4)
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin (bakerSchmidtBound (ZMod 4)))),
      (1 : ZMod 4) ≠ 0 := fun _ _ ↦ by decide
  have hle : bakerSchmidtBound (ZMod 4) ≤
      (Finset.univ : Finset (Fin (bakerSchmidtBound (ZMod 4)))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
  exact ⟨hnt, h1, hs, hle,
    exists_nontrivial_addSubgroup_subset_nonemptySubsumSet _ _ h1 hs hle⟩

/-- Length-bound sharpness on $\mathbb{Z}/4\mathbb{Z}$: the nonzero sequence $(1, 1, 1)$ of length
$3 < B_{\mathrm{BS}}(\mathbb{Z}/4\mathbb{Z})$ admits no nontrivial additive subgroup represented by
nonempty subset sums, since $0 \in H$ cannot be written as a nonempty subsum of $(1, 1, 1)$. -/
theorem not_exists_nontrivial_addSubgroup_subsum_fin_three_zmod_four :
    Nontrivial (ZMod 4) ∧
      1 ≤ (Finset.univ : Finset (Fin 3)).card ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 3)), Function.const (Fin 3) (1 : ZMod 4) i ≠ 0) ∧
      ¬ ∃ H : AddSubgroup (ZMod 4), Nontrivial H ∧
        ∀ x ∈ H, ∃ J ⊆ (Finset.univ : Finset (Fin 3)),
          J.Nonempty ∧ (∀ j ∈ J, Function.const (Fin 3) (1 : ZMod 4) j ∈ H) ∧
          ∑ j ∈ J, Function.const (Fin 3) (1 : ZMod 4) j = x := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨inferInstance, by decide, ?_, ?_⟩
  · intro _ _
    rw [Function.const_apply]
    decide
  · rintro ⟨H, -, hH⟩
    obtain ⟨J, -, hJne, -, hJsum⟩ := hH 0 H.zero_mem
    exact AddCommMonoid.isZeroSumFree_iff.mp
      AddCommMonoid.isZeroSumFree_fin_three_zmod_four.2 J hJne hJsum

/-- **Davenport bound from Baker–Schmidt** (additive form): every finite additive abelian group $G$
satisfies $D(G) \le B_{\mathrm{BS}}(G) + 1$. -/
theorem davenportConstant_le_bakerSchmidtBound_add_one (G : Type*) [AddCommGroup G] [Fintype G] :
    davenportConstant G ≤ bakerSchmidtBound G + 1 := by
  rw [davenportConstant_le_iff (Nat.succ_pos _)]
  intro g hg
  have h1 : 1 ≤ (Finset.univ : Finset (Fin (bakerSchmidtBound G + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hle : bakerSchmidtBound G ≤ (Finset.univ : Finset (Fin (bakerSchmidtBound G + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨H, -, hH⟩ := exists_nontrivial_addSubgroup_subset_nonemptySubsumSet Finset.univ g h1
    (fun i _ ↦ hg.ne_zero i) hle
  obtain ⟨J, -, hJne, -, hJsum⟩ := hH 0 H.zero_mem
  exact AddCommMonoid.isZeroSumFree_iff.mp hg J hJne hJsum

end AddCommGroup

namespace CommGroup

/-- Concrete joint-hypothesis inhabitation and nontrivial-subgroup witness for Baker–Schmidt on
`Multiplicative (ZMod 4)`. -/
theorem bakerSchmidt_witness_multiplicative_zmod_four :
    let n := bakerSchmidtBound (Multiplicative (ZMod 4))
    let I : Finset (Fin n) := Finset.univ
    let s : Fin n → Multiplicative (ZMod 4) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 4)
    Nontrivial (Multiplicative (ZMod 4)) ∧ 1 ≤ I.card ∧ (∀ i ∈ I, s i ≠ 1) ∧
      bakerSchmidtBound (Multiplicative (ZMod 4)) ≤ I.card ∧
      ∃ H : Subgroup (Multiplicative (ZMod 4)), Nontrivial H ∧
        ∀ x ∈ H, ∃ J ⊆ I, J.Nonempty ∧ (∀ j ∈ J, s j ∈ H) ∧ ∏ j ∈ J, s j = x := by
  have : Fact (1 < 4) := ⟨by decide⟩
  have hnt : Nontrivial (Multiplicative (ZMod 4)) := inferInstance
  have h1 : 1 ≤
      (Finset.univ : Finset (Fin (bakerSchmidtBound (Multiplicative (ZMod 4))))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact one_le_bakerSchmidtBound (Multiplicative (ZMod 4))
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin (bakerSchmidtBound (Multiplicative (ZMod 4))))),
      Multiplicative.ofAdd (1 : ZMod 4) ≠ 1 := by
    intro _ _
    rw [ne_eq, ofAdd_eq_one]
    decide
  have hle : bakerSchmidtBound (Multiplicative (ZMod 4)) ≤
      (Finset.univ : Finset (Fin (bakerSchmidtBound (Multiplicative (ZMod 4))))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
  exact ⟨hnt, h1, hs, hle,
    exists_nontrivial_subgroup_subset_nonemptySubprodSet _ _ h1 hs hle⟩

/-- General non-identity hypothesis sharpness: in any commutative group $G$, the constant identity
family $i \mapsto 1$ on $I$ never represents all elements of a nontrivial subgroup $H \le G$. -/
theorem not_exists_nontrivial_subgroup_subprod_const_one
    {G : Type*} [CommGroup G] {ι : Type*} (I : Finset ι) :
    ¬ ∃ H : Subgroup G, Nontrivial H ∧
      ∀ h ∈ H, ∃ J ⊆ I, J.Nonempty ∧
        (∀ j ∈ J, Function.const ι (1 : G) j ∈ H) ∧ ∏ j ∈ J, Function.const ι (1 : G) j = h := by
  rintro ⟨H, hHnt, hHrep⟩
  obtain ⟨h, hh1⟩ := exists_ne (1 : H)
  obtain ⟨J, -, -, -, hJprod⟩ := hHrep (h : G) h.property
  simp only [Function.const_apply, Finset.prod_const_one] at hJprod
  exact hh1 (Subtype.ext hJprod.symm)

/-- Sharpness of the non-identity hypothesis `∀ i ∈ I, s i ≠ 1` on `G = Multiplicative (ZMod 2)`:
for every length $n \in \mathbb{N}$ (including $n \ge B_{\mathrm{BS}}(G)$), the constant sequence
`Function.const (Fin n) (1 : Multiplicative (ZMod 2))` fails to represent any nontrivial
subgroup. -/
theorem bakerSchmidt_sharpness_const_one_multiplicative_zmod_two (n : ℕ) :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      ¬ ∃ H : Subgroup (Multiplicative (ZMod 2)), Nontrivial H ∧
        ∀ h ∈ H, ∃ J ⊆ (Finset.univ : Finset (Fin n)),
          J.Nonempty ∧ (∀ j ∈ J, Function.const (Fin n) (1 : Multiplicative (ZMod 2)) j ∈ H) ∧
          ∏ j ∈ J, Function.const (Fin n) (1 : Multiplicative (ZMod 2)) j = h := by
  have : Fact (1 < 2) := ⟨by decide⟩
  exact ⟨inferInstance, not_exists_nontrivial_subgroup_subprod_const_one Finset.univ⟩

/-- **Davenport bound from Baker–Schmidt** (multiplicative form): every finite abelian group $G$
satisfies $D(G) \le B_{\mathrm{BS}}(G) + 1$. -/
theorem davenportConstant_le_bakerSchmidtBound_add_one (G : Type*) [CommGroup G] [Fintype G] :
    davenportConstant G ≤ bakerSchmidtBound G + 1 := by
  rw [davenportConstant_le_iff (Nat.succ_pos _)]
  intro g hg
  have h1 : 1 ≤ (Finset.univ : Finset (Fin (bakerSchmidtBound G + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  have hle : bakerSchmidtBound G ≤ (Finset.univ : Finset (Fin (bakerSchmidtBound G + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨H, -, hH⟩ := exists_nontrivial_subgroup_subset_nonemptySubprodSet Finset.univ g h1
    (fun i _ ↦ hg.ne_one i) hle
  obtain ⟨J, -, hJne, -, hJprod⟩ := hH 1 H.one_mem
  exact CommMonoid.isOneProdFree_iff.mp hg J hJne hJprod

end CommGroup

/-! ### 5. AGP–Matomäki–Wright binomial subproduct counting theorem -/

private lemma choose_sub_antitone {M r : ℕ} (hrM : r ≤ M) {a b : ℕ} (hab : a ≤ b) :
    b ≤ r → (M - b).choose (r - b) ≤ (M - a).choose (r - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => intro _; simp
  | succ k ih =>
    intro hbr
    have hkr : a + k < r := by omega
    have ih' := ih (by omega)
    have hM_eq : M - (a + k) = (M - (a + (k + 1))) + 1 := by omega
    have hr_eq : r - (a + k) = (r - (a + (k + 1))) + 1 := by omega
    refine le_trans ?_ ih'
    rw [hM_eq, hr_eq, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

private lemma choose_sub_mul_pow_le {M r : ℕ} (hrM : r ≤ M) :
    ∀ {k : ℕ}, k ≤ r → (M - k).choose (r - k) * M ^ k ≤ M.choose r * r ^ k := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ j ih =>
    intro hjr
    have hj_lt : j < r := by omega
    have ih' := ih (by omega)
    have hM_eq : M - j = (M - (j + 1)) + 1 := by omega
    have hr_eq : r - j = (r - (j + 1)) + 1 := by omega
    have habs : (M - j) * (M - (j + 1)).choose (r - (j + 1)) =
        (M - j).choose (r - j) * (r - j) := by
      simpa [← hM_eq, ← hr_eq] using
        Nat.add_one_mul_choose_eq (M - (j + 1)) (r - (j + 1))
    have hratio : M * (r - j) ≤ (M - j) * r := by
      zify [hj_lt.le, (hj_lt.le.trans hrM)]
      nlinarith
    have hstep_mul : ((M - (j + 1)).choose (r - (j + 1)) * M) * (r - j) ≤
        ((M - j).choose (r - j) * r) * (r - j) := by
      calc ((M - (j + 1)).choose (r - (j + 1)) * M) * (r - j)
        _ = (M - (j + 1)).choose (r - (j + 1)) * (M * (r - j)) := by ring
        _ ≤ (M - (j + 1)).choose (r - (j + 1)) * ((M - j) * r) := Nat.mul_le_mul_left _ hratio
        _ = ((M - j) * (M - (j + 1)).choose (r - (j + 1))) * r := by ring
        _ = ((M - j).choose (r - j) * (r - j)) * r := by rw [habs]
        _ = ((M - j).choose (r - j) * r) * (r - j) := by ring
    have hstep : (M - (j + 1)).choose (r - (j + 1)) * M ≤ (M - j).choose (r - j) * r :=
      Nat.le_of_mul_le_mul_right hstep_mul (by omega)
    calc (M - (j + 1)).choose (r - (j + 1)) * M ^ (j + 1)
      _ = ((M - (j + 1)).choose (r - (j + 1)) * M) * M ^ j := by ring
      _ ≤ ((M - j).choose (r - j) * r) * M ^ j := Nat.mul_le_mul_right _ hstep
      _ = ((M - j).choose (r - j) * M ^ j) * r := by ring
      _ ≤ (M.choose r * r ^ j) * r := Nat.mul_le_mul_right _ ih'
      _ = M.choose r * r ^ (j + 1) := by ring

namespace CommGroup

/-- Every $r$-element finset $U$ in a finite abelian group $G$ with $D(G) \le r$ contains a
nonempty subset $T \subseteq U$ of size strictly greater than $r - D(G)$ whose product equals
$1$. -/
theorem exists_nonempty_subprod_eq_one_of_davenportConstant_le
    {G : Type*} [CommGroup G] [Finite G] {α : Type*} (U : Finset α) (f : α → G) {r : ℕ}
    (hDr : davenportConstant G ≤ r) (hU : U.card = r) :
    ∃ T ⊆ U, T.Nonempty ∧ r - davenportConstant G < T.card ∧ ∏ x ∈ T, f x = 1 := by
  classical
  let calZ := U.powerset.filter fun T ↦ ∏ x ∈ T, f x = 1
  have h0_mem : ∅ ∈ calZ := by simp [calZ]
  obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image calZ Finset.card ⟨∅, h0_mem⟩
  rcases Finset.mem_filter.mp hTmem with ⟨hTpow, hTprod⟩
  have hTU : T ⊆ U := Finset.mem_powerset.mp hTpow
  have hsdiff_lt : (U \ T).card < davenportConstant G := by
    by_contra! hge
    let e := (U \ T).equivFin.symm
    let g : Fin (U \ T).card → G := fun i ↦ f (e i).val
    have hnot : ¬ CommMonoid.IsOneProdFree g := not_isOneProdFree_of_davenportConstant_le hge g
    obtain ⟨S, hSne, hSprod⟩ := CommMonoid.not_isOneProdFree_iff.mp hnot
    let emb : Fin (U \ T).card ↪ α :=
      ⟨fun i ↦ (e i).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
    let W := S.map emb
    have hW_sub : W ⊆ U \ T := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (e i).property
    have hdisj : Disjoint T W := Finset.disjoint_sdiff.mono_right hW_sub
    have hW_prod : ∏ x ∈ W, f x = 1 := by
      rw [Finset.prod_map]
      exact hSprod
    have hTW_mem : T ∪ W ∈ calZ := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset hTU (hW_sub.trans Finset.sdiff_subset),
        by rw [Finset.prod_union hdisj, hTprod, hW_prod, mul_one]⟩
    have hW_pos : 0 < W.card := Finset.card_pos.mpr (Finset.map_nonempty.mpr hSne)
    have hle := hTmax (T ∪ W) hTW_mem
    rw [Finset.card_union_of_disjoint hdisj] at hle
    omega
  have hD_pos : 1 ≤ davenportConstant G := one_le_davenportConstant G
  have hcard_add : (U \ T).card + T.card = r :=
    (Finset.card_sdiff_add_card_eq_card hTU).trans hU
  have hT_gt : r - davenportConstant G < T.card := by omega
  exact ⟨T, hTU, Finset.card_pos.mp (by omega), hT_gt, hTprod⟩

/-- **AGP–Matomäki–Wright Binomial Subproduct Counting Theorem** (identity-product form): in a
finite abelian group $G$, if $D(G) \le r \le |P'|$, then the number of nonempty subsets
$T \subseteq P'$ of size $|T| \le r$ with $\prod_{x \in T} f(x) = 1$ is at least
$(|P'| / r)^{r - D(G)}$. -/
theorem pow_le_card_nonempty_subprod_eq_one
    {G : Type*} [CommGroup G] [Finite G] [DecidableEq G] {α : Type*} (P' : Finset α)
    (f : α → G) {r : ℕ} (hDr : davenportConstant G ≤ r) (hrP' : r ≤ P'.card) :
    ((P'.card : ℝ) / r) ^ (r - davenportConstant G) ≤
      ((P'.powerset.filter fun T ↦ T.Nonempty ∧ T.card ≤ r ∧ ∏ x ∈ T, f x = 1).card : ℝ) := by
  classical
  set M := P'.card
  set D := davenportConstant G
  set k := r - D
  have hD_pos : 1 ≤ D := one_le_davenportConstant G
  have hr_pos : 1 ≤ r := hD_pos.trans hDr
  have hkr : k ≤ r := Nat.sub_le r D
  let calT := P'.powerset.filter fun T ↦ T.Nonempty ∧ T.card ≤ r ∧ ∏ x ∈ T, f x = 1
  let calT' := P'.powerset.filter fun T ↦ k < T.card ∧ T.card ≤ r ∧ ∏ x ∈ T, f x = 1
  have hsub : calT' ⊆ calT := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hkT, hTr, hT1⟩
    exact Finset.mem_filter.mpr ⟨hTpow, Finset.card_pos.mp (by omega), hTr, hT1⟩
  let calU := P'.powersetCard r
  have hcover : calU ⊆ calT'.biUnion (fun T ↦ calU.filter fun U ↦ T ⊆ U) := by
    intro U hU
    rcases Finset.mem_powersetCard.mp hU with ⟨hUP', hUcard⟩
    obtain ⟨T, hTU, -, hkT, hT1⟩ :=
      exists_nonempty_subprod_eq_one_of_davenportConstant_le U f hDr hUcard
    refine Finset.mem_biUnion.mpr ⟨T, ?_, Finset.mem_filter.mpr ⟨hU, hTU⟩⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hTU.trans hUP', hkT, (Finset.card_le_card hTU).trans_eq hUcard, hT1⟩
  have hcount : M.choose r ≤ calT.card * (M - k).choose (r - k) := by
    calc M.choose r
      _ = calU.card := (Finset.card_powersetCard r P').symm
      _ ≤ (calT'.biUnion fun T ↦ calU.filter fun U ↦ T ⊆ U).card := Finset.card_le_card hcover
      _ ≤ ∑ T ∈ calT', (calU.filter fun U ↦ T ⊆ U).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ calT', (M - k).choose (r - k) := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        rcases Finset.mem_filter.mp hT with ⟨hTpow, hkT, hTr, -⟩
        rw [Finset.card_filter_powersetCard_subset T P' r (Finset.mem_powerset.mp hTpow) hTr]
        exact choose_sub_antitone hrP' hkT.le hTr
      _ = calT'.card * (M - k).choose (r - k) := by simp
      _ ≤ calT.card * (M - k).choose (r - k) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
  have hchoose_pos : 0 < (M - k).choose (r - k) := Nat.choose_pos (by omega)
  have hnat_pow : M ^ k ≤ calT.card * r ^ k := by
    have h1 := choose_sub_mul_pow_le hrP' hkr
    have h2 : (M - k).choose (r - k) * M ^ k ≤ (calT.card * r ^ k) * (M - k).choose (r - k) := by
      calc (M - k).choose (r - k) * M ^ k
        _ ≤ M.choose r * r ^ k := h1
        _ ≤ (calT.card * (M - k).choose (r - k)) * r ^ k := Nat.mul_le_mul_right _ hcount
        _ = (calT.card * r ^ k) * (M - k).choose (r - k) := by ring
    rw [mul_comm _ ((M - k).choose (r - k))] at h2
    exact Nat.le_of_mul_le_mul_left h2 hchoose_pos
  have hr_real_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
  rw [div_pow, div_le_iff₀ hr_real_pos]
  exact_mod_cast hnat_pow

/-- **AGP–Matomäki–Wright Binomial Subproduct Counting Theorem** (coset / base-subset form): if a
nonempty base subset $S_0 \subseteq P$ satisfies $\prod_{x \in S_0} f(x) = g$, and
$D(G) \le r \le |P| - |S_0|$, then at least $((|P| - |S_0|) / r)^{r - D(G)}$ subsets
$S \subseteq P$ satisfy $2 \le |S| \le |S_0| + r$ and $\prod_{x \in S} f(x) = g$. -/
theorem rpow_le_card_subprod_eq_of_subset
    {G : Type*} [CommGroup G] [Finite G] [DecidableEq G] {α : Type*} {P S₀ : Finset α}
    (f : α → G) {g : G} {r : ℕ} (hS₀P : S₀ ⊆ P) (hS₀ne : S₀.Nonempty) (hg : ∏ x ∈ S₀, f x = g)
    (hDr : davenportConstant G ≤ r) (hr : r ≤ P.card - S₀.card) :
    (((P.card - S₀.card : ℕ) : ℝ) / r) ^ (r - davenportConstant G) ≤
      ((P.powerset.filter fun S ↦ 2 ≤ S.card ∧ S.card ≤ S₀.card + r ∧ ∏ x ∈ S, f x = g).card :
        ℝ) := by
  classical
  let P' := P \ S₀
  have hP'_card : P'.card = P.card - S₀.card := Finset.card_sdiff_of_subset hS₀P
  have hbase := pow_le_card_nonempty_subprod_eq_one P' f hDr (hP'_card.symm ▸ hr)
  rw [hP'_card] at hbase
  refine hbase.trans ?_
  have hinj :
      ((P'.powerset.filter fun T ↦ T.Nonempty ∧ T.card ≤ r ∧ ∏ x ∈ T, f x = 1).card) ≤
        (P.powerset.filter fun S ↦ 2 ≤ S.card ∧ S.card ≤ S₀.card + r ∧ ∏ x ∈ S, f x = g).card := by
    refine Finset.card_le_card_of_injOn (fun T ↦ S₀ ∪ T) ?_ ?_
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT ⊢
      rcases hT with ⟨hTP', hTne, hTr, hT1⟩
      have hdisj : Disjoint S₀ T := Finset.disjoint_sdiff.mono_right hTP'
      have hS₀_pos : 1 ≤ S₀.card := Finset.card_pos.mpr hS₀ne
      have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr hTne
      refine ⟨Finset.union_subset hS₀P (hTP'.trans Finset.sdiff_subset), ?_, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj]
        omega
      · rw [Finset.card_union_of_disjoint hdisj]
        omega
      · rw [Finset.prod_union hdisj, hg, hT1, mul_one]
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have hTP₁ : T₁ ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₁).1
      have hTP₂ : T₂ ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₂).1
      have hd₁ : Disjoint S₀ T₁ := Finset.disjoint_sdiff.mono_right hTP₁
      have hd₂ : Disjoint S₀ T₂ := Finset.disjoint_sdiff.mono_right hTP₂
      rw [← Finset.union_sdiff_cancel_left hd₁, heq, Finset.union_sdiff_cancel_left hd₂]
  exact_mod_cast hinj

end CommGroup

namespace AddCommGroup

private lemma davenportConstant_multiplicative_eq (G : Type*) [AddCommGroup G] [Finite G] :
    CommGroup.davenportConstant (Multiplicative G) = davenportConstant G := by
  refine le_antisymm ?_ ?_
  · rw [CommGroup.davenportConstant_le_iff (davenportConstant_pos G)]
    intro g hg
    exact not_isZeroSumFree_of_davenportConstant_le le_rfl (fun i ↦ Multiplicative.toAdd (g i))
      (CommMonoid.isOneProdFree_ofAdd_comp_iff.mp hg)
  · rw [davenportConstant_le_iff (CommGroup.davenportConstant_pos (Multiplicative G))]
    intro g hg
    exact CommGroup.not_isOneProdFree_of_davenportConstant_le le_rfl
      (fun i ↦ Multiplicative.ofAdd (g i)) (CommMonoid.isOneProdFree_ofAdd_comp_iff.mpr hg)

/-- Additive form of `CommGroup.exists_nonempty_subprod_eq_one_of_davenportConstant_le`: every
$r$-element finset $U$ with $D(G) \le r$ contains a nonempty subset $T \subseteq U$ of size
strictly greater than $r - D(G)$ whose sum equals $0$. -/
theorem exists_nonempty_subsum_eq_zero_of_davenportConstant_le
    {G : Type*} [AddCommGroup G] [Finite G] {α : Type*} (U : Finset α) (f : α → G) {r : ℕ}
    (hDr : davenportConstant G ≤ r) (hU : U.card = r) :
    ∃ T ⊆ U, T.Nonempty ∧ r - davenportConstant G < T.card ∧ ∑ x ∈ T, f x = 0 := by
  have hDr' : CommGroup.davenportConstant (Multiplicative G) ≤ r :=
    (davenportConstant_multiplicative_eq G).trans_le hDr
  obtain ⟨T, hTU, hTne, hTcard, hTprod⟩ :=
    CommGroup.exists_nonempty_subprod_eq_one_of_davenportConstant_le U
      (fun x ↦ Multiplicative.ofAdd (f x)) hDr' hU
  rw [davenportConstant_multiplicative_eq G] at hTcard
  exact ⟨T, hTU, hTne, hTcard, Multiplicative.ofAdd.injective ((ofAdd_sum T f).symm.trans hTprod)⟩

/-- Additive form of `CommGroup.pow_le_card_nonempty_subprod_eq_one`: if $D(G) \le r \le |P'|$,
then at least $(|P'| / r)^{r - D(G)}$ nonempty subsets $T \subseteq P'$ of size $|T| \le r$ have
$\sum_{x \in T} f(x) = 0$. -/
theorem pow_le_card_nonempty_subsum_eq_zero
    {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G] {α : Type*} (P' : Finset α)
    (f : α → G) {r : ℕ} (hDr : davenportConstant G ≤ r) (hrP' : r ≤ P'.card) :
    ((P'.card : ℝ) / r) ^ (r - davenportConstant G) ≤
      ((P'.powerset.filter fun T ↦ T.Nonempty ∧ T.card ≤ r ∧ ∑ x ∈ T, f x = 0).card : ℝ) := by
  have hDr' : CommGroup.davenportConstant (Multiplicative G) ≤ r :=
    (davenportConstant_multiplicative_eq G).trans_le hDr
  have h := CommGroup.pow_le_card_nonempty_subprod_eq_one P'
    (fun x ↦ Multiplicative.ofAdd (f x)) hDr' hrP'
  rw [davenportConstant_multiplicative_eq G] at h
  have hfilt : (P'.powerset.filter fun T ↦
      T.Nonempty ∧ T.card ≤ r ∧ ∏ x ∈ T, Multiplicative.ofAdd (f x) = 1) =
        P'.powerset.filter fun T ↦ T.Nonempty ∧ T.card ≤ r ∧ ∑ x ∈ T, f x = 0 := by
    refine Finset.filter_congr fun T _ ↦ ?_
    rw [← ofAdd_sum, ofAdd_eq_one]
  rwa [hfilt] at h

/-- Additive form of `CommGroup.rpow_le_card_subprod_eq_of_subset`: if a nonempty base subset
$S_0 \subseteq P$ satisfies $\sum_{x \in S_0} f(x) = g$ and $D(G) \le r \le |P| - |S_0|$, then at
least $((|P| - |S_0|) / r)^{r - D(G)}$ subsets $S \subseteq P$ satisfy
$2 \le |S| \le |S_0| + r$ and $\sum_{x \in S} f(x) = g$. -/
theorem rpow_le_card_subsum_eq_of_subset
    {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G] {α : Type*} {P S₀ : Finset α}
    (f : α → G) {g : G} {r : ℕ} (hS₀P : S₀ ⊆ P) (hS₀ne : S₀.Nonempty) (hg : ∑ x ∈ S₀, f x = g)
    (hDr : davenportConstant G ≤ r) (hr : r ≤ P.card - S₀.card) :
    (((P.card - S₀.card : ℕ) : ℝ) / r) ^ (r - davenportConstant G) ≤
      ((P.powerset.filter fun S ↦ 2 ≤ S.card ∧ S.card ≤ S₀.card + r ∧ ∑ x ∈ S, f x = g).card :
        ℝ) := by
  have hDr' : CommGroup.davenportConstant (Multiplicative G) ≤ r :=
    (davenportConstant_multiplicative_eq G).trans_le hDr
  have hg' : ∏ x ∈ S₀, Multiplicative.ofAdd (f x) = Multiplicative.ofAdd g := by
    rw [← ofAdd_sum, hg]
  have h := CommGroup.rpow_le_card_subprod_eq_of_subset
    (fun x ↦ Multiplicative.ofAdd (f x)) hS₀P hS₀ne hg' hDr' hr
  rw [davenportConstant_multiplicative_eq G] at h
  have hfilt : (P.powerset.filter fun S ↦
      2 ≤ S.card ∧ S.card ≤ S₀.card + r ∧
        ∏ x ∈ S, Multiplicative.ofAdd (f x) = Multiplicative.ofAdd g) =
        P.powerset.filter fun S ↦ 2 ≤ S.card ∧ S.card ≤ S₀.card + r ∧ ∑ x ∈ S, f x = g := by
    refine Finset.filter_congr fun S _ ↦ ?_
    rw [← ofAdd_sum, EmbeddingLike.apply_eq_iff_eq]
  rwa [hfilt] at h

end AddCommGroup

end

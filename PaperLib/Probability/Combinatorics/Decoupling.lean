module

public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance

/-!
# Costello–Tao–Vu Decoupling Inequality and Multilinear Alternating-Sum Cancellation

This module develops combinatorial multilinear decoupling identities and the Costello–Tao–Vu
$2^r$ probabilistic decoupling inequality:

1. **Decoupled tuples and multilinear alternating-sum factorization**:
   `ProbabilityTheory.decoupledTuple` swaps coordinates outside a subset $\alpha \subseteq
   \mathrm{Fin}\;r$ from $Y$ to $Y'$. Over any commutative ring $R$, for pairwise disjoint blocks
   $(B_i)_{i < r}$ covering $S$, alternating signs over $\alpha \subseteq \mathrm{Fin}\;r$ cancel
   all $r$-subsets missing at least one block and factor over single-block sums:
   `ProbabilityTheory.alternatingSum_powersetCard_prod_eq`.
2. **Norm bounds and pigeonhole block selection**:
   triangle-inequality bounds `ProbabilityTheory.norm_prod_sum_sub_le_of_forall_norm_le` and
   `ProbabilityTheory.norm_prod_sum_sub_le_two_pow` for multiplicative norms, together with the
   pigeonhole consequence `ProbabilityTheory.exists_block_card_ge_and_norm_sum_sub_le`.
3. **Costello–Tao–Vu $2^r$ decoupling inequality**:
   one-coordinate product Cauchy–Schwarz decoupling (`ProbabilityTheory.ctv_decoupling_single`),
   product-space independence lifting (`ProbabilityTheory.iIndepFun.prod_bool`,
   `ProbabilityTheory.iIndepFun.prod_sumElim_copy`), and the full $r$-coordinate dependent,
   non-dependent, `Sum.elim`, and product-copy inequalities
   (`ProbabilityTheory.ctv_decoupling_le`, `ProbabilityTheory.ctv_decoupling_rpow_le`,
   `ProbabilityTheory.ctv_decoupling_fun_le`, `ProbabilityTheory.ctv_decoupling_fun_rpow_le`,
   `ProbabilityTheory.ctv_decoupling_sumElim_le`,
   `ProbabilityTheory.ctv_decoupling_sumElim_rpow_le`, `ProbabilityTheory.ctv_decoupling_prod_le`,
   `ProbabilityTheory.ctv_decoupling_prod_rpow_le`).
4. **Concrete witnesses**:
   a positive witness on `(Bool × Fin 2) → Bool` (`ProbabilityTheory.ctv_decoupling_witness_fin2`)
   and a sharpness counterexample on `Fin 2 → Bool` showing that mutual coordinate independence
   cannot be weakened to independence of the full copy vectors $Y$ and $Y'$
   (`ProbabilityTheory.not_ctv_decoupling_without_indep`).

## Main declarations

- `ProbabilityTheory.decoupledTuple`, `ProbabilityTheory.decoupledTuple_def`,
  `ProbabilityTheory.decoupledTuple_apply_of_mem`,
  `ProbabilityTheory.decoupledTuple_apply_of_notMem`, `ProbabilityTheory.decoupledTuple_univ`,
  `ProbabilityTheory.decoupledTuple_empty`, `ProbabilityTheory.measurable_decoupledTuple`:
  coordinatewise decoupling operator and its evaluation/measurability API.
- `ProbabilityTheory.alternatingSum_powersetCard_prod_eq`: multilinear alternating-sum
  factorization over disjoint blocks.
- `ProbabilityTheory.norm_prod_sum_sub_le_of_forall_norm_le`,
  `ProbabilityTheory.norm_prod_sum_sub_le_two_pow`,
  `ProbabilityTheory.exists_block_card_ge_and_norm_sum_sub_le`: norm product bounds and pigeonhole
  block selection.
- `ProbabilityTheory.iIndepFun.prod_bool`, `ProbabilityTheory.iIndepFun.prod_sumElim_copy`,
  `ProbabilityTheory.ctv_decoupling_single`, `ProbabilityTheory.ctv_decoupling_le`,
  `ProbabilityTheory.ctv_decoupling_rpow_le`, `ProbabilityTheory.ctv_decoupling_fun_le`,
  `ProbabilityTheory.ctv_decoupling_fun_rpow_le`, `ProbabilityTheory.ctv_decoupling_sumElim_le`,
  `ProbabilityTheory.ctv_decoupling_sumElim_rpow_le`, `ProbabilityTheory.ctv_decoupling_prod_le`,
  `ProbabilityTheory.ctv_decoupling_prod_rpow_le`: one-coordinate and $r$-coordinate
  Costello–Tao–Vu decoupling inequalities.
- `ProbabilityTheory.ctv_decoupling_witness_fin2`,
  `ProbabilityTheory.not_ctv_decoupling_without_indep`: concrete positive and sharpness witnesses.

## References

* Marcus Michelen, Xuan-Truong Vu, *Almost sure behavior of the zeros of iterated derivatives of
  random polynomials*, arXiv:2307.06788 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped BigOperators ENNReal Finset

section DecoupledTuple

/-- Given two families `Y, Y' : ∀ i : Fin r, β i` and a subset `α : Finset (Fin r)`,
`decoupledTuple Y Y' α` selects `Y i` on coordinates `i ∈ α` and `Y' i` on coordinates
`i ∉ α`. -/
def decoupledTuple {r : ℕ} {β : Fin r → Type*} (Y Y' : ∀ i : Fin r, β i)
    (α : Finset (Fin r)) (i : Fin r) : β i :=
  if i ∈ α then Y i else Y' i

/-- Definitional expansion of `ProbabilityTheory.decoupledTuple`. -/
theorem decoupledTuple_def {r : ℕ} {β : Fin r → Type*} (Y Y' : ∀ i : Fin r, β i)
    (α : Finset (Fin r)) :
    decoupledTuple Y Y' α = fun i ↦ if i ∈ α then Y i else Y' i :=
  rfl

@[simp, grind =]
theorem decoupledTuple_apply_of_mem {r : ℕ} {β : Fin r → Type*} (Y Y' : ∀ i : Fin r, β i)
    {α : Finset (Fin r)} {i : Fin r} (hi : i ∈ α) :
    decoupledTuple Y Y' α i = Y i := by
  simp [decoupledTuple, hi]

@[simp, grind =]
theorem decoupledTuple_apply_of_notMem {r : ℕ} {β : Fin r → Type*} (Y Y' : ∀ i : Fin r, β i)
    {α : Finset (Fin r)} {i : Fin r} (hi : i ∉ α) :
    decoupledTuple Y Y' α i = Y' i := by
  simp [decoupledTuple, hi]

@[simp]
theorem decoupledTuple_univ {r : ℕ} {β : Fin r → Type*} (Y Y' : ∀ i : Fin r, β i) :
    decoupledTuple Y Y' Finset.univ = Y := by
  ext i
  simp

@[simp]
theorem decoupledTuple_empty {r : ℕ} {β : Fin r → Type*} (Y Y' : ∀ i : Fin r, β i) :
    decoupledTuple Y Y' ∅ = Y' := by
  ext i
  simp

/-- Measurability of `decoupledTuple` in the ambient sample point `ω`. -/
@[fun_prop]
theorem measurable_decoupledTuple {r : ℕ} {β : Fin r → Type*} [∀ i, MeasurableSpace (β i)]
    {Ω : Type*} [MeasurableSpace Ω] {Y Y' : ∀ i : Fin r, Ω → β i}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i)) (α : Finset (Fin r)) :
    Measurable (fun ω ↦ decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases hi : i ∈ α
  · simpa [hi] using hY i
  · simpa [hi] using hY' i

end DecoupledTuple

section AlternatingMultilinear

private lemma alternatingSum_prod_eq_zero_of_disjoint {ι R : Type*} [DecidableEq ι] [CommRing R]
    {r : ℕ} (B : Fin r → Finset ι) {t : Finset ι} {i₀ : Fin r} (hdisj : Disjoint t (B i₀))
    (f g : ι → R) :
    ∑ α : Finset (Fin r),
      (-1 : R) ^ α.card * ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j) = 0 := by
  let A₀ := Finset.univ.filter (fun α : Finset (Fin r) ↦ i₀ ∉ α)
  let A₁ := Finset.univ.filter (fun α : Finset (Fin r) ↦ i₀ ∈ α)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : Finset (Fin r) ↦ i₀ ∈ α)]
  change (∑ α ∈ A₁, _) + (∑ α ∈ A₀, _) = 0
  have hbij : ∑ α ∈ A₁, (-1 : R) ^ α.card * ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j) =
      ∑ α ∈ A₀, -((-1 : R) ^ α.card * ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j)) := by
    refine (Finset.sum_bij (fun α _ ↦ insert i₀ α) ?_ ?_ ?_ ?_).symm
    · intro α _
      simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        true_or]
    · intro α₁ hα₁ α₂ hα₂ heq
      have hi₁ : i₀ ∉ α₁ := (Finset.mem_filter.mp hα₁).2
      have hi₂ : i₀ ∉ α₂ := (Finset.mem_filter.mp hα₂).2
      have h1 := congrArg (fun s ↦ Finset.erase s i₀) heq
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using h1
    · intro β hβ
      have hiβ : i₀ ∈ β := (Finset.mem_filter.mp hβ).2
      refine ⟨Finset.erase β i₀, ?_, Finset.insert_erase hiβ⟩
      simp [A₀]
    · intro α hα
      have hiα : i₀ ∉ α := (Finset.mem_filter.mp hα).2
      have hprod : ∏ j ∈ t, (if ∃ i ∈ insert i₀ α, j ∈ B i then f j else g j) =
          ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j) := by
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjB : j ∉ B i₀ := Finset.disjoint_left.mp hdisj hj
        simp [Finset.mem_insert, hjB]
      rw [Finset.card_insert_of_notMem hiα, pow_succ', neg_one_mul, neg_mul, hprod]
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

private lemma card_inter_eq_one_of_forall_nonempty {ι : Type*} [DecidableEq ι] {r : ℕ}
    {B : Fin r → Finset ι} (hB : (Set.univ : Set (Fin r)).PairwiseDisjoint B)
    {S t : Finset ι} (ht_sub : t ⊆ S) (ht_card : t.card = r)
    (hS : (S : Set ι) ⊆ ⋃ i : Fin r, (B i : Set ι))
    (hne : ∀ i : Fin r, (t ∩ B i).Nonempty) (i : Fin r) :
    (t ∩ B i).card = 1 := by
  have hunion : t = Finset.univ.biUnion (fun k : Fin r ↦ t ∩ B k) := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and]
    refine ⟨fun hj ↦ ?_, fun ⟨_, hj, _⟩ ↦ hj⟩
    have hjU : j ∈ ⋃ k : Fin r, (B k : Set ι) := hS (ht_sub hj)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hjU
    exact ⟨k, hj, hk⟩
  have hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint (fun k ↦ t ∩ B k) := by
    intro k₁ _ k₂ _ hk
    exact (hB (Set.mem_univ k₁) (Set.mem_univ k₂) hk).mono Finset.inter_subset_right
      Finset.inter_subset_right
  have hsum : ∑ k : Fin r, (t ∩ B k).card = ∑ _ : Fin r, 1 := by
    rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hk ↦ hdisj (Set.mem_univ k₁) (Set.mem_univ k₂) hk),
      ← hunion, ht_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin r)), 1 ≤ (t ∩ B k).card :=
    fun k _ ↦ (hne k).card_pos
  exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm i (Finset.mem_univ i)).symm

/-- **Multilinear alternating-sum factorization**: for pairwise disjoint finite blocks
$(B_i)_{i < r}$ covering $S$, summing $(-1)^{|\alpha|} \sum_{t \in \binom{S}{r}} \prod_{j \in t}
h_\alpha(j)$ over $\alpha \subseteq \mathrm{Fin}\;r$ (where $h_\alpha(j) = f(j)$ when
$j \in \bigcup_{i \in \alpha} B_i$ and $g(j)$ otherwise) cancels every $r$-subset $t$ missing at
least one block and factors as $\prod_{i < r} \sum_{j \in S \cap B_i} (g(j) - f(j))$. -/
theorem alternatingSum_powersetCard_prod_eq {ι R : Type*} [DecidableEq ι] [CommRing R]
    {r : ℕ} (B : Fin r → Finset ι) (hB : (Set.univ : Set (Fin r)).PairwiseDisjoint B)
    {S : Finset ι} (hS : (S : Set ι) ⊆ ⋃ i : Fin r, (B i : Set ι)) (f g : ι → R) :
    ∑ α : Finset (Fin r), (-1 : R) ^ α.card *
      ∑ t ∈ S.powersetCard r, ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j) =
    ∏ i : Fin r, ∑ j ∈ S ∩ B i, (g j - f j) := by
  classical
  have hswap :
      (∑ α : Finset (Fin r), (-1 : R) ^ α.card *
        ∑ t ∈ S.powersetCard r, ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j)) =
      ∑ t ∈ S.powersetCard r, ∑ α : Finset (Fin r),
        (-1 : R) ^ α.card * ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  let good : Finset (Finset ι) :=
    (S.powersetCard r).filter (fun t ↦ ∀ i : Fin r, (t ∩ B i).Nonempty)
  have hsplit := Finset.sum_filter_add_sum_filter_not (S.powersetCard r)
    (fun t ↦ ∀ i : Fin r, (t ∩ B i).Nonempty)
    (fun t ↦ ∑ α : Finset (Fin r),
      (-1 : R) ^ α.card * ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j))
  have hbad :
      ∑ t ∈ (S.powersetCard r).filter (fun t ↦ ¬ ∀ i : Fin r, (t ∩ B i).Nonempty),
        ∑ α : Finset (Fin r),
          (-1 : R) ^ α.card * ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hnot : ¬ ∀ i : Fin r, (t ∩ B i).Nonempty := (Finset.mem_filter.mp ht).2
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hdisj : Disjoint t (B i₀) := Finset.disjoint_iff_inter_eq_empty.mpr hi₀
    exact alternatingSum_prod_eq_zero_of_disjoint B hdisj f g
  rw [← hsplit, hbad, add_zero]
  rw [Finset.prod_univ_sum (fun i : Fin r ↦ S ∩ B i) (fun _ j ↦ g j - f j)]
  refine (Finset.sum_bij (fun b _ ↦ Finset.univ.image b) ?_ ?_ ?_ ?_).symm
  · intro b hb
    have hb_mem : ∀ i : Fin r, b i ∈ S ∩ B i := Fintype.mem_piFinset.mp hb
    have hb_inj : Function.Injective b := by
      intro i₁ i₂ heq
      by_contra hne
      have hdisj := hB (Set.mem_univ i₁) (Set.mem_univ i₂) hne
      have hi₁ : b i₁ ∈ B i₁ := (Finset.mem_inter.mp (hb_mem i₁)).2
      have hi₂ : b i₁ ∈ B i₂ := heq ▸ (Finset.mem_inter.mp (hb_mem i₂)).2
      exact Finset.disjoint_left.mp hdisj hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.image_subset_iff,
      Finset.mem_univ, forall_const]
    refine ⟨⟨fun i ↦ (Finset.mem_inter.mp (hb_mem i)).1, ?_⟩, fun i ↦ ?_⟩
    · rw [Finset.card_image_of_injective Finset.univ hb_inj, Finset.card_univ, Fintype.card_fin]
    · exact ⟨b i, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem b (Finset.mem_univ i),
        (Finset.mem_inter.mp (hb_mem i)).2⟩⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    have hb₁_mem := Fintype.mem_piFinset.mp hb₁
    have hb₂_mem := Fintype.mem_piFinset.mp hb₂
    ext i
    have hmem : b₁ i ∈ Finset.univ.image b₂ := heq ▸ Finset.mem_image_of_mem b₁ (Finset.mem_univ i)
    obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hmem
    have hi'eq : i' = i := by
      by_contra hne
      have hdisj := hB (Set.mem_univ i') (Set.mem_univ i) hne
      have h1 : b₂ i' ∈ B i' := (Finset.mem_inter.mp (hb₂_mem i')).2
      have h2 : b₂ i' ∈ B i := hi'.symm ▸ (Finset.mem_inter.mp (hb₁_mem i)).2
      exact Finset.disjoint_left.mp hdisj h1 h2
    exact (hi'eq ▸ hi').symm
  · intro t ht
    obtain ⟨ht_mem, hne⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht_sub, ht_card⟩ := Finset.mem_powersetCard.mp ht_mem
    have hcard1 : ∀ i : Fin r, (t ∩ B i).card = 1 :=
      card_inter_eq_one_of_forall_nonempty hB ht_sub ht_card hS hne
    choose b hb using fun i ↦ Finset.card_eq_one.mp (hcard1 i)
    have hb_mem : b ∈ Fintype.piFinset (fun i : Fin r ↦ S ∩ B i) := by
      rw [Fintype.mem_piFinset]
      intro i
      have hi : b i ∈ t ∩ B i := by rw [hb i]; exact Finset.mem_singleton_self _
      exact Finset.mem_inter.mpr ⟨ht_sub (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩
    refine ⟨b, hb_mem, ?_⟩
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : b i ∈ t ∩ B i := by rw [hb i]; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp hi).1
    · intro hj
      have hjU : j ∈ ⋃ i : Fin r, (B i : Set ι) := hS (ht_sub hj)
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hjU
      have hj_inter : j ∈ t ∩ B i := Finset.mem_inter.mpr ⟨hj, hi⟩
      rw [hb i, Finset.mem_singleton] at hj_inter
      exact ⟨i, hj_inter.symm⟩
  · intro b hb
    have hb_mem : ∀ i : Fin r, b i ∈ S ∩ B i := Fintype.mem_piFinset.mp hb
    have hb_inj : Function.Injective b := by
      intro i₁ i₂ heq
      by_contra hne
      have hdisj := hB (Set.mem_univ i₁) (Set.mem_univ i₂) hne
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_inter.mp (hb_mem i₁)).2 (heq ▸ (Finset.mem_inter.mp (hb_mem i₂)).2)
    rw [Finset.prod_sub (fun i ↦ g (b i)) (fun i ↦ f (b i)) Finset.univ, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_assoc]
    congr 1
    rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hb_inj h)]
    have hterm :
        (∏ i : Fin r, (if ∃ i' ∈ α, b i ∈ B i' then f (b i) else g (b i))) =
        ∏ i : Fin r, (if i ∈ α then f (b i) else g (b i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hiff : (∃ i' ∈ α, b i ∈ B i') ↔ i ∈ α := by
        refine ⟨?_, fun hi ↦ ⟨i, hi, (Finset.mem_inter.mp (hb_mem i)).2⟩⟩
        rintro ⟨i', hi', hbi'⟩
        by_cases heq : i' = i
        · exact heq ▸ hi'
        · exfalso
          exact Finset.disjoint_left.mp (hB (Set.mem_univ i') (Set.mem_univ i) heq)
            hbi' (Finset.mem_inter.mp (hb_mem i)).2
      simp [hiff]
    have hite :
        (∏ i : Fin r, if i ∈ α then f (b i) else g (b i)) =
        (∏ i ∈ Finset.univ \ α, g (b i)) * ∏ i ∈ α, f (b i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ α)]
      have hf1 : (Finset.univ.filter (· ∈ α)) = α := by ext i; simp
      have hf2 : (Finset.univ.filter (· ∉ α)) = Finset.univ \ α := by ext i; simp
      rw [hf1, hf2, mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun i hi ↦ by
          have hni : i ∉ α := (Finset.mem_sdiff.mp hi).2
          simp [hni]
      · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    rw [hterm, hite]

/-- Norm bound for block-product sums deduced from `alternatingSum_powersetCard_prod_eq` and
the triangle inequality. -/
theorem norm_prod_sum_sub_le_of_forall_norm_le {ι R : Type*} [DecidableEq ι]
    [NormedCommRing R] [NormMulClass R] [NormOneClass R]
    {r : ℕ} (B : Fin r → Finset ι) (hB : (Set.univ : Set (Fin r)).PairwiseDisjoint B)
    {S : Finset ι} (hS : (S : Set ι) ⊆ ⋃ i : Fin r, (B i : Set ι)) (f g : ι → R) {M : ℝ}
    (hM : ∀ α : Finset (Fin r),
      ‖∑ t ∈ S.powersetCard r, ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j)‖ ≤ M) :
    ∏ i : Fin r, ‖∑ j ∈ S ∩ B i, (g j - f j)‖ ≤ (2 : ℝ) ^ r * M := by
  classical
  calc ∏ i : Fin r, ‖∑ j ∈ S ∩ B i, (g j - f j)‖
      = ‖∏ i : Fin r, ∑ j ∈ S ∩ B i, (g j - f j)‖ := (norm_prod _ _).symm
    _ = ‖∑ α : Finset (Fin r), (-1 : R) ^ α.card *
          ∑ t ∈ S.powersetCard r, ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j)‖ := by
        rw [alternatingSum_powersetCard_prod_eq B hB hS f g]
    _ ≤ ∑ α : Finset (Fin r), ‖(-1 : R) ^ α.card *
          ∑ t ∈ S.powersetCard r, ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j)‖ :=
        norm_sum_le _ _
    _ = ∑ α : Finset (Fin r),
          ‖∑ t ∈ S.powersetCard r, ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j)‖ := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ ∑ _ : Finset (Fin r), M := Finset.sum_le_sum fun α _ ↦ hM α
    _ = (2 : ℝ) ^ r * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Unit-bound specialization ($M = 1$) of
`ProbabilityTheory.norm_prod_sum_sub_le_of_forall_norm_le`. -/
theorem norm_prod_sum_sub_le_two_pow {ι R : Type*} [DecidableEq ι]
    [NormedCommRing R] [NormMulClass R] [NormOneClass R]
    {r : ℕ} (B : Fin r → Finset ι) (hB : (Set.univ : Set (Fin r)).PairwiseDisjoint B)
    {S : Finset ι} (hS : (S : Set ι) ⊆ ⋃ i : Fin r, (B i : Set ι)) (f g : ι → R)
    (h1 : ∀ α : Finset (Fin r),
      ‖∑ t ∈ S.powersetCard r, ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f j else g j)‖ ≤ 1) :
    ∏ i : Fin r, ‖∑ j ∈ S ∩ B i, (g j - f j)‖ ≤ (2 : ℝ) ^ r := by
  simpa using norm_prod_sum_sub_le_of_forall_norm_le B hB hS f g h1

/-- Pigeonhole block selection: given $L$ pairs of coefficient vectors $(f_\ell, g_\ell)$ whose
decoupled $r$-subset multilinear forms have norm at most $1$, there exists a block index
$i_0 < r$ and a subset $I \subseteq \mathrm{Fin}\;L$ with $L \le r \cdot |I|$ such that
$\|\sum_{j \in S \cap B_{i_0}} (g_\ell(j) - f_\ell(j))\| \le 2$ for every $\ell \in I$. -/
theorem exists_block_card_ge_and_norm_sum_sub_le {ι R : Type*} [DecidableEq ι]
    [NormedCommRing R] [NormMulClass R] [NormOneClass R]
    {r L : ℕ} [NeZero r] (B : Fin r → Finset ι)
    (hB : (Set.univ : Set (Fin r)).PairwiseDisjoint B)
    {S : Finset ι} (hS : (S : Set ι) ⊆ ⋃ i : Fin r, (B i : Set ι)) (f g : Fin L → ι → R)
    (h1 : ∀ (l : Fin L) (α : Finset (Fin r)),
      ‖∑ t ∈ S.powersetCard r, ∏ j ∈ t, (if ∃ i ∈ α, j ∈ B i then f l j else g l j)‖ ≤ 1) :
    ∃ i₀ : Fin r, ∃ I : Finset (Fin L),
      L ≤ r * I.card ∧ ∀ l ∈ I, ‖∑ j ∈ S ∩ B i₀, (g l j - f l j)‖ ≤ 2 := by
  classical
  let I : Fin r → Finset (Fin L) :=
    fun i ↦ Finset.univ.filter (fun l : Fin L ↦ ‖∑ j ∈ S ∩ B i, (g l j - f l j)‖ ≤ 2)
  have hcover : ∀ l : Fin L, ∃ i : Fin r, l ∈ I i := by
    intro l
    have hprod := norm_prod_sum_sub_le_two_pow B hB hS (f l) (g l) (h1 l)
    by_contra hnot
    push Not at hnot
    have hgt : ∀ i : Fin r, (2 : ℝ) < ‖∑ j ∈ S ∩ B i, (g l j - f l j)‖ := by
      intro i
      have hli := hnot i
      simpa [I] using hli
    have hprod_gt : (2 : ℝ) ^ r < ∏ i : Fin r, ‖∑ j ∈ S ∩ B i, (g l j - f l j)‖ := by
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_lt_prod_of_nonempty₀ (fun _ _ ↦ (by positivity : (0 : ℝ) < 2))
          (fun i _ ↦ hgt i) Finset.univ_nonempty
    exact (not_lt_of_ge hprod) hprod_gt
  have huniv : Finset.univ ⊆ Finset.univ.biUnion I := by
    intro l _
    obtain ⟨i, hi⟩ := hcover l
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hsum_ge : L ≤ ∑ i : Fin r, (I i).card := by
    calc L = (Finset.univ : Finset (Fin L)).card := (Fintype.card_fin L).symm
      _ ≤ (Finset.univ.biUnion I).card := Finset.card_le_card huniv
      _ ≤ ∑ i : Fin r, (I i).card := Finset.card_biUnion_le
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun i ↦ (I i).card) Finset.univ_nonempty
  refine ⟨i₀, I i₀, ?_, fun l hl ↦ (Finset.mem_filter.mp hl).2⟩
  calc L ≤ ∑ i : Fin r, (I i).card := hsum_ge
    _ ≤ ∑ _ : Fin r, (I i₀).card := Finset.sum_le_sum fun i _ ↦ hi₀ i (Finset.mem_univ i)
    _ = r * (I i₀).card := by simp

end AlternatingMultilinear

section CTVDecoupling

/-- Given mutually independent families `Y : ∀ i, Ω → β i` under `P` and `Y' : ∀ i, Ω' → β i`
under `P'`, the combined `Bool × ι`-indexed family assigning `Y` to `false` on the first factor and
`Y'` to `true` on the second factor is mutually independent under `P.prod P'`. -/
theorem iIndepFun.prod_bool {Ω Ω' ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ∀ i : ι, Ω → β i} {Y' : ∀ i : ι, Ω' → β i}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i))
    (hind : ProbabilityTheory.iIndepFun Y P) (hind' : ProbabilityTheory.iIndepFun Y' P') :
    ProbabilityTheory.iIndepFun
      (fun (p : Bool × ι) (q : Ω × Ω') ↦ if p.1 then Y' p.2 q.2 else Y p.2 q.1)
      (P.prod P') := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let Z : ∀ p : Bool × ι, Ω × Ω' → β p.2 := fun p q ↦ if p.1 then Y' p.2 q.2 else Y p.2 q.1
  change (P.prod P') (⋂ p ∈ S, Z p ⁻¹' sets p) = ∏ p ∈ S, (P.prod P') (Z p ⁻¹' sets p)
  let S₀ : Finset ι := (S.filter (fun p ↦ !p.1)).image Prod.snd
  let S₁ : Finset ι := (S.filter (fun p ↦ p.1)).image Prod.snd
  let A : Set Ω := ⋂ i ∈ S₀, Y i ⁻¹' sets (false, i)
  let B : Set Ω' := ⋂ i ∈ S₁, Y' i ⁻¹' sets (true, i)
  have hS₀ : ∀ i, i ∈ S₀ ↔ (false, i) ∈ S := fun i ↦ by
    simp [S₀, Finset.mem_image, Finset.mem_filter]
  have hS₁ : ∀ i, i ∈ S₁ ↔ (true, i) ∈ S := fun i ↦ by
    simp [S₁, Finset.mem_image, Finset.mem_filter]
  have hA : MeasurableSet A :=
    MeasurableSet.biInter S₀.countable_toSet fun i hi ↦
      (hY i) (hsets (false, i) ((hS₀ i).mp hi))
  have hB : MeasurableSet B :=
    MeasurableSet.biInter S₁.countable_toSet fun i hi ↦
      (hY' i) (hsets (true, i) ((hS₁ i).mp hi))
  have hinter : (⋂ p ∈ S, Z p ⁻¹' sets p) = A ×ˢ B := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A, B]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simpa [Z] using h (false, i) ((hS₀ i).mp hi)
      · simpa [Z] using h (true, i) ((hS₁ i).mp hi)
    · rintro ⟨hω, hω'⟩ ⟨b, i⟩ hbi
      cases b
      · simpa [Z] using hω i ((hS₀ i).mpr hbi)
      · simpa [Z] using hω' i ((hS₁ i).mpr hbi)
  have hP_pre : ∀ i ∈ S₀,
      P (Y i ⁻¹' sets (false, i)) = (P.prod P') (Z (false, i) ⁻¹' sets (false, i)) := by
    intro i _
    have hpre : Z (false, i) ⁻¹' sets (false, i) = (Y i ⁻¹' sets (false, i)) ×ˢ Set.univ := by
      ext ⟨ω, ω'⟩; simp [Z]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hP'_pre : ∀ i ∈ S₁,
      P' (Y' i ⁻¹' sets (true, i)) = (P.prod P') (Z (true, i) ⁻¹' sets (true, i)) := by
    intro i _
    have hpre : Z (true, i) ⁻¹' sets (true, i) = Set.univ ×ˢ (Y' i ⁻¹' sets (true, i)) := by
      ext ⟨ω, ω'⟩; simp [Z]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hA_eq : P A = ∏ i ∈ S₀, (P.prod P') (Z (false, i) ⁻¹' sets (false, i)) := by
    rw [show P A = ∏ i ∈ S₀, P (Y i ⁻¹' sets (false, i)) from
      hind.measure_inter_preimage_eq_mul S₀ (sets := fun i ↦ sets (false, i))
        fun i hi ↦ hsets (false, i) ((hS₀ i).mp hi)]
    exact Finset.prod_congr rfl hP_pre
  have hB_eq : P' B = ∏ i ∈ S₁, (P.prod P') (Z (true, i) ⁻¹' sets (true, i)) := by
    rw [show P' B = ∏ i ∈ S₁, P' (Y' i ⁻¹' sets (true, i)) from
      hind'.measure_inter_preimage_eq_mul S₁ (sets := fun i ↦ sets (true, i))
        fun i hi ↦ hsets (true, i) ((hS₁ i).mp hi)]
    exact Finset.prod_congr rfl hP'_pre
  have hsplit := (Finset.prod_filter_mul_prod_filter_not S (fun p : Bool × ι ↦ !p.1)
    (fun p ↦ (P.prod P') (Z p ⁻¹' sets p))).symm
  have hnot : S.filter (fun p : Bool × ι ↦ ¬!p.1) = S.filter (fun p : Bool × ι ↦ p.1) := by
    ext ⟨b, i⟩; cases b <;> simp
  have hprod₀ :
      ∏ i ∈ S₀, (P.prod P') (Z (false, i) ⁻¹' sets (false, i)) =
        ∏ p ∈ S.filter (fun p : Bool × ι ↦ !p.1), (P.prod P') (Z p ⁻¹' sets p) := by
    refine Finset.prod_bij (fun i _ ↦ (false, i)) ?_ ?_ ?_ ?_
    · intro i hi; simp [((hS₀ i).mp hi)]
    · intro i₁ _ i₂ _ h; exact congrArg Prod.snd h
    · rintro ⟨b, i⟩ hb
      have hb' := Finset.mem_filter.mp hb
      cases b
      · exact ⟨i, (hS₀ i).mpr hb'.1, rfl⟩
      · simp at hb'
    · intro _ _; rfl
  have hprod₁ :
      ∏ i ∈ S₁, (P.prod P') (Z (true, i) ⁻¹' sets (true, i)) =
        ∏ p ∈ S.filter (fun p : Bool × ι ↦ p.1), (P.prod P') (Z p ⁻¹' sets p) := by
    refine Finset.prod_bij (fun i _ ↦ (true, i)) ?_ ?_ ?_ ?_
    · intro i hi; simp [((hS₁ i).mp hi)]
    · intro i₁ _ i₂ _ h; exact congrArg Prod.snd h
    · rintro ⟨b, i⟩ hb
      have hb' := Finset.mem_filter.mp hb
      cases b
      · simp at hb'
      · exact ⟨i, (hS₁ i).mpr hb'.1, rfl⟩
    · intro _ _; rfl
  rw [hinter, Measure.prod_prod, hA_eq, hB_eq, hprod₀, hprod₁, ← hnot, ← hsplit]

/-- Given mutually independent families `Y : ι → Ω → γ` under `P` and `Y' : κ → Ω' → γ` under
`P'`, the combined `Sum.elim` family on the product space `(Ω × Ω', P.prod P')` is mutually
independent. -/
theorem iIndepFun.prod_sumElim_copy {Ω Ω' ι κ γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ι → Ω → γ} {Y' : κ → Ω' → γ}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ j, Measurable (Y' j))
    (hind : ProbabilityTheory.iIndepFun Y P) (hind' : ProbabilityTheory.iIndepFun Y' P') :
    ProbabilityTheory.iIndepFun
      (Sum.elim (fun i (q : Ω × Ω') ↦ Y i q.1) (fun j (q : Ω × Ω') ↦ Y' j q.2))
      (P.prod P') := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let W : ι ⊕ κ → Ω × Ω' → γ :=
    Sum.elim (fun i q ↦ Y i q.1) (fun j q ↦ Y' j q.2)
  change (P.prod P') (⋂ x ∈ S, W x ⁻¹' sets x) = ∏ x ∈ S, (P.prod P') (W x ⁻¹' sets x)
  let S₀ : Finset ι := S.biUnion (Sum.elim (fun i ↦ ({i} : Finset ι)) (fun _ ↦ ∅))
  let S₁ : Finset κ := S.biUnion (Sum.elim (fun _ ↦ ∅) (fun j ↦ ({j} : Finset κ)))
  let A : Set Ω := ⋂ i ∈ S₀, Y i ⁻¹' sets (Sum.inl i)
  let B : Set Ω' := ⋂ j ∈ S₁, Y' j ⁻¹' sets (Sum.inr j)
  have hS₀ : ∀ i, i ∈ S₀ ↔ Sum.inl i ∈ S := fun i ↦ by
    simp only [S₀, Finset.mem_biUnion, Sum.exists, Sum.elim_inl, Finset.mem_singleton,
      Sum.elim_inr, Finset.notMem_empty, and_false, exists_false, or_false]
    exact ⟨fun ⟨i', hi', h⟩ ↦ h ▸ hi', fun h ↦ ⟨i, h, rfl⟩⟩
  have hS₁ : ∀ j, j ∈ S₁ ↔ Sum.inr j ∈ S := fun j ↦ by
    simp only [S₁, Finset.mem_biUnion, Sum.exists, Sum.elim_inl, Finset.notMem_empty,
      and_false, exists_false, Sum.elim_inr, Finset.mem_singleton, false_or]
    exact ⟨fun ⟨j', hj', h⟩ ↦ h ▸ hj', fun h ↦ ⟨j, h, rfl⟩⟩
  have hA : MeasurableSet A :=
    MeasurableSet.biInter S₀.countable_toSet fun i hi ↦
      (hY i) (hsets (Sum.inl i) ((hS₀ i).mp hi))
  have hB : MeasurableSet B :=
    MeasurableSet.biInter S₁.countable_toSet fun j hj ↦
      (hY' j) (hsets (Sum.inr j) ((hS₁ j).mp hj))
  have hinter : (⋂ x ∈ S, W x ⁻¹' sets x) = A ×ˢ B := by
    ext ⟨ω, ω'⟩
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A, B]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · simpa [W] using h (Sum.inl i) ((hS₀ i).mp hi)
      · simpa [W] using h (Sum.inr j) ((hS₁ j).mp hj)
    · rintro ⟨hω, hω'⟩ (i | j) hx
      · simpa [W] using hω i ((hS₀ i).mpr hx)
      · simpa [W] using hω' j ((hS₁ j).mpr hx)
  have hP_pre : ∀ i ∈ S₀,
      P (Y i ⁻¹' sets (Sum.inl i)) = (P.prod P') (W (Sum.inl i) ⁻¹' sets (Sum.inl i)) := by
    intro i _
    have hpre : W (Sum.inl i) ⁻¹' sets (Sum.inl i) = (Y i ⁻¹' sets (Sum.inl i)) ×ˢ Set.univ := by
      ext ⟨ω, ω'⟩; simp [W]
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hP'_pre : ∀ j ∈ S₁,
      P' (Y' j ⁻¹' sets (Sum.inr j)) = (P.prod P') (W (Sum.inr j) ⁻¹' sets (Sum.inr j)) := by
    intro j _
    have hpre : W (Sum.inr j) ⁻¹' sets (Sum.inr j) = Set.univ ×ˢ (Y' j ⁻¹' sets (Sum.inr j)) := by
      ext ⟨ω, ω'⟩; simp [W]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have hA_eq : P A = ∏ i ∈ S₀, (P.prod P') (W (Sum.inl i) ⁻¹' sets (Sum.inl i)) := by
    rw [show P A = ∏ i ∈ S₀, P (Y i ⁻¹' sets (Sum.inl i)) from
      hind.measure_inter_preimage_eq_mul S₀ (sets := fun i ↦ sets (Sum.inl i))
        fun i hi ↦ hsets (Sum.inl i) ((hS₀ i).mp hi)]
    exact Finset.prod_congr rfl hP_pre
  have hB_eq : P' B = ∏ j ∈ S₁, (P.prod P') (W (Sum.inr j) ⁻¹' sets (Sum.inr j)) := by
    rw [show P' B = ∏ j ∈ S₁, P' (Y' j ⁻¹' sets (Sum.inr j)) from
      hind'.measure_inter_preimage_eq_mul S₁ (sets := fun j ↦ sets (Sum.inr j))
        fun j hj ↦ hsets (Sum.inr j) ((hS₁ j).mp hj)]
    exact Finset.prod_congr rfl hP'_pre
  have hsplit := (Finset.prod_filter_mul_prod_filter_not S (fun x : ι ⊕ κ ↦ Sum.isLeft x)
    (fun x ↦ (P.prod P') (W x ⁻¹' sets x))).symm
  have hprod₀ :
      ∏ i ∈ S₀, (P.prod P') (W (Sum.inl i) ⁻¹' sets (Sum.inl i)) =
        ∏ x ∈ S.filter (fun x : ι ⊕ κ ↦ Sum.isLeft x), (P.prod P') (W x ⁻¹' sets x) := by
    refine Finset.prod_bij (fun i _ ↦ Sum.inl i) ?_ ?_ ?_ ?_
    · intro i hi; simp [((hS₀ i).mp hi)]
    · intro i₁ _ i₂ _ h; exact Sum.inl.inj h
    · rintro (i | j) hx
      · exact ⟨i, (hS₀ i).mpr (Finset.mem_filter.mp hx).1, rfl⟩
      · simp at hx
    · intro _ _; rfl
  have hprod₁ :
      ∏ j ∈ S₁, (P.prod P') (W (Sum.inr j) ⁻¹' sets (Sum.inr j)) =
        ∏ x ∈ S.filter (fun x : ι ⊕ κ ↦ ¬Sum.isLeft x), (P.prod P') (W x ⁻¹' sets x) := by
    refine Finset.prod_bij (fun j _ ↦ Sum.inr j) ?_ ?_ ?_ ?_
    · intro j hj; simp [((hS₁ j).mp hj)]
    · intro j₁ _ j₂ _ h; exact Sum.inr.inj h
    · rintro (i | j) hx
      · simp at hx
      · exact ⟨j, (hS₁ j).mpr (Finset.mem_filter.mp hx).1, rfl⟩
    · intro _ _; rfl
  rw [hinter, Measure.prod_prod, hA_eq, hB_eq, hprod₀, hprod₁, ← hsplit]

private lemma le_rpow_inv_two_pow {a b : ℝ} (ha : 0 ≤ a) (r : ℕ) (h : a ^ (2 ^ r) ≤ b) :
    a ≤ b ^ ((2 ^ r : ℝ)⁻¹) := by
  have hr : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  calc a = (a ^ (2 ^ r)) ^ ((2 ^ r : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast a (2 ^ r), ← Real.rpow_mul ha, Nat.cast_pow, Nat.cast_ofNat,
          mul_inv_cancel₀ hr.ne', Real.rpow_one]
    _ ≤ b ^ ((2 ^ r : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha _) h (inv_nonneg.mpr hr.le)

/-- One-coordinate Costello–Tao–Vu decoupling lemma: if `U` and `U'` are identically distributed,
independent of each other, and jointly independent of `X`, then for any measurable event
`E ⊆ α × γ`, `(P ((U, X) ∈ E)) ^ 2 ≤ P ((U, X) ∈ E ∧ (U', X) ∈ E)`. -/
theorem ctv_decoupling_single {Ω α γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U U' : Ω → α} {X : Ω → γ}
    (hU : Measurable U) (hU' : Measurable U') (hX : Measurable X)
    (hid : IdentDistrib U' U P P) (hUU' : IndepFun U U' P)
    (hUX : IndepFun (fun ω ↦ (U ω, U' ω)) X P)
    {E : Set (α × γ)} (hE : MeasurableSet E) :
    (P.real {ω | (U ω, X ω) ∈ E}) ^ 2 ≤
      P.real {ω | (U ω, X ω) ∈ E ∧ (U' ω, X ω) ∈ E} := by
  let μ : Measure α := P.map U
  let ν : Measure γ := P.map X
  have hμ' : P.map U' = μ := hid.map_eq
  have hmap_UU' : P.map (fun ω ↦ (U ω, U' ω)) = μ.prod μ := by
    rw [hUU'.map_prod_eq_prod_map_map hU.aemeasurable hU'.aemeasurable, hμ']
  have hmap_UUX : P.map (fun ω ↦ ((U ω, U' ω), X ω)) = (μ.prod μ).prod ν := by
    rw [hUX.map_prod_eq_prod_map_map (hU.prodMk hU').aemeasurable hX.aemeasurable, hmap_UU']
  have hUX_single : IndepFun U X P := hUX.comp measurable_fst measurable_id
  have hmap_UX : P.map (fun ω ↦ (U ω, X ω)) = μ.prod ν :=
    hUX_single.map_prod_eq_prod_map_map hU.aemeasurable hX.aemeasurable
  let f : α × γ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hE
  have hf_int : Integrable f (μ.prod ν) := (integrable_const (1 : ℝ)).indicator hE
  let g : γ → ℝ := fun x ↦ ∫ u, f (u, x) ∂μ
  have hg_meas : StronglyMeasurable g := hf_meas.stronglyMeasurable.integral_prod_left'
  have hg_bound : ∀ x, ‖g x‖ ≤ (1 : ℝ) := by
    intro x
    have hnorm : ∀ u, ‖f (u, x)‖ ≤ (1 : ℝ) := fun u ↦ by
      by_cases h : (u, x) ∈ E <;> simp [f, h]
    calc ‖g x‖ ≤ ∫ u, ‖f (u, x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const 1) (ae_of_all _ hnorm)
      _ = 1 := by simp
  have hg_memLp : MemLp g 2 ν :=
    MemLp.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ hg_bound)
  have hcs : (∫ x, g x ∂ν) ^ 2 ≤ ∫ x, g x ^ 2 ∂ν := by
    have hvar := variance_nonneg g ν
    rw [variance_eq_sub hg_memLp, sub_nonneg] at hvar
    simpa [Pi.pow_apply] using hvar
  have hlhs : P.real {ω | (U ω, X ω) ∈ E} = ∫ x, g x ∂ν := by
    have hpre : {ω | (U ω, X ω) ∈ E} = (fun ω ↦ (U ω, X ω)) ⁻¹' E := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply (hU.prodMk hX) hE, ← measureReal_def]
    change (P.map (fun ω ↦ (U ω, X ω))).real E = _
    rw [hmap_UX]
    have hind : (μ.prod ν).real E = ∫ p, f p ∂(μ.prod ν) := by
      simp [f, integral_indicator hE]
    rw [hind, integral_prod_symm _ hf_int]
  let E₂ : Set ((α × α) × γ) := {p | (p.1.1, p.2) ∈ E ∧ (p.1.2, p.2) ∈ E}
  have hE₂ : MeasurableSet E₂ :=
    (hE.preimage (by fun_prop)).inter (hE.preimage (by fun_prop))
  let f₂ : (α × α) × γ → ℝ := E₂.indicator (fun _ ↦ (1 : ℝ))
  have hf₂_int : Integrable f₂ ((μ.prod μ).prod ν) := (integrable_const (1 : ℝ)).indicator hE₂
  have hsq : ∀ x, g x ^ 2 = ∫ u₂, f₂ (u₂, x) ∂(μ.prod μ) := by
    intro x
    rw [sq, ← integral_prod_mul (fun u ↦ f (u, x)) (fun u ↦ f (u, x))]
    refine integral_congr_ae (ae_of_all _ fun u₂ ↦ ?_)
    by_cases h₁ : (u₂.1, x) ∈ E <;> by_cases h₂ : (u₂.2, x) ∈ E <;>
      simp [f, f₂, E₂, h₁, h₂]
  have hrhs : P.real {ω | (U ω, X ω) ∈ E ∧ (U' ω, X ω) ∈ E} = ∫ x, g x ^ 2 ∂ν := by
    have hpre : {ω | (U ω, X ω) ∈ E ∧ (U' ω, X ω) ∈ E} =
        (fun ω ↦ ((U ω, U' ω), X ω)) ⁻¹' E₂ := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply ((hU.prodMk hU').prodMk hX) hE₂,
      ← measureReal_def]
    change (P.map (fun ω ↦ ((U ω, U' ω), X ω))).real E₂ = _
    rw [hmap_UUX]
    have hind : ((μ.prod μ).prod ν).real E₂ = ∫ p, f₂ p ∂((μ.prod μ).prod ν) := by
      simp [f₂, integral_indicator hE₂]
    rw [hind, integral_prod_symm _ hf₂_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ (hsq x).symm)
  rw [hlhs, hrhs]
  exact hcs

/-- **Costello–Tao–Vu $2^r$ decoupling inequality**: if `Y` and `Y'` are families of measurable
random variables taking values in `β i` such that all $2r$ random variables `Y i` and `Y' i` are
mutually independent and `Y' i` has the same distribution as `Y i` for every `i`, then for every
measurable event `E`,
`(P ((Y_0, ..., Y_{r-1}) ∈ E)) ^ (2 ^ r) ≤ P (∀ α, decoupledTuple Y Y' α ∈ E)`. -/
theorem ctv_decoupling_le {r : ℕ} {β : Fin r → Type*} [∀ i, MeasurableSpace (β i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Y' : ∀ i : Fin r, Ω → β i}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i))
    (hind : ProbabilityTheory.iIndepFun
      (fun (p : Bool × Fin r) (ω : Ω) ↦ if p.1 then Y' p.2 ω else Y p.2 ω) P)
    (hid : ∀ i, IdentDistrib (Y' i) (Y i) P P)
    {E : Set (∀ i : Fin r, β i)} (hE : MeasurableSet E) :
    (P.real {ω | (fun i ↦ Y i ω) ∈ E}) ^ (2 ^ r) ≤
      P.real {ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} := by
  let A : ℕ → Set Ω := fun m ↦
    {ω | ∀ α : Finset (Fin r), (∀ i : Fin r, m ≤ i.val → i ∈ α) →
      decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E}
  have hA0 : A 0 = {ω | (fun i ↦ Y i ω) ∈ E} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq, Nat.zero_le, forall_const]
    refine ⟨fun h ↦ ?_, fun h α hα ↦ ?_⟩
    · simpa using h Finset.univ (fun _ ↦ Finset.mem_univ _)
    · have huniv : α = Finset.univ := Finset.eq_univ_iff_forall.mpr hα
      simpa [huniv] using h
  have hAr : A r = {ω | ∀ α : Finset (Fin r),
      decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} := by
    ext ω
    simp only [A, Set.mem_ofPred_eq]
    refine ⟨fun h α ↦ h α (fun i hi ↦ False.elim ((not_lt_of_ge hi) i.isLt)), fun h α _ ↦ h α⟩
  have hstep : ∀ m : ℕ, m < r → (P.real (A m)) ^ 2 ≤ P.real (A (m + 1)) := by
    intro m hm
    let k : Fin r := ⟨m, hm⟩
    let Z : ∀ p : Bool × Fin r, Ω → β p.2 :=
      fun p ω ↦ if p.1 then Y' p.2 ω else Y p.2 ω
    have hZ : ∀ p, Measurable (Z p) := by
      rintro ⟨b, i⟩
      cases b
      · simpa [Z] using hY i
      · simpa [Z] using hY' i
    let γk := ∀ p : Bool × {j : Fin r // j ≠ k}, β p.2.val
    let X : Ω → γk := fun ω p ↦ Z (p.1, p.2.val) ω
    have hX : Measurable X := Measurable.of_eval fun p ↦ hZ (p.1, p.2.val)
    have hUU' : IndepFun (Y k) (Y' k) P := by
      simpa [Z] using hind.indepFun (by simp : (false, k) ≠ (true, k))
    have hUX : IndepFun (fun ω ↦ (Y k ω, Y' k ω)) X P := by
      let S : Set (Bool × Fin r) := {(false, k), (true, k)}
      let T : Set (Bool × Fin r) := {p : Bool × Fin r | p.2 ≠ k}
      have hST : Disjoint S T := by
        rw [Set.disjoint_left]
        rintro p (rfl | rfl) hp <;> simp [T] at hp
      have hset := hind.indepFun_set S T hST hZ
      let φ : (∀ p : S, β p.val.2) → β k × β k :=
        fun z ↦ (z ⟨(false, k), by simp [S]⟩, z ⟨(true, k), by simp [S]⟩)
      let ψ : (∀ p : T, β p.val.2) → γk := fun z p ↦ z ⟨(p.1, p.2.val), p.2.property⟩
      have hφ : Measurable φ := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
      have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
      have hcomp := hset.comp hφ hψ
      have hL : (φ ∘ fun ω (i : S) ↦ Z i.val ω) = fun ω ↦ (Y k ω, Y' k ω) := by
        ext1 ω; simp [φ, Z]
      have hR : (ψ ∘ fun ω (j : T) ↦ Z j.val ω) = X := rfl
      rwa [hL, hR] at hcomp
    let assemble : β k → γk → Finset (Fin r) → ∀ i : Fin r, β i :=
      fun u x α i ↦
        if h : i = k then h ▸ u else if i ∈ α then x (false, ⟨i, h⟩) else x (true, ⟨i, h⟩)
    let Em : Set (β k × γk) :=
      {p | ∀ α : Finset (Fin r), (∀ i : Fin r, m ≤ i.val → i ∈ α) → assemble p.1 p.2 α ∈ E}
    have hEm : MeasurableSet Em := by
      let alphas : Finset (Finset (Fin r)) :=
        Finset.univ.filter (fun α : Finset (Fin r) ↦ ∀ i : Fin r, m ≤ i.val → i ∈ α)
      have hEm_eq : Em = ⋂ α ∈ alphas, (fun p : β k × γk ↦ assemble p.1 p.2 α) ⁻¹' E := by
        ext p; simp [Em, alphas]
      rw [hEm_eq]
      refine alphas.measurableSet_biInter fun α _ ↦ hE.preimage ?_
      refine Measurable.of_eval fun i ↦ ?_
      by_cases hik : i = k
      · subst hik; simpa [assemble] using measurable_fst
      · by_cases hiα : i ∈ α
        · simpa [Function.comp_def, assemble, hik, hiα] using
            (measurable_pi_apply (false, ⟨i, hik⟩)).comp (measurable_snd (α := β k) (β := γk))
        · simpa [Function.comp_def, assemble, hik, hiα] using
            (measurable_pi_apply (true, ⟨i, hik⟩)).comp (measurable_snd (α := β k) (β := γk))
    have hassemble_Y : ∀ ω α i,
        assemble (Y k ω) (X ω) α i =
          if i = k then Y i ω else decoupledTuple (fun j ↦ Y j ω) (fun j ↦ Y' j ω) α i := by
      intro ω α i
      by_cases hik : i = k
      · subst hik; simp [assemble]
      · by_cases hiα : i ∈ α <;> simp [assemble, hik, hiα, X, Z]
    have hassemble_Y' : ∀ ω α i,
        assemble (Y' k ω) (X ω) α i =
          if i = k then Y' i ω else decoupledTuple (fun j ↦ Y j ω) (fun j ↦ Y' j ω) α i := by
      intro ω α i
      by_cases hik : i = k
      · subst hik; simp [assemble]
      · by_cases hiα : i ∈ α <;> simp [assemble, hik, hiα, X, Z]
    have hAm_eq : A m = {ω | (Y k ω, X ω) ∈ Em} := by
      ext ω
      simp only [A, Em, Set.mem_ofPred_eq]
      refine forall₂_congr fun α hα ↦ ?_
      have hk_mem : k ∈ α := hα k (by simp [k])
      have heq : decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α =
          assemble (Y k ω) (X ω) α := by
        ext i
        rw [hassemble_Y]
        by_cases hik : i = k
        · subst hik; simp [hk_mem]
        · simp [hik]
      rw [heq]
    have hAm1_eq : A (m + 1) = {ω | (Y k ω, X ω) ∈ Em ∧ (Y' k ω, X ω) ∈ Em} := by
      ext ω
      simp only [A, Em, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨fun α hα ↦ ?_, fun α hα ↦ ?_⟩
        · have hα' : ∀ i : Fin r, m + 1 ≤ i.val → i ∈ α :=
            fun i hi ↦ hα i (Nat.le_of_succ_le hi)
          have hk_mem : k ∈ α := hα k (by simp [k])
          have heq : assemble (Y k ω) (X ω) α =
              decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α := by
            ext i
            rw [hassemble_Y]
            by_cases hik : i = k
            · subst hik; simp [hk_mem]
            · simp [hik]
          rw [heq]
          exact h α hα'
        · let α' : Finset (Fin r) := α.erase k
          have hα' : ∀ i : Fin r, m + 1 ≤ i.val → i ∈ α' := by
            intro i hi
            have hne : i ≠ k := fun heq ↦ by
              have hbad : m + 1 ≤ m := by
                have hkm : (k : Fin r).val = m := rfl
                rw [heq, hkm] at hi
                exact hi
              omega
            exact Finset.mem_erase.mpr ⟨hne, hα i (Nat.le_of_succ_le hi)⟩
          have heq : assemble (Y' k ω) (X ω) α =
              decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α' := by
            ext i
            rw [hassemble_Y']
            by_cases hik : i = k
            · subst hik
              have hnk : k ∉ α' := Finset.notMem_erase k α
              simp [hnk]
            · simp [decoupledTuple, hik, α']
          rw [heq]
          exact h α' hα'
      · rintro ⟨h1, h2⟩ α hα
        by_cases hk_mem : k ∈ α
        · have hαm : ∀ i : Fin r, m ≤ i.val → i ∈ α := by
            intro i hi
            rcases eq_or_lt_of_le hi with heq | hlt
            · exact (show i = k from Fin.ext heq.symm) ▸ hk_mem
            · exact hα i hlt
          have heq : decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α =
              assemble (Y k ω) (X ω) α := by
            ext i
            rw [hassemble_Y]
            by_cases hik : i = k
            · subst hik; simp [hk_mem]
            · simp [hik]
          rw [heq]
          exact h1 α hαm
        · let α₁ : Finset (Fin r) := insert k α
          have hα₁ : ∀ i : Fin r, m ≤ i.val → i ∈ α₁ := by
            intro i hi
            rcases eq_or_lt_of_le hi with heq | hlt
            · exact (show i = k from Fin.ext heq.symm) ▸ Finset.mem_insert_self k α
            · exact Finset.mem_insert_of_mem (hα i hlt)
          have heq : decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α =
              assemble (Y' k ω) (X ω) α₁ := by
            ext i
            rw [hassemble_Y']
            by_cases hik : i = k
            · subst hik; simp [hk_mem]
            · simp [decoupledTuple, hik, α₁]
          rw [heq]
          exact h2 α₁ hα₁
    rw [hAm_eq, hAm1_eq]
    exact ctv_decoupling_single (hY k) (hY' k) hX (hid k) hUU' hUX hEm
  have hind_m : ∀ m : ℕ, m ≤ r → (P.real (A 0)) ^ (2 ^ m) ≤ P.real (A m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm_lt : m < r := Nat.lt_of_succ_le hm
      have ih' := ih (Nat.le_of_lt hm_lt)
      calc (P.real (A 0)) ^ (2 ^ (m + 1))
          = ((P.real (A 0)) ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ (P.real (A m)) ^ 2 := pow_le_pow_left₀ (by positivity) ih' 2
        _ ≤ P.real (A (m + 1)) := hstep m hm_lt
  simpa [hA0, hAr] using hind_m r le_rfl

/-- Root-exponent form of `ProbabilityTheory.ctv_decoupling_le`. -/
theorem ctv_decoupling_rpow_le {r : ℕ} {β : Fin r → Type*} [∀ i, MeasurableSpace (β i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Y' : ∀ i : Fin r, Ω → β i}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i))
    (hind : ProbabilityTheory.iIndepFun
      (fun (p : Bool × Fin r) (ω : Ω) ↦ if p.1 then Y' p.2 ω else Y p.2 ω) P)
    (hid : ∀ i, IdentDistrib (Y' i) (Y i) P P)
    {E : Set (∀ i : Fin r, β i)} (hE : MeasurableSet E) :
    P.real {ω | (fun i ↦ Y i ω) ∈ E} ≤
      (P.real {ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E}) ^ ((2 ^ r : ℝ)⁻¹) :=
  le_rpow_inv_two_pow measureReal_nonneg r (ctv_decoupling_le hY hY' hind hid hE)

/-- Non-dependent Costello–Tao–Vu $2^r$ decoupling inequality for random variables
`Y, Y' : Fin r → Ω → γ`. -/
theorem ctv_decoupling_fun_le {r : ℕ} {γ : Type*} [MeasurableSpace γ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Y' : Fin r → Ω → γ}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i))
    (hind : ProbabilityTheory.iIndepFun
      (fun (p : Bool × Fin r) (ω : Ω) ↦ if p.1 then Y' p.2 ω else Y p.2 ω) P)
    (hid : ∀ i, IdentDistrib (Y' i) (Y i) P P)
    {E : Set (Fin r → γ)} (hE : MeasurableSet E) :
    (P.real {ω | (fun i ↦ Y i ω) ∈ E}) ^ (2 ^ r) ≤
      P.real {ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} :=
  ctv_decoupling_le hY hY' hind hid hE

/-- Root-exponent form of `ProbabilityTheory.ctv_decoupling_fun_le`. -/
theorem ctv_decoupling_fun_rpow_le {r : ℕ} {γ : Type*} [MeasurableSpace γ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Y' : Fin r → Ω → γ}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i))
    (hind : ProbabilityTheory.iIndepFun
      (fun (p : Bool × Fin r) (ω : Ω) ↦ if p.1 then Y' p.2 ω else Y p.2 ω) P)
    (hid : ∀ i, IdentDistrib (Y' i) (Y i) P P)
    {E : Set (Fin r → γ)} (hE : MeasurableSet E) :
    P.real {ω | (fun i ↦ Y i ω) ∈ E} ≤
      (P.real {ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E}) ^ ((2 ^ r : ℝ)⁻¹) :=
  ctv_decoupling_rpow_le hY hY' hind hid hE

/-- `Sum.elim` version of `ProbabilityTheory.ctv_decoupling_fun_le` for jointly independent
families `Y, Y' : Fin r → Ω → γ` indexed by `Fin r ⊕ Fin r`. -/
theorem ctv_decoupling_sumElim_le {r : ℕ} {γ : Type*} [MeasurableSpace γ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Y' : Fin r → Ω → γ}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i))
    (hind : ProbabilityTheory.iIndepFun (Sum.elim Y Y') P)
    (hid : ∀ i, IdentDistrib (Y' i) (Y i) P P)
    {E : Set (Fin r → γ)} (hE : MeasurableSet E) :
    (P.real {ω | (fun i ↦ Y i ω) ∈ E}) ^ (2 ^ r) ≤
      P.real {ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} := by
  let e : Bool × Fin r → Fin r ⊕ Fin r := fun p ↦ if p.1 then Sum.inr p.2 else Sum.inl p.2
  have he : Function.Injective e := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
    cases b₁ <;> cases b₂ <;> simp_all [e]
  have hind' : ProbabilityTheory.iIndepFun
      (fun (p : Bool × Fin r) (ω : Ω) ↦ if p.1 then Y' p.2 ω else Y p.2 ω) P := by
    have hpre := hind.precomp he
    have heq : (fun p : Bool × Fin r ↦ Sum.elim Y Y' (e p)) =
        (fun p : Bool × Fin r ↦ fun ω ↦ if p.1 then Y' p.2 ω else Y p.2 ω) := by
      ext ⟨b, i⟩ ω
      cases b <;> rfl
    simpa [heq] using hpre
  exact ctv_decoupling_fun_le hY hY' hind' hid hE

/-- Root-exponent form of `ProbabilityTheory.ctv_decoupling_sumElim_le`. -/
theorem ctv_decoupling_sumElim_rpow_le {r : ℕ} {γ : Type*} [MeasurableSpace γ]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Y' : Fin r → Ω → γ}
    (hY : ∀ i, Measurable (Y i)) (hY' : ∀ i, Measurable (Y' i))
    (hind : ProbabilityTheory.iIndepFun (Sum.elim Y Y') P)
    (hid : ∀ i, IdentDistrib (Y' i) (Y i) P P)
    {E : Set (Fin r → γ)} (hE : MeasurableSet E) :
    P.real {ω | (fun i ↦ Y i ω) ∈ E} ≤
      (P.real {ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E}) ^ ((2 ^ r : ℝ)⁻¹) :=
  le_rpow_inv_two_pow measureReal_nonneg r (ctv_decoupling_sumElim_le hY hY' hind hid hE)

/-- Product-copy Costello–Tao–Vu $2^r$ decoupling inequality: given only a mutually independent
family `Y : ∀ i : Fin r, Ω → β i` on `(Ω, P)`, decoupling against an independent copy on the
product space `(Ω × Ω, P.prod P)` satisfies the $2^r$ small-ball bound. -/
theorem ctv_decoupling_prod_le {r : ℕ} {β : Fin r → Type*} [∀ i, MeasurableSpace (β i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ∀ i : Fin r, Ω → β i} (hY : ∀ i, Measurable (Y i))
    (hind : ProbabilityTheory.iIndepFun Y P)
    {E : Set (∀ i : Fin r, β i)} (hE : MeasurableSet E) :
    (P.real {ω | (fun i ↦ Y i ω) ∈ E}) ^ (2 ^ r) ≤
      (P.prod P).real {q : Ω × Ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i q.1) (fun i ↦ Y i q.2) α ∈ E} := by
  let U : ∀ i : Fin r, Ω × Ω → β i := fun i q ↦ Y i q.1
  let U' : ∀ i : Fin r, Ω × Ω → β i := fun i q ↦ Y i q.2
  have hU : ∀ i, Measurable (U i) := fun i ↦ (hY i).comp measurable_fst
  have hU' : ∀ i, Measurable (U' i) := fun i ↦ (hY i).comp measurable_snd
  have hid : ∀ i, IdentDistrib (U' i) (U i) (P.prod P) (P.prod P) := fun i ↦
    ⟨(hU' i).aemeasurable, (hU i).aemeasurable, by
      change (P.prod P).map (Y i ∘ Prod.snd) = (P.prod P).map (Y i ∘ Prod.fst)
      rw [← Measure.map_map (hY i) measurable_snd, ← Measure.map_map (hY i) measurable_fst,
        Measure.map_snd_prod, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hlhs : P.real {ω | (fun i ↦ Y i ω) ∈ E} = (P.prod P).real {q | (fun i ↦ U i q) ∈ E} := by
    have hpre : {q : Ω × Ω | (fun i ↦ U i q) ∈ E} = Prod.fst ⁻¹' {ω | (fun i ↦ Y i ω) ∈ E} := rfl
    have hm : MeasurableSet {ω | (fun i ↦ Y i ω) ∈ E} := hE.preimage (Measurable.of_eval hY)
    rw [hpre, (MeasureTheory.measurePreserving_fst (μ := P) (ν := P)).measureReal_preimage
      hm.nullMeasurableSet]
  rw [hlhs]
  exact ctv_decoupling_le hU hU' (hind.prod_bool hY hY hind) hid hE

/-- Root-exponent form of `ProbabilityTheory.ctv_decoupling_prod_le`. -/
theorem ctv_decoupling_prod_rpow_le {r : ℕ} {β : Fin r → Type*} [∀ i, MeasurableSpace (β i)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ∀ i : Fin r, Ω → β i} (hY : ∀ i, Measurable (Y i))
    (hind : ProbabilityTheory.iIndepFun Y P)
    {E : Set (∀ i : Fin r, β i)} (hE : MeasurableSet E) :
    P.real {ω | (fun i ↦ Y i ω) ∈ E} ≤
      ((P.prod P).real {q : Ω × Ω | ∀ α : Finset (Fin r),
        decoupledTuple (fun i ↦ Y i q.1) (fun i ↦ Y i q.2) α ∈ E}) ^ ((2 ^ r : ℝ)⁻¹) :=
  le_rpow_inv_two_pow measureReal_nonneg r (ctv_decoupling_prod_le hY hind hE)

end CTVDecoupling

section Witnesses

/-- Positive `[Nontrivial]` witness on `(Bool × Fin 2) → Bool`: for the uniform Boolean cube
measure on `Bool × Fin 2` and event `E = {y | y 0 = y 1}` (having probability `1 / 2`), the
decoupled event has probability `1 / 8 ≥ (1 / 2) ^ (2 ^ 2)`. -/
theorem ctv_decoupling_witness_fin2 :
    let P := uniformBoolCubeMeasure (Bool × Fin 2)
    let Y : Fin 2 → ((Bool × Fin 2) → Bool) → Bool := fun i ω ↦ ω (false, i)
    let Y' : Fin 2 → ((Bool × Fin 2) → Bool) → Bool := fun i ω ↦ ω (true, i)
    let E : Set (Fin 2 → Bool) := {y | y 0 = y 1}
    P.real {ω | (fun i ↦ Y i ω) ∈ E} = 1 / 2 ∧
      P.real {ω | ∀ α : Finset (Fin 2),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} = 1 / 8 ∧
      (P.real {ω | (fun i ↦ Y i ω) ∈ E}) ^ (2 ^ 2) ≤
        P.real {ω | ∀ α : Finset (Fin 2),
          decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} := by
  intro P Y Y' E
  have hY : ∀ i, Measurable (Y i) := fun i ↦ measurable_pi_apply (false, i)
  have hY' : ∀ i, Measurable (Y' i) := fun i ↦ measurable_pi_apply (true, i)
  have hind : ProbabilityTheory.iIndepFun
      (fun (p : Bool × Fin 2) (ω : (Bool × Fin 2) → Bool) ↦ if p.1 then Y' p.2 ω else Y p.2 ω)
      P := by
    have heq : (fun (p : Bool × Fin 2) (ω : (Bool × Fin 2) → Bool) ↦
        if p.1 then Y' p.2 ω else Y p.2 ω) =
        (fun (p : Bool × Fin 2) (ω : (Bool × Fin 2) → Bool) ↦ ω p) := by
      ext ⟨b, i⟩ ω
      cases b <;> rfl
    rw [heq]
    exact iIndepFun_eval_uniformBoolCubeMeasure (Bool × Fin 2)
  have hid : ∀ i, IdentDistrib (Y' i) (Y i) P P := fun i ↦
    ⟨(hY' i).aemeasurable, (hY i).aemeasurable, by
      rw [(measurePreserving_eval_uniformBoolCubeMeasure (true, i)).map_eq,
        (measurePreserving_eval_uniformBoolCubeMeasure (false, i)).map_eq]⟩
  have hE : MeasurableSet E := .of_discrete
  have hLHS : P.real {ω | (fun i ↦ Y i ω) ∈ E} = 1 / 2 := by
    let S : Finset ((Bool × Fin 2) → Bool) :=
      Finset.univ.filter (fun ω ↦ ω (false, 0) = ω (false, 1))
    have hset : {ω | (fun i ↦ Y i ω) ∈ E} = (S : Set ((Bool × Fin 2) → Bool)) := by
      ext ω
      simp [S, E, Y]
    have hcard : S.card = 8 := by decide
    rw [hset, uniformBoolCubeMeasure_real_finset, hcard]
    norm_num
  have hRHS : P.real {ω | ∀ α : Finset (Fin 2),
      decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} = 1 / 8 := by
    let T : Finset ((Bool × Fin 2) → Bool) :=
      Finset.univ.filter (fun ω ↦ ∀ α : Finset (Fin 2),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E)
    have hset : {ω | ∀ α : Finset (Fin 2),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} =
        (T : Set ((Bool × Fin 2) → Bool)) := by
      ext ω
      simp [T]
    have hcard : T.card = 2 := by decide
    rw [hset, uniformBoolCubeMeasure_real_finset, hcard]
    norm_num
  exact ⟨hLHS, hRHS, ctv_decoupling_le hY hY' hind hid hE⟩

/-- Sharpness witness on `Fin 2 → Bool` showing that mutual coordinate independence in
`ProbabilityTheory.ctv_decoupling_le` cannot be weakened to independence of the full vectors `Y`
and `Y'`: taking `Y₀ = Y₁ ~ Ber(1/2)` and an independent copy `Y'₀ = Y'₁ ~ Ber(1/2)` with
`E = {y | y 0 = y 1}` gives `Y` and `Y'` independent and identically distributed as vectors, while
`(P (Y ∈ E)) ^ (2 ^ 2) = 1 > 1 / 2 = P (∀ α, decoupledTuple Y Y' α ∈ E)`. -/
theorem not_ctv_decoupling_without_indep :
    let P := uniformBoolCubeMeasure (Fin 2)
    let Y : Fin 2 → (Fin 2 → Bool) → Bool := fun _ ω ↦ ω 0
    let Y' : Fin 2 → (Fin 2 → Bool) → Bool := fun _ ω ↦ ω 1
    let E : Set (Fin 2 → Bool) := {y | y 0 = y 1}
    IdentDistrib (fun ω i ↦ Y' i ω) (fun ω i ↦ Y i ω) P P ∧
      IndepFun (fun ω i ↦ Y i ω) (fun ω i ↦ Y' i ω) P ∧
      P.real {ω | (fun i ↦ Y i ω) ∈ E} = 1 ∧
      P.real {ω | ∀ α : Finset (Fin 2),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} = 1 / 2 ∧
      P.real {ω | ∀ α : Finset (Fin 2),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} <
        (P.real {ω | (fun i ↦ Y i ω) ∈ E}) ^ (2 ^ 2) := by
  intro P Y Y' E
  have h0 : Measurable (fun ω : Fin 2 → Bool ↦ ω 0) := measurable_pi_apply 0
  have h1 : Measurable (fun ω : Fin 2 → Bool ↦ ω 1) := measurable_pi_apply 1
  have hid01 : IdentDistrib (fun ω : Fin 2 → Bool ↦ ω 1) (fun ω : Fin 2 → Bool ↦ ω 0) P P :=
    ⟨h1.aemeasurable, h0.aemeasurable, by
      rw [(measurePreserving_eval_uniformBoolCubeMeasure (1 : Fin 2)).map_eq,
        (measurePreserving_eval_uniformBoolCubeMeasure (0 : Fin 2)).map_eq]⟩
  have hconst : Measurable (fun (b : Bool) (_ : Fin 2) ↦ b) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hid_vec : IdentDistrib (fun ω i ↦ Y' i ω) (fun ω i ↦ Y i ω) P P :=
    hid01.comp hconst
  have hind_vec : IndepFun (fun ω i ↦ Y i ω) (fun ω i ↦ Y' i ω) P :=
    ((iIndepFun_eval_uniformBoolCubeMeasure (Fin 2)).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
      hconst hconst
  have hLHS : P.real {ω | (fun i ↦ Y i ω) ∈ E} = 1 := by
    have huniv : {ω | (fun i ↦ Y i ω) ∈ E} = Set.univ := by
      ext ω
      simp [E, Y]
    rw [huniv]
    simp [measureReal_def]
  have hRHS : P.real {ω | ∀ α : Finset (Fin 2),
      decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} = 1 / 2 := by
    let T : Finset (Fin 2 → Bool) := Finset.univ.filter (fun ω ↦ ω 0 = ω 1)
    have hset : {ω | ∀ α : Finset (Fin 2),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E} =
        (T : Set (Fin 2 → Bool)) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        T, E]
      refine ⟨fun h ↦ ?_, fun h α ↦ ?_⟩
      · simpa [Y, Y'] using h {0}
      · have h0' : decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α 0 = ω 0 := by
          by_cases hmem : (0 : Fin 2) ∈ α <;> simp [hmem, Y, Y', h]
        have h1' : decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α 1 = ω 0 := by
          by_cases hmem : (1 : Fin 2) ∈ α <;> simp [hmem, Y, Y', h]
        rw [h0', h1']
    have hcard : T.card = 2 := by decide
    rw [hset, uniformBoolCubeMeasure_real_finset, hcard]
    norm_num
  refine ⟨hid_vec, hind_vec, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]
  norm_num

end Witnesses

end ProbabilityTheory

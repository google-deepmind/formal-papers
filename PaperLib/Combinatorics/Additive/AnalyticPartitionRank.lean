module

public import PaperLib.Combinatorics.Additive.TensorAnalyticRank

import PaperLib.Combinatorics.Additive.TensorBiasExtension
import PaperLib.Combinatorics.Additive.TensorSubspaceCover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Janzer–Milićević Analytic-to-Partition Rank Bound over Finite Fields

Proves the analytic-to-partition rank theorem over finite fields (Milićević 2019, Theorem 3;
Janzer 2020, Theorem 1.10; via the field-extension and subspace-covering method of Cohen–Moshkovitz
2021 / Moshkovitz–Zhu 2022) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with a domain-universe-independent monotone bound
interface and companion results establishing the order-$2$ identity, failure of any uniform bound
independent of analytic rank, and failure of linear equality $\mathrm{pr}(T) \le \mathrm{ar}(T)$
at order $3$.

## Main declarations

* `TensorRank.exists_partitionRank_bound_two`
* `TensorRank.diagTensorTwo`, `TensorRank.partitionRank_diagTensorTwo`,
  `TensorRank.not_exists_uniform_partitionRank_bound`
* `TensorRank.diagTensorThree`, `TensorRank.partitionRank_diagTensorThree_two_eq_two`,
  `TensorRank.piAnalyticRank_diagTensorThree_two_lt_two`,
  `TensorRank.not_partitionRank_le_piAnalyticRank_three`
* `TensorRank.janzer_milicevic_partitionRank_le_of_analyticRank`
* `TensorRank.janzerMilicevicBound`, `TensorRank.janzerMilicevicBound_nonneg`,
  `TensorRank.janzerMilicevicBound_mono`, `TensorRank.partitionRank_le_janzerMilicevicBound`

## References

* W. T. Gowers, Thomas Karam, *Equidistribution of high-rank polynomials with variables
  restricted to subsets of $\mathbb{F}_p$*, arXiv:2209.04932 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function PaperLib PaperLib.Function
open scoped BigOperators Matrix

universe u v

namespace TensorRank

/-! ### Diagonal witness tensors and unmarked bounds under standard Lean axioms -/

section StandardAxiomsCases

/-- Order-`2` diagonal identity tensor on `Fin m` over `R`: `1` on the diagonal `x 0 = x 1` and
`0` off the diagonal. -/
def diagTensorTwo (m : ℕ) (R : Type u) [Zero R] [One R] : (Fin 2 → Fin m) → R :=
  fun x ↦ if x 0 = x 1 then 1 else 0

lemma diagTensorTwo_def (m : ℕ) (R : Type u) [Zero R] [One R] :
    diagTensorTwo m R = fun x ↦ if x 0 = x 1 then 1 else 0 := by rfl

@[simp] lemma diagTensorTwo_apply (m : ℕ) (R : Type u) [Zero R] [One R] (x : Fin 2 → Fin m) :
    diagTensorTwo m R x = if x 0 = x 1 then 1 else 0 := by rfl

/-- Over any field, the `m × m` diagonal identity tensor has partition rank `m`. -/
theorem partitionRank_diagTensorTwo (m : ℕ) (F : Type u) [Field F] :
    Function.partitionRank (diagTensorTwo m F) = m := by
  rw [partitionRank_two_eq_matrix_rank]
  have hmat : Matrix.of (fun (i j : Fin m) ↦ diagTensorTwo m F ![i, j]) = (1 : Matrix _ _ F) := by
    ext i j
    by_cases hij : i = j <;> simp [diagTensorTwo_apply, Matrix.one_apply, hij]
  rw [show (fun (i j : Fin m) ↦ diagTensorTwo m F ![i, j]) = (1 : Matrix (Fin m) (Fin m) F)
    from hmat, Matrix.rank_one, Fintype.card_fin]

/-- **Unconditional order-$2$ base case**: at order `d = 2`, partition rank is bounded above by the
nonnegative monotone function `r ↦ max r 0` of analytic rank, proved under standard Lean axioms.
-/
theorem exists_partitionRank_bound_two (F : Type u) [Field F] [Fintype F] :
    ∃ A : ℝ → ℝ, (∀ r : ℝ, 0 ≤ A r) ∧ Monotone A ∧
      ∀ {X : Fin 2 → Type v} [∀ i, Fintype (X i)] (T : (∀ i : Fin 2, X i) → F),
        (Function.partitionRank T : ℝ) ≤ A (piAnalyticRank T) := by
  refine ⟨fun r ↦ max r 0, fun r ↦ le_max_right r 0, fun _ _ h ↦ max_le_max_right 0 h, ?_⟩
  intro X _ T
  rw [← piAnalyticRank_two_eq_partitionRank]
  exact le_max_left _ 0

/-- **Necessity of analytic-rank dependence**: no constant independent of `piAnalyticRank` bounds
`partitionRank` across all finite-dimensional tensors, even at `d = 2` over any finite field. -/
theorem not_exists_uniform_partitionRank_bound (F : Type u) [Field F] :
    ∀ C : ℝ, ∃ (m : ℕ) (T : (Fin 2 → Fin m) → F), C < (Function.partitionRank T : ℝ) := by
  intro C
  obtain ⟨m, hm⟩ := exists_nat_gt C
  exact ⟨m, diagTensorTwo m F, by simpa [partitionRank_diagTensorTwo] using hm⟩

/-- Order-`3` diagonal identity tensor on `Fin m` over `R`: `1` on the main diagonal
`x 0 = x 1 = x 2` and `0` elsewhere. -/
def diagTensorThree (m : ℕ) (R : Type u) [Zero R] [One R] : (Fin 3 → Fin m) → R :=
  fun x ↦ if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0

lemma diagTensorThree_def (m : ℕ) (R : Type u) [Zero R] [One R] :
    diagTensorThree m R = fun x ↦ if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 := by rfl

@[simp] lemma diagTensorThree_apply (m : ℕ) (R : Type u) [Zero R] [One R] (x : Fin 3 → Fin m) :
    diagTensorThree m R x = if x 0 = x 1 ∧ x 1 = x 2 then 1 else 0 := by rfl

/-- The `2 × 2 × 2` diagonal identity tensor over any field has partition rank `2`. -/
theorem partitionRank_diagTensorThree_two_eq_two (F : Type u) [Field F] :
    Function.partitionRank (diagTensorThree 2 F) = 2 := by
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  let e₀ : (Fin 3 → Fin 2) → F := fun x ↦ if x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 then 1 else 0
  let e₁ : (Fin 3 → Fin 2) → F := fun x ↦ if x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then 1 else 0
  have he₀ : Function.IsPartitionRankOne e₀ := by
    rw [isPartitionRankOne_fin_iff]
    refine ⟨{0}, ⟨0, Finset.mem_singleton_self 0⟩, by decide,
      fun a ↦ if a ⟨0, Finset.mem_singleton_self 0⟩ = 0 then 1 else 0,
      fun b ↦ if b ⟨1, by decide⟩ = 0 ∧ b ⟨2, by decide⟩ = 0 then 1 else 0, fun x ↦ ?_⟩
    rcases hfin2 (x 0) with h0 | h0 <;> rcases hfin2 (x 1) with h1 | h1 <;>
      rcases hfin2 (x 2) with h2 | h2 <;> simp [e₀, h0, h1, h2]
  have he₁ : Function.IsPartitionRankOne e₁ := by
    rw [isPartitionRankOne_fin_iff]
    refine ⟨{0}, ⟨0, Finset.mem_singleton_self 0⟩, by decide,
      fun a ↦ if a ⟨0, Finset.mem_singleton_self 0⟩ = 1 then 1 else 0,
      fun b ↦ if b ⟨1, by decide⟩ = 1 ∧ b ⟨2, by decide⟩ = 1 then 1 else 0, fun x ↦ ?_⟩
    rcases hfin2 (x 0) with h0 | h0 <;> rcases hfin2 (x 1) with h1 | h1 <;>
      rcases hfin2 (x 2) with h2 | h2 <;> simp [e₁, h0, h1, h2]
  have hsum : diagTensorThree 2 F = e₀ + e₁ := by
    ext x
    rcases hfin2 (x 0) with h0 | h0 <;> rcases hfin2 (x 1) with h1 | h1 <;>
      rcases hfin2 (x 2) with h2 | h2 <;> simp [diagTensorThree_apply, e₀, e₁, h0, h1, h2]
  have hle : Function.partitionRank (diagTensorThree 2 F) ≤ 2 := by
    rw [Function.partitionRank_le_iff (by decide : 2 ≤ Fintype.card (Fin 3)),
      hasPartitionRankLe_fin_iff (by decide : 2 ≤ 3)]
    exact ⟨![e₀, e₁], fun j ↦ by fin_cases j <;> assumption, by simp [hsum, Fin.sum_univ_two]⟩
  have hnot_zero : Function.partitionRank (diagTensorThree 2 F) ≠ 0 := by
    intro h0
    have hz : diagTensorThree 2 F = 0 :=
      hasPartitionRankLe_zero_iff.mp
        ((Function.partitionRank_le_iff (by decide : 2 ≤ Fintype.card (Fin 3))).mp h0.le)
    have hval := congrFun hz (fun _ ↦ 0)
    simp [diagTensorThree_apply] at hval
  have hnot_one : Function.partitionRank (diagTensorThree 2 F) ≠ 1 := by
    intro h1
    obtain ⟨f, hf, hT⟩ := (hasPartitionRankLe_fin_iff (by decide : 2 ≤ 3)).mp
      ((Function.partitionRank_le_iff (by decide : 2 ≤ Fintype.card (Fin 3))).mp h1.le)
    have hpr1 : Function.IsPartitionRankOne (diagTensorThree 2 F) := by
      simpa [hT] using hf 0
    obtain ⟨I, ⟨i₀, hi₀⟩, hproper, a, b, hfac⟩ := isPartitionRankOne_fin_iff.mp hpr1
    have hIc : Iᶜ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
      exact hproper hempty
    obtain ⟨j₀, hj₀⟩ := hIc
    have h00 : diagTensorThree 2 F (fun _ ↦ 0) = 1 := by simp [diagTensorThree_apply]
    have h11 : diagTensorThree 2 F (fun _ ↦ 1) = 1 := by simp [diagTensorThree_apply]
    let z : Fin 3 → Fin 2 := fun k ↦ if k ∈ I then 0 else 1
    have hz_eq : diagTensorThree 2 F z = a (fun i ↦ (fun _ : Fin 3 ↦ (0 : Fin 2)) i.val) *
        b (fun j ↦ (fun _ : Fin 3 ↦ (1 : Fin 2)) j.val) := by
      rw [hfac z]
      congr 1
      · exact congrArg a (funext fun i ↦ by simp [z, i.property])
      · exact congrArg b (funext fun j ↦ by simp [z, Finset.mem_compl.mp j.property])
    have ha0 : a (fun i ↦ (fun _ : Fin 3 ↦ (0 : Fin 2)) i.val) ≠ 0 := by
      intro h0
      rw [hfac (fun _ ↦ 0), h0, zero_mul] at h00
      exact zero_ne_one h00
    have hb1 : b (fun j ↦ (fun _ : Fin 3 ↦ (1 : Fin 2)) j.val) ≠ 0 := by
      intro h0
      rw [hfac (fun _ ↦ 1), h0, mul_zero] at h11
      exact zero_ne_one h11
    have hz_ne : diagTensorThree 2 F z ≠ 0 := hz_eq ▸ mul_ne_zero ha0 hb1
    have hzi : z i₀ = 0 := by simp [z, hi₀]
    have hzj : z j₀ = 1 := by simp [z, Finset.mem_compl.mp hj₀]
    have h01 : diagTensorThree 2 F z = 0 := by
      simp only [diagTensorThree_apply]
      rw [ite_eq_right]
      intro ⟨h01', h12'⟩
      have hall : ∀ k l : Fin 3, z k = z l := by
        intro k l; fin_cases k <;> fin_cases l <;> simp_all
      have : (0 : Fin 2) = 1 := hzi.symm.trans ((hall i₀ j₀).trans hzj)
      exact Fin.zero_ne_one this
    exact hz_ne h01
  omega

/-- Over any finite field $F$, the `2 × 2 × 2` diagonal identity tensor has bias
`((2 * |F| - 1) ^ 2) / |F| ^ 4 > |F| ^ (-2)` and hence `piAnalyticRank < 2`. -/
theorem piAnalyticRank_diagTensorThree_two_lt_two (F : Type u) [Field F] [Fintype F] :
    piAnalyticRank (diagTensorThree 2 F) < 2 := by
  classical
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hml (u v w : Fin 2 → F) :
      toMultilinearMap (diagTensorThree 2 F) ![u, v, w] =
        u 0 * (v 0 * w 0) + u 1 * (v 1 * w 1) := by
    rw [toMultilinearMap_apply]
    have hsum : (∑ idx : Fin 3 → Fin 2, diagTensorThree 2 F idx *
          ∏ i : Fin 3, ![u, v, w] i (idx i)) =
        (∑ idx ∈ ({(fun _ ↦ 0), (fun _ ↦ 1)} : Finset (Fin 3 → Fin 2)),
          diagTensorThree 2 F idx * ∏ i : Fin 3, ![u, v, w] i (idx i)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx ↦ ?_).symm
      have hne : ¬ (idx 0 = idx 1 ∧ idx 1 = idx 2) := by
        intro ⟨h01, h12⟩
        apply hidx
        rcases hfin2 (idx 0) with h0 | h0
        · simp only [Finset.mem_insert, Finset.mem_singleton]; left
          ext k; fin_cases k <;> simp [h0, ← h01, ← h12]
        · simp only [Finset.mem_insert, Finset.mem_singleton]; right
          ext k; fin_cases k <;> simp [h0, ← h01, ← h12]
      simp [diagTensorThree_apply, hne]
    rw [hsum, Finset.sum_pair (by decide)]
    simp [diagTensorThree_apply, Fin.prod_univ_three, mul_assoc]
  have hzero (x : ∀ i : Fin 2, Fin 2 → F) :
      (∀ u : Fin 2 → F,
        toMultilinearMap (diagTensorThree 2 F)
          (Fin.cons (α := fun i : Fin 3 ↦ Fin 2 → F) u x) = 0) ↔
        x 0 0 * x 1 0 = 0 ∧ x 0 1 * x 1 1 = 0 := by
    have hcons (u : Fin 2 → F) :
        Fin.cons (α := fun i : Fin 3 ↦ Fin 2 → F) u x = ![u, x 0, x 1] := by
      ext i; fin_cases i <;> rfl
    simp_rw [hcons, hml]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h ![1, 0]
      · simpa using h ![0, 1]
    · intro ⟨h0, h1⟩ u
      simp [h0, h1]
  have hpair_card :
      (Finset.univ.filter (fun p : F × F ↦ p.1 * p.2 = 0)).card = 2 * Fintype.card F - 1 := by
    have hpart : Finset.univ.filter (fun p : F × F ↦ p.1 * p.2 = 0) =
        ({0} ×ˢ Finset.univ) ∪ (Finset.univ.erase 0 ×ˢ {0}) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mul_eq_zero, Finset.mem_union,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, ne_eq]
      tauto
    have hdisj : Disjoint ({(0 : F)} ×ˢ (Finset.univ : Finset F))
        (Finset.univ.erase (0 : F) ×ˢ {(0 : F)}) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hab1 hab2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, ne_eq] at hab1 hab2
      exact hab2.1.1 hab1.1
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_singleton, Finset.card_univ, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ, one_mul, mul_one]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  have hcard_sol :
      Nat.card { x : ∀ i : Fin 2, Fin 2 → F //
        ∀ u : Fin 2 → F,
          toMultilinearMap (diagTensorThree 2 F)
            (Fin.cons (α := fun i : Fin 3 ↦ Fin 2 → F) u x) = 0 } =
        (2 * Fintype.card F - 1) ^ 2 := by
    rw [Nat.card_eq_fintype_card]
    let e : (∀ i : Fin 2, Fin 2 → F) ≃ ((F × F) × (F × F)) :=
      { toFun := fun x ↦ ((x 0 0, x 1 0), (x 0 1, x 1 1))
        invFun := fun p i j ↦
          if i = 0 then (if j = 0 then p.1.1 else p.2.1)
          else (if j = 0 then p.1.2 else p.2.2)
        left_inv := fun x ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    let Z := Finset.univ.filter (fun p : F × F ↦ p.1 * p.2 = 0)
    have hcard_eq : Fintype.card { x : ∀ i : Fin 2, Fin 2 → F //
          ∀ u : Fin 2 → F,
            toMultilinearMap (diagTensorThree 2 F)
              (Fin.cons (α := fun i : Fin 3 ↦ Fin 2 → F) u x) = 0 } =
        Fintype.card (Z × Z) :=
      Fintype.card_congr
        { toFun := fun x ↦
            ⟨⟨(x.val 0 0, x.val 1 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((hzero x.val).mp x.property).1⟩⟩,
             ⟨(x.val 0 1, x.val 1 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((hzero x.val).mp x.property).2⟩⟩⟩
          invFun := fun p ↦
            ⟨e.symm (p.1.val, p.2.val), (hzero (e.symm (p.1.val, p.2.val))).mpr
              ⟨(Finset.mem_filter.mp p.1.property).2, (Finset.mem_filter.mp p.2.property).2⟩⟩
          left_inv := fun x ↦ Subtype.ext (e.left_inv x.val)
          right_inv := fun p ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
    rw [hcard_eq, Fintype.card_prod, Fintype.card_coe, hpair_card, sq]
  have hden_card :
      Nat.card (∀ i : Fin 2, Fin 2 → F) = (Fintype.card F) ^ 4 := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_fun, Fintype.card_fin]
    ring
  have hbias_eq : piTensorBias (diagTensorThree 2 F) =
      ((2 * (Fintype.card F : ℝ) - 1) ^ 2) / (Fintype.card F : ℝ) ^ 4 := by
    rw [piTensorBias_succ, hcard_sol, hden_card]
    have hq2 : 1 ≤ 2 * Fintype.card F := by have := Fintype.card_pos (α := F); omega
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hq2]
    push_cast
    ring
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < Fintype.card F := by linarith
  have hgt_inv_sq : ((Fintype.card F : ℝ) ^ 2)⁻¹ < piTensorBias (diagTensorThree 2 F) := by
    rw [hbias_eq, lt_div_iff₀ (pow_pos hq_pos 4), inv_mul_eq_div, div_lt_iff₀ (pow_pos hq_pos 2)]
    have h2q : (Fintype.card F : ℝ) < 2 * (Fintype.card F : ℝ) - 1 := by linarith
    have hsq : (Fintype.card F : ℝ) ^ 2 < (2 * (Fintype.card F : ℝ) - 1) ^ 2 :=
      pow_lt_pow_left₀ h2q (by linarith) (by norm_num : 2 ≠ 0)
    nlinarith [pow_pos hq_pos 2]
  have hlog : -2 < Real.logb (Fintype.card F : ℝ) (piTensorBias (diagTensorThree 2 F)) := by
    have hpow : -2 = Real.logb (Fintype.card F : ℝ) (((Fintype.card F : ℝ) ^ 2)⁻¹) := by
      rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one hq]; ring
    rw [hpow]
    exact Real.logb_lt_logb hq (inv_pos.mpr (pow_pos hq_pos 2)) hgt_inv_sq
  rw [piAnalyticRank_def]
  linarith

/-- **Failure of linear equality $\mathrm{pr} \le \mathrm{ar}$ at order $3$**: unlike order $2$
where $\mathrm{pr}(T) = \mathrm{ar}(T)$, over every finite field $F$ there exists a $2 \times 2
\times 2$ tensor with `piAnalyticRank T < partitionRank T`. -/
theorem not_partitionRank_le_piAnalyticRank_three (F : Type u) [Field F] [Fintype F] :
    ∃ T : (Fin 3 → Fin 2) → F, piAnalyticRank T < (Function.partitionRank T : ℝ) :=
  ⟨diagTensorThree 2 F,
    (piAnalyticRank_diagTensorThree_two_lt_two F).trans_eq
      (by rw [partitionRank_diagTensorThree_two_eq_two]; norm_num)⟩

end StandardAxiomsCases

/-! ### Janzer–Milićević analytic-to-partition rank theorem -/

section AnalyticToPartitionRank

private lemma exists_extension_degree (d R : ℕ) :
    ∃ s : ℕ, 1 ≤ s ∧ (s ^ (d - 2) * R + 3) ^ (d - 1) * (d - 1) + 1 < 2 ^ s := by
  set k : ℕ := (d - 2) * (d - 1)
  set C : ℕ := (R + 3) ^ (d - 1) * (d - 1) + 1
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ k / (2 : ℝ) ^ n < ((C : ℝ) + 1)⁻¹ :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  let s : ℕ := max N 1
  have hs1 : 1 ≤ s := le_max_right N 1
  have hlt_real : (s : ℝ) ^ k / (2 : ℝ) ^ s < ((C : ℝ) + 1)⁻¹ := hN s (le_max_left N 1)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hCpos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hlt1 : ((C : ℝ) + 1) * (s : ℝ) ^ k < (2 : ℝ) ^ s := by
    rw [div_lt_iff₀ h2pos] at hlt_real
    have hmul := mul_lt_mul_of_pos_left hlt_real hCpos
    rwa [mul_inv_cancel_left₀ hCpos.ne'] at hmul
  have hlt_nat : C * s ^ k < 2 ^ s := by
    have hlt2 : (C : ℝ) * (s : ℝ) ^ k < (2 : ℝ) ^ s := by
      have hsk : (0 : ℝ) ≤ (s : ℝ) ^ k := by positivity
      nlinarith
    exact_mod_cast hlt2
  have hpoly : (s ^ (d - 2) * R + 3) ^ (d - 1) * (d - 1) + 1 ≤ C * s ^ k := by
    have hspow : 1 ≤ s ^ (d - 2) := Nat.one_le_pow (d - 2) s hs1
    have hbase : s ^ (d - 2) * R + 3 ≤ s ^ (d - 2) * (R + 3) := by nlinarith
    have hpow : (s ^ (d - 2) * R + 3) ^ (d - 1) ≤ (s ^ (d - 2) * (R + 3)) ^ (d - 1) :=
      Nat.pow_le_pow_left hbase (d - 1)
    rw [mul_pow, ← pow_mul] at hpow
    have hsk1 : 1 ≤ s ^ k := Nat.one_le_pow k s hs1
    calc (s ^ (d - 2) * R + 3) ^ (d - 1) * (d - 1) + 1
        ≤ s ^ k * (R + 3) ^ (d - 1) * (d - 1) + 1 := by gcongr
      _ ≤ s ^ k * (R + 3) ^ (d - 1) * (d - 1) + s ^ k := by omega
      _ = C * s ^ k := by simp only [C]; ring
  exact ⟨s, hs1, hpoly.trans_lt hlt_nat⟩

/-- **Janzer (2020), Theorem 1.10 / Milićević (2019), Theorem 3**: for every tensor order
`d ≥ 2` and finite field `F`, there exists a nonnegative monotone function `A : ℝ → ℝ` (depending
only on `d` and `F`) such that `partitionRank T ≤ A (piAnalyticRank T)` for every order-`d` tensor
`T` over `F`. -/
theorem janzer_milicevic_partitionRank_le_of_analyticRank
    {d : ℕ} (hd : 2 ≤ d) (F : Type u) [Field F] [Fintype F] :
    ∃ A : ℝ → ℝ, (∀ r : ℝ, 0 ≤ A r) ∧ Monotone A ∧
      ∀ {X : Fin d → Type v} [∀ i, Fintype (X i)] (T : (∀ i : Fin d, X i) → F),
        (Function.partitionRank T : ℝ) ≤ A (piAnalyticRank T) := by
  let extDeg : ℕ → ℕ := fun R ↦ Classical.choose (exists_extension_degree d R)
  have hextDeg_pos (R : ℕ) : 1 ≤ extDeg R :=
    (Classical.choose_spec (exists_extension_degree d R)).1
  have hextDeg_lt (R : ℕ) :
      (extDeg R ^ (d - 2) * R + 3) ^ (d - 1) * (d - 1) + 1 < 2 ^ extDeg R :=
    (Classical.choose_spec (exists_extension_degree d R)).2
  let rawBound : ℕ → ℕ := fun R ↦
    extDeg R * (2 * (extDeg R ^ (d - 2) * R + 3)) ^ (d - 1)
  let monoBound : ℕ → ℕ := fun R ↦ ∑ m ∈ Finset.range (R + 1), rawBound m
  let A : ℝ → ℝ := fun r ↦ (monoBound (Nat.ceil r) : ℝ)
  refine ⟨A, fun r ↦ Nat.cast_nonneg _, ?_, ?_⟩
  · intro r₁ r₂ hr
    exact Nat.cast_le.mpr <| Finset.sum_le_sum_of_subset
      (Finset.range_mono (Nat.add_le_add_right (Nat.ceil_mono hr) 1))
  · intro X _ T
    set R : ℕ := Nat.ceil (piAnalyticRank T)
    have hR : piAnalyticRank T ≤ (R : ℝ) := Nat.le_ceil (piAnalyticRank T)
    set s : ℕ := extDeg R
    have hs : 1 ≤ s := hextDeg_pos R
    obtain ⟨E, _, _, _, hfin, hcard⟩ := exists_finiteField_extension_card F hs
    have _ : Module.Finite F E := Module.Finite.of_finite
    let T_E : (∀ i : Fin d, X i) → E := fun idx ↦ algebraMap F E (T idx)
    have harE : piAnalyticRank T_E ≤ ((s ^ (d - 2) * R : ℕ) : ℝ) := by
      have h1 := piAnalyticRank_map_algebraMap_le (E := E) hd T
      rw [hfin] at h1
      have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) ^ (d - 2) := by positivity
      calc piAnalyticRank T_E
          ≤ (s : ℝ) ^ (d - 2) * piAnalyticRank T := h1
        _ ≤ (s : ℝ) ^ (d - 2) * (R : ℝ) := mul_le_mul_of_nonneg_left hR hs_nonneg
        _ = ((s ^ (d - 2) * R : ℕ) : ℝ) := by push_cast; ring
    let t : ℕ := s ^ (d - 2) * R + 2
    have ht_gt : piAnalyticRank T_E + 1 < (t : ℝ) := by
      have ht_cast : (t : ℝ) = ((s ^ (d - 2) * R : ℕ) : ℝ) + 2 := by
        simp only [t]; push_cast; ring
      linarith
    have hE_gt : (t + 1) ^ (d - 1) * (d - 1) + 1 < Fintype.card E := by
      have h2le : 2 ≤ Fintype.card F := Fintype.one_lt_card
      have hpow_le : 2 ^ s ≤ Fintype.card E := by
        rw [hcard]
        exact Nat.pow_le_pow_left h2le s
      have ht1 : t + 1 = s ^ (d - 2) * R + 3 := by omega
      rw [ht1]
      exact (hextDeg_lt R).trans_le hpow_le
    have hprE : Function.partitionRank T_E ≤ (2 * (t + 1)) ^ (d - 1) :=
      partitionRank_le_of_largeField_analyticRank hd T_E t ht_gt hE_gt
    have hprF : Function.partitionRank T ≤ rawBound R := by
      have hdesc := partitionRank_le_finrank_mul_map_algebraMap (E := E) hd T
      rw [hfin] at hdesc
      have ht1 : t + 1 = s ^ (d - 2) * R + 3 := by omega
      rw [ht1] at hprE
      exact hdesc.trans (Nat.mul_le_mul_left s hprE)
    have hraw_le : rawBound R ≤ monoBound R :=
      Finset.single_le_sum (f := rawBound) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self R))
    exact Nat.cast_le.mpr (hprF.trans hraw_le)

/-- Nonnegative monotone bounding function `A_{d, F} : ℝ → ℝ` extracted from
`janzer_milicevic_partitionRank_le_of_analyticRank` (independent of the domain universe `v`). -/
noncomputable def janzerMilicevicBound {d : ℕ} (hd : 2 ≤ d) (F : Type u) [Field F] [Fintype F] :
    ℝ → ℝ :=
  Classical.choose (janzer_milicevic_partitionRank_le_of_analyticRank.{u, 0} hd F)

/-- `janzerMilicevicBound` is nonnegative everywhere on `ℝ`. -/
theorem janzerMilicevicBound_nonneg {d : ℕ} (hd : 2 ≤ d) (F : Type u) [Field F] [Fintype F]
    (r : ℝ) : 0 ≤ janzerMilicevicBound hd F r :=
  (Classical.choose_spec (janzer_milicevic_partitionRank_le_of_analyticRank.{u, 0} hd F)).1 r

/-- `janzerMilicevicBound` is monotone nondecreasing on `ℝ`. -/
theorem janzerMilicevicBound_mono {d : ℕ} (hd : 2 ≤ d) (F : Type u) [Field F] [Fintype F] :
    Monotone (janzerMilicevicBound hd F) :=
  (Classical.choose_spec (janzer_milicevic_partitionRank_le_of_analyticRank.{u, 0} hd F)).2.1

private lemma partitionRank_congr_equiv {d : ℕ} {K : Type u} [CommSemiring K]
    {X Y : Fin d → Type*} [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
    (e : ∀ i, X i ≃ Y i) (T : (∀ i, X i) → K) :
    Function.partitionRank (fun y : ∀ i, Y i ↦ T (fun i ↦ (e i).symm (y i))) =
      Function.partitionRank T := by
  refine le_antisymm
    (Function.partitionRank_comp_le T (fun i ↦ (e i).symm)) ?_
  let T' : (∀ i, Y i) → K := fun y ↦ T (fun i ↦ (e i).symm (y i))
  have hback : T = fun x : ∀ i, X i ↦ T' (fun i ↦ e i (x i)) :=
    funext fun x ↦ by simp [T']
  conv_lhs => rw [hback]
  exact Function.partitionRank_comp_le T' (fun i ↦ e i)

private lemma piTensorBias_congr_equiv {d : ℕ} {F : Type u} [Field F] [Finite F]
    {X Y : Fin d → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (e : ∀ i, X i ≃ Y i) (T : (∀ i, X i) → F) :
    piTensorBias (fun y : ∀ i, Y i ↦ T (fun i ↦ (e i).symm (y i))) = piTensorBias T := by
  cases d with
  | zero =>
    classical
    rw [piTensorBias_zero_order, piTensorBias_zero_order]
    have harg : (fun i : Fin 0 ↦ (e i).symm (isEmptyElim i)) =
        (isEmptyElim : ∀ i : Fin 0, X i) := funext fun i ↦ Fin.elim0 i
    change (if T (fun i ↦ (e i).symm (isEmptyElim i)) = 0 then (1 : ℝ) else 0) =
      if T isEmptyElim = 0 then 1 else 0
    rw [harg]
  | succ d' =>
    classical
    let _ : Fintype F := Fintype.ofFinite F
    let T' : (∀ i : Fin (d' + 1), Y i) → F := fun y ↦ T (fun i ↦ (e i).symm (y i))
    let e0 : (Y 0 → F) ≃ (X 0 → F) := Equiv.arrowCongr (e 0).symm (Equiv.refl F)
    let eRest : (∀ i : Fin d', Y i.succ → F) ≃ (∀ i : Fin d', X i.succ → F) :=
      Equiv.piCongrRight fun i ↦ Equiv.arrowCongr (e i.succ).symm (Equiv.refl F)
    have hml : ∀ (u : Y 0 → F) (z : ∀ i : Fin d', Y i.succ → F),
        toMultilinearMap T' (Fin.cons (α := fun i ↦ Y i → F) u z) =
          toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) (e0 u) (eRest z)) := by
      intro u z
      rw [toMultilinearMap_apply, toMultilinearMap_apply]
      let eIdx : (∀ i : Fin (d' + 1), Y i) ≃ (∀ i : Fin (d' + 1), X i) :=
        Equiv.piCongrRight fun i ↦ (e i).symm
      rw [← eIdx.sum_comp]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp only [T', eIdx, Equiv.piCongrRight_apply]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      refine Fin.cases ?_ ?_ i
      · simp [e0]
      · intro j; simp [eRest]
    have hiff : ∀ z : ∀ i : Fin d', Y i.succ → F,
        (∀ u : Y 0 → F, toMultilinearMap T' (Fin.cons (α := fun i ↦ Y i → F) u z) = 0) ↔
          (∀ v : X 0 → F,
            toMultilinearMap T (Fin.cons (α := fun i ↦ X i → F) v (eRest z)) = 0) := fun z ↦ by
      simp_rw [hml]
      refine ⟨fun h v ↦ ?_, fun h u ↦ h (e0 u)⟩
      have hv : e0 (e0.symm v) = v := e0.apply_symm_apply v
      simpa only [hv] using h (e0.symm v)
    rw [piTensorBias_succ, piTensorBias_succ]
    congr 1
    · exact congrArg (Nat.cast : ℕ → ℝ) <| Nat.card_congr
        { toFun := fun z ↦ ⟨eRest z.val, (hiff z.val).mp z.property⟩
          invFun := fun w ↦ ⟨eRest.symm w.val, (hiff (eRest.symm w.val)).mpr (by
            simpa using w.property)⟩
          left_inv := fun z ↦ Subtype.ext (eRest.left_inv z.val)
          right_inv := fun w ↦ Subtype.ext (eRest.right_inv w.val) }
    · exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr eRest)

/-- Every order-`d` tensor (`d ≥ 2`) over a finite field `F` in any domain universe `Type v`
satisfies `partitionRank T ≤ janzerMilicevicBound hd F (piAnalyticRank T)`. -/
theorem partitionRank_le_janzerMilicevicBound {d : ℕ} (hd : 2 ≤ d) (F : Type u) [Field F]
    [Fintype F] {X : Fin d → Type v} [∀ i, Fintype (X i)] (T : (∀ i : Fin d, X i) → F) :
    (Function.partitionRank T : ℝ) ≤ janzerMilicevicBound hd F (piAnalyticRank T) := by
  let e : ∀ i : Fin d, X i ≃ Fin (Fintype.card (X i)) := fun i ↦ Fintype.equivFin (X i)
  let T' : (∀ i : Fin d, Fin (Fintype.card (X i))) → F :=
    fun y ↦ T (fun i ↦ (e i).symm (y i))
  have hpr : Function.partitionRank T' = Function.partitionRank T :=
    partitionRank_congr_equiv e T
  have har : piAnalyticRank T' = piAnalyticRank T := by
    rw [piAnalyticRank_def, piAnalyticRank_def, piTensorBias_congr_equiv e T]
  have hbound :=
    (Classical.choose_spec
      (janzer_milicevic_partitionRank_le_of_analyticRank.{u, 0} hd F)).2.2 T'
  simpa only [janzerMilicevicBound, hpr, har] using hbound

end AnalyticToPartitionRank

end TensorRank

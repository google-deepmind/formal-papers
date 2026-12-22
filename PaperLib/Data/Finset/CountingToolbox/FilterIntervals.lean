/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.Positivity
import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Finset Counting Toolbox: Ordered Pairs, Monotone Maps, Compositions, and Double Counting

This module collects core enumerative and extremal finite-set counting identities, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ordered pairs**: strict, weak, and distinct ordered pairs on linearly ordered `Finset α` and
   `Fin n`, together with the canonical bijection between strict pairs and $2$-element subsets.
2. **Monotone maps**: cardinalities and canonical bijections for strictly increasing maps
   `Fin k ↪o Fin n` and weakly increasing maps `Fin k →o Fin n`.
3. **Compositions**: stars-and-bars enumeration of weak compositions `weakCompositions k n` and
   positive compositions `posCompositions k n` via the prefix-sum bijection with monotone maps.
4. **Surjections**: enumeration of surjective maps `Fin n → Fin k` (and general `α → β`) via
   Stirling numbers of the second kind and the alternating inclusion–exclusion sum.
5. **Generalized pigeonhole**: bounds giving both the ceiling-maximum fiber and floor-minimum
   fiber.
6. **Extended binomial convexity and double counting**: the extended real binomial coefficient
   `chooseReal`, its monotonicity and convexity on $\mathbb{R}$, Jensen's lower bound on sums of
   binomial coefficients, bipartite $r$-star double counting, the Kővári–Sós–Turán convexity
   bound, and the quadratic $r = 2$ cherry bound.

## Main definitions

- `Finset.CountingToolbox.strictPairs`, `Finset.CountingToolbox.weakPairs`: finsets of strictly and
  weakly increasing ordered pairs in a linearly ordered finset `s`.
- `Finset.CountingToolbox.strictPairsEquivPowersetCardTwo`: canonical equivalence between
  `strictPairs s` and `s.powersetCard 2`.
- `Finset.CountingToolbox.strictMonoFinEquivPowersetCard`,
  `Finset.CountingToolbox.monotoneFinEquivStrictMono`: canonical equivalences for strictly and
  weakly increasing maps between finite ordinals.
- `Finset.CountingToolbox.weakCompositions`, `Finset.CountingToolbox.posCompositions`,
  `Finset.CountingToolbox.weakCompositionsEquivMonotone`: finsets of weak and positive
  compositions and the prefix-sum equivalence with `Fin k →o Fin (n + 1)`.
- `Finset.CountingToolbox.chooseReal`: extended real binomial coefficient on $\mathbb{R} \times
  \mathbb{N}$, equal to $0$ on $(-\infty, r - 1]$ for $r \ge 1$.

## Main results

- `Finset.CountingToolbox.card_strictPairs_finset`, `Finset.CountingToolbox.card_weakPairs_finset`,
  `Finset.CountingToolbox.card_distinctPairs_finset`: ordered pair counts on finite sets and
  intervals.
- `Finset.CountingToolbox.card_strictMono_fin_to_fin`,
  `Finset.CountingToolbox.card_monotone_fin_to_fin`: counts of strictly and weakly monotone maps
  between finite ordinals.
- `Finset.CountingToolbox.card_stars_and_bars`, `Finset.CountingToolbox.card_posCompositions`:
  stars-and-bars composition counts.
- `Finset.CountingToolbox.card_surjective_fin`,
  `Finset.CountingToolbox.card_surjective_fin_eq_alternating_sum`,
  `Finset.CountingToolbox.card_surjective_eq_alternating_sum`: surjection enumeration via Stirling
  numbers and inclusion–exclusion.
- `Finset.CountingToolbox.exists_fiber_ge_ceil_div`,
  `Finset.CountingToolbox.exists_fiber_le_floor_div`,
  `Finset.CountingToolbox.generalized_pigeonhole_exists`,
  `Finset.CountingToolbox.generalized_pigeonhole_fintype`: two-sided generalized pigeonhole
  principle.
- `Finset.CountingToolbox.monotone_chooseReal`, `Finset.CountingToolbox.convexOn_chooseReal`,
  `Finset.CountingToolbox.sum_choose_ge_mul_chooseReal_avg`,
  `Finset.CountingToolbox.sum_choose_bipartite_eq_sum_powersetCard`,
  `Finset.CountingToolbox.cauchy_schwarz_double_count`,
  `Finset.CountingToolbox.kovari_sos_turan_double_count`,
  `Finset.CountingToolbox.sq_sum_le_card_mul_sum_sq`,
  `Finset.CountingToolbox.cauchy_schwarz_cherry_two`: extended binomial convexity and
  Kővári–Sós–Turán / Cauchy–Schwarz bipartite double-counting bounds.

## References

- R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
- T. Kővári, V. T. Sós, and P. Turán, "On a problem of K. Zarankiewicz", *Colloquium
  Mathematicum* **3** (1954), 50–57, doi:10.4064/cm-3-1-50-57.
- B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*, Cambridge University Press, 1986, ISBN 0521330599.
- R. L. Graham, D. E. Knuth, and O. Patashnik, *Concrete Mathematics: A Foundation for Computer
  Science*, 2nd ed., Addison-Wesley, 1994, ISBN 978-0-201-55802-9.
* Jiawen Shan, Dancheng Lu, *Regularity of powers of path ideals of line graphs*,
  arXiv:2305.00670 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Finset.CountingToolbox

/-! ### 1. Strict, weak, and distinct ordered pairs -/

section OrderedPairs

variable {α : Type*}

/-- The finset of strictly increasing ordered pairs `(a, b)` with `a, b ∈ s` and `a < b`. -/
def strictPairs [LinearOrder α] (s : Finset α) : Finset (α × α) :=
  (s ×ˢ s).filter fun p ↦ p.1 < p.2

/-- Definitional expansion of `strictPairs`. -/
theorem strictPairs_def [LinearOrder α] (s : Finset α) :
    strictPairs s = (s ×ˢ s).filter fun p ↦ p.1 < p.2 := by
  rfl

/-- Membership characterization for `strictPairs`. -/
@[simp, grind =]
theorem mem_strictPairs [LinearOrder α] {s : Finset α} {p : α × α} :
    p ∈ strictPairs s ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 := by
  rw [strictPairs_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The empty finset has no strictly increasing pairs. -/
@[simp]
theorem strictPairs_empty [LinearOrder α] : strictPairs (∅ : Finset α) = ∅ := by
  ext p; simp

/-- A singleton finset has no strictly increasing pairs. -/
@[simp]
theorem strictPairs_singleton [LinearOrder α] (a : α) : strictPairs ({a} : Finset α) = ∅ := by
  ext ⟨x, y⟩; simp only [mem_strictPairs, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨rfl, rfl, hlt⟩; exact hlt.false

private lemma min'_lt_max'_of_card_two [LinearOrder α] {t : Finset α} (ht : #t = 2)
    (hne : t.Nonempty) : t.min' hne < t.max' hne := by
  rcases lt_or_eq_of_le (Finset.min'_le t _ (Finset.max'_mem t hne)) with hlt | heq
  · exact hlt
  · exfalso
    have hsub : t ⊆ {t.min' hne} := fun x hx ↦ by
      rw [Finset.mem_singleton]
      exact le_antisymm ((Finset.le_max' t x hx).trans heq.symm.le) (Finset.min'_le t x hx)
    have hle := Finset.card_le_card hsub
    rw [ht, Finset.card_singleton] at hle; omega

/-- Canonical equivalence between strictly increasing pairs in `s` and $2$-element subsets of
`s`. -/
def strictPairsEquivPowersetCardTwo [LinearOrder α] (s : Finset α) :
    strictPairs s ≃ s.powersetCard 2 where
  toFun p :=
    ⟨{p.val.1, p.val.2}, by
      have hp := mem_strictPairs.mp p.property
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, Finset.card_pair hp.2.2.ne⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hp.1
      · exact Finset.mem_singleton.mp hx' ▸ hp.2.1⟩
  invFun t :=
    let ht := Finset.mem_powersetCard.mp t.property
    let hne : t.val.Nonempty := Finset.card_pos.mp (by rw [ht.2]; decide)
    ⟨(t.val.min' hne, t.val.max' hne), mem_strictPairs.mpr
      ⟨ht.1 (Finset.min'_mem t.val hne), ht.1 (Finset.max'_mem t.val hne),
        min'_lt_max'_of_card_two ht.2 hne⟩⟩
  left_inv p := by
    have hp := mem_strictPairs.mp p.property
    ext
    · refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
        (Finset.le_min' _ (Finset.insert_nonempty _ _) _ fun y hy ↦ ?_)
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_rfl
      · exact Finset.mem_singleton.mp hy' ▸ hp.2.2.le
    · refine le_antisymm (Finset.max'_le _ (Finset.insert_nonempty _ _) _ fun y hy ↦ ?_)
        (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hp.2.2.le
      · exact Finset.mem_singleton.mp hy' ▸ le_rfl
  right_inv t := by
    apply Subtype.ext
    have ht := Finset.mem_powersetCard.mp t.property
    have hne : t.val.Nonempty := Finset.card_pos.mp (by rw [ht.2]; decide)
    have hlt := min'_lt_max'_of_card_two ht.2 hne
    have hsub : ({t.val.min' hne, t.val.max' hne} : Finset α) ⊆ t.val := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.min'_mem t.val hne
      · exact Finset.mem_singleton.mp hy' ▸ Finset.max'_mem t.val hne
    exact Finset.eq_of_subset_of_card_le hsub (by rw [ht.2, Finset.card_pair hlt.ne])

/-- Evaluation of `strictPairsEquivPowersetCardTwo`. -/
@[simp]
theorem strictPairsEquivPowersetCardTwo_apply [LinearOrder α] (s : Finset α)
    (p : strictPairs s) :
    (strictPairsEquivPowersetCardTwo s p : Finset α) = {p.val.1, p.val.2} := by
  rfl

/-- Evaluation of the inverse of `strictPairsEquivPowersetCardTwo`. -/
theorem strictPairsEquivPowersetCardTwo_symm_apply [LinearOrder α] (s : Finset α)
    (t : s.powersetCard 2) (ht : t.val.Nonempty) :
    ((strictPairsEquivPowersetCardTwo s).symm t : α × α) = (t.val.min' ht, t.val.max' ht) := by
  rfl

/-- The number of strictly increasing pairs in a finite linearly ordered set `s` is
`(#s).choose 2`. -/
theorem card_strictPairs_finset [LinearOrder α] (s : Finset α) :
    #(strictPairs s) = (#s).choose 2 := by
  simpa [Finset.card_powersetCard] using Fintype.card_congr (strictPairsEquivPowersetCardTwo s)

/-- Twice the number of strictly increasing pairs in `s` equals the cardinality of `s.offDiag`. -/
theorem two_mul_card_strictPairs_finset [LinearOrder α] (s : Finset α) :
    2 * #(strictPairs s) = #s.offDiag := by
  rw [card_strictPairs_finset, Finset.offDiag_card, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self #s).two_dvd, Nat.mul_sub_left_distrib, mul_one]

/-- The number of strictly increasing pairs in `Fin n × Fin n` is `n.choose 2`. -/
theorem card_strictPairs (n : ℕ) : #{p : Fin n × Fin n | p.1 < p.2} = n.choose 2 := by
  have h : ({p : Fin n × Fin n | p.1 < p.2} : Finset (Fin n × Fin n)) =
      strictPairs (Finset.univ : Finset (Fin n)) := by ext p; simp
  rw [h, card_strictPairs_finset, Finset.card_fin]

/-- The number of strictly increasing pairs in `Finset.Ico a b` is `(b - a).choose 2`. -/
theorem card_strictPairs_Ico (a b : ℕ) :
    #(strictPairs (Finset.Ico a b)) = (b - a).choose 2 := by
  rw [card_strictPairs_finset, Nat.card_Ico]

/-- The number of strictly increasing pairs in `Finset.Icc a b` is `(b + 1 - a).choose 2`. -/
theorem card_strictPairs_Icc (a b : ℕ) :
    #(strictPairs (Finset.Icc a b)) = (b + 1 - a).choose 2 := by
  rw [card_strictPairs_finset, Nat.card_Icc]

/-- The finset of weakly increasing ordered pairs `(a, b)` with `a, b ∈ s` and `a ≤ b`. -/
def weakPairs [LinearOrder α] (s : Finset α) : Finset (α × α) :=
  (s ×ˢ s).filter fun p ↦ p.1 ≤ p.2

/-- Definitional expansion of `weakPairs`. -/
theorem weakPairs_def [LinearOrder α] (s : Finset α) :
    weakPairs s = (s ×ˢ s).filter fun p ↦ p.1 ≤ p.2 := by
  rfl

/-- Membership characterization for `weakPairs`. -/
@[simp, grind =]
theorem mem_weakPairs [LinearOrder α] {s : Finset α} {p : α × α} :
    p ∈ weakPairs s ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≤ p.2 := by
  rw [weakPairs_def, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- The empty finset has no weakly increasing pairs. -/
@[simp]
theorem weakPairs_empty [LinearOrder α] : weakPairs (∅ : Finset α) = ∅ := by
  ext p; simp

/-- A singleton finset `{a}` has the single weakly increasing pair `(a, a)`. -/
@[simp]
theorem weakPairs_singleton [LinearOrder α] (a : α) :
    weakPairs ({a} : Finset α) = {(a, a)} := by
  ext ⟨x, y⟩
  simp only [mem_weakPairs, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, hx.symm ▸ hy.symm ▸ le_rfl⟩⟩

/-- The number of weakly increasing pairs in a finite linearly ordered set `s` is
`(#s + 1).choose 2`. -/
theorem card_weakPairs_finset [LinearOrder α] (s : Finset α) :
    #(weakPairs s) = (#s + 1).choose 2 := by
  have hunion : weakPairs s = strictPairs s ∪ s.diag := by
    ext ⟨x, y⟩
    simp only [mem_weakPairs, Finset.mem_union, mem_strictPairs, Finset.mem_diag]
    refine ⟨fun ⟨hx, hy, hxy⟩ ↦ (lt_or_eq_of_le hxy).imp
      (fun hlt ↦ ⟨hx, hy, hlt⟩) (fun heq ↦ ⟨hx, heq⟩), ?_⟩
    rintro (⟨hx, hy, hlt⟩ | ⟨hx, rfl⟩)
    · exact ⟨hx, hy, hlt.le⟩
    · exact ⟨hx, hx, le_rfl⟩
  have hdisj : Disjoint (strictPairs s) s.diag :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (mem_strictPairs.mp h1).2.2.ne (Finset.mem_diag.mp h2).2
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_strictPairs_finset, Finset.diag_card,
    Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- The number of weakly increasing pairs in `Fin n × Fin n` is `(n + 1).choose 2`. -/
theorem card_weakPairs (n : ℕ) : #{p : Fin n × Fin n | p.1 ≤ p.2} = (n + 1).choose 2 := by
  have h : ({p : Fin n × Fin n | p.1 ≤ p.2} : Finset (Fin n × Fin n)) =
      weakPairs (Finset.univ : Finset (Fin n)) := by ext p; simp
  rw [h, card_weakPairs_finset, Finset.card_fin]

/-- The number of weakly increasing pairs in `Finset.Ico a b` is `(b - a + 1).choose 2`. -/
theorem card_weakPairs_Ico (a b : ℕ) :
    #(weakPairs (Finset.Ico a b)) = (b - a + 1).choose 2 := by
  rw [card_weakPairs_finset, Nat.card_Ico]

/-- The number of ordered pairs of distinct elements in `s` is `#s * (#s - 1)`. -/
theorem card_distinctPairs_finset [DecidableEq α] (s : Finset α) :
    #{p ∈ s ×ˢ s | p.1 ≠ p.2} = #s * (#s - 1) := by
  have h : (s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2) = s.offDiag := by
    ext ⟨x, y⟩; simp [Finset.mem_offDiag, and_assoc]
  rw [h, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]

/-- The number of ordered pairs of distinct elements in `Fin n × Fin n` is `n * (n - 1)`. -/
theorem card_distinctPairs (n : ℕ) : #{p : Fin n × Fin n | p.1 ≠ p.2} = n * (n - 1) := by
  have h : ({p : Fin n × Fin n | p.1 ≠ p.2} : Finset (Fin n × Fin n)) =
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2 := by
    ext p; simp
  rw [h, card_distinctPairs_finset, Finset.card_fin]

end OrderedPairs

/-! ### 2. Strictly and weakly increasing maps between finite ordinals -/

section MonotoneMaps

private lemma orderEmb_val_add_sub_le {k m : ℕ} (g : Fin k ↪o Fin m) {i j : Fin k} (hij : i ≤ j) :
    (g i).val + (j.val - i.val) ≤ (g j).val := by
  have hij' : i.val ≤ j.val := hij
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + d := Nat.exists_eq_add_of_le hij'
  induction d generalizing j with
  | zero =>
    have hjeq : j = i := Fin.ext (by omega)
    subst hjeq; simp
  | succ d ih =>
    let j' : Fin k := ⟨i.val + d, by omega⟩
    have hj'val : j'.val = i.val + d := rfl
    have hstep := ih (Fin.le_def.mpr (by omega)) (by omega) hj'val
    have hlt : (g j').val < (g j).val := g.strictMono (Fin.lt_def.mpr (by omega))
    omega

private lemma val_le_orderEmb_val {k m : ℕ} (g : Fin k ↪o Fin m) (i : Fin k) :
    i.val ≤ (g i).val := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let z : Fin k := ⟨0, hk⟩
  have hz : z.val = 0 := rfl
  have h := orderEmb_val_add_sub_le g (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.val) : z ≤ i)
  omega

/-- Canonical equivalence between strictly increasing maps `Fin k ↪o Fin n` and $k$-element
subsets of `Fin n`. -/
def strictMonoFinEquivPowersetCard (k n : ℕ) :
    (Fin k ↪o Fin n) ≃ (Finset.univ : Finset (Fin n)).powersetCard k where
  toFun f :=
    ⟨Finset.univ.image f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]⟩⟩
  invFun t := t.val.orderEmbOfFin (Finset.mem_powersetCard.mp t.property).2
  left_inv f :=
    (Finset.orderEmbOfFin_unique' _ fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)).symm
  right_inv t := by
    ext x
    have hcard : #t.val = k := (Finset.mem_powersetCard.mp t.property).2
    have hsub : Finset.univ.image (t.val.orderEmbOfFin hcard) ⊆ t.val := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem t.val hcard i
    have heq : Finset.univ.image (t.val.orderEmbOfFin hcard) = t.val :=
      Finset.eq_of_subset_of_card_le hsub <| by
        rw [Finset.card_image_of_injective _ (t.val.orderEmbOfFin hcard).injective,
          Finset.card_fin, hcard]
    change x ∈ Finset.univ.image (t.val.orderEmbOfFin hcard) ↔ x ∈ t.val
    rw [heq]

/-- Evaluation of `strictMonoFinEquivPowersetCard`. -/
@[simp]
theorem strictMonoFinEquivPowersetCard_apply (k n : ℕ) (f : Fin k ↪o Fin n) :
    (strictMonoFinEquivPowersetCard k n f : Finset (Fin n)) = Finset.univ.image f := by
  rfl

/-- Evaluation of the inverse of `strictMonoFinEquivPowersetCard`. -/
@[simp]
theorem strictMonoFinEquivPowersetCard_symm_apply (k n : ℕ)
    (t : (Finset.univ : Finset (Fin n)).powersetCard k) :
    (strictMonoFinEquivPowersetCard k n).symm t =
      t.val.orderEmbOfFin (Finset.mem_powersetCard.mp t.property).2 := by
  rfl

/-- The number of order embeddings `Fin k ↪o Fin n` is `n.choose k`. -/
theorem card_strictMono_fin_to_fin (k n : ℕ) :
    Nat.card (Fin k ↪o Fin n) = n.choose k := by
  rw [Nat.card_congr (strictMonoFinEquivPowersetCard k n), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- The number of strictly increasing functions `Fin k → Fin n` is `n.choose k`. -/
theorem card_filter_strictMono_fin (k n : ℕ) :
    #{f : Fin k → Fin n | StrictMono f} = n.choose k := by
  rw [← card_strictMono_fin_to_fin, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun f ↦ OrderEmbedding.ofStrictMono f.val (Finset.mem_filter.mp f.property).2
      invFun := fun g ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.strictMono⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

/-- Canonical shift equivalence `(Fin k →o Fin n) ≃ (Fin k ↪o Fin (n + k - 1))` sending `f` to
`i ↦ f i + i`, valid for all `k, n : ℕ`. -/
def monotoneFinEquivStrictMono (k n : ℕ) :
    (Fin k →o Fin n) ≃ (Fin k ↪o Fin (n + k - 1)) where
  toFun f :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(f i).val + i.val, by have := (f i).isLt; have := i.isLt; omega⟩)
      (fun i j hij ↦ by
        have hle : (f i).val ≤ (f j).val := f.monotone hij.le
        change (f i).val + i.val < (f j).val + j.val
        omega)
  invFun g :=
    { toFun := fun i ↦
        ⟨(g i).val - i.val, by
          have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
          let last : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩
          have hle := orderEmb_val_add_sub_le g
            (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt) : i ≤ last)
          have hlt : (g i).val + (k - 1 - i.val) < n + k - 1 :=
            Nat.lt_of_le_of_lt (by simpa [last] using hle) (g last).isLt
          have hvi := val_le_orderEmb_val g i
          omega⟩
      monotone' := fun i j hij ↦ by
        have hstep := orderEmb_val_add_sub_le g hij
        have hvi := val_le_orderEmb_val g i
        have hvj := val_le_orderEmb_val g j
        change (g i).val - i.val ≤ (g j).val - j.val
        omega }
  left_inv f := by
    ext i
    change ((f i).val + i.val) - i.val = (f i).val
    omega
  right_inv g := by
    ext i
    have hvi := val_le_orderEmb_val g i
    change ((g i).val - i.val) + i.val = (g i).val
    omega

/-- Evaluation of `monotoneFinEquivStrictMono`. -/
@[simp]
theorem monotoneFinEquivStrictMono_apply (k n : ℕ) (f : Fin k →o Fin n) (i : Fin k) :
    (monotoneFinEquivStrictMono k n f i).val = (f i).val + i.val := by
  rfl

/-- Evaluation of the inverse of `monotoneFinEquivStrictMono`. -/
@[simp]
theorem monotoneFinEquivStrictMono_symm_apply (k n : ℕ)
    (g : Fin k ↪o Fin (n + k - 1)) (i : Fin k) :
    ((monotoneFinEquivStrictMono k n).symm g i).val = (g i).val - i.val := by
  rfl

/-- The number of order homomorphisms `Fin k →o Fin n` is `(n + k - 1).choose k`. -/
theorem card_monotone_fin_to_fin (k n : ℕ) :
    Nat.card (Fin k →o Fin n) = (n + k - 1).choose k := by
  rw [Nat.card_congr (monotoneFinEquivStrictMono k n), card_strictMono_fin_to_fin]

/-- The number of weakly increasing functions `Fin k → Fin n` is `(n + k - 1).choose k`. -/
theorem card_filter_monotone_fin (k n : ℕ) :
    #{f : Fin k → Fin n | Monotone f} = (n + k - 1).choose k := by
  rw [← card_monotone_fin_to_fin, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun f ↦ ⟨f.val, (Finset.mem_filter.mp f.property).2⟩
      invFun := fun g ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.monotone⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ DFunLike.ext _ _ fun _ ↦ rfl }

end MonotoneMaps

/-! ### 3. Stars-and-bars weak and positive compositions -/

section Compositions

/-- The finset of weak compositions of `n` into `k` nonnegative parts `x : Fin k → ℕ` summing
to `n`. -/
def weakCompositions (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter fun x ↦ ∑ i, x i = n

/-- Definitional expansion of `weakCompositions`. -/
theorem weakCompositions_def (k n : ℕ) :
    weakCompositions k n =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (n + 1)).filter fun x ↦ ∑ i, x i = n := by
  rfl

/-- Membership characterization for `weakCompositions`. -/
@[simp, grind =]
theorem mem_weakCompositions {k n : ℕ} {x : Fin k → ℕ} :
    x ∈ weakCompositions k n ↔ ∑ i, x i = n := by
  rw [weakCompositions_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun i ↦ ?_, hsum⟩⟩
  rw [Finset.mem_range]
  have hle : x i ≤ ∑ j, x j :=
    Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma prefixSum_diff_eq {k n : ℕ} (g : Fin k →o Fin (n + 1)) :
    ∀ m (_hm : m ≤ k),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ m),
        ((if h : j.val < k then (g ⟨j.val, h⟩).val else n) -
          (if h : 0 < j.val then (g ⟨j.val - 1, by omega⟩).val else 0)) =
        if h : m < k then (g ⟨m, h⟩).val else n := by
  intro m
  induction m with
  | zero =>
    intro _
    have hfilt : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ 0) =
        {⟨0, Nat.zero_lt_succ k⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Nat.le_zero]
    rw [hfilt, Finset.sum_singleton]
    simp
  | succ m ih =>
    intro hm
    let p : Fin (k + 1) := ⟨m + 1, by omega⟩
    have hsplit : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m + 1) =
        insert p (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, p]
      omega
    have hpnot : p ∉ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ m) := by simp [p]
    rw [hsplit, Finset.sum_insert hpnot, ih (by omega)]
    have hmk : m < k := by omega
    simp only [p, hmk, ↓reduceDIte, Nat.zero_lt_succ, Nat.add_sub_cancel]
    split_ifs with hlt
    · have hle : (g ⟨m, hmk⟩).val ≤ (g ⟨m + 1, hlt⟩).val :=
        g.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ m))
      omega
    · have hle : (g ⟨m, hmk⟩).val ≤ n := Nat.lt_succ_iff.mp (g ⟨m, hmk⟩).isLt
      omega

/-- Prefix-sum equivalence between weak compositions of `n` into `k + 1` parts and weakly
increasing maps `Fin k →o Fin (n + 1)`. -/
def weakCompositionsEquivMonotone (k n : ℕ) :
    weakCompositions (k + 1) n ≃ (Fin k →o Fin (n + 1)) where
  toFun x :=
    { toFun := fun i ↦
        ⟨∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ i.val), x.val j, by
          have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ i.val), x.val j ≤
              ∑ j : Fin (k + 1), x.val j :=
            Finset.sum_le_sum_of_subset (f := x.val) (Finset.filter_subset _ _)
          have hsum := mem_weakCompositions.mp x.property
          omega⟩
      monotone' := fun i₁ i₂ hle ↦
        Finset.sum_le_sum_of_subset (f := x.val) fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact hj.trans hle }
  invFun g :=
    ⟨fun j ↦ (if h : j.val < k then (g ⟨j.val, h⟩).val else n) -
        (if h : 0 < j.val then (g ⟨j.val - 1, by omega⟩).val else 0), by
      rw [mem_weakCompositions]
      have hfilt : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.val ≤ k) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      have h := prefixSum_diff_eq g k le_rfl
      rw [hfilt] at h
      simpa using h⟩
  left_inv x := by
    ext j
    have hsum := mem_weakCompositions.mp x.property
    have hhi : (if h : j.val < k then
        ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) ↦ l.val ≤ j.val), x.val l else n) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) ↦ l.val ≤ j.val), x.val l := by
      split_ifs with h
      · rfl
      · have hfilt : (Finset.univ.filter fun l : Fin (k + 1) ↦ l.val ≤ j.val) = Finset.univ := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
        rw [hfilt, hsum]
    have hlo : (if h : 0 < j.val then
        ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) ↦ l.val ≤ j.val - 1), x.val l else 0) =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) ↦ l.val < j.val), x.val l := by
      split_ifs with h
      · congr 1; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · have hfilt : (Finset.univ.filter fun l : Fin (k + 1) ↦ l.val < j.val) = ∅ := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [hfilt, Finset.sum_empty]
    have hsplit : (Finset.univ.filter fun l : Fin (k + 1) ↦ l.val ≤ j.val) =
        insert j (Finset.univ.filter fun l : Fin (k + 1) ↦ l.val < j.val) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hjnot : j ∉ Finset.univ.filter (fun l : Fin (k + 1) ↦ l.val < j.val) := by simp
    change (if h : j.val < k then
        ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) ↦ l.val ≤ j.val), x.val l else n) -
        (if h : 0 < j.val then
          ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) ↦ l.val ≤ j.val - 1), x.val l else 0) =
              x.val j
    rw [hhi, hlo, hsplit, Finset.sum_insert hjnot, Nat.add_sub_cancel]
  right_inv g := by
    ext i
    simpa [i.isLt] using prefixSum_diff_eq g i.val (Nat.le_of_lt i.isLt)

/-- Evaluation of `weakCompositionsEquivMonotone`. -/
@[simp]
theorem weakCompositionsEquivMonotone_apply (k n : ℕ) (x : weakCompositions (k + 1) n)
    (i : Fin k) :
    (weakCompositionsEquivMonotone k n x i).val =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.val ≤ i.val), x.val j := by
  rfl

/-- Evaluation of the inverse of `weakCompositionsEquivMonotone`. -/
@[simp]
theorem weakCompositionsEquivMonotone_symm_apply (k n : ℕ) (g : Fin k →o Fin (n + 1))
    (j : Fin (k + 1)) :
    ((weakCompositionsEquivMonotone k n).symm g).val j =
      (if h : j.val < k then (g ⟨j.val, h⟩).val else n) -
        (if h : 0 < j.val then (g ⟨j.val - 1, by omega⟩).val else 0) := by
  rfl

/-- Stars-and-bars formula for weak compositions of `n` into `k + 1` parts. -/
theorem card_weakCompositions_succ (k n : ℕ) :
    #(weakCompositions (k + 1) n) = (n + k).choose k := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card,
    Nat.card_congr (weakCompositionsEquivMonotone k n), card_monotone_fin_to_fin]
  have h : n + 1 + k - 1 = n + k := by omega
  rw [h]

/-- There is one weak composition of `0` into `0` parts and none for `n > 0`. -/
theorem card_weakCompositions_zero (n : ℕ) :
    #(weakCompositions 0 n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    have h : weakCompositions 0 0 = {Fin.elim0} := by
      ext x
      simp only [mem_weakCompositions, Finset.univ_eq_empty, Finset.sum_empty,
        Finset.mem_singleton, true_iff]
      exact funext fun i ↦ Fin.elim0 i
    rw [h, Finset.card_singleton]
  · have h : weakCompositions 0 n = ∅ := by
      ext x; simp [Ne.symm hn]
    rw [h, Finset.card_empty]

/-- Stars-and-bars formula for weak compositions of `n` into `k > 0` parts. -/
theorem card_stars_and_bars {k : ℕ} (hk : 0 < k) (n : ℕ) :
    #(weakCompositions k n) = (n + k - 1).choose (k - 1) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa [Nat.add_sub_assoc (Nat.succ_pos k')] using card_weakCompositions_succ k' n

/-- The finset of positive compositions of `n` into `k` strictly positive parts `x : Fin k → ℕ`
summing to `n`. -/
def posCompositions (k n : ℕ) : Finset (Fin k → ℕ) :=
  (weakCompositions k n).filter fun x ↦ ∀ i, 0 < x i

/-- Definitional expansion of `posCompositions`. -/
theorem posCompositions_def (k n : ℕ) :
    posCompositions k n = (weakCompositions k n).filter fun x ↦ ∀ i, 0 < x i := by
  rfl

/-- Membership characterization for `posCompositions`. -/
@[simp, grind =]
theorem mem_posCompositions {k n : ℕ} {x : Fin k → ℕ} :
    x ∈ posCompositions k n ↔ (∑ i, x i = n) ∧ ∀ i, 0 < x i := by
  rw [posCompositions_def, Finset.mem_filter, mem_weakCompositions]

/-- No positive composition of `n` into `k` parts exists when `n < k`. -/
theorem card_posCompositions_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    #(posCompositions k n) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hsum, hpos⟩ := mem_posCompositions.mp hx
  have hle : k ≤ ∑ i : Fin k, x i := by
    calc
      k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, x i := Finset.sum_le_sum fun i _ ↦ hpos i
  omega

/-- Stars-and-bars formula for positive compositions of `n > 0` into `k > 0` parts. -/
theorem card_posCompositions {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    #(posCompositions k n) = (n - 1).choose (k - 1) := by
  by_cases hlt : n < k
  · rw [card_posCompositions_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega)]
  · have hkn : k ≤ n := Nat.le_of_not_lt hlt
    have hcard : #(posCompositions k n) = #(weakCompositions k (n - k)) := by
      refine Finset.card_bij (fun x _ i ↦ x i - 1) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hsum, hpos⟩ := mem_posCompositions.mp hx
        rw [mem_weakCompositions]
        have hadd : (∑ i : Fin k, (x i - 1)) + k = n := by
          calc
            (∑ i : Fin k, (x i - 1)) + k
                = (∑ i : Fin k, (x i - 1)) + ∑ _i : Fin k, 1 := by simp
            _ = ∑ i : Fin k, (x i - 1 + 1) := Finset.sum_add_distrib.symm
            _ = ∑ i : Fin k, x i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
            _ = n := hsum
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have hpos₁ := (mem_posCompositions.mp hx₁).2
        have hpos₂ := (mem_posCompositions.mp hx₂).2
        ext i
        have hi := congr_fun heq i
        have h1 := hpos₁ i; have h2 := hpos₂ i
        omega
      · intro y hy
        refine ⟨fun i ↦ y i + 1, mem_posCompositions.mpr ⟨?_, fun _ ↦ Nat.succ_pos _⟩,
          by ext i; simp⟩
        rw [Finset.sum_add_distrib, mem_weakCompositions.mp hy]
        simp [Nat.sub_add_cancel hkn]
    rw [hcard, card_stars_and_bars hk (n - k)]
    have hsub : n - k + k - 1 = n - 1 := by omega
    rw [hsub]

end Compositions

/-! ### 4. Surjective maps and the Stirling inclusion–exclusion formula -/

section Surjections

/-- The number of surjective maps `Fin n → Fin k` equals `k! * S(n, k)`. -/
theorem card_surjective_fin (n k : ℕ) :
    #{f : Fin n → Fin k | Function.Surjective f} = k.factorial * n.stirlingSecond k := by
  simpa using Finset.card_filter_surjective (α := Fin n) (β := Fin k)

/-- Inclusion–exclusion alternating sum formula for surjective maps `Fin n → Fin k`. -/
theorem card_surjective_fin_eq_alternating_sum (n k : ℕ) :
    ((#{f : Fin n → Fin k | Function.Surjective f} : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n := by
  rw [card_surjective_fin, Nat.factorial_mul_stirlingSecond_eq_alternating_sum]

/-- Inclusion–exclusion alternating sum formula for surjective maps between general finite types. -/
theorem card_surjective_eq_alternating_sum {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] :
    ((#{f : α → β | Function.Surjective f} : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (Fintype.card β + 1),
        (-1 : ℤ) ^ (Fintype.card β - j) *
          ((Fintype.card β).choose j : ℤ) * (j : ℤ) ^ Fintype.card α := by
  rw [Finset.card_filter_surjective, Nat.factorial_mul_stirlingSecond_eq_alternating_sum]

end Surjections

/-! ### 5. Generalized pigeonhole principle -/

section Pigeonhole

/-- Generalized pigeonhole principle (maximum fiber): for `f : s → t` with `t` nonempty, some
fiber has cardinality at least `⌈#s / #t⌉ = (#s + #t - 1) / #t`. -/
theorem exists_fiber_ge_ceil_div {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty) :
    ∃ y ∈ t, (#s + #t - 1) / #t ≤ #{x ∈ s | f x = y} := by
  have htpos : 0 < #t := Finset.card_pos.mpr ht
  by_cases hs : #s = 0
  · obtain ⟨y, hy⟩ := ht
    refine ⟨y, hy, ?_⟩
    rw [hs, zero_add, Nat.div_eq_of_lt (by omega)]
    exact Nat.zero_le _
  · by_contra hcontra
    push Not at hcontra
    set m := (#s + #t - 1) / #t with hm_def
    have hmpos : 1 ≤ m := Nat.div_pos (by omega) htpos
    have hsum_le : ∑ y ∈ t, #{x ∈ s | f x = y} ≤ #t * (m - 1) := by
      calc
        ∑ y ∈ t, #{x ∈ s | f x = y}
            ≤ ∑ _y ∈ t, (m - 1) := Finset.sum_le_sum fun y hy ↦ Nat.le_sub_one_of_lt (hcontra y hy)
        _ = #t * (m - 1) := by simp
    have hsum_eq : ∑ y ∈ t, #{x ∈ s | f x = y} = #s := (Finset.card_eq_sum_card_fiberwise hf).symm
    have hlt_s : #t * (m - 1) < #s := by
      have hdiv : #t * m + (#s + #t - 1) % #t = #s + #t - 1 := by
        rw [hm_def]; exact Nat.div_add_mod (#s + #t - 1) #t
      have hmul : #t * (m - 1) + #t = #t * m := by
        rw [Nat.mul_sub_left_distrib, mul_one,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right #t hmpos)]
      have hlt_add : #t * (m - 1) + #t < #s + #t := by
        calc
          #t * (m - 1) + #t = #t * m := hmul
          _ ≤ #t * m + (#s + #t - 1) % #t := Nat.le_add_right _ _
          _ = #s + #t - 1 := hdiv
          _ < #s + #t := Nat.sub_lt (Nat.add_pos_right #s htpos) Nat.zero_lt_one
      exact Nat.add_lt_add_iff_right.mp hlt_add
    exact (Nat.not_lt_of_ge (hsum_eq ▸ hsum_le)) hlt_s

/-- Generalized pigeonhole principle (minimum fiber): for `f : s → t` with `t` nonempty, some
fiber has cardinality at most `⌊#s / #t⌋ = #s / #t`. -/
theorem exists_fiber_le_floor_div {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty) :
    ∃ z ∈ t, #{x ∈ s | f x = z} ≤ #s / #t := by
  have htpos : 0 < #t := Finset.card_pos.mpr ht
  by_contra hcontra
  push Not at hcontra
  have hsum_ge : #t * (#s / #t + 1) ≤ ∑ z ∈ t, #{x ∈ s | f x = z} := by
    calc
      #t * (#s / #t + 1) = ∑ _z ∈ t, (#s / #t + 1) := by simp
      _ ≤ ∑ z ∈ t, #{x ∈ s | f x = z} := Finset.sum_le_sum fun z hz ↦ hcontra z hz
  have hsum_eq : ∑ z ∈ t, #{x ∈ s | f x = z} = #s := (Finset.card_eq_sum_card_fiberwise hf).symm
  have hlt_s : #s < #t * (#s / #t + 1) := by
    have hdiv := Nat.div_add_mod #s #t
    have hmod : #s % #t < #t := Nat.mod_lt #s htpos
    calc
      #s = #t * (#s / #t) + #s % #t := hdiv.symm
      _ < #t * (#s / #t) + #t := Nat.add_lt_add_left hmod _
      _ = #t * (#s / #t + 1) := by rw [Nat.mul_add, mul_one]
  exact (Nat.not_lt_of_ge (hsum_eq ▸ hsum_ge)) hlt_s

/-- Combined generalized pigeonhole principle on finsets giving both a fiber of size at least
`⌈#s / #t⌉` and a fiber of size at most `⌊#s / #t⌋`. -/
theorem generalized_pigeonhole_exists {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) (ht : t.Nonempty) :
    (∃ y ∈ t, (#s + #t - 1) / #t ≤ #{x ∈ s | f x = y}) ∧
      (∃ z ∈ t, #{x ∈ s | f x = z} ≤ #s / #t) :=
  ⟨exists_fiber_ge_ceil_div hf ht, exists_fiber_le_floor_div hf ht⟩

/-- Generalized pigeonhole principle on finite types giving both a fiber of size at least
`⌈card α / card β⌉` and a fiber of size at most `⌊card α / card β⌋`. -/
theorem generalized_pigeonhole_fintype {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Nonempty β] (f : α → β) :
    (∃ y : β, (Fintype.card α + Fintype.card β - 1) / Fintype.card β ≤ #{x : α | f x = y}) ∧
      (∃ z : β, #{x : α | f x = z} ≤ Fintype.card α / Fintype.card β) := by
  have h := generalized_pigeonhole_exists (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset β)) (f := f) (fun _ _ ↦ Finset.mem_univ _) Finset.univ_nonempty
  simpa only [Finset.mem_univ, true_and, Finset.card_univ] using h

end Pigeonhole

/-! ### 6. Extended real binomial coefficient and Kővári–Sós–Turán double counting -/

section DoubleCounting

/-- The extended real binomial coefficient `chooseReal x r`, equal to `1` for `r = 0`, `0` for
`r ≥ 1` and `x ≤ r - 1`, and `∏_{i < r} (x - i) / r!` for `x > r - 1`. -/
noncomputable def chooseReal (x : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 1
  else if x ≤ ((r - 1 : ℕ) : ℝ) then 0
  else (∏ i ∈ Finset.range r, (x - (i : ℝ))) / (r.factorial : ℝ)

/-- Definitional expansion of `chooseReal`. -/
theorem chooseReal_def (x : ℝ) (r : ℕ) :
    chooseReal x r =
      if r = 0 then 1
      else if x ≤ ((r - 1 : ℕ) : ℝ) then 0
      else (∏ i ∈ Finset.range r, (x - (i : ℝ))) / (r.factorial : ℝ) := by
  rfl

/-- At `r = 0`, `chooseReal x 0 = 1`. -/
@[simp]
theorem chooseReal_zero (x : ℝ) : chooseReal x 0 = 1 := by
  rw [chooseReal_def]; simp

/-- At `r = 1`, `chooseReal x 1 = max x 0`. -/
@[simp]
theorem chooseReal_one (x : ℝ) : chooseReal x 1 = max x 0 := by
  rw [chooseReal_def]
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_zero, Finset.prod_range_one, sub_zero,
    Nat.factorial_one, Nat.cast_one, div_one]
  split_ifs with hle
  · exact (max_eq_right hle).symm
  · exact (max_eq_left (le_of_not_ge hle)).symm

/-- For `r > 0` and `x ≤ r - 1`, `chooseReal x r = 0`. -/
theorem chooseReal_of_le {x : ℝ} {r : ℕ} (hr : 0 < r) (hx : x ≤ ((r - 1 : ℕ) : ℝ)) :
    chooseReal x r = 0 := by
  rw [chooseReal_def]
  simp [hr.ne', hx]

private lemma chooseReal_eq_prod_max_div (x : ℝ) {r : ℕ} (hr : 0 < r) :
    chooseReal x r = (∏ i ∈ Finset.range r, max (x - (i : ℝ)) 0) / (r.factorial : ℝ) := by
  rw [chooseReal_def]
  simp only [hr.ne', ↓reduceIte]
  split_ifs with hle
  · symm
    rw [div_eq_zero_iff]
    left
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : r - 1 < r)) ?_
    exact max_eq_right (sub_nonpos.mpr hle)
  · push Not at hle
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hir : (i : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
    exact (max_eq_left (by linarith)).symm

/-- `chooseReal x r` is always nonnegative. -/
theorem chooseReal_nonneg (x : ℝ) (r : ℕ) : 0 ≤ chooseReal x r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [chooseReal_eq_prod_max_div x hr]
    exact div_nonneg (Finset.prod_nonneg fun i _ ↦ le_max_right _ _) (by positivity)

private lemma prod_sub_natCast_eq_descFactorial (n r : ℕ) (h : r ≤ n) :
    ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) = (n.descFactorial r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le h), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (Nat.le_of_succ_le h), mul_comm]

/-- On natural numbers `n`, `chooseReal (n : ℝ) r` agrees with `(n.choose r : ℝ)`. -/
theorem chooseReal_natCast (n r : ℕ) : chooseReal (n : ℝ) r = (n.choose r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · by_cases hlt : n < r
    · have hle : (n : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_sub_one_of_lt hlt
      rw [chooseReal_of_le hr hle, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    · have hrn : r ≤ n := Nat.le_of_not_lt hlt
      have hgt : ¬ ((n : ℝ) ≤ ((r - 1 : ℕ) : ℝ)) := by
        push Not
        exact_mod_cast (by omega : r - 1 < n)
      rw [chooseReal_def]
      simp only [hr.ne', ↓reduceIte, hgt, prod_sub_natCast_eq_descFactorial n r hrn]
      have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
      rw [div_eq_iff hfac, ← Nat.cast_mul, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]

private lemma monotone_prod_max_sub (r : ℕ) :
    Monotone (fun x : ℝ ↦ ∏ i ∈ Finset.range r, max (x - (i : ℝ)) 0) := by
  intro x y hxy
  induction r with
  | zero => simp
  | succ r ih =>
    dsimp only
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact mul_le_mul ih (max_le_max_right 0 (sub_le_sub_right hxy _)) (le_max_right _ _)
      (Finset.prod_nonneg fun i _ ↦ le_max_right _ _)

/-- `chooseReal · r` is monotone on `ℝ` for every `r : ℕ`. -/
theorem monotone_chooseReal (r : ℕ) : Monotone (fun x ↦ chooseReal x r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · intro x y _; simp
  · intro x y hxy
    dsimp only
    rw [chooseReal_eq_prod_max_div x hr, chooseReal_eq_prod_max_div y hr]
    exact div_le_div_of_nonneg_right (monotone_prod_max_sub r hxy) (by positivity)

private lemma convexOn_max_sub (c : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max (x - c) 0) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine max_le ?_
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have hlin : a * x + b * y - c = a * (x - c) + b * (y - c) := by
    calc
      a * x + b * y - c = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
      _ = a * (x - c) + b * (y - c) := by ring
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

private lemma convexOn_prod_max_sub (r : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ ∏ i ∈ Finset.range r, max (x - (i : ℝ)) 0) := by
  induction r with
  | zero =>
    simpa using (convexOn_const (1 : ℝ) convex_univ : ConvexOn ℝ Set.univ fun _ : ℝ ↦ (1 : ℝ))
  | succ r ih =>
    have hfun : (fun x : ℝ ↦ ∏ i ∈ Finset.range (r + 1), max (x - (i : ℝ)) 0) =
        (fun x : ℝ ↦ ∏ i ∈ Finset.range r, max (x - (i : ℝ)) 0) *
          (fun x : ℝ ↦ max (x - (r : ℝ)) 0) := by
      ext x; exact Finset.prod_range_succ _ r
    rw [hfun]
    refine ih.mul (convexOn_max_sub (r : ℝ))
      (fun x _ ↦ Finset.prod_nonneg fun i _ ↦ le_max_right _ _)
      (fun x _ ↦ le_max_right _ _) ?_
    have hmono : Monotone (fun x : ℝ ↦ max (x - (r : ℝ)) 0) :=
      fun _ _ hxy ↦ max_le_max_right 0 (sub_le_sub_right hxy _)
    exact ((monotone_prod_max_sub r).monovary hmono).monovaryOn _

/-- `chooseReal · r` is convex on `ℝ` for every `r : ℕ`. -/
theorem convexOn_chooseReal (r : ℕ) : ConvexOn ℝ Set.univ (fun x ↦ chooseReal x r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa [chooseReal_zero] using
      (convexOn_const (1 : ℝ) convex_univ : ConvexOn ℝ Set.univ fun _ : ℝ ↦ (1 : ℝ))
  · have hfun : (fun x : ℝ ↦ chooseReal x r) =
        fun x ↦ ((r.factorial : ℝ)⁻¹) • (∏ i ∈ Finset.range r, max (x - (i : ℝ)) 0) := by
      ext x
      rw [chooseReal_eq_prod_max_div x hr, smul_eq_mul, div_eq_inv_mul]
    rw [hfun]
    exact (convexOn_prod_max_sub r).smul (by positivity)

/-- Jensen lower bound for sums of binomial coefficients: for any nonempty `B` and `d : β → ℕ`,
`#B * chooseReal (avg d) r ≤ ∑ b ∈ B, (d b).choose r`. -/
theorem sum_choose_ge_mul_chooseReal_avg {β : Type*} (B : Finset β) (hB : B.Nonempty)
    (d : β → ℕ) (r : ℕ) :
    (#B : ℝ) * chooseReal ((∑ b ∈ B, (d b : ℝ)) / #B) r ≤
      ∑ b ∈ B, ((d b).choose r : ℝ) := by
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hBne : (#B : ℝ) ≠ 0 := hBpos.ne'
  have hjensen := (convexOn_chooseReal r).map_sum_le (t := B)
    (w := fun _ ↦ (#B : ℝ)⁻¹) (p := fun b ↦ (d b : ℝ))
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hBne])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, ← Finset.mul_sum, inv_mul_eq_div] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hBpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hBne, one_mul] at hmul
  simpa only [chooseReal_natCast] using hmul

/-- Bipartite $r$-star double-counting identity: summing `d(b).choose r` over `b ∈ B` equals
summing the common-neighborhood sizes of $r$-subsets `S ⊆ A`. -/
theorem sum_choose_bipartite_eq_sum_powersetCard {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] (r : ℕ) :
    ∑ b ∈ B, (#(A.filter fun a ↦ R a b)).choose r =
      ∑ S ∈ A.powersetCard r, #(B.filter fun b ↦ ∀ a ∈ S, R a b) := by
  have hfilter : ∀ b ∈ B,
      ((A.filter fun a ↦ R a b).powersetCard r) =
        (A.powersetCard r).filter fun S ↦ ∀ a ∈ S, R a b := by
    intro b _
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    exact ⟨fun ⟨hsub, hcard⟩ ↦ ⟨⟨fun a ha ↦ (hsub ha).1, hcard⟩, fun a ha ↦ (hsub ha).2⟩,
      fun ⟨⟨hsub, hcard⟩, hR⟩ ↦ ⟨fun a ha ↦ ⟨hsub ha, hR a ha⟩, hcard⟩⟩
  calc
    ∑ b ∈ B, (#(A.filter fun a ↦ R a b)).choose r
        = ∑ b ∈ B, #((A.filter fun a ↦ R a b).powersetCard r) := by
          simp only [Finset.card_powersetCard]
    _ = ∑ b ∈ B, #((A.powersetCard r).filter fun S ↦ ∀ a ∈ S, R a b) :=
          Finset.sum_congr rfl fun b hb ↦ by rw [hfilter b hb]
    _ = ∑ b ∈ B, ∑ S ∈ A.powersetCard r, if ∀ a ∈ S, R a b then 1 else 0 := by
          simp only [Finset.card_filter]
    _ = ∑ S ∈ A.powersetCard r, ∑ b ∈ B, if ∀ a ∈ S, R a b then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ S ∈ A.powersetCard r, #(B.filter fun b ↦ ∀ a ∈ S, R a b) := by
          simp only [Finset.card_filter]

/-- Convexity lower bound on the sum of degree-$r$ binomial coefficients in a bipartite relation
`R ⊆ A × B`. -/
theorem cauchy_schwarz_double_count {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] (hB : B.Nonempty) (r : ℕ) :
    (#B : ℝ) * chooseReal ((∑ b ∈ B, (#(A.filter fun a ↦ R a b) : ℝ)) / #B) r ≤
      ∑ b ∈ B, ((#(A.filter fun a ↦ R a b)).choose r : ℝ) :=
  sum_choose_ge_mul_chooseReal_avg B hB (fun b ↦ #(A.filter fun a ↦ R a b)) r

/-- Kővári–Sós–Turán double-counting inequality lower-bounding the total number of $r$-stars
(common-neighborhood counts over $r$-subsets of `A`) by `#B * chooseReal (avg deg) r`. -/
theorem kovari_sos_turan_double_count {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] (hB : B.Nonempty) (r : ℕ) :
    (#B : ℝ) * chooseReal ((∑ b ∈ B, (#(A.filter fun a ↦ R a b) : ℝ)) / #B) r ≤
      ∑ S ∈ A.powersetCard r, (#(B.filter fun b ↦ ∀ a ∈ S, R a b) : ℝ) := by
  have h := cauchy_schwarz_double_count A B R hB r
  have hcast : (∑ b ∈ B, ((#(A.filter fun a ↦ R a b)).choose r : ℝ)) =
      ∑ S ∈ A.powersetCard r, (#(B.filter fun b ↦ ∀ a ∈ S, R a b) : ℝ) := by
    exact_mod_cast sum_choose_bipartite_eq_sum_powersetCard A B R r
  rwa [hcast] at h

/-- Discrete Cauchy–Schwarz inequality for natural-number weights:
`(∑ b ∈ B, d b)^2 ≤ #B * ∑ b ∈ B, (d b)^2`. -/
theorem sq_sum_le_card_mul_sum_sq {β : Type*} (B : Finset β) (d : β → ℕ) :
    (∑ b ∈ B, d b) ^ 2 ≤ #B * ∑ b ∈ B, (d b) ^ 2 := by
  have hz := Finset.sum_mul_sq_le_sq_mul_sq B (fun _ ↦ (1 : ℤ)) (fun b ↦ (d b : ℤ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hz
  exact_mod_cast hz

/-- Explicit quadratic `r = 2` Cauchy–Schwarz cherry double-counting inequality in `ℕ`:
`E^2 ≤ #B * E + 2 * #B * ∑_{S ∈ A^(2)} d(S)`. -/
theorem cauchy_schwarz_cherry_two {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] :
    (∑ b ∈ B, #(A.filter fun a ↦ R a b)) ^ 2 ≤
      #B * (∑ b ∈ B, #(A.filter fun a ↦ R a b)) +
        2 * #B * ∑ S ∈ A.powersetCard 2, #(B.filter fun b ↦ ∀ a ∈ S, R a b) := by
  set d : β → ℕ := fun b ↦ #(A.filter fun a ↦ R a b)
  have hsq : ∀ b ∈ B, (d b) ^ 2 = d b + 2 * (d b).choose 2 := fun b _ ↦ by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (d b)).two_dvd,
      Nat.mul_sub_left_distrib, mul_one, sq]
    have hle : d b ≤ d b * d b := Nat.le_mul_self (d b)
    omega
  calc
    (∑ b ∈ B, d b) ^ 2 ≤ #B * ∑ b ∈ B, (d b) ^ 2 := sq_sum_le_card_mul_sum_sq B d
    _ = #B * ∑ b ∈ B, (d b + 2 * (d b).choose 2) := by rw [Finset.sum_congr rfl hsq]
    _ = #B * (∑ b ∈ B, d b) + 2 * #B * ∑ b ∈ B, (d b).choose 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ = #B * (∑ b ∈ B, d b) +
          2 * #B * ∑ S ∈ A.powersetCard 2, #(B.filter fun b ↦ ∀ a ∈ S, R a b) := by
          rw [sum_choose_bipartite_eq_sum_powersetCard A B R 2]

end DoubleCounting

/-! ### 7. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete witness on `Fin 5`: `10` strict pairs, `15` weak pairs, and `20` distinct pairs. -/
theorem witness_pairs_fin_five :
    #{p : Fin 5 × Fin 5 | p.1 < p.2} = 10 ∧
      #{p : Fin 5 × Fin 5 | p.1 ≤ p.2} = 15 ∧
      #{p : Fin 5 × Fin 5 | p.1 ≠ p.2} = 20 := by
  rw [card_strictPairs, card_weakPairs, card_distinctPairs]
  decide

/-- Concrete witness for monotone maps: `10` strictly increasing maps `Fin 2 → Fin 5` and `10`
weakly increasing maps `Fin 2 → Fin 4`. -/
theorem witness_mono_fin :
    #{f : Fin 2 → Fin 5 | StrictMono f} = 10 ∧
      #{f : Fin 2 → Fin 4 | Monotone f} = 10 := by
  rw [card_filter_strictMono_fin, card_filter_monotone_fin]
  decide

/-- Concrete witness for compositions: `15` weak compositions of `4` into `3` parts and `6`
positive compositions of `5` into `3` parts. -/
theorem witness_compositions :
    #(weakCompositions 3 4) = 15 ∧ #(posCompositions 3 5) = 6 := by
  rw [card_stars_and_bars (by decide : 0 < 3), card_posCompositions (by decide) (by decide)]
  decide

/-- Concrete witness for surjections: `14` surjective maps `Fin 4 → Fin 2`. -/
theorem witness_surjective_fin_four_two :
    #{f : Fin 4 → Fin 2 | Function.Surjective f} = 14 := by
  rw [card_surjective_fin]
  decide

/-- Sharpness witness for the generalized pigeonhole bounds on `Fin 7 → Fin 3`: the map
`x ↦ x mod 3` attains both `⌈7 / 3⌉ = 3` (maximum fiber) and `⌊7 / 3⌋ = 2` (minimum fiber). -/
theorem witness_pigeonhole_fin_seven_three :
    ∃ f : Fin 7 → Fin 3,
      (∀ y : Fin 3, #{x : Fin 7 | f x = y} ≤ 3) ∧
      (∃ y : Fin 3, 3 ≤ #{x : Fin 7 | f x = y}) ∧
      (∀ z : Fin 3, 2 ≤ #{x : Fin 7 | f x = z}) ∧
      (∃ z : Fin 3, #{x : Fin 7 | f x = z} ≤ 2) := by
  refine ⟨fun x ↦ ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Regular bipartite equality witness for `cauchy_schwarz_double_count` and
`kovari_sos_turan_double_count` on the complete bipartite relation `K_{4, 3}` with `r = 2`,
where all three expressions equal `18`. -/
theorem witness_cauchy_schwarz_double_count_eq :
    let A : Finset (Fin 4) := Finset.univ
    let B : Finset (Fin 3) := Finset.univ
    let R : Fin 4 → Fin 3 → Prop := fun _ _ ↦ True
    (#B : ℝ) * chooseReal ((∑ b ∈ B, (#(A.filter fun a ↦ R a b) : ℝ)) / #B) 2 = 18 ∧
      (∑ b ∈ B, ((#(A.filter fun a ↦ R a b)).choose 2 : ℝ)) = 18 ∧
      (∑ S ∈ A.powersetCard 2, (#(B.filter fun b ↦ ∀ a ∈ S, R a b) : ℝ)) = 18 := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have h1 : (3 : ℝ) * chooseReal ((3 * (4 : ℝ)) / 3) 2 = 18 := by
    have hdiv : (3 * (4 : ℝ)) / 3 = (4 : ℕ) := by norm_num
    rw [hdiv, chooseReal_natCast, hc42]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simpa [Finset.sum_const] using h1
  · simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin, hc42, Finset.sum_const,
      nsmul_eq_mul]
    norm_num
  · dsimp only
    simp only [implies_true, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, Finset.card_powersetCard, hc42, nsmul_eq_mul]
    norm_num

end Witnesses

end Finset.CountingToolbox

module

public import PaperLib.Combinatorics.ExtremalGraphTheory.KomlosFractional
public import PaperLib.Combinatorics.OrderedGraph.IntervalColoring
public import PaperLib.Combinatorics.OrderedGraph.Tiling
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
import PaperLib.Combinatorics.ExtremalGraphTheory.KomlosTiling
import PaperLib.Combinatorics.Regularity.MultipartiteDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Balogh–Li–Treglown Ordered Absorbing Theorem
Proves `SimpleGraph.blt_ordered_absorbing` on canonical `SimpleGraph (Fin n)` carriers: for every
ordered graph `H` on `Fin h` (`1 ≤ h`) and `η > 0`, there exist `n₀ : ℕ` and `0 < ν ≤ η` such that
every `G` on `Fin n` (`n ≥ n₀`) with `δ(G) ≥ (1 - 1 / χ_<(H) + η) * n` contains an absorbing set
`Abs` with `#Abs ≤ ν * n` for every disjoint `W` satisfying `h ∣ #W` and `#W ≤ ν ^ 3 * n`, via
multipartite degree regularity (`multipartite_regularity_degree_form`), ordered Key Lemma
(`card_completePartite_orderedSets_ge_of_isUniform`), reduced-graph clique walks, chain
concatenation (`exists_orderedChains_concat`), and `lo_markstrom_ordered_absorbing`.

## Main declarations

* `SimpleGraph.blt_ordered_absorbing`: Balogh–Li–Treglown ordered absorbing theorem.

## Source correspondence

* J. Balogh, L. Li, and A. Treglown, *Tilings in vertex ordered graphs*, J. Combin. Theory Ser. B
  **155** (2022), 171–201 (Theorem 4.1).

## References

* Andrea Freschi, Andrew Treglown, *Dirac-type results for tilings and coverings in ordered
  graphs*, arXiv:2112.02909 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Finset Function
namespace SimpleGraph
/-! ### Section 1: Balogh–Li–Treglown Ordered Absorbing Theorem -/
section BLTAbsorbingHelpers
/-- Partition of a finset `U` with `h ∣ #U` into pairwise-disjoint `h`-element subsets. -/
private lemma exists_finset_partition_card_eq {α : Type*} [DecidableEq α] {h : ℕ}
    (U : Finset α) (hdvd : h ∣ #U) :
    ∃ ℳ : Finset (Finset α), (ℳ : Set (Finset α)).PairwiseDisjoint id ∧
      (∀ S ∈ ℳ, #S = h) ∧ ℳ.biUnion id = U := by
  rcases hdvd with ⟨q, hq⟩
  induction q generalizing U with
  | zero =>
    exact ⟨∅, by simp, by simp, by simp [Finset.card_eq_zero.mp (by simpa using hq)]⟩
  | succ q ih =>
    obtain ⟨S, hSU, hSc⟩ :=
      Finset.exists_subset_card_eq (show h ≤ #U by rw [hq, Nat.mul_succ]; omega)
    obtain ⟨ℳ, hdisj, hcards, hbiU⟩ :=
      ih (U \ S) (by rw [Finset.card_sdiff_of_subset hSU, hq, hSc, Nat.mul_succ]; omega)
    have hS_disj : ∀ T ∈ ℳ, Disjoint S T := fun T hT ↦ Finset.disjoint_left.mpr fun x hxS hxT ↦
      (Finset.mem_sdiff.mp (hbiU ▸ Finset.mem_biUnion.mpr ⟨T, hT, hxT⟩)).2 hxS
    refine ⟨insert S ℳ, fun A hA B hB hne ↦ ?_,
      fun T hT ↦ (Finset.mem_insert.mp hT).elim (fun h ↦ h ▸ hSc) (hcards T),
      by rw [Finset.biUnion_insert, id_eq, hbiU, Finset.union_sdiff_of_subset hSU]⟩
    rcases Finset.mem_insert.mp hA with rfl | hAm <;>
      rcases Finset.mem_insert.mp hB with rfl | hBm <;>
      first | exact (hne rfl).elim | exact hS_disj B hBm | exact (hS_disj A hAm).symm |
        exact hdisj hAm hBm hne

/-- Any vertex set `U` whose cardinality is divisible by `h` admits a perfect ordered `⊥`-tiling. -/
private lemma hasPerfectOrderedTilingOn_bot {h n : ℕ} (G : SimpleGraph (Fin n))
    {U : Finset (Fin n)} (hdvd : h ∣ #U) :
    (⊥ : SimpleGraph (Fin h)).HasPerfectOrderedTilingOn G U := by
  obtain ⟨ℳ, hdisj, hcards, hbiU⟩ := exists_finset_partition_card_eq U hdvd
  refine ⟨ℳ, ⟨hdisj, fun S hS ↦ ?_⟩, hbiU⟩
  have hSc := hcards S hS
  refine ⟨OrderedCopy.ofStrictMono (S.orderEmbOfFin hSc) (S.orderEmbOfFin hSc).strictMono
    (fun h ↦ h.elim), ?_⟩
  ext v; simp only [OrderedCopy.ofStrictMono_apply, Set.mem_range, Finset.mem_coe]
  have hmem : v ∈ S ↔ v ∈ Finset.univ.image (S.orderEmbOfFin hSc) := by
    rw [Finset.image_orderEmbOfFin_univ]
  rw [hmem, Finset.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Nearly balanced consecutive interval partition of `Fin n` into `t` intervals. -/
private def intervalPartition (n t : ℕ) (i : Fin t) : Finset (Fin n) :=
  let q := n / t
  let rem := n % t
  Finset.univ.filter fun v : Fin n ↦
    i.val * q + min i.val rem ≤ v.val ∧ v.val < (i.val + 1) * q + min (i.val + 1) rem

private lemma intervalPartition_strictOrd (n t : ℕ) {i j : Fin t} (hij : i < j)
    {u v : Fin n} (hu : u ∈ intervalPartition n t i) (hv : v ∈ intervalPartition n t j) :
    u < v := by
  simp only [intervalPartition, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hmul : (i.val + 1) * (n / t) ≤ j.val * (n / t) := Nat.mul_le_mul_right _ hij
  have hmin : min (i.val + 1) (n % t) ≤ min j.val (n % t) := min_le_min_right _ hij
  exact Fin.lt_def.mpr (by omega)

private lemma intervalPartition_pairwiseDisjoint (n t : ℕ) :
    (Set.univ : Set (Fin t)).PairwiseDisjoint (intervalPartition n t) := fun i _ j _ hij ↦ by
  change Disjoint _ _; rw [Finset.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact lt_irrefl x (intervalPartition_strictOrd n t hlt hxi hxj)
  · exact lt_irrefl x (intervalPartition_strictOrd n t hgt hxj hxi)

private lemma intervalPartition_biUnion {n t : ℕ} (ht : 0 < t) :
    Finset.univ.biUnion (intervalPartition n t) = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, intervalPartition,
    Finset.mem_filter]
  set q := n / t; set rem := n % t
  have hstart_t : t * q + min t rem = n := by
    rw [min_eq_right (Nat.mod_lt n ht).le]; exact Nat.div_add_mod n t
  let S := Finset.univ.filter fun i : Fin t ↦ i.val * q + min i.val rem ≤ v.val
  have h0 : (⟨0, ht⟩ : Fin t) ∈ S := by simp [S]
  let i₀ := S.max' ⟨⟨0, ht⟩, h0⟩
  refine ⟨i₀, (Finset.mem_filter.mp (Finset.max'_mem S ⟨⟨0, ht⟩, h0⟩)).2, ?_⟩
  by_contra hge; push Not at hge
  by_cases hlast : i₀.val + 1 < t
  · exact not_lt_of_ge (Finset.le_max' S ⟨i₀.val + 1, hlast⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)) (Fin.lt_def.mpr (Nat.lt_succ_self _))
  · have hi₀_eq : i₀.val + 1 = t := by have := i₀.isLt; omega
    rw [hi₀_eq, hstart_t] at hge; exact not_lt_of_ge hge v.isLt

private lemma card_intervalPartition {n t : ℕ} (_ht : 0 < t) (i : Fin t) :
    #(intervalPartition n t i) = n / t + if i.val < n % t then 1 else 0 := by
  set q := n / t; set rem := n % t
  set lo := i.val * q + min i.val rem
  set hi := (i.val + 1) * q + min (i.val + 1) rem
  have hmul_succ : (i.val + 1) * q = i.val * q + q := by rw [Nat.add_mul, one_mul]
  have hlo_le_hi : lo ≤ hi := by
    dsimp only [lo, hi, q, rem]
    rw [hmul_succ]
    exact Nat.add_le_add (Nat.le_add_right _ _) (min_le_min_right _ (Nat.le_succ _))
  have hlen : hi - lo = q + if i.val < rem then 1 else 0 := by
    change ((i.val + 1) * q + min (i.val + 1) rem) - (i.val * q + min i.val rem) = _
    rw [hmul_succ]
    split_ifs with h
    · rw [min_eq_left (by omega : i.val ≤ rem), min_eq_left (by omega : i.val + 1 ≤ rem)]; omega
    · rw [min_eq_right (by omega : rem ≤ i.val), min_eq_right (by omega : rem ≤ i.val + 1)]; omega
  have hhi_le : hi ≤ n := by
    have hdiv : t * q + rem = n := Nat.div_add_mod n t
    have h1 : (i.val + 1) * q ≤ t * q := Nat.mul_le_mul_right q i.isLt
    have h2 : min (i.val + 1) rem ≤ rem := min_le_right _ _
    change (i.val + 1) * q + min (i.val + 1) rem ≤ n; omega
  have hEq : intervalPartition n t i = Finset.univ.map
      ⟨fun k : Fin (hi - lo) ↦
        ⟨lo + k.val, (Nat.add_lt_of_lt_sub' k.isLt).trans_le hhi_le⟩,
        fun _ _ hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)⟩ := by
    ext v; simp only [intervalPartition, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map]
    change (lo ≤ v.val ∧ v.val < hi) ↔ _
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨⟨v.val - lo, by omega⟩, Fin.ext (show lo + (v.val - lo) =
        v.val by omega)⟩,
      fun ⟨k, hk⟩ ↦ by
        have hv : v.val = lo + k.val := (congrArg Fin.val hk).symm
        have hlt : lo + k.val < hi := Nat.add_lt_of_lt_sub' k.isLt
        omega⟩
  rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin, hlen]

/-- Simultaneous slicing + low-degree exception bound: if `(P, Q a)` is `(ε, d)`-regular in `G'`
and `B a ⊆ Q a` has relative size `≥ α_s ≥ ε` for every `a ≠ j`, then all but at most
`r * (ε / α_s) * #P` vertices `y ∈ P` satisfy `#(N_{G'}(y) ∩ B a) ≥ (d - ε - ε / α_s) * #(B a)`
for all `a ≠ j`. -/
private lemma card_filter_forall_degree_ge_of_slicing {V : Type*} [Fintype V] [DecidableEq V]
    {r m : ℕ} {ε d α_s : ℝ} (hε : 0 < ε) (hα : 0 < α_s) (hα1 : α_s ≤ 1) (hεα : ε ≤ α_s)
    (hm : 0 < m) (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (P : Finset V) (Q B : Fin r → Finset V) (j : Fin r)
    (hP_card : #P = m) (hQ_card : ∀ a : Fin r, #(Q a) = m)
    (hPQ_reg : ∀ a : Fin r, a ≠ j → G'.IsUniform ε P (Q a) ∧ d ≤ (G'.edgeDensity P (Q a) : ℝ))
    (hB_sub : ∀ a : Fin r, a ≠ j → B a ⊆ Q a)
    (hB_card : ∀ a : Fin r, a ≠ j → α_s * (m : ℝ) ≤ (#(B a) : ℝ)) :
    (1 - (r : ℝ) * max (ε / α_s) (2 * ε)) * (m : ℝ) ≤
      (#(P.filter fun y ↦ ∀ a : Fin r, a ≠ j →
        (d - ε - max (ε / α_s) (2 * ε)) * (#(B a) : ℝ) ≤
          (#(G'.neighborFinset y ∩ B a) : ℝ)) : ℝ) := by
  set ε' : ℝ := max (ε / α_s) (2 * ε)
  let Bad : Fin r → Finset V := fun a ↦
    P.filter fun y ↦ (#(G'.neighborFinset y ∩ B a) : ℝ) < (d - ε - ε') * (#(B a) : ℝ)
  let Good := P.filter fun y ↦ ∀ a : Fin r, a ≠ j →
    (d - ε - ε') * (#(B a) : ℝ) ≤ (#(G'.neighborFinset y ∩ B a) : ℝ)
  have hsub : P \ (Finset.univ.erase j).biUnion Bad ⊆ Good := fun y hy ↦ by
    obtain ⟨hyP, hyNB⟩ := Finset.mem_sdiff.mp hy
    refine Finset.mem_filter.mpr ⟨hyP, fun a haj ↦ ?_⟩
    by_contra hlt; push Not at hlt
    exact hyNB (Finset.mem_biUnion.mpr ⟨a, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hyP, hlt⟩⟩)
  have hBad_lt : ∀ a ∈ Finset.univ.erase j, (#(Bad a) : ℝ) < ε' * (m : ℝ) := fun a ha ↦ by
    have haj : a ≠ j := (Finset.mem_erase.mp ha).1
    obtain ⟨hunif, hdens⟩ := hPQ_reg a haj
    have hP_ge : α_s * (#P : ℝ) ≤ (#P : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) #P]
    have hBa_ge : α_s * (#(Q a) : ℝ) ≤ (#(B a) : ℝ) := by rw [hQ_card a]; exact hB_card a haj
    have hslice := hunif.slicing hεα Finset.Subset.rfl (hB_sub a haj) hP_ge hBa_ge
    have hdens' : d - ε ≤ (G'.edgeDensity P (B a) : ℝ) := by
      linarith [(abs_lt.mp (abs_edgeDensity_sub_lt_of_isUniform hunif hεα Finset.Subset.rfl
        (hB_sub a haj) hP_ge hBa_ge)).1]
    have hBne : (B a).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hα (Nat.cast_pos.mpr (hQ_card a ▸ hm))).trans_le hBa_ge))
    have hlt := card_filter_degree_lt_lt_of_isUniform hslice hdens'
      (Finset.card_pos.mp (hP_card ▸ hm)) hBne
    rwa [hP_card] at hlt
  have hbad_sum : (#((Finset.univ.erase j).biUnion Bad) : ℝ) ≤ (r : ℝ) * ε' * (m : ℝ) := by
    have h1 : (#((Finset.univ.erase j).biUnion Bad) : ℝ) ≤
        ∑ a ∈ Finset.univ.erase j, (#(Bad a) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ a ∈ Finset.univ.erase j, (#(Bad a) : ℝ) ≤
        (#(Finset.univ.erase j) : ℝ) * (ε' * (m : ℝ)) :=
      (Finset.sum_le_sum fun a ha ↦ (hBad_lt a ha).le).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_er : (#(Finset.univ.erase j) : ℝ) ≤ (r : ℝ) :=
      by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)
    have hε'_nn : 0 ≤ ε' := (div_pos hε hα).le.trans (le_max_left _ _)
    have h_mul_le : (#(Finset.univ.erase j) : ℝ) * (ε' * (m : ℝ)) ≤ (r : ℝ) * ε' * (m : ℝ) := by
      rw [mul_assoc (r : ℝ)]
      exact mul_le_mul_of_nonneg_right hcard_er (mul_nonneg hε'_nn (Nat.cast_nonneg m))
    exact h1.trans (h2.trans h_mul_le)
  have h1 := Finset.le_card_sdiff ((Finset.univ.erase j).biUnion Bad) P
  have h2 : #(P \ (Finset.univ.erase j).biUnion Bad) ≤ #Good := Finset.card_le_card hsub
  have hcast : (#P : ℝ) ≤ (#Good : ℝ) + (#((Finset.univ.erase j).biUnion Bad) : ℝ) :=
    by exact_mod_cast (show #P ≤ #Good + #((Finset.univ.erase j).biUnion Bad) by omega)
  rw [hP_card] at hcast; linarith

/-- Complete-partite insertion lemma: if `U : Fin r → Finset (Fin n)` are strictly ordered blocks
and `X ⊆ ⋃ a, U a` spans a complete `r`-partite subgraph missing one vertex in block `j` relative
to an interval `r`-coloring `c` of `H`, and `z ∉ X` lies strictly between `U a` (`a < j`) and
`U a` (`a > j`) and is adjacent in `G` to every vertex in `U a` (`a ≠ j`), then `insert z X` has
a perfect ordered `H`-tiling in `G`. -/
private lemma hasPerfectOrderedTilingOn_insert_of_completePartite {h n r : ℕ}
    {H : SimpleGraph (Fin h)} {G : SimpleGraph (Fin n)} {c : Fin h → Fin r}
    (hc : H.IsMonotoneIntervalColoring c) {U : Fin r → Finset (Fin n)}
    (hU_ord : ∀ a b : Fin r, a < b → ∀ u ∈ U a, ∀ v ∈ U b, u < v)
    (j : Fin r) (hj_pos : 1 ≤ #(Finset.univ.filter fun w : Fin h ↦ c w = j))
    {X : Finset (Fin n)} (hX_sub : X ⊆ Finset.univ.biUnion U)
    (hX_fib : ∀ a : Fin r, #(X ∩ U a) =
      if a = j then #(Finset.univ.filter fun w : Fin h ↦ c w = j) - 1
      else #(Finset.univ.filter fun w : Fin h ↦ c w = a))
    (hX_adj : ∀ a b : Fin r, a ≠ b → ∀ u ∈ X ∩ U a, ∀ v ∈ X ∩ U b, G.Adj u v)
    {z : Fin n} (hzX : z ∉ X)
    (hz_gt : ∀ a : Fin r, a < j → ∀ u ∈ U a, u < z)
    (hz_lt : ∀ a : Fin r, j < a → ∀ u ∈ U a, z < u)
    (hz_adj : ∀ a : Fin r, a ≠ j → ∀ u ∈ U a, G.Adj z u) :
    H.HasPerfectOrderedTilingOn G (insert z X) := by
  classical
  let fiber : Fin r → Finset (Fin h) := fun a ↦ Finset.univ.filter fun w : Fin h ↦ c w = a
  let B : Fin r → Finset (Fin n) := fun a ↦ if a = j then insert z (X ∩ U j) else X ∩ U a
  have hB_card : ∀ a : Fin r, #(B a) = #(fiber a) := fun a ↦ by
    dsimp only [B, fiber]; split_ifs with ha
    · subst ha
      rw [Finset.card_insert_of_notMem (fun hmem ↦ hzX (Finset.mem_inter.mp hmem).1),
        hX_fib a, ite_eq_left rfl]; omega
    · rw [hX_fib a, ite_eq_right ha]
  have hB_ord : ∀ a b : Fin r, a < b → ∀ u ∈ B a, ∀ v ∈ B b, u < v := fun a b hab u hu v hv ↦ by
    dsimp only [B] at hu hv
    by_cases ha : a = j
    · subst ha; rw [ite_eq_left rfl] at hu; rw [ite_eq_right hab.ne'] at hv
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hz_lt b hab v (Finset.mem_inter.mp hv).2
      · exact hU_ord a b hab u (Finset.mem_inter.mp hu').2 v (Finset.mem_inter.mp hv).2
    · rw [ite_eq_right ha] at hu; by_cases hb : b = j
      · subst hb; rw [ite_eq_left rfl] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hz_gt a hab u (Finset.mem_inter.mp hu).2
        · exact hU_ord a b hab u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv').2
      · rw [ite_eq_right hb] at hv
        exact hU_ord a b hab u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2
  have hB_adj : ∀ a b : Fin r, a ≠ b → ∀ u ∈ B a, ∀ v ∈ B b, G.Adj u v :=
      fun a b hab u hu v hv ↦ by
    dsimp only [B] at hu hv
    by_cases ha : a = j
    · subst ha; rw [ite_eq_left rfl] at hu; rw [ite_eq_right hab.symm] at hv
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hz_adj b hab.symm v (Finset.mem_inter.mp hv).2
      · exact hX_adj a b hab u hu' v hv
    · rw [ite_eq_right ha] at hu; by_cases hb : b = j
      · subst hb; rw [ite_eq_left rfl] at hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact (hz_adj a ha u (Finset.mem_inter.mp hu).2).symm
        · exact hX_adj a b hab u hu v hv'
      · rw [ite_eq_right hb] at hv; exact hX_adj a b hab u hu v hv
  have hB_biU : Finset.univ.biUnion B = insert z X := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨a, hv⟩; dsimp only [B] at hv; split_ifs at hv with ha
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Or.inl rfl
        · exact Or.inr (Finset.mem_inter.mp hv').1
      · exact Or.inr (Finset.mem_inter.mp hv).1
    · rintro (rfl | hvX)
      · exact ⟨j, by simp [B]⟩
      · obtain ⟨a, -, hva⟩ := Finset.mem_biUnion.mp (hX_sub hvX)
        refine ⟨a, ?_⟩; dsimp only [B]; split_ifs with ha
        · subst ha; exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hvX, hva⟩)
        · exact Finset.mem_inter.mpr ⟨hvX, hva⟩
  let f : Fin h → Fin n := fun w ↦
    (B (c w)).orderEmbOfFin (hB_card (c w))
      (((fiber (c w)).orderIsoOfFin rfl).symm ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩)
  have hf_mem : ∀ w : Fin h, f w ∈ B (c w) := fun w ↦ Finset.orderEmbOfFin_mem _ _ _
  have hcast : ∀ {a b : Fin r} (hab : a = b) (x : Fin h) (hx : c x = a),
      ((B a).orderEmbOfFin (hB_card a)
        (((fiber a).orderIsoOfFin rfl).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)) =
      ((B b).orderEmbOfFin (hB_card b)
        (((fiber b).orderIsoOfFin rfl).symm
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.trans hab⟩⟩)) := by
    rintro a _ rfl _ _; rfl
  have hf_mono : StrictMono f := fun u v huv ↦ by
    rcases eq_or_lt_of_le (hc.1 huv.le) with hEq | hlt
    · dsimp only [f]; rw [hcast hEq u rfl]
      exact ((B (c v)).orderEmbOfFin (hB_card (c v))).strictMono
        (((fiber (c v)).orderIsoOfFin rfl).symm.strictMono
          (show (⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hEq⟩⟩ : fiber (c v)) <
            ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩ from huv))
    · exact hB_ord (c u) (c v) hlt (f u) (hf_mem u) (f v) (hf_mem v)
  refine HasPerfectOrderedTilingOn.of_spansOrderedCopy
    ⟨OrderedCopy.ofStrictMono f hf_mono fun {u v} hadj ↦
      hB_adj (c u) (c v) (hc.2 hadj) (f u) (hf_mem u) (f v) (hf_mem v), ?_⟩
  ext v; simp only [OrderedCopy.ofStrictMono_apply, Set.mem_range, Finset.mem_coe]
  rw [← hB_biU, Finset.mem_biUnion]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨c w, Finset.mem_univ _, hw ▸ hf_mem w⟩, fun ⟨a, _, hva⟩ ↦ ?_⟩
  have hmemIm : v ∈ Finset.univ.image ((B a).orderEmbOfFin (hB_card a)) := by
    rwa [Finset.image_orderEmbOfFin_univ]
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hmemIm
  let wSub := (fiber a).orderIsoOfFin rfl k
  refine ⟨wSub.val, ?_⟩
  dsimp only [f]; rw [hcast (Finset.mem_filter.mp wSub.property).2 wSub.val rfl]
  change (B a).orderEmbOfFin (hB_card a) (((fiber a).orderIsoOfFin rfl).symm wSub) = _
  simp [wSub]

/-- Greedy clique extension inside a subset `S`: any clique `Q₀ ⊆ S` of size `≤ k` extends to a
clique `Q ⊆ S` of size `k` provided `k - 1` non-neighborhoods (`≤ (1 / r - δ) * |V|` each) cannot
exhaust `S`. -/
private lemma exists_clique_extend {V : Type*} [Fintype V]
    (R : SimpleGraph V) [DecidableRel R.Adj] {r : ℕ} {δ : ℝ}
    (hR : (1 - 1 / (r : ℝ) + δ) * (Fintype.card V : ℝ) ≤ (R.minDegree : ℝ))
    {S Q₀ : Finset V} (hQ₀S : Q₀ ⊆ S) (hQ₀cl : R.IsClique (Q₀ : Set V))
    (k : ℕ) (hk0 : #Q₀ ≤ k)
    (hroom : ∀ m : ℕ, m < k → (m : ℝ) * ((1 / (r : ℝ) - δ) * (Fintype.card V : ℝ)) < (#S : ℝ)) :
    ∃ Q : Finset V, Q₀ ⊆ Q ∧ Q ⊆ S ∧ #Q = k ∧ R.IsClique (Q : Set V) := by
  classical
  induction k with
  | zero => exact ⟨Q₀, Finset.Subset.rfl, hQ₀S, by omega, hQ₀cl⟩
  | succ k ih =>
    by_cases hEq : #Q₀ = k + 1
    · exact ⟨Q₀, Finset.Subset.rfl, hQ₀S, hEq, hQ₀cl⟩
    · obtain ⟨Q, hQ₀Q, hQS, hQc, hQcl⟩ := ih (by omega) fun m hm ↦ hroom m (Nat.lt_succ_of_lt hm)
      let avail := S.filter fun v ↦ ∀ u ∈ Q, R.Adj u v
      have hmiss : #(S \ avail) ≤ ∑ u ∈ Q, (Fintype.card V - R.degree u) := by
        have hsub : S \ avail ⊆ Q.biUnion fun u ↦ (R.neighborFinset u)ᶜ := fun v hv ↦ by
          rw [Finset.mem_sdiff] at hv
          have hnot : ¬ ∀ u ∈ Q, R.Adj u v := fun h ↦ hv.2 (Finset.mem_filter.mpr ⟨hv.1, h⟩)
          push Not at hnot; obtain ⟨u, huQ, hna⟩ := hnot
          exact Finset.mem_biUnion.mpr ⟨u, huQ, Finset.mem_compl.mpr
            (by rwa [R.mem_neighborFinset])⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun u _ ↦ by
            rw [Finset.card_compl, R.card_neighborFinset_eq_degree]))
      have hmiss_r : (#(S \ avail) : ℝ) ≤ (k : ℝ) * ((1 / (r : ℝ) - δ) * (Fintype.card V : ℝ)) := by
        have h1 : (#(S \ avail) : ℝ) ≤ ∑ u ∈ Q, ((Fintype.card V - R.degree u : ℕ) : ℝ) := by
          exact_mod_cast hmiss
        have h2 : ∑ u ∈ Q, ((Fintype.card V - R.degree u : ℕ) : ℝ) ≤
            ∑ _u ∈ Q, (1 / (r : ℝ) - δ) * (Fintype.card V : ℝ) :=
          Finset.sum_le_sum fun u _ ↦ by
            rw [Nat.cast_sub (R.degree_lt_card_verts u).le]
            have hdu : (1 - 1 / (r : ℝ) + δ) * (Fintype.card V : ℝ) ≤ (R.degree u : ℝ) :=
              hR.trans (Nat.cast_le.mpr (R.minDegree_le_degree u))
            linarith
        rw [Finset.sum_const, hQc, nsmul_eq_mul] at h2; exact h1.trans h2
      have hsplit : (#avail : ℝ) + (#(S \ avail) : ℝ) = (#S : ℝ) := by
        have hsub : avail ⊆ S := Finset.filter_subset _ S
        have := Finset.card_sdiff_add_card_eq_card hsub
        exact_mod_cast (show #avail + #(S \ avail) = #S by omega)
      have hltS := hroom k (Nat.lt_succ_self k)
      have havail_pos : 0 < #avail :=
        Nat.cast_pos (α := ℝ).mp (by linarith only [hsplit, hmiss_r, hltS])
      obtain ⟨v, hv⟩ := Finset.card_pos.mp havail_pos
      obtain ⟨hvS, hvQ⟩ := Finset.mem_filter.mp hv
      have hvnotQ : v ∉ Q := fun hmem ↦ R.loopless.irrefl v (hvQ v hmem)
      refine ⟨insert v Q, hQ₀Q.trans (Finset.subset_insert _ _),
        Finset.insert_subset_iff.mpr ⟨hvS, hQS⟩,
        by rw [Finset.card_insert_of_notMem hvnotQ, hQc], ?_⟩
      rw [Finset.coe_insert]; exact hQcl.insert fun u hu _ ↦ (hvQ u hu).symm

/-- In a graph `R` with `δ(R) > |V| / 2`, any two vertices have a common neighbor. -/
private lemma exists_common_neighbor_of_minDegree_gt_half {V : Type*} [Fintype V]
    (R : SimpleGraph V) [DecidableRel R.Adj]
    (hR : (Fintype.card V : ℝ) / 2 < (R.minDegree : ℝ)) (p q : V) :
    ∃ u : V, R.Adj p u ∧ R.Adj q u := by
  classical
  have hp : (Fintype.card V : ℝ) / 2 < (#(R.neighborFinset p) : ℝ) := by
    rw [R.card_neighborFinset_eq_degree]
    exact hR.trans_le (Nat.cast_le.mpr (R.minDegree_le_degree p))
  have hq : (Fintype.card V : ℝ) / 2 < (#(R.neighborFinset q) : ℝ) := by
    rw [R.card_neighborFinset_eq_degree]
    exact hR.trans_le (Nat.cast_le.mpr (R.minDegree_le_degree q))
  have hadd := Finset.card_union_add_card_inter (R.neighborFinset p) (R.neighborFinset q)
  have hreal : (0 : ℝ) < (#(R.neighborFinset p ∩ R.neighborFinset q) : ℝ) := by
    have h1 : (#(R.neighborFinset p) : ℝ) + (#(R.neighborFinset q) : ℝ) =
        (#(R.neighborFinset p ∪ R.neighborFinset q) : ℝ) +
          (#(R.neighborFinset p ∩ R.neighborFinset q) : ℝ) := by exact_mod_cast hadd.symm
    have h2 : (#(R.neighborFinset p ∪ R.neighborFinset q) : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _)
    linarith
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hreal)
  obtain ⟨hpu, hqu⟩ := Finset.mem_inter.mp hu
  exact ⟨u, (R.mem_neighborFinset p u).mp hpu, (R.mem_neighborFinset q u).mp hqu⟩

/-- Sort a `k`-clique `Q` of `R` whose adjacent pairs have distinct first coordinates into a
strictly increasing sequence `f : Fin k → Fin t × Fin ℓ`. -/
private lemma exists_sorted_clique_of_ne_fst {t ℓ k : ℕ} {R : SimpleGraph (Fin t × Fin ℓ)}
    (hne_fst : ∀ p q : Fin t × Fin ℓ, R.Adj p q → p.1 ≠ q.1)
    {Q : Finset (Fin t × Fin ℓ)} (hQc : #Q = k) (hQcl : R.IsClique (Q : Set (Fin t × Fin ℓ))) :
    ∃ f : Fin k → Fin t × Fin ℓ,
      (∀ a : Fin k, f a ∈ Q) ∧
      (∀ p ∈ Q, ∃ a : Fin k, f a = p) ∧
      (∀ a b : Fin k, a < b → (f a).1 < (f b).1) ∧
      (∀ a b : Fin k, a ≠ b → R.Adj (f a) (f b)) := by
  classical
  have hinj : Set.InjOn Prod.fst (Q : Set (Fin t × Fin ℓ)) := fun p hp q hq heq ↦ by
    by_contra hne; exact hne_fst p q (hQcl hp hq hne) heq
  let S : Finset (Fin t) := Q.image Prod.fst
  have hSc : #S = k := (Finset.card_image_of_injOn hinj).trans hQc
  let e : Fin k ↪o Fin t := S.orderEmbOfFin hSc
  choose f hfQ hf1 using fun a : Fin k ↦ Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hSc a)
  refine ⟨f, hfQ, fun p hp ↦ ?_, fun a b hab ↦ by rw [hf1 a, hf1 b]; exact e.strictMono hab,
    fun a b hab ↦ hQcl (hfQ a) (hfQ b) fun heq ↦ hab (e.injective (by rw [← hf1 a, ← hf1 b, heq]))⟩
  have hpS : p.1 ∈ Finset.univ.image e := by
    rw [Finset.image_orderEmbOfFin_univ]; exact Finset.mem_image_of_mem Prod.fst hp
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hpS
  exact ⟨a, hinj (hfQ a) hp ((hf1 a).trans ha)⟩

/-- Unified `1`-chain counting lemma via slicing and
`card_completePartite_orderedSets_ge_of_isUniform`. -/
private lemma card_orderedChains_one_ge_of_blocks {h n r m q : ℕ} {ε d α₂ : ℝ}
    (hh : 2 ≤ h) (hε : 0 < ε) (hd : 0 < d) (hd1 : d ≤ 1 / 2)
    (hα₂ : 0 < α₂) (hα₂_half : α₂ ≤ 1 / 2) (hε_le_α₂ : ε ≤ α₂)
    (hε₂_le : ε / α₂ ≤ min (d / 4) ((d / 4) ^ h / (2 + (h : ℝ))))
    (hq_ge : α₂ * (m : ℝ) ≤ (q : ℝ))
    (hq_large : (h : ℝ) - 1 ≤ (d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ))
    {H : SimpleGraph (Fin h)} {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c)
    (hfib_pos : ∀ a : Fin r, 1 ≤ #(Finset.univ.filter fun w : Fin h ↦ c w = a))
    {G G' : SimpleGraph (Fin n)} [DecidableRel G'.Adj] (hle : G' ≤ G)
    {Q T : Fin r → Finset (Fin n)}
    (hQ_ord : ∀ a b : Fin r, a < b → ∀ u ∈ Q a, ∀ v ∈ Q b, u < v)
    (hQ_card : ∀ a : Fin r, #(Q a) = m)
    (hQ_reg : ∀ a b : Fin r, a ≠ b →
      G'.IsUniform ε (Q a) (Q b) ∧ d ≤ (G'.edgeDensity (Q a) (Q b) : ℝ))
    (hT_sub : ∀ a : Fin r, T a ⊆ Q a) (hT_card : ∀ a : Fin r, q ≤ #(T a))
    (j : Fin r) {x y : Fin n}
    (hxTj : x ∉ T j) (hyTj : y ∉ T j)
    (hxy_out : ∀ a : Fin r, a ≠ j → x ∉ Q a ∧ y ∉ Q a)
    (hxy_gt : ∀ a : Fin r, a < j → ∀ u ∈ Q a, u < x ∧ u < y)
    (hxy_lt : ∀ a : Fin r, j < a → ∀ u ∈ Q a, x < u ∧ y < u)
    (hxy_adj : ∀ a : Fin r, a ≠ j → ∀ u ∈ T a, G.Adj x u ∧ G.Adj y u) :
    (((d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ)) ^ (h - 1)) / ((h - 1).factorial : ℝ) ≤
      (#(H.orderedChains G (h - 1) x y) : ℝ) := by
  classical
  choose U hU_sub hU_card using fun a : Fin r ↦ Finset.exists_subset_card_eq (hT_card a)
  have hUQ : ∀ a : Fin r, U a ⊆ Q a := fun a ↦ (hU_sub a).trans (hT_sub a)
  have hU_ord : ∀ a b : Fin r, a < b → ∀ u ∈ U a, ∀ v ∈ U b, u < v := fun a b hab u hu v hv ↦
    hQ_ord a b hab u (hUQ a hu) v (hUQ b hv)
  set ε₂ : ℝ := ε / α₂
  have hε₂_pos : 0 < ε₂ := div_pos hε hα₂
  have hε₂_d4 : ε₂ ≤ d / 4 := hε₂_le.trans (min_le_left _ _)
  have hε₂_eps0 : ε₂ ≤ (d / 4) ^ h / (2 + (h : ℝ)) := hε₂_le.trans (min_le_right _ _)
  have hε_le_d2 : ε ≤ d / 2 := by
    have h1 : ε = α₂ * ε₂ := by dsimp only [ε₂]; field_simp
    have h2 : α₂ * ε₂ ≤ (1 / 2) * (d / 4) := mul_le_mul hα₂_half hε₂_d4 hε₂_pos.le (by norm_num)
    linarith
  have hmax_eq : max (ε / α₂) (2 * ε) = ε₂ :=
    max_eq_left (by rw [le_div_iff₀ hα₂]; nlinarith)
  have hU_reg : ∀ a b : Fin r, a ≠ b →
      G'.IsUniform ε₂ (U a) (U b) ∧ d / 2 ≤ (G'.edgeDensity (U a) (U b) : ℝ) := fun a b hab ↦ by
    obtain ⟨hunif, hdens⟩ := hQ_reg a b hab
    have hcA : α₂ * (#(Q a) : ℝ) ≤ (#(U a) : ℝ) := by rw [hQ_card a, hU_card a]; exact hq_ge
    have hcB : α₂ * (#(Q b) : ℝ) ≤ (#(U b) : ℝ) := by rw [hQ_card b, hU_card b]; exact hq_ge
    have hslice := hunif.slicing hε_le_α₂ (hUQ a) (hUQ b) hcA hcB
    rw [hmax_eq] at hslice
    have hsub := (abs_lt.mp (abs_edgeDensity_sub_lt_of_isUniform hunif hε_le_α₂ (hUQ a) (hUQ b)
      hcA hcB)).1
    exact ⟨hslice, by linarith⟩
  let vSize : Fin r → ℕ := fun a ↦ #(Finset.univ.filter fun w : Fin h ↦ c w = a)
  let sizes' : Fin r → ℕ := fun a ↦ if a = j then vSize j - 1 else vSize a
  have hsum_vSize : ∑ a : Fin r, vSize a = h := by
    simpa [vSize] using (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hsum_sizes' : ∑ a : Fin r, sizes' a = h - 1 := by
    have h1 := Finset.add_sum_erase Finset.univ vSize (Finset.mem_univ j)
    have h2 := Finset.add_sum_erase Finset.univ sizes' (Finset.mem_univ j)
    have hrest : ∑ a ∈ Finset.univ.erase j, sizes' a = ∑ a ∈ Finset.univ.erase j, vSize a :=
      Finset.sum_congr rfl fun a ha ↦ by simp [sizes', (Finset.mem_erase.mp ha).1]
    have hj1 : 1 ≤ vSize j := hfib_pos j
    have hsj : sizes' j = vSize j - 1 := by simp [sizes']
    omega
  let eSum : Fin (h - 1) ≃o Fin (∑ a : Fin r, sizes' a) := Fin.castOrderIso hsum_sizes'.symm
  let φ : Fin (h - 1) → Fin r := fun w ↦ intervalPart sizes' (eSum w)
  have hφ_mono : Monotone φ := (monotone_intervalPart sizes').comp eSum.monotone
  have hφ_fib : ∀ a : Fin r, #(Finset.univ.filter fun w : Fin (h - 1) ↦ φ w = a) = sizes' a := by
    intro a; rw [← card_intervalBlock sizes' a]
    refine Finset.card_bij (fun w _ ↦ eSum w) (fun w hw ↦ (mem_intervalBlock sizes' a _).mpr
      (Finset.mem_filter.mp hw).2) (fun _ _ _ _ heq ↦ eSum.injective heq) fun v hv ↦
      ⟨eSum.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [φ]; rw [eSum.apply_symm_apply]; exact (mem_intervalBlock sizes' a v).mp hv⟩,
        eSum.apply_symm_apply v⟩
  let Haux : SimpleGraph (Fin (h - 1)) := (⊤ : SimpleGraph (Fin r)).comap φ
  set Δ : ℕ := Haux.maxDegree
  have hΔ_le : Δ ≤ h := by
    have : Nonempty (Fin (h - 1)) := Fin.pos_iff_nonempty.mp (by omega)
    obtain ⟨w, hw⟩ := Haux.exists_maximal_degree_vertex
    have := Haux.degree_lt_card_verts w; rw [Fintype.card_fin] at this; omega
  have hε₀_lb : (d / 4) ^ h / (2 + (h : ℝ)) ≤ (d / 2 - ε₂) ^ Δ / (2 + (Δ : ℝ)) := by
    have hpow : (d / 4) ^ h ≤ (d / 2 - ε₂) ^ Δ :=
      (pow_le_pow_left₀ (by positivity) (by linarith only [hε₂_d4]) h).trans
        (pow_le_pow_of_le_one (by linarith only [hd, hε₂_d4])
          (by linarith only [hd1, hε₂_pos]) hΔ_le)
    have hden : 2 + (Δ : ℝ) ≤ 2 + (h : ℝ) := by
      have hle : (Δ : ℝ) ≤ (h : ℝ) := by exact_mod_cast hΔ_le
      linarith only [hle]
    exact div_le_div₀ (pow_nonneg (by linarith only [hd, hε₂_d4]) _) hpow (by positivity) hden
  obtain ⟨S, hS_prop, hS_card⟩ := card_completePartite_orderedSets_ge_of_isUniform (h := h - 1)
    (t := h) hε₂_pos (by linarith : ε₂ < d / 2) hU_ord hU_card hU_reg Haux φ hφ_mono
    (fun _ _ hadj ↦ hadj)
    (fun a ↦ by
      rw [hφ_fib a]
      have := Finset.single_le_sum (f := sizes') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega)
    (hε₂_eps0.trans hε₀_lb)
    (hq_large.trans (mul_le_mul_of_nonneg_right hε₀_lb (Nat.cast_nonneg q)))
  have hS_sub : S ⊆ H.orderedChains G (h - 1) x y := fun X hX ↦ by
    obtain ⟨hX_sub, hX_card, hX_fib, g, hg_im, hg_mem⟩ := hS_prop X hX
    have hX_fib' : ∀ a : Fin r, #(X ∩ U a) = sizes' a := fun a ↦ (hX_fib a).trans (hφ_fib a)
    have hU_disj : (Set.univ : Set (Fin r)).PairwiseDisjoint U := fun a _ b _ hab ↦ by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro u hua hub
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact lt_irrefl u (hU_ord a b hlt u hua u hub)
      · exact lt_irrefl u (hU_ord b a hgt u hub u hua)
    have hX_adj : ∀ a b : Fin r, a ≠ b → ∀ u ∈ X ∩ U a, ∀ v ∈ X ∩ U b, G.Adj u v := by
      intro a b hab u hu v hv
      obtain ⟨huX, huUa⟩ := Finset.mem_inter.mp hu; obtain ⟨hvX, hvUb⟩ := Finset.mem_inter.mp hv
      obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp (hg_im.symm ▸ huX)
      obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp (hg_im.symm ▸ hvX)
      have hφ₁ : φ w₁ = a := by
        by_contra hne
        exact Finset.disjoint_left.mp (hU_disj (Set.mem_univ (φ w₁)) (Set.mem_univ a) hne)
          (hg_mem w₁) huUa
      have hφ₂ : φ w₂ = b := by
        by_contra hne
        exact Finset.disjoint_left.mp (hU_disj (Set.mem_univ (φ w₂)) (Set.mem_univ b) hne)
          (hg_mem w₂) hvUb
      exact hle (g.map_adj (show Haux.Adj w₁ w₂ by simp [Haux, hφ₁, hφ₂, hab]))
    have hxX : x ∉ X := fun hx ↦ by
      obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.mp (hX_sub hx)
      by_cases ha : a = j
      · subst ha; exact hxTj (hU_sub a hxa)
      · exact (hxy_out a ha).1 (hUQ a hxa)
    have hyX : y ∉ X := fun hy ↦ by
      obtain ⟨a, -, hya⟩ := Finset.mem_biUnion.mp (hX_sub hy)
      by_cases ha : a = j
      · subst ha; exact hyTj (hU_sub a hya)
      · exact (hxy_out a ha).2 (hUQ a hya)
    exact mem_orderedChains.mpr ⟨hX_card,
      hasPerfectOrderedTilingOn_insert_of_completePartite hc hU_ord j (hfib_pos j) hX_sub hX_fib'
        hX_adj hxX (fun a ha u hu ↦ (hxy_gt a ha u (hUQ a hu)).1)
        (fun a ha u hu ↦ (hxy_lt a ha u (hUQ a hu)).1)
        (fun a ha u hu ↦ (hxy_adj a ha u (hU_sub a hu)).1),
      hasPerfectOrderedTilingOn_insert_of_completePartite hc hU_ord j (hfib_pos j) hX_sub hX_fib'
        hX_adj hyX (fun a ha u hu ↦ (hxy_gt a ha u (hUQ a hu)).2)
        (fun a ha u hu ↦ (hxy_lt a ha u (hUQ a hu)).2)
        (fun a ha u hu ↦ (hxy_adj a ha u (hU_sub a hu)).2)⟩
  have hpow_le : (((d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ)) ^ (h - 1)) / ((h - 1).factorial : ℝ) ≤
      (((d / 2 - ε₂) ^ Δ / (2 + (Δ : ℝ)) * (q : ℝ)) ^ (h - 1)) / ((h - 1).factorial : ℝ) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hε₀_lb (Nat.cast_nonneg q)) _)
      (by positivity)
  exact hpow_le.trans (hS_card.trans (Nat.cast_le.mpr (Finset.card_le_card hS_sub)))

/-- Recursive construction of positive chain-density constants `β 0, ..., β K` and a uniform
threshold `N` supporting `K` applications of `exists_orderedChains_concat`. -/
private lemma exists_iterated_concat_params {h : ℕ} (hh : 1 ≤ h) {α β₁ : ℝ}
    (hα : 0 < α) (hβ₁ : 0 < β₁) (K : ℕ) :
    ∃ (β : ℕ → ℝ) (N : ℕ),
      (∀ k ≤ K, 0 < β k) ∧ β 0 = β₁ ∧
      ∀ k < K, ∀ (n : ℕ), N ≤ n →
        ∀ (H : SimpleGraph (Fin h)) (G : SimpleGraph (Fin n)) (x y : Fin n) (A : Finset (Fin n)),
          x ∉ A → y ∉ A → α * (n : ℝ) ≤ (#A : ℝ) →
          (∀ z ∈ A, β k * (n : ℝ) ^ ((k + 1) * h - 1) ≤
            (#(H.orderedChains G ((k + 1) * h - 1) x z) : ℝ)) →
          (∀ z ∈ A, β₁ * (n : ℝ) ^ (h - 1) ≤ (#(H.orderedChains G (h - 1) y z) : ℝ)) →
          β (k + 1) * (n : ℝ) ^ ((k + 2) * h - 1) ≤
            (#(H.orderedChains G ((k + 2) * h - 1) x y) : ℝ) := by
  induction K with
  | zero => exact ⟨fun _ ↦ β₁, 0, fun _ _ ↦ hβ₁, rfl, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | succ K ih =>
    obtain ⟨β, N, hβ_pos, hβ0, hstep⟩ := ih
    obtain ⟨γ, n₁, hγ_pos, hcat⟩ := exists_orderedChains_concat (h := h) (s₁ := K + 1) (s₂ := 1)
      hh (Nat.succ_pos K) le_rfl hα (lt_min (hβ_pos K le_rfl) hβ₁)
    refine ⟨fun k ↦ if k = K + 1 then γ else β k, max N n₁, fun k hk ↦ ?_, by simp [hβ0],
      fun k hk n hn H G x y A hxA hyA hA hC₁ hC₂ ↦ ?_⟩
    · dsimp only; split_ifs with hEq
      · exact hγ_pos
      · exact hβ_pos k (by omega)
    · by_cases hkK : k = K
      · subst hkK
        simp only [ite_true, show ¬ k = k + 1 by omega, ite_false] at hC₁ ⊢
        simpa [one_mul] using hcat n ((le_max_right N n₁).trans hn) H G x y A hxA hyA hA
          (fun z hz ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
            (hC₁ z hz))
          (fun z hz ↦ (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
            (by simpa [one_mul] using hC₂ z hz))
      · have hne1 : k ≠ K + 1 := by omega
        have hne2 : k + 1 ≠ K + 1 := by omega
        simp only [hne1, hne2, ite_false] at hC₁ ⊢
        exact hstep k (by omega) n ((le_max_left N n₁).trans hn) H G x y A hxA hyA hA hC₁ hC₂

/-- Walking `s` steps along a sorted `(r + 1)`-clique `f : Fin (r + 1) → Fin t × Fin ℓ` from
index `i` to index `j` whenever `|i - j| ≤ s`, using adjacent-index and stationary transitions. -/
private lemma prop_walk_sorted_clique {t ℓ r : ℕ} (P : ℕ → Fin t × Fin ℓ → Prop)
    (f : Fin (r + 1) → Fin t × Fin ℓ)
    (hstep : ∀ k (i j : Fin (r + 1)), k < 2 * r →
      (i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) → P k (f i) → P (k + 1) (f j))
    {k₀ : ℕ} (i j : Fin (r + 1)) (s : ℕ) (hks : k₀ + s ≤ 2 * r)
    (hdist : (i.val : ℤ) - (j.val : ℤ) ≤ s ∧ (j.val : ℤ) - (i.val : ℤ) ≤ s) (hP : P k₀ (f i)) :
    P (k₀ + s) (f j) := by
  induction s generalizing k₀ i with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    simpa [hij] using hP
  | succ s ih =>
    rcases lt_trichotomy i j with hij | rfl | hji
    · let i' : Fin (r + 1) := ⟨i.val + 1, by have := j.isLt; omega⟩
      have h1 : P (k₀ + 1) (f i') := hstep k₀ i i' (by omega) (Or.inr (Or.inl rfl)) hP
      simpa [Nat.add_assoc, Nat.add_comm 1 s] using ih i' (by omega) (by dsimp [i']; omega) h1
    · have h1 : P (k₀ + 1) (f i) := hstep k₀ i i (by omega) (Or.inl rfl) hP
      simpa [Nat.add_assoc, Nat.add_comm 1 s] using ih i (by omega) (by omega) h1
    · let i' : Fin (r + 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
      have h1 : P (k₀ + 1) (f i') :=
        hstep k₀ i i' (by omega) (Or.inr (Or.inr (by dsimp [i']; omega))) hP
      simpa [Nat.add_assoc, Nat.add_comm 1 s] using ih i' (by omega) (by dsimp [i']; omega) h1

/-- Base step for `blt_all_pairs_orderedChains`: every vertex `x : Fin n` admits a cluster `p`
with at least `(3 / 4) * m` vertices connected to `x` by `β₁ * n ^ (h - 1)` ordered `1`-chains. -/
private lemma exists_richChain_base {h n r t ℓ m q : ℕ} {η' d ε α₂ β₁ : ℝ}
    (hh2 : 2 ≤ h) (hr2 : 2 ≤ r) (ht_pos : 0 < t) (hℓ1 : 1 ≤ ℓ) (hm_pos : 0 < m)
    (hη'_pos : 0 < η') (hd_pos : 0 < d) (hd_le16 : d ≤ 1 / 16)
    (hα₂_pos : 0 < α₂) (hα₂_def : α₂ = d ^ 2 / 16)
    (hε_pos : 0 < ε) (hε_le_α₂ : ε ≤ α₂)
    (hε₂_le : ε / α₂ ≤ min (d / 4) (min (1 / (8 * (r : ℝ))) ((d / 4) ^ h / (2 + (h : ℝ)))))
    (h2εd : 2 * ε + d ≤ η' / 4) (hq_ge : α₂ * (m : ℝ) ≤ (q : ℝ))
    (hq_le : (q : ℝ) ≤ (d ^ 2 / 8) * (m : ℝ)) (hq_le_m2 : q ≤ m - 2)
    (hq_large : (h : ℝ) - 1 ≤ (d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ))
    (hβ₁_le : β₁ * (n : ℝ) ^ (h - 1) ≤
      (((d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ)) ^ (h - 1)) / ((h - 1).factorial : ℝ))
    (H : SimpleGraph (Fin h)) {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c)
    (hfib_pos : ∀ a : Fin r, 1 ≤ #(Finset.univ.filter fun w : Fin h ↦ c w = a))
    (G Gp G' : SimpleGraph (Fin n)) [DecidableRel Gp.Adj] [DecidableRel G'.Adj]
    (hGp_le : Gp ≤ G) (hG'_le : G' ≤ Gp)
    (W0 : Fin t → Finset (Fin n)) (C : Fin t → Fin ℓ → Finset (Fin n))
    (hC_disj : ∀ i : Fin t, (Set.univ : Set (Fin ℓ)).PairwiseDisjoint (C i))
    (hW0_union : ∀ i : Fin t, W0 i ∪ Finset.univ.biUnion (C i) = intervalPartition n t i)
    (hW0_card : ∀ i : Fin t, (#(W0 i) : ℝ) ≤ ε * (n : ℝ) / (t : ℝ))
    (hC_card : ∀ i : Fin t, ∀ j : Fin ℓ, #(C i j) = m)
    (hW_indep : ∀ i : Fin t, Gp.IsIndepSet (intervalPartition n t i : Set (Fin n)))
    (hGp_minDeg : (1 - 1 / (r : ℝ) + η' / 2) * (n : ℝ) ≤ (Gp.minDegree : ℝ))
    (hR_minDeg : ∀ [DecidableRel (G'.multipartiteReducedGraph C ε d).Adj],
      (1 - 1 / (r : ℝ) + η' / 4) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
        ((G'.multipartiteReducedGraph C ε d).minDegree : ℝ))
    (x : Fin n) :
    ∃ (p : Fin t × Fin ℓ) (A : Finset (Fin n)), A ⊆ C p.1 p.2 ∧ (3 / 4 : ℝ) * (m : ℝ) ≤ (#A : ℝ) ∧
      ∀ z ∈ A, β₁ * (n : ℝ) ^ (h - 1) ≤ (#(H.orderedChains G (h - 1) x z) : ℝ) := by
  classical
  let W := intervalPartition n t
  have hW_disj := intervalPartition_pairwiseDisjoint n t
  have hW_union := intervalPartition_biUnion (n := n) ht_pos
  have hC_sub_W : ∀ i j, C i j ⊆ W i := fun i j ↦
    (Finset.subset_biUnion_of_mem (C i) (Finset.mem_univ j)).trans
      (Finset.subset_union_right.trans (hW0_union i).subset)
  have hG'_indep_W : ∀ i : Fin t, G'.IsIndepSet (W i : Set (Fin n)) := fun i u hu v hv hne hadj ↦
    hW_indep i hu hv hne (hG'_le hadj)
  let R := G'.multipartiteReducedGraph C ε d
  have hR_minDeg' : (1 - 1 / (r : ℝ) + η' / 4) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
      (R.minDegree : ℝ) := hR_minDeg
  have hR_ne_fst : ∀ p q : Fin t × Fin ℓ, R.Adj p q → p.1 ≠ q.1 := fun _ _ hadj ↦
    multipartiteReducedGraph_ne_fst_of_adj hd_pos hC_sub_W hG'_indep_W hadj
  have hR_ne : Nonempty (Fin t × Fin ℓ) := ⟨(⟨0, ht_pos⟩, ⟨0, hℓ1⟩)⟩
  have hα₂_le_d : α₂ ≤ d := by rw [hα₂_def]; nlinarith only [hd_pos, hd_le16]
  have hε_le_d : ε ≤ d := hε_le_α₂.trans hα₂_le_d
  have hε₂_d4 : ε / α₂ ≤ d / 4 := hε₂_le.trans (min_le_left _ _)
  have hε₂_r : ε / α₂ ≤ 1 / (8 * (r : ℝ)) :=
    (hε₂_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₂_e0 : ε / α₂ ≤ (d / 4) ^ h / (2 + (h : ℝ)) :=
    (hε₂_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεd_le : ε / d ≤ ε / α₂ := div_le_div_of_nonneg_left hε_pos.le hα₂_pos hα₂_le_d
  have hmax_d : max (ε / d) (2 * ε) = ε / d :=
    max_eq_left (by rw [le_div_iff₀ hd_pos]; nlinarith only [hε_pos, hd_le16])
  obtain ⟨ix, -, hix⟩ := Finset.mem_biUnion.mp (hW_union.symm ▸ Finset.mem_univ x)
  let Nstar : Finset (Fin t × Fin ℓ) := Finset.univ.filter fun p ↦
    d * (m : ℝ) ≤ (#(Gp.neighborFinset x ∩ C p.1 p.2) : ℝ)
  have hNstar_card : (1 - 1 / (r : ℝ) + η' / 4) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
      (#Nstar : ℝ) := by
    have hcov : Gp.neighborFinset x ⊆ Finset.univ.biUnion W0 ∪
        (Finset.univ : Finset (Fin t × Fin ℓ)).biUnion
          fun p ↦ Gp.neighborFinset x ∩ C p.1 p.2 := fun y hy ↦ by
      obtain ⟨i', -, hyW⟩ := Finset.mem_biUnion.mp (hW_union.symm ▸ Finset.mem_univ y)
      rw [← hW0_union i', Finset.mem_union] at hyW
      rcases hyW with hy0 | hyC
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ _, hy0⟩)
      · obtain ⟨j', -, hyij⟩ := Finset.mem_biUnion.mp hyC
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(i', j'), Finset.mem_univ _, Finset.mem_inter.mpr ⟨hy, hyij⟩⟩)
    have hW0_sum : ∑ i' : Fin t, (#(W0 i') : ℝ) ≤ ε * (n : ℝ) := by
      refine (Finset.sum_le_sum fun i' _ ↦ hW0_card i').trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ht_pos.ne')]
    have hdeg_ub : (Gp.degree x : ℝ) ≤ ε * (n : ℝ) + (#Nstar : ℝ) * (m : ℝ) +
        (Fintype.card (Fin t × Fin ℓ) : ℝ) * (d * (m : ℝ)) := by
      have h1 : (Gp.degree x : ℝ) ≤ ∑ i' : Fin t, (#(W0 i') : ℝ) +
          ∑ p : Fin t × Fin ℓ, (#(Gp.neighborFinset x ∩ C p.1 p.2) : ℝ) := by
        exact_mod_cast (by
          rw [← Gp.card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)) :
          Gp.degree x ≤ ∑ i' : Fin t, #(W0 i') +
            ∑ p : Fin t × Fin ℓ, #(Gp.neighborFinset x ∩ C p.1 p.2))
      have hsplit : ∑ p : Fin t × Fin ℓ, (#(Gp.neighborFinset x ∩ C p.1 p.2) : ℝ) ≤
          (#Nstar : ℝ) * (m : ℝ) + (Fintype.card (Fin t × Fin ℓ) : ℝ) * (d * (m : ℝ)) := by
        calc ∑ p : Fin t × Fin ℓ, (#(Gp.neighborFinset x ∩ C p.1 p.2) : ℝ)
            ≤ ∑ p : Fin t × Fin ℓ, ((if p ∈ Nstar then (m : ℝ) else 0) + d * (m : ℝ)) :=
              Finset.sum_le_sum fun p _ ↦ by
                by_cases hp : p ∈ Nstar
                · rw [ite_eq_left hp]
                  have hle : (#(Gp.neighborFinset x ∩ C p.1 p.2) : ℝ) ≤ (m : ℝ) := by
                    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq
                      (hC_card p.1 p.2)
                  linarith only [hle, mul_nonneg hd_pos.le (Nat.cast_nonneg (α := ℝ) m)]
                · rw [ite_eq_right hp, zero_add]
                  exact le_of_not_ge fun hge ↦ hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          _ = (#Nstar : ℝ) * (m : ℝ) + (Fintype.card (Fin t × Fin ℓ) : ℝ) * (d * (m : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      linarith only [h1, hW0_sum, hsplit]
    have htl_m : (Fintype.card (Fin t × Fin ℓ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
      have hcard : #((Finset.univ : Finset (Fin t × Fin ℓ)).biUnion fun q ↦ C q.1 q.2) =
          Fintype.card (Fin t × Fin ℓ) * m := by
        rw [Finset.card_biUnion]
        · simp [hC_card]
        · intro q₁ _ q₂ _ hne; change Disjoint (C q₁.1 q₁.2) (C q₂.1 q₂.2)
          by_cases h1 : q₁.1 = q₂.1
          · rw [h1]; exact hC_disj q₂.1 (Set.mem_univ q₁.2) (Set.mem_univ q₂.2)
              fun h ↦ hne (Prod.ext h1 h)
          · exact (hW_disj (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) h1).mono
              (hC_sub_W q₁.1 q₁.2) (hC_sub_W q₂.1 q₂.2)
      exact_mod_cast (hcard ▸ (Finset.card_le_card (Finset.subset_univ _)).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin]))
    have hGpx := hGp_minDeg.trans (Nat.cast_le.mpr (Gp.minDegree_le_degree x))
    have hpos_c : 0 ≤ 1 - 1 / (r : ℝ) + η' / 4 := by
      have : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ r))
        (by positivity)
      linarith only [this, hη'_pos]
    have h1 := mul_le_mul_of_nonneg_left htl_m hpos_c
    have h2 : (Fintype.card (Fin t × Fin ℓ) : ℝ) * (d * (m : ℝ)) ≤ d * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left htl_m hd_pos.le; linarith only [this]
    have h3 : (1 - 1 / (r : ℝ) + η' / 4) * (Fintype.card (Fin t × Fin ℓ) : ℝ) * (m : ℝ) ≤
        (#Nstar : ℝ) * (m : ℝ) := by
      have h4 := mul_le_mul_of_nonneg_right h2εd (Nat.cast_nonneg n)
      rw [mul_assoc]
      simp only [sub_mul, add_mul, one_mul] at hGpx h1 h4 ⊢
      linarith only [hGpx, hdeg_ub, h1, h2, h4, mul_nonneg hε_pos.le (Nat.cast_nonneg (α := ℝ) n)]
    exact le_of_mul_le_mul_right h3 (Nat.cast_pos.mpr hm_pos)
  obtain ⟨Qset, -, hQsub, hQcard, hQcl⟩ := exists_clique_extend R hR_minDeg' (Finset.empty_subset _)
    (by simp) r (by simp) fun k hk ↦ by
      have hVpos : (0 : ℝ) < (Fintype.card (Fin t × Fin ℓ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkr : ((k : ℝ) + 1) * (1 / (r : ℝ)) ≤ 1 := by
        rw [mul_one_div]; exact (div_le_one hrpos).mpr (by exact_mod_cast hk)
      have h1 : (k : ℝ) * (1 / (r : ℝ) - η' / 4) < 1 - 1 / (r : ℝ) + η' / 4 := by
        have : 0 < ((k : ℝ) + 1) * (η' / 4) := by positivity
        linarith only [hkr, this]
      rw [← mul_assoc]
      exact (mul_lt_mul_of_pos_right h1 hVpos).trans_le hNstar_card
  obtain ⟨Q, hQmem, -, hQ_ord, hQ_adj⟩ := exists_sorted_clique_of_ne_fst hR_ne_fst hQcard hQcl
  have hQ_ne_ix : ∀ a : Fin r, (Q a).1 ≠ ix := fun a hEq ↦ by
    have hge := (Finset.mem_filter.mp (hQsub (hQmem a))).2
    have hemp : Gp.neighborFinset x ∩ C (Q a).1 (Q a).2 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
      obtain ⟨hyG, hyC⟩ := Finset.mem_inter.mp hy
      have hadj := (Gp.mem_neighborFinset x y).mp hyG
      exact hW_indep ix hix (hEq ▸ hC_sub_W _ _ hyC) (Gp.ne_of_adj hadj) hadj
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hge
    linarith only [hge, mul_pos hd_pos (Nat.cast_pos.mpr hm_pos)]
  let Lset : Finset (Fin r) := Finset.univ.filter fun a ↦ (Q a).1 < ix
  let j : Fin r := if hL : Lset.Nonempty then Lset.max' hL else ⟨0, by omega⟩
  have hj_gt : ∀ a : Fin r, a < j → (Q a).1 < ix := fun a ha ↦ by
    dsimp only [j] at ha; split_ifs at ha with hL
    · exact (hQ_ord a (Lset.max' hL) ha).trans (Finset.mem_filter.mp (Finset.max'_mem Lset hL)).2
    · exact (Nat.not_lt_zero a.val ha).elim
  have hj_lt : ∀ a : Fin r, j < a → ix < (Q a).1 := fun a ha ↦ by
    have hnotL : a ∉ Lset := fun haL ↦ by
      dsimp only [j] at ha; split_ifs at ha with hL
      · exact not_lt_of_ge (Finset.le_max' Lset a haL) ha
      · exact hL ⟨a, haL⟩
    exact lt_of_le_of_ne
      (not_lt.mp fun hlt ↦ hnotL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      (hQ_ne_ix a).symm
  let B : Fin r → Finset (Fin n) := fun a ↦ Gp.neighborFinset x ∩ C (Q a).1 (Q a).2
  let A := (C (Q j).1 (Q j).2).filter fun y ↦ ∀ a : Fin r, a ≠ j →
    (d - ε - max (ε / d) (2 * ε)) * (#(B a) : ℝ) ≤ (#(G'.neighborFinset y ∩ B a) : ℝ)
  have hA_card := card_filter_forall_degree_ge_of_slicing hε_pos hd_pos (by linarith only [hd_le16])
    hε_le_d hm_pos G' (C (Q j).1 (Q j).2) (fun a ↦ C (Q a).1 (Q a).2) B j (hC_card _ _)
    (fun a ↦ hC_card _ _) (fun a ha ↦ let h := hQ_adj j a ha.symm; ⟨h.2.1, h.2.2⟩)
    (fun _ _ ↦ Finset.inter_subset_right) (fun a _ ↦ (Finset.mem_filter.mp (hQsub (hQmem a))).2)
  refine ⟨Q j, A, Finset.filter_subset _ _, ?_, fun y hyA ↦ ?_⟩
  · have hA_card' : (1 - (r : ℝ) * (ε / d)) * (m : ℝ) ≤ (#A : ℝ) := by
      simpa only [A, hmax_d] using hA_card
    have hr_eps_d : (r : ℝ) * (ε / d) ≤ 1 / 8 := by
      have hr_pos : (0 : ℝ) < 8 * (r : ℝ) :=
        mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hr2))
      have h1 : (r : ℝ) * (ε / α₂) ≤ 1 / 8 := by
        have := (le_div_iff₀ hr_pos).mp hε₂_r; linarith only [this]
      exact (mul_le_mul_of_nonneg_left hεd_le (Nat.cast_nonneg r)).trans h1
    have hmul := mul_le_mul_of_nonneg_right hr_eps_d (Nat.cast_nonneg (α := ℝ) m)
    rw [sub_mul, one_mul] at hA_card'
    linarith only [hA_card', hmul]
  · obtain ⟨hyC, hy_good⟩ := Finset.mem_filter.mp hyA
    let T : Fin r → Finset (Fin n) := fun a ↦
      if a = j then (C (Q j).1 (Q j).2).erase y else G'.neighborFinset y ∩ B a
    refine hβ₁_le.trans (card_orderedChains_one_ge_of_blocks hh2 hε_pos hd_pos
      (by linarith only [hd_le16]) hα₂_pos (by linarith only [hα₂_le_d, hd_le16]) hε_le_α₂
      (le_min hε₂_d4 hε₂_e0) hq_ge hq_large hc hfib_pos (hG'_le.trans hGp_le)
      (Q := fun a ↦ C (Q a).1 (Q a).2) (T := T)
      (fun a b hab u hu v hv ↦
        intervalPartition_strictOrd n t (hQ_ord a b hab) (hC_sub_W _ _ hu) (hC_sub_W _ _ hv))
      (fun a ↦ hC_card (Q a).1 (Q a).2) (fun a b hab ↦ let h := hQ_adj a b hab; ⟨h.2.1, h.2.2⟩)
      (fun a ↦ by dsimp only [T]; split_ifs with ha
                  · subst ha; exact Finset.erase_subset _ _
                  · exact Finset.inter_subset_right.trans Finset.inter_subset_right)
      (fun a ↦ ?_) j
      (by dsimp only [T]; rw [ite_eq_left rfl]; simp only [Finset.mem_erase, not_and]
          intro _ hxC; exact hQ_ne_ix j (by
            by_contra hne
            exact Finset.disjoint_left.mp (hW_disj (Set.mem_univ (Q j).1) (Set.mem_univ ix) hne)
              (hC_sub_W _ _ hxC) hix))
      (by dsimp only [T]; simp)
      (fun a ha ↦ ⟨fun hxC ↦ hQ_ne_ix a (by
          by_contra hne
          exact Finset.disjoint_left.mp (hW_disj (Set.mem_univ (Q a).1) (Set.mem_univ ix) hne)
            (hC_sub_W _ _ hxC) hix),
        fun hyCa ↦ Finset.disjoint_left.mp (hW_disj (Set.mem_univ (Q a).1) (Set.mem_univ (Q j).1)
          (hR_ne_fst _ _ (hQ_adj a j ha))) (hC_sub_W _ _ hyCa) (hC_sub_W _ _ hyC)⟩)
      (fun a ha u hu ↦ ⟨intervalPartition_strictOrd n t (hj_gt a ha) (hC_sub_W _ _ hu) hix,
        intervalPartition_strictOrd n t (hQ_ord a j ha) (hC_sub_W _ _ hu) (hC_sub_W _ _ hyC)⟩)
      (fun a ha u hu ↦ ⟨intervalPartition_strictOrd n t (hj_lt a ha) hix (hC_sub_W _ _ hu),
        intervalPartition_strictOrd n t (hQ_ord j a ha) (hC_sub_W _ _ hyC) (hC_sub_W _ _ hu)⟩)
      (fun a ha u hu ↦ by
        dsimp only [T, B] at hu; rw [ite_eq_right ha] at hu
        obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
        exact ⟨hGp_le ((Gp.mem_neighborFinset x u).mp (Finset.mem_inter.mp hu2).1),
          (hG'_le.trans hGp_le) ((G'.mem_neighborFinset y u).mp hu1)⟩))
    dsimp only [T]; split_ifs with ha
    · rw [Finset.card_erase_of_mem hyC, hC_card]; omega
    · have hge := hy_good a ha; rw [hmax_d] at hge
      have hBa := (Finset.mem_filter.mp (hQsub (hQmem a))).2
      have h1 : d / 4 ≤ d - ε - ε / d := by
        have : ε ≤ d / 4 := by rw [hα₂_def] at hε_le_α₂; nlinarith only [hε_le_α₂, hd_pos, hd_le16]
        linarith only [this, hεd_le, hε₂_d4, hd_pos]
      have h2 : (d ^ 2 / 8) * (m : ℝ) ≤ (#(G'.neighborFinset y ∩ B a) : ℝ) := by
        have := mul_le_mul h1 hBa (by positivity) (by linarith only [h1, hd_pos])
        nlinarith only [hge, this, hd_pos, Nat.cast_nonneg (α := ℝ) m]
      exact_mod_cast hq_le.trans h2

/-- Single-step cluster transition for `blt_all_pairs_orderedChains`: transfers dense `k`-chains
from cluster `p` to cluster `p'` whenever `p` and `p'` share `r - 1` common `R`-neighbors
`Q b (b ≠ a)` with identical relative order. -/
private lemma richChain_step {h n r t ℓ m q k : ℕ} {d ε α₂ α_c β₁ : ℝ} {β : ℕ → ℝ}
    (hh2 : 2 ≤ h) (hr2 : 2 ≤ r) (hm_pos : 0 < m) (hd_pos : 0 < d) (hd_le16 : d ≤ 1 / 16)
    (hα₂_pos : 0 < α₂) (hα₂_def : α₂ = d ^ 2 / 16)
    (hε_pos : 0 < ε) (hε_le_α₂ : ε ≤ α₂)
    (hε₂_le : ε / α₂ ≤ min (d / 4) (min (1 / (8 * (r : ℝ))) ((d / 4) ^ h / (2 + (h : ℝ)))))
    (hm_ge8 : (8 : ℝ) ≤ (m : ℝ)) (hα_c_le : α_c * (n : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ))
    (hq_ge : α₂ * (m : ℝ) ≤ (q : ℝ)) (hq_le : (q : ℝ) ≤ (d ^ 2 / 8) * (m : ℝ))
    (hq_le_m2 : q ≤ m - 2)
    (hq_large : (h : ℝ) - 1 ≤ (d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ))
    (hβ₁_le : β₁ * (n : ℝ) ^ (h - 1) ≤
      (((d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ)) ^ (h - 1)) / ((h - 1).factorial : ℝ))
    (H : SimpleGraph (Fin h)) {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c)
    (hfib_pos : ∀ a : Fin r, 1 ≤ #(Finset.univ.filter fun w : Fin h ↦ c w = a))
    (G G' : SimpleGraph (Fin n)) [DecidableRel G'.Adj] (hG'_le : G' ≤ G)
    (C : Fin t → Fin ℓ → Finset (Fin n))
    (hC_sub_W : ∀ i j, C i j ⊆ intervalPartition n t i)
    (hC_card : ∀ i : Fin t, ∀ j : Fin ℓ, #(C i j) = m)
    (hR_ne_fst : ∀ p q : Fin t × Fin ℓ, (G'.multipartiteReducedGraph C ε d).Adj p q → p.1 ≠ q.1)
    (hcat : ∀ (x y : Fin n) (A : Finset (Fin n)), x ∉ A → y ∉ A → α_c * (n : ℝ) ≤ (#A : ℝ) →
      (∀ z ∈ A, β k * (n : ℝ) ^ ((k + 1) * h - 1) ≤
        (#(H.orderedChains G ((k + 1) * h - 1) x z) : ℝ)) →
      (∀ z ∈ A, β₁ * (n : ℝ) ^ (h - 1) ≤ (#(H.orderedChains G (h - 1) y z) : ℝ)) →
      β (k + 1) * (n : ℝ) ^ ((k + 2) * h - 1) ≤
        (#(H.orderedChains G ((k + 2) * h - 1) x y) : ℝ))
    {x : Fin n} {p p' : Fin t × Fin ℓ} (Q : Fin r → Fin t × Fin ℓ) (a : Fin r)
    (hQ_ord : ∀ b₁ b₂ : Fin r, b₁ < b₂ → (Q b₁).1 < (Q b₂).1)
    (hQ_cl : ∀ b₁ b₂ : Fin r, b₁ ≠ b₂ → (G'.multipartiteReducedGraph C ε d).Adj (Q b₁) (Q b₂))
    (hpp'_adj : ∀ b : Fin r, b ≠ a → (G'.multipartiteReducedGraph C ε d).Adj p (Q b) ∧
      (G'.multipartiteReducedGraph C ε d).Adj p' (Q b))
    (hpp'_gt : ∀ b : Fin r, b < a → (Q b).1 < p.1 ∧ (Q b).1 < p'.1)
    (hpp'_lt : ∀ b : Fin r, a < b → p.1 < (Q b).1 ∧ p'.1 < (Q b).1)
    {Ap : Finset (Fin n)} (hAp_sub : Ap ⊆ C p.1 p.2) (hAp_card : (3 / 4 : ℝ) * (m : ℝ) ≤ (#Ap : ℝ))
    (hAp_ch : ∀ z ∈ Ap, β k * (n : ℝ) ^ ((k + 1) * h - 1) ≤
      (#(H.orderedChains G ((k + 1) * h - 1) x z) : ℝ)) :
    ∃ Ap' : Finset (Fin n), Ap' ⊆ C p'.1 p'.2 ∧ (3 / 4 : ℝ) * (m : ℝ) ≤ (#Ap' : ℝ) ∧
      ∀ z ∈ Ap', β (k + 1) * (n : ℝ) ^ ((k + 2) * h - 1) ≤
        (#(H.orderedChains G ((k + 2) * h - 1) x z) : ℝ) := by
  classical
  have hW_disj := intervalPartition_pairwiseDisjoint n t
  have hα₂_le_d2 : α₂ ≤ d / 2 := by rw [hα₂_def]; nlinarith only [hd_pos, hd_le16]
  have hε_le_d2 : ε ≤ d / 2 := hε_le_α₂.trans hα₂_le_d2
  have hε₂_d4 : ε / α₂ ≤ d / 4 := hε₂_le.trans (min_le_left _ _)
  have hε₂_r : ε / α₂ ≤ 1 / (8 * (r : ℝ)) :=
    (hε₂_le.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₂_e0 : ε / α₂ ≤ (d / 4) ^ h / (2 + (h : ℝ)) :=
    (hε₂_le.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεd_le : ε / (d / 2) ≤ ε / α₂ := div_le_div_of_nonneg_left hε_pos.le hα₂_pos hα₂_le_d2
  have hmax_d2 : max (ε / (d / 2)) (2 * ε) = ε / (d / 2) :=
    max_eq_left (by rw [le_div_iff₀ (by positivity)]; nlinarith only [hε_pos, hd_le16])
  have hmax_1 : max (ε / 1) (2 * ε) = 2 * ε :=
    by rw [div_one]; exact max_eq_right (by linarith only [hε_pos])
  have hr_eps_d2 : (r : ℝ) * (ε / (d / 2)) ≤ 1 / 8 := by
    have hr_pos : (0 : ℝ) < 8 * (r : ℝ) :=
      mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hr2))
    have h1 : (r : ℝ) * (ε / α₂) ≤ 1 / 8 := by
      have := (le_div_iff₀ hr_pos).mp hε₂_r; linarith only [this]
    exact (mul_le_mul_of_nonneg_left hεd_le (Nat.cast_nonneg r)).trans h1
  have hr_2eps : (r : ℝ) * (2 * ε) ≤ 1 / 8 := by
    have : 2 * ε ≤ ε / (d / 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hε_pos, hd_le16]
    exact (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg r)).trans hr_eps_d2
  let Ap' := (C p'.1 p'.2).filter fun y ↦ ∀ b : Fin r, b ≠ a →
    (d - ε - max (ε / 1) (2 * ε)) * (#(C (Q b).1 (Q b).2) : ℝ) ≤
      (#(G'.neighborFinset y ∩ C (Q b).1 (Q b).2) : ℝ)
  have hAp'_card := card_filter_forall_degree_ge_of_slicing hε_pos zero_lt_one le_rfl
    (by linarith only [hε_le_d2, hd_le16]) hm_pos G' (C p'.1 p'.2) (fun b ↦ C (Q b).1 (Q b).2)
    (fun b ↦ C (Q b).1 (Q b).2) a (hC_card _ _) (fun b ↦ hC_card _ _)
    (fun b hb ↦ let h := (hpp'_adj b hb).2; ⟨h.2.1, h.2.2⟩)
    (fun _ _ ↦ Finset.Subset.rfl) (fun b _ ↦ by rw [hC_card, one_mul])
  refine ⟨Ap', Finset.filter_subset _ _, ?_, fun y hyAp' ↦ ?_⟩
  · have hAp'_card' : (1 - (r : ℝ) * (2 * ε)) * (m : ℝ) ≤ (#Ap' : ℝ) := by
      simpa only [Ap', hmax_1] using hAp'_card
    rw [sub_mul, one_mul] at hAp'_card'
    have hmul := mul_le_mul_of_nonneg_right hr_2eps (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hAp'_card', hmul]
  · obtain ⟨hyC, hy_good⟩ := Finset.mem_filter.mp hyAp'
    let By : Fin r → Finset (Fin n) := fun b ↦ G'.neighborFinset y ∩ C (Q b).1 (Q b).2
    have hBy_ge : ∀ b : Fin r, b ≠ a → (d / 2) * (m : ℝ) ≤ (#(By b) : ℝ) := fun b hba ↦ by
      have hge := hy_good b hba; rw [hmax_1, hC_card] at hge
      have hε6 : ε ≤ d / 6 :=
        by rw [hα₂_def] at hε_le_α₂; nlinarith only [hε_le_α₂, hd_pos, hd_le16]
      have := mul_le_mul_of_nonneg_right (by linarith only [hε6] : d / 2 ≤ d - ε - 2 * ε)
        (Nat.cast_nonneg (α := ℝ) m)
      linarith only [hge, this]
    let Hy := (C p.1 p.2).filter fun u ↦ ∀ b : Fin r, b ≠ a →
      (d - ε - max (ε / (d / 2)) (2 * ε)) * (#(By b) : ℝ) ≤ (#(G'.neighborFinset u ∩ By b) : ℝ)
    have hHy_card : (1 - (r : ℝ) * (ε / (d / 2))) * (m : ℝ) ≤ (#Hy : ℝ) := by
      have h0 := card_filter_forall_degree_ge_of_slicing hε_pos (by positivity : 0 < d / 2)
        (by linarith only [hd_le16]) hε_le_d2 hm_pos G' (C p.1 p.2) (fun b ↦ C (Q b).1 (Q b).2) By a
        (hC_card _ _) (fun b ↦ hC_card _ _) (fun b hb ↦ let h := (hpp'_adj b hb).1; ⟨h.2.1, h.2.2⟩)
        (fun _ _ ↦ Finset.inter_subset_right) hBy_ge
      have hlhs : (1 - (r : ℝ) * (ε / (d / 2))) * (m : ℝ) =
          (1 - (r : ℝ) * max (ε / (d / 2)) (2 * ε)) * (m : ℝ) := by rw [hmax_d2]
      rw [hlhs]; exact h0
    let Aint := ((Ap ∩ Hy).erase x).erase y
    have hAint_card : α_c * (n : ℝ) ≤ (#Aint : ℝ) := by
      have hun : #(Ap ∪ Hy) ≤ m :=
        (Finset.card_le_card (Finset.union_subset hAp_sub (Finset.filter_subset _ _))).trans_eq
          (hC_card _ _)
      have hadd := Finset.card_union_add_card_inter Ap Hy
      have h1 : (#Ap : ℝ) + (#Hy : ℝ) = (#(Ap ∪ Hy) : ℝ) + (#(Ap ∩ Hy) : ℝ) := by
        exact_mod_cast hadd.symm
      have h2 : (#(Ap ∪ Hy) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hun
      have hmul := mul_le_mul_of_nonneg_right hr_eps_d2 (Nat.cast_nonneg (α := ℝ) m)
      have h3 : #(Ap ∩ Hy) ≤ #Aint + 2 := by
        dsimp only [Aint]
        have h3a := Finset.pred_card_le_card_erase (s := Ap ∩ Hy) (a := x)
        have h3b := Finset.pred_card_le_card_erase (s := (Ap ∩ Hy).erase x) (a := y)
        omega
      have h3r : (#(Ap ∩ Hy) : ℝ) ≤ (#Aint : ℝ) + 2 := by exact_mod_cast h3
      rw [sub_mul, one_mul] at hHy_card
      linarith only [hAp_card, hHy_card, hmul, h1, h2, h3r, hm_ge8, hα_c_le]
    refine hcat x y Aint (by simp [Aint]) (by simp [Aint]) hAint_card
      (fun u hu ↦ hAp_ch u (Finset.mem_inter.mp (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hu))).1) fun u hu ↦ ?_
    obtain ⟨huC, hu_good⟩ := Finset.mem_filter.mp
      (Finset.mem_inter.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))).2
    let T : Fin r → Finset (Fin n) := fun b ↦
      if b = a then ((C (Q a).1 (Q a).2).erase y).erase u else G'.neighborFinset u ∩ By b
    refine hβ₁_le.trans (card_orderedChains_one_ge_of_blocks hh2 hε_pos hd_pos
      (by linarith only [hd_le16]) hα₂_pos (by linarith only [hα₂_le_d2, hd_le16]) hε_le_α₂
      (le_min hε₂_d4 hε₂_e0) hq_ge hq_large hc hfib_pos hG'_le (Q := fun b ↦ C (Q b).1 (Q b).2)
      (T := T)
      (fun b₁ b₂ hb u hu v hv ↦
        intervalPartition_strictOrd n t (hQ_ord b₁ b₂ hb) (hC_sub_W _ _ hu) (hC_sub_W _ _ hv))
      (fun b ↦ hC_card (Q b).1 (Q b).2) (fun b₁ b₂ hb ↦ let h := hQ_cl b₁ b₂ hb; ⟨h.2.1, h.2.2⟩)
      (fun b ↦ by dsimp only [T]; split_ifs with hb
                  · subst hb; exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
                  · exact Finset.inter_subset_right.trans Finset.inter_subset_right)
      (fun b ↦ ?_) a (by simp [T]) (by simp [T])
      (fun b hb ↦ ⟨fun hyCb ↦ Finset.disjoint_left.mp (hW_disj (Set.mem_univ (Q b).1)
          (Set.mem_univ p'.1) (hR_ne_fst _ _ (hpp'_adj b hb).2.symm)) (hC_sub_W _ _ hyCb)
          (hC_sub_W _ _ hyC),
        fun huCb ↦ Finset.disjoint_left.mp (hW_disj (Set.mem_univ (Q b).1) (Set.mem_univ p.1)
          (hR_ne_fst _ _ (hpp'_adj b hb).1.symm)) (hC_sub_W _ _ huCb) (hC_sub_W _ _ huC)⟩)
      (fun b hb w hw ↦ ⟨intervalPartition_strictOrd n t (hpp'_gt b hb).2 (hC_sub_W _ _ hw)
          (hC_sub_W _ _ hyC),
        intervalPartition_strictOrd n t (hpp'_gt b hb).1 (hC_sub_W _ _ hw) (hC_sub_W _ _ huC)⟩)
      (fun b hb w hw ↦ ⟨intervalPartition_strictOrd n t (hpp'_lt b hb).2 (hC_sub_W _ _ hyC)
          (hC_sub_W _ _ hw),
        intervalPartition_strictOrd n t (hpp'_lt b hb).1 (hC_sub_W _ _ huC) (hC_sub_W _ _ hw)⟩)
      (fun b hb w hw ↦ by
        simp only [T, ite_eq_right hb, By, Finset.mem_inter] at hw
        exact ⟨hG'_le ((G'.mem_neighborFinset y w).mp hw.2.1),
          hG'_le ((G'.mem_neighborFinset u w).mp hw.1)⟩))
    dsimp only [T]; split_ifs with hb
    · have h1 := Finset.pred_card_le_card_erase (s := C (Q a).1 (Q a).2) (a := y)
      have h2 := Finset.pred_card_le_card_erase (s := (C (Q a).1 (Q a).2).erase y) (a := u)
      rw [hC_card] at h1; omega
    · have hge := hu_good b hb; rw [hmax_d2] at hge
      have hBy_b := hBy_ge b hb
      have h1 : d / 4 ≤ d - ε - ε / (d / 2) := by
        have : ε ≤ d / 4 := by rw [hα₂_def] at hε_le_α₂; nlinarith only [hε_le_α₂, hd_pos, hd_le16]
        linarith only [this, hεd_le, hε₂_d4, hd_pos]
      have h2 : (d ^ 2 / 8) * (m : ℝ) ≤ (#(G'.neighborFinset u ∩ By b) : ℝ) := by
        have := mul_le_mul h1 hBy_b (by positivity) (by linarith only [h1, hd_pos])
        nlinarith only [hge, this, hd_pos, Nat.cast_nonneg (α := ℝ) m]
      exact_mod_cast hq_le.trans h2

/-- Helper for embedding `Fin r → Fin (r + 1)` avoiding `drop` around `(i, j)`. -/
private lemma sorted_clique_avoid_bounds {r : ℕ} {i j : Fin (r + 1)} (hr : 0 < r)
    (hrel : i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    let drop : Fin (r + 1) :=
      if i = j then (if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      else if i < j then j else i
    let emb : Fin r → Fin (r + 1) := fun b ↦
      if b.val < drop.val then ⟨b.val, by omega⟩ else ⟨b.val + 1, by omega⟩
    have ha_lt :
        (if i = j then (if i.val < drop.val then i.val else i.val -
            1) else min i.val j.val) < r := by
      dsimp only [drop]; split_ifs <;> have := i.isLt <;> have := j.isLt <;> omega
    let a : Fin r :=
      ⟨if i = j then (if i.val < drop.val then i.val else i.val - 1) else min i.val j.val, ha_lt⟩
    StrictMono emb ∧
    (∀ b : Fin r, b < a → emb b < i ∧ emb b < j) ∧
    (∀ b : Fin r, a < b → i < emb b ∧ j < emb b) := by
  intro drop emb ha_lt a
  have hmono : StrictMono emb := fun b₁ b₂ hlt ↦ Fin.lt_def.mpr (by
    have h12 : b₁.val < b₂.val := hlt; dsimp only [emb]; split_ifs <;> dsimp only <;> omega)
  have hlt_iff : ∀ b : Fin r,
      ((emb b).val < i.val ∧ (emb b).val < j.val ↔ b.val < a.val) ∧
      (i.val < (emb b).val ∧ j.val < (emb b).val ↔ a.val < b.val) := fun b ↦ by
    rcases hrel with rfl | hup | hdn
    · by_cases hi0 : i.val = 0
      · have hd1 : drop.val = 1 := by simp [drop, hi0]
        have ha0 : a.val = 0 := by simp [a, hd1, hi0]
        dsimp only [emb]; split_ifs <;> dsimp only <;> omega
      · have hd0 : drop.val = 0 := by simp [drop, hi0]
        have hai : a.val = i.val - 1 := by simp [a, hd0]
        have hemb : (emb b).val = b.val + 1 := by simp [emb, hd0]
        omega
    · have hne : i ≠ j := fun h ↦ by subst h; omega
      have hij : i < j := Fin.lt_def.mpr (by omega)
      have hdj : drop.val = j.val := by simp [drop, hne, hij]
      have hai : a.val = i.val := by simp [a, hne, min_eq_left (by omega : i.val ≤ j.val)]
      dsimp only [emb]; split_ifs <;> dsimp only <;> omega
    · have hne : i ≠ j := fun h ↦ by subst h; omega
      have hnot : ¬ i < j := Fin.not_lt.mpr (Fin.le_def.mpr (by omega))
      have hdi : drop.val = i.val := by simp [drop, hne, hnot]
      have haj : a.val = j.val := by simp [a, hne, min_eq_right (by omega : j.val ≤ i.val)]
      dsimp only [emb]; split_ifs <;> dsimp only <;> omega
  exact ⟨hmono, fun b hb ↦ ⟨Fin.lt_def.mpr ((hlt_iff b).1.mpr hb).1,
      Fin.lt_def.mpr ((hlt_iff b).1.mpr hb).2⟩,
    fun b hb ↦ ⟨Fin.lt_def.mpr ((hlt_iff b).2.mpr hb).1,
      Fin.lt_def.mpr ((hlt_iff b).2.mpr hb).2⟩⟩

/-- Dense chain-building engine for `blt_ordered_absorbing`: given regularity data `(W0, C, G')`
for `Gp ≤ G` on `Fin n`, establishes `β (2 * r + 1) * n ^ ((2 * r + 2) * h - 1)` ordered chains
between every pair of vertices `x, y : Fin n`. -/
private lemma blt_all_pairs_orderedChains {h n r t ℓ m q : ℕ} {η' d ε α₂ α_c β₁ : ℝ}
    {β : ℕ → ℝ} (hh2 : 2 ≤ h) (hr2 : 2 ≤ r) (ht_pos : 0 < t) (hℓ1 : 1 ≤ ℓ) (hm_pos : 0 < m)
    (hη'_pos : 0 < η') (hd_pos : 0 < d) (hd_le16 : d ≤ 1 / 16)
    (hα₂_pos : 0 < α₂) (hα₂_def : α₂ = d ^ 2 / 16)
    (hε_pos : 0 < ε) (hε_le_α₂ : ε ≤ α₂)
    (hε₂_le : ε / α₂ ≤ min (d / 4) (min (1 / (8 * (r : ℝ))) ((d / 4) ^ h / (2 + (h : ℝ)))))
    (h2εd : 2 * ε + d ≤ η' / 4)
    (hm_ge8 : (8 : ℝ) ≤ (m : ℝ)) (hα_c_le : α_c * (n : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ))
    (hq_ge : α₂ * (m : ℝ) ≤ (q : ℝ)) (hq_le : (q : ℝ) ≤ (d ^ 2 / 8) * (m : ℝ))
    (hq_large : (h : ℝ) - 1 ≤ (d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ))
    (hβ₁_le : β₁ * (n : ℝ) ^ (h - 1) ≤
      (((d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ)) ^ (h - 1)) / ((h - 1).factorial : ℝ))
    (hβ0 : β 0 = β₁)
    (H : SimpleGraph (Fin h)) {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c)
    (hfib_pos : ∀ a : Fin r, 1 ≤ #(Finset.univ.filter fun w : Fin h ↦ c w = a))
    (G Gp G' : SimpleGraph (Fin n)) [DecidableRel Gp.Adj] [DecidableRel G'.Adj]
    (hGp_le : Gp ≤ G) (hG'_le : G' ≤ Gp)
    (W0 : Fin t → Finset (Fin n)) (C : Fin t → Fin ℓ → Finset (Fin n))
    (hC_disj : ∀ i : Fin t, (Set.univ : Set (Fin ℓ)).PairwiseDisjoint (C i))
    (hW0_union : ∀ i : Fin t, W0 i ∪ Finset.univ.biUnion (C i) = intervalPartition n t i)
    (hW0_card : ∀ i : Fin t, (#(W0 i) : ℝ) ≤ ε * (n : ℝ) / (t : ℝ))
    (hC_card : ∀ i : Fin t, ∀ j : Fin ℓ, #(C i j) = m)
    (hW_indep : ∀ i : Fin t, Gp.IsIndepSet (intervalPartition n t i : Set (Fin n)))
    (hdeg_G' : ∀ x : Fin n, (Gp.degree x : ℝ) - (d + ε) * (n : ℝ) ≤ (G'.degree x : ℝ))
    (hreg : ∀ i i' : Fin t, ∀ j j' : Fin ℓ,
      (G'.IsUniform ε (C i j) (C i' j') ∧ d ≤ (G'.edgeDensity (C i j) (C i' j') : ℝ)) ∨
      (∀ u ∈ C i j, ∀ v ∈ C i' j', ¬ G'.Adj u v))
    (hGp_minDeg : (1 - 1 / (r : ℝ) + η' / 2) * (n : ℝ) ≤ (Gp.minDegree : ℝ))
    (hcat_step : ∀ k < 2 * r + 1, ∀ (x y : Fin n) (A : Finset (Fin n)),
      x ∉ A → y ∉ A → α_c * (n : ℝ) ≤ (#A : ℝ) →
      (∀ z ∈ A, β k * (n : ℝ) ^ ((k + 1) * h - 1) ≤
        (#(H.orderedChains G ((k + 1) * h - 1) x z) : ℝ)) →
      (∀ z ∈ A, β₁ * (n : ℝ) ^ (h - 1) ≤ (#(H.orderedChains G (h - 1) y z) : ℝ)) →
      β (k + 1) * (n : ℝ) ^ ((k + 2) * h - 1) ≤
        (#(H.orderedChains G ((k + 2) * h - 1) x y) : ℝ)) :
    ∀ x y : Fin n, β (2 * r + 1) * (n : ℝ) ^ ((2 * r + 2) * h - 1) ≤
      (#(H.orderedChains G ((2 * r + 2) * h - 1) x y) : ℝ) := by
  classical
  let W := intervalPartition n t
  have hW_disj := intervalPartition_pairwiseDisjoint n t
  have hW_union := intervalPartition_biUnion (n := n) ht_pos
  have hC_sub_W : ∀ i j, C i j ⊆ W i := fun i j ↦
    (Finset.subset_biUnion_of_mem (C i) (Finset.mem_univ j)).trans
      (Finset.subset_union_right.trans (hW0_union i).subset)
  have hG'_indep_W : ∀ i : Fin t, G'.IsIndepSet (W i : Set (Fin n)) := fun i u hu v hv hne hadj ↦
    hW_indep i hu hv hne (hG'_le hadj)
  have hC_indep : ∀ i j, G'.IsIndepSet (C i j : Set (Fin n)) := fun i j u hu v hv hne hadj ↦
    hG'_indep_W i (hC_sub_W i j hu) (hC_sub_W i j hv) hne hadj
  have hq_le_m2 : q ≤ m - 2 := by
    have hd2 : d ^ 2 / 8 ≤ 1 / 2 := by nlinarith only [hd_pos, hd_le16]
    have hnat : (q : ℝ) + 2 ≤ (m : ℝ) := by nlinarith only [hq_le, hd2, hm_ge8]
    have : q + 2 ≤ m := by exact_mod_cast hnat
    omega
  let R := G'.multipartiteReducedGraph C ε d
  have hR_ne_fst : ∀ p q : Fin t × Fin ℓ, R.Adj p q → p.1 ≠ q.1 := fun _ _ hadj ↦
    multipartiteReducedGraph_ne_fst_of_adj hd_pos hC_sub_W hG'_indep_W hadj
  have hR_ne : Nonempty (Fin t × Fin ℓ) := ⟨(⟨0, ht_pos⟩, ⟨0, hℓ1⟩)⟩
  have hR_minDeg : ∀ [DecidableRel R.Adj],
      (1 - 1 / (r : ℝ) + η' / 4) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤ (R.minDegree : ℝ) := by
    intro _
    have h1 := minDegree_multipartiteReducedGraph_ge Gp G' W W0 C hm_pos hW_disj hW_union
      hC_disj hW0_union (fun i ↦ by simpa using hW0_card i) hC_card hC_indep
      (fun x ↦ by simpa using hdeg_G' x) hreg (by simpa using hGp_minDeg)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hcoeff : 1 - 1 / (r : ℝ) + η' / 4 ≤ 1 - 1 / (r : ℝ) + η' / 2 - 2 * ε - d := by
      linarith only [h2εd]
    exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)).trans
      (by simpa [Nat.cast_mul] using h1)
  have hR_minDeg' : (1 - 1 / (r : ℝ) + η' / 4) * (Fintype.card (Fin t × Fin ℓ) : ℝ) ≤
      (R.minDegree : ℝ) := hR_minDeg
  let Rich (k : ℕ) (x : Fin n) (p : Fin t × Fin ℓ) : Prop :=
    ∃ A : Finset (Fin n), A ⊆ C p.1 p.2 ∧ (3 / 4 : ℝ) * (m : ℝ) ≤ (#A : ℝ) ∧
      ∀ z ∈ A, β k * (n : ℝ) ^ ((k + 1) * h - 1) ≤
        (#(H.orderedChains G ((k + 1) * h - 1) x z) : ℝ)
  have hrich_adj_walk : ∀ {k₀ : ℕ}, k₀ + r ≤ 2 * r → ∀ {x : Fin n} {p q : Fin t × Fin ℓ},
      R.Adj p q → Rich k₀ x p → Rich (k₀ + r) x q := by
    intro k₀ hk₀ x p q hpq hRp
    have hcl2 : R.IsClique (({p, q} : Finset (Fin t × Fin ℓ)) : Set (Fin t × Fin ℓ)) := by
      intro u hu v hv hne
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact hpq
      · exact hpq.symm
      · exact (hne rfl).elim
    obtain ⟨Kset, hsub2, -, hKcard, hKcl⟩ := exists_clique_extend R hR_minDeg'
      (Finset.subset_univ {p, q}) hcl2 (r + 1) (by rw [Finset.card_pair hpq.ne]; omega)
      fun m' hm ↦ by
        rw [Finset.card_univ]
        have hVpos : (0 : ℝ) < (Fintype.card (Fin t × Fin ℓ) : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1 : (m' : ℝ) * (1 / (r : ℝ)) ≤ 1 := by
          rw [mul_one_div]; exact (div_le_one hrpos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp hm)
        have hlt : (m' : ℝ) * (1 / (r : ℝ) - η' / 4) < 1 := by
          by_cases hm0 : m' = 0
          · subst hm0; norm_num
          · have : 0 < (m' : ℝ) * (η' / 4) := by positivity
            linarith only [hm1, this]
        rw [← mul_assoc]
        exact (mul_lt_mul_of_pos_right hlt hVpos).trans_eq (one_mul _)
    obtain ⟨f, -, hf_surj, hf_ord, hf_adj⟩ := exists_sorted_clique_of_ne_fst hR_ne_fst hKcard hKcl
    obtain ⟨ip, hip⟩ := hf_surj p (hsub2 (by simp))
    obtain ⟨iq, hiq⟩ := hf_surj q (hsub2 (by simp))
    have hstep_f : ∀ k (i j : Fin (r + 1)), k < 2 * r →
        (i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
        Rich k x (f i) → Rich (k + 1) x (f j) := by
      intro k i j hk hrel ⟨Ap, hAp_sub, hAp_card, hAp_ch⟩
      let drop : Fin (r + 1) :=
        if i = j then (if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        else if i < j then j else i
      let emb : Fin r → Fin (r + 1) := fun b ↦
        if b.val < drop.val then ⟨b.val, by omega⟩ else ⟨b.val + 1, by omega⟩
      have ha_lt :
          (if i = j then (if i.val < drop.val then i.val else i.val -
              1) else min i.val j.val) < r := by
        dsimp only [drop]; split_ifs <;> have := i.isLt <;> have := j.isLt <;> omega
      let a : Fin r :=
        ⟨if i = j then (if i.val < drop.val then i.val else i.val - 1) else min i.val j.val, ha_lt⟩
      obtain ⟨hemb_mono, hba_lt, hab_lt⟩ := sorted_clique_avoid_bounds (by omega) hrel
      exact richChain_step hh2 hr2 hm_pos hd_pos hd_le16 hα₂_pos hα₂_def hε_pos hε_le_α₂ hε₂_le
        hm_ge8 hα_c_le hq_ge hq_le hq_le_m2 hq_large hβ₁_le H hc hfib_pos G G'
        (hG'_le.trans hGp_le) C hC_sub_W hC_card hR_ne_fst (hcat_step k (by omega))
        (fun b ↦ f (emb b)) a (fun b₁ b₂ h ↦ hf_ord _ _ (hemb_mono h))
        (fun b₁ b₂ h ↦ hf_adj _ _ (hemb_mono.injective.ne h))
        (fun b hb ↦ by
          rcases lt_or_gt_of_ne hb with hlt | hgt
          · have ⟨h1, h2⟩ := hba_lt b hlt; exact ⟨hf_adj _ _ h1.ne', hf_adj _ _ h2.ne'⟩
          · have ⟨h1, h2⟩ := hab_lt b hgt; exact ⟨hf_adj _ _ h1.ne, hf_adj _ _ h2.ne⟩)
        (fun b hb ↦ let ⟨h1, h2⟩ := hba_lt b hb; ⟨hf_ord _ _ h1, hf_ord _ _ h2⟩)
        (fun b hb ↦ let ⟨h1, h2⟩ := hab_lt b hb; ⟨hf_ord _ _ h1, hf_ord _ _ h2⟩)
        hAp_sub hAp_card hAp_ch
    rw [← hiq]
    exact prop_walk_sorted_clique (fun k u ↦ Rich k x u) f hstep_f ip iq r hk₀
      (by have := ip.isLt; have := iq.isLt; omega) (hip.symm ▸ hRp)
  intro x y
  obtain ⟨px, Ax₀, hAx₀_sub, hAx₀_card, hAx₀_ch⟩ := exists_richChain_base hh2 hr2 ht_pos hℓ1 hm_pos
    hη'_pos hd_pos hd_le16 hα₂_pos hα₂_def hε_pos hε_le_α₂ hε₂_le h2εd hq_ge hq_le hq_le_m2
    hq_large hβ₁_le H hc hfib_pos G Gp G' hGp_le hG'_le W0 C hC_disj hW0_union hW0_card hC_card
    hW_indep hGp_minDeg hR_minDeg x
  obtain ⟨py, Ay, hAy_sub, hAy_card, hAy_ch⟩ := exists_richChain_base hh2 hr2 ht_pos hℓ1 hm_pos
    hη'_pos hd_pos hd_le16 hα₂_pos hα₂_def hε_pos hε_le_α₂ hε₂_le h2εd hq_ge hq_le hq_le_m2
    hq_large hβ₁_le H hc hfib_pos G Gp G' hGp_le hG'_le W0 C hC_disj hW0_union hW0_card hC_card
    hW_indep hGp_minDeg hR_minDeg y
  have hR_half : (Fintype.card (Fin t × Fin ℓ) : ℝ) / 2 < (R.minDegree : ℝ) := by
    have hVpos : (0 : ℝ) < (Fintype.card (Fin t × Fin ℓ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h12 : (1 / 2 : ℝ) < 1 - 1 / (r : ℝ) + η' / 4 := by
      have : (1 : ℝ) / (r : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr2)
      linarith only [this, hη'_pos]
    have := mul_lt_mul_of_pos_right h12 hVpos; linarith only [this, hR_minDeg']
  obtain ⟨u, hpxu, hpyu⟩ := exists_common_neighbor_of_minDegree_gt_half R hR_half px py
  have hRx0 : Rich 0 x px :=
    ⟨Ax₀, hAx₀_sub, hAx₀_card, fun z hz ↦ by simpa [hβ0, one_mul] using hAx₀_ch z hz⟩
  have hRx_u : Rich r x u := by simpa using hrich_adj_walk (k₀ := 0) (by omega) hpxu hRx0
  have hRx_py : Rich (2 * r) x py := by
    simpa [two_mul] using hrich_adj_walk (k₀ := r) (by omega) hpyu.symm hRx_u
  obtain ⟨Ax, hAx_sub, hAx_card, hAx_ch⟩ := hRx_py
  let Axy := ((Ax ∩ Ay).erase x).erase y
  have hAxy_card : α_c * (n : ℝ) ≤ (#Axy : ℝ) := by
    have hun : #(Ax ∪ Ay) ≤ m :=
      (Finset.card_le_card (Finset.union_subset hAx_sub hAy_sub)).trans_eq (hC_card _ _)
    have hadd := Finset.card_union_add_card_inter Ax Ay
    have h1 : (#Ax : ℝ) + (#Ay : ℝ) = (#(Ax ∪ Ay) : ℝ) + (#(Ax ∩ Ay) : ℝ) := by
      exact_mod_cast hadd.symm
    have h2 : (#(Ax ∪ Ay) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hun
    have h3 : #(Ax ∩ Ay) ≤ #Axy + 2 := by
      dsimp only [Axy]
      have h3a := Finset.pred_card_le_card_erase (s := Ax ∩ Ay) (a := x)
      have h3b := Finset.pred_card_le_card_erase (s := (Ax ∩ Ay).erase x) (a := y)
      omega
    have h3r : (#(Ax ∩ Ay) : ℝ) ≤ (#Axy : ℝ) + 2 := by exact_mod_cast h3
    linarith only [hAx_card, hAy_card, h1, h2, h3r, hm_ge8, hα_c_le]
  exact hcat_step (2 * r) (Nat.lt_succ_self _) x y Axy (by simp [Axy]) (by simp [Axy]) hAxy_card
    (fun z hz ↦ hAx_ch z (Finset.mem_inter.mp (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hz))).1)
    (fun z hz ↦ hAy_ch z (Finset.mem_inter.mp (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase hz))).2)
end BLTAbsorbingHelpers

/-- **Balogh–Li–Treglown Absorbing Theorem.** For every ordered graph `H` on `Fin h` (`1 ≤ h`)
and every `η > 0`, there exist `n₀ : ℕ` and `0 < ν ≤ η` such that every ordered graph `G` on
`n ≥ n₀` vertices with minimum degree `δ(G) ≥ (1 - 1 / χ_<(H) + η) * n` contains an absorbing set
`Abs` of size at most `ν * n` that absorbs every disjoint vertex set `W` with `h ∣ #W` and
`#W ≤ ν ^ 3 * n`. -/
theorem blt_ordered_absorbing {h : ℕ} (hh : 1 ≤ h) (H : SimpleGraph (Fin h))
    {η : ℝ} (hη : 0 < η) :
    ∃ (n₀ : ℕ) (ν : ℝ), 0 < ν ∧ ν ≤ η ∧
      ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (1 - 1 / (H.intervalChromaticNumber : ℝ) + η) * (n : ℝ) ≤ (G.minDegree : ℝ) →
        ∃ Abs : Finset (Fin n),
          (#Abs : ℝ) ≤ ν * (n : ℝ) ∧
          ∀ W : Finset (Fin n), Disjoint W Abs → h ∣ #W →
            (#W : ℝ) ≤ ν ^ 3 * (n : ℝ) → H.IsOrderedAbsorbingSet G Abs W := by
  classical
  have : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  set r : ℕ := H.intervalChromaticNumber
  have hr1 : 1 ≤ r := one_le_intervalChromaticNumber H
  by_cases hr_eq1 : r = 1
  · have hbot : H = ⊥ := intervalChromaticNumber_eq_one_iff.mp hr_eq1
    refine ⟨0, min η 1, lt_min hη zero_lt_one, min_le_left _ _, fun n _ G _ _ ↦ ⟨∅, ?_, ?_⟩⟩
    · simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · intro W _ hWdvd _; rw [hbot]
      exact ⟨HasPerfectOrderedTilingOn.empty _ G, by
        simpa only [Finset.union_empty] using hasPerfectOrderedTilingOn_bot G hWdvd⟩
  · have hr2 : 2 ≤ r := by omega
    have hh2 : 2 ≤ h :=
      hr2.trans ((intervalChromaticNumber_le_card H).trans_eq (Fintype.card_fin h))
    obtain ⟨c, hc⟩ := exists_isMonotoneIntervalColoring_intervalChromaticNumber H
    have hfib_pos : ∀ a : Fin r, 1 ≤ #(Finset.univ.filter fun w : Fin h ↦ c w = a) := fun a ↦
      (nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber hc a).card_pos
    set η' : ℝ := min η (1 / 2)
    have hη'_pos : 0 < η' := lt_min hη (by norm_num)
    set t : ℕ := ⌈4 / η'⌉₊ + 2
    have ht2 : 2 ≤ t := by omega
    have ht_pos : 0 < t := by omega
    set d : ℝ := η' / 8
    have hd_pos : 0 < d := by positivity
    have hd_le16 : d ≤ 1 / 16 := by dsimp only [d, η']; linarith [min_le_right η (1 / 2)]
    set α₂ : ℝ := d ^ 2 / 16
    have hα₂_pos : 0 < α₂ := by positivity
    set δ_tgt : ℝ := min (d / 4) (min (1 / (8 * (r : ℝ))) ((d / 4) ^ h / (2 + (h : ℝ))))
    have hδ_tgt_pos : 0 < δ_tgt := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    set ε : ℝ := α₂ * δ_tgt
    have hε_pos : 0 < ε := mul_pos hα₂_pos hδ_tgt_pos
    have hε_le_α₂ : ε ≤ α₂ := mul_le_of_le_one_right hα₂_pos.le
      ((min_le_left _ _ : δ_tgt ≤ d / 4).trans (by linarith))
    have hε_div_α₂ : ε / α₂ = δ_tgt := mul_div_cancel_left₀ δ_tgt hα₂_pos.ne'
    have h2εd : 2 * ε + d ≤ η' / 4 := by
      have hδd4 : δ_tgt ≤ d / 4 := min_le_left _ _
      have : ε ≤ d / 64 := by dsimp only [ε, α₂]; nlinarith only [hδd4, hd_pos, hd_le16]
      dsimp only [d] at *; linarith only [this, hd_pos]
    obtain ⟨L₀, hreg_lem⟩ := multipartite_regularity_degree_form t ht2 hε_pos 1
    have hL₀_pos : 0 < L₀ := by
      by_contra h0; push Not at h0
      obtain ⟨ℓ, _, _, _, _, _, h1, h2, _⟩ := hreg_lem (d := 1) zero_lt_one le_rfl
        (⊥ : SimpleGraph (Fin t)) (fun i ↦ ({i} : Finset (Fin t))) (by simp; omega)
        (fun i _ j _ hij ↦ by simp [hij]) (by ext x; simp) (fun _ _ ↦ by simp)
        (fun _ _ _ _ _ _ h ↦ h)
      omega
    set m_ratio : ℝ := 1 / (2 * (t : ℝ) * (L₀ : ℝ))
    have hm_ratio_pos : 0 < m_ratio := by positivity
    set α_c : ℝ := m_ratio / 4; have hα_c_pos : 0 < α_c := by positivity
    set q_ratio : ℝ := α₂ * m_ratio; have hq_ratio_pos : 0 < q_ratio := by positivity
    set β₁ : ℝ := (((d / 4) ^ h / (2 + (h : ℝ)) * q_ratio) ^ (h - 1)) / ((h - 1).factorial : ℝ)
    have hβ₁_pos : 0 < β₁ := by positivity
    set K : ℕ := 2 * r + 1; set s_tot : ℕ := 2 * r + 2
    obtain ⟨β, N_cat, hβ_pos, hβ0, hcat_step⟩ :=
      exists_iterated_concat_params hh hα_c_pos hβ₁_pos K
    set ξ : ℝ := min (β K) (min (2 * η) (1 / ((s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3)))
    have hξ_pos : 0 < ξ := lt_min (hβ_pos K le_rfl) (lt_min (by positivity) (by positivity))
    obtain ⟨N_lm, hlm⟩ := lo_markstrom_ordered_absorbing hh (by omega : 1 ≤ s_tot) hξ_pos H
    set ν : ℝ := (ξ / 2) ^ h / 4
    have hξ2_le1 : ξ / 2 ≤ 1 := by
      have h1 : ξ ≤ 1 / ((s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hden : (1 : ℝ) ≤ (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3 := by
        have hnat : 1 ≤ s_tot ^ 2 * h ^ 3 :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hh)
        exact_mod_cast hnat
      linarith [h1.trans ((div_le_one (by positivity)).mpr hden)]
    have hξ2_pow : (ξ / 2) ^ h ≤ ξ / 2 :=
      (pow_le_pow_of_le_one (by positivity) hξ2_le1 hh).trans_eq (pow_one _)
    have hν_le_η : ν ≤ η := by
      have := (min_le_right _ _ : ξ ≤ _).trans (min_le_left (2 * η) _); dsimp only [ν]; linarith
    have hν3_le : ν ^ 3 ≤ (ξ / 2) ^ (2 * h) / (32 * (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) := by
      have h1 : (ξ / 2) ^ h ≤ 1 / ((s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) := by
        have := (min_le_right _ _ : ξ ≤ _).trans (min_le_right (2 * η) _); linarith
      have hrew : ν ^ 3 = (ξ / 2) ^ (2 * h) * ((ξ / 2) ^ h / 64) := by
        dsimp only [ν]; rw [div_pow, ← pow_mul, show h * 3 = 2 * h + h by ring, pow_add]; ring
      rw [hrew]
      have hpos32 : (0 : ℝ) < (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3 := by positivity
      have hstep : (ξ / 2) ^ h / 64 ≤ 1 / (32 * (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) :=
        (div_le_div_of_nonneg_right h1 (by norm_num)).trans <|
          (show (1 / ((s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3)) / 64 =
            1 / (64 * (s_tot : ℝ) ^ 2 * (h : ℝ) ^ 3) by ring).le.trans
            (one_div_le_one_div_of_le (by linarith) (by linarith))
      exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring)
    set N_m1 : ℕ := ⌈(8 : ℝ) / m_ratio⌉₊ + ⌈(8 : ℝ) / q_ratio⌉₊ +
      ⌈((h : ℝ) * (2 + (h : ℝ))) / ((d / 4) ^ h * q_ratio)⌉₊ + ⌈(8 : ℝ) / η'⌉₊ + 2
    refine ⟨max (max L₀ N_lm) (max N_cat N_m1), ν, by positivity, hν_le_η, fun n hn G _ hdegG ↦ ?_⟩
    have hn_L₀ : L₀ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn_lm : N_lm ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn_cat : N_cat ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hn_m1 : N_m1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    let W := intervalPartition n t
    have hW_disj := intervalPartition_pairwiseDisjoint n t
    have hW_union := intervalPartition_biUnion (n := n) ht_pos
    have hW_bal : ∀ i j : Fin t, #(W i) ≤ #(W j) + 1 := fun i j ↦ by
      rw [card_intervalPartition ht_pos i, card_intervalPartition ht_pos j]; split_ifs <;> omega
    let Gp : SimpleGraph (Fin n) :=
      { Adj := fun u v ↦ G.Adj u v ∧ ∀ i : Fin t, ¬ (u ∈ W i ∧ v ∈ W i)
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun i ⟨hv, hu⟩ ↦ h2 i ⟨hu, hv⟩⟩⟩
        loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
    have hGp_minDeg : (1 - 1 / (r : ℝ) + η' / 2) * (n : ℝ) ≤ (Gp.minDegree : ℝ) := by
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
      obtain ⟨x, hx⟩ := Gp.exists_minimal_degree_vertex; rw [hx]
      obtain ⟨ix, -, hix⟩ := Finset.mem_biUnion.mp (hW_union.symm ▸ Finset.mem_univ x)
      have hsub_nbr : G.neighborFinset x \ W ix ⊆ Gp.neighborFinset x := fun y hy ↦ by
        obtain ⟨hyG, hyW⟩ := Finset.mem_sdiff.mp hy
        refine (Gp.mem_neighborFinset x y).mpr
          ⟨(G.mem_neighborFinset x y).mp hyG, fun i ⟨hxi, hyi⟩ ↦ ?_⟩
        have hi : i = ix := by
          by_contra hne
          exact Finset.disjoint_left.mp (hW_disj (Set.mem_univ i) (Set.mem_univ ix) hne) hxi hix
        exact hyW (hi ▸ hyi)
      have hdeg_ge : G.degree x ≤ Gp.degree x + #(W ix) := by
        rw [← G.card_neighborFinset_eq_degree, ← Gp.card_neighborFinset_eq_degree]
        have := Finset.card_sdiff_add_card_inter (G.neighborFinset x) (W ix)
        have := Finset.card_le_card hsub_nbr
        have := Finset.card_le_card
          (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := W ix))
        omega
      have hWix_le : (#(W ix) : ℝ) ≤ (n : ℝ) / (t : ℝ) + 1 := by
        rw [card_intervalPartition ht_pos ix]
        have hdiv : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le n t)
        split_ifs <;> push_cast <;> linarith
      have hnt_le : (n : ℝ) / (t : ℝ) ≤ (η' / 4) * (n : ℝ) := by
        have ht_ge : 4 / η' ≤ (t : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4 / η'⌉₊ ≤ t by omega))
        rw [div_le_iff₀ (by positivity)]
        nlinarith [(div_le_iff₀ hη'_pos).mp ht_ge]
      have h1_le : (1 : ℝ) ≤ (η' / 8) * (n : ℝ) := by
        have h8 : 8 / η' ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈8 / η'⌉₊ ≤ n by omega))
        linarith [(div_le_iff₀ hη'_pos).mp h8]
      have hGx : (1 - 1 / (r : ℝ) + η') * (n : ℝ) ≤ (G.degree x : ℝ) :=
        ((mul_le_mul_of_nonneg_right (by linarith [min_le_left η (1 / 2)])
          (Nat.cast_nonneg n)).trans hdegG).trans (Nat.cast_le.mpr (G.minDegree_le_degree x))
      have hdeg_r : (G.degree x : ℝ) ≤ (Gp.degree x : ℝ) + (#(W ix) : ℝ) := by
        exact_mod_cast hdeg_ge
      linarith
    obtain ⟨ℓ, m, W0, C, G', instG', hℓ1, hℓ_L₀, hm_pos, hG'_le, hW0_disj, hC_disj, hW0_union,
      hW0_card, hC_card, hdeg_G', hreg⟩ :=
      hreg_lem hd_pos (by linarith) Gp W (by simpa using hn_L₀) hW_disj hW_union hW_bal
        (fun i u hu v hv _ hadj ↦ hadj.2 i ⟨hu, hv⟩)
    have hm_lb : m_ratio * (n : ℝ) ≤ (m : ℝ) := by
      have htot : (t : ℝ) * (ℓ : ℝ) * (m : ℝ) + ∑ i : Fin t, (#(W0 i) : ℝ) = (n : ℝ) := by
        have hsumW : ∑ i : Fin t, #(W i) = n := by
          rw [← Finset.card_biUnion (fun a _ b _ hab ↦
            hW_disj (Set.mem_univ a) (Set.mem_univ b) hab), hW_union, Finset.card_univ,
            Fintype.card_fin]
        have hper : ∀ i : Fin t, #(W i) = #(W0 i) + ℓ * m := fun i ↦ by
          rw [← hW0_union i, Finset.card_union_of_disjoint (hW0_disj i),
            Finset.card_biUnion (fun a _ b _ hab ↦
              hC_disj i (Set.mem_univ a) (Set.mem_univ b) hab)]
          simp [hC_card i]
        simp_rw [hper] at hsumW
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at hsumW
        exact_mod_cast (show t * ℓ * m + ∑ i : Fin t, #(W0 i) = n by linarith)
      have hW0_sum : ∑ i : Fin t, (#(W0 i) : ℝ) ≤ ε * (n : ℝ) := by
        refine (Finset.sum_le_sum fun i _ ↦ by simpa using hW0_card i).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ht_pos.ne')]
      have hε_half : ε ≤ 1 / 2 := hε_le_α₂.trans (by dsimp only [α₂]; nlinarith)
      have hℓ_r : (ℓ : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hℓ_L₀
      have h12 : (1 / 2 : ℝ) * (n : ℝ) ≤ (t : ℝ) * (ℓ : ℝ) * (m : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hε_half (Nat.cast_nonneg n)]
      have hmul : (t : ℝ) * (ℓ : ℝ) * (m : ℝ) ≤ (t : ℝ) * (L₀ : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ_r (Nat.cast_nonneg t))
          (Nat.cast_nonneg m)
      dsimp only [m_ratio]; rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    have hm_ge8 : (8 : ℝ) ≤ (m : ℝ) := by
      have h1 : 8 / m_ratio ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈8 / m_ratio⌉₊ ≤ n by omega))
      linarith [(div_le_iff₀ hm_ratio_pos).mp h1]
    set q : ℕ := ⌊(d ^ 2 / 8) * (m : ℝ)⌋₊
    have hq_ge : α₂ * (m : ℝ) ≤ (q : ℝ) := by
      have h1 : 8 / q_ratio ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈8 / q_ratio⌉₊ ≤ n by omega))
      have h2 : q_ratio * (n : ℝ) ≤ α₂ * (m : ℝ) := by
        dsimp only [q_ratio]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm_lb hα₂_pos.le
      have hfl : (d ^ 2 / 8) * (m : ℝ) - 1 < (q : ℝ) := Nat.sub_one_lt_floor _
      dsimp only [α₂] at *; linarith [(div_le_iff₀ hq_ratio_pos).mp h1]
    have hq_ge_n : q_ratio * (n : ℝ) ≤ (q : ℝ) := by
      have h1 : q_ratio * (n : ℝ) ≤ α₂ * (m : ℝ) := by
        dsimp only [q_ratio]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm_lb hα₂_pos.le
      exact h1.trans hq_ge
    have hq_large : (h : ℝ) - 1 ≤ (d / 4) ^ h / (2 + (h : ℝ)) * (q : ℝ) := by
      have h1 : ((h : ℝ) * (2 + (h : ℝ))) / ((d / 4) ^ h * q_ratio) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast
          (show ⌈((h : ℝ) * (2 + (h : ℝ))) / ((d / 4) ^ h * q_ratio)⌉₊ ≤ n by omega))
      have h2 := (div_le_iff₀ (by positivity : 0 < (d / 4) ^ h * q_ratio)).mp h1
      have h3 : (h : ℝ) ≤ (d / 4) ^ h / (2 + (h : ℝ)) * (q_ratio * (n : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
      linarith [mul_le_mul_of_nonneg_left hq_ge_n (by positivity : 0 ≤ (d / 4) ^ h / (2 + (h : ℝ)))]
    have hchains := blt_all_pairs_orderedChains hh2 hr2 ht_pos hℓ1 hm_pos hη'_pos hd_pos hd_le16
      hα₂_pos rfl hε_pos hε_le_α₂ (by rw [hε_div_α₂]) h2εd hm_ge8
      (by dsimp only [α_c]; linarith) hq_ge (Nat.floor_le (by positivity)) hq_large
      (by dsimp only [β₁]; rw [div_mul_eq_mul_div, ← mul_pow]
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_ge_n (by positivity))
      hβ0 H hc hfib_pos G Gp G' (fun _ _ h ↦ h.1) hG'_le W0 C hC_disj hW0_union
      (fun i ↦ by simpa using hW0_card i) hC_card (fun i u hu v hv _ hadj ↦ hadj.2 i ⟨hu, hv⟩)
      (fun x ↦ by simpa using hdeg_G' x) hreg hGp_minDeg
      (fun k hk x y A hxA hyA hA hC₁ hC₂ ↦ hcat_step k hk n hn_cat H G x y A hxA hyA hA hC₁ hC₂)
    obtain ⟨M, hM_card, hM_abs⟩ := hlm n hn_lm G fun x y ↦
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hchains x y)
    refine ⟨M, by simpa [ν, div_mul_eq_mul_div] using hM_card, fun Wset hdisj hdvd hWcard ↦
      hM_abs Wset hdisj hdvd (hWcard.trans ((mul_le_mul_of_nonneg_right hν3_le
        (Nat.cast_nonneg n)).trans_eq (by ring)))⟩
end SimpleGraph

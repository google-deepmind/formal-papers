module

public import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition

import PaperLib.Combinatorics.BlockDesign.SkolemSteinerTriple
import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.BipartiteEvenCycle
import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.EvenCycleBase
import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.OddCycleBlowup
import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.OddCycleHole
import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.OddCycleLifting
import PaperLib.Combinatorics.SimpleGraph.AlspachCycle.ZigZagOrbit
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Alspach–Gavlas Cycle Decompositions of $K_n$ and $K_n \setminus I$

This module proves the Alspach–Gavlas cycle decomposition theorem, together with edge-cardinality
formulas for cycle graphs, complete graphs, and complete graphs minus a `1`-factor,
non-Hamiltonian base cases, hypothesis-sharpness counterexamples, and the resulting
necessary-and-sufficient characterizations and exact cycle-count corollaries.

## Main results

* Edge-count formulas:
  `PaperLib.SimpleGraph.card_edgeFinset_cycleGraph_of_three_le`,
  `PaperLib.SimpleGraph.card_edgeFinset_completeGraph`,
  `PaperLib.SimpleGraph.card_edgeFinset_completeGraph_sdiff_of_isKFactor_one`.
* Non-Hamiltonian base cases and hypothesis-sharpness counterexamples:
  `PaperLib.SimpleGraph.hasExactHDecomposition_completeGraph_fin_seven_cycleGraph_three`,
  `PaperLib.SimpleGraph.hasHDecomposition_completeGraph_fin_seven_cycleGraph_three`,
  `PaperLib.SimpleGraph.even_four_cycle_hasExactHDecomposition`,
  `PaperLib.SimpleGraph.not_hasHDecomposition_completeGraph_fin_six_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_hasHDecomposition_completeGraph_fin_seven_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_hasHDecomposition_completeGraph_fin_eight_cycleGraph_four`,
  `PaperLib.SimpleGraph.exists_oneFactor_not_hasHDecomposition_fin_ten_cycleGraph_six`.
* Alspach–Gavlas cycle decomposition theorem:
  `PaperLib.SimpleGraph.alspach_gavlas_odd_cycle_decomposition`,
  `PaperLib.SimpleGraph.alspach_gavlas_even_cycle_decomposition`.
* Necessary-and-sufficient characterizations and exact counts:
  `hasHDecomposition_completeGraph_cycleGraph_odd_iff`,
  `hasHDecomposition_completeGraph_cycleGraph_odd_iff_dvd_card_edgeFinset`,
  `hasExactHDecomposition_completeGraph_cycleGraph_odd`,
  `hasHDecomposition_completeGraph_sdiff_cycleGraph_even_iff`,
  `hasHDecomposition_completeGraph_sdiff_cycleGraph_even_iff_dvd_card_edgeFinset`,
  `hasExactHDecomposition_completeGraph_sdiff_cycleGraph_even` (in `PaperLib.SimpleGraph`).

## References

* B. Alspach and H. Gavlas, *Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory
  Ser. B **81** (2001), no. 1, 77–99, Theorem 1.1.
* T. P. Kirkman, *On a problem in combinations*, Cambridge and Dublin Math. J. **2** (1847),
  191–204.
* Jehyun Lee, Melissa Keranen, *Uniformly resolvable decompositions of $K_v$ into $1$-factors
  and odd $n$-star factors*, arXiv:2504.15148 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section EdgeCountsAndBaseCases

/-- For every `m ≥ 3`, the cycle graph `cycleGraph m` has `m` edges. -/
theorem card_edgeFinset_cycleGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeFinset.card = m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have h2 := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp_rw [cycleGraph_degree_three_le] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

/-- The complete graph `completeGraph V` on a finite vertex type `V` has
`Fintype.card V * (Fintype.card V - 1) / 2` edges. -/
theorem card_edgeFinset_completeGraph (V : Type*) [Fintype V] [DecidableEq V] :
    (completeGraph V).edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 := by
  have h : (completeGraph V).edgeFinset.card = (Fintype.card V).choose 2 :=
    card_edgeFinset_top_eq_card_choose_two
  rw [h, Nat.choose_two_right]

/-- Deleting any `1`-factor `I` from `completeGraph V` on a finite vertex type `V` leaves a graph
with `Fintype.card V * (Fintype.card V - 2) / 2` edges. -/
theorem card_edgeFinset_completeGraph_sdiff_of_isKFactor_one {V : Type*} [Fintype V]
    {I : SimpleGraph V} [DecidableRel (completeGraph V \ I).Adj]
    (hI : (completeGraph V).IsKFactor I 1) :
    (completeGraph V \ I).edgeFinset.card = Fintype.card V * (Fintype.card V - 2) / 2 := by
  have hreg : (completeGraph V \ I).IsRegularOfDegree ((Fintype.card V - 2) * 1) :=
    (completeGraph_sdiff_isKFactorable_one hI).isRegularOfDegree
  have h2 := (completeGraph V \ I).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : V, (completeGraph V \ I).degree v = Fintype.card V - 2 := fun v ↦ by
    simpa using hreg v
  simp_rw [hdeg] at h2
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  omega

private def fanoOffset : Fin 3 → Fin 7
  | 0 => 0
  | 1 => 1
  | 2 => 3

private def fanoTriangleFun (i : Fin 7) (a : Fin 3) : Fin 7 :=
  i + fanoOffset a

private lemma fanoTriangleFun_injective (i : Fin 7) :
    Function.Injective (fanoTriangleFun i) := by
  intro a b hab
  have h : fanoOffset a = fanoOffset b := add_left_cancel hab
  fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd h (by decide)

private def fanoTriangleEmb (i : Fin 7) : Fin 3 ↪ Fin 7 :=
  ⟨fanoTriangleFun i, fanoTriangleFun_injective i⟩

private def fanoTriangleCopy (i : Fin 7) : Copy (cycleGraph 3) (completeGraph (Fin 7)) where
  toHom :=
    { toFun := fanoTriangleEmb i
      map_rel' := fun {_ _} hab ↦ (fanoTriangleEmb i).injective.ne hab.ne }
  injective' := (fanoTriangleEmb i).injective

private lemma fanoTriangleCopy_apply (i : Fin 7) (a : Fin 3) :
    (fanoTriangleCopy i).toEmbedding a = i + fanoOffset a := rfl

private def fanoOwner (u v : Fin 7) : Fin 7 :=
  if v - u = 1 ∨ v - u = 3 then u
  else if v - u = 6 ∨ v - u = 4 then v
  else if v - u = 2 then u - 1
  else v - 1

private lemma fanoOwner_apply (i : Fin 7) {a b : Fin 3} (hne : a ≠ b) :
    fanoOwner (fanoTriangleFun i a) (fanoTriangleFun i b) = i := by
  have hdiff : fanoTriangleFun i b - fanoTriangleFun i a = fanoOffset b - fanoOffset a :=
    add_sub_add_left_eq_sub (fanoOffset b) (fanoOffset a) i
  fin_cases a <;> fin_cases b <;>
    try { exact absurd rfl hne } <;>
    { unfold fanoOwner
      rw [hdiff]
      simp only [fanoOffset, fanoTriangleFun,
        (by decide : (1 : Fin 7) - 0 = 1), (by decide : (3 : Fin 7) - 0 = 3),
        (by decide : (0 : Fin 7) - 1 = 6), (by decide : (3 : Fin 7) - 1 = 2),
        (by decide : (0 : Fin 7) - 3 = 4), (by decide : (1 : Fin 7) - 3 = 5),
        (by decide : ((6 : Fin 7) = 1 ∨ (6 : Fin 7) = 3) = False),
        (by decide : ((2 : Fin 7) = 1 ∨ (2 : Fin 7) = 3) = False),
        (by decide : ((2 : Fin 7) = 6 ∨ (2 : Fin 7) = 4) = False),
        (by decide : ((4 : Fin 7) = 1 ∨ (4 : Fin 7) = 3) = False),
        (by decide : ((5 : Fin 7) = 1 ∨ (5 : Fin 7) = 3) = False),
        (by decide : ((5 : Fin 7) = 6 ∨ (5 : Fin 7) = 4) = False),
        (by decide : ((5 : Fin 7) = 2) = False),
        true_or, or_true, ite_true, ite_false, add_zero, add_sub_cancel_right] }

private lemma cycleGraph_three_adj_iff (a b : Fin 3) :
    (cycleGraph 3).Adj a b ↔ a ≠ b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Non-Hamiltonian odd base case (`m = 3 < 7 = n`): the cyclic Steiner triple system
`i ↦ {i, i + 1, i + 3}` on `Fin 7` decomposes `completeGraph (Fin 7)` into `7` edge-disjoint
triangles (`cycleGraph 3`). -/
theorem hasExactHDecomposition_completeGraph_fin_seven_cycleGraph_three :
    (completeGraph (Fin 7)).HasExactHDecomposition (cycleGraph 3) 7 := by
  have hdecomp : (completeGraph (Fin 7)).IsHDecomposition (cycleGraph 3)
      (fun i : Fin 7 ↦ (fanoTriangleCopy i).toSubgraph) := by
    refine IsHDecomposition.of_copy fanoTriangleCopy
      (fun i j hij ↦ ?_) (fun u v huv ↦ ?_)
    · dsimp only
      rw [SimpleGraph.disjoint_left]
      intro u v hi hj
      rw [map_adj] at hi hj
      obtain ⟨a₁, b₁, hab₁, rfl, rfl⟩ := hi
      obtain ⟨a₂, b₂, hab₂, hu, hv⟩ := hj
      apply hij
      have h₁ : fanoOwner (fanoTriangleFun i a₁) (fanoTriangleFun i b₁) = i :=
        fanoOwner_apply i hab₁.ne
      have h₂ : fanoOwner (fanoTriangleFun j a₂) (fanoTriangleFun j b₂) = j :=
        fanoOwner_apply j hab₂.ne
      change fanoTriangleFun j a₂ = fanoTriangleFun i a₁ at hu
      change fanoTriangleFun j b₂ = fanoTriangleFun i b₁ at hv
      rw [← h₁, ← hu, ← hv, h₂]
    · have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
      generalize hd_def : v - u = d
      have hv : v = u + d := by rw [← hd_def]; abel
      rw [hd_def] at hne
      fin_cases d
      · exact absurd rfl hne
      · refine ⟨u, (map_adj _ _ _ _).mpr ⟨0, 1, (cycleGraph_three_adj_iff 0 1).mpr (by decide),
          ?_, ?_⟩⟩
        · rw [fanoTriangleCopy_apply]; simp [fanoOffset]
        · rw [fanoTriangleCopy_apply, hv]; rfl
      · refine ⟨u - 1, (map_adj _ _ _ _).mpr ⟨1, 2, (cycleGraph_three_adj_iff 1 2).mpr (by decide),
          ?_, ?_⟩⟩
        · rw [fanoTriangleCopy_apply]; dsimp [fanoOffset]; abel
        · rw [fanoTriangleCopy_apply, hv]; dsimp [fanoOffset]
          rw [sub_add_eq_add_sub, add_sub_assoc, (by decide : (3 : Fin 7) - 1 = 2)]
      · refine ⟨u, (map_adj _ _ _ _).mpr ⟨0, 2, (cycleGraph_three_adj_iff 0 2).mpr (by decide),
          ?_, ?_⟩⟩
        · rw [fanoTriangleCopy_apply]; simp [fanoOffset]
        · rw [fanoTriangleCopy_apply, hv]; rfl
      · refine ⟨v, (map_adj _ _ _ _).mpr ⟨2, 0, (cycleGraph_three_adj_iff 2 0).mpr (by decide),
          ?_, ?_⟩⟩
        · rw [fanoTriangleCopy_apply, hv]; dsimp [fanoOffset]
          rw [add_assoc, (by decide : (4 : Fin 7) + 3 = 0), add_zero]
        · rw [fanoTriangleCopy_apply]; simp [fanoOffset]
      · refine ⟨v - 1, (map_adj _ _ _ _).mpr ⟨2, 1, (cycleGraph_three_adj_iff 2 1).mpr (by decide),
          ?_, ?_⟩⟩
        · rw [fanoTriangleCopy_apply, hv]; dsimp [fanoOffset]
          rw [add_sub_assoc, (by decide : (5 : Fin 7) - 1 = 4), add_assoc,
            (by decide : (4 : Fin 7) + 3 = 0), add_zero]
        · rw [fanoTriangleCopy_apply]; dsimp [fanoOffset]; abel
      · refine ⟨v, (map_adj _ _ _ _).mpr ⟨1, 0, (cycleGraph_three_adj_iff 1 0).mpr (by decide),
          ?_, ?_⟩⟩
        · rw [fanoTriangleCopy_apply, hv]; dsimp [fanoOffset]
          rw [add_assoc, (by decide : (6 : Fin 7) + 1 = 0), add_zero]
        · rw [fanoTriangleCopy_apply]; simp [fanoOffset]
  exact hasExactHDecomposition_iff.mpr ⟨fun i ↦ (fanoTriangleCopy i).toSubgraph, hdecomp⟩

/-- Non-Hamiltonian odd base case: `completeGraph (Fin 7)` admits a triangle (`cycleGraph 3`)
decomposition. -/
theorem hasHDecomposition_completeGraph_fin_seven_cycleGraph_three :
    (completeGraph (Fin 7)).HasHDecomposition (cycleGraph 3) :=
  hasExactHDecomposition_completeGraph_fin_seven_cycleGraph_three.hasHDecomposition

/-- Non-Hamiltonian even infinite-family base case: for every finite vertex type `V` of even
cardinality at least `4` and every `1`-factor `I` of `completeGraph V`, `completeGraph V \ I`
admits an exact `(Fintype.card V * (Fintype.card V - 2) / 8)`-piece decomposition into `4`-cycles
(`cycleGraph 4`). -/
theorem even_four_cycle_hasExactHDecomposition {V : Type*} [Fintype V]
    (hm : Even (Fintype.card V)) (h4 : 4 ≤ Fintype.card V)
    {I : SimpleGraph V} (hI : (completeGraph V).IsKFactor I 1) :
    (completeGraph V \ I).HasExactHDecomposition (cycleGraph 4)
      (Fintype.card V * (Fintype.card V - 2) / 8) := by
  classical
  obtain ⟨k, hk⟩ := hasHDecomposition_iff.mp (even_four_cycle_decomposition hm h4 hI)
  have hcard := hk.card_edgeFinset_eq
  rw [card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI,
    card_edgeFinset_cycleGraph_of_three_le (by decide : 3 ≤ 4)] at hcard
  have hk_eq : k = Fintype.card V * (Fintype.card V - 2) / 8 := by
    have hdiv : Fintype.card V * (Fintype.card V - 2) / 8 =
        (Fintype.card V * (Fintype.card V - 2) / 2) / 4 := by
      rw [Nat.div_div_eq_div_mul]
    rw [hdiv, hcard]
    omega
  rwa [← hk_eq]

/-- Sharpness of `Odd (Fintype.card V)` in the odd Alspach–Gavlas theorem: although `m = 5` is odd,
`3 ≤ 5 ≤ 6`, and `5 ∣ 15 = (completeGraph (Fin 6)).edgeFinset.card`, `completeGraph (Fin 6)` admits
no `5`-cycle decomposition because its vertices have odd degree `5`. -/
theorem not_hasHDecomposition_completeGraph_fin_six_cycleGraph_five :
    ¬ (completeGraph (Fin 6)).HasHDecomposition (cycleGraph 5) := fun h ↦ by
  have hdeg := (h.cycleGraph_necessity (by decide : 3 ≤ 5)).2 0
  have hd0 : (completeGraph (Fin 6)).degree 0 = 5 := by decide
  rw [hd0] at hdeg
  exact absurd hdeg (by decide)

/-- Sharpness of `m ∣ Fintype.card V * (Fintype.card V - 1) / 2` in the odd Alspach–Gavlas theorem:
although `m = 5` and `n = 7` are both odd with `3 ≤ 5 ≤ 7`, `completeGraph (Fin 7)` admits no
`5`-cycle decomposition because `5 ∤ 21`. -/
theorem not_hasHDecomposition_completeGraph_fin_seven_cycleGraph_five :
    ¬ (completeGraph (Fin 7)).HasHDecomposition (cycleGraph 5) := fun h ↦ by
  have hdvd := (h.cycleGraph_necessity (by decide : 3 ≤ 5)).1
  rw [card_edgeFinset_completeGraph (Fin 7), Fintype.card_fin] at hdvd
  omega

/-- Sharpness of deleting a `1`-factor in the even Alspach–Gavlas theorem: although `m = 4` and
`n = 8` are both even with `4 ≤ 4 ≤ 8` and `4 ∣ 28 = (completeGraph (Fin 8)).edgeFinset.card`,
the undeleted graph `completeGraph (Fin 8)` admits no `4`-cycle decomposition because its vertices
have odd degree `7`. -/
theorem not_hasHDecomposition_completeGraph_fin_eight_cycleGraph_four :
    ¬ (completeGraph (Fin 8)).HasHDecomposition (cycleGraph 4) := fun h ↦ by
  have hdeg := (h.cycleGraph_necessity (by decide : 3 ≤ 4)).2 0
  have hd0 : (completeGraph (Fin 8)).degree 0 = 7 := by decide
  rw [hd0] at hdeg
  exact absurd hdeg (by decide)

/-- Sharpness of `m ∣ Fintype.card V * (Fintype.card V - 2) / 2` in the even Alspach–Gavlas
theorem: there exists a `1`-factor `I` of `completeGraph (Fin 10)` (`m = 6` and `n = 10` both even,
`4 ≤ 6 ≤ 10`) such that `completeGraph (Fin 10) \ I` admits no `6`-cycle decomposition because
`6 ∤ 40`. -/
theorem exists_oneFactor_not_hasHDecomposition_fin_ten_cycleGraph_six :
    ∃ I : SimpleGraph (Fin 10), (completeGraph (Fin 10)).IsKFactor I 1 ∧
      ¬ (completeGraph (Fin 10) \ I).HasHDecomposition (cycleGraph 6) := by
  let μ : Fin 10 → Fin 10 := fun i ↦ i + 5
  have hμ : (completeGraph (Fin 10)).IsOneFactor μ := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> decide
  have hI : (completeGraph (Fin 10)).IsKFactor hμ.toSimpleGraph 1 := hμ.isKFactor_toSimpleGraph
  refine ⟨hμ.toSimpleGraph, hI, fun h ↦ ?_⟩
  classical
  have hdvd := (h.cycleGraph_necessity (by decide : 3 ≤ 6)).1
  rw [card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI, Fintype.card_fin] at hdvd
  omega

end EdgeCountsAndBaseCases

section AlspachGavlas

private lemma triangle_decomp_of_isSteinerTriple {V : Type*}
    (blocks : Finset (Finset V)) [IsSteinerTriple blocks] :
    (completeGraph V).HasHDecomposition (cycleGraph 3) := by
  classical
  let eBlock : ∀ B : blocks, Fin 3 ≃ B.val := fun B ↦
    (Fintype.equivFinOfCardEq
      (by rw [Fintype.card_coe]; exact SteinerTriple.card_of_mem B.property)).symm
  let cBlock : blocks → Copy (cycleGraph 3) (completeGraph V) := fun B ↦
    { toHom :=
        { toFun := fun a ↦ (eBlock B a).val
          map_rel' := fun {_ _} hab ↦ by
            intro heq
            exact hab.ne ((eBlock B).injective (Subtype.ext heq)) }
      injective' := fun _ _ h ↦ (eBlock B).injective (Subtype.ext h) }
  have hdecomp : (completeGraph V).IsHDecomposition (cycleGraph 3)
      (fun B : blocks ↦ (cBlock B).toSubgraph) := by
    refine IsHDecomposition.of_copy cBlock (fun B₁ B₂ hne ↦ ?_) (fun u v huv ↦ ?_)
    · dsimp only
      rw [SimpleGraph.disjoint_left]
      intro u v h₁ h₂
      rw [map_adj] at h₁ h₂
      obtain ⟨a₁, b₁, hab₁, rfl, rfl⟩ := h₁
      obtain ⟨a₂, b₂, _, hu, hv⟩ := h₂
      have huv_ne : (cBlock B₁).toEmbedding a₁ ≠ (cBlock B₁).toEmbedding b₁ :=
        (cBlock B₁).injective.ne hab₁.ne
      have hu₁ : (cBlock B₁).toEmbedding a₁ ∈ B₁.val := (eBlock B₁ a₁).property
      have hv₁ : (cBlock B₁).toEmbedding b₁ ∈ B₁.val := (eBlock B₁ b₁).property
      have hu₂ : (cBlock B₁).toEmbedding a₁ ∈ B₂.val := hu ▸ (eBlock B₂ a₂).property
      have hv₂ : (cBlock B₁).toEmbedding b₁ ∈ B₂.val := hv ▸ (eBlock B₂ b₂).property
      exact hne (Subtype.ext
        (SteinerTriple.eq_of_mem_of_mem B₁.property B₂.property huv_ne hu₁ hv₁ hu₂ hv₂))
    · let B : Finset V := SteinerTriple.blockOfPair blocks huv
      have hB : B ∈ blocks := SteinerTriple.blockOfPair_mem blocks huv
      have huB : u ∈ B := SteinerTriple.fst_mem_blockOfPair blocks huv
      have hvB : v ∈ B := SteinerTriple.snd_mem_blockOfPair blocks huv
      let iB : blocks := ⟨B, hB⟩
      let a : Fin 3 := (eBlock iB).symm ⟨u, huB⟩
      let b : Fin 3 := (eBlock iB).symm ⟨v, hvB⟩
      have hab_ne : a ≠ b := fun h ↦ huv (congrArg Subtype.val ((eBlock iB).symm.injective h))
      refine ⟨iB, (map_adj _ _ _ _).mpr ⟨a, b, (cycleGraph_three_adj_iff a b).mpr hab_ne, ?_, ?_⟩⟩
      · exact congrArg Subtype.val ((eBlock iB).apply_symm_apply ⟨u, huB⟩)
      · exact congrArg Subtype.val ((eBlock iB).apply_symm_apply ⟨v, hvB⟩)
  exact hdecomp.hasExactHDecomposition.hasHDecomposition

/-- **Alspach–Gavlas Odd Cycle Decomposition Theorem** (Brian Alspach and Heather Gavlas,
*Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory Ser. B **81** (2001), no. 1,
77–99, Theorem 1.1): for every finite vertex type `V` of odd cardinality `n = Fintype.card V` and
every odd integer `m` with `3 ≤ m ≤ n` dividing `n * (n - 1) / 2`, the complete graph
`completeGraph V` admits a decomposition into `m`-cycles (`cycleGraph m`). -/
theorem alspach_gavlas_odd_cycle_decomposition {V : Type*} [Fintype V] {m : ℕ}
    (hm_odd : Odd m) (hn_odd : Odd (Fintype.card V)) (hm3 : 3 ≤ m)
    (hmn : m ≤ Fintype.card V)
    (hdvd : m ∣ Fintype.card V * (Fintype.card V - 1) / 2) :
    (completeGraph V).HasHDecomposition (cycleGraph m) := by
  by_cases hm_eq3 : m = 3
  · subst hm_eq3
    have hadm : SteinerTriple.IsAdmissibleOrder (Fintype.card V) := by
      rcases hn_odd with ⟨t, ht⟩
      have hhalf : Fintype.card V * (Fintype.card V - 1) / 2 = t * (2 * t + 1) := by
        rw [ht, show 2 * t + 1 - 1 = 2 * t by omega,
          show (2 * t + 1) * (2 * t) = (t * (2 * t + 1)) * 2 by ring,
          Nat.mul_div_cancel _ (by omega)]
      rw [hhalf] at hdvd
      have h3t : t % 3 = 0 ∨ t % 3 = 1 := by
        rcases hdvd with ⟨q, hq⟩
        have hmod : (t * (2 * t + 1)) % 3 = 0 := by rw [hq]; omega
        rw [Nat.mul_mod] at hmod
        have ht3 : t % 3 < 3 := Nat.mod_lt t (by omega)
        interval_cases h : t % 3
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exfalso; rw [show (2 * t + 1) % 3 = (2 * (t % 3) + 1) % 3 by omega, h] at hmod; omega
      rw [SteinerTriple.isAdmissibleOrder_iff, ht]
      omega
    obtain ⟨blocks, hS⟩ := SteinerTriple.exists_isSteinerTriple_of_isAdmissibleOrder (V := V) hadm
    exact triangle_decomp_of_isSteinerTriple blocks
  · have hm5 : 5 ≤ m := by rcases hm_odd with ⟨t, rfl⟩; omega
    generalize hn_eq : Fintype.card V = n at hn_odd hmn hdvd
    let k := (n - m) / (2 * m)
    let x := n - 2 * k * m
    have h2km_le : 2 * k * m ≤ n - m := by
      change 2 * ((n - m) / (2 * m)) * m ≤ n - m
      rw [show 2 * ((n - m) / (2 * m)) * m = 2 * m * ((n - m) / (2 * m)) by ring]
      exact Nat.mul_div_le (n - m) (2 * m)
    have hxn : x + 2 * k * m = n := by dsimp [x]; omega
    have hmx : m ≤ x := by dsimp [x]; omega
    have hx3m : x < 3 * m := by
      have hlt : n - m < 2 * m * (k + 1) :=
        Nat.lt_mul_div_succ (n - m) (by omega : 0 < 2 * m)
      have hmul : 2 * m * (k + 1) = 2 * k * m + 2 * m := by ring
      omega
    have hx_odd : Odd x := by
      rcases hn_odd with ⟨t, ht⟩
      refine ⟨t - k * m, ?_⟩
      have hkm_eq : 2 * k * m = 2 * (k * m) := by ring
      omega
    have hxdvd : m ∣ x * (x - 1) / 2 := by
      have hdiff : n * (n - 1) / 2 = x * (x - 1) / 2 + m * (k * (2 * x + 2 * k * m - 1)) := by
        have hx2 : 2 ∣ x * (x - 1) := by
          rcases hx_odd with ⟨r, hr⟩
          exact ⟨r * (2 * r + 1), by rw [hr, show 2 * r + 1 - 1 = 2 * r by omega]; ring⟩
        have hn2 : 2 ∣ n * (n - 1) := by
          rcases hn_odd with ⟨r, hr⟩
          exact ⟨r * (2 * r + 1), by rw [hr, show 2 * r + 1 - 1 = 2 * r by omega]; ring⟩
        have hmul : n * (n - 1) = x * (x - 1) + 2 * (m * (k * (2 * x + 2 * k * m - 1))) := by
          zify [show 1 ≤ x by omega, show 1 ≤ n by omega, show 1 ≤ 2 * x + 2 * k * m by omega]
          have hxnZ : (n : ℤ) = (x : ℤ) + 2 * (k : ℤ) * (m : ℤ) := by exact_mod_cast hxn.symm
          rw [hxnZ]; ring
        omega
      rw [hdiff] at hdvd
      exact (Nat.dvd_add_left (dvd_mul_right m _)).1 hdvd
    have hx_decomp : (completeGraph (Fin x)).HasHDecomposition (cycleGraph m) := by
      rcases eq_or_lt_of_le hmx with hmeq | hmlt
      · have hw := walecki_odd_hasHDecomposition (V := Fin m)
          (by simpa using hm_odd) (by simp; omega)
        rw [Fintype.card_fin] at hw
        exact hw.congr (Iso.completeGraph (finCongr hmeq)) Iso.refl
      · exact odd_cycle_decomp_base_range hm_odd (by simpa using hx_odd) hm5
          (by simpa using hmlt) (by simpa using hx3m) (by simpa using hxdvd)
    by_cases hk0 : k = 0
    · have hcard : Fintype.card (Fin x) = Fintype.card V := by
        rw [Fintype.card_fin, hn_eq, ← hxn, hk0]; simp
      exact hx_decomp.congr (Iso.completeGraph (Fintype.equivOfCardEq hcard)) Iso.refl
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hhole : (completeGraphHole (Fin x) (Fin (2 * k * m))).HasHDecomposition
          (cycleGraph m) :=
        odd_hole_decomp hm_odd hm5 hx_odd hmx hx3m hxdvd hk1
      have hinl : ((completeGraph (Fin x)).map Function.Embedding.inl).HasHDecomposition
          (cycleGraph m) :=
        hasHDecomposition_map_embedding (Function.Embedding.inl (β := Fin (2 * k * m))) hx_decomp
      have hsum : (completeGraph (Fin x ⊕ Fin (2 * k * m))).HasHDecomposition (cycleGraph m) := by
        rw [← completeGraphHole_sup_inl (Fin x) (Fin (2 * k * m))]
        exact hasHDecomposition_sup_of_disjoint
          (completeGraphHole_disjoint_inl (Fin x) (Fin (2 * k * m))) hinl hhole
      have hcard : Fintype.card (Fin x ⊕ Fin (2 * k * m)) = Fintype.card V := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hn_eq]; exact hxn
      exact hsum.congr (Iso.completeGraph (Fintype.equivOfCardEq hcard)) Iso.refl

/-- **Alspach–Gavlas Even Cycle Decomposition Theorem** (Brian Alspach and Heather Gavlas,
*Cycle decompositions of $K_n$ and $K_n - I$*, J. Combin. Theory Ser. B **81** (2001), no. 1,
77–99, Theorem 1.1): for every finite vertex type `V` of even cardinality `n = Fintype.card V`,
every `1`-factor `I` of `completeGraph V`, and every even integer `m` with `4 ≤ m ≤ n` dividing
`n * (n - 2) / 2`, the graph `completeGraph V \ I` admits a decomposition into `m`-cycles
(`cycleGraph m`). -/
theorem alspach_gavlas_even_cycle_decomposition {V : Type*} [Fintype V]
    {I : SimpleGraph V} {m : ℕ} (hI : (completeGraph V).IsKFactor I 1)
    (hm_even : Even m) (hn_even : Even (Fintype.card V)) (hm4 : 4 ≤ m)
    (hmn : m ≤ Fintype.card V)
    (hdvd : m ∣ Fintype.card V * (Fintype.card V - 2) / 2) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph m) :=
  even_cycle_decomp_of_base_range hI hm_even hn_even hm4 hmn hdvd
    fun _ _ hIy hy hmy hlt hdvd' ↦
      even_cycle_decomp_base_range hIy hm_even (by simpa using hy) hm4
        (by simpa using hmy) (by simpa using hlt) (by simpa using hdvd')

/-- Necessary and sufficient arithmetic criterion for an `m`-cycle decomposition of
`completeGraph V` when `m` and `Fintype.card V` are odd and `3 ≤ m ≤ Fintype.card V`. -/
theorem hasHDecomposition_completeGraph_cycleGraph_odd_iff {V : Type*} [Fintype V] {m : ℕ}
    (hm_odd : Odd m) (hn_odd : Odd (Fintype.card V)) (hm3 : 3 ≤ m)
    (hmn : m ≤ Fintype.card V) :
    (completeGraph V).HasHDecomposition (cycleGraph m) ↔
      m ∣ Fintype.card V * (Fintype.card V - 1) / 2 := by
  refine ⟨fun h ↦ ?_, alspach_gavlas_odd_cycle_decomposition hm_odd hn_odd hm3 hmn⟩
  classical
  have hdvd := (h.cycleGraph_necessity hm3).1
  rwa [card_edgeFinset_completeGraph] at hdvd

/-- Necessary and sufficient edge-divisibility criterion for an `m`-cycle decomposition of
`completeGraph V` when `m` and `Fintype.card V` are odd and `3 ≤ m ≤ Fintype.card V`. -/
theorem hasHDecomposition_completeGraph_cycleGraph_odd_iff_dvd_card_edgeFinset
    {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm_odd : Odd m) (hn_odd : Odd (Fintype.card V)) (hm3 : 3 ≤ m)
    (hmn : m ≤ Fintype.card V) :
    (completeGraph V).HasHDecomposition (cycleGraph m) ↔
      m ∣ (completeGraph V).edgeFinset.card := by
  rw [card_edgeFinset_completeGraph]
  exact hasHDecomposition_completeGraph_cycleGraph_odd_iff hm_odd hn_odd hm3 hmn

/-- Exact piece-count refinement of `alspach_gavlas_odd_cycle_decomposition`: under its hypotheses,
`completeGraph V` admits an exact `((Fintype.card V * (Fintype.card V - 1) / 2) / m)`-piece
decomposition into `m`-cycles. -/
theorem hasExactHDecomposition_completeGraph_cycleGraph_odd {V : Type*} [Fintype V] {m : ℕ}
    (hm_odd : Odd m) (hn_odd : Odd (Fintype.card V)) (hm3 : 3 ≤ m)
    (hmn : m ≤ Fintype.card V)
    (hdvd : m ∣ Fintype.card V * (Fintype.card V - 1) / 2) :
    (completeGraph V).HasExactHDecomposition (cycleGraph m)
      ((Fintype.card V * (Fintype.card V - 1) / 2) / m) := by
  classical
  obtain ⟨k, hk⟩ := hasHDecomposition_iff.mp
    (alspach_gavlas_odd_cycle_decomposition hm_odd hn_odd hm3 hmn hdvd)
  have hcard := hk.card_edgeFinset_eq
  rw [card_edgeFinset_completeGraph, card_edgeFinset_cycleGraph_of_three_le hm3] at hcard
  have hk_eq : k = (Fintype.card V * (Fintype.card V - 1) / 2) / m := by
    rw [hcard, Nat.mul_div_cancel _ (by omega)]
  rwa [← hk_eq]

/-- Necessary and sufficient arithmetic criterion for an `m`-cycle decomposition of
`completeGraph V \ I` when `I` is a `1`-factor, `m` and `Fintype.card V` are even, and
`4 ≤ m ≤ Fintype.card V`. -/
theorem hasHDecomposition_completeGraph_sdiff_cycleGraph_even_iff {V : Type*} [Fintype V]
    {I : SimpleGraph V} {m : ℕ} (hI : (completeGraph V).IsKFactor I 1)
    (hm_even : Even m) (hn_even : Even (Fintype.card V)) (hm4 : 4 ≤ m)
    (hmn : m ≤ Fintype.card V) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph m) ↔
      m ∣ Fintype.card V * (Fintype.card V - 2) / 2 := by
  refine ⟨fun h ↦ ?_, alspach_gavlas_even_cycle_decomposition hI hm_even hn_even hm4 hmn⟩
  classical
  have hdvd := (h.cycleGraph_necessity (by omega : 3 ≤ m)).1
  rwa [card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI] at hdvd

/-- Necessary and sufficient edge-divisibility criterion for an `m`-cycle decomposition of
`completeGraph V \ I` when `I` is a `1`-factor, `m` and `Fintype.card V` are even, and
`4 ≤ m ≤ Fintype.card V`. -/
theorem hasHDecomposition_completeGraph_sdiff_cycleGraph_even_iff_dvd_card_edgeFinset
    {V : Type*} [Fintype V] {I : SimpleGraph V}
    [DecidableRel (completeGraph V \ I).Adj] {m : ℕ}
    (hI : (completeGraph V).IsKFactor I 1) (hm_even : Even m)
    (hn_even : Even (Fintype.card V)) (hm4 : 4 ≤ m) (hmn : m ≤ Fintype.card V) :
    (completeGraph V \ I).HasHDecomposition (cycleGraph m) ↔
      m ∣ (completeGraph V \ I).edgeFinset.card := by
  rw [card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI]
  exact hasHDecomposition_completeGraph_sdiff_cycleGraph_even_iff hI hm_even hn_even hm4 hmn

/-- Exact piece-count refinement of `alspach_gavlas_even_cycle_decomposition`: under its
hypotheses, `completeGraph V \ I` admits an exact
`((Fintype.card V * (Fintype.card V - 2) / 2) / m)`-piece decomposition into `m`-cycles. -/
theorem hasExactHDecomposition_completeGraph_sdiff_cycleGraph_even {V : Type*} [Fintype V]
    {I : SimpleGraph V} {m : ℕ} (hI : (completeGraph V).IsKFactor I 1)
    (hm_even : Even m) (hn_even : Even (Fintype.card V)) (hm4 : 4 ≤ m)
    (hmn : m ≤ Fintype.card V)
    (hdvd : m ∣ Fintype.card V * (Fintype.card V - 2) / 2) :
    (completeGraph V \ I).HasExactHDecomposition (cycleGraph m)
      ((Fintype.card V * (Fintype.card V - 2) / 2) / m) := by
  classical
  obtain ⟨k, hk⟩ := hasHDecomposition_iff.mp
    (alspach_gavlas_even_cycle_decomposition hI hm_even hn_even hm4 hmn hdvd)
  have hcard := hk.card_edgeFinset_eq
  rw [card_edgeFinset_completeGraph_sdiff_of_isKFactor_one hI,
    card_edgeFinset_cycleGraph_of_three_le (by omega : 3 ≤ m)] at hcard
  have hk_eq : k = (Fintype.card V * (Fintype.card V - 2) / 2) / m := by
    rw [hcard, Nat.mul_div_cancel _ (by omega)]
  rwa [← hk_eq]

end AlspachGavlas

end PaperLib.SimpleGraph

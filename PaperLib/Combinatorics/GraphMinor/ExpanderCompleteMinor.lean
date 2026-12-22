module

public import PaperLib.Combinatorics.GraphMinor.ConnectedMatching.Basic
public import PaperLib.Combinatorics.SpectralGraph.RestrictedCheeger
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.ExtremalGraphTheory.KostochkaThomason
import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
import PaperLib.Combinatorics.GraphMinor.Treewidth
import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.CliqueMinor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Expander Complete Minor Theorems and Sharpness Witnesses

Unconditional proofs under standard Lean axioms of:

1. **Hadwiger number bridges (`SimpleGraph.HasCliqueMinor.real_le_hadwigerNumber`,
   `SimpleGraph.IsMinor.hadwigerNumber_le`,
   `SimpleGraph.three_le_hadwigerNumber_of_three_mul_card_le_two_mul_edgeFinset`)**: real-cast
   lower bounds, minor monotonicity, and the cycle-minor lower bound
   `3 * |V| ≤ 2 * |E(G)| → 3 ≤ PaperLib.SimpleGraph.hadwigerNumber G` on
   `PaperLib.SimpleGraph.hadwigerNumber`.
2. **Kostochka--Thomason average-degree complete minor theorem
   (`SimpleGraph.exists_kostochkaThomason_const_general`,
   `SimpleGraph.exists_kostochkaThomason_const`)**: the $\Omega(r / \sqrt{\log r})$ average-degree
   complete minor theorem, deduced unconditionally from
   `SimpleGraph.exists_hasCliqueMinor_of_card_edgeFinset_gt`.
3. **Krivelevich--Nenadov $\Omega(\sqrt{n})$ complete minor theorem
   (`SimpleGraph.exists_krivelevichNenadov_cheeger_sqrt_minor`,
   `SimpleGraph.exists_krivelevichNenadov_cheeger_sqrt_minor_general`)**: linear edge expansion
   $h(G) \ge \varepsilon d$ ($d \ge 3$) forces a complete minor of order at least
   $\beta \sqrt{n}$, deduced under standard Lean axioms from the Alon--Seymour--Thomas balanced
   separator bound `SimpleGraph.exists_finset_isBalancedSeparator_of_not_hasCliqueMinor`.
4. **Unconditional base cases, concrete evaluations, and hypothesis-sharpness witnesses**:
   - `SimpleGraph.kostochkaThomason_base_case_three`, `SimpleGraph.hadwigerNumber_top_fin_four`,
     `SimpleGraph.not_exists_kostochkaThomason_const_gt`;
   - `SimpleGraph.krivelevichNenadov_connected_hitting_completeGraph`,
     `SimpleGraph.not_connected_hitting_bot_fin_four`,
     `SimpleGraph.not_krivelevichNenadov_connected_hitting_zero_degree`;
   - `SimpleGraph.hadwigerNumber_and_edgeIsoperimetric_fin_three`,
     `SimpleGraph.krivelevichNenadov_sqrt_minor_completeGraph`,
     `SimpleGraph.hadwigerNumber_cycleGraph_le_three`,
     `SimpleGraph.exists_bot_hadwigerNumber_lt_sqrt`,
     `SimpleGraph.not_krivelevichNenadov_cheeger_sqrt_minor_zero_degree`.

## Main declarations

- `SimpleGraph.HasCliqueMinor.real_le_hadwigerNumber`, `SimpleGraph.IsMinor.hadwigerNumber_le`,
  `SimpleGraph.three_le_hadwigerNumber_of_three_mul_card_le_two_mul_edgeFinset`.
- `SimpleGraph.exists_kostochkaThomason_const_general`,
  `SimpleGraph.exists_kostochkaThomason_const`.
- `SimpleGraph.exists_krivelevichNenadov_cheeger_sqrt_minor`,
  `SimpleGraph.exists_krivelevichNenadov_cheeger_sqrt_minor_general`.
- `SimpleGraph.kostochkaThomason_base_case_three`, `SimpleGraph.hadwigerNumber_top_fin_four`,
  `SimpleGraph.not_exists_kostochkaThomason_const_gt`,
  `SimpleGraph.krivelevichNenadov_connected_hitting_completeGraph`,
  `SimpleGraph.not_connected_hitting_bot_fin_four`,
  `SimpleGraph.not_krivelevichNenadov_connected_hitting_zero_degree`,
  `SimpleGraph.hadwigerNumber_and_edgeIsoperimetric_fin_three`,
  `SimpleGraph.krivelevichNenadov_sqrt_minor_completeGraph`,
  `SimpleGraph.hadwigerNumber_cycleGraph_le_three`,
  `SimpleGraph.exists_bot_hadwigerNumber_lt_sqrt`,
  `SimpleGraph.not_krivelevichNenadov_cheeger_sqrt_minor_zero_degree`.

## References

* Chengli Li, Leyou Xu, Bo Zhou, *Large Complete Minors from a Cheeger Condition*,
  arXiv:2609.15414 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

open PaperLib.SimpleGraph (hadwigerNumber)

/-! ### 1. Hadwiger Number Bridges -/

section HadwigerBridges

variable {V W : Type*}

/-- Real-cast lower bound `(t : ℝ) ≤ (PaperLib.SimpleGraph.hadwigerNumber G : ℝ)` from
`G.HasCliqueMinor t`. -/
theorem HasCliqueMinor.real_le_hadwigerNumber [Finite V] {G : SimpleGraph V} {t : ℕ}
    (h : G.HasCliqueMinor t) : (t : ℝ) ≤ (hadwigerNumber G : ℝ) :=
  Nat.cast_le.mpr (PaperLib.SimpleGraph.HasCliqueMinor.le_hadwigerNumber h)

/-- Minor monotonicity of `PaperLib.SimpleGraph.hadwigerNumber` on finite graphs: if `IsMinor H G`,
then `PaperLib.SimpleGraph.hadwigerNumber H ≤ PaperLib.SimpleGraph.hadwigerNumber G`. -/
theorem IsMinor.hadwigerNumber_le [Finite W] [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (h : IsMinor H G) : hadwigerNumber H ≤ hadwigerNumber G :=
  PaperLib.SimpleGraph.hasCliqueMinor_iff_le_hadwigerNumber.mp
    ((PaperLib.SimpleGraph.hasCliqueMinor_hadwigerNumber H).trans h)

/-- Every nonempty finite simple graph satisfying `3 * |V| ≤ 2 * |E(G)|` contains a cycle and
therefore satisfies `3 ≤ PaperLib.SimpleGraph.hadwigerNumber G`. -/
theorem three_le_hadwigerNumber_of_three_mul_card_le_two_mul_edgeFinset
    [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 3 * Fintype.card V ≤ 2 * #G.edgeFinset) : 3 ≤ hadwigerNumber G := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hcard : Nat.card V ≤ G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  obtain ⟨_, c, hc⟩ := exists_isCycle_of_card_le hcard
  have hminor : G.HasCliqueMinor 3 :=
    (G.hasCliqueMinor_iff 3).mpr
      ((SimpleGraph.isMinor_iff _ _).mpr hc.isMinor_completeGraph_fin3)
  exact PaperLib.SimpleGraph.HasCliqueMinor.le_hadwigerNumber hminor

end HadwigerBridges

/-! ### 2. Unconditional Base Cases and Hypothesis-Sharpness Witnesses -/

section StandardAxioms

private lemma connected_induce_top_of_nonempty {V : Type*} {T : Finset V} (hT : T.Nonempty) :
    ((⊤ : SimpleGraph V).induce (T : Set V)).Connected := by
  obtain ⟨v₀, hv₀⟩ := hT
  refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, nonempty := ⟨⟨v₀, hv₀⟩⟩ }
  by_cases hxy : x = y
  · subst hxy
    exact Reachable.refl _
  · exact Adj.reachable hxy

private lemma exists_eq_singleton_of_induce_bot_connected {V : Type*}
    {T : Finset V} (hTne : T.Nonempty)
    (hTconn : ((⊥ : SimpleGraph V).induce (T : Set V)).Connected) :
    ∃ v : V, T = {v} := by
  classical
  obtain ⟨v, hv⟩ := hTne
  refine ⟨v, Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ ?_⟩⟩
  obtain ⟨p⟩ := hTconn.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  cases p with
  | nil => rfl
  | @cons _ _ _ hadj _ => exact False.elim hadj

/-- Base case (under standard Lean axioms) for the Kostochka--Thomason theorem at average degree
`3`: every nonempty finite simple graph `G` with `3 ≤ 2 * |E(G)| / |V(G)|` satisfies
`3 ≤ PaperLib.SimpleGraph.hadwigerNumber G`. -/
theorem kostochkaThomason_base_case_three {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (havg : (3 : ℝ) ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)) :
    3 ≤ hadwigerNumber G := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hcard_pos] at havg
  have hnat : 3 * Fintype.card V ≤ 2 * #G.edgeFinset := by exact_mod_cast havg
  exact G.three_le_hadwigerNumber_of_three_mul_card_le_two_mul_edgeFinset hnat

/-- Positive average-degree minor witness: the complete graph `K_4` satisfies
`PaperLib.SimpleGraph.hadwigerNumber (⊤ : SimpleGraph (Fin 4)) = 4` and
`3 * Fintype.card (Fin 4) ≤ 2 * #(⊤ : SimpleGraph (Fin 4)).edgeFinset`. -/
theorem hadwigerNumber_top_fin_four :
    hadwigerNumber (⊤ : SimpleGraph (Fin 4)) = 4 ∧
      3 * Fintype.card (Fin 4) ≤ 2 * #(⊤ : SimpleGraph (Fin 4)).edgeFinset := by
  have hccl : hadwigerNumber (⊤ : SimpleGraph (Fin 4)) = 4 := by
    rw [PaperLib.SimpleGraph.hadwigerNumber_top, Fintype.card_fin]
  have hcard : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  have hvc : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  exact ⟨hccl, by omega⟩

/-- Constant sharpness witness on `K_4`: no constant `c > 4 * Real.sqrt (Real.log 3) / 3` can
satisfy the Kostochka--Thomason bound across all finite simple graphs. -/
theorem not_exists_kostochkaThomason_const_gt :
    ∀ c : ℝ, 4 * Real.sqrt (Real.log 3) / 3 < c →
      ¬ (∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℝ),
        3 ≤ r → r ≤ (2 * (G.edgeFinset.card : ℝ)) / (n : ℝ) →
        c * r / Real.sqrt (Real.log r) ≤ (hadwigerNumber G : ℝ)) := by
  intro c hc hkt
  obtain ⟨hk4_ccl, hk4_edge⟩ := hadwigerNumber_top_fin_four
  have havg : (3 : ℝ) ≤ (2 * ((⊤ : SimpleGraph (Fin 4)).edgeFinset.card : ℝ)) / ((4 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by norm_num)]
    have hnat : (3 : ℝ) * ((4 : ℕ) : ℝ) ≤
        (2 : ℝ) * ((⊤ : SimpleGraph (Fin 4)).edgeFinset.card : ℝ) := by
      exact_mod_cast (by simpa using hk4_edge)
    linarith
  have hbound := hkt (⊤ : SimpleGraph (Fin 4)) 3 (by norm_num) havg
  rw [hk4_ccl] at hbound
  have hlog_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (Real.log 3) := Real.sqrt_pos.mpr hlog_pos
  have hlt : 4 * Real.sqrt (Real.log 3) < c * 3 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hc
  have hle : c * 3 ≤ 4 * Real.sqrt (Real.log 3) := (div_le_iff₀ hsqrt_pos).mp hbound
  linarith [hlt, hle]

/-- Base case (under standard Lean axioms) for the connected hitting-set lemma on complete graphs
`⊤ : SimpleGraph (Fin N)` (`2 ≤ N`): any `q ≥ 1` nonempty subsets of `Fin N` are met by a
nonempty connected subset `T` of cardinality at most `q`. -/
theorem krivelevichNenadov_connected_hitting_completeGraph {N : ℕ} (hN : 2 ≤ N)
    {q : ℕ} (hq : 1 ≤ q) (W : Fin q → Finset (Fin N)) (hW : ∀ i, (W i).Nonempty) :
    ∃ T : Finset (Fin N),
      T.Nonempty ∧
      ((⊤ : SimpleGraph (Fin N)).induce (T : Set (Fin N))).Connected ∧
      (∀ i, ¬ Disjoint T (W i)) ∧
      T.card ≤ q := by
  classical
  by_cases hNq : N ≤ q
  · let v₀ : Fin N := ⟨0, by omega⟩
    let T : Finset (Fin N) := Finset.univ
    have hTne : T.Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
    refine ⟨T, hTne, connected_induce_top_of_nonempty hTne, fun i hdisj ↦ ?_, by simpa [T]⟩
    obtain ⟨x, hx⟩ := hW i
    exact Finset.disjoint_left.mp hdisj (Finset.mem_univ x) hx
  · let v : Fin q → Fin N := fun i ↦ (hW i).choose
    let T : Finset (Fin N) := Finset.univ.image v
    let i₀ : Fin q := ⟨0, by omega⟩
    have hTne : T.Nonempty := ⟨v i₀, Finset.mem_image_of_mem v (Finset.mem_univ i₀)⟩
    refine ⟨T, hTne, connected_induce_top_of_nonempty hTne, fun i hdisj ↦ ?_, ?_⟩
    · exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem v (Finset.mem_univ i)) (hW i).choose_spec
    · calc
        T.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
        _ = q := Finset.card_fin q

/-- Concrete sharpness witness on `⊥ : SimpleGraph (Fin 4)`: for `d = 0`, `s = 2`, and `q = 4`,
the four `2`-element subsets `{0, 1}`, `{2, 3}`, `{0, 2}`, and `{1, 3}` satisfy all hypotheses
of the connected hitting-set lemma with `0 < d` weakened to `0 ≤ d`, yet no nonempty connected
subset of `⊥` meets all four sets. -/
theorem not_connected_hitting_bot_fin_four :
    ∃ W : Fin 4 → Finset (Fin 4),
      (∀ i, (2 : ℝ) ≤ ((W i).card : ℝ)) ∧
      (⊥ : SimpleGraph (Fin 4)).maxDegree ≤ 0 ∧
      (0 : ℝ) ≤ (⊥ : SimpleGraph (Fin 4)).edgeIsoperimetric ∧
      ¬ ∃ T : Finset (Fin 4),
        T.Nonempty ∧
        ((⊥ : SimpleGraph (Fin 4)).induce (T : Set (Fin 4))).Connected ∧
        (∀ i, ¬ Disjoint T (W i)) := by
  let W : Fin 4 → Finset (Fin 4) := ![{0, 1}, {2, 3}, {0, 2}, {1, 3}]
  have hcheeg : (0 : ℝ) ≤ (⊥ : SimpleGraph (Fin 4)).edgeIsoperimetric :=
    (⊥ : SimpleGraph (Fin 4)).edgeIsoperimetric_nonneg
  refine ⟨W, fun i ↦ ?_, by decide, hcheeg, ?_⟩
  · fin_cases i <;> norm_num [W]
  · rintro ⟨T, hTne, hTconn, hThit⟩
    obtain ⟨v, rfl⟩ := exists_eq_singleton_of_induce_bot_connected hTne hTconn
    fin_cases v
    · exact hThit 1 (by decide)
    · exact hThit 1 (by decide)
    · exact hThit 0 (by decide)
    · exact hThit 0 (by decide)

/-- Hypothesis-sharpness witness for the connected hitting-set lemma: the positive-degree
assumption `0 < d` cannot be weakened to `0 ≤ d` (even without any growth bound on `K`). -/
theorem not_krivelevichNenadov_connected_hitting_zero_degree :
    ¬ (∀ {α : ℝ}, 0 < α → α < 1 / 2 →
      ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ {N : ℕ}, N₀ ≤ N →
          ∀ (H : SimpleGraph (Fin N)) [DecidableRel H.Adj] {d : ℝ},
            0 ≤ d → (H.maxDegree : ℝ) ≤ d → α * d ≤ H.edgeIsoperimetric →
            ∀ {s : ℝ}, 0 < s → ∀ {q : ℕ}, 1 ≤ q → q ≤ N →
              2 * (N : ℝ) ≤ s * (q : ℝ) →
              ∀ (W : Fin q → Finset (Fin N)), (∀ i, s ≤ ((W i).card : ℝ)) →
                ∃ T : Finset (Fin N),
                  T.Nonempty ∧
                  (H.induce (T : Set (Fin N))).Connected ∧
                  (∀ i, ¬ Disjoint T (W i)) ∧
                  (T.card : ℝ) ≤ K * ((N : ℝ) / s) * Real.log ((q : ℝ) * s / (N : ℝ))) := by
  intro hkn
  obtain ⟨_, _, N₀, _, hfor⟩ := hkn (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  obtain ⟨W₄, hW₄_card, _, _, hno₄⟩ := not_connected_hitting_bot_fin_four
  let k : ℕ := N₀ + 1
  have _hk_pos : 0 < k := Nat.succ_pos N₀
  have hN_ge : N₀ ≤ 4 * k := by omega
  let e : Fin 4 × Fin k ≃ Fin (4 * k) := finProdFinEquiv
  let W : Fin 4 → Finset (Fin (4 * k)) :=
    fun i ↦ (W₄ i ×ˢ (Finset.univ : Finset (Fin k))).map e.toEmbedding
  have hmax : ((⊥ : SimpleGraph (Fin (4 * k))).maxDegree : ℝ) ≤ 0 := by
    have hdeg0 : (⊥ : SimpleGraph (Fin (4 * k))).maxDegree = 0 :=
      Nat.eq_zero_of_le_zero (maxDegree_le_of_forall_degree_le _ _ fun v ↦ by simp)
    simp [hdeg0]
  have hcheeg : (1 / 4 : ℝ) * 0 ≤ (⊥ : SimpleGraph (Fin (4 * k))).edgeIsoperimetric := by
    rw [mul_zero]
    exact (⊥ : SimpleGraph (Fin (4 * k))).edgeIsoperimetric_nonneg
  have hs_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : 2 * ((4 * k : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) * ((4 : ℕ) : ℝ) := by
    push_cast
    ring_nf
    exact le_rfl
  have hW_card : ∀ i : Fin 4, ((2 * k : ℕ) : ℝ) ≤ ((W i).card : ℝ) := by
    intro i
    have hci : (W i).card = (W₄ i).card * k := by
      simp [W, Finset.card_product]
    have h2 : (2 : ℝ) ≤ ((W₄ i).card : ℝ) := hW₄_card i
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [hci]
    push_cast
    exact mul_le_mul_of_nonneg_right h2 hk_nn
  obtain ⟨T, hTne, hTconn, hThit, _⟩ :=
    hfor hN_ge (⊥ : SimpleGraph (Fin (4 * k))) (le_refl 0) hmax hcheeg hs_pos
      (by omega : 1 ≤ 4) (by omega : 4 ≤ 4 * k) hsq W hW_card
  obtain ⟨x, rfl⟩ := exists_eq_singleton_of_induce_bot_connected hTne hTconn
  let a : Fin 4 := (e.symm x).1
  refine hno₄ ⟨{a}, Finset.singleton_nonempty a, ?_, fun i hdisj ↦ ?_⟩
  · refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_,
             nonempty := ⟨⟨a, Finset.mem_singleton_self a⟩⟩ }
    rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
    subst hu hv
    exact Reachable.refl _
  · have hnot : ¬ Disjoint {x} (W i) := hThit i
    rw [Finset.disjoint_singleton_left] at hnot hdisj
    push Not at hnot
    obtain ⟨p, hp, hpx⟩ := Finset.mem_map.mp hnot
    have ha_eq : a = p.1 := by simp [a, ← hpx]
    exact hdisj (ha_eq ▸ (Finset.mem_product.mp hp).1)

/-- Separation witness on `Fin 3`: `K_3` has Hadwiger number `3` and Cheeger constant `2`,
whereas `⊥ : SimpleGraph (Fin 3)` has Hadwiger number `1` and Cheeger constant `0`. -/
theorem hadwigerNumber_and_edgeIsoperimetric_fin_three :
    hadwigerNumber (⊤ : SimpleGraph (Fin 3)) = 3 ∧
      hadwigerNumber (⊥ : SimpleGraph (Fin 3)) = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric = 2 ∧
      (⊥ : SimpleGraph (Fin 3)).edgeIsoperimetric = 0 ∧
      (⊤ : SimpleGraph (Fin 3)).Connected := by
  have htop : hadwigerNumber (⊤ : SimpleGraph (Fin 3)) = 3 := by
    rw [PaperLib.SimpleGraph.hadwigerNumber_top, Fintype.card_fin]
  have hbot : hadwigerNumber (⊥ : SimpleGraph (Fin 3)) = 1 :=
    PaperLib.SimpleGraph.hadwigerNumber_bot_of_nonempty
  have hcheeg : (⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric = 2 :=
    edgeIsoperimetric_top_fin_three
  have hpos : 0 < (⊤ : SimpleGraph (Fin 3)).edgeIsoperimetric := by linarith
  exact ⟨htop, hbot, hcheeg, edgeIsoperimetric_bot_fin_three,
    (⊤ : SimpleGraph (Fin 3)).connected_of_edgeIsoperimetric_pos hpos⟩

/-- Base case (under standard Lean axioms) for the Krivelevich--Nenadov square-root minor theorem
on complete graphs `⊤ : SimpleGraph (Fin n)` (`2 ≤ n`):
`Δ(K_n) = n - 1`, `n / 2 ≤ h(K_n)`, `PaperLib.SimpleGraph.hadwigerNumber K_n = n`, and
`1 * √n ≤ PaperLib.SimpleGraph.hadwigerNumber K_n`. -/
theorem krivelevichNenadov_sqrt_minor_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).maxDegree = n - 1 ∧
      (n : ℝ) / 2 ≤ (⊤ : SimpleGraph (Fin n)).edgeIsoperimetric ∧
      hadwigerNumber (⊤ : SimpleGraph (Fin n)) = n ∧
      1 * Real.sqrt (n : ℝ) ≤ (hadwigerNumber (⊤ : SimpleGraph (Fin n)) : ℝ) := by
  have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
    rw [← (⊤ : SimpleGraph (Fin n)).card_neighborFinset_eq_degree]
    have hneig : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
      ext w
      simp only [mem_neighborFinset, top_adj, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ne_comm
    rw [hneig, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  have hmax : (⊤ : SimpleGraph (Fin n)).maxDegree = n - 1 :=
    le_antisymm
      ((⊤ : SimpleGraph (Fin n)).maxDegree_le_of_forall_degree_le _ fun v ↦ (hdeg v).le)
      ((hdeg ⟨0, by omega⟩) ▸ (⊤ : SimpleGraph (Fin n)).degree_le_maxDegree ⟨0, by omega⟩)
  have hcheeg : (n : ℝ) / 2 ≤ (⊤ : SimpleGraph (Fin n)).edgeIsoperimetric := by
    rw [edgeIsoperimetric_def]
    let v₀ : Fin n := ⟨0, by omega⟩
    have hne : {r : ℝ | ∃ A : Finset (Fin n), 0 < A.card ∧ 2 * A.card ≤ Fintype.card (Fin n) ∧
        r = ((⊤ : SimpleGraph (Fin n)).toDigraph.outCutArcCount A : ℝ) / A.card}.Nonempty :=
      ⟨_, ⟨{v₀}, by simp, by simpa using hn, rfl⟩⟩
    refine le_csInf hne ?_
    rintro _ ⟨A, hApos, hAhalf, rfl⟩
    rw [← (⊤ : SimpleGraph (Fin n)).cutEdgeCount_compl_eq_outCutArcCount_toDigraph A,
      cutEdgeCount_def]
    have hinter : (⊤ : SimpleGraph (Fin n)).interedges A Aᶜ = A ×ˢ Aᶜ := by
      ext ⟨u, v⟩
      simp only [mem_interedges_iff, Finset.mem_product, Finset.mem_compl, top_adj, ne_eq]
      exact ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, fun h ↦ hv (h ▸ hu)⟩⟩
    rw [hinter, Finset.card_product, Nat.cast_mul]
    have hAc : Aᶜ.card = n - A.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hAle : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    have hAhalf' : 2 * A.card ≤ n := by simpa using hAhalf
    have hAc_real : (n : ℝ) / 2 ≤ (Aᶜ.card : ℝ) := by
      rw [hAc, Nat.cast_sub hAle]
      have h1 : (2 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hAhalf'
      linarith
    have hApos_real : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
    rw [le_div_iff₀ hApos_real, mul_comm (A.card : ℝ) (Aᶜ.card : ℝ)]
    exact mul_le_mul_of_nonneg_right hAc_real hApos_real.le
  have hhad : hadwigerNumber (⊤ : SimpleGraph (Fin n)) = n := by
    rw [PaperLib.SimpleGraph.hadwigerNumber_top, Fintype.card_fin]
  have hsqrt : 1 * Real.sqrt (n : ℝ) ≤ (hadwigerNumber (⊤ : SimpleGraph (Fin n)) : ℝ) := by
    rw [hhad, one_mul, Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg n, ?_⟩
    have hn_sq : n ≤ n * n := calc
      n ≤ 2 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right n hn
    exact_mod_cast (by simpa [sq] using hn_sq)
  exact ⟨hmax, hcheeg, hhad, hsqrt⟩

/-- Every cycle graph `cycleGraph n` (`3 ≤ n`) is `2`-regular, `K_4`-minor-free, and satisfies
`PaperLib.SimpleGraph.hadwigerNumber (cycleGraph n) ≤ 3`, proved via subcubic
minor-topological equivalence (`isMinor_iff_isTopologicalMinor_of_forall_degree_le_three`) and
branch-vertex degree monotonicity (`IsTopologicalMinorModel.degree_le`). -/
theorem hadwigerNumber_cycleGraph_le_three {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsRegularOfDegree 2 ∧
      ¬ (cycleGraph n).HasCliqueMinor 4 ∧
      hadwigerNumber (cycleGraph n) ≤ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have hno4 : ¬ (cycleGraph (m + 3)).HasCliqueMinor 4 := by
    intro hmin
    have htop : IsTopologicalMinor (completeGraph (Fin 4)) (cycleGraph (m + 3)) :=
      (isMinor_iff_isTopologicalMinor_of_forall_degree_le_three
        fun w ↦ by fin_cases w <;> decide).mp hmin
    obtain ⟨f, hf⟩ := htop
    have hdeg_le : (completeGraph (Fin 4)).degree (0 : Fin 4) ≤
        (cycleGraph (m + 3)).degree (f 0) :=
      hf.degree_le (0 : Fin 4)
    have hk4 : (completeGraph (Fin 4)).degree (0 : Fin 4) = 3 := by decide
    have hcn : (cycleGraph (m + 3)).degree (f 0) = 2 := hreg (f 0)
    omega
  have hle3 : hadwigerNumber (cycleGraph (m + 3)) ≤ 3 := by
    by_contra! hgt
    exact hno4 (PaperLib.SimpleGraph.hasCliqueMinor_iff_le_hadwigerNumber.mpr hgt)
  exact ⟨hreg, hno4, hle3⟩

/-- Concrete zero-degree minor-vs-square-root separation on edgeless graphs: for every `β > 0`
and `n₀ : ℕ`, there exists `n ≥ max n₀ 2` such that `(⊥ : SimpleGraph (Fin n))` has maximum
degree `0`, nonnegative edge-isoperimetric constant, and
`(PaperLib.SimpleGraph.hadwigerNumber (⊥ : SimpleGraph (Fin n)) : ℝ) < β * Real.sqrt (n : ℝ)`. -/
theorem exists_bot_hadwigerNumber_lt_sqrt {β : ℝ} (hβ : 0 < β) (n₀ : ℕ) :
    ∃ n : ℕ, max n₀ 2 ≤ n ∧
      (⊥ : SimpleGraph (Fin n)).maxDegree = 0 ∧
      0 ≤ (⊥ : SimpleGraph (Fin n)).edgeIsoperimetric ∧
      (hadwigerNumber (⊥ : SimpleGraph (Fin n)) : ℝ) < β * Real.sqrt (n : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hβ
  let m : ℕ := max (k + 1) (max n₀ 2)
  have hm_ge2 : 2 ≤ m := (le_max_right n₀ 2).trans (le_max_right (k + 1) _)
  have hm_ge_n0 : max n₀ 2 ≤ m := le_max_right (k + 1) _
  have hm_ge_k1 : k + 1 ≤ m := le_max_left (k + 1) _
  have hm_le_sq : m ≤ m * m := calc
    m ≤ 2 * m := by omega
    _ ≤ m * m := Nat.mul_le_mul_right m hm_ge2
  have hcheeg : 0 ≤ (⊥ : SimpleGraph (Fin (m * m))).edgeIsoperimetric :=
    (⊥ : SimpleGraph (Fin (m * m))).edgeIsoperimetric_nonneg
  refine ⟨m * m, hm_ge_n0.trans hm_le_sq, ?_, hcheeg, ?_⟩
  · exact Nat.eq_zero_of_le_zero (maxDegree_le_of_forall_degree_le _ _ fun v ↦ by simp)
  · have hne : Nonempty (Fin (m * m)) := ⟨⟨0, by omega⟩⟩
    rw [PaperLib.SimpleGraph.hadwigerNumber_bot_of_nonempty, Nat.cast_one]
    have hsqrt : Real.sqrt ((m * m : ℕ) : ℝ) = (m : ℝ) := by
      push_cast
      exact Real.sqrt_mul_self (Nat.cast_nonneg m)
    rw [hsqrt]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1_lt : (1 : ℝ) < β * ((k : ℝ) + 1) := (div_lt_iff₀ hk1_pos).mp hk
    have hk1_le_m : ((k : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hm_ge_k1
    have hmul_le : β * ((k : ℝ) + 1) ≤ β * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hk1_le_m hβ.le
    linarith

/-- Hypothesis-sharpness witness for the Krivelevich--Nenadov square-root minor theorem: the
degree lower bound `3 ≤ d` cannot be weakened to `d = 0`. -/
theorem not_krivelevichNenadov_cheeger_sqrt_minor_zero_degree :
    ¬ (∀ {ε : ℝ}, 0 < ε →
      ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ {n : ℕ}, n₀ ≤ n →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {d : ℕ},
            G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
            β * Real.sqrt (n : ℝ) ≤ (hadwigerNumber G : ℝ)) := by
  intro hkn
  obtain ⟨β, hβ, n₀, _, hfor⟩ := hkn zero_lt_one
  obtain ⟨n, hn, hmax, hcheeg, hlt⟩ := exists_bot_hadwigerNumber_lt_sqrt hβ n₀
  have hle := hfor (le_trans (le_max_left n₀ 2) hn) (⊥ : SimpleGraph (Fin n)) (d := 0)
    (by simp [hmax]) (by simpa using hcheeg)
  linarith

end StandardAxioms

/-! ### 3. Kostochka--Thomason Average-Degree Complete Minor Theorem -/

section KostochkaThomason

universe u

/-- **Kostochka--Thomason Average-Degree Complete Minor Theorem** (Kostochka 1982/1984;
Thomason 1984/2001): there exists an absolute constant `c > 0` such that every finite simple
graph `G` (`V : Type u`) with average degree at least `r ≥ 3` contains a complete minor of order
at least `c * r / Real.sqrt (Real.log r)`. Proved unconditionally under standard Lean axioms from
`SimpleGraph.exists_hasCliqueMinor_of_card_edgeFinset_gt`. -/
theorem exists_kostochkaThomason_const_general :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℝ),
        3 ≤ r → r ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) →
        c * r / Real.sqrt (Real.log r) ≤ (hadwigerNumber G : ℝ) := by
  refine ⟨1 / 2000, by norm_num, fun {V} _ G _ r hr havg ↦ ?_⟩
  have hne : Nonempty V := by
    by_contra hemp
    have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hemp)
    rw [hcard0, Nat.cast_zero, div_zero] at havg
    linarith
  by_cases hsmall : (1 / 2000 : ℝ) * r / Real.sqrt (Real.log r) ≤ 3
  · have h3 : (3 : ℝ) ≤ (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) := hr.trans havg
    have hminor : (3 : ℝ) ≤ (hadwigerNumber G : ℝ) := by
      exact_mod_cast kostochkaThomason_base_case_three G h3
    exact hsmall.trans hminor
  · push Not at hsmall
    let c : ℝ := 1 / 2000
    let target : ℝ := c * r / Real.sqrt (Real.log r)
    have htarget3 : 3 < target := hsmall
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog_r_gt1 : 1 < Real.log r := by
      have h1 : 1 < Real.log 3 := by simpa using Real.log_lt_log (Real.exp_pos 1) hexp1
      exact h1.trans_le (Real.log_le_log (by norm_num) hr)
    have hsqrt_r_gt1 : 1 < Real.sqrt (Real.log r) :=
      Real.lt_sqrt_of_sq_lt (by linarith : (1 : ℝ) ^ 2 < Real.log r)
    have hsqrt_r_pos : 0 < Real.sqrt (Real.log r) := by linarith
    have hc_pos : 0 < c := by norm_num [c]
    have hr_pos : 0 < r := by linarith
    let k : ℕ := Nat.ceil target
    have htarget_le_k : target ≤ (k : ℝ) := Nat.le_ceil target
    have hk_gt3 : 3 < (k : ℝ) := htarget3.trans_le htarget_le_k
    have hk_nat_gt3 : 3 < k := by exact_mod_cast hk_gt3
    have hk3 : 3 ≤ k := by omega
    have hk_lt_add : (k : ℝ) < target + 1 := Nat.ceil_lt_add_one (by linarith)
    have hk_lt_43 : (k : ℝ) < (4 / 3 : ℝ) * target := by linarith
    have htarget_lt_cr : target < c * r := by
      dsimp [target]
      exact div_lt_self (mul_pos hc_pos hr_pos) hsqrt_r_gt1
    have hk_lt_r : (k : ℝ) < r := by
      have h1 : (4 / 3 : ℝ) * target < (4 / 3 : ℝ) * (c * r) :=
        mul_lt_mul_of_pos_left htarget_lt_cr (by norm_num)
      have h2 : (4 / 3 : ℝ) * (c * r) ≤ r := by
        dsimp [c]
        linarith
      linarith [h1, h2]
    have hk_pos_real : (0 : ℝ) < (k : ℝ) := by linarith
    have hsqrt_k_le : Real.sqrt (Real.log (k : ℝ)) ≤ Real.sqrt (Real.log r) :=
      Real.sqrt_le_sqrt (Real.log_le_log hk_pos_real hk_lt_r.le)
    have h440 : 440 * (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) < (1 / 2 : ℝ) * r := by
      have h1 : 440 * (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) ≤
          440 * (k : ℝ) * Real.sqrt (Real.log r) := by gcongr
      have h2 : 440 * (k : ℝ) * Real.sqrt (Real.log r) <
          440 * ((4 / 3 : ℝ) * target) * Real.sqrt (Real.log r) := by gcongr
      have h3 : 440 * ((4 / 3 : ℝ) * target) * Real.sqrt (Real.log r) = (22 / 75 : ℝ) * r := by
        dsimp [target, c]
        field_simp [hsqrt_r_pos.ne']
        ring
      linarith
    have hcardV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hhalf_le_E : (1 / 2 : ℝ) * r * (Fintype.card V : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      have hmul := (le_div_iff₀ hcardV_pos).mp havg
      linarith
    have hE_lt :
        440 * (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) * (Fintype.card V : ℝ) <
          (G.edgeFinset.card : ℝ) := by
      have hmul : 440 * (k : ℝ) * Real.sqrt (Real.log (k : ℝ)) * (Fintype.card V : ℝ) <
          (1 / 2 : ℝ) * r * (Fintype.card V : ℝ) := by gcongr
      exact hmul.trans_le hhalf_le_E
    have hminor : G.HasCliqueMinor k :=
      G.exists_hasCliqueMinor_of_card_edgeFinset_gt k hk3 (by convert hE_lt)
    exact htarget_le_k.trans hminor.real_le_hadwigerNumber

/-- **Kostochka--Thomason Average-Degree Complete Minor Theorem** (Kostochka 1982/1984;
Thomason 1984/2001): there exists an absolute constant `c > 0` such that every finite simple
graph `G` on `Fin n` with average degree at least `r ≥ 3` contains a complete minor of order
at least `c * r / Real.sqrt (Real.log r)`. -/
theorem exists_kostochkaThomason_const :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℝ),
        3 ≤ r → r ≤ (2 * (G.edgeFinset.card : ℝ)) / (n : ℝ) →
        c * r / Real.sqrt (Real.log r) ≤ (hadwigerNumber G : ℝ) := by
  obtain ⟨c, hc, hgen⟩ := exists_kostochkaThomason_const_general.{0}
  refine ⟨c, hc, fun {n} G _ r hr havg ↦ ?_⟩
  simpa [Fintype.card_fin] using hgen G r hr (by simpa [Fintype.card_fin] using havg)

end KostochkaThomason

/-! ### 3. Square-Root Complete Minor Theorem under Linear Edge Expansion -/

section SqrtMinor

universe u

private abbrev comapDecidableRel {V W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : W → V) : DecidableRel (G.comap f).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj (f x) (f y)))

private lemma iso_maxDegree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) : H.maxDegree = G.maxDegree := by
  rw [← maxOutDegree_toDigraph H, ← maxOutDegree_toDigraph G]
  let ψ : G.toDigraph.Iso H.toDigraph :=
    { toEquiv := φ.toEquiv, map_rel_iff' := φ.map_rel_iff }
  exact ψ.maxOutDegree_eq

private lemma exists_subset_card_between_of_biUnion_card_gt {α β : Type*} [DecidableEq β]
    (f : α → Finset β) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {K : Finset α} (hstep : ∀ c ∈ K, ((f c).card : ℝ) ≤ b - a)
    (htot : b < ((K.biUnion f).card : ℝ)) :
    ∃ I ⊆ K, a ≤ ((I.biUnion f).card : ℝ) ∧ ((I.biUnion f).card : ℝ) ≤ b := by
  classical
  have hdisj :
      ∀ {M : Finset α}, (∀ c ∈ M, ((f c).card : ℝ) ≤ b - a) →
        (((M.biUnion f).card : ℝ) < a ∨
          ∃ I ⊆ M, a ≤ ((I.biUnion f).card : ℝ) ∧ ((I.biUnion f).card : ℝ) ≤ b) := by
    intro M
    induction M using Finset.induction with
    | empty =>
      intro _
      exact Or.inl (by simp [ha])
    | insert c J _ ih =>
      intro hM
      have hJ : ∀ x ∈ J, ((f x).card : ℝ) ≤ b - a :=
        fun x hx ↦ hM x (Finset.mem_insert_of_mem hx)
      rcases ih hJ with hlt | ⟨I, hIJ, haI, hbI⟩
      · by_cases hlt' : (((insert c J).biUnion f).card : ℝ) < a
        · exact Or.inl hlt'
        · refine Or.inr ⟨insert c J, Finset.Subset.refl _, le_of_not_gt hlt', ?_⟩
          rw [Finset.biUnion_insert]
          have hunion : ((f c ∪ J.biUnion f).card : ℝ) ≤ (f c).card + (J.biUnion f).card := by
            exact_mod_cast Finset.card_union_le (f c) (J.biUnion f)
          have hc_le : ((f c).card : ℝ) ≤ b - a := hM c (Finset.mem_insert_self c J)
          linarith
      · exact Or.inr ⟨I, hIJ.trans (Finset.subset_insert c J), haI, hbI⟩
  rcases hdisj hstep with hlt | hex
  · linarith
  · exact hex

private lemma exists_cut_set_of_isBalancedSeparator {V : Type*} [Fintype V]
    (G : SimpleGraph V) {S : Finset V}
    (hSbal : PaperLib.SimpleGraph.IsBalancedSeparator G (S : Set V))
    (hScard : (S.card : ℝ) < (Fintype.card V : ℝ) / 12) :
    ∃ U : Finset V,
      0 < U.card ∧
      2 * U.card ≤ Fintype.card V ∧
      (Fintype.card V : ℝ) / 12 ≤ (U.card : ℝ) ∧
      G.vertexBoundaryFinset U ⊆ S := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have hS_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
    linarith [hS_nn]
  let R : Set V := (S : Set V)ᶜ
  let f : (G.induce R).ConnectedComponent → Finset V :=
    fun C ↦ (Subtype.val '' C.supp).toFinset
  let K : Finset (G.induce R).ConnectedComponent :=
    Sᶜ.attach.image fun ⟨v, hv⟩ ↦ (G.induce R).connectedComponentMk ⟨v, Finset.mem_compl.mp hv⟩
  have hK : K.biUnion f = Sᶜ := by
    ext v
    simp only [Finset.mem_biUnion, K, f, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Set.mem_toFinset]
    constructor
    · rintro ⟨C, ⟨w, _, rfl⟩, ⟨x, _, rfl⟩⟩
      exact Finset.mem_compl.mpr x.property
    · intro hv
      have hvR : v ∈ R := Finset.mem_compl.mp hv
      exact ⟨(G.induce R).connectedComponentMk ⟨v, hvR⟩, ⟨v, hv, rfl⟩,
        ⟨⟨v, hvR⟩, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩⟩
  have hstep : ∀ C ∈ K,
      ((f C).card : ℝ) ≤ 5 * (Fintype.card V : ℝ) / 6 - (Fintype.card V : ℝ) / 6 := by
    intro C _
    have hbalC : ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 :=
      (PaperLib.SimpleGraph.isBalancedSeparator_iff_fintypeCard G (S : Set V)).mp hSbal C
    have hcardC : (f C).card = (Subtype.val '' C.supp).ncard := by
      simp [f, Set.ncard_eq_toFinset_card']
    rw [hcardC]
    linarith
  have hcompl_nat : Sᶜ.card + S.card = Fintype.card V := Finset.card_compl_add_card S
  have hcompl : (Sᶜ.card : ℝ) + (S.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hcompl_nat
  have htot : 5 * (Fintype.card V : ℝ) / 6 < ((K.biUnion f).card : ℝ) := by
    rw [hK]
    linarith
  obtain ⟨I, hIK, haI, hbI⟩ :=
    exists_subset_card_between_of_biUnion_card_gt f
      (a := (Fintype.card V : ℝ) / 6) (b := 5 * (Fintype.card V : ℝ) / 6)
      (by positivity) (by linarith) hstep htot
  let A : Finset V := I.biUnion f
  have hA_sub : A ⊆ Sᶜ :=
    (Finset.biUnion_subset_biUnion_of_subset_left f hIK).trans (by rw [hK])
  have hclosed : ∀ {u w : V}, u ∈ A → w ∈ Sᶜ → G.Adj u w → w ∈ A := by
    intro u w hu hw hadj
    obtain ⟨C, hCI, hx⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨x, hxC, hxu⟩ := Set.mem_toFinset.mp hx
    have hwR : w ∈ R := Finset.mem_compl.mp hw
    have hadjR : (G.induce R).Adj x ⟨w, hwR⟩ := by
      change G.Adj x.val w
      rwa [hxu]
    have hwC : ⟨w, hwR⟩ ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hxC ⊢
      exact (ConnectedComponent.eq.mpr ⟨hadjR.symm.toWalk⟩).trans hxC
    exact Finset.mem_biUnion.mpr ⟨C, hCI, Set.mem_toFinset.mpr ⟨⟨w, hwR⟩, hwC, rfl⟩⟩
  by_cases hA2 : 2 * A.card ≤ Fintype.card V
  · have hA_lb : (Fintype.card V : ℝ) / 12 ≤ (A.card : ℝ) := by
      change (Fintype.card V : ℝ) / 6 ≤ (A.card : ℝ) at haI
      linarith
    have hA_pos : 0 < A.card := by
      have hpos_real : (0 : ℝ) < (A.card : ℝ) := by linarith
      exact_mod_cast hpos_real
    refine ⟨A, hA_pos, hA2, hA_lb, fun w hw ↦ ?_⟩
    obtain ⟨hwA, u, huA, hadj⟩ := G.mem_vertexBoundaryFinset_iff.mp hw
    by_contra hwS
    exact hwA (hclosed huA (Finset.mem_compl.mpr hwS) hadj)
  · let U : Finset V := Sᶜ \ A
    have hsdiff_nat : U.card + A.card = Sᶜ.card := Finset.card_sdiff_add_card_eq_card hA_sub
    have hsdiff : (U.card : ℝ) + (A.card : ℝ) = (Sᶜ.card : ℝ) := by
      exact_mod_cast hsdiff_nat
    have hU_lb : (Fintype.card V : ℝ) / 12 ≤ (U.card : ℝ) := by
      change (A.card : ℝ) ≤ 5 * (Fintype.card V : ℝ) / 6 at hbI
      linarith
    have hU_pos : 0 < U.card := by
      have hpos_real : (0 : ℝ) < (U.card : ℝ) := by linarith
      exact_mod_cast hpos_real
    have hU_half : 2 * U.card ≤ Fintype.card V := by omega
    refine ⟨U, hU_pos, hU_half, hU_lb, fun w hw ↦ ?_⟩
    obtain ⟨hwU, u, huU, hadj⟩ := G.mem_vertexBoundaryFinset_iff.mp hw
    by_contra hwS
    have hwSc : w ∈ Sᶜ := Finset.mem_compl.mpr hwS
    have hwA : w ∈ A := by
      by_contra hwA
      exact hwU (Finset.mem_sdiff.mpr ⟨hwSc, hwA⟩)
    obtain ⟨huSc, huA⟩ := Finset.mem_sdiff.mp huU
    exact huA (hclosed hwA huSc hadj.symm)

/-- **Krivelevich--Nenadov Square-Root Complete Minor Theorem** (Krivelevich--Nenadov 2021):
for every `ε > 0`, there exist `β > 0` and `n₀ ≥ 2` such that every `n`-vertex simple graph `G`
(`n₀ ≤ n`) with maximum degree at most `d ≥ 3` and Cheeger constant `h(G) ≥ ε * d` contains a
complete minor of order at least `β * Real.sqrt n`. Proved under standard Lean axioms from the
Alon--Seymour--Thomas balanced separator bound. -/
theorem exists_krivelevichNenadov_cheeger_sqrt_minor :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ {n : ℕ}, n₀ ≤ n →
          ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {d : ℕ},
            3 ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
            β * Real.sqrt (n : ℝ) ≤ (hadwigerNumber G : ℝ) := by
  intro ε hε
  by_cases hε1 : ε ≤ 1
  · let β : ℝ := ε / 505
    have hβ : 0 < β := by positivity
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge ((3 / β) ^ 2)
    let n₀ : ℕ := max 144 m₀
    refine ⟨β, hβ, n₀, by omega, fun {n} hn G _ {d} hd hmax hcheeg ↦ ?_⟩
    by_contra! hlt
    have hn144 : 144 ≤ n := (le_max_left 144 m₀).trans hn
    have hnm₀ : m₀ ≤ n := (le_max_right 144 m₀).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hsq_le : (3 / β) ^ 2 ≤ (n : ℝ) := hm₀.trans (by exact_mod_cast hnm₀)
    have h3_div_le : 3 / β ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 / β)]
      exact Real.sqrt_le_sqrt hsq_le
    have h3_le : 3 ≤ β * Real.sqrt (n : ℝ) := by
      have hmul := (div_le_iff₀ hβ).mp h3_div_le
      linarith
    let t : ℕ := ⌈β * Real.sqrt (n : ℝ)⌉₊
    have ht_ge_real : β * Real.sqrt (n : ℝ) ≤ (t : ℝ) := Nat.le_ceil _
    have ht3 : 3 ≤ t := by exact_mod_cast h3_le.trans ht_ge_real
    have ht_gt_ccl : hadwigerNumber G < t := by exact_mod_cast hlt.trans_le ht_ge_real
    have hfree : ¬ G.HasCliqueMinor t := by
      rw [PaperLib.SimpleGraph.hasCliqueMinor_iff_le_hadwigerNumber]
      omega
    have ht_le : (t : ℝ) ≤ 2 * β * Real.sqrt (n : ℝ) := by
      have hceil : (t : ℝ) < β * Real.sqrt (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    obtain ⟨S, hSbal, hScard_min⟩ :=
      exists_finset_isBalancedSeparator_of_not_hasCliqueMinor ht3 hfree
    have hScard_le : (S.card : ℝ) ≤ 42 * β * (n : ℝ) := by
      have h1 : (S.card : ℝ) ≤ 21 * (t : ℝ) * Real.sqrt (n : ℝ) := by
        simpa [Fintype.card_fin] using hScard_min.trans (min_le_right _ _)
      have h2 : 21 * (t : ℝ) * Real.sqrt (n : ℝ) ≤
          21 * (2 * β * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by gcongr
      have h3 : 21 * (2 * β * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
          42 * β * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at h3
      linarith
    have h42β : 42 * β ≤ 42 / 505 := by
      change 42 * (ε / 505) ≤ 42 / 505
      linarith
    have hScard_lt : (S.card : ℝ) < (Fintype.card (Fin n) : ℝ) / 12 := by
      rw [Fintype.card_fin]
      nlinarith
    obtain ⟨U, hU_pos, hU_half, hU_lb, hU_ext⟩ :=
      exists_cut_set_of_isBalancedSeparator G hSbal hScard_lt
    rw [Fintype.card_fin] at hU_lb
    have hcut_nat : G.cutEdgeCount U Uᶜ ≤ S.card * d := calc
      G.cutEdgeCount U Uᶜ ≤ (G.vertexBoundaryFinset U).card * G.maxDegree :=
        G.cutEdgeCount_compl_le_card_vertexBoundaryFinset_mul_maxDegree U
      _ ≤ S.card * d := Nat.mul_le_mul (Finset.card_le_card hU_ext) hmax
    have hcut_ub : (G.cutEdgeCount U Uᶜ : ℝ) ≤ 42 * β * (n : ℝ) * (d : ℝ) := by
      have h1 : (G.cutEdgeCount U Uᶜ : ℝ) ≤ (S.card : ℝ) * (d : ℝ) := by
        exact_mod_cast hcut_nat
      nlinarith
    have hcut_lb : ε * (d : ℝ) * ((n : ℝ) / 12) ≤ (G.cutEdgeCount U Uᶜ : ℝ) := calc
      ε * (d : ℝ) * ((n : ℝ) / 12) ≤ ε * (d : ℝ) * (U.card : ℝ) := by gcongr
      _ ≤ G.edgeIsoperimetric * (U.card : ℝ) := by gcongr
      _ ≤ (G.cutEdgeCount U Uᶜ : ℝ) :=
        G.edgeIsoperimetric_mul_card_le_cutEdgeCount_compl hU_pos hU_half
    have hβ_def : β = ε / 505 := rfl
    rw [hβ_def] at hcut_ub
    have hprod_pos : 0 < ε * (n : ℝ) * (d : ℝ) := by positivity
    linarith
  · push Not at hε1
    refine ⟨1, zero_lt_one, 2, le_rfl, fun {n} hn G _ {d} hd hmax hcheeg ↦ False.elim ?_⟩
    let v₀ : Fin n := ⟨0, by omega⟩
    have hcard2 : 2 ≤ Fintype.card (Fin n) := by simp [hn]
    have hdeg1 : G.edgeIsoperimetric ≤ (G.degree v₀ : ℝ) :=
      G.edgeIsoperimetric_le_degree hcard2 v₀
    have hdeg2 : (G.degree v₀ : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree v₀)
    have hdeg3 : (G.maxDegree : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hmax
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    nlinarith

/-- Universe-polymorphic lift of `SimpleGraph.exists_krivelevichNenadov_cheeger_sqrt_minor` to
arbitrary finite simple graphs `G : SimpleGraph V` (`V : Type u`). -/
theorem exists_krivelevichNenadov_cheeger_sqrt_minor_general :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ β : ℝ, 0 < β ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
        ∀ {V : Type u} [Fintype V],
          n₀ ≤ Fintype.card V →
          ∀ (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
            3 ≤ d → G.maxDegree ≤ d → ε * (d : ℝ) ≤ G.edgeIsoperimetric →
            β * Real.sqrt (Fintype.card V : ℝ) ≤ (hadwigerNumber G : ℝ) := by
  intro ε hε
  obtain ⟨β, hβ, n₀, hn₀, hkn⟩ := exists_krivelevichNenadov_cheeger_sqrt_minor hε
  refine ⟨β, hβ, n₀, hn₀, fun {V} _ hn G _ {d} hd hmax hcheeg ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let _ : DecidableRel G'.Adj := comapDecidableRel G e.symm
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b
        simp }
  have hmax' : G'.maxDegree ≤ d := by
    simpa [iso_maxDegree_eq iso] using hmax
  have hcheeg' : ε * (d : ℝ) ≤ G'.edgeIsoperimetric := by
    simpa [iso.edgeIsoperimetric_eq] using hcheeg
  rw [PaperLib.SimpleGraph.Iso.hadwigerNumber_eq iso]
  exact hkn hn G' hd hmax' hcheeg'

end SqrtMinor

end SimpleGraph

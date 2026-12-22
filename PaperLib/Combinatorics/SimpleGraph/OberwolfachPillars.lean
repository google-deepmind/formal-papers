module

public import PaperLib.Combinatorics.SimpleGraph.CycleFactorization
public import PaperLib.Meta.Megatheorem

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Uniform Oberwolfach Cycle-Factorization Pillars and Sharpness Counterexamples

This module establishes small-order base cases and unconditional hypothesis-sharpness
counterexamples under standard Lean axioms for uniform cycle factorizations of complete and
complete equipartite graphs, states the unified complete equipartite uniform Oberwolfach
characterization (`1 ≤ x`, `2 ≤ y`, `3 ≤ m`) combining Alspach, Schellenberg, Stinson, and
Wagner (1989) with Liu (2003), derives both the odd-order complete-graph theorem and Liu's
`2 ≤ x` equipartite theorem as corollaries, and deduces the Kirkman $K_3$-factor decomposition
of $K_x[\overline{K}_3]$ for odd $x \ge 3$.

## Main declarations

- **Unmarked base cases and sharpness counterexamples (standard Lean axioms)**:
  - `PaperLib.SimpleGraph.hasCycleFactorization_top_fin3`: $K_3$ admits a $C_3$-factorization.
  - `PaperLib.SimpleGraph.hasCycleFactorization_completeEquipartiteGraph_two_two`:
    $K_{2; 2} \cong C_4$ admits a $C_4$-factorization.
  - `PaperLib.SimpleGraph.not_hasCycleFactorization_completeEquipartiteGraph_two_three_three`: the
    octahedron $K_{3; 2}$ ($3$ parts of size $2$) admits no $C_3$-factorization, witnessing the
    sporadic exception $(x, y, m) = (2, 3, 3)$ in Liu's theorem.
  - `PaperLib.SimpleGraph.not_hasCycleFactorization_bipartite_odd`: $K_{2; x}$ admits no
    $C_m$-factorization for odd $m$, witnessing sharpness of $y = 2 \Rightarrow 2 \mid m$.
  - `PaperLib.SimpleGraph.not_hasCycleFactorization_top_of_even_card`: $K_V$ on a nonempty
    even-order finite vertex type $V$ admits no $C_m$-factorization, witnessing sharpness of odd
    order for $K_V$.
- **Unified literature pillar and corollaries**:
  - `PaperLib.SimpleGraph.completeEquipartiteGraph_hasCycleFactorization_iff`: unified complete
    equipartite uniform Oberwolfach theorem (`1 ≤ x`, `2 ≤ y`, `3 ≤ m`), combining Alspach,
    Schellenberg, Stinson, and Wagner (1989, Theorem 1) and Liu (2003, Theorem 1.2).
  - `PaperLib.SimpleGraph.alspach_schellenberg_stinson_wagner_odd_cycleFactorization`: Theorem 1 of
    Alspach, Schellenberg, Stinson, and Wagner (1989), derived from the unified pillar at `x = 1`.
  - `PaperLib.SimpleGraph.liu_completeEquipartiteGraph_cycleFactorization_iff`: Theorem 1.2 of
    Liu (2003), derived from the unified pillar for `2 ≤ x`.
  - `PaperLib.SimpleGraph.kirkman_lexProd_bot_three_decomposition`,
    `PaperLib.SimpleGraph.kirkman_lexProd_bot_three_hasCycleFactorization`: Kirkman $K_3$-factor
    decomposition of $K_x[\overline{K}_3]$ for odd $x \ge 3$.

## References

- B. Alspach, P. J. Schellenberg, D. R. Stinson, and D. Wagner, *The Oberwolfach problem and
  factors of uniform odd length cycles*, Journal of Combinatorial Theory, Series A **52** (1989),
  no. 1, 20–43, Theorem 1. DOI: `10.1016/0097-3165(89)90059-9`.
- J. Liu, *The equipartite Oberwolfach problem with uniform tables*, Journal of Combinatorial
  Theory, Series A **101** (2003), no. 1, 20–34, Theorem 1.2.
  DOI: `10.1016/s0097-3165(02)00011-0`.
- M. Šajna, *Cycle decompositions III: Complete graphs and fixed length cycles*, Journal of
  Combinatorial Designs **10** (2002), no. 1, 27–78. DOI: `10.1002/jcd.1027`.
* Fatih Yetgin, Uğur Odabaşı, Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two
  Cycle Sizes*, arXiv:2209.14588 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Base Cases and Sharpness Counterexamples Under Standard Lean Axioms -/

section BaseAndSharpness

/-- Base case $v = 3, m = 3$: the complete graph `⊤ : SimpleGraph (Fin 3)` admits a
`3`-cycle factorization (consisting of a single triangle factor). -/
theorem hasCycleFactorization_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).HasCycleFactorization 3 := by
  refine HasCycleFactorization.of_isEdgeDecomposition (by decide : 0 < 1)
    (F := fun _ : Fin 1 ↦ (⊤ : SimpleGraph (Fin 3)))
    (isEdgeDecomposition_iff.mpr ⟨?_, iSup_const⟩) ?_
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro _
    exact isCycleFactor_three_iff.mpr (isHFactor_self _)

private def completeEquipartiteTwoTwoIsoCycleFour :
    completeEquipartiteGraph 2 2 ≃g cycleGraph 4 where
  toEquiv := {
    toFun := fun p ↦ ⟨p.1.val + 2 * p.2.val, by omega⟩
    invFun := fun k ↦ (⟨k.val % 2, by omega⟩, ⟨k.val / 2, by omega⟩)
    left_inv := fun ⟨a, b⟩ ↦ by
      fin_cases a <;> fin_cases b <;> rfl
    right_inv := fun k ↦ by
      fin_cases k <;> rfl
  }
  map_rel_iff' {p q} := by
    rcases p with ⟨a₁, b₁⟩
    rcases q with ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> decide

/-- Equipartite base case $(x, y, m) = (2, 2, 4)$: the complete bipartite graph
`completeEquipartiteGraph 2 2` ($K_{2; 2} \cong C_4$) admits a `4`-cycle factorization. -/
theorem hasCycleFactorization_completeEquipartiteGraph_two_two :
    (completeEquipartiteGraph 2 2).HasCycleFactorization 4 := by
  rw [completeEquipartiteTwoTwoIsoCycleFour.hasCycleFactorization_iff]
  refine HasCycleFactorization.of_isEdgeDecomposition (by decide : 0 < 1)
    (F := fun _ : Fin 1 ↦ cycleGraph 4)
    (isEdgeDecomposition_iff.mpr ⟨?_, iSup_const⟩) ?_
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro _
    exact isCycleFactor_iff.mpr ⟨by decide, isHFactor_self _⟩

/-- **Sporadic sharpness counterexample $(x, y, m) = (2, 3, 3)$**: the octahedron
`completeEquipartiteGraph 3 2` ($3$ parts of size $2$, $6$ vertices, $4$-regular) satisfies
$3 \mid 6$ and even degree $4$, yet admits no $C_3$-factorization because removing one spanning
pair of vertex-disjoint triangles leaves a bipartite subgraph between the two triangle blocks. -/
theorem not_hasCycleFactorization_completeEquipartiteGraph_two_three_three :
    ¬ (completeEquipartiteGraph 3 2).HasCycleFactorization 3 := by
  classical
  intro hcf
  let G : SimpleGraph (Fin 3 × Fin 2) := completeEquipartiteGraph 3 2
  have hdeg : ∀ v : Fin 3 × Fin 2, (G.neighborSet v).ncard = 2 * 2 := by
    intro v
    have hd : G.degree v = 4 := by
      simpa [G] using degree_completeEquipartiteGraph (r := 3) (t := 2) v
    have hnc : (G.neighborSet v).ncard = G.degree v := by
      rw [_root_.SimpleGraph.degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    omega
  obtain ⟨_, F, hdecomp, hfac⟩ := hcf.exists_of_ncard_neighborSet hdeg
  have hF0 : G.IsHFactor (⊤ : SimpleGraph (Fin 3)) (F 0) :=
    isCycleFactor_three_iff.mp (hfac 0)
  rcases isHFactor_iff.mp hF0 with ⟨_, P₀, hne₀, hdisj₀, hcov₀, _, hiso₀⟩
  have hcard_mem : ∀ S ∈ P₀, S.toFinset.card = 3 := by
    intro S hS
    rcases hiso₀ S hS with ⟨φ⟩
    rw [Set.toFinset_card]
    simpa using Fintype.card_congr φ.toEquiv
  have hclique_mem : ∀ S ∈ P₀, ∀ ⦃u v : Fin 3 × Fin 2⦄,
      u ∈ S → v ∈ S → u ≠ v → (F 0).Adj u v := by
    intro S hS u v hu hv huv
    rcases hiso₀ S hS with ⟨φ⟩
    have hsub : (⟨u, hu⟩ : S) ≠ ⟨v, hv⟩ := fun heq ↦ huv (congrArg Subtype.val heq)
    have htop : (⊤ : SimpleGraph (Fin 3)).Adj (φ ⟨u, hu⟩) (φ ⟨v, hv⟩) :=
      φ.injective.ne hsub
    exact φ.map_adj_iff.mp htop
  rcases hne₀ with ⟨S₀, hS₀⟩
  have hS₀_card : S₀.toFinset.card = 3 := hcard_mem S₀ hS₀
  have hcompl_card : S₀ᶜ.toFinset.card = 3 := by
    have htot : S₀.toFinset.card + S₀ᶜ.toFinset.card =
        Fintype.card (Fin 3 × Fin 2) := by
      rw [Set.toFinset_compl, Finset.card_add_card_compl]
    have h6 : Fintype.card (Fin 3 × Fin 2) = 6 := by decide
    omega
  obtain ⟨w₀, hw₀_fin⟩ := Finset.card_pos.mp (by omega : 0 < S₀ᶜ.toFinset.card)
  have hw₀ : w₀ ∉ S₀ := by simpa using Set.mem_toFinset.mp hw₀_fin
  rcases Set.mem_sUnion.mp (hcov₀.symm ▸ Set.mem_univ w₀) with ⟨S₁, hS₁, hw₀S₁⟩
  have hS10 : S₁ ≠ S₀ := fun heq ↦ hw₀ (heq ▸ hw₀S₁)
  have hsub_compl : S₁.toFinset ⊆ S₀ᶜ.toFinset := by
    intro x hx
    rw [Set.mem_toFinset] at hx ⊢
    exact Set.disjoint_left.mp (hdisj₀ hS₁ hS₀ hS10) hx
  have hS₁_card : S₁.toFinset.card = 3 := hcard_mem S₁ hS₁
  have hfin_eq : S₁.toFinset = S₀ᶜ.toFinset :=
    Finset.eq_of_subset_of_card_le hsub_compl (by omega)
  have hcompl_mem : S₀ᶜ ∈ P₀ := by
    have hset_eq : S₁ = S₀ᶜ := Set.toFinset_inj.mp hfin_eq
    exact hset_eq ▸ hS₁
  have hF1_bip : ∀ ⦃u v : Fin 3 × Fin 2⦄, (F 1).Adj u v → ¬ (u ∈ S₀ ↔ v ∈ S₀) := by
    intro u v hadj1 hiff
    have huv : u ≠ v := (F 1).ne_of_adj hadj1
    have hadj0 : (F 0).Adj u v := by
      by_cases hu : u ∈ S₀
      · exact hclique_mem S₀ hS₀ hu (hiff.mp hu) huv
      · exact hclique_mem S₀ᶜ hcompl_mem hu (mt hiff.mpr hu) huv
    have h01 : (0 : Fin 2) = 1 := hdecomp.adj_unique hadj0 hadj1
    exact absurd h01 (by decide)
  have hF1 : G.IsHFactor (⊤ : SimpleGraph (Fin 3)) (F 1) :=
    isCycleFactor_three_iff.mp (hfac 1)
  rcases isHFactor_iff.mp hF1 with ⟨_, P₁, hne₁, _, _, _, hiso₁⟩
  rcases hne₁ with ⟨T, hT⟩
  rcases hiso₁ T hT with ⟨ψ⟩
  let x₀ : Fin 3 × Fin 2 := (ψ.symm 0).val
  let x₁ : Fin 3 × Fin 2 := (ψ.symm 1).val
  let x₂ : Fin 3 × Fin 2 := (ψ.symm 2).val
  have h01 : (F 1).Adj x₀ x₁ :=
    ψ.symm.map_adj_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  have h12 : (F 1).Adj x₁ x₂ :=
    ψ.symm.map_adj_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  have h02 : (F 1).Adj x₀ x₂ :=
    ψ.symm.map_adj_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  have hb01 := hF1_bip h01
  have hb12 := hF1_bip h12
  have hb02 := hF1_bip h02
  tauto

/-- **Bipartite parity sharpness**: for every odd `m`, the complete bipartite graph
`completeEquipartiteGraph 2 x` admits no `m`-cycle factorization. -/
theorem not_hasCycleFactorization_bipartite_odd {x m : ℕ} (hm : Odd m) :
    ¬ (completeEquipartiteGraph 2 x).HasCycleFactorization m := by
  intro hcf
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hcf.three_le
  rcases hasHFactorization_iff.mp hcf.hasHFactorization with ⟨S, ⟨F, hFS⟩, _, _, hfac⟩
  rcases isHFactor_iff.mp (hfac F hFS) with ⟨hle, P, ⟨B, hBP⟩, _, _, _, hiso⟩
  rcases hiso B hBP with ⟨φ⟩
  let a : Fin (k + 3) → Fin 2 := fun w ↦ ((φ.symm w).val).1
  let g : Fin (k + 3) → Bool := fun w ↦ decide (a w = 0)
  have hstep : ∀ w : Fin (k + 3), g (w + 1) = !(g w) := by
    intro w
    have hadjC : (cycleGraph (k + 3)).Adj w (w + 1) := by
      rw [cycleGraph_adj]
      exact Or.inr (by simp)
    have hadjF : F.Adj (φ.symm w).val (φ.symm (w + 1)).val :=
      φ.symm.map_adj_iff.mpr hadjC
    have hadjG : a w ≠ a (w + 1) := by
      simpa [a, completeEquipartiteGraph_adj] using hle hadjF
    dsimp only [g]
    generalize h1 : a w = a₁
    generalize h2 : a (w + 1) = a₂
    rw [h1, h2] at hadjG
    fin_cases a₁ <;> fin_cases a₂
    · exact False.elim (hadjG rfl)
    · rfl
    · rfl
    · exact False.elim (hadjG rfl)
  let u : ℕ → Fin (k + 3) := fun n ↦ ⟨n % (k + 3), Nat.mod_lt n (by omega)⟩
  have hu_succ : ∀ n : ℕ, u (n + 1) = u n + 1 := by
    intro n
    ext
    simp [u, Fin.val_add, Nat.add_mod]
  have hind : ∀ n : ℕ, g (u n) = (if n % 2 = 0 then g 0 else !(g 0)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hu_succ, hstep, ih]
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        simp [hn, hn1]
      · have hn1 : (n + 1) % 2 = 0 := by omega
        simp [hn, hn1]
  have hmod : (k + 3) % 2 ≠ 0 := by
    rcases hm with ⟨q, hq⟩
    omega
  have hu_self : u (k + 3) = 0 := by
    ext
    simp [u]
  have hself := hind (k + 3)
  rw [hu_self, ite_eq_right_iff.mpr fun h0 ↦ False.elim (hmod h0)] at hself
  cases g 0 <;> simp at hself

/-- **Complete-graph order parity sharpness**: on any nonempty finite vertex type `V` of even
cardinality, `(⊤ : SimpleGraph V)` has odd vertex degree `Fintype.card V - 1` and therefore admits
no `m`-cycle factorization for any `m`. -/
theorem not_hasCycleFactorization_top_of_even_card {V : Type*} [Fintype V] [Nonempty V]
    {m : ℕ} (hcard : Even (Fintype.card V)) :
    ¬ (⊤ : SimpleGraph V).HasCycleFactorization m := by
  classical
  intro hcf
  obtain ⟨v⟩ := ‹Nonempty V›
  have heven : Even (((⊤ : SimpleGraph V).neighborSet v).ncard) :=
    hcf.even_ncard_neighborSet v
  have hdeg : ((⊤ : SimpleGraph V).neighborSet v).ncard + 1 = Fintype.card V := by
    rw [neighborSet_top, Set.ncard_eq_toFinset_card']
    have hcompl : ({v}ᶜ : Set V).toFinset = ({v} : Finset V)ᶜ := by
      ext u; simp
    rw [hcompl]
    have htot := Finset.card_add_card_compl ({v} : Finset V)
    rw [Finset.card_singleton] at htot
    omega
  rcases hcard with ⟨a, ha⟩
  rcases heven with ⟨b, hb⟩
  omega

private theorem hasCycleFactorization_completeEquipartiteGraph_three_one :
    (completeEquipartiteGraph 3 1).HasCycleFactorization 3 := by
  let iso : completeEquipartiteGraph 3 1 ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.prodUnique (Fin 3) (Fin 1)
      map_rel_iff' := by
        intro a b
        simp }
  exact iso.hasCycleFactorization_iff.mpr hasCycleFactorization_top_fin3

private theorem not_hasCycleFactorization_completeEquipartiteGraph_three_zero :
    ¬ (completeEquipartiteGraph 3 0).HasCycleFactorization 3 := by
  intro hcf
  rcases hasHFactorization_iff.mp hcf.hasHFactorization with ⟨S, ⟨F, hFS⟩, _, _, hfac⟩
  rcases isHFactor_iff.mp (hfac F hFS) with ⟨_, P, ⟨B, hBP⟩, _, _, _, hiso⟩
  rcases hiso B hBP with ⟨φ⟩
  exact Fin.elim0 ((φ.symm 0).val).2

private theorem not_hasCycleFactorization_completeEquipartiteGraph_one_three :
    ¬ (completeEquipartiteGraph 1 3).HasCycleFactorization 3 := by
  intro hcf
  rcases hasHFactorization_iff.mp hcf.hasHFactorization with ⟨S, ⟨F, hFS⟩, _, _, hfac⟩
  rcases isHFactor_iff.mp (hfac F hFS) with ⟨hle, P, ⟨B, hBP⟩, _, _, _, hiso⟩
  rcases hiso B hBP with ⟨φ⟩
  have hadjF : F.Adj (φ.symm 0).val (φ.symm 1).val :=
    φ.symm.map_adj_iff.mpr (by decide : (cycleGraph 3).Adj 0 1)
  have hadjG : ((φ.symm 0).val).1 ≠ ((φ.symm 1).val).1 := by
    simpa [completeEquipartiteGraph_adj] using hle hadjF
  exact hadjG (Subsingleton.elim _ _)

end BaseAndSharpness

/-! ### 2. Unified Complete Equipartite Oberwolfach Pillar and Corollaries -/

/-- **Complete Equipartite Uniform Oberwolfach Theorem** (combining B. Alspach,
P. J. Schellenberg, D. R. Stinson, and D. Wagner, *The Oberwolfach problem and factors of uniform
odd length cycles*, J. Combin. Theory Ser. A **52** (1989), no. 1, 20–43, Theorem 1,
DOI `10.1016/0097-3165(89)90059-9`, for `x = 1`, and J. Liu, *The equipartite Oberwolfach problem
with uniform tables*, J. Combin. Theory Ser. A **101** (2003), no. 1, 20–34, Theorem 1.2,
DOI `10.1016/s0097-3165(02)00011-0`, for `2 ≤ x`): for `3 ≤ m`, part size `1 ≤ x`, and part count
`2 ≤ y`, `completeEquipartiteGraph y x` ($y$ parts of size $x$) admits a uniform `m`-cycle
factorization if and only if `m ∣ x * y`, the vertex degree `x * (y - 1)` is even, `m` is even
whenever `y = 2`, and `(x, y, m)` is none of the four sporadic exceptions `(2, 3, 3)`, `(6, 3, 3)`,
`(2, 6, 3)`, or `(6, 2, 6)`. -/
megatheorem completeEquipartiteGraph_hasCycleFactorization_iff
    {x y m : ℕ} (hm : 3 ≤ m) (hx : 1 ≤ x) (hy : 2 ≤ y) :
    (completeEquipartiteGraph y x).HasCycleFactorization m ↔
      m ∣ x * y ∧ Even (x * (y - 1)) ∧ (y = 2 → Even m) ∧
        (x, y, m) ≠ (2, 3, 3) ∧ (x, y, m) ≠ (6, 3, 3) ∧
          (x, y, m) ≠ (2, 6, 3) ∧ (x, y, m) ≠ (6, 2, 6)

section Pillars

/-- **Alspach–Schellenberg–Stinson–Wagner odd-order uniform Oberwolfach theorem**
(B. Alspach, P. J. Schellenberg, D. R. Stinson, and D. Wagner, *The Oberwolfach problem and
factors of uniform odd length cycles*, Journal of Combinatorial Theory, Series A **52** (1989),
20–43, Theorem 1): for every odd cycle length `m ≥ 3` and odd component count `k`, every complete
graph on `m * k` vertices admits a uniform `m`-cycle factorization. -/
@[megatheorem_corollary]
theorem alspach_schellenberg_stinson_wagner_odd_cycleFactorization
    {V : Type*} [Fintype V] {m k : ℕ} (hm : 3 ≤ m) (hm_odd : Odd m) (hk_odd : Odd k)
    (hcard : Fintype.card V = m * k) :
    (⊤ : SimpleGraph V).HasCycleFactorization m := by
  have hk_pos : 1 ≤ k := by
    rcases hk_odd with ⟨q, rfl⟩
    omega
  have hy3 : 3 ≤ m * k := calc
    3 ≤ m := hm
    _ = m * 1 := (mul_one m).symm
    _ ≤ m * k := Nat.mul_le_mul_left m hk_pos
  have heven : Even (1 * (m * k - 1)) := by
    rcases hm_odd.mul hk_odd with ⟨q, hq⟩
    exact ⟨q, by omega⟩
  have hcf_eq : (completeEquipartiteGraph (m * k) 1).HasCycleFactorization m := by
    rw [PaperLib.SimpleGraph.completeEquipartiteGraph_hasCycleFactorization_iff hm
      (by decide : 1 ≤ 1) (by omega : 2 ≤ m * k)]
    refine ⟨⟨k, by rw [one_mul]⟩, heven, fun h2 ↦ ?_, by simp, by simp, by simp, by simp⟩
    omega
  let iso : completeEquipartiteGraph (m * k) 1 ≃g (⊤ : SimpleGraph V) :=
    { toEquiv :=
        (Equiv.prodUnique (Fin (m * k)) (Fin 1)).trans (Fintype.equivFinOfCardEq hcard).symm
      map_rel_iff' := by
        intro a b
        simp }
  exact hcf_eq.congr iso

/-- **Liu's complete equipartite uniform Oberwolfach theorem**
(J. Liu, *The equipartite Oberwolfach problem with uniform tables*, Journal of Combinatorial
Theory, Series A **101** (2003), 20–34, Theorem 1.2): for `m ≥ 3`, part size `x ≥ 2`, and part
count `y ≥ 2`, `completeEquipartiteGraph y x` ($y$ parts of size $x$) admits a uniform `m`-cycle
factorization if and only if `m ∣ x * y`, the vertex degree `x * (y - 1)` is even, `m` is even
whenever `y = 2`, and `(x, y, m)` is none of the four sporadic exceptions `(2, 3, 3)`, `(6, 3, 3)`,
`(2, 6, 3)`, or `(6, 2, 6)`. -/
@[megatheorem_corollary]
theorem liu_completeEquipartiteGraph_cycleFactorization_iff
    {x y m : ℕ} (hm : 3 ≤ m) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (completeEquipartiteGraph y x).HasCycleFactorization m ↔
      m ∣ x * y ∧ Even (x * (y - 1)) ∧ (y = 2 → Even m) ∧
        (x, y, m) ≠ (2, 3, 3) ∧ (x, y, m) ≠ (6, 3, 3) ∧
          (x, y, m) ≠ (2, 6, 3) ∧ (x, y, m) ≠ (6, 2, 6) :=
  PaperLib.SimpleGraph.completeEquipartiteGraph_hasCycleFactorization_iff hm (by omega) hy

/-- **Kirkman $K_3$-wreath decomposition**: for every odd integer `x ≥ 3`, peeling one spanning
triangle factor from a Kirkman triple system (`C_3`-factorization) of `K_{3x}` decomposes the
lexicographic blowup `(⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 3))` into
`(3 * x - 3) / 2` spanning `(⊤ : SimpleGraph (Fin 3))`-factors. -/
@[megatheorem_corollary]
theorem kirkman_lexProd_bot_three_decomposition {x : ℕ} (hx : 3 ≤ x) (hodd : Odd x) :
    ∃ F : Fin ((3 * x - 3) / 2) → SimpleGraph (Fin x × Fin 3),
      ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 3))).IsEdgeDecomposition F ∧
        ∀ i, ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 3))).IsHFactor
          (⊤ : SimpleGraph (Fin 3)) (F i) := by
  have hcf : (⊤ : SimpleGraph (Fin (x * 3))).HasCycleFactorization 3 :=
    alspach_schellenberg_stinson_wagner_odd_cycleFactorization
      (by decide : 3 ≤ 3) (by decide : Odd 3) hodd (by rw [Fintype.card_fin, mul_comm])
  have : Nonempty (Fin (x * 3)) := Fin.pos_iff_nonempty.mp (by omega)
  have hdeg : ∀ v : Fin (x * 3),
      ((⊤ : SimpleGraph (Fin (x * 3))).neighborSet v).ncard =
        2 * ((3 * x - 3) / 2 + 1) := by
    intro v
    rw [neighborSet_top, Set.ncard_eq_toFinset_card']
    have hcompl : ({v}ᶜ : Set (Fin (x * 3))).toFinset = ({v} : Finset (Fin (x * 3)))ᶜ := by
      ext u; simp
    rw [hcompl]
    have htot := Finset.card_add_card_compl ({v} : Finset (Fin (x * 3)))
    rw [Finset.card_singleton] at htot
    have hcard : Fintype.card (Fin (x * 3)) = x * 3 := Fintype.card_fin _
    rcases hodd with ⟨q, hq⟩
    omega
  obtain ⟨_, F, hdecomp, hfac⟩ := hcf.exists_of_ncard_neighborSet hdeg
  exact peel_top_factor_lexProd_bot (by decide : 1 ≤ 3) hdecomp
    (fun i ↦ isCycleFactor_three_iff.mp (hfac i))

/-- For every odd integer `x ≥ 3`, `(⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 3))`
admits a uniform `3`-cycle factorization. -/
@[megatheorem_corollary]
theorem kirkman_lexProd_bot_three_hasCycleFactorization {x : ℕ} (hx : 3 ≤ x) (hodd : Odd x) :
    ((⊤ : SimpleGraph (Fin x)).lexProd (⊥ : SimpleGraph (Fin 3))).HasCycleFactorization 3 := by
  obtain ⟨F, hdecomp, hfac⟩ := kirkman_lexProd_bot_three_decomposition hx hodd
  exact HasCycleFactorization.of_isEdgeDecomposition (by omega : 0 < (3 * x - 3) / 2)
    hdecomp (fun i ↦ isCycleFactor_three_iff.mpr (hfac i))

end Pillars

end PaperLib.SimpleGraph

end

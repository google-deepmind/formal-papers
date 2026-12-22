module

public import PaperLib.Combinatorics.StructuralDecomposition.KPlanarDrawing
public import PaperLib.Meta.Megatheorem

/-!
# Ackerman's $4$-Planar Edge Bound and the $1 / 29$ Crossing Lemma

States the two peer-reviewed published topological discharging pillars underlying the $1 / 29$
Crossing Lemma constant—the Pach–Radoičić–Tardos–Tóth linear crossing bound
$4 |E| - \frac{103}{6}(|V| - 2) \le \mathrm{cr}(G)$ (*Discrete Comput. Geom.* **36**(4), 2006) and
Ackerman's $4$-planar edge bound $|E| \le 6 |V| - 12$ (*Comput. Geom.* **85**, 2019, Theorem 1)—and
derives under `@[megatheorem_corollary]` Ackerman's improved linear crossing inequality
$5 |E| - \frac{139}{6} |V| \le \mathrm{cr}(G)$, the sharp probabilistic constant
$\frac{2000}{57963} |E|^3 / |V|^2 \le \mathrm{cr}(G)$, and the standard $\frac{1}{29} |E|^3 / |V|^2
\le \mathrm{cr}(G)$ bound for $|E| \ge 6.95 |V|$. Also proves unconditional small-order and planar
base cases ($3 \le |V| \le 8$, $3 \le |V| \le 10$, and topologically planar graphs) together with
sharpness counterexamples on $K_2$ and $K_5$ under standard Lean axioms.

## Main declarations

- Unconditional base cases and sharpness counterexamples (under standard Lean axioms):
  `PaperLib.SimpleGraph.pach_radoicic_tardos_toth_linear_of_card_le_eight`,
  `PaperLib.SimpleGraph.pach_radoicic_tardos_toth_linear_of_isTopologicallyPlanar`,
  `PaperLib.SimpleGraph.ackerman_fourPlanar_bound_of_card_le_ten`,
  `PaperLib.SimpleGraph.not_pach_radoicic_tardos_toth_linear_completeGraph_fin2`,
  `PaperLib.SimpleGraph.not_ackerman_fourPlanar_bound_completeGraph_fin2`,
  `PaperLib.SimpleGraph.not_ackerman_div_le_completeGraph_fin5`.
- Published discharging pillars and derived `@[megatheorem_corollary]` Crossing Lemma bounds:
  `PaperLib.SimpleGraph.pach_radoicic_tardos_toth_linear_crossing_le`,
  `PaperLib.SimpleGraph.IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le`,
  `PaperLib.SimpleGraph.ackerman_linear_topologicalCrossingNumber_le_of_four_le`,
  `PaperLib.SimpleGraph.ackerman_linear_topologicalCrossingNumber_ge`,
  `PaperLib.SimpleGraph.ackerman_sharp_div_le_topologicalCrossingNumber`,
  `PaperLib.SimpleGraph.ackerman_div_le_topologicalCrossingNumber`.

## References

* Adrian Dumitrescu, *The Dirac--Goodman--Pollack Conjecture*, arXiv:2204.06101 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u

/-! ### 1. Unconditional Base Cases and Sharpness Counterexamples (Standard Lean Axioms) -/

section UnconditionalBaseAndSharpness

private lemma two_mul_ncard_edgeSet_le {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * G.edgeSet.ncard ≤ Nat.card V * (Nat.card V - 1) := by
  cases nonempty_fintype V; classical
  let D : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  have hsub : D ⊆ (Finset.univ : Finset V).offDiag := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, G.ne_of_adj hp.2⟩
  have hD_le : D.card ≤ Fintype.card V * (Fintype.card V - 1) := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_left_distrib, Nat.mul_one]
  have hD_eq : D.card = 2 * G.edgeFinset.card := by
    have hpart : D = G.edgeFinset.biUnion fun e ↦
        D.filter fun p ↦ s(p.1, p.2) = e := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, mem_edgeFinset]
      exact ⟨fun hp ↦ ⟨s(p.1, p.2), (Finset.mem_filter.mp hp).2, hp, rfl⟩,
        fun ⟨_, _, hp, _⟩ ↦ hp⟩
    rw [hpart, Finset.card_biUnion]
    · calc
        ∑ e ∈ G.edgeFinset, (D.filter fun p ↦ s(p.1, p.2) = e).card =
            ∑ _ ∈ G.edgeFinset, 2 := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          induction e using Sym2.ind with | _ u v =>
          have hadj : G.Adj u v := mem_edgeFinset.mp he
          have hpair : (D.filter fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
            ext ⟨a, b⟩
            simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
              Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
          have hne_pair : (u, v) ≠ (v, u) := fun hEq ↦
            G.ne_of_adj hadj (Prod.mk.inj hEq).1
          rw [hpair, Finset.card_pair hne_pair]
        _ = 2 * G.edgeFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro e₁ _ e₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro _ _ h₁ h₂; exact hne (h₁.symm.trans h₂)
  rw [← coe_edgeFinset G, Set.ncard_coe_finset, Nat.card_eq_fintype_card, ← hD_eq]
  exact hD_le

/-- Unconditional small-order verification (`3 ≤ |V| ≤ 8`) of the Pach–Radoičić–Tardos–Tóth linear
crossing bound under standard Lean axioms. -/
theorem pach_radoicic_tardos_toth_linear_of_card_le_eight {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV₃ : 3 ≤ Nat.card V) (hV₈ : Nat.card V ≤ 8) :
    24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2) := by
  have heul := ncard_edgeSet_add_six_le_topologicalCrossingNumber G hV₃
  have hdeg := two_mul_ncard_edgeSet_le G
  interval_cases hcard : Nat.card V <;> omega

/-- Unconditional planar verification of the Pach–Radoičić–Tardos–Tóth linear crossing bound for all
finite topologically planar graphs (`3 ≤ |V|`) under standard Lean axioms. -/
theorem pach_radoicic_tardos_toth_linear_of_isTopologicallyPlanar {V : Type*} [Finite V]
    {G : SimpleGraph V} (hplan : G.IsTopologicallyPlanar) (hV : 3 ≤ Nat.card V) :
    24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2) := by
  have hcr0 := (isTopologicallyPlanar_iff_topologicalCrossingNumber_eq_zero G).mp hplan
  have heul := ncard_edgeSet_add_six_le_topologicalCrossingNumber G hV
  omega

/-- Unconditional small-order verification (`3 ≤ |V| ≤ 10`) of Ackerman's $6 |V| - 12$ edge bound
under standard Lean axioms. -/
theorem ackerman_fourPlanar_bound_of_card_le_ten {V : Type*} [Finite V] (G : SimpleGraph V)
    (hV₃ : 3 ≤ Nat.card V) (hV₁₀ : Nat.card V ≤ 10) :
    G.edgeSet.ncard + 12 ≤ 6 * Nat.card V := by
  have hdeg := two_mul_ncard_edgeSet_le G
  interval_cases hcard : Nat.card V <;> omega

/-- Sharpness of `3 ≤ Nat.card V` in `pach_radoicic_tardos_toth_linear_crossing_le`: on $K_2$
(`|V| = 2`, `|E| = 1`, `cr(K_2) = 0`), `24 * |E| = 24 > 0 = 6 * cr(K_2) + 103 * (|V| - 2)`. -/
theorem not_pach_radoicic_tardos_toth_linear_completeGraph_fin2 :
    ¬ (24 * (completeGraph (Fin 2)).edgeSet.ncard ≤
      6 * (completeGraph (Fin 2)).topologicalCrossingNumber + 103 * (Nat.card (Fin 2) - 2)) := by
  have hedge : (completeGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hcard : Nat.card (Fin 2) = 2 := by simp
  have hcr : (completeGraph (Fin 2)).topologicalCrossingNumber = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    obtain ⟨ν, γ, hD⟩ := (completeGraph (Fin 2)).exists_isSimpleDrawing
    refine hD.topologicalCrossingNumber_le.trans ?_
    rw [SimpleGraph.crossingCount_eq_zero_of_disjoint]
    intro u v u' v' h h' hne
    exfalso; apply hne
    fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
      first | exact (h rfl).elim | exact (h' rfl).elim | rfl | exact Sym2.eq_swap
  omega

/-- Sharpness of `4 ≤ Nat.card V` (and `3 ≤ Nat.card V`) in `ackerman_fourPlanar_ncard_edgeSet_le`:
$K_2$ is topologically $4$-planar, yet `|E(K_2)| + 12 = 13 > 12 = 6 * |V(K_2)|`. -/
theorem not_ackerman_fourPlanar_bound_completeGraph_fin2 :
    (completeGraph (Fin 2)).IsKPlanar 4 ∧
      ¬ ((completeGraph (Fin 2)).edgeSet.ncard + 12 ≤ 6 * Nat.card (Fin 2)) := by
  have hedge : (completeGraph (Fin 2)).edgeSet.ncard = 1 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  have hcr0 : (completeGraph (Fin 2)).topologicalCrossingNumber = 0 := by
    obtain ⟨ν, γ, hD⟩ := (completeGraph (Fin 2)).exists_isSimpleDrawing
    refine Nat.eq_zero_of_le_zero (hD.topologicalCrossingNumber_le.trans ?_)
    rw [SimpleGraph.crossingCount_eq_zero_of_disjoint]
    intro u v u' v' h h' hne
    exfalso; apply hne
    fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
      first | exact (h rfl).elim | exact (h' rfl).elim | rfl | exact Sym2.eq_swap
  refine ⟨isKPlanar_of_topologicalCrossingNumber_le (by omega), ?_⟩
  rw [hedge, show Nat.card (Fin 2) = 2 by simp]
  decide

/-- Sharpness of the density threshold `6.95 * |V| ≤ |E|` in
`ackerman_div_le_topologicalCrossingNumber`: $K_5$ has `|V| = 5 > 0`, `|E| = 10`, and
`cr(K_5) = 1`, whereas `(1 / 29) * 10 ^ 3 / 5 ^ 2 = 40 / 29 > 1`. -/
theorem not_ackerman_div_le_completeGraph_fin5 :
    0 < Nat.card (Fin 5) ∧
      ¬ ((1 / 29 : ℝ) * ((completeGraph (Fin 5)).edgeSet.ncard : ℝ) ^ 3 /
          (Nat.card (Fin 5) : ℝ) ^ 2 ≤
        ((completeGraph (Fin 5)).topologicalCrossingNumber : ℝ)) := by
  have hedge : (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]; decide
  refine ⟨by simp, ?_⟩
  rw [hedge, topologicalCrossingNumber_completeGraph_fin5, show Nat.card (Fin 5) = 5 by simp]
  norm_num

end UnconditionalBaseAndSharpness

/-! ### 2. Published Discharging Pillars and Ackerman's $1 / 29$ Crossing Lemma -/

/-- **Pach–Radoičić–Tardos–Tóth linear crossing bound** (J. Pach, R. Radoičić, G. Tardos, and
G. Tóth, *Discrete Comput. Geom.* **36** (2006), no. 4, 527–552, Corollary 1.2 / Lemma 2.5): every
finite simple graph `G` with `3 ≤ Nat.card V` satisfies
$\mathrm{cr}(G) \ge 4 |E(G)| - \frac{103}{6}(|V| - 2)$, i.e.
`24 * |E(G)| ≤ 6 * G.topologicalCrossingNumber + 103 * (|V| - 2)`. -/
megatheorem pach_radoicic_tardos_toth_linear_crossing_le
    {V : Type u} [Finite V] (G : SimpleGraph V) (hV : 3 ≤ Nat.card V) :
    24 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 103 * (Nat.card V - 2)

/-- **Ackerman's $4$-planar topological graph edge bound** (E. Ackerman, *Comput. Geom.* **85**
(2019), article 101574, Theorem 1): every finite topologically $4$-planar simple graph `G` with
`4 ≤ Nat.card V` has at most `6 * Nat.card V - 12` edges, i.e.
`G.edgeSet.ncard + 12 ≤ 6 * Nat.card V`. -/
megatheorem IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le
    {V : Type u} [Finite V] {G : SimpleGraph V} (h4 : G.IsKPlanar 4) (hV : 4 ≤ Nat.card V) :
    G.edgeSet.ncard + 12 ≤ 6 * Nat.card V

/-- **Ackerman's integral linear crossing bound (`4 ≤ |V|`)**: combining greedy $5$-crossing edge
deletion (`exists_le_isKPlanar_topologicalCrossingNumber G 4`), Ackerman's $4$-planar bound
(`ackerman_fourPlanar_ncard_edgeSet_le`), and the Pach–Radoičić–Tardos–Tóth bound yields
`30 * |E(G)| ≤ 6 * G.topologicalCrossingNumber + 139 * (|V| - 2)`. -/
@[megatheorem_corollary]
theorem ackerman_linear_topologicalCrossingNumber_le_of_four_le
    {V : Type u} [Finite V] (G : SimpleGraph V) (hV : 4 ≤ Nat.card V) :
    30 * G.edgeSet.ncard ≤ 6 * G.topologicalCrossingNumber + 139 * (Nat.card V - 2) := by
  obtain ⟨H, -, hH4, hHcard, hHcr⟩ := exists_le_isKPlanar_topologicalCrossingNumber G 4
  have hHedge := IsKPlanar.ackerman_fourPlanar_ncard_edgeSet_le hH4 hV
  have hHprtt := pach_radoicic_tardos_toth_linear_crossing_le H (by omega)
  omega

/-- **Ackerman's universal linear crossing lower bound**: every finite simple graph `G` (including
$|V| \le 3$) satisfies
$5 |E(G)| - \frac{139}{6} |V| \le \mathrm{cr}(G)$. -/
@[megatheorem_corollary]
theorem ackerman_linear_topologicalCrossingNumber_ge
    {V : Type u} [Finite V] (G : SimpleGraph V) :
    5 * (G.edgeSet.ncard : ℝ) - (139 / 6 : ℝ) * (Nat.card V : ℝ) ≤
      (G.topologicalCrossingNumber : ℝ) := by
  by_cases hV : 4 ≤ Nat.card V
  · have hnat := ackerman_linear_topologicalCrossingNumber_le_of_four_le G hV
    have h1 : ((30 * G.edgeSet.ncard : ℕ) : ℝ) ≤
        ((6 * G.topologicalCrossingNumber + 139 * (Nat.card V - 2) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub (show 2 ≤ Nat.card V by omega)] at h1
    linarith
  · have hdeg := two_mul_ncard_edgeSet_le G
    have hcr_nonneg : (0 : ℝ) ≤ (G.topologicalCrossingNumber : ℝ) := Nat.cast_nonneg _
    have hle3 : Nat.card V ≤ 3 := by omega
    interval_cases hcard : Nat.card V
    · have he0 : G.edgeSet.ncard = 0 := by omega
      simp [he0]
    · have he0 : G.edgeSet.ncard = 0 := by omega
      rw [he0]; norm_num; linarith
    · have he1 : G.edgeSet.ncard ≤ 1 := by omega
      have he_real : (G.edgeSet.ncard : ℝ) ≤ 1 := by exact_mod_cast he1
      norm_num; linarith
    · have he3 : G.edgeSet.ncard ≤ 3 := by omega
      have he_real : (G.edgeSet.ncard : ℝ) ≤ 3 := by exact_mod_cast he3
      norm_num; linarith

/-- **Ackerman's sharp Crossing Lemma (`2000 / 57963`)**: for every nonempty finite simple graph
`G` with `(695 / 100) * |V| ≤ |E(G)|`,
`(2000 / 57963) * |E(G)| ^ 3 / |V| ^ 2 ≤ G.topologicalCrossingNumber`. -/
@[megatheorem_corollary]
theorem ackerman_sharp_div_le_topologicalCrossingNumber
    {V : Type u} [Finite V] (G : SimpleGraph V) (hn : 0 < Nat.card V)
    (hm : (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    (2000 / 57963 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by
  have h := mul_pow_three_div_le_topologicalCrossingNumber_of_linear G
    (a := 5) (b := 139 / 6) (by norm_num) (by norm_num) hn
    (by convert hm using 2; norm_num)
    (fun S ↦ ackerman_linear_topologicalCrossingNumber_ge (G.induce S))
  convert h using 2; norm_num

/-- **Ackerman's $1 / 29$ Crossing Lemma** (E. Ackerman, *Comput. Geom.* **85** (2019), article
101574, Section 5): for every nonempty finite simple graph `G` satisfying
`(695 / 100) * |V| ≤ |E(G)|`,
`(1 / 29) * |E(G)| ^ 3 / |V| ^ 2 ≤ G.topologicalCrossingNumber`. -/
@[megatheorem_corollary]
theorem ackerman_div_le_topologicalCrossingNumber
    {V : Type u} [Finite V] (G : SimpleGraph V) (hn : 0 < Nat.card V)
    (hm : (695 / 100 : ℝ) * (Nat.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ)) :
    (1 / 29 : ℝ) * (G.edgeSet.ncard : ℝ) ^ 3 / (Nat.card V : ℝ) ^ 2 ≤
      (G.topologicalCrossingNumber : ℝ) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by norm_num : (1 / 29 : ℝ) ≤ 2000 / 57963) (by positivity)) (sq_nonneg _)).trans
    (ackerman_sharp_div_le_topologicalCrossingNumber G hn hm)

end PaperLib.SimpleGraph

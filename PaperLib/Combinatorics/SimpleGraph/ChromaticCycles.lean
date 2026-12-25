/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Chromatic Polynomials of Paths and Cycles, and Colorability Thresholds

This module characterizes `q`-colorability and the chromatic number of a finite simple graph `G`
via non-negative integer evaluations of `PaperLib.Combinatorics.chromaticPolynomial`, and
establishes closed
forms for the chromatic polynomials of finite path graphs `pathGraph n` and cycle graphs
`cycleGraph n` (`n ≥ 3`). All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- **Colorability and chromatic-number thresholds**:
  `PaperLib.SimpleGraph.eval_chromaticPolynomial_nonneg`,
  `PaperLib.SimpleGraph.colorable_iff_eval_chromaticPolynomial_pos`,
  `PaperLib.SimpleGraph.not_colorable_iff_eval_chromaticPolynomial_eq_zero`,
  `PaperLib.SimpleGraph.chromaticNumber_le_iff_eval_chromaticPolynomial_pos`,
  `PaperLib.SimpleGraph.lt_chromaticNumber_iff_eval_chromaticPolynomial_eq_zero`.
- **Paths, cycles, and small-cycle evaluations**:
  `PaperLib.SimpleGraph.chromaticPolynomial_pathGraph`,
  `PaperLib.SimpleGraph.chromaticPolynomial_pathGraph_zero`,
  `PaperLib.SimpleGraph.chromaticPolynomial_cycleGraph`,
  `PaperLib.SimpleGraph.chromaticPolynomial_cycleGraph_three`,
  `PaperLib.SimpleGraph.eval_two_chromaticPolynomial_cycleGraph_four`,
  `PaperLib.SimpleGraph.colorable_two_cycleGraph_four`,
  `PaperLib.SimpleGraph.eval_two_chromaticPolynomial_cycleGraph_five`,
  `PaperLib.SimpleGraph.cycleGraph_five_not_colorable_two`.

## References

- G. D. Birkhoff, *A Determinant Formula for the Number of Ways of Coloring a Map*, Annals of
  Mathematics 14 (1912), 42–46, doi:10.2307/1967597.
- H. Whitney, *The Coloring of Graphs*, Annals of Mathematics 33 (1932), 688–718,
  doi:10.2307/1968214.
- R. C. Read, *An introduction to chromatic polynomials*, Journal of Combinatorial Theory 4
  (1968), 52–71, doi:10.1016/S0021-9800(68)80087-0.
- F. M. Dong, K. M. Koh, and K. L. Teo, *Chromatic Polynomials and Chromaticity of Graphs*,
  World Scientific, Hackensack, NJ, 2005, doi:10.1142/5814.
- B. Bollobás, *Modern Graph Theory*, Springer, New York, 1998, doi:10.1007/978-1-4612-0619-4.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, London, 2007,
  doi:10.1007/978-1-84628-970-5.
* Rogelio N. Lopez-Bonilla, Julian Allagan, Shawn M. Langley, Angel J. Clinton, *Golden Ratio
  Growth and Phase Transitions in Chromatic Counts of Circular Chord Graphs*, arXiv:2509.05845
  (2025) (source licensed under CC BY 4.0).

## Tags

simple graph, chromatic polynomial, path graph, cycle graph, chromatic number, colorability
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Polynomial

section ColorabilityThresholds

variable {V : Type*}

private lemma finite_coloring' [Finite V] (G : SimpleGraph V) (α : Type*) [Finite α] :
    Finite (G.Coloring α) :=
  Finite.of_injective _ RelHom.coe_fn_injective

/-- Evaluating `G.chromaticPolynomial` at any non-negative integer `q : ℕ` yields a non-negative
integer. -/
theorem eval_chromaticPolynomial_nonneg [Finite V] (G : SimpleGraph V) (q : ℕ) :
    0 ≤ (PaperLib.Combinatorics.chromaticPolynomial G).eval (q : ℤ) := by
  rw [eval_chromaticPolynomial_natCast_eq_natCard]
  exact Nat.cast_nonneg _

/-- A finite simple graph `G` is `q`-colorable if and only if its chromatic polynomial is strictly
positive at `q`. -/
theorem colorable_iff_eval_chromaticPolynomial_pos [Finite V] {G : SimpleGraph V} {q : ℕ} :
    G.Colorable q ↔ 0 < (PaperLib.Combinatorics.chromaticPolynomial G).eval (q : ℤ) := by
  have : Finite (G.Coloring (Fin q)) := finite_coloring' G (Fin q)
  rw [eval_chromaticPolynomial_natCast_eq_natCard, Nat.cast_pos, Nat.card_pos_iff]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

/-- A finite simple graph `G` is not `q`-colorable if and only if its chromatic polynomial vanishes
at `q`. -/
theorem not_colorable_iff_eval_chromaticPolynomial_eq_zero [Finite V] {G : SimpleGraph V} {q : ℕ} :
    ¬ G.Colorable q ↔ (PaperLib.Combinatorics.chromaticPolynomial G).eval (q : ℤ) = 0 := by
  rw [colorable_iff_eval_chromaticPolynomial_pos]
  have hnn := eval_chromaticPolynomial_nonneg G q
  omega

/-- For a finite simple graph `G`, `G.chromaticNumber ≤ q` if and only if
`0 < G.chromaticPolynomial.eval (q : ℤ)`. -/
theorem chromaticNumber_le_iff_eval_chromaticPolynomial_pos [Finite V] {G : SimpleGraph V}
    {q : ℕ} :
    G.chromaticNumber ≤ q ↔ 0 < (PaperLib.Combinatorics.chromaticPolynomial G).eval (q : ℤ) := by
  rw [chromaticNumber_le_iff_colorable, colorable_iff_eval_chromaticPolynomial_pos]

/-- For a finite simple graph `G`, `(q : ℕ∞) < G.chromaticNumber` if and only if
`G.chromaticPolynomial.eval (q : ℤ) = 0`. -/
theorem lt_chromaticNumber_iff_eval_chromaticPolynomial_eq_zero [Finite V] {G : SimpleGraph V}
    {q : ℕ} :
    (q : ℕ∞) < G.chromaticNumber ↔ (PaperLib.Combinatorics.chromaticPolynomial G).eval (q : ℤ) = 0
      := by
  rw [← not_le, chromaticNumber_le_iff_colorable,
    not_colorable_iff_eval_chromaticPolynomial_eq_zero]

end ColorabilityThresholds

section PathsAndCycles

/-- The chromatic polynomial of the path graph on `n ≥ 1` vertices is `X * (X - 1) ^ (n - 1)`. -/
theorem chromaticPolynomial_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (PaperLib.Combinatorics.chromaticPolynomial (pathGraph n)) = X * (X - 1) ^ (n - 1) := by
  have htree : (pathGraph n).IsTree := isTree_pathGraph.mpr (Nat.ne_of_gt hn)
  simpa
    [Fintype.card_fin] using (PaperLib.Combinatorics.ChromaticPolynomial.chromaticPolynomial_eq
    htree)

/-- The chromatic polynomial of the empty path graph `pathGraph 0` is `1`. -/
@[simp]
theorem chromaticPolynomial_pathGraph_zero : (PaperLib.Combinatorics.chromaticPolynomial
  (pathGraph 0)) = 1 := by
  have hbot : pathGraph 0 = ⊥ := Subsingleton.elim _ _
  rw [hbot, Combinatorics.chromaticPolynomial_bot, Fintype.card_fin, pow_zero]

private def PathEndDiffColoring (m q : ℕ) : Type :=
  {c : (pathGraph (m + 1)).Coloring (Fin q) // c 0 ≠ c (Fin.last m)}

private noncomputable def restrictPathColoring {m q : ℕ}
    (c : (pathGraph (m + 2)).Coloring (Fin q)) : (pathGraph (m + 1)).Coloring (Fin q) :=
  Coloring.mk (fun i ↦ c i.castSucc) fun {i j} hij ↦
    c.valid (by rw [pathGraph_adj] at hij ⊢; simpa [Fin.val_castSucc] using hij)

private noncomputable def extendPathColoring {m q : ℕ} (d : (pathGraph (m + 1)).Coloring (Fin q))
    (x : {x : Fin q // x ≠ d (Fin.last m)}) : (pathGraph (m + 2)).Coloring (Fin q) :=
  Coloring.mk (Fin.lastCases x.val (⇑d)) fun {a b} hab ↦ by
    cases a using Fin.lastCases with
    | last =>
      cases b using Fin.lastCases with
      | last => exact False.elim (hab.ne rfl)
      | cast j =>
        rw [pathGraph_adj] at hab
        have hj : j = Fin.last m := Fin.ext (by
          simp only [Fin.val_last, Fin.val_castSucc] at hab
          have := Fin.val_last m
          omega)
        subst hj; simpa using x.property
    | cast i =>
      cases b using Fin.lastCases with
      | last =>
        rw [pathGraph_adj] at hab
        have hi : i = Fin.last m := Fin.ext (by
          simp only [Fin.val_last, Fin.val_castSucc] at hab
          have := Fin.val_last m
          omega)
        subst hi; simpa using x.property.symm
      | cast j =>
        simpa using d.valid (by rw [pathGraph_adj] at hab ⊢; simpa [Fin.val_castSucc] using hab)

private lemma extendPathColoring_last {m q : ℕ} (d : (pathGraph (m + 1)).Coloring (Fin q))
    (x : {x : Fin q // x ≠ d (Fin.last m)}) :
    extendPathColoring d x (Fin.last (m + 1)) = x.val := by
  change Fin.lastCases x.val (⇑d) (Fin.last (m + 1)) = x.val
  exact Fin.lastCases_last

private lemma extendPathColoring_castSucc {m q : ℕ} (d : (pathGraph (m + 1)).Coloring (Fin q))
    (x : {x : Fin q // x ≠ d (Fin.last m)}) (i : Fin (m + 1)) :
    extendPathColoring d x i.castSucc = d i := by
  change Fin.lastCases x.val (⇑d) i.castSucc = d i
  exact Fin.lastCases_castSucc i

private noncomputable def pathColoringExtendEquiv (m q : ℕ) :
    (pathGraph (m + 2)).Coloring (Fin q) ≃
      Σ d : (pathGraph (m + 1)).Coloring (Fin q), {x : Fin q // x ≠ d (Fin.last m)} where
  toFun c :=
    ⟨restrictPathColoring c, ⟨c (Fin.last (m + 1)), fun hEq ↦ c.valid (by
      rw [pathGraph_adj]; left; simp [Fin.val_castSucc, Fin.val_last]) hEq.symm⟩⟩
  invFun p := extendPathColoring p.1 p.2
  left_inv c := RelHom.ext fun a ↦ by
    cases a using Fin.lastCases with
    | last => exact extendPathColoring_last _ _
    | cast i => exact extendPathColoring_castSucc _ _ i
  right_inv := fun ⟨d, x⟩ ↦ by
    have hd_eq : restrictPathColoring (extendPathColoring d x) = d :=
      RelHom.ext fun i ↦ extendPathColoring_castSucc d x i
    refine Sigma.ext hd_eq ?_
    dsimp only
    exact (Subtype.heq_iff_coe_eq (fun y ↦ by rw [hd_eq])).mpr (extendPathColoring_last d x)

private noncomputable def pathColoringSplitEquiv (m q : ℕ) :
    (pathGraph (m + 2)).Coloring (Fin q) ≃
      PathEndDiffColoring (m + 1) q ⊕ PathEndDiffColoring m q where
  toFun c := by
    classical
    exact if h0 : c 0 = c (Fin.last (m + 1)) then
      Sum.inr ⟨restrictPathColoring c, fun hEq ↦
        c.valid (by rw [pathGraph_adj]; left; simp [Fin.val_castSucc, Fin.val_last])
          (hEq.symm.trans h0)⟩
    else Sum.inl ⟨c, h0⟩
  invFun
    | Sum.inl c => c.val
    | Sum.inr d => extendPathColoring d.val ⟨d.val 0, d.property⟩
  left_inv c := by
    classical
    dsimp only
    split_ifs with h0
    · refine RelHom.ext fun a ↦ ?_
      cases a using Fin.lastCases with
      | last => rw [extendPathColoring_last]; exact h0
      | cast i => exact extendPathColoring_castSucc _ _ i
    · rfl
  right_inv := by
    classical
    rintro (⟨c, hc⟩ | ⟨d, hd⟩) <;> dsimp only <;> split_ifs with h0
    · exact False.elim (hc h0)
    · rfl
    · congr 1
      exact Subtype.ext <| RelHom.ext fun i ↦ extendPathColoring_castSucc d ⟨d 0, hd⟩ i
    · exfalso
      apply h0
      have h0_cast : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      rw [h0_cast, extendPathColoring_castSucc, extendPathColoring_last]

private lemma card_pathEndDiffColoring_add (m q : ℕ) :
    Nat.card (PathEndDiffColoring (m + 1) q) + Nat.card (PathEndDiffColoring m q) =
      (q - 1) * Nat.card ((pathGraph (m + 1)).Coloring (Fin q)) := by
  classical
  have : Finite (PathEndDiffColoring (m + 1) q) := by unfold PathEndDiffColoring; infer_instance
  have : Finite (PathEndDiffColoring m q) := by unfold PathEndDiffColoring; infer_instance
  have : Finite ((pathGraph (m + 1)).Coloring (Fin q)) :=
    finite_coloring' (pathGraph (m + 1)) (Fin q)
  have : Fintype ((pathGraph (m + 1)).Coloring (Fin q)) := Fintype.ofFinite _
  rw [← Nat.card_sum, ← Nat.card_congr (pathColoringSplitEquiv m q),
    Nat.card_congr (pathColoringExtendEquiv m q), Nat.card_sigma]
  have hfib : ∀ d : (pathGraph (m + 1)).Coloring (Fin q),
      Nat.card {x : Fin q // x ≠ d (Fin.last m)} = q - 1 := fun d ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq (d (Fin.last m)), Fintype.card_fin]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    mul_comm]

private lemma card_pathEndDiffColoring_cast :
    ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ,
      (Nat.card (PathEndDiffColoring m q) : ℤ) =
        ((q : ℤ) - 1) ^ (m + 1) + (-1) ^ (m + 1) * ((q : ℤ) - 1)
  | 0, hm, _ => absurd hm (by decide)
  | 1, _, q => by
    have h1 : PathEndDiffColoring 1 q ≃ (pathGraph 2).Coloring (Fin q) :=
      { toFun := fun c ↦ c.val
        invFun := fun c ↦ ⟨c, c.valid (by decide)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr h1, ← eval_chromaticPolynomial_natCast_eq_natCard,
      chromaticPolynomial_pathGraph (by decide)]
    simp only [eval_mul, eval_X, eval_pow, eval_sub, eval_one]
    ring
  | m + 2, _, q => by
    have hrec := congrArg (Nat.cast (R := ℤ)) (card_pathEndDiffColoring_add (m + 1) q)
    rw [Nat.cast_add, card_pathEndDiffColoring_cast (m + 1) (by omega) q,
      Nat.cast_mul, ← eval_chromaticPolynomial_natCast_eq_natCard,
      chromaticPolynomial_pathGraph (by omega)] at hrec
    simp only [eval_mul, eval_X, eval_pow, eval_sub, eval_one] at hrec
    have hsub_q : ((q - 1 : ℕ) : ℤ) * ((q : ℤ) * ((q : ℤ) - 1) ^ (m + 1)) =
        ((q : ℤ) - 1) * ((q : ℤ) * ((q : ℤ) - 1) ^ (m + 1)) := by
      rcases eq_or_ne q 0 with rfl | hq
      · simp
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hq), Nat.cast_one]
    rw [show m + 2 - 1 = m + 1 from rfl, hsub_q] at hrec
    have halg : ((q : ℤ) - 1) * ((q : ℤ) * ((q : ℤ) - 1) ^ (m + 1)) -
        (((q : ℤ) - 1) ^ (m + 2) + (-1) ^ (m + 2) * ((q : ℤ) - 1)) =
        ((q : ℤ) - 1) ^ (m + 3) + (-1) ^ (m + 3) * ((q : ℤ) - 1) := by
      simp only [pow_succ]; ring
    linarith

private lemma cycleGraph_adj_zero_last (m : ℕ) :
    (cycleGraph (m + 3)).Adj 0 (Fin.last (m + 2)) := by
  rw [cycleGraph_adj']; left
  rw [Fin.coe_sub_iff_lt.mpr (Fin.pos_iff_ne_zero.mpr Fin.last_pos.ne')]
  simp [Fin.val_last]

private lemma cycleGraph_adj_iff_pathGraph_or_ends (m : ℕ) {x y : Fin (m + 3)} :
    (cycleGraph (m + 3)).Adj x y ↔
      (pathGraph (m + 3)).Adj x y ∨
        (x = 0 ∧ y = Fin.last (m + 2)) ∨ (x = Fin.last (m + 2) ∧ y = 0) := by
  refine ⟨fun hxy ↦ ?_, ?_⟩
  · rw [cycleGraph_adj'] at hxy
    have h0 : (0 : Fin (m + 3)).val = 0 := rfl
    have hl : (Fin.last (m + 2)).val = m + 2 := Fin.val_last (m + 2)
    rcases lt_or_ge x y with hlt | hle
    · rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.coe_sub_iff_le.mpr hlt.le] at hxy
      rcases hxy with h1 | h1
      · exact Or.inr (Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
      · exact Or.inl (pathGraph_adj.mpr (Or.inl (by omega)))
    · have hlt : y < x := lt_of_le_of_ne hle (by rintro rfl; simp at hxy)
      rw [Fin.coe_sub_iff_le.mpr hlt.le, Fin.coe_sub_iff_lt.mpr hlt] at hxy
      rcases hxy with h1 | h1
      · exact Or.inl (pathGraph_adj.mpr (Or.inr (by omega)))
      · exact Or.inr (Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩)
  · rintro (hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [pathGraph_le_cycleGraph hp, cycleGraph_adj_zero_last m,
      (cycleGraph_adj_zero_last m).symm]

/-- The chromatic polynomial of the cycle graph `cycleGraph n` for `n ≥ 3` is
`(X - 1) ^ n + (-1) ^ n * (X - 1)`. -/
theorem chromaticPolynomial_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (PaperLib.Combinatorics.chromaticPolynomial (cycleGraph n)) = (X - 1) ^ n + (-1) ^ n * (X - 1)
      := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  symm
  refine eq_chromaticPolynomial_of_eval_natCast_natCard fun q ↦ ?_
  have hadj0 := cycleGraph_adj_zero_last m
  have heq : (cycleGraph (m + 3)).Coloring (Fin q) ≃ PathEndDiffColoring (m + 2) q :=
    { toFun := fun c ↦ ⟨c.comp (Hom.ofLE pathGraph_le_cycleGraph), c.valid hadj0⟩
      invFun := fun ⟨c, hc⟩ ↦ Coloring.mk c fun {x y} hxy ↦ by
        rcases (cycleGraph_adj_iff_pathGraph_or_ends m).mp hxy with
          hp | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [c.valid hp, hc, hc.symm]
      left_inv := fun _ ↦ RelHom.ext fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext <| RelHom.ext fun _ ↦ rfl }
  rw [Nat.card_congr heq, card_pathEndDiffColoring_cast (m + 2) (by omega) q]
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_neg]

/-- Concrete triangle chromatic polynomial: `P(C₃, X) = X (X - 1) (X - 2)`. -/
theorem chromaticPolynomial_cycleGraph_three :
    (PaperLib.Combinatorics.chromaticPolynomial (cycleGraph 3)) = X * (X - 1) * (X - 2) := by
  rw [chromaticPolynomial_cycleGraph (by decide)]; ring

/-- Concrete `4`-cycle chromatic polynomial: `P(C₄, X) = (X - 1)^4 + (X - 1)`. -/
private theorem chromaticPolynomial_cycleGraph_four :
    (PaperLib.Combinatorics.chromaticPolynomial (cycleGraph 4)) = (X - 1) ^ 4 + (X - 1) := by
  rw [chromaticPolynomial_cycleGraph (by decide)]; ring

/-- The even cycle `C₄` has exactly `2` proper `2`-colorings. -/
theorem eval_two_chromaticPolynomial_cycleGraph_four :
    (PaperLib.Combinatorics.chromaticPolynomial (cycleGraph 4)).eval 2 = 2 := by
  rw [chromaticPolynomial_cycleGraph_four]; norm_num

/-- Positive colorability witness: `C₄` is `2`-colorable. -/
theorem colorable_two_cycleGraph_four : (cycleGraph 4).Colorable 2 := by
  rw [colorable_iff_eval_chromaticPolynomial_pos]
  norm_num [eval_two_chromaticPolynomial_cycleGraph_four]

/-- The odd cycle `C₅` has `0` proper `2`-colorings. -/
theorem eval_two_chromaticPolynomial_cycleGraph_five :
    (PaperLib.Combinatorics.chromaticPolynomial (cycleGraph 5)).eval 2 = 0 := by
  rw [chromaticPolynomial_cycleGraph (by decide)]; norm_num

/-- Negative colorability witness: the odd cycle `C₅` is not `2`-colorable. -/
theorem cycleGraph_five_not_colorable_two : ¬ (cycleGraph 5).Colorable 2 := by
  rw [not_colorable_iff_eval_chromaticPolynomial_eq_zero]
  exact eval_two_chromaticPolynomial_cycleGraph_five

end PathsAndCycles

end PaperLib.SimpleGraph

end

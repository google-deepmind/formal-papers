/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.AsymptoticDimension

import PaperLib.SetTheory.Descriptive.BoundaryDimensionReduction
import PaperLib.SetTheory.Descriptive.CompleteSectionHyperfinite
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
import PaperLib.SetTheory.Descriptive.LayeredBorelToast

/-!
# Hyperfinite Borel Graphs from Finite Borel Asymptotic Dimension and Increasing Unions

This module develops foundational hyperfiniteness theory for Borel equivalence relations and
locally finite Borel graphs, proving the Conley–Jackson–Marks–Seward–Tucker-Drob hyperfiniteness
theorem and stating the open Union Problem for hyperfinite Borel equivalence relations:

1. **Unconditional base cases and monotone-union characterization**:
   monotone countable suprema `⨆ n : ℕ, E n`, constant and finite-Borel union hyperfiniteness on
   arbitrary measurable spaces, and the `0`-dimensional locally finite Borel graph base case.
2. **Hypothesis sharpness and examples**:
   sharpness of local finiteness in CJMST via `(⊤ : SimpleGraph (ℕ → Bool))` on Cantor space,
   sharpness of stagewise hyperfiniteness and Borel measurability in the Union Problem via
   `(⊤ : Setoid (ℕ → Bool))` and `Descriptive.paritySetoid` under the indiscrete $\sigma$-algebra
   on `ℕ`, and the strictly `1`-dimensional locally finite Borel graph `Descriptive.intStepGraph`
   on `ℤ`.
3. **Conley–Jackson–Marks–Seward–Tucker-Drob hyperfiniteness theorem**:
   proved by induction on the Borel asymptotic dimension bound using layered Borel toast
   absorption, canonical `borelMin` boundary asymptotic dimension reduction, and countable Borel
   saturation gluing.
4. **Open Union Problem**:
   the open conjecture `Setoid.HyperfiniteBorelUnionConjecture`.

## Main definitions

* `Setoid.HyperfiniteBorelUnionConjecture`: the open Union Problem asserting that every countable
  increasing union of hyperfinite Borel equivalence relations on a standard Borel space is
  hyperfinite Borel.

## Main results

* `Setoid.iSup_rel_iff_exists_of_monotone`, `Setoid.isHyperfiniteBorel_iSup_of_const`,
  `Setoid.isHyperfiniteBorel_iSup_of_isFiniteBorel`: monotone-union characterization and
  unconditional hyperfiniteness for constant and finite-Borel increasing unions.
* `SimpleGraph.isHyperfiniteBorelGraph_of_hasBorelAsymptoticDimLe_zero`: zero-dimensional
  hyperfiniteness for locally finite Borel graphs.
* `Descriptive.isBorelGraph_top_cantor`, `Descriptive.not_isLocallyFiniteBorelGraph_top_cantor`,
  `Descriptive.hasBorelAsymptoticDimLe_zero_top_cantor`,
  `Descriptive.not_isHyperfiniteBorelGraph_top_cantor`,
  `Descriptive.not_isHyperfiniteBorel_iSup_top_cantor`,
  `Descriptive.not_isHyperfiniteBorel_iSup_paritySetoid_bot`: sharpness counterexamples on
  Cantor space and `(ℕ, ⊥)`.
* `Descriptive.isLocallyFiniteBorelGraph_intStepGraph`,
  `Descriptive.hasFiniteBorelAsymptoticDim_intStepGraph`: locally finite Borel graph example of
  finite Borel asymptotic dimension on `ℤ`.
* `Descriptive.IsBorelExtendedMetric.isHyperfiniteBorel_of_hasBorelAsymptoticDimLe`,
  `Descriptive.IsBorelExtendedMetric.isHyperfiniteBorel_of_hasFiniteBorelAsymptoticDim`,
  `SimpleGraph.cjmst_isHyperfiniteBorelGraph_of_hasFiniteBorelAsymptoticDim`,
  `SimpleGraph.cjmst_isHyperfiniteBorel_reachableSetoid`: the metric and graph
  Conley–Jackson–Marks–Seward–Tucker-Drob hyperfiniteness theorems.
* `Setoid.hyperfiniteBorelUnionConjecture_def`, `Setoid.hyperfiniteBorelUnionConjecture_iff`,
  `Setoid.HyperfiniteBorelUnionConjecture.isHyperfiniteBorel_iSup_monotone`: characterization and
  monotone-order interface for `Setoid.HyperfiniteBorelUnionConjecture`.

## References

* C. Conley, S. Jackson, A. Marks, B. Seward, and R. Tucker-Drob, *Borel asymptotic dimension and
  hyperfinite equivalence relations*, *Duke Math. J.* **172** (2023), no. 16, 3175–3226,
  Theorem 1.7 / Corollary 7.2, doi:10.1215/00127094-2022-0100.
* B. Weiss, *Measurable dynamics*, *Contemp. Math.* **26** (1984), Amer. Math. Soc.,
  doi:10.1090/conm/026/737417.
* R. Dougherty, S. Jackson, and A. S. Kechris, *The structure of hyperfinite Borel equivalence
  relations*, *Trans. Amer. Math. Soc.* (1994), doi:10.1090/s0002-9947-1994-1149121-0.
* S. Jackson, A. S. Kechris, and A. Louveau, *Countable Borel equivalence relations* (2002).
* S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, Boca Raton, 2009, Open
  Problem 7.3.1, ISBN 978-1-58488-793-5, doi:10.1201/9781584887942.
* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York, 1995, ISBN 0-387-94374-9, doi:10.1007/978-1-4612-4190-4.
* Ruijun Wang, *Finite Borel asymptotic dimension of bounded-to-one commutative monoid actions*,
  arXiv:2609.17177 (2026) (source licensed under CC BY 4.0).

## Tags

descriptive set theory, Borel graph, Borel asymptotic dimension, hyperfinite equivalence relation,
Union Problem
-/

public section

namespace Setoid

/-! ### 1. Increasing Unions and Base Cases -/

/-- For a sequence `E : ℕ → Setoid X` satisfying `E n x y → E (n + 1) x y`, two points are
related in the supremum `⨆ n : ℕ, E n` if and only if they are related at some finite stage
`E n`. -/
theorem iSup_rel_iff_exists_of_monotone.{u} {X : Type u} {E : ℕ → Setoid X}
    (hmono : ∀ (n : ℕ) ⦃x y : X⦄, E n x y → E (n + 1) x y) (x y : X) :
    (⨆ n : ℕ, E n) x y ↔ ∃ n : ℕ, E n x y := by
  have hle : ∀ {m n : ℕ}, m ≤ n → ∀ {a b : X}, E m a b → E n a b := by
    intro m n hmn a b hab
    induction hmn with
    | refl => exact hab
    | step _ ih => exact hmono _ ih
  let U : Setoid X :=
    { r := fun a b ↦ ∃ n : ℕ, E n a b
      iseqv :=
        { refl := fun a ↦ ⟨0, (E 0).refl a⟩
          symm := fun ⟨n, hn⟩ ↦ ⟨n, (E n).symm hn⟩
          trans := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦
            ⟨max m n, (E (max m n)).trans
              (hle (le_max_left m n) hm) (hle (le_max_right m n) hn)⟩ } }
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ le_iSup E n hn⟩
  have hleU : (⨆ n : ℕ, E n) ≤ U :=
    iSup_le fun n ↦ show E n ≤ U from fun _ _ hab ↦ ⟨n, hab⟩
  exact hleU h

/-- Constant-sequence base case of the increasing-union problem: for any hyperfinite Borel
equivalence relation `E`, the constant countable supremum `⨆ _ : ℕ, E` is hyperfinite Borel. -/
theorem isHyperfiniteBorel_iSup_of_const.{u} {X : Type u} [MeasurableSpace X] (E : Setoid X)
    (hE : E.IsHyperfiniteBorel) :
    (⨆ _ : ℕ, E).IsHyperfiniteBorel := by
  rwa [iSup_const]

/-- Finite-Borel base case of the increasing-union problem: on any measurable space `X`, the
increasing union of a monotone sequence `E : ℕ → Setoid X` of finite Borel equivalence relations is
hyperfinite Borel. -/
theorem isHyperfiniteBorel_iSup_of_isFiniteBorel.{u} {X : Type u} [MeasurableSpace X]
    (E : ℕ → Setoid X) (hfin : ∀ n : ℕ, (E n).IsFiniteBorel)
    (hmono : ∀ (n : ℕ) ⦃x y : X⦄, E n x y → E (n + 1) x y) :
    (⨆ n : ℕ, E n).IsHyperfiniteBorel :=
  Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel hfin hmono
    (iSup_rel_iff_exists_of_monotone hmono)

end Setoid

namespace SimpleGraph

/-- Zero-dimensional base case of Conley–Jackson–Marks–Seward–Tucker-Drob: every locally finite
Borel graph `G` with Borel asymptotic dimension `0` is a hyperfinite Borel graph. -/
theorem isHyperfiniteBorelGraph_of_hasBorelAsymptoticDimLe_zero.{u} {X : Type u}
    [MeasurableSpace X] (G : SimpleGraph X) (hG : G.IsLocallyFiniteBorelGraph)
    (h0 : G.HasBorelAsymptoticDimLe 0) :
    G.IsHyperfiniteBorelGraph :=
  h0.isHyperfiniteBorelGraph_of_zero hG

end SimpleGraph

namespace Descriptive

open ENNReal MeasureTheory Set
open scoped ENNReal

/-! ### 2. Hypothesis Sharpness and Examples -/

/-- The complete graph `⊤ : SimpleGraph (ℕ → Bool)` on Cantor space is a Borel graph. -/
theorem isBorelGraph_top_cantor : (⊤ : SimpleGraph (ℕ → Bool)).IsBorelGraph := by
  have heq :
      {p : (ℕ → Bool) × (ℕ → Bool) | (⊤ : SimpleGraph (ℕ → Bool)).Adj p.1 p.2} =
        {p : (ℕ → Bool) × (ℕ → Bool) | p.1 = p.2}ᶜ := by
    ext p
    simp only [SimpleGraph.top_adj, Set.mem_ofPred_eq, Set.mem_compl_iff]
  rw [SimpleGraph.isBorelGraph_iff, heq]
  exact (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl

/-- The complete graph `⊤ : SimpleGraph (ℕ → Bool)` on Cantor space is not locally finite. -/
theorem not_isLocallyFiniteBorelGraph_top_cantor :
    ¬ (⊤ : SimpleGraph (ℕ → Bool)).IsLocallyFiniteBorelGraph := by
  intro h
  have huniv_fin : (Set.univ : Set (ℕ → Bool)).Finite :=
    ((h.finite_neighborSet (fun _ ↦ false)).insert (fun _ ↦ false)).subset fun y _ ↦ by
      by_cases hy : y = (fun _ ↦ false)
      · exact Set.mem_insert_iff.mpr (Or.inl hy)
      · exact Set.mem_insert_of_mem _ (Ne.symm hy)
  have hc : Countable (ℕ → Bool) := countable_univ_iff.mp huniv_fin.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k ↦ !(f k k)
  exact Bool.not_ne_self (f n n) (congr_fun hn n).symm

/-- The complete graph `⊤ : SimpleGraph (ℕ → Bool)` on Cantor space has Borel asymptotic dimension
`0` (since all vertices lie at path distance at most `1`), showing `HasBorelAsymptoticDimLe`
without `IsLocallyFiniteBorelGraph` does not imply hyperfiniteness. -/
theorem hasBorelAsymptoticDimLe_zero_top_cantor :
    (⊤ : SimpleGraph (ℕ → Bool)).HasBorelAsymptoticDimLe 0 := by
  rw [SimpleGraph.hasBorelAsymptoticDimLe_iff, hasBorelAsymptoticDimLe_iff]
  intro r _
  refine ⟨⊤, Setoid.isBorel_top, 1, one_lt_top, fun x y _ ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      rw [SimpleGraph.pathEDist_self]
      exact zero_le
    · have hed : (⊤ : SimpleGraph (ℕ → Bool)).edist x y = 1 :=
        (⊤ : SimpleGraph (ℕ → Bool)).edist_eq_one_iff_adj.mpr hxy
      rw [SimpleGraph.pathEDist_apply, hed]
      simp only [ENat.toENNReal_one, le_rfl]
  · rw [meetsAtMostClasses_iff]
    have hsub :
        classesMeeting (⊤ : Setoid (ℕ → Bool))
          (rhoBall (⊤ : SimpleGraph (ℕ → Bool)).pathEDist x r) ⊆
          ({Set.univ} : Set (Set (ℕ → Bool))) := by
      rintro _ ⟨y, _, rfl⟩
      simp only [Setoid.top_def, Set.mem_singleton_iff]
      rfl
    exact (encard_le_encard hsub).trans_eq (encard_singleton _)

/-- Sharpness of local finiteness in CJMST: `(⊤ : SimpleGraph (ℕ → Bool))` on Cantor space is
a Borel graph on a `StandardBorelSpace` with Borel asymptotic dimension `0`, yet is not hyperfinite
Borel. -/
theorem not_isHyperfiniteBorelGraph_top_cantor :
    ¬ (⊤ : SimpleGraph (ℕ → Bool)).IsHyperfiniteBorelGraph := by
  intro h
  have hreach : (⊤ : SimpleGraph (ℕ → Bool)).reachableSetoid = ⊤ := by
    ext x y
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact SimpleGraph.Reachable.refl x
    · exact SimpleGraph.Adj.reachable hxy
  have hhyp : (⊤ : Setoid (ℕ → Bool)).IsHyperfiniteBorel := by
    rw [← hreach]
    exact h.isHyperfiniteBorel_reachableSetoid
  exact not_isHyperfiniteBorel_top_cantor hhyp

/-- Sharpness of stagewise hyperfiniteness in the Union Problem: the constant sequence of
Borel equivalence relations `fun _ : ℕ ↦ (⊤ : Setoid (ℕ → Bool))` has non-hyperfinite supremum. -/
theorem not_isHyperfiniteBorel_iSup_top_cantor :
    ¬ (⨆ _ : ℕ, (⊤ : Setoid (ℕ → Bool))).IsHyperfiniteBorel := by
  rw [iSup_const]
  exact not_isHyperfiniteBorel_top_cantor

/-- Sharpness of Borel measurability / `StandardBorelSpace` in the Union Problem: on
`(ℕ, ⊥)` equipped with the indiscrete $\sigma$-algebra, `⨆ _ : ℕ, paritySetoid` is not hyperfinite
Borel. -/
theorem not_isHyperfiniteBorel_iSup_paritySetoid_bot :
    ¬ @Setoid.IsHyperfiniteBorel ℕ ⊥ (⨆ _ : ℕ, paritySetoid) := by
  rw [iSup_const]
  intro h
  exact not_isBorel_paritySetoid_bot (@Setoid.IsHyperfiniteBorel.isBorel ℕ ⊥ paritySetoid h)

/-- `Descriptive.intStepGraph` is a locally finite Borel graph on `ℤ`. -/
theorem isLocallyFiniteBorelGraph_intStepGraph : intStepGraph.IsLocallyFiniteBorelGraph :=
  isBorelGraph_intStepGraph.isLocallyFiniteBorelGraph_of_hasBoundedDegree
    hasBoundedDegree_intStepGraph

/-- `Descriptive.intStepGraph` has finite Borel asymptotic dimension (`≤ 1`) on `ℤ`. -/
theorem hasFiniteBorelAsymptoticDim_intStepGraph : intStepGraph.HasFiniteBorelAsymptoticDim :=
  hasBorelAsymptoticDimLe_one_intStepGraph.hasFiniteBorelAsymptoticDim

/-! ### 3. Metric and Graph Hyperfiniteness from Finite Borel Asymptotic Dimension -/

/-- Recursive scale pairs `(r t, Δ t)` satisfying `2 * Δ t + t + 1 ≤ r (t + 1)` and
`D₀ ((t + 1) + 2 * r (t + 1)) + 2 * Δ t ≤ Δ (t + 1)` for layered Borel toast absorption. -/
private def cjmstScalePair (D₀ : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, D₀ (0 + 2 * 1))
  | t + 1 =>
      let p := cjmstScalePair D₀ t
      let r_next := 2 * p.2 + t + 1
      (r_next, D₀ ((t + 1) + 2 * r_next) + 2 * p.2)

/-- **Extended-metric Conley–Jackson–Marks–Seward–Tucker-Drob hyperfiniteness theorem**: on a
standard Borel space `X`, if `hρ : IsBorelExtendedMetric ρ` has finite natural-radius balls
`rhoBall ρ x k` and Borel asymptotic dimension at most `s : ℕ`, then `finiteDistSetoid hρ` is a
hyperfinite Borel equivalence relation. -/
theorem IsBorelExtendedMetric.isHyperfiniteBorel_of_hasBorelAsymptoticDimLe.{u}
    {s : ℕ} {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (hs : HasBorelAsymptoticDimLe ρ s) :
    (finiteDistSetoid hρ).IsHyperfiniteBorel := by
  induction s generalizing X with
  | zero =>
    exact hρ.isHyperfiniteBorel_of_hasBorelAsymptoticDimLe_zero hfin_ball hs
  | succ n ih =>
    -- Step 1: Extract scale coverings from `asdim ≤ n + 1` and build recursive scales.
    choose F₀ hF₀_borel D₀ hD₀_diam hF₀_ply using hasBorelAsymptoticDimLe_iff_nat.mp hs
    let r : ℕ → ℕ := fun t ↦ (cjmstScalePair D₀ t).1
    let Δ : ℕ → ℕ := fun t ↦ (cjmstScalePair D₀ t).2
    let R : ℕ → ℕ := fun t ↦ t + 2 * r t
    let F : ℕ → Setoid X := fun t ↦ F₀ (R t)
    let D : ℕ → ℕ := fun t ↦ D₀ (R t)
    have hR_bound : ∀ t : ℕ, t + 2 * r t ≤ R t := fun _ ↦ le_rfl
    have hF_borel : ∀ t : ℕ, (F t).IsBorel := fun t ↦ hF₀_borel (R t)
    have hF_diam : ∀ (t : ℕ) ⦃x y : X⦄, F t x y → ρ x y ≤ (D t : ℝ≥0∞) :=
      fun t ↦ hD₀_diam (R t)
    have hF_ply : ∀ (t : ℕ) (x : X),
        MeetsAtMostClasses (F t) (rhoBall ρ x ((R t : ℕ) : ℝ≥0∞)) (n + 1 + 1) :=
      fun t ↦ hF₀_ply (R t)
    have hΔ_zero : D 0 ≤ Δ 0 := le_rfl
    have hΔ_succ : ∀ t : ℕ, D (t + 1) + 2 * Δ t ≤ Δ (t + 1) := fun _ ↦ le_rfl
    have hr_zero : 1 ≤ r 0 := le_rfl
    have hr_succ : ∀ t : ℕ, 2 * Δ t + t + 1 ≤ r (t + 1) := fun _ ↦ le_rfl
    -- Step 2: Form the persistent `2 * r t`-boundary intersections `Z k` and prove measurability.
    let Z : ℕ → Set X := fun k ↦
      ⋂ t : ℕ, ⋂ _ : k ≤ t,
        {x : X | ∃ y ∈ rhoBall ρ x ((2 * r t : ℕ) : ℝ≥0∞), ¬ F t x y}
    have hE_cnt : (finiteDistSetoid hρ).IsCountableBorel :=
      hρ.isCountableBorel_finiteDistSetoid_of_finite_rhoBall hfin_ball
    have hZ_meas : ∀ k : ℕ, MeasurableSet (Z k) :=
      hρ.measurableSet_inter_rhoBoundary hfin_ball r hF_borel
    -- Step 3: Reduce Borel asymptotic dimension on each `Z k` to `n` and apply `ih`.
    have hZ_hyp : ∀ k : ℕ,
        ((finiteDistSetoid hρ).comap (Subtype.val : Z k → X)).IsHyperfiniteBorel := by
      intro k
      have hSB : StandardBorelSpace (Z k) := (hZ_meas k).standardBorel
      let hρ_k : IsBorelExtendedMetric (fun u v : Z k ↦ ρ u.val v.val) := hρ.subtype (Z k)
      have hfin_k : ∀ (m : ℕ) (u : Z k),
          (rhoBall (fun a b : Z k ↦ ρ a.val b.val) u (m : ℝ≥0∞)).Finite :=
        IsBorelExtendedMetric.finite_rhoBall_subtype hfin_ball (Z k)
      have hdim_k : HasBorelAsymptoticDimLe (fun u v : Z k ↦ ρ u.val v.val) n :=
        hρ.hasBorelAsymptoticDimLe_inter_rhoBoundary hfin_ball r R F D
          hR_bound hF_borel hF_diam hF_ply k
      have hsetoid_eq : finiteDistSetoid hρ_k =
          (finiteDistSetoid hρ).comap (Subtype.val : Z k → X) := by
        ext u v
        rfl
      rw [← hsetoid_eq]
      exact @ih (Z k) _ hSB _ hρ_k hfin_k hdim_k
    -- Step 4: Exhaust the complement of the saturations via layered Borel toast and glue.
    have h_compl_hyp :
        ((finiteDistSetoid hρ).comap
          (Subtype.val :
            ({x : X | ∃ k : ℕ, ∃ z ∈ Z k, finiteDistSetoid hρ x z}ᶜ : Set X) →
              X)).IsHyperfiniteBorel :=
      hρ.isHyperfiniteBorel_compl_eventually_rhoBoundary hfin_ball r F D Δ
        hF_borel hF_diam hΔ_zero hΔ_succ hr_zero hr_succ
    exact Setoid.IsHyperfiniteBorel.of_countable_saturation_and_compl
      hE_cnt hZ_meas hZ_hyp h_compl_hyp

/-- Existential finite-dimension form of
`Descriptive.IsBorelExtendedMetric.isHyperfiniteBorel_of_hasBorelAsymptoticDimLe`: any Borel
extended metric with finite natural-radius balls and `HasFiniteBorelAsymptoticDim ρ` on a standard
Borel space has hyperfinite Borel `finiteDistSetoid hρ`. -/
theorem IsBorelExtendedMetric.isHyperfiniteBorel_of_hasFiniteBorelAsymptoticDim.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ρ : X → X → ℝ≥0∞} (hρ : IsBorelExtendedMetric ρ)
    (hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall ρ x (k : ℝ≥0∞)).Finite)
    (hasdim : HasFiniteBorelAsymptoticDim ρ) :
    (finiteDistSetoid hρ).IsHyperfiniteBorel :=
  let ⟨_, hs⟩ := hasdim
  hρ.isHyperfiniteBorel_of_hasBorelAsymptoticDimLe hfin_ball hs

end Descriptive

namespace SimpleGraph

open Descriptive ENNReal
open scoped ENNReal

/-- **Conley–Jackson–Marks–Seward–Tucker-Drob hyperfiniteness theorem** (C. Conley, S. Jackson,
A. Marks, B. Seward, and R. Tucker-Drob, *Borel asymptotic dimension and hyperfinite equivalence
relations*, *Duke Math. J.* 172 (2023), no. 16, 3175–3226, Theorem 1.7 / Corollary 7.2):
every locally finite Borel graph of finite Borel asymptotic dimension on a standard Borel space `X`
is a hyperfinite Borel graph (`G.IsHyperfiniteBorelGraph`). -/
theorem cjmst_isHyperfiniteBorelGraph_of_hasFiniteBorelAsymptoticDim.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (G : SimpleGraph X)
    (hG : G.IsLocallyFiniteBorelGraph) (hasdim : G.HasFiniteBorelAsymptoticDim) :
    G.IsHyperfiniteBorelGraph := by
  let hρ : IsBorelExtendedMetric G.pathEDist :=
    hG.isCountableBorelExtendedMetric_pathEDist.isBorelExtendedMetric
  have hfin_ball : ∀ (k : ℕ) (x : X), (rhoBall G.pathEDist x (k : ℝ≥0∞)).Finite := by
    intro k x
    refine (G.finite_edist_le_of_finite_neighborSet hG.finite_neighborSet k x).subset fun y hy ↦ ?_
    rw [mem_rhoBall_iff, G.pathEDist_apply] at hy
    exact ENat.toENNReal_le.mp hy
  have hhyp : (finiteDistSetoid hρ).IsHyperfiniteBorel :=
    hρ.isHyperfiniteBorel_of_hasFiniteBorelAsymptoticDim hfin_ball hasdim
  rw [G.finiteDistSetoid_pathEDist_eq hρ] at hhyp
  exact isHyperfiniteBorelGraph_iff.mpr ⟨hG.isBorelGraph, hhyp⟩

/-- Connected-component reachability corollary of
`SimpleGraph.cjmst_isHyperfiniteBorelGraph_of_hasFiniteBorelAsymptoticDim`: for any locally finite
Borel graph `G` of finite Borel asymptotic dimension on a standard Borel space `X`,
`G.reachableSetoid` is a hyperfinite Borel equivalence relation. -/
theorem cjmst_isHyperfiniteBorel_reachableSetoid.{u}
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) (hasdim : G.HasFiniteBorelAsymptoticDim) :
    G.reachableSetoid.IsHyperfiniteBorel :=
  (G.cjmst_isHyperfiniteBorelGraph_of_hasFiniteBorelAsymptoticDim hG
    hasdim).isHyperfiniteBorel_reachableSetoid

end SimpleGraph

/-! ### 4. Open Conjecture: Union Problem for Hyperfinite Borel Equivalence Relations -/

namespace Setoid

/-- **Union problem for hyperfinite Borel equivalence relations** (open conjecture; Weiss 1984,
Dougherty–Jackson–Kechris 1994, Jackson–Kechris–Louveau 2002, Gao 2009 Open Problem 7.3.1): on
every standard Borel space `X : Type u`, the increasing union `⨆ n : ℕ, E n` of any sequence
`E : ℕ → Setoid X` of hyperfinite Borel equivalence relations satisfying
`E n x y → E (n + 1) x y` is hyperfinite Borel. -/
@[expose]
def HyperfiniteBorelUnionConjecture.{u} : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : ℕ → Setoid X),
    (∀ n : ℕ, (E n).IsHyperfiniteBorel) →
    (∀ (n : ℕ) ⦃x y : X⦄, E n x y → E (n + 1) x y) →
    (⨆ n : ℕ, E n).IsHyperfiniteBorel

/-- Definitional unfolding of `Setoid.HyperfiniteBorelUnionConjecture`. -/
theorem hyperfiniteBorelUnionConjecture_def.{u} :
    HyperfiniteBorelUnionConjecture.{u} ↔
      ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : ℕ → Setoid X),
        (∀ n : ℕ, (E n).IsHyperfiniteBorel) →
        (∀ (n : ℕ) ⦃x y : X⦄, E n x y → E (n + 1) x y) →
        (⨆ n : ℕ, E n).IsHyperfiniteBorel :=
  Iff.rfl

/-- Characterization of `Setoid.HyperfiniteBorelUnionConjecture`. -/
theorem hyperfiniteBorelUnionConjecture_iff.{u} :
    HyperfiniteBorelUnionConjecture.{u} ↔
      ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : ℕ → Setoid X),
        (∀ n : ℕ, (E n).IsHyperfiniteBorel) →
        (∀ (n : ℕ) ⦃x y : X⦄, E n x y → E (n + 1) x y) →
        (⨆ n : ℕ, E n).IsHyperfiniteBorel :=
  Iff.rfl

/-- Monotone-order application of `Setoid.HyperfiniteBorelUnionConjecture`. -/
theorem HyperfiniteBorelUnionConjecture.isHyperfiniteBorel_iSup_monotone.{u}
    (hUnion : HyperfiniteBorelUnionConjecture.{u})
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] {E : ℕ → Setoid X}
    (hE : ∀ n : ℕ, (E n).IsHyperfiniteBorel) (hmono : Monotone E) :
    (⨆ n : ℕ, E n).IsHyperfiniteBorel :=
  hUnion E hE fun n _ _ hxy ↦ hmono (Nat.le_succ n) hxy

end Setoid

module

public import PaperLib.Combinatorics.Graphing.EdgeColoring
public import PaperLib.Dynamics.OrbitEquivalence.Profinite
public import PaperLib.SetTheory.Descriptive.BorelDistinguishing
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.CoprodI

import PaperLib.Combinatorics.Graphing.MassTransport
import Mathlib.MeasureTheory.Group.Action

/-!
# Free Product Actions `(ℤ/2ℤ)^(*d)` and Treeing Realizations

Free-product actions of $(\mathbb{Z}/2\mathbb{Z})^{*d}$ on bounded-degree Borel graphings and
treeings, generator matchings, treeing realization of proper measurable $d$-edge-colorings, and
generator-matching uniqueness under $L^2$-circulation span, following Lovász
(*Flows on measurable spaces*, GAFA 2021) and Kun–Tóth.

## Main declarations

* `SimpleGraph.Graphing.CoprodZModTwo`, `SimpleGraph.Graphing.coprodZModTwoGen`,
  `SimpleGraph.Graphing.GeneratesByCoprodZModTwo`,
  `SimpleGraph.Graphing.matchingOfGenerator`:
  the free product $(\mathbb{Z}/2\mathbb{Z})^{*d}$, its canonical order-two generators,
  generating pmp actions on Borel graphings, and generator matchings.
* `SimpleGraph.Graphing.GeneratesByCoprodZModTwo.isRegular_of_isEssentiallyFree`,
  `SimpleGraph.Graphing.GeneratesByCoprodZModTwo.isPerfectMatching_matchingOfGenerator`:
  $d$-regularity and perfect-matching properties induced by an essentially free generating
  $(\mathbb{Z}/2\mathbb{Z})^{*d}$-action.
* `SimpleGraph.Graphing.exists_essentiallyFree_coprodZModTwoAction_of_isProperEdgeColoring`:
  treeing realization of a proper measurable $d$-edge-coloring by an essentially free pmp
  $(\mathbb{Z}/2\mathbb{Z})^{*d}$-action.
* `SimpleGraph.Graphing.existsUnique_generator_symmDiff_eq_zero_of_isPerfectMatching`:
  uniqueness of measurable perfect matchings when generator matching circulations span
  `G.circulationSubspace`.

## References

* Gábor Kun, László Márton Tóth, *Graphings with few circulations*, arXiv:2512.17071 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal symmDiff

namespace SimpleGraph

namespace Graphing

section CoprodZModTwoDefs

/-- The `d`-fold free product `(ℤ / 2ℤ)^(*d)` modeled via `Monoid.CoprodI`. -/
abbrev CoprodZModTwo (d : ℕ) : Type :=
  Monoid.CoprodI (fun _ : Fin d ↦ Multiplicative (ZMod 2))

/-- Unfolding lemma for `SimpleGraph.Graphing.CoprodZModTwo`. -/
lemma coprodZModTwo_def (d : ℕ) :
    CoprodZModTwo d = Monoid.CoprodI (fun _ : Fin d ↦ Multiplicative (ZMod 2)) := rfl

/-- Canonical `i`-th order-`2` generator of `CoprodZModTwo d`. -/
@[expose] def coprodZModTwoGen {d : ℕ} (i : Fin d) : CoprodZModTwo d :=
  Monoid.CoprodI.of (M := fun _ : Fin d ↦ Multiplicative (ZMod 2)) (i := i)
    (Multiplicative.ofAdd (1 : ZMod 2))

/-- Unfolding lemma for `SimpleGraph.Graphing.coprodZModTwoGen`. -/
lemma coprodZModTwoGen_def {d : ℕ} (i : Fin d) :
    coprodZModTwoGen i =
      (Monoid.CoprodI.of (M := fun _ : Fin d ↦ Multiplicative (ZMod 2)) (i := i)
        (Multiplicative.ofAdd (1 : ZMod 2)) : CoprodZModTwo d) := rfl

/-- Each generator `coprodZModTwoGen i` squares to `1`. -/
@[simp] theorem coprodZModTwoGen_sq {d : ℕ} (i : Fin d) :
    coprodZModTwoGen i * coprodZModTwoGen i = 1 := by
  rw [coprodZModTwoGen_def, ← Monoid.CoprodI.of.map_mul, ← ofAdd_add]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h2, ofAdd_zero, Monoid.CoprodI.of.map_one]

/-- Each generator `coprodZModTwoGen i` is its own inverse. -/
@[simp] theorem coprodZModTwoGen_inv {d : ℕ} (i : Fin d) :
    (coprodZModTwoGen i)⁻¹ = coprodZModTwoGen i :=
  inv_eq_of_mul_eq_one_left (coprodZModTwoGen_sq i)

/-- Every generator `coprodZModTwoGen i` is nontrivial in `CoprodZModTwo d`. -/
@[simp] theorem coprodZModTwoGen_ne_one {d : ℕ} (i : Fin d) :
    coprodZModTwoGen i ≠ 1 := by
  intro h
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
    apply Monoid.CoprodI.of_injective i
    rw [Monoid.CoprodI.of.map_one]
    exact h
  have h2 : (1 : ZMod 2) = 0 :=
    Multiplicative.ofAdd.injective (h1.trans ofAdd_zero.symm)
  exact (by decide : (1 : ZMod 2) ≠ 0) h2

/-- Distinct indices `i ≠ j` yield distinct generators `coprodZModTwoGen i ≠ coprodZModTwoGen j`.
-/
theorem coprodZModTwoGen_injective {d : ℕ} :
    Function.Injective (coprodZModTwoGen (d := d)) := by
  classical
  intro i j hij
  by_contra hne
  let φ : CoprodZModTwo d →* Multiplicative (ZMod 2) :=
    Monoid.CoprodI.lift fun k ↦ if k = i then MonoidHom.id _ else 1
  have hval : φ (coprodZModTwoGen i) = φ (coprodZModTwoGen j) := congrArg φ hij
  have hlhs : φ (coprodZModTwoGen i) = Multiplicative.ofAdd (1 : ZMod 2) := by
    dsimp [φ]
    rw [coprodZModTwoGen_def, Monoid.CoprodI.lift_of]
    simp only [↓reduceIte, MonoidHom.id_apply]
  have hrhs : φ (coprodZModTwoGen j) = 1 := by
    dsimp [φ]
    rw [coprodZModTwoGen_def, Monoid.CoprodI.lift_of]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.symm), MonoidHom.one_apply]
  rw [hlhs, hrhs] at hval
  have h2 : (1 : ZMod 2) = 0 :=
    Multiplicative.ofAdd.injective (hval.trans ofAdd_zero.symm)
  exact (by decide : (1 : ZMod 2) ≠ 0) h2

section ActionsAndMatchings

variable {J : Type*} [MeasurableSpace J]

/-- A measurable `CoprodZModTwo d`-action **generates** a graphing `G` if it acts measurably and
measure-preservingly on `(J, G.measure)` and `G.graph` agrees `G.measure`-a.e. with the Schreier
graph of `Set.range coprodZModTwoGen`. -/
@[expose] def GeneratesByCoprodZModTwo (G : Graphing J) (d : ℕ)
    [MulAction (CoprodZModTwo d) J] : Prop :=
  MeasurableConstSMul (CoprodZModTwo d) J ∧
  SMulInvariantMeasure (CoprodZModTwo d) J G.measure ∧
  ∀ᵐ x ∂G.measure, ∀ y : J,
    G.graph.Adj x y ↔
      (MulAction.schreierGraph (CoprodZModTwo d)
        (Set.range (coprodZModTwoGen (d := d))) J).Adj x y

/-- Unfolding lemma for `SimpleGraph.Graphing.GeneratesByCoprodZModTwo`. -/
lemma generatesByCoprodZModTwo_def (G : Graphing J) (d : ℕ)
    [MulAction (CoprodZModTwo d) J] :
    G.GeneratesByCoprodZModTwo d =
      (MeasurableConstSMul (CoprodZModTwo d) J ∧
        SMulInvariantMeasure (CoprodZModTwo d) J G.measure ∧
        ∀ᵐ x ∂G.measure, ∀ y : J,
          G.graph.Adj x y ↔
            (MulAction.schreierGraph (CoprodZModTwo d)
              (Set.range (coprodZModTwoGen (d := d))) J).Adj x y) := rfl

/-- Characterization of `SimpleGraph.Graphing.GeneratesByCoprodZModTwo`. -/
@[simp, grind =] lemma generatesByCoprodZModTwo_iff {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] :
    G.GeneratesByCoprodZModTwo d ↔
      MeasurableConstSMul (CoprodZModTwo d) J ∧
      SMulInvariantMeasure (CoprodZModTwo d) J G.measure ∧
      ∀ᵐ x ∂G.measure, ∀ y : J,
        G.graph.Adj x y ↔
          (MulAction.schreierGraph (CoprodZModTwo d)
            (Set.range (coprodZModTwoGen (d := d))) J).Adj x y := Iff.rfl

/-- A `CoprodZModTwo d`-action generating `G` satisfies `MeasurableConstSMul`. -/
theorem GeneratesByCoprodZModTwo.measurableConstSMul {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] (hgen : G.GeneratesByCoprodZModTwo d) :
    MeasurableConstSMul (CoprodZModTwo d) J := hgen.1

/-- A `CoprodZModTwo d`-action generating `G` preserves `G.measure`. -/
theorem GeneratesByCoprodZModTwo.smulInvariantMeasure {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] (hgen : G.GeneratesByCoprodZModTwo d) :
    SMulInvariantMeasure (CoprodZModTwo d) J G.measure := hgen.2.1

/-- Adjacency equivalence against `MulAction.schreierGraph` for `GeneratesByCoprodZModTwo`. -/
theorem GeneratesByCoprodZModTwo.ae_adj_iff_schreierGraph {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] (hgen : G.GeneratesByCoprodZModTwo d) :
    ∀ᵐ x ∂G.measure, ∀ y : J,
      G.graph.Adj x y ↔
        (MulAction.schreierGraph (CoprodZModTwo d)
          (Set.range (coprodZModTwoGen (d := d))) J).Adj x y :=
  hgen.2.2

/-- Explicit generator adjacency equivalence for `GeneratesByCoprodZModTwo`. -/
theorem GeneratesByCoprodZModTwo.ae_adj_iff {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] (hgen : G.GeneratesByCoprodZModTwo d) :
    ∀ᵐ x ∂G.measure, ∀ y : J,
      G.graph.Adj x y ↔ x ≠ y ∧ ∃ i : Fin d, coprodZModTwoGen i • x = y := by
  refine hgen.2.2.mono fun x hx y ↦ ?_
  rw [hx y, MulAction.schreierGraph_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, ⟨i, rfl⟩, h | h⟩
    · exact ⟨i, h⟩
    · refine ⟨i, ?_⟩
      rw [← h, ← mul_smul, coprodZModTwoGen_sq, one_smul]
  · rintro ⟨i, h⟩
    exact ⟨coprodZModTwoGen i, ⟨i, rfl⟩, Or.inl h⟩

/-- Directed edge set `{p : J × J | G.graph.Adj p.1 p.2 ∧ coprodZModTwoGen i • p.1 = p.2}`
associated to generator `i : Fin d`. -/
@[expose] def matchingOfGenerator (G : Graphing J) (d : ℕ) [MulAction (CoprodZModTwo d) J]
    (i : Fin d) : Set (J × J) :=
  {p : J × J | G.graph.Adj p.1 p.2 ∧ coprodZModTwoGen i • p.1 = p.2}

/-- Unfolding lemma for `SimpleGraph.Graphing.matchingOfGenerator`. -/
lemma matchingOfGenerator_def (G : Graphing J) (d : ℕ) [MulAction (CoprodZModTwo d) J]
    (i : Fin d) :
    G.matchingOfGenerator d i =
      {p : J × J | G.graph.Adj p.1 p.2 ∧ coprodZModTwoGen i • p.1 = p.2} := rfl

/-- Membership characterization for `SimpleGraph.Graphing.matchingOfGenerator`. -/
@[simp, grind =] lemma mem_matchingOfGenerator_iff {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] {i : Fin d} {p : J × J} :
    p ∈ G.matchingOfGenerator d i ↔
      G.graph.Adj p.1 p.2 ∧ coprodZModTwoGen i • p.1 = p.2 := Iff.rfl

/-- Symmetry of `matchingOfGenerator` under `Prod.swap`. -/
@[grind =] lemma swap_mem_matchingOfGenerator_iff {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] {i : Fin d} {p : J × J} :
    p.swap ∈ G.matchingOfGenerator d i ↔ p ∈ G.matchingOfGenerator d i := by
  simp only [mem_matchingOfGenerator_iff, Prod.fst_swap, Prod.snd_swap, SimpleGraph.adj_comm]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [← h, ← mul_smul, coprodZModTwoGen_sq, one_smul]

/-- Each generator matching of a `GeneratesByCoprodZModTwo` action is a Borel edge set on a
standard Borel space. -/
theorem isBorelEdgeSet_matchingOfGenerator {G : Graphing J} {d : ℕ}
    [StandardBorelSpace J] [MulAction (CoprodZModTwo d) J]
    (hgen : G.GeneratesByCoprodZModTwo d) (i : Fin d) :
    G.IsBorelEdgeSet (G.matchingOfGenerator d i) := by
  have _ : MeasurableConstSMul (CoprodZModTwo d) J := hgen.measurableConstSMul
  refine ⟨?_, fun _ h ↦ h.1, by ext p; exact swap_mem_matchingOfGenerator_iff⟩
  rw [show G.matchingOfGenerator d i =
      G.graph.adjSet ∩ {p : J × J | coprodZModTwoGen i • p.1 = p.2} by ext p; rfl]
  exact G.isBorelGraph.measurableSet_adjSet.inter
    (((measurable_const_smul (coprodZModTwoGen i)).comp
      measurable_fst).measurableSet_eq_of_standardBorel measurable_snd)

end ActionsAndMatchings

end CoprodZModTwoDefs

section WalkHelpers

private lemma walk_getVert_copy {V : Type*} {H : SimpleGraph V} {u v u' v' : V}
    (p : H.Walk u v) (hu : u = u') (hv : v = v') (k : ℕ) :
    (p.copy hu hv).getVert k = p.getVert k := by subst hu hv; rfl

private lemma exists_getVert_mem_cycleVertexSet_of_nonBacktracking {V : Type*}
    {H : SimpleGraph V} :
    ∀ (n : ℕ) {x : V} (w : H.Walk x x), w.length = n → 1 ≤ w.length →
      (∀ k : ℕ, k + 2 ≤ w.length → w.getVert k ≠ w.getVert (k + 2)) →
      ∃ k : ℕ, k < w.length ∧ ∃ c : H.Walk (w.getVert k) (w.getVert k), c.IsCycle := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x w hlen h1 hnb
    by_cases hnd : w.support.tail.Nodup
    · have h3 : 3 ≤ w.length := by
        by_contra hlt
        rcases (by omega : w.length = 1 ∨ w.length = 2) with h1' | h2'
        · cases w with
          | nil => simp at h1'
          | cons hadj w0 => cases w0 with
            | nil => exact H.loopless.irrefl x hadj
            | cons _ _ => simp at h1'
        · have hv : w.getVert 2 = x := by rw [← h2']; exact w.getVert_length
          exact hnb 0 (by omega) (w.getVert_zero.trans hv.symm)
      have hcyc : w.IsCycle := by
        rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def,
          Walk.support_tail_of_not_nil w (Walk.not_nil_iff_lt_length.mpr (by omega))]
        exact ⟨hnd, h3⟩
      exact ⟨0, h1, w.copy w.getVert_zero.symm w.getVert_zero.symm,
        (Walk.isCycle_copy w w.getVert_zero.symm).mpr hcyc⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at hnd
      push Not at hnd
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hnd
      have htail_len : w.support.tail.length = w.length := by
        rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
      have hget_eq : ∀ {m : ℕ} (hm : m < w.support.tail.length),
          w.support.tail[m]'hm = w.getVert (m + 1) := fun {m} hm ↦ by
        have hm1 : m + 1 < w.support.length := by rw [Walk.length_support, ← htail_len]; omega
        rw [List.getElem_tail, Walk.support_getElem_eq_getVert w hm1]
      rw [hget_eq ha, hget_eq hb] at heq
      let i := a + 1; let j := b + 1
      have hj_le : j ≤ w.length := by omega
      let w' : H.Walk (w.getVert i) (w.getVert i) := ((w.take j).drop i).copy
        (by rw [Walk.take_getVert, Nat.min_eq_right (by omega : i ≤ j)]) heq.symm
      have hw'_len : w'.length = j - i := by
        rw [Walk.length_copy, Walk.drop_length, Walk.take_length, Nat.min_eq_left hj_le]
      have hw'_get : ∀ m ≤ w'.length, w'.getVert m = w.getVert (i + m) := fun m hm ↦ by
        dsimp only [w']
        rw [walk_getVert_copy, Walk.drop_getVert, Walk.take_getVert,
          Nat.min_eq_right (by rw [hw'_len] at hm; omega)]
      obtain ⟨m, hm, c, hc⟩ := ih w'.length (by rw [← hlen, hw'_len]; omega) w' rfl
        (by rw [hw'_len]; omega) fun k hk ↦ by
          rw [hw'_get k (by omega), hw'_get (k + 2) hk]
          simpa only [add_assoc] using hnb (i + k) (by rw [hw'_len] at hk; omega)
      refine ⟨i + m, by rw [hw'_len] at hm; omega, ?_⟩
      exact ⟨c.copy (hw'_get m hm.le) (hw'_get m hm.le), (Walk.isCycle_copy _ _).mpr hc⟩

private def prefixWalk {J : Type*} (m : ℕ) (step : Fin m → Equiv.Perm J) (x : J) : ℕ → J
  | 0 => x
  | k + 1 =>
      if hk : k < m then step ⟨k, hk⟩ (prefixWalk m step x k) else prefixWalk m step x k

private lemma prefixWalk_zero {J : Type*} (m : ℕ) (step : Fin m → Equiv.Perm J) (x : J) :
    prefixWalk m step x 0 = x := rfl

private lemma prefixWalk_succ {J : Type*} {m : ℕ} (step : Fin m → Equiv.Perm J) (x : J)
    {k : ℕ} (hk : k < m) :
    prefixWalk m step x (k + 1) = step ⟨k, hk⟩ (prefixWalk m step x k) := by simp [prefixWalk, hk]

private lemma prefixWalk_congr {J : Type*} {m₁ m₂ : ℕ} (s₁ : Fin m₁ → Equiv.Perm J)
    (s₂ : Fin m₂ → Equiv.Perm J) (x : J) (k : ℕ) (hk₁ : k ≤ m₁) (hk₂ : k ≤ m₂)
    (hs : ∀ (j : ℕ) (hj₁ : j < m₁) (hj₂ : j < m₂), j < k → s₁ ⟨j, hj₁⟩ = s₂ ⟨j, hj₂⟩) :
    prefixWalk m₁ s₁ x k = prefixWalk m₂ s₂ x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixWalk_succ s₁ x (by omega), prefixWalk_succ s₂ x (by omega),
      hs k (by omega) (by omega) (Nat.lt_succ_self k),
      ih (by omega) (by omega) fun j hj₁ hj₂ hj ↦ hs j hj₁ hj₂ (Nat.lt_succ_of_lt hj)]

private lemma prefixWalk_reverse_prod {J : Type*} (P : List (Equiv.Perm J)) (x : J) :
    prefixWalk P.length (fun k : Fin P.length ↦ P.reverse[k.val]'(by simp))
      x P.length = P.prod x := by
  induction P with
  | nil => rfl
  | cons a P' ih =>
    let s : Fin (a :: P').length → Equiv.Perm J :=
      fun k ↦ (a :: P').reverse[k.val]'(by rw [List.length_reverse]; exact k.isLt)
    let s' : Fin P'.length → Equiv.Perm J :=
      fun k ↦ P'.reverse[k.val]'(by rw [List.length_reverse]; exact k.isLt)
    have hpre : prefixWalk (a :: P').length s x P'.length =
        prefixWalk P'.length s' x P'.length :=
      prefixWalk_congr s s' x P'.length (by simp) le_rfl fun j hj₁ hj₂ hj ↦ by
        dsimp [s, s']; simp only [List.reverse_cons]
        rw [List.getElem_append_left (by simp [hj])]
    have hsucc : prefixWalk (a :: P').length s x (P'.length + 1) =
        s ⟨P'.length, Nat.lt_succ_self P'.length⟩
          (prefixWalk (a :: P').length s x P'.length) :=
      prefixWalk_succ s x (Nat.lt_succ_self P'.length)
    change prefixWalk (a :: P').length s x (P'.length + 1) = (a :: P').prod x
    rw [hsucc, hpre, ih, List.prod_cons, Equiv.Perm.mul_apply]
    congr 1; dsimp [s]; simp [List.reverse_cons]

private lemma measurePreserving_prefixWalk {J : Type*} [MeasurableSpace J] (G : Graphing J)
    {m : ℕ} (step : Fin m → Equiv.Perm J)
    (hmp : ∀ k : Fin m, MeasurePreserving (step k) G.measure G.measure) :
    ∀ k : ℕ, MeasurePreserving (fun x ↦ prefixWalk m step x k) G.measure G.measure
  | 0 => MeasurePreserving.id G.measure
  | k + 1 => by
    by_cases hk : k < m
    · rw [show (fun x ↦ prefixWalk m step x (k + 1)) =
        (step ⟨k, hk⟩) ∘ (fun x ↦ prefixWalk m step x k) by ext x; exact prefixWalk_succ step x hk]
      exact (hmp ⟨k, hk⟩).comp (measurePreserving_prefixWalk G step hmp k)
    · rw [show (fun x ↦ prefixWalk m step x (k + 1)) = fun x ↦ prefixWalk m step x k by
        ext x; simp [prefixWalk, hk]]
      exact measurePreserving_prefixWalk G step hmp k

private def walkOfSteps {V : Type*} {H : SimpleGraph V} (m : ℕ) (v : ℕ → V)
    (hadj : ∀ k : ℕ, k < m → H.Adj (v k) (v (k + 1))) :
    ∀ k : ℕ, k ≤ m → H.Walk (v k) (v m)
  | k, hk =>
      if hlt : k < m then Walk.cons (hadj k hlt) (walkOfSteps m v hadj (k + 1) hlt)
      else Walk.nil.copy (congrArg v (by omega : m = k)) rfl
termination_by k => m - k

private lemma walkOfSteps_length {V : Type*} {H : SimpleGraph V} (m : ℕ) (v : ℕ → V)
    (hadj : ∀ k : ℕ, k < m → H.Adj (v k) (v (k + 1))) (k : ℕ) (hk : k ≤ m) :
    (walkOfSteps m v hadj k hk).length = m - k := by
  induction hd : m - k generalizing k with
  | zero =>
    have hlt : ¬ k < m := by omega
    rw [walkOfSteps, dite_eq_right hlt, Walk.length_copy, Walk.length_nil]
  | succ d ih =>
    have hlt : k < m := by omega
    rw [walkOfSteps, dite_eq_left hlt, Walk.length_cons, ih (k + 1) hlt (by omega)]

private lemma walkOfSteps_getVert {V : Type*} {H : SimpleGraph V} (m : ℕ) (v : ℕ → V)
    (hadj : ∀ k : ℕ, k < m → H.Adj (v k) (v (k + 1))) :
    ∀ (r k : ℕ) (hk : k ≤ m), k + r ≤ m → (walkOfSteps m v hadj k hk).getVert r = v (k + r)
  | 0, k, hk, _ => by simp [Walk.getVert_zero]
  | r + 1, k, hk, hkr => by
    have hlt : k < m := by omega
    rw [walkOfSteps, dite_eq_left hlt, Walk.getVert_cons_succ,
      walkOfSteps_getVert m v hadj r (k + 1) hlt (by omega)]
    congr 1; omega

private lemma measure_fixedBy_permList_eq_zero {J : Type*} [MeasurableSpace J]
    [StandardBorelSpace J] (G : Graphing J) (htree : G.IsTreeing) {X₀ : Set J}
    (hX₀ : G.measure X₀ᶜ = 0) (P : List (Equiv.Perm J)) (hP : P ≠ [])
    (hmp : ∀ k : Fin P.length,
      MeasurePreserving (P.reverse[k.val]'(by simp)) G.measure G.measure)
    (hadj : ∀ x ∈ X₀, ∀ k : Fin P.length,
      G.graph.Adj
        (prefixWalk P.length (fun i ↦ P.reverse[i.val]'(by simp)) x k.val)
        (prefixWalk P.length (fun i ↦ P.reverse[i.val]'(by simp)) x (k.val + 1)))
    (hnb : ∀ x ∈ X₀, ∀ k : ℕ, k + 2 ≤ P.length →
      prefixWalk P.length (fun i ↦ P.reverse[i.val]'(by simp)) x k ≠
        prefixWalk P.length (fun i ↦ P.reverse[i.val]'(by simp)) x (k + 2)) :
    G.measure {x : J | P.prod x = x} = 0 := by
  let step : Fin P.length → Equiv.Perm J := fun i ↦ P.reverse[i.val]'(by simp)
  let pre : Fin P.length → Set J :=
    fun k ↦ (fun x ↦ prefixWalk P.length step x k.val) ⁻¹' G.cycleVertexSet
  have hpre_zero : ∀ k : Fin P.length, G.measure (pre k) = 0 := fun k ↦ by
    dsimp [pre]
    rw [(measurePreserving_prefixWalk G step hmp k.val).measure_preimage
      G.measurableSet_cycleVertexSet.nullMeasurableSet]
    exact htree
  refine measure_mono_null (fun x hfix ↦ ?_)
    (measure_union_null hX₀ (measure_iUnion_null hpre_zero))
  by_cases hx : x ∈ X₀
  · refine Or.inr ?_
    have hfx : prefixWalk P.length step x P.length = x := by
      rw [prefixWalk_reverse_prod]; exact hfix
    let w : G.graph.Walk x x :=
      (walkOfSteps P.length (prefixWalk P.length step x) (fun k hk ↦ hadj x hx ⟨k, hk⟩) 0
        (Nat.zero_le _)).copy (prefixWalk_zero P.length step x) hfx
    have hw_len : w.length = P.length := by
      dsimp [w]; rw [Walk.length_copy, walkOfSteps_length, Nat.sub_zero]
    have hw_get : ∀ k ≤ P.length, w.getVert k = prefixWalk P.length step x k := fun k hk ↦ by
      dsimp [w]; rw [walk_getVert_copy, walkOfSteps_getVert P.length (prefixWalk P.length step x) _
        k 0 (Nat.zero_le _) (by simpa using hk), Nat.zero_add]
    obtain ⟨k, hkm, c, hc⟩ := exists_getVert_mem_cycleVertexSet_of_nonBacktracking P.length w hw_len
      (hw_len ▸ Nat.pos_of_ne_zero (List.length_eq_zero_iff.not.mpr hP)) fun k hk ↦ by
        rw [hw_len] at hk; rw [hw_get k (by omega), hw_get (k + 2) hk]; exact hnb x hx k hk
    rw [hw_len] at hkm
    exact Set.mem_iUnion.mpr ⟨⟨k, hkm⟩,
      ⟨c.copy (hw_get k hkm.le) (hw_get k hkm.le), (Walk.isCycle_copy _ _).mpr hc⟩⟩
  · exact Or.inl hx

private lemma exists_perm_of_unique_relation {J : Type*} [MeasurableSpace J]
    [StandardBorelSpace J] (G : Graphing J) {X₀ : Set J} (hX₀ : MeasurableSet X₀)
    (hX₀_null : G.measure X₀ᶜ = 0) (hX₀_inv : ∀ ⦃x y : J⦄, G.graph.Adj x y → x ∈ X₀ → y ∈ X₀)
    {R : Set (J × J)} (hR_meas : MeasurableSet R) (hR_sub : R ⊆ G.graph.adjSet)
    (hR_fwd : ∀ x ∈ X₀, ∃! y : J, (x, y) ∈ R) (hR_bwd : ∀ y ∈ X₀, ∃! x : J, (x, y) ∈ R) :
    ∃ T : Equiv.Perm J, Measurable T ∧ Measurable T.symm ∧
      MeasurePreserving T G.measure G.measure ∧ (∀ x ∈ X₀, (x, T x) ∈ R) ∧
      (∀ x ∉ X₀, T x = x) := by
  classical
  have _ : Nonempty J := G.nonempty
  let R' := R ∩ (X₀ ×ˢ X₀)
  let R'rev := Prod.swap ⁻¹' R'
  have hR'_meas : MeasurableSet R' := hR_meas.inter (hX₀.prod hX₀)
  have hR'_card : ∀ x : J, (Descriptive.verticalSection R' x).encard ≤ (1 : ℕ) := fun x ↦ by
    by_cases hx : x ∈ X₀
    · obtain ⟨y, _, hyu⟩ := hR_fwd x hx
      refine (Set.encard_le_encard (t := {y}) fun z hz ↦ Set.mem_singleton_iff.mpr ?_).trans
        (by rw [Set.encard_singleton, Nat.cast_one])
      exact hyu z (Descriptive.mem_verticalSection.mp hz).1
    · rw [show Descriptive.verticalSection R' x = ∅ by ext z; simp [R', hx], Set.encard_empty]
      exact bot_le
  have hR'rev_card : ∀ y : J, (Descriptive.verticalSection R'rev y).encard ≤ (1 : ℕ) := fun y ↦ by
    by_cases hy : y ∈ X₀
    · obtain ⟨x, _, hxu⟩ := hR_bwd y hy
      refine (Set.encard_le_encard (t := {x}) fun z hz ↦ Set.mem_singleton_iff.mpr ?_).trans
        (by rw [Set.encard_singleton, Nat.cast_one])
      exact hxu z (Descriptive.mem_verticalSection.mp hz).1
    · rw [show Descriptive.verticalSection R'rev y = ∅ by ext z; simp [R'rev, R', hy],
        Set.encard_empty]
      exact bot_le
  let f : J → J := fun x ↦ if x ∈ X₀ then Descriptive.borelSectionSelector R' x else x
  let g : J → J := fun y ↦ if y ∈ X₀ then Descriptive.borelSectionSelector R'rev y else y
  have hf_meas : Measurable f :=
    (hR'_meas.measurable_borelSectionSelector hR'_card).ite hX₀ measurable_id
  have hg_meas : Measurable g :=
    ((measurable_swap hR'_meas).measurable_borelSectionSelector hR'rev_card).ite hX₀ measurable_id
  have hf_mem : ∀ {x : J}, x ∈ X₀ → (x, f x) ∈ R' := fun {x} hx ↦ by
    obtain ⟨y, hyR, _⟩ := hR_fwd x hx
    simpa [f, hx] using Descriptive.mk_borelSectionSelector_mem hR'_card
      ⟨(x, y), ⟨hyR, hx, hX₀_inv (hR_sub hyR) hx⟩, rfl⟩
  have hg_mem : ∀ {y : J}, y ∈ X₀ → (y, g y) ∈ R'rev := fun {y} hy ↦ by
    obtain ⟨x, hxR, _⟩ := hR_bwd y hy
    simpa [g, hy] using Descriptive.mk_borelSectionSelector_mem hR'rev_card
      ⟨(y, x), ⟨hxR, hX₀_inv (hR_sub hxR).symm hy, hy⟩, rfl⟩
  let T : Equiv.Perm J := ⟨f, g,
    fun x ↦ by
      by_cases hx : x ∈ X₀
      · have hfx := hf_mem hx; obtain ⟨_, _, hzu⟩ := hR_bwd (f x) hfx.2.2
        exact (hzu (g (f x)) (hg_mem hfx.2.2).1).trans (hzu x hfx.1).symm
      · simp [f, g, hx],
    fun y ↦ by
      by_cases hy : y ∈ X₀
      · have hgy := hg_mem hy; obtain ⟨_, _, hzu⟩ := hR_fwd (g y) hgy.2.1
        exact (hzu (f (g y)) (hf_mem hgy.2.1).1).trans (hzu y hgy.1).symm
      · simp [f, g, hy]⟩
  have hmp : MeasurePreserving T G.measure G.measure := by
    refine ⟨hf_meas, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply (show Measurable T from hf_meas) hA]
    let φ : PartialEquiv J J :=
      { toFun := f, invFun := g, source := X₀, target := X₀,
        map_source' := fun _ hx ↦ (hf_mem hx).2.2,
        map_target' := fun _ hy ↦ (hg_mem hy).2.1,
        left_inv' := fun x _ ↦ T.left_inv x,
        right_inv' := fun y _ ↦ T.right_inv y }
    have himg : φ '' (T ⁻¹' A ∩ X₀) = A ∩ X₀ := by
      ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨by rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, (hf_mem h2).2.2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨T.symm y, ⟨by simpa [T.apply_symm_apply] using h1, (hg_mem h2).2.1⟩,
          T.apply_symm_apply y⟩⟩
    have h1 : G.measure (T ⁻¹' A ∩ X₀) = G.measure (A ∩ X₀) := by
      rw [← himg]
      exact (G.measure_image_eq_of_isBorelPartialBijection
        ((G.graph.isBorelPartialBijection_iff (φ := φ)).mpr
          ⟨hX₀, hX₀, hf_meas, hg_meas, fun _ hx ↦ hR_sub (hf_mem hx).1⟩)
        ((hf_meas hA).inter hX₀) Set.inter_subset_right).symm
    rw [← measure_inter_add_sdiff (T ⁻¹' A) hX₀, ← measure_inter_add_sdiff A hX₀]
    change G.measure (T ⁻¹' A ∩ X₀) + G.measure (T ⁻¹' A ∩ X₀ᶜ) =
      G.measure (A ∩ X₀) + G.measure (A ∩ X₀ᶜ)
    rw [h1, measure_mono_null Set.inter_subset_right hX₀_null,
      measure_mono_null Set.inter_subset_right hX₀_null]
  refine ⟨T, hf_meas, hg_meas, hmp, fun x hx ↦ (hf_mem hx).1, fun x hx ↦ ?_⟩
  dsimp [T, f]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)

private lemma eq_of_stabilizer_bot {G X : Type*} [Group G] [MulAction G X] {x : X}
    (hx : MulAction.stabilizer G x = ⊥) {g : G} (hg : g • x = x) : g = 1 :=
  Subgroup.mem_bot.mp (hx ▸ MulAction.mem_stabilizer_iff.mpr hg)

end WalkHelpers

section Realization

variable {J : Type*} [MeasurableSpace J]

/-- An essentially free `CoprodZModTwo d`-action generating `G` forces `G.IsRegular d`. -/
theorem GeneratesByCoprodZModTwo.isRegular_of_isEssentiallyFree {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] (hgen : G.GeneratesByCoprodZModTwo d)
    (hfree : MulAction.IsEssentiallyFree (CoprodZModTwo d) J G.measure) :
    G.IsRegular d := by
  classical
  filter_upwards [ae_iff.mpr hfree.measure_compl_stabilizer_eq_zero, hgen.ae_adj_iff]
    with x hxstab hxadj
  let f : Fin d → J := fun i ↦ coprodZModTwoGen i • x
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    have hmul : ((coprodZModTwoGen i)⁻¹ * coprodZModTwoGen j) • x = x := by
      rw [mul_smul]
      change (coprodZModTwoGen i)⁻¹ • (f j) = x
      rw [← heq]
      exact inv_smul_smul (coprodZModTwoGen i) x
    have h1 := eq_of_inv_mul_eq_one (eq_of_stabilizer_bot hxstab hmul)
    exact coprodZModTwoGen_injective h1
  have hrange : Set.range f = G.graph.neighborSet x := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      have hne : coprodZModTwoGen i • x ≠ x := fun h ↦
        coprodZModTwoGen_ne_one i (eq_of_stabilizer_bot hxstab h)
      exact (hxadj (f i)).mpr ⟨hne.symm, i, rfl⟩
    · obtain ⟨_, i, hi⟩ := (hxadj y).mp hy
      exact ⟨i, hi⟩
  rw [deg_def, ← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]

variable [StandardBorelSpace J]

/-- For an essentially free `CoprodZModTwo d`-action generating `G`, each generator matching
`G.matchingOfGenerator d i` is a measurable perfect matching on `G`. -/
theorem GeneratesByCoprodZModTwo.isPerfectMatching_matchingOfGenerator {G : Graphing J} {d : ℕ}
    [MulAction (CoprodZModTwo d) J] (hgen : G.GeneratesByCoprodZModTwo d)
    (hfree : MulAction.IsEssentiallyFree (CoprodZModTwo d) J G.measure) (i : Fin d) :
    G.IsPerfectMatching (G.matchingOfGenerator d i) := by
  refine ⟨isBorelEdgeSet_matchingOfGenerator hgen i, ?_⟩
  filter_upwards [ae_iff.mpr hfree.measure_compl_stabilizer_eq_zero, hgen.ae_adj_iff]
    with x hxstab hxadj
  have hne : coprodZModTwoGen i • x ≠ x := fun h ↦
    coprodZModTwoGen_ne_one i (eq_of_stabilizer_bot hxstab h)
  have hadj : G.graph.Adj x (coprodZModTwoGen i • x) :=
    (hxadj (coprodZModTwoGen i • x)).mpr ⟨hne.symm, i, rfl⟩
  exact ⟨coprodZModTwoGen i • x, ⟨hadj, rfl⟩, fun y hy ↦ hy.2.symm⟩

/-- **Treeing realization of proper edge colorings**: every proper measurable `d`-edge-coloring
(`1 ≤ d`) on an a.e. `d`-regular treeing `G` is realized `G.edgeMeasure`-a.e. by an essentially
free pmp action of `(ℤ / 2ℤ)^(*d)` generating `G`. -/
theorem exists_essentiallyFree_coprodZModTwoAction_of_isProperEdgeColoring (G : Graphing J)
    {d : ℕ} (htree : G.IsTreeing) (hreg : G.IsRegular d) (_hd : 1 ≤ d)
    {c : G.graph.EdgeLabeling (Fin d)} (hc : G.IsProperEdgeColoring c) :
    ∃ (_ : MulAction (CoprodZModTwo d) J),
      G.GeneratesByCoprodZModTwo d ∧
      MulAction.IsEssentiallyFree (CoprodZModTwo d) J G.measure ∧
      ∀ i : Fin d, G.edgeMeasure (G.matchingOfGenerator d i ∆ G.matchingOfColor c i) = 0 := by
  classical
  have hpm : ∀ i : Fin d, G.IsPerfectMatching (G.matchingOfColor c i) :=
    fun i ↦ isPerfectMatching_matchingOfColor hreg hc i
  have hP : ∀ᵐ x ∂G.measure, ∀ i : Fin d, ∃! y : J, (x, y) ∈ G.matchingOfColor c i :=
    ae_all_iff.mpr fun i ↦ (hpm i).ae_unique_neighbor
  obtain ⟨X₀, hX₀_meas, hX₀_null, hX₀_prop, hX₀_inv⟩ := saturate_conull_graph_invariant G hP
  have hperm : ∀ i : Fin d, ∃ T : Equiv.Perm J,
      Measurable T ∧ Measurable T.symm ∧ MeasurePreserving T G.measure G.measure ∧
      (∀ x ∈ X₀, (x, T x) ∈ G.matchingOfColor c i) ∧ (∀ x ∉ X₀, T x = x) := fun i ↦
    exists_perm_of_unique_relation G hX₀_meas hX₀_null hX₀_inv
      (hpm i).isBorelEdgeSet.measurableSet (hpm i).isBorelEdgeSet.subset_adjSet
      (fun x hx ↦ hX₀_prop x hx i)
      (fun y hy ↦ by
        obtain ⟨x, hxR, hxu⟩ := hX₀_prop y hy i
        refine ⟨x, swap_mem_matchingOfColor_iff.mp hxR, fun z hz ↦ ?_⟩
        exact hxu z (swap_mem_matchingOfColor_iff.mpr hz))
  let T : Fin d → Equiv.Perm J := fun i ↦ (hperm i).choose
  have hT_meas : ∀ i : Fin d, Measurable (T i) := fun i ↦ (hperm i).choose_spec.1
  have hT_mp : ∀ i : Fin d, MeasurePreserving (T i) G.measure G.measure :=
    fun i ↦ (hperm i).choose_spec.2.2.1
  have hT_mem : ∀ i : Fin d, ∀ x ∈ X₀, (x, T i x) ∈ G.matchingOfColor c i :=
    fun i ↦ (hperm i).choose_spec.2.2.2.1
  have hT_out : ∀ i : Fin d, ∀ x ∉ X₀, T i x = x :=
    fun i ↦ (hperm i).choose_spec.2.2.2.2
  have hT_sq : ∀ i : Fin d, T i * T i = 1 := fun i ↦ by
    ext x
    change T i (T i x) = x
    by_cases hx : x ∈ X₀
    · have hxmem := hT_mem i x hx
      have hTx : T i x ∈ X₀ := hX₀_inv hxmem.1 hx
      have hTTx := hT_mem i (T i x) hTx
      have hback : (T i x, x) ∈ G.matchingOfColor c i := swap_mem_matchingOfColor_iff.mpr hxmem
      obtain ⟨_, _, hu⟩ := hX₀_prop (T i x) hTx i
      exact (hu (T i (T i x)) hTTx).trans (hu x hback).symm
    · have h1 := hT_out i x hx
      rw [h1, h1]
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  let homFun : Fin d → Multiplicative (ZMod 2) → Equiv.Perm J := fun i m ↦
    if Multiplicative.toAdd m = 0 then 1 else T i
  let hom : Fin d → Multiplicative (ZMod 2) →* Equiv.Perm J := fun i ↦
    { toFun := homFun i
      map_one' := by simp [homFun]
      map_mul' := fun a b ↦ by
        dsimp only [homFun]
        rcases hcases (Multiplicative.toAdd a) with ha | ha <;>
        rcases hcases (Multiplicative.toAdd b) with hb | hb <;>
        simp [ha, hb, toAdd_mul, hT_sq i, h2] }
  let act : CoprodZModTwo d →* Equiv.Perm J := Monoid.CoprodI.lift hom
  let instMul : MulAction (CoprodZModTwo d) J := MulAction.compHom J act
  have hsmul_gen : ∀ (i : Fin d) (x : J),
      @HSMul.hSMul (CoprodZModTwo d) J J _ (coprodZModTwoGen i) x = T i x := fun i x ↦ by
    change act (coprodZModTwoGen i) x = T i x
    dsimp only [act]
    rw [coprodZModTwoGen_def, Monoid.CoprodI.lift_of]
    change homFun i (Multiplicative.ofAdd (1 : ZMod 2)) x = T i x
    dsimp only [homFun]
    have h10 : Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h)]
  have hact_prop : ∀ g : CoprodZModTwo d,
      Measurable (fun x : J ↦ @HSMul.hSMul (CoprodZModTwo d) J J _ g x) ∧
      MeasurePreserving (fun x : J ↦ @HSMul.hSMul (CoprodZModTwo d) J J _ g x)
        G.measure G.measure := fun g ↦ by
    induction g using Monoid.CoprodI.induction_on with
    | one => exact ⟨measurable_id, MeasurePreserving.id G.measure⟩
    | of i m =>
      change Measurable (fun x : J ↦ homFun i m x) ∧
        MeasurePreserving (fun x : J ↦ homFun i m x) G.measure G.measure
      dsimp only [homFun]
      split_ifs
      · exact ⟨measurable_id, MeasurePreserving.id G.measure⟩
      · exact ⟨hT_meas i, hT_mp i⟩
    | mul g₁ g₂ ih₁ ih₂ =>
      have heq : (fun x : J ↦ @HSMul.hSMul (CoprodZModTwo d) J J _ (g₁ * g₂) x) =
          (fun x ↦ @HSMul.hSMul (CoprodZModTwo d) J J _ g₁ x) ∘
          (fun x ↦ @HSMul.hSMul (CoprodZModTwo d) J J _ g₂ x) := by
        ext x; simp [mul_smul]
      rw [heq]
      exact ⟨ih₁.1.comp ih₂.1, ih₁.2.comp ih₂.2⟩
  have hgen : @GeneratesByCoprodZModTwo J _ G d instMul := by
    refine ⟨⟨fun g ↦ (hact_prop g).1⟩,
      ⟨fun g _ hA ↦ (hact_prop g).2.measure_preimage hA.nullMeasurableSet⟩, ?_⟩
    filter_upwards [ae_iff.mpr hX₀_null] with x hxX₀ y
    rw [MulAction.schreierGraph_adj]
    refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, ?_⟩
    · let i : Fin d := c.get x y hadj
      refine ⟨coprodZModTwoGen i, ⟨i, rfl⟩, Or.inl ?_⟩
      rw [hsmul_gen]
      obtain ⟨_, _, hu⟩ := hX₀_prop x hxX₀ i
      exact (hu (T i x) (hT_mem i x hxX₀)).trans (hu y ⟨hadj, rfl⟩).symm
    · rintro ⟨hne, s, ⟨i, rfl⟩, h | h⟩
      · rw [hsmul_gen] at h
        rw [← h]
        exact (hT_mem i x hxX₀).1
      · rw [hsmul_gen] at h
        by_cases hyX₀ : y ∈ X₀
        · rw [← h]
          exact (hT_mem i y hyX₀).1.symm
        · rw [hT_out i y hyX₀] at h
          exact False.elim (hne h.symm)
  have hcnt_m : Countable (Multiplicative (ZMod 2)) :=
    Countable.of_equiv (ZMod 2) Multiplicative.toAdd.symm
  have hcnt_word : Countable (Monoid.CoprodI.Word (fun _ : Fin d ↦ Multiplicative (ZMod 2))) :=
    Function.Injective.countable (f := Monoid.CoprodI.Word.toList)
      fun _ _ h ↦ Monoid.CoprodI.Word.ext h
  have hcnt : Countable (CoprodZModTwo d) :=
    Countable.of_equiv _ Monoid.CoprodI.Word.equiv.symm
  have hfree : @MulAction.IsEssentiallyFree (CoprodZModTwo d) J _ _ instMul G.measure := by
    rw [@MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero
      (CoprodZModTwo d) J _ hcnt _ instMul G.measure]
    intro w hw
    let wd := Monoid.CoprodI.Word.equiv w
    have hwd_ne : wd.toList ≠ [] := fun h ↦ hw <| by
      have hw_empty : wd = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext h
      exact (Monoid.CoprodI.Word.equiv.symm_apply_apply w).symm.trans
        (congrArg Monoid.CoprodI.Word.equiv.symm hw_empty)
    let P : List (Equiv.Perm J) := wd.toList.map fun l ↦ T l.fst
    have hP_ne : P ≠ [] := by simp [P, hwd_ne]
    let R := wd.toList.reverse
    let step : Fin P.length → Equiv.Perm J := fun i ↦ P.reverse[i.val]'(by simp)
    have hstep_def : ∀ {j : ℕ} (hj : j < P.length),
        step ⟨j, hj⟩ = T (R[j]'(by simpa [R, P] using hj)).fst := fun hj ↦ by
      dsimp [step, P, R]
      simp only [List.getElem_reverse, List.getElem_map, List.length_map]
    have hmp_step : ∀ k : Fin P.length, MeasurePreserving (step k) G.measure G.measure := fun k ↦ by
      rw [show step k = step ⟨k.val, k.isLt⟩ from rfl, hstep_def k.isLt]
      exact hT_mp _
    have hwalk_X₀ : ∀ x ∈ X₀, ∀ k ≤ P.length, prefixWalk P.length step x k ∈ X₀ := by
      intro x hx k hk
      induction k with
      | zero => exact hx
      | succ k ih =>
        rw [prefixWalk_succ step x hk, hstep_def hk]
        have hkX₀ := ih (by omega)
        exact hX₀_inv (hT_mem _ _ hkX₀).1 hkX₀
    have hadj_step : ∀ x ∈ X₀, ∀ k : Fin P.length,
        G.graph.Adj (prefixWalk P.length step x k.val) (prefixWalk P.length step x (k.val +
            1)) := by
      intro x hx k
      have hkX₀ := hwalk_X₀ x hx k.val k.isLt.le
      rw [prefixWalk_succ step x k.isLt, hstep_def k.isLt]
      exact (hT_mem _ _ hkX₀).1
    have hR_chain : R.IsChain (fun l l' ↦ l.fst ≠ l'.fst) :=
      List.isChain_reverse.mpr (wd.chain_ne.imp fun _ _ h ↦ h.symm)
    have hnb_step : ∀ x ∈ X₀, ∀ k : ℕ, k + 2 ≤ P.length →
        prefixWalk P.length step x k ≠ prefixWalk P.length step x (k + 2) := by
      intro x hx k hk hloop
      have hk_len : k < R.length := by
        simp only [R, P, List.length_reverse, List.length_map] at hk ⊢; omega
      have hk1_len : k + 1 < R.length := by
        simp only [R, P, List.length_reverse, List.length_map] at hk ⊢; omega
      let v := prefixWalk P.length step x k
      let u := prefixWalk P.length step x (k + 1)
      have hvX₀ : v ∈ X₀ := hwalk_X₀ x hx k (by omega)
      have huX₀ : u ∈ X₀ := hwalk_X₀ x hx (k + 1) (by omega)
      have hu_eq : u = T (R[k]'hk_len).fst v := by
        dsimp [u, v]
        rw [prefixWalk_succ step x (by omega : k < P.length), hstep_def (by omega : k < P.length)]
      have hv_eq : v = T (R[k + 1]'hk1_len).fst u := by
        dsimp [u, v]
        rw [hloop, prefixWalk_succ step x (by omega : k + 1 < P.length),
          hstep_def (by omega : k + 1 < P.length)]
      have hmem1 : (v, u) ∈ G.matchingOfColor c (R[k]'hk_len).fst := by
        rw [hu_eq]
        exact hT_mem _ v hvX₀
      have hmem2 : (v, u) ∈ G.matchingOfColor c (R[k + 1]'hk1_len).fst := by
        apply swap_mem_matchingOfColor_iff.mp
        change (u, v) ∈ _
        rw [hv_eq]
        exact hT_mem _ u huX₀
      have hne_idx : (R[k]'hk_len).fst ≠ (R[k + 1]'hk1_len).fst :=
        (List.isChain_iff_getElem.mp hR_chain) k hk1_len
      exact Set.disjoint_left.mp (pairwise_disjoint_matchingOfColor G c hne_idx) hmem1 hmem2
    have hfix_eq : @MulAction.fixedBy (CoprodZModTwo d) J _ instMul w =
        {x : J | P.prod x = x} := by
      ext x
      change act w x = x ↔ P.prod x = x
      have hwact : act w = P.prod := by
        have hw_prod : w = (wd.toList.map fun l ↦
            Monoid.CoprodI.of (M := fun _ : Fin d ↦ Multiplicative (ZMod 2)) l.snd).prod :=
          (Monoid.CoprodI.Word.equiv.symm_apply_apply w).symm
        rw [hw_prod, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun l hl ↦ ?_
        have hl_ne : l.snd ≠ 1 := wd.ne_one l hl
        have hadd_ne : Multiplicative.toAdd l.snd ≠ 0 := fun h ↦
          hl_ne (Multiplicative.toAdd.injective (h.trans toAdd_one.symm))
        dsimp only [Function.comp_apply, act]
        rw [Monoid.CoprodI.lift_of]
        change homFun l.fst l.snd = T l.fst
        dsimp only [homFun]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hadd_ne h)
      rw [hwact]
    rw [hfix_eq]
    exact measure_fixedBy_permList_eq_zero G htree hX₀_null P hP_ne hmp_step hadj_step hnb_step
  refine ⟨instMul, hgen, hfree, fun i ↦ ?_⟩
  refine (ae_eq_edgeMeasure_iff_measure_symmDiff_eq_zero G _ _).mp ?_
  refine ae_edgeMeasure_of_ae_forall_neighbor G ?_
  filter_upwards [ae_iff.mpr hX₀_null] with x hxX₀ y hadj
  rw [mem_matchingOfGenerator_iff, mem_matchingOfColor_iff, hsmul_gen]
  obtain ⟨_, _, hu⟩ := hX₀_prop x hxX₀ i
  refine ⟨fun ⟨_, hT⟩ ↦ ⟨hadj, ?_⟩, fun ⟨_, hcol⟩ ↦ ?_⟩
  · have h2 := (hT_mem i x hxX₀).2
    simp only [hT] at h2
    exact h2
  · exact ⟨hadj, (hu (T i x) (hT_mem i x hxX₀)).trans (hu y ⟨hadj, hcol⟩).symm⟩

/-- **Generator-matching uniqueness under $L^2$-circulation span**: if `3 ≤ d`, `G` is
bipartite on `(B, W)` and generated by an essentially free pmp `(ℤ / 2ℤ)^(*d)`-action whose
generator matching circulations span `G.circulationSubspace`, then every measurable perfect matching
`M` agrees `G.edgeMeasure`-a.e. with a unique generator matching `G.matchingOfGenerator d j`. -/
theorem existsUnique_generator_symmDiff_eq_zero_of_isPerfectMatching (G : Graphing J) {d : ℕ}
    (hd : 3 ≤ d) [MulAction (CoprodZModTwo d) J] (hgen : G.GeneratesByCoprodZModTwo d)
    (hfree : MulAction.IsEssentiallyFree (CoprodZModTwo d) J G.measure) {B W : Set J}
    (hBW : G.IsBipartite B W)
    (hspan : G.circulationSubspace ≤ Submodule.span ℝ (Set.range fun j : Fin d ↦
      (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
        (hgen.isPerfectMatching_matchingOfGenerator hfree j)).toLp
        (G.bipartiteMatchingCirc d B W (G.matchingOfGenerator d j))))
    {M : Set (J × J)} (hM : G.IsPerfectMatching M) :
    ∃! j : Fin d, G.edgeMeasure (M ∆ G.matchingOfGenerator d j) = 0 := by
  classical
  have hreg : G.IsRegular d := hgen.isRegular_of_isEssentiallyFree hfree
  have _ : MeasurableConstSMul (CoprodZModTwo d) J := hgen.measurableConstSMul
  have hd0 : 0 < d := by omega
  let firstGen : J → J → Fin d := fun x y ↦
    if h : ∃ i : Fin d, coprodZModTwoGen i • x = y then
      Fin.find (fun i : Fin d ↦ coprodZModTwoGen i • x = y) h
    else ⟨0, hd0⟩
  have hcomm : ∀ x y : J, firstGen x y = firstGen y x := fun x y ↦ by
    have heq_pred : (fun i : Fin d ↦ coprodZModTwoGen i • x = y) =
        (fun i : Fin d ↦ coprodZModTwoGen i • y = x) := funext fun i ↦ propext ⟨
      fun h ↦ by rw [← h, ← mul_smul, coprodZModTwoGen_sq, one_smul],
      fun h ↦ by rw [← h, ← mul_smul, coprodZModTwoGen_sq, one_smul]⟩
    simp only [firstGen, heq_pred]
  let c : G.graph.EdgeLabeling (Fin d) := fun e ↦ Sym2.lift ⟨firstGen, hcomm⟩ e.val
  have hc_get : ∀ (x y : J) (h : G.graph.Adj x y), c.get x y h = firstGen x y :=
    fun x y _ ↦ rfl
  have hsm : ∀ i : Fin d, MeasurableSet {p : J × J | coprodZModTwoGen i • p.1 = p.2} :=
    fun i ↦ ((measurable_const_smul (coprodZModTwoGen i)).comp
      measurable_fst).measurableSet_eq_of_standardBorel measurable_snd
  have hc_meas : ∀ j : Fin d, MeasurableSet (G.matchingOfColor c j) := fun j ↦ by
    have heq : G.matchingOfColor c j =
        G.graph.adjSet ∩ {p : J × J | firstGen p.1 p.2 = j} := by
      ext p
      simp only [mem_matchingOfColor_iff, Set.mem_inter_iff, SimpleGraph.mem_adjSet,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hadj, hcol⟩ ↦ ⟨hadj, hc_get p.1 p.2 hadj ▸ hcol⟩,
        fun ⟨hadj, hfirst⟩ ↦ ⟨hadj, (hc_get p.1 p.2 hadj).trans hfirst⟩⟩
    rw [heq]
    let S : Fin d → Set (J × J) := fun i ↦ {p : J × J | coprodZModTwoGen i • p.1 = p.2}
    let E : Set (J × J) := S j ∩ ⋂ (i : Fin d) (_ : i < j), (S i)ᶜ
    let N : Set (J × J) := ⋂ i : Fin d, (S i)ᶜ
    have hE_meas : MeasurableSet E := (hsm j).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (hsm i).compl)
    have hN_meas : MeasurableSet N := MeasurableSet.iInter fun i ↦ (hsm i).compl
    have hset_eq : {p : J × J | firstGen p.1 p.2 = j} =
        if j = ⟨0, hd0⟩ then N ∪ E else E := by
      ext p
      simp only [Set.mem_ofPred_eq]
      by_cases hj0 : j = ⟨0, hd0⟩
      · subst hj0
        simp only [↓reduceIte, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, Set.mem_ofPred_eq, S, E, N, firstGen]
        split_ifs with h
        · rw [Fin.find_eq_iff]
          refine ⟨fun ⟨hj, hmin⟩ ↦ Or.inr ⟨hj, fun i hi ↦ hmin i hi⟩, ?_⟩
          rintro (hno | ⟨hj, hmin⟩)
          · obtain ⟨i, hi⟩ := h
            exact False.elim (hno i hi)
          · exact ⟨hj, fun i hi ↦ hmin i hi⟩
        · refine ⟨fun _ ↦ Or.inl fun i hi ↦ h ⟨i, hi⟩, fun _ ↦ rfl⟩
      · simp only [hj0, ↓reduceIte, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_ofPred_eq, S, E, firstGen]
        split_ifs with h
        · rw [Fin.find_eq_iff]
        · refine ⟨fun h0 ↦ False.elim (hj0 h0.symm), fun ⟨hj, _⟩ ↦ False.elim (h ⟨j, hj⟩)⟩
    rw [hset_eq]
    refine G.isBorelGraph.measurableSet_adjSet.inter ?_
    split_ifs <;> [exact hN_meas.union hE_meas; exact hE_meas]
  have hae_good : ∀ᵐ x ∂G.measure, ∀ y : J, (hadj : G.graph.Adj x y) →
      ∀ j : Fin d, c.get x y hadj = j ↔ coprodZModTwoGen j • x = y := by
    filter_upwards [ae_iff.mpr hfree.measure_compl_stabilizer_eq_zero, hgen.ae_adj_iff]
      with x hxstab hxadj y hadj j
    have hex : ∃ i : Fin d, coprodZModTwoGen i • x = y := ((hxadj y).mp hadj).2
    have hspec : coprodZModTwoGen (firstGen x y) • x = y := by
      dsimp only [firstGen]
      rw [dite_eq_left hex]
      exact Fin.find_spec hex
    rw [hc_get x y hadj]
    refine ⟨fun h ↦ h ▸ hspec, fun hj ↦ ?_⟩
    have hmul : ((coprodZModTwoGen (firstGen x y))⁻¹ * coprodZModTwoGen j) • x = x := by
      rw [mul_smul, hj]
      exact inv_smul_eq_iff.mpr hspec.symm
    exact coprodZModTwoGen_injective (eq_of_inv_mul_eq_one (eq_of_stabilizer_bot hxstab hmul))
  have hc_prop : G.IsProperEdgeColoring c := by
    refine ⟨hc_meas, ?_⟩
    filter_upwards [hae_good] with x hx y z hy hz hcol
    have h1 := (hx y hy (c.get x y hy)).mp rfl
    have h2 := (hx z hz (c.get x z hz)).mp rfl
    rw [← h1, ← h2, hcol]
  have heq_sets : ∀ j : Fin d,
      G.edgeMeasure (G.matchingOfGenerator d j ∆ G.matchingOfColor c j) = 0 := fun j ↦ by
    refine (ae_eq_edgeMeasure_iff_measure_symmDiff_eq_zero G _ _).mp ?_
    refine ae_edgeMeasure_of_ae_forall_neighbor G (hae_good.mono fun x hx y hadj ↦ ?_)
    rw [mem_matchingOfGenerator_iff, mem_matchingOfColor_iff]
    exact ⟨fun ⟨_, hy⟩ ↦ ⟨hadj, (hx y hadj j).mpr hy⟩,
      fun ⟨_, hy⟩ ↦ ⟨hadj, (hx y hadj j).mp hy⟩⟩
  have heq_lp : ∀ j : Fin d,
      (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
        (hgen.isPerfectMatching_matchingOfGenerator hfree j)).toLp
        (G.bipartiteMatchingCirc d B W (G.matchingOfGenerator d j)) =
      (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
        (isPerfectMatching_matchingOfColor hreg hc_prop j)).toLp
        (G.bipartiteMatchingCirc d B W (G.matchingOfColor c j)) := fun j ↦ by
    refine Lp.ext ?_
    have hae_mem : ∀ᵐ p ∂G.edgeMeasure,
        p ∈ G.matchingOfGenerator d j ↔ p ∈ G.matchingOfColor c j :=
      (ae_eq_edgeMeasure_iff_measure_symmDiff_eq_zero G _ _).mpr (heq_sets j)
    have hae_circ : G.bipartiteMatchingCirc d B W (G.matchingOfGenerator d j) =ᵐ[G.edgeMeasure]
        G.bipartiteMatchingCirc d B W (G.matchingOfColor c j) :=
      hae_mem.mono fun p hp ↦ by
        simp only [bipartiteMatchingCirc_def]
        by_cases hp1 : p ∈ G.matchingOfGenerator d j
        · have hp2 : p ∈ G.matchingOfColor c j := hp.mp hp1
          simp only [hp1, hp2, ↓reduceIte]
        · have hp2 : p ∉ G.matchingOfColor c j := fun h ↦ hp1 (hp.mpr h)
          simp only [hp1, hp2, ↓reduceIte]
    exact ((memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
      (hgen.isPerfectMatching_matchingOfGenerator hfree j)).coeFn_toLp.trans hae_circ).trans
      (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
        (isPerfectMatching_matchingOfColor hreg hc_prop j)).coeFn_toLp.symm
  have hspan' : G.circulationSubspace ≤ Submodule.span ℝ (Set.range fun j : Fin d ↦
      (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
        (isPerfectMatching_matchingOfColor hreg hc_prop j)).toLp
        (G.bipartiteMatchingCirc d B W (G.matchingOfColor c j))) := by
    have hfun : (fun j : Fin d ↦
        (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
          (hgen.isPerfectMatching_matchingOfGenerator hfree j)).toLp
          (G.bipartiteMatchingCirc d B W (G.matchingOfGenerator d j))) =
        fun j : Fin d ↦
        (memLp_bipartiteMatchingCirc (by omega : 2 ≤ d) hBW
          (isPerfectMatching_matchingOfColor hreg hc_prop j)).toLp
          (G.bipartiteMatchingCirc d B W (G.matchingOfColor c j)) := funext heq_lp
    rwa [← hfun]
  obtain ⟨j₀, hj₀, huniq⟩ :=
    existsUnique_colorClass_symmDiff_eq_zero_of_isPerfectMatching G hd hreg hBW hc_prop hspan' hM
  have hsymm_trans : ∀ {A₁ A₂ A₃ : Set (J × J)}, G.edgeMeasure (A₁ ∆ A₂) = 0 →
      G.edgeMeasure (A₂ ∆ A₃) = 0 → G.edgeMeasure (A₁ ∆ A₃) = 0 := fun {A₁ A₂ A₃} h12 h23 ↦ by
    refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null h12 h23)
    by_cases hp2 : p ∈ A₂ <;> rcases hp with ⟨h1, h3⟩ | ⟨h3, h1⟩
    · exact Or.inr (Or.inl ⟨hp2, h3⟩)
    · exact Or.inl (Or.inr ⟨hp2, h1⟩)
    · exact Or.inl (Or.inl ⟨h1, hp2⟩)
    · exact Or.inr (Or.inr ⟨h3, hp2⟩)
  refine ⟨j₀, hsymm_trans hj₀ (by rw [symmDiff_comm]; exact heq_sets j₀), fun j hj ↦ ?_⟩
  exact huniq j (hsymm_trans hj (heq_sets j))

end Realization

end Graphing

end SimpleGraph

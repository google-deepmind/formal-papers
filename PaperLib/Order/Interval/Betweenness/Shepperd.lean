/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Interval.Betweenness.Quasimetric

import PaperLib.Order.Interval.Betweenness.Linear

/-!
# Shepperd's Pre-Betweenness Theorem and Finite Postulate-Independence Witnesses

Shepperd's theorem (1956) classifying pre-betweenness relations (**A**, **B**, **C**, **D**, **2**)
on arbitrary types: every pre-betweenness is either a full Huntington--Kline betweenness (**A**,
**B**, **C**, **D**, **1**, **2**) or else lives on a four-element carrier isomorphic via `RelIso`
to the $4$-cycle shortest-path metric betweenness `(SimpleGraph.cycleGraph 4).metricBetweenness`.
Consequently, on finite types $V$, pre-betweenness relations correspond up to isomorphism to
`(SimpleGraph.pathGraph (Nat.card V)).metricBetweenness` or (when `Nat.card V = 4`)
`(SimpleGraph.cycleGraph 4).metricBetweenness`, and every finite pre-betweenness is realized as
`G.metricBetweenness` for a preconnected `SimpleGraph V` isomorphic to $P_n$ or $C_4$. We also
construct finite postulate-independence witnesses on `Fin 4` and `Fin 3` separating inner-right
transitivity **2**, four-point splitting **9**, endpoint symmetry **A**, cyclic shift **E**, and
unique lines **B'**.

## Main definitions

- `Order.Betweenness.nonInnerRightTransFin4`: eight-triple ternary relation on `Fin 4` satisfying
  **A**, **B**, **B'**, **C**, **C'**, **D**, and **1** while violating **2** (and **9**).
- `Order.Betweenness.singletonBetweennessFin3`: singleton ternary relation `{(0, 1, 2)}` on `Fin 3`
  satisfying **B**, **C**, **C'**, **D**, **1**, **2**, **3**, and **9** while violating **A**,
  **E**, and **B'**.

## Main results

- `Order.Betweenness.IsPreBetweenness.isBetweenness_or_relIso_cycleGraph_four`,
  `Order.Betweenness.IsPreBetweenness.isBetweenness_of_natCard_ne_four`: Shepperd's dichotomy on
  arbitrary types and automatic promotion to `IsBetweenness` whenever `Nat.card V ≠ 4`.
- `Order.Betweenness.isPreBetweenness_iff_relIso_pathGraph_or_cycleGraph_four`,
  `Order.Betweenness.IsPreBetweenness.exists_simpleGraph_metricBetweenness_eq`: finite metric
  classification and realization of pre-betweenness relations by preconnected simple graphs.

## References

* J. A. H. Shepperd, *Transitivities of Betweenness and Separation and the Definition of
  Betweenness and Separation Groups*, J. London Math. Soc. **s1-31** (1956), no. 2, 240–248,
  doi:10.1112/jlms/s1-31.2.240.
* E. V. Huntington and J. R. Kline, *Sets of Independent Postulates for Betweenness*, Trans. Amer.
  Math. Soc. **18** (1917), 301–325, doi:10.1090/s0002-9947-1917-1501071-5.
* E. V. Huntington, *A New Set of Postulates for Betweenness, with Proof of Complete Independence*,
  Trans. Amer. Math. Soc. **26** (1924), 257–282, doi:10.1090/s0002-9947-1924-1501278-0.
* Guillermo Gamboa Quintero, Martín Matamala, Juan Pablo Peña, *A characterization of locally
  ordered ternary relations in terms of digraphs*, arXiv:2509.11956 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace Order.Betweenness

section ShepperdTheorem

private def isCycleFour {V : Type*} (r : V → V → V → Prop) (a b c d : V) : Prop :=
  r a b c ∧ r b c d ∧ r c d a ∧ r d a b

private lemma isCycleFour_rot {V : Type*} {r : V → V → V → Prop} {a b c d : V}
    (hc : isCycleFour r a b c d) : isCycleFour r b c d a :=
  ⟨hc.2.1, hc.2.2.1, hc.2.2.2, hc.1⟩

private lemma isCycleFour_refl_ac {V : Type*} {r : V → V → V → Prop} (hr : IsPreBetweenness r)
    {a b c d : V} (hc : isCycleFour r a b c d) : isCycleFour r c b a d :=
  ⟨hr.isSymmetricEnds hc.1, hr.isSymmetricEnds hc.2.2.2,
    hr.isSymmetricEnds hc.2.2.1, hr.isSymmetricEnds hc.2.1⟩

private lemma isCycleFour_refl_ab {V : Type*} {r : V → V → V → Prop} (hr : IsPreBetweenness r)
    {a b c d : V} (hc : isCycleFour r a b c d) : isCycleFour r b a d c :=
  isCycleFour_rot (isCycleFour_refl_ac hr hc)

private lemma isCycleFour_of_not_outer_trans {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) {a b c d : V} (habc : r a b c) (hbcd : r b c d)
    (hnabd : ¬ r a b d) : isCycleFour r a b c d := by
  have hab : a ≠ b := hr.isStrictTriple.ne_left habc
  have hac : a ≠ c := hr.isStrictTriple.ne_ends habc
  have hcd : c ≠ d := hr.isStrictTriple.ne_right hbcd
  have hbd : b ≠ d := hr.isStrictTriple.ne_ends hbcd
  have had : a ≠ d := by
    rintro rfl
    exact hr.isRightAsymm habc (hr.isSymmetricEnds hbcd)
  have hdab : r d a b := by
    rcases hr.trichotomy hab hbd had with habd | hbad | hadb
    · exact (hnabd habd).elim
    · exact hr.isSymmetricEnds hbad
    · exact (hr.isLeftAsymm hbcd (hr.isSymmetricEnds (hr.isInnerShiftTrans habc hadb))).elim
  have hcda : r c d a := by
    rcases hr.trichotomy hac hcd had with hacd | hcad | hadc
    · exact (hnabd (hr.isInnerLeftTrans hacd habc)).elim
    · exact (hr.isRightAsymm habc
        (hr.isInnerShiftTrans (hr.isSymmetricEnds hbcd) (hr.isSymmetricEnds hcad))).elim
    · exact hr.isSymmetricEnds hadc
  exact ⟨habc, hbcd, hcda, hdab⟩

private lemma isCycleFour_not_outside_diag {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) {a b c d x : V} (hc : isCycleFour r a b c d)
    (hxb : x ≠ b) (hxd : x ≠ d) : ¬ r x a c := by
  intro hxac
  have hxab : r x a b := hr.isInnerRightTrans hxac hc.1
  have hxad : r x a d := hr.isInnerRightTrans hxac (hr.isSymmetricEnds hc.2.2.1)
  have hbd : b ≠ d := hr.isStrictTriple.ne_ends hc.2.1
  rcases hr.trichotomy hxb hbd hxd with hxbd | hbxd | hxdb
  · exact hr.isLeftAsymm (hr.isSymmetricEnds hc.2.2.2) (hr.isInnerShiftTrans hxbd hxab)
  · exact hr.isLeftAsymm hxad (hr.isInnerShiftTrans hbxd (hr.isSymmetricEnds hxab))
  · exact hr.isLeftAsymm hc.2.2.2 (hr.isInnerShiftTrans hxdb hxad)

private lemma isCycleFour_diag_between {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) {a b c d x : V} (hc : isCycleFour r a b c d)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) : r a x c := by
  have hac : a ≠ c := hr.isStrictTriple.ne_ends hc.1
  rcases hr.trichotomy hxa.symm hxc hac with haxc | hxac | hacx
  · exact haxc
  · exact (isCycleFour_not_outside_diag hr hc hxb hxd hxac).elim
  · exact (isCycleFour_not_outside_diag hr (isCycleFour_refl_ac hr hc) hxb hxd
      (hr.isSymmetricEnds hacx)).elim

private lemma isCycleFour_not_outside_edge {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) {a b c d x : V} (hc : isCycleFour r a b c d)
    (hxb : x ≠ b) (hxc : x ≠ c) (haxc : r a x c) (hbxd : r b x d) : ¬ r x a b := by
  intro hxab
  have haxd : r a x d := hr.isInnerShiftTrans hbxd (hr.isSymmetricEnds hxab)
  have hxdc : r x d c := hr.isInnerShiftTrans (hr.isSymmetricEnds hc.2.2.1) haxd
  have hbc : b ≠ c := hr.isStrictTriple.ne_right hc.1
  rcases hr.trichotomy hxb.symm hxc hbc with hbxc | hxbc | hbcx
  · exact hr.isRightAsymm hxab (hr.isSymmetricEnds (hr.isInnerRightTrans hc.1 hbxc))
  · exact hr.isLeftAsymm hxab (hr.isInnerRightTrans haxc hxbc)
  · exact hr.isRightAsymm hbxd
      (hr.isSymmetricEnds (hr.isInnerLeftTrans (hr.isSymmetricEnds hbcx) hxdc))

private lemma isCycleFour_not_inside_edge {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) {a b c d x : V} (hc : isCycleFour r a b c d)
    (hxc : x ≠ c) (hxd : x ≠ d) (haxc : r a x c) (hbxd : r b x d) : ¬ r a x b := by
  intro haxb
  have hxbc : r x b c := hr.isInnerShiftTrans hc.1 haxb
  have hxad : r x a d := hr.isSymmetricEnds (hr.isInnerRightTrans hc.2.2.2 haxb)
  have hcd : c ≠ d := hr.isStrictTriple.ne_right hc.2.1
  rcases hr.trichotomy hxc.symm hxd hcd with hcxd | hxcd | hcdx
  · exact hr.isRightAsymm hxbc (hr.isSymmetricEnds (hr.isInnerRightTrans hc.2.1 hcxd))
  · exact hr.isLeftAsymm hbxd (hr.isInnerLeftTrans hxcd hxbc)
  · exact hr.isLeftAsymm haxc (hr.isInnerLeftTrans (hr.isSymmetricEnds hcdx) hxad)

private lemma isCycleFour_cover {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) {a b c d : V} (hc : isCycleFour r a b c d) (x : V) :
    x = a ∨ x = b ∨ x = c ∨ x = d := by
  rcases eq_or_ne x a with rfl | hxa; · exact Or.inl rfl
  rcases eq_or_ne x b with rfl | hxb; · exact Or.inr (Or.inl rfl)
  rcases eq_or_ne x c with rfl | hxc; · exact Or.inr (Or.inr (Or.inl rfl))
  rcases eq_or_ne x d with rfl | hxd; · exact Or.inr (Or.inr (Or.inr rfl))
  have haxc : r a x c := isCycleFour_diag_between hr hc hxa hxb hxc hxd
  have hbxd : r b x d := isCycleFour_diag_between hr (isCycleFour_rot hc) hxb hxc hxd hxa
  have hab : a ≠ b := hr.isStrictTriple.ne_left hc.1
  rcases hr.trichotomy hxa.symm hxb hab with haxb | hxab | habx
  · exact (isCycleFour_not_inside_edge hr hc hxc hxd haxc hbxd haxb).elim
  · exact (isCycleFour_not_outside_edge hr hc hxb hxc haxc hbxd hxab).elim
  · exact (isCycleFour_not_outside_edge hr (isCycleFour_refl_ab hr hc) hxa hxd hbxd haxc
      (hr.isSymmetricEnds habx)).elim

private def cycleFourFun {V : Type*} (a b c d : V) : Fin 4 → V
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

private lemma cycleFourFun_bijective {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) {a b c d : V} (hc : isCycleFour r a b c d) :
    Function.Bijective (cycleFourFun a b c d) := by
  have hab : a ≠ b := hr.isStrictTriple.ne_left hc.1
  have hbc : b ≠ c := hr.isStrictTriple.ne_right hc.1
  have hac : a ≠ c := hr.isStrictTriple.ne_ends hc.1
  have hcd : c ≠ d := hr.isStrictTriple.ne_right hc.2.1
  have hbd : b ≠ d := hr.isStrictTriple.ne_ends hc.2.1
  have had : a ≠ d := (hr.isStrictTriple.ne_left hc.2.2.2).symm
  refine ⟨fun i j hij ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp [cycleFourFun] at hij
    all_goals first | rfl | exact absurd hij ‹_› | exact absurd hij.symm ‹_›
  · rcases isCycleFour_cover hr hc x with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private noncomputable def relIsoOfCycleFour {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) {a b c d : V} (hc : isCycleFour r a b c d) :
    RelIso (SimpleGraph.cycleGraph 4).metricBetweenness r where
  toEquiv := Equiv.ofBijective (cycleFourFun a b c d) (cycleFourFun_bijective hr hc)
  map_rel_iff' {i j k} := by
    let f := cycleFourFun a b c d
    change r (f i) (f j) (f k) ↔ (SimpleGraph.cycleGraph 4).metricBetweenness i j k
    have himp : ∀ ⦃u v w : Fin 4⦄,
        (SimpleGraph.cycleGraph 4).metricBetweenness u v w → r (f u) (f v) (f w) := by
      intro u v w huvw
      have hmem := SimpleGraph.metricBetweenness_cycleGraph_four_iff.mp huvw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact hc.1
      · exact hr.isSymmetricEnds hc.1
      · exact hr.isSymmetricEnds hc.2.2.1
      · exact hc.2.2.1
      · exact hr.isSymmetricEnds hc.2.2.2
      · exact hc.2.2.2
      · exact hc.2.1
      · exact hr.isSymmetricEnds hc.2.1
    refine ⟨fun h ↦ ?_, fun h ↦ himp h⟩
    have hij : i ≠ j := fun e ↦ hr.isStrictTriple.ne_left h (congrArg f e)
    have hjk : j ≠ k := fun e ↦ hr.isStrictTriple.ne_right h (congrArg f e)
    have hik : i ≠ k := fun e ↦ hr.isStrictTriple.ne_ends h (congrArg f e)
    rcases SimpleGraph.isPreBetweenness_metricBetweenness_cycleGraph_four.trichotomy hij hjk hik
      with h₂ | h₂ | h₂
    · exact h₂
    · exact (hr.isLeftAsymm h (himp h₂)).elim
    · exact (hr.isRightAsymm h (himp h₂)).elim

/-- Shepperd's pre-betweenness theorem: every pre-betweenness (**A**, **B**, **C**, **D**, **2**)
on an arbitrary type $V$ is either a full betweenness (**A**, **B**, **C**, **D**, **1**, **2**)
or else `Nat.card V = 4` and $r$ is isomorphic via `RelIso` to the $4$-cycle metric betweenness
`(SimpleGraph.cycleGraph 4).metricBetweenness`. -/
theorem IsPreBetweenness.isBetweenness_or_relIso_cycleGraph_four {V : Type*}
    {r : V → V → V → Prop} (hr : IsPreBetweenness r) :
    IsBetweenness r ∨
      (Nat.card V = 4 ∧ Nonempty (RelIso r (SimpleGraph.cycleGraph 4).metricBetweenness)) := by
  by_cases houter : IsOuterTrans r
  · exact Or.inl ⟨hr.isSymmetricEnds, hr.isTripleTotal, hr.isRightAsymm, hr.isStrictTriple,
      houter, hr.isInnerRightTrans⟩
  · rw [isOuterTrans_iff] at houter
    push Not at houter
    obtain ⟨a, b, c, d, habc, hbcd, hnabd⟩ := houter
    have hc := isCycleFour_of_not_outer_trans hr habc hbcd hnabd
    let e := (relIsoOfCycleFour hr hc).symm
    exact Or.inr ⟨(Nat.card_congr e.toEquiv).trans (Nat.card_fin 4), ⟨e⟩⟩

/-- Every pre-betweenness on a type $V$ with `Nat.card V ≠ 4` (including all infinite types, where
`Nat.card V = 0`, and all finite types of size $\neq 4$) is automatically a full betweenness. -/
theorem IsPreBetweenness.isBetweenness_of_natCard_ne_four {V : Type*} {r : V → V → V → Prop}
    (hr : IsPreBetweenness r) (hcard : Nat.card V ≠ 4) : IsBetweenness r :=
  hr.isBetweenness_or_relIso_cycleGraph_four.resolve_right fun h ↦ hcard h.1

private lemma metricBetweenness_pathGraph_eq_strictOrderBetweenness (n : ℕ) :
    (SimpleGraph.pathGraph n).metricBetweenness =
      strictOrderBetweenness (V := Fin n) (· < ·) := by
  ext i j k
  rw [SimpleGraph.metricBetweenness_pathGraph_iff, strictOrderBetweenness_iff]

/-- Finite classification of pre-betweenness relations: on a finite type $V$, a ternary relation
$r$ satisfies `IsPreBetweenness r` if and only if $r$ is isomorphic via `RelIso` either to
`(SimpleGraph.pathGraph (Nat.card V)).metricBetweenness` or (when `Nat.card V = 4`) to
`(SimpleGraph.cycleGraph 4).metricBetweenness`. -/
theorem isPreBetweenness_iff_relIso_pathGraph_or_cycleGraph_four {V : Type*} [Finite V]
    {r : V → V → V → Prop} :
    IsPreBetweenness r ↔
      Nonempty (RelIso r (SimpleGraph.pathGraph (Nat.card V)).metricBetweenness) ∨
        (Nat.card V = 4 ∧ Nonempty (RelIso r (SimpleGraph.cycleGraph 4).metricBetweenness)) := by
  refine ⟨fun hr ↦ ?_, ?_⟩
  · rcases hr.isBetweenness_or_relIso_cycleGraph_four with hbtw | hcyc
    · obtain ⟨e⟩ := hbtw.exists_fin_relIso
      rw [← metricBetweenness_pathGraph_eq_strictOrderBetweenness] at e
      exact Or.inl ⟨e⟩
    · exact Or.inr hcyc
  · rintro (h | ⟨-, h⟩)
    · obtain ⟨e⟩ := h
      exact e.isPreBetweenness_iff.mpr
        (SimpleGraph.isBetweenness_metricBetweenness_pathGraph (Nat.card V)).isPreBetweenness
    · obtain ⟨e⟩ := h
      exact e.isPreBetweenness_iff.mpr
        SimpleGraph.isPreBetweenness_metricBetweenness_cycleGraph_four

private lemma exists_simpleGraph_of_relIso_metricBetweenness {V W : Type*}
    {r : V → V → V → Prop} {H : SimpleGraph W} (hH : H.Preconnected)
    (e : RelIso r H.metricBetweenness) :
    ∃ G : SimpleGraph V, G.Preconnected ∧ Nonempty (G ≃g H) ∧ r = G.metricBetweenness := by
  let G : SimpleGraph V := H.comap e.toEquiv
  let iso : G ≃g H := SimpleGraph.Iso.comap e.toEquiv H
  refine ⟨G, iso.preconnected_iff.mpr hH, ⟨iso⟩, ?_⟩
  ext a b c
  exact e.map_rel_iff.symm.trans iso.relIsoMetricBetweenness.map_rel_iff

/-- Every pre-betweenness $r$ on a finite type $V$ is realized as `G.metricBetweenness` for some
preconnected simple graph $G$ on $V$ isomorphic either to `SimpleGraph.pathGraph (Nat.card V)` or
(when `Nat.card V = 4`) to `SimpleGraph.cycleGraph 4`. -/
theorem IsPreBetweenness.exists_simpleGraph_metricBetweenness_eq {V : Type*} [Finite V]
    {r : V → V → V → Prop} (hr : IsPreBetweenness r) :
    ∃ G : SimpleGraph V, G.Preconnected ∧
      (Nonempty (G ≃g SimpleGraph.pathGraph (Nat.card V)) ∨
        (Nat.card V = 4 ∧ Nonempty (G ≃g SimpleGraph.cycleGraph 4))) ∧
      r = G.metricBetweenness := by
  rcases isPreBetweenness_iff_relIso_pathGraph_or_cycleGraph_four.mp hr with h | ⟨hcard, h⟩
  · obtain ⟨e⟩ := h
    obtain ⟨G, hpre, hiso, hreq⟩ :=
      exists_simpleGraph_of_relIso_metricBetweenness
        (SimpleGraph.preconnected_pathGraph (Nat.card V)) e
    exact ⟨G, hpre, Or.inl hiso, hreq⟩
  · obtain ⟨e⟩ := h
    obtain ⟨G, hpre, hiso, hreq⟩ :=
      exists_simpleGraph_of_relIso_metricBetweenness SimpleGraph.preconnected_cycleGraph e
    exact ⟨G, hpre, Or.inr ⟨hcard, hiso⟩, hreq⟩

end ShepperdTheorem

section PostulateIndependenceWitnesses

/-- Eight-triple ternary relation on `Fin 4` witnessing the independence of inner-right
transitivity **2** (`IsInnerRightTrans`) from postulates **A**, **B**, **B'**, **C**, **C'**,
**D**, and **1**:
`{(1, 0, 2), (2, 0, 1), (1, 0, 3), (3, 0, 1), (2, 0, 3), (3, 0, 2), (2, 1, 3), (3, 1, 2)}`. -/
@[expose]
def nonInnerRightTransFin4 (a b c : Fin 4) : Prop :=
  (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (2, 0, 1) ∨
  (a, b, c) = (1, 0, 3) ∨ (a, b, c) = (3, 0, 1) ∨
  (a, b, c) = (2, 0, 3) ∨ (a, b, c) = (3, 0, 2) ∨
  (a, b, c) = (2, 1, 3) ∨ (a, b, c) = (3, 1, 2)

/-- Explicit unfolding of `nonInnerRightTransFin4` as an eight-triple disjunction on `Fin 4`. -/
lemma nonInnerRightTransFin4_def :
    nonInnerRightTransFin4 = fun a b c : Fin 4 ↦
      (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (2, 0, 1) ∨
      (a, b, c) = (1, 0, 3) ∨ (a, b, c) = (3, 0, 1) ∨
      (a, b, c) = (2, 0, 3) ∨ (a, b, c) = (3, 0, 2) ∨
      (a, b, c) = (2, 1, 3) ∨ (a, b, c) = (3, 1, 2) := rfl

/-- Characterization of `nonInnerRightTransFin4 a b c` by explicit tuple membership. -/
@[simp, grind =]
lemma nonInnerRightTransFin4_iff {a b c : Fin 4} :
    nonInnerRightTransFin4 a b c ↔
      (a, b, c) = (1, 0, 2) ∨ (a, b, c) = (2, 0, 1) ∨
      (a, b, c) = (1, 0, 3) ∨ (a, b, c) = (3, 0, 1) ∨
      (a, b, c) = (2, 0, 3) ∨ (a, b, c) = (3, 0, 2) ∨
      (a, b, c) = (2, 1, 3) ∨ (a, b, c) = (3, 1, 2) := Iff.rfl

/-- `nonInnerRightTransFin4` satisfies endpoint symmetry **A** (`IsSymmetricEnds`). -/
theorem isSymmetricEnds_nonInnerRightTransFin4 : IsSymmetricEnds nonInnerRightTransFin4 := by
  rw [isSymmetricEnds_iff]
  intro a b c h
  rw [nonInnerRightTransFin4_iff] at h ⊢
  rcases h with h | h | h | h | h | h | h | h <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      decide

instance instDecidableNonInnerRightTransFin4 (a b c : Fin 4) :
    Decidable (nonInnerRightTransFin4 a b c) := by
  rw [nonInnerRightTransFin4_iff]
  infer_instance

/-- `nonInnerRightTransFin4` satisfies triple totality **B** (`IsTripleTotal`). -/
theorem isTripleTotal_nonInnerRightTransFin4 : IsTripleTotal nonInnerRightTransFin4 := by
  rw [isTripleTotal_iff]
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- `nonInnerRightTransFin4` has a unique Chen--Chvátal line **B'** (`HasUniqueLine`). -/
theorem hasUniqueLine_nonInnerRightTransFin4 : HasUniqueLine nonInnerRightTransFin4 :=
  isTripleTotal_nonInnerRightTransFin4.hasUniqueLine_of_isSymmetricEnds
    isSymmetricEnds_nonInnerRightTransFin4

/-- `nonInnerRightTransFin4` satisfies right asymmetry **C** (`IsRightAsymm`). -/
theorem isRightAsymm_nonInnerRightTransFin4 : IsRightAsymm nonInnerRightTransFin4 := by
  rw [isRightAsymm_iff]
  intro a b c h
  rw [nonInnerRightTransFin4_iff] at h ⊢
  rcases h with h | h | h | h | h | h | h | h <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      decide

/-- `nonInnerRightTransFin4` satisfies left asymmetry **C'** (`IsLeftAsymm`). -/
theorem isLeftAsymm_nonInnerRightTransFin4 : IsLeftAsymm nonInnerRightTransFin4 :=
  fun _ _ _ habc hbac ↦
    isRightAsymm_nonInnerRightTransFin4
      (isSymmetricEnds_nonInnerRightTransFin4 habc)
      (isSymmetricEnds_nonInnerRightTransFin4 hbac)

/-- `nonInnerRightTransFin4` satisfies strictness **D** (`IsStrictTriple`). -/
theorem isStrictTriple_nonInnerRightTransFin4 : IsStrictTriple nonInnerRightTransFin4 := by
  rw [isStrictTriple_iff]
  intro a b c h
  rw [nonInnerRightTransFin4_iff] at h
  rcases h with h | h | h | h | h | h | h | h <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      decide

/-- `nonInnerRightTransFin4` satisfies outer transitivity **1** (`IsOuterTrans`). -/
theorem isOuterTrans_nonInnerRightTransFin4 : IsOuterTrans nonInnerRightTransFin4 := by
  rw [isOuterTrans_iff]
  intro a b c x habc hbcx
  rw [nonInnerRightTransFin4_iff] at habc hbcx ⊢
  rcases habc with h | h | h | h | h | h | h | h <;>
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      fin_cases x <;> revert hbcx <;> decide

/-- `nonInnerRightTransFin4` violates inner-right transitivity **2** (`¬ IsInnerRightTrans`):
both `(2, 1, 3)` and `(1, 0, 3)` belong to `nonInnerRightTransFin4`, whereas `(2, 1, 0)` does
not. -/
theorem not_isInnerRightTrans_nonInnerRightTransFin4 :
    ¬ IsInnerRightTrans nonInnerRightTransFin4 := by
  intro h
  have h213 : nonInnerRightTransFin4 2 1 3 := by rw [nonInnerRightTransFin4_iff]; decide
  have h103 : nonInnerRightTransFin4 1 0 3 := by rw [nonInnerRightTransFin4_iff]; decide
  have hnot210 : ¬ nonInnerRightTransFin4 2 1 0 := by rw [nonInnerRightTransFin4_iff]; decide
  exact hnot210 (h.inner_right_trans h213 h103)

/-- `nonInnerRightTransFin4` violates four-point splitting **9** (`¬ IsPointSplit`). -/
theorem not_isPointSplit_nonInnerRightTransFin4 : ¬ IsPointSplit nonInnerRightTransFin4 := by
  intro hp
  have hbtw : IsBetweenness nonInnerRightTransFin4 :=
    isBetweenness_iff_isPointSplit.mpr
      ⟨isSymmetricEnds_nonInnerRightTransFin4, isTripleTotal_nonInnerRightTransFin4,
        isRightAsymm_nonInnerRightTransFin4, isStrictTriple_nonInnerRightTransFin4, hp⟩
  exact not_isInnerRightTrans_nonInnerRightTransFin4 hbtw.isInnerRightTrans

/-- Singleton ternary relation `{(0, 1, 2)}` on `Fin 3` witnessing the independence of endpoint
symmetry **A** (`IsSymmetricEnds`), cyclic shift **E** (`IsCyclicShift`), and unique lines **B'**
(`HasUniqueLine`) from postulates **B**, **C**, **C'**, **D**, **1**, **2**, **3**, and **9**. -/
@[expose]
def singletonBetweennessFin3 (a b c : Fin 3) : Prop :=
  (a, b, c) = (0, 1, 2)

/-- Explicit unfolding of `singletonBetweennessFin3` as `(a, b, c) = (0, 1, 2)`. -/
lemma singletonBetweennessFin3_def :
    singletonBetweennessFin3 = fun a b c : Fin 3 ↦ (a, b, c) = (0, 1, 2) := rfl

/-- Characterization of `singletonBetweennessFin3 a b c` as `(a, b, c) = (0, 1, 2)`. -/
@[simp, grind =]
lemma singletonBetweennessFin3_iff {a b c : Fin 3} :
    singletonBetweennessFin3 a b c ↔ (a, b, c) = (0, 1, 2) := Iff.rfl

instance instDecidableSingletonBetweennessFin3 (a b c : Fin 3) :
    Decidable (singletonBetweennessFin3 a b c) := by
  rw [singletonBetweennessFin3_iff]
  infer_instance

/-- `singletonBetweennessFin3` satisfies triple totality **B** (`IsTripleTotal`). -/
theorem isTripleTotal_singletonBetweennessFin3 : IsTripleTotal singletonBetweennessFin3 := by
  rw [isTripleTotal_iff]
  intro a b c hab hbc hac
  simp only [singletonBetweennessFin3_iff]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> revert hab hbc hac <;> decide

/-- `singletonBetweennessFin3` satisfies right asymmetry **C** (`IsRightAsymm`). -/
theorem isRightAsymm_singletonBetweennessFin3 : IsRightAsymm singletonBetweennessFin3 := by
  rw [isRightAsymm_iff]
  intro a b c h
  rw [singletonBetweennessFin3_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rw [singletonBetweennessFin3_iff]
  decide

/-- `singletonBetweennessFin3` satisfies left asymmetry **C'** (`IsLeftAsymm`). -/
theorem isLeftAsymm_singletonBetweennessFin3 : IsLeftAsymm singletonBetweennessFin3 := by
  rw [isLeftAsymm_iff]
  intro a b c h
  rw [singletonBetweennessFin3_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rw [singletonBetweennessFin3_iff]
  decide

/-- `singletonBetweennessFin3` satisfies strictness **D** (`IsStrictTriple`). -/
theorem isStrictTriple_singletonBetweennessFin3 : IsStrictTriple singletonBetweennessFin3 := by
  rw [isStrictTriple_iff]
  intro a b c h
  rw [singletonBetweennessFin3_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  decide

/-- `singletonBetweennessFin3` satisfies outer transitivity **1** (`IsOuterTrans`). -/
theorem isOuterTrans_singletonBetweennessFin3 : IsOuterTrans singletonBetweennessFin3 := by
  rw [isOuterTrans_iff]
  intro a b c x habc hbcx
  rw [singletonBetweennessFin3_iff, Prod.mk.injEq] at habc hbcx
  rcases habc with ⟨rfl, rfl, rfl⟩
  exact absurd hbcx.1 (by decide)

/-- `singletonBetweennessFin3` satisfies inner-right transitivity **2** (`IsInnerRightTrans`). -/
theorem isInnerRightTrans_singletonBetweennessFin3 :
    IsInnerRightTrans singletonBetweennessFin3 := by
  rw [isInnerRightTrans_iff]
  intro a b c x habc hbxc
  rw [singletonBetweennessFin3_iff, Prod.mk.injEq] at habc hbxc
  rcases habc with ⟨rfl, rfl, rfl⟩
  exact absurd hbxc.1 (by decide)

/-- `singletonBetweennessFin3` satisfies inner-middle transitivity **3** (`IsInnerMidTrans`). -/
theorem isInnerMidTrans_singletonBetweennessFin3 : IsInnerMidTrans singletonBetweennessFin3 := by
  rw [isInnerMidTrans_iff]
  intro a b c x habc hbxc
  rw [singletonBetweennessFin3_iff, Prod.mk.injEq] at habc hbxc
  rcases habc with ⟨rfl, rfl, rfl⟩
  exact absurd hbxc.1 (by decide)

/-- `singletonBetweennessFin3` satisfies four-point splitting **9** (`IsPointSplit`). -/
theorem isPointSplit_singletonBetweennessFin3 : IsPointSplit singletonBetweennessFin3 := by
  rw [isPointSplit_iff]
  intro a b c x hxb habc
  rw [singletonBetweennessFin3_iff, Prod.mk.injEq] at habc
  rcases habc with ⟨rfl, rfl, rfl⟩
  simp only [singletonBetweennessFin3_iff]
  fin_cases x <;> revert hxb <;> decide

/-- `singletonBetweennessFin3` violates endpoint symmetry **A** (`¬ IsSymmetricEnds`). -/
theorem not_isSymmetricEnds_singletonBetweennessFin3 :
    ¬ IsSymmetricEnds singletonBetweennessFin3 := by
  intro h
  have h012 : singletonBetweennessFin3 0 1 2 := rfl
  have hnot210 : ¬ singletonBetweennessFin3 2 1 0 := by rw [singletonBetweennessFin3_iff]; decide
  exact hnot210 (h.symm h012)

/-- `singletonBetweennessFin3` violates cyclic shift **E** (`¬ IsCyclicShift`). -/
theorem not_isCyclicShift_singletonBetweennessFin3 :
    ¬ IsCyclicShift singletonBetweennessFin3 := by
  intro h
  have h012 : singletonBetweennessFin3 0 1 2 := rfl
  have hnot120 : ¬ singletonBetweennessFin3 1 2 0 := by rw [singletonBetweennessFin3_iff]; decide
  exact hnot120 (h.cyclic_left h012)

/-- On `singletonBetweennessFin3`, the directed Chen--Chvátal line $\overrightarrow{10}$ equals
`{0, 1}`, omitting `2`. -/
theorem line_singletonBetweennessFin3_one_zero :
    line singletonBetweennessFin3 1 0 = {0, 1} := by
  ext x
  simp only [mem_line_iff, singletonBetweennessFin3_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> decide

/-- `singletonBetweennessFin3` violates unique lines **B'** (`¬ HasUniqueLine`): the directed line
`line singletonBetweennessFin3 1 0` equals `{0, 1}` rather than `Set.univ`. -/
theorem not_hasUniqueLine_singletonBetweennessFin3 :
    ¬ HasUniqueLine singletonBetweennessFin3 := by
  intro h
  have hmem : (2 : Fin 3) ∈ line singletonBetweennessFin3 1 0 := h.mem_line (by decide) 2
  rw [line_singletonBetweennessFin3_one_zero] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  revert hmem
  decide

end PostulateIndependenceWitnesses

end Order.Betweenness

end

module

public import Mathlib.Data.Set.Card

/-!
# Axiomatic Pseudometric Betweenness, Compatible Linear Orders, and Degenerate Triangles

Axiomatic theory of *pseudometric betweenness* (Menger 1928; Chvátal 2004; Beaudou et al. 2013) on
arbitrary types `V`:

1. **Axioms and derived transitivity/asymmetry laws**: `Metric.IsPseudometricBetweenness`, outer
   symmetry `symm_iff`, irreflexivity on repeated entries, right-swap asymmetry `not_swap_right`,
   and Menger's inner four-point transitivity laws `inner_left` and `inner_right`.
2. **Degenerate three-point sets and compatible linear orders**: `Metric.IsDegenerateFor` with
   `IsDegenerateFor.ncard_eq_three` and `isDegenerateFor_triple_iff`;
   `Metric.IsBetweennessLinearOrder` with `Metric.reverseLinearOrder`,
   `IsBetweennessLinearOrder.reverseLinearOrder`, `IsBetweennessLinearOrder.isDegenerateFor`,
   betweenness characterization `IsBetweennessLinearOrder.rel_iff`, four-point rank agreement
   `IsBetweennessLinearOrder.lt_iff_on_four`, four-cycle obstruction
   `not_exists_isBetweennessLinearOrder_of_isBetweennessFourCycle`, and small-cardinality existence
   `exists_isBetweennessLinearOrder_of_card_le_three`.
3. **Four-point chain-or-cycle dichotomy, five-point cycle elimination, and pseudometric
   Richmond–Richmond**: `Metric.IsBetweennessFourChain`, `Metric.IsBetweennessFourCycle`,
   `isBetweennessFourChain_or_cycle_of_isDegenerateFor`, `not_isBetweennessFourCycle_of_fifth`, and
   `Metric.exists_isBetweennessLinearOrder_of_forall_isDegenerateFor` (for `5 ≤ ENat.card V`,
   finite or infinite) together with `[Fintype V]` specialization
   `Metric.exists_isBetweennessLinearOrder_of_fintype`.
4. **Six-point 19-of-20 degenerate triangle theorem**:
   `Metric.forall_isDegenerateFor_of_card_eq_six` proving Chvátal and Kantor's theorem (2022) in
   full pseudometric generality.

## Main declarations

* `Metric.IsPseudometricBetweenness`, `Metric.IsPseudometricBetweenness.symm_iff`,
  `Metric.IsPseudometricBetweenness.not_swap_right`,
  `Metric.IsPseudometricBetweenness.inner_left`,
  `Metric.IsPseudometricBetweenness.inner_right`.
* `Metric.IsDegenerateFor`, `Metric.isDegenerateFor_def`,
  `Metric.IsDegenerateFor.ncard_eq_three`, `Metric.isDegenerateFor_triple_iff`.
* `Metric.IsBetweennessFourChain`, `Metric.IsBetweennessFourCycle`,
  `Metric.isBetweennessFourChain_or_cycle_of_isDegenerateFor`,
  `Metric.not_isBetweennessFourCycle_of_fifth`.
* `Metric.IsBetweennessLinearOrder`, `Metric.isBetweennessLinearOrder_def`,
  `Metric.reverseLinearOrder`, `Metric.IsBetweennessLinearOrder.reverseLinearOrder`,
  `Metric.IsBetweennessLinearOrder.isDegenerateFor`,
  `Metric.IsBetweennessLinearOrder.rel_iff`,
  `Metric.IsBetweennessLinearOrder.lt_iff_on_four`,
  `Metric.not_exists_isBetweennessLinearOrder_of_isBetweennessFourCycle`,
  `Metric.exists_isBetweennessLinearOrder_of_card_le_three`.
* `Metric.exists_isBetweennessLinearOrder_of_forall_isDegenerateFor`,
  `Metric.exists_isBetweennessLinearOrder_of_fintype`,
  `Metric.forall_isDegenerateFor_of_card_eq_six`.

## References

* Vašek Chvátal, Ida Kantor, *Metric spaces in which many triangles are degenerate*,
  arXiv:2209.14361 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Metric

section Axioms

/-- Axiomatic *pseudometric betweenness* (Menger 1928; Chvátal 2004; Beaudou et al. 2013): a
ternary relation `B` on `V` supported on pairwise distinct triples and satisfying outer-endpoint
symmetry, left-swap asymmetry, and Menger's four-point transitivity law
`B a b c → B a c d → B a b d ∧ B b c d`. -/
class IsPseudometricBetweenness {V : Type*} (B : V → V → V → Prop) : Prop where
  /-- Any related triple consists of three pairwise distinct points. -/
  ne_of_rel {a b c : V} : B a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c
  /-- Endpoint symmetry: if `b` lies between `a` and `c`, then `b` lies between `c` and `a`. -/
  symm {a b c : V} : B a b c → B c b a
  /-- Left-swap asymmetry: `b` between `a` and `c` precludes `a` between `b` and `c`. -/
  not_swap_left {a b c : V} : B a b c → ¬ B b a c
  /-- Menger's four-point transitivity: `B a b c` and `B a c d` imply `B a b d` and `B b c d`. -/
  menger {a b c d : V} : B a b c → B a c d → B a b d ∧ B b c d

namespace IsPseudometricBetweenness

variable {V : Type*} {B : V → V → V → Prop} [IsPseudometricBetweenness B]

/-- Left distinctness `a ≠ b` extracted from `B a b c`. -/
theorem ne_left {a b c : V} (h : B a b c) : a ≠ b := (ne_of_rel h).1

/-- Right distinctness `b ≠ c` extracted from `B a b c`. -/
theorem ne_right {a b c : V} (h : B a b c) : b ≠ c := (ne_of_rel h).2.1

/-- Outer distinctness `a ≠ c` extracted from `B a b c`. -/
theorem ne_outer {a b c : V} (h : B a b c) : a ≠ c := (ne_of_rel h).2.2

/-- Irreflexivity in the first two arguments: `¬ B a a c`. -/
theorem not_rel_self_left (a c : V) : ¬ B a a c := fun h ↦ ne_left h rfl

/-- Irreflexivity in the last two arguments: `¬ B a b b`. -/
theorem not_rel_self_right (a b : V) : ¬ B a b b := fun h ↦ ne_right h rfl

/-- Irreflexivity in the outer arguments: `¬ B a b a`. -/
theorem not_rel_self_outer (a b : V) : ¬ B a b a := fun h ↦ ne_outer h rfl

/-- Equivalence form of outer-endpoint symmetry for a pseudometric betweenness. -/
theorem symm_iff {a b c : V} : B a b c ↔ B c b a := ⟨symm, symm⟩

/-- Right-swap asymmetry: `B a b c` precludes `B a c b`. -/
theorem not_swap_right {a b c : V} (h : B a b c) : ¬ B a c b :=
  fun h' ↦ not_swap_left (symm h) (symm h')

/-- Left inner four-point transitivity: `B a d b` and `B a b c` imply `B a d c` and `B d b c`. -/
theorem inner_left {a b c d : V} (hadb : B a d b) (habc : B a b c) : B a d c ∧ B d b c :=
  menger hadb habc

/-- Right inner four-point transitivity: `B a b d` and `B b c d` imply `B a b c` and `B a c d`. -/
theorem inner_right {a b c d : V} (habd : B a b d) (hbcd : B b c d) : B a b c ∧ B a c d := by
  have ⟨hdca, hcba⟩ := menger (symm hbcd) (symm habd)
  exact ⟨symm hcba, symm hdca⟩

end IsPseudometricBetweenness
end Axioms

section DegenerateSets

private lemma ncard_triple_eq_three {V : Type*} {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) : ({x, y, z} : Set V).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]) ((Set.finite_singleton z).insert y),
    Set.ncard_insert_of_notMem (by simp [hyz]) (Set.finite_singleton z), Set.ncard_singleton]

/-- A subset `T : Set V` is a *degenerate triangle* for a ternary relation `B` if `T = {r, s, t}`
for some triple satisfying `B r s t`. -/
def IsDegenerateFor {V : Type*} (B : V → V → V → Prop) (T : Set V) : Prop :=
  ∃ r s t : V, T = {r, s, t} ∧ B r s t

/-- Unfolding characterization of `Metric.IsDegenerateFor`. -/
theorem isDegenerateFor_def {V : Type*} (B : V → V → V → Prop) (T : Set V) :
    IsDegenerateFor B T ↔ ∃ r s t : V, T = {r, s, t} ∧ B r s t := Iff.rfl

/-- Every degenerate triangle of a pseudometric betweenness is finite of cardinality `3`. -/
theorem IsDegenerateFor.ncard_eq_three {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {T : Set V} (h : IsDegenerateFor B T) :
    T.Finite ∧ T.ncard = 3 := by
  rcases h with ⟨r, s, t, rfl, hB⟩
  obtain ⟨hrs, hst, hrt⟩ := IsPseudometricBetweenness.ne_of_rel hB
  exact ⟨((Set.finite_singleton t).insert s).insert r, ncard_triple_eq_three hrs hst hrt⟩

/-- Characterization of `Metric.IsDegenerateFor` on a three-element set `{a, b, c}` of pairwise
distinct elements. -/
@[simp, grind =]
theorem isDegenerateFor_triple_iff {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    IsDegenerateFor B {a, b, c} ↔ B a b c ∨ B b a c ∨ B a c b := by
  constructor
  · rintro ⟨r, s, t, heq, hB⟩
    obtain ⟨hrs, hst, hrt⟩ := IsPseudometricBetweenness.ne_of_rel hB
    have hr_mem : r ∈ ({a, b, c} : Set V) := heq ▸ by simp
    have hs_mem : s ∈ ({a, b, c} : Set V) := heq ▸ by simp
    have ht_mem : t ∈ ({a, b, c} : Set V) := heq ▸ by simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_mem hs_mem ht_mem
    rcases hs_mem with rfl | rfl | rfl
    · rcases (by grind : r = b ∧ t = c ∨ r = c ∧ t = b) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inl (IsPseudometricBetweenness.symm hB))
    · rcases (by grind : r = a ∧ t = c ∨ r = c ∧ t = a) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hB
      · exact Or.inl (IsPseudometricBetweenness.symm hB)
    · rcases (by grind : r = a ∧ t = b ∨ r = b ∧ t = a) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr hB)
      · exact Or.inr (Or.inr (IsPseudometricBetweenness.symm hB))
  · rintro (habc | hbac | hacb)
    · exact ⟨a, b, c, rfl, habc⟩
    · exact ⟨b, a, c, by ext; simp; tauto, hbac⟩
    · exact ⟨a, c, b, by ext; simp; tauto, hacb⟩

end DegenerateSets

section ChainsAndCycles

/-- An ordered quadruple `(x₁, x₂, x₃, x₄)` forms a *four-point chain* for `B` if all four
monotone triples `(x₁, x₂, x₃)`, `(x₁, x₂, x₄)`, `(x₁, x₃, x₄)`, and `(x₂, x₃, x₄)` satisfy `B`. -/
def IsBetweennessFourChain {V : Type*} (B : V → V → V → Prop) (x₁ x₂ x₃ x₄ : V) : Prop :=
  B x₁ x₂ x₃ ∧ B x₁ x₂ x₄ ∧ B x₁ x₃ x₄ ∧ B x₂ x₃ x₄

/-- Unfolding characterization of `Metric.IsBetweennessFourChain`. -/
theorem isBetweennessFourChain_def {V : Type*} (B : V → V → V → Prop) (x₁ x₂ x₃ x₄ : V) :
    IsBetweennessFourChain B x₁ x₂ x₃ x₄ ↔
      B x₁ x₂ x₃ ∧ B x₁ x₂ x₄ ∧ B x₁ x₃ x₄ ∧ B x₂ x₃ x₄ := Iff.rfl

@[simp, grind =]
lemma isBetweennessFourChain_iff {V : Type*} {B : V → V → V → Prop} {x₁ x₂ x₃ x₄ : V} :
    IsBetweennessFourChain B x₁ x₂ x₃ x₄ ↔
      B x₁ x₂ x₃ ∧ B x₁ x₂ x₄ ∧ B x₁ x₃ x₄ ∧ B x₂ x₃ x₄ := Iff.rfl

/-- Reversing an ordered four-point chain yields a four-point chain. -/
theorem IsBetweennessFourChain.reverse {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {x₁ x₂ x₃ x₄ : V} (h : IsBetweennessFourChain B x₁ x₂ x₃ x₄) :
    IsBetweennessFourChain B x₄ x₃ x₂ x₁ :=
  ⟨IsPseudometricBetweenness.symm h.2.2.2, IsPseudometricBetweenness.symm h.2.2.1,
    IsPseudometricBetweenness.symm h.2.1, IsPseudometricBetweenness.symm h.1⟩

/-- An ordered quadruple `(x₁, x₂, x₃, x₄)` forms a *four-point cycle* for `B` if
`B x₁ x₂ x₃`, `B x₂ x₃ x₄`, `B x₃ x₄ x₁`, and `B x₄ x₁ x₂` all hold. -/
def IsBetweennessFourCycle {V : Type*} (B : V → V → V → Prop) (x₁ x₂ x₃ x₄ : V) : Prop :=
  B x₁ x₂ x₃ ∧ B x₂ x₃ x₄ ∧ B x₃ x₄ x₁ ∧ B x₄ x₁ x₂

/-- Unfolding characterization of `Metric.IsBetweennessFourCycle`. -/
theorem isBetweennessFourCycle_def {V : Type*} (B : V → V → V → Prop) (x₁ x₂ x₃ x₄ : V) :
    IsBetweennessFourCycle B x₁ x₂ x₃ x₄ ↔
      B x₁ x₂ x₃ ∧ B x₂ x₃ x₄ ∧ B x₃ x₄ x₁ ∧ B x₄ x₁ x₂ := Iff.rfl

@[simp, grind =]
lemma isBetweennessFourCycle_iff {V : Type*} {B : V → V → V → Prop} {x₁ x₂ x₃ x₄ : V} :
    IsBetweennessFourCycle B x₁ x₂ x₃ x₄ ↔
      B x₁ x₂ x₃ ∧ B x₂ x₃ x₄ ∧ B x₃ x₄ x₁ ∧ B x₄ x₁ x₂ := Iff.rfl

/-- Reversing the orientation `(x₁, x₂, x₃, x₄) ↦ (x₃, x₂, x₁, x₄)` of a four-point cycle yields
a four-point cycle. -/
theorem IsBetweennessFourCycle.reverse {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {x₁ x₂ x₃ x₄ : V} (h : IsBetweennessFourCycle B x₁ x₂ x₃ x₄) :
    IsBetweennessFourCycle B x₃ x₂ x₁ x₄ :=
  ⟨IsPseudometricBetweenness.symm h.1, IsPseudometricBetweenness.symm h.2.2.2,
    IsPseudometricBetweenness.symm h.2.2.1, IsPseudometricBetweenness.symm h.2.1⟩

/-- The four vertices of a four-point cycle are pairwise distinct. -/
theorem IsBetweennessFourCycle.pairwise_ne {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {x₁ x₂ x₃ x₄ : V} (h : IsBetweennessFourCycle B x₁ x₂ x₃ x₄) :
    x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ :=
  ⟨IsPseudometricBetweenness.ne_left h.1, IsPseudometricBetweenness.ne_outer h.1,
    (IsPseudometricBetweenness.ne_right h.2.2.1).symm, IsPseudometricBetweenness.ne_right h.1,
    IsPseudometricBetweenness.ne_outer h.2.1, IsPseudometricBetweenness.ne_right h.2.1⟩

/-- **Four-point chain-or-cycle dichotomy**: if `a, b, c, d` are pairwise distinct with `B a b c`
and `{a, b, d}`, `{a, c, d}`, `{b, c, d}` are degenerate for `B`, then either `(d, a, b, c)`,
`(a, d, b, c)`, `(a, b, d, c)`, or `(a, b, c, d)` is a four-point chain, or `(a, b, c, d)` is a
four-point cycle. -/
theorem isBetweennessFourChain_or_cycle_of_isDegenerateFor {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c d : V} (habc : B a b c) (hda : d ≠ a) (hdb : d ≠ b)
    (hdc : d ≠ c) (habd : IsDegenerateFor B {a, b, d}) (hacd : IsDegenerateFor B {a, c, d})
    (hbcd : IsDegenerateFor B {b, c, d}) :
    IsBetweennessFourChain B d a b c ∨ IsBetweennessFourChain B a d b c ∨
      IsBetweennessFourChain B a b d c ∨ IsBetweennessFourChain B a b c d ∨
      IsBetweennessFourCycle B a b c d := by
  obtain ⟨hab, hbc, hac⟩ := IsPseudometricBetweenness.ne_of_rel habc
  rw [isDegenerateFor_triple_iff hac hdc.symm hda.symm] at hacd
  rcases hacd with hacd | hcad | hadc
  · obtain ⟨habd', hbcd'⟩ := IsPseudometricBetweenness.menger habc hacd
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨habc, habd', hacd, hbcd'⟩)))
  · obtain ⟨hcbd, hbad⟩ :=
      IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm habc) hcad
    exact Or.inl ⟨IsPseudometricBetweenness.symm hbad, IsPseudometricBetweenness.symm hcad,
      IsPseudometricBetweenness.symm hcbd, habc⟩
  · rw [isDegenerateFor_triple_iff hab hdb.symm hda.symm] at habd
    rcases habd with habd | hbad | hadb
    · obtain ⟨_, hbdc⟩ := IsPseudometricBetweenness.menger habd hadc
      exact Or.inr (Or.inr (Or.inl ⟨habd, habc, hadc, hbdc⟩))
    · rw [isDegenerateFor_triple_iff hbc hdc.symm hdb.symm] at hbcd
      rcases hbcd with hbcd | hcbd | hbdc
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨habc, hbcd, IsPseudometricBetweenness.symm hadc,
          IsPseudometricBetweenness.symm hbad⟩)))
      · obtain ⟨_, hbda⟩ :=
          IsPseudometricBetweenness.menger hcbd (IsPseudometricBetweenness.symm hadc)
        exact absurd hbda (IsPseudometricBetweenness.not_swap_right hbad)
      · obtain ⟨hbac, _⟩ := IsPseudometricBetweenness.menger hbad hbdc
        exact absurd hbac (IsPseudometricBetweenness.not_swap_left habc)
    · obtain ⟨_, hdbc⟩ := IsPseudometricBetweenness.menger hadb habc
      exact Or.inr (Or.inl ⟨hadb, hadc, habc, hdbc⟩)

private lemma not_fourCycle_and_chain_end {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c d e : V} (hcyc : IsBetweennessFourCycle B a b c d)
    (hch : IsBetweennessFourChain B a b c e) (hbde : IsDegenerateFor B {b, d, e})
    (hde : d ≠ e) : False := by
  obtain ⟨_, hbcd, hcda, hdab⟩ := hcyc
  obtain ⟨_, habe, hace, hbce⟩ := hch
  obtain ⟨hade, hdce⟩ :=
    IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm hcda) hace
  rw [isDegenerateFor_triple_iff (IsPseudometricBetweenness.ne_outer hbcd) hde
    (IsPseudometricBetweenness.ne_outer hbce)] at hbde
  rcases hbde with hbde | hdbe | hbed
  · exact IsPseudometricBetweenness.not_swap_left habe
      (IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm hdab) hbde).1
  · exact IsPseudometricBetweenness.not_swap_left hade
      (IsPseudometricBetweenness.menger hdab hdbe).1
  · exact IsPseudometricBetweenness.not_swap_left (IsPseudometricBetweenness.menger hbce hbed).2
      (IsPseudometricBetweenness.symm hdce)

private lemma not_fourCycle_and_chain_mid {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c d e : V} (hcyc : IsBetweennessFourCycle B a b c d)
    (hch : IsBetweennessFourChain B a b e c) (hade : IsDegenerateFor B {a, d, e})
    (hde : d ≠ e) : False := by
  obtain ⟨_, hbcd, hcda, hdab⟩ := hcyc
  obtain ⟨habe, _, haec, hbec⟩ := hch
  obtain ⟨hbed, hecd⟩ := IsPseudometricBetweenness.menger hbec hbcd
  rw [isDegenerateFor_triple_iff (IsPseudometricBetweenness.ne_right hcda).symm hde
    (IsPseudometricBetweenness.ne_outer habe)] at hade
  rcases hade with hade | hdae | haed
  · exact IsPseudometricBetweenness.not_swap_left hecd
      (IsPseudometricBetweenness.symm (IsPseudometricBetweenness.menger hade haec).2)
  · exact IsPseudometricBetweenness.not_swap_right habe
      (IsPseudometricBetweenness.menger hdae (IsPseudometricBetweenness.symm hbed)).2
  · exact IsPseudometricBetweenness.not_swap_left (IsPseudometricBetweenness.symm hdab)
      (IsPseudometricBetweenness.menger habe haed).1

/-- **Five-point elimination of four-cycles**: if `a, b, c, d, e` are pairwise distinct and all
three-element subsets of `{a, b, c, d, e}` are degenerate for `B`, then `(a, b, c, d)` is not a
four-point cycle. -/
theorem not_isBetweennessFourCycle_of_fifth {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {a b c d e : V} (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c)
    (hed : e ≠ d)
    (hdeg : ∀ T : Set V, T ⊆ ({a, b, c, d, e} : Set V) → T.ncard = 3 → IsDegenerateFor B T) :
    ¬ IsBetweennessFourCycle B a b c d := by
  intro hcyc
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hcyc.pairwise_ne
  have deg3 : ∀ {x y z : V}, x ∈ ({a, b, c, d, e} : Set V) → y ∈ ({a, b, c, d, e} : Set V) →
      z ∈ ({a, b, c, d, e} : Set V) → x ≠ y → y ≠ z → x ≠ z → IsDegenerateFor B {x, y, z} := by
    intro x y z hx hy hz hxy hyz hxz
    refine hdeg {x, y, z} (fun w hw ↦ ?_) (ncard_triple_eq_three hxy hyz hxz)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hade := deg3 (by simp) (by simp) (by simp) had hed.symm hea.symm
  have hbde := deg3 (by simp) (by simp) (by simp) hbd hed.symm heb.symm
  have hcde := deg3 (by simp) (by simp) (by simp) hcd hed.symm hec.symm
  rcases isBetweennessFourChain_or_cycle_of_isDegenerateFor hcyc.1 hea heb hec
      (deg3 (by simp) (by simp) (by simp) hab heb.symm hea.symm)
      (deg3 (by simp) (by simp) (by simp) hac hec.symm hea.symm)
      (deg3 (by simp) (by simp) (by simp) hbc hec.symm heb.symm) with h1 | h2 | h3 | h4 | h5
  · exact not_fourCycle_and_chain_end hcyc.reverse h1.reverse hbde hed.symm
  · exact not_fourCycle_and_chain_mid hcyc.reverse h2.reverse hcde hed.symm
  · exact not_fourCycle_and_chain_mid hcyc h3 hade hed.symm
  · exact not_fourCycle_and_chain_end hcyc h4 hbde hed.symm
  · obtain ⟨_, hbcd, hcda, hdab⟩ := hcyc
    obtain ⟨_, hbce, hcea, heab⟩ := h5
    rw [isDegenerateFor_triple_iff hbd hed.symm heb.symm] at hbde
    rcases hbde with hbde | hdbe | hbed
    · have hade' := (IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm hdab) hbde).2
      have hdec := (IsPseudometricBetweenness.menger hade' (IsPseudometricBetweenness.symm hcea)).2
      exact IsPseudometricBetweenness.not_swap_right (IsPseudometricBetweenness.menger hbcd hbde).2
        (IsPseudometricBetweenness.symm hdec)
    · exact IsPseudometricBetweenness.not_swap_right heab
        (IsPseudometricBetweenness.symm (IsPseudometricBetweenness.menger hdab hdbe).2)
    · have haed := (IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm heab) hbed).2
      have hedc := (IsPseudometricBetweenness.menger haed (IsPseudometricBetweenness.symm hcda)).2
      exact IsPseudometricBetweenness.not_swap_right (IsPseudometricBetweenness.symm hedc)
        (IsPseudometricBetweenness.menger hbce hbed).2

end ChainsAndCycles

section CompatibleLinearOrders

/-- A linear order `l` on `V` is *compatible* with a ternary betweenness relation `B` if
`r < s < t` under `l` implies `B r s t` for all `r, s, t : V`. -/
def IsBetweennessLinearOrder {V : Type*} (B : V → V → V → Prop) (l : LinearOrder V) : Prop :=
  ∀ ⦃r s t : V⦄, l.lt r s → l.lt s t → B r s t

/-- Unfolding characterization of `Metric.IsBetweennessLinearOrder`. -/
theorem isBetweennessLinearOrder_def {V : Type*} (B : V → V → V → Prop) (l : LinearOrder V) :
    IsBetweennessLinearOrder B l ↔ ∀ ⦃r s t : V⦄, l.lt r s → l.lt s t → B r s t := Iff.rfl

/-- The dual linear order on `V` obtained from `l : LinearOrder V` by reversing `≤` and `<`. -/
@[instance_reducible]
def reverseLinearOrder {V : Type*} (l : LinearOrder V) : LinearOrder V where
  le a b := l.le b a
  lt a b := l.lt b a
  le_refl a := l.le_refl a
  le_trans _ _ _ hab hbc := l.le_trans _ _ _ hbc hab
  le_antisymm _ _ hab hba := l.le_antisymm _ _ hba hab
  lt_iff_le_not_ge a b := l.lt_iff_le_not_ge b a
  le_total a b := (l.le_total a b).symm
  toDecidableLE a b := l.toDecidableLE b a
  toDecidableLT a b := l.toDecidableLT b a
  toDecidableEq := l.toDecidableEq
  min a b := @ite _ (l.le b a) (l.toDecidableLE b a) a b
  max a b := @ite _ (l.le b a) (l.toDecidableLE b a) b a
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare a b := @compareOfLessAndEq V a b ⟨fun x y ↦ l.lt y x⟩
    (l.toDecidableLT b a) l.toDecidableEq
  compare_eq_compareOfLessAndEq _ _ := rfl

@[simp, grind =]
lemma reverseLinearOrder_le {V : Type*} (l : LinearOrder V) (a b : V) :
    (reverseLinearOrder l).le a b ↔ l.le b a := Iff.rfl

@[simp, grind =]
lemma reverseLinearOrder_lt {V : Type*} (l : LinearOrder V) (a b : V) :
    (reverseLinearOrder l).lt a b ↔ l.lt b a := Iff.rfl

/-- Reversing a `B`-compatible linear order preserves compatibility with a pseudometric
betweenness `B`. -/
theorem IsBetweennessLinearOrder.reverseLinearOrder {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {l : LinearOrder V} (hl : IsBetweennessLinearOrder B l) :
    IsBetweennessLinearOrder B (Metric.reverseLinearOrder l) :=
  fun _ _ _ hrs hst ↦ IsPseudometricBetweenness.symm (hl hst hrs)

private lemma linearOrder_lt_trichotomy {V : Type*} (l : LinearOrder V) (a b : V) :
    l.lt a b ∨ a = b ∨ l.lt b a := @lt_trichotomy V l a b

private lemma linearOrder_lt_asymm {V : Type*} (l : LinearOrder V) {a b : V} (h : l.lt a b) :
    ¬ l.lt b a := @lt_asymm V l.toPreorder a b h

private lemma linearOrder_lt_irrefl {V : Type*} (l : LinearOrder V) (a : V) : ¬ l.lt a a :=
  @lt_irrefl V l.toPreorder a

private lemma linearOrder_lt_trans {V : Type*} (l : LinearOrder V) {a b c : V}
    (hab : l.lt a b) (hbc : l.lt b c) : l.lt a c := @lt_trans V l.toPreorder a b c hab hbc

private lemma linearOrder_le_iff_lt_or_eq {V : Type*} (l : LinearOrder V) (a b : V) :
    l.le a b ↔ l.lt a b ∨ a = b := @le_iff_lt_or_eq V l.toPartialOrder a b

/-- Under a `B`-compatible linear order on `V`, every `3`-element subset of `V` is a degenerate
triangle for `B`. -/
theorem IsBetweennessLinearOrder.isDegenerateFor {V : Type*} {B : V → V → V → Prop}
    {l : LinearOrder V} (hl : IsBetweennessLinearOrder B l) {T : Set V} (hT : T.ncard = 3) :
    IsDegenerateFor B T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hT
  have h_ab := (linearOrder_lt_trichotomy l a b).imp_right fun h ↦ h.resolve_left hab
  have h_bc := (linearOrder_lt_trichotomy l b c).imp_right fun h ↦ h.resolve_left hbc
  have h_ac := (linearOrder_lt_trichotomy l a c).imp_right fun h ↦ h.resolve_left hac
  rcases h_ab with hab' | hba'
  · rcases h_bc with hbc' | hcb'
    · exact ⟨a, b, c, rfl, hl hab' hbc'⟩
    · exact h_ac.elim (fun hac' ↦ ⟨a, c, b, by ext; simp; tauto, hl hac' hcb'⟩)
        fun hca' ↦ ⟨c, a, b, by ext; simp; tauto, hl hca' hab'⟩
  · exact h_ac.elim (fun hac' ↦ ⟨b, a, c, by ext; simp; tauto, hl hba' hac'⟩) fun hca' ↦
      h_bc.elim (fun hbc' ↦ ⟨b, c, a, by ext; simp; tauto, hl hbc' hca'⟩)
        fun hcb' ↦ ⟨c, b, a, by ext; simp; tauto, hl hcb' hba'⟩

/-- Under a compatible linear order `l`, `B r s t` holds if and only if either `r < s < t` or
`t < s < r` under `l`. -/
theorem IsBetweennessLinearOrder.rel_iff {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {l : LinearOrder V} (hl : IsBetweennessLinearOrder B l)
    {r s t : V} : B r s t ↔ l.lt r s ∧ l.lt s t ∨ l.lt t s ∧ l.lt s r := by
  refine ⟨fun hB ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hl h1 h2)
    fun ⟨h1, h2⟩ ↦ IsPseudometricBetweenness.symm (hl h1 h2)⟩
  obtain ⟨hrs, hst, hrt⟩ := IsPseudometricBetweenness.ne_of_rel hB
  have h_rs := (linearOrder_lt_trichotomy l r s).imp_right fun h ↦ h.resolve_left hrs
  have h_st := (linearOrder_lt_trichotomy l s t).imp_right fun h ↦ h.resolve_left hst
  have h_rt := (linearOrder_lt_trichotomy l r t).imp_right fun h ↦ h.resolve_left hrt
  rcases h_rs with hrs' | hsr'
  · exact h_st.elim (fun hst' ↦ Or.inl ⟨hrs', hst'⟩) fun hts' ↦
      h_rt.elim (fun hrt' ↦ absurd (hl hrt' hts') (IsPseudometricBetweenness.not_swap_right hB))
        fun htr' ↦ absurd (IsPseudometricBetweenness.symm (hl htr' hrs'))
          (IsPseudometricBetweenness.not_swap_left hB)
  · exact h_st.elim (fun hst' ↦
      h_rt.elim (fun hrt' ↦ absurd (hl hsr' hrt') (IsPseudometricBetweenness.not_swap_left hB))
        fun htr' ↦ absurd (IsPseudometricBetweenness.symm (hl hst' htr'))
          (IsPseudometricBetweenness.not_swap_right hB)) (fun hts' ↦ Or.inr ⟨hts', hsr'⟩)

/-- When `p < q` in a `B`-compatible linear order `l`, `y < p` holds if and only if `B y p q`. -/
theorem IsBetweennessLinearOrder.lt_left_iff_of_lt {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {l : LinearOrder V} (hl : IsBetweennessLinearOrder B l)
    {p q : V} (hpq : l.lt p q) (y : V) :
    l.lt y p ↔ B y p q := by
  rw [hl.rel_iff]
  exact ⟨fun hyp ↦ Or.inl ⟨hyp, hpq⟩,
    fun h ↦ h.elim And.left fun ⟨hqp, _⟩ ↦ absurd hqp (linearOrder_lt_asymm l hpq)⟩

/-- When `p < q` in a `B`-compatible linear order `l`, `q < y` holds if and only if `B p q y`. -/
theorem IsBetweennessLinearOrder.lt_right_iff_of_lt {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {l : LinearOrder V} (hl : IsBetweennessLinearOrder B l)
    {p q : V} (hpq : l.lt p q) (y : V) :
    l.lt q y ↔ B p q y := by
  rw [hl.rel_iff]
  exact ⟨fun hqy ↦ Or.inl ⟨hpq, hqy⟩,
    fun h ↦ h.elim And.right fun ⟨_, hqp⟩ ↦ absurd hqp (linearOrder_lt_asymm l hpq)⟩

/-- **Four-point rank agreement**: if two `B`-compatible linear orders `l₁` and `l₂` on `V` both
order `u < v < w`, then `l₁` and `l₂` induce identical strict and weak orders on `{u, v, w, y}`
for every `y : V`. -/
theorem IsBetweennessLinearOrder.lt_iff_on_four {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {l₁ l₂ : LinearOrder V}
    (hl₁ : IsBetweennessLinearOrder B l₁) (hl₂ : IsBetweennessLinearOrder B l₂)
    {u v w : V} (huv₁ : l₁.lt u v) (hvw₁ : l₁.lt v w)
    (huv₂ : l₂.lt u v) (hvw₂ : l₂.lt v w) (y : V) {a b : V}
    (ha : a ∈ ({u, v, w, y} : Set V)) (hb : b ∈ ({u, v, w, y} : Set V)) :
    (l₁.lt a b ↔ l₂.lt a b) ∧ (l₁.le a b ↔ l₂.le a b) := by
  suffices hlt : ∀ x ∈ ({u, v, w, y} : Set V), ∀ z ∈ ({u, v, w, y} : Set V),
      l₁.lt x z ↔ l₂.lt x z by
    refine ⟨hlt a ha b hb, ?_⟩
    rw [linearOrder_le_iff_lt_or_eq l₁, linearOrder_le_iff_lt_or_eq l₂, hlt a ha b hb]
  have hyu : l₁.lt y u ↔ l₂.lt y u :=
    (hl₁.lt_left_iff_of_lt huv₁ y).trans (hl₂.lt_left_iff_of_lt huv₂ y).symm
  have hyv : l₁.lt y v ↔ l₂.lt y v :=
    (hl₁.lt_left_iff_of_lt hvw₁ y).trans (hl₂.lt_left_iff_of_lt hvw₂ y).symm
  have hwy : l₁.lt w y ↔ l₂.lt w y :=
    (hl₁.lt_right_iff_of_lt hvw₁ y).trans (hl₂.lt_right_iff_of_lt hvw₂ y).symm
  have opp_iff : ∀ {p q : V}, (l₁.lt p q ↔ l₂.lt p q) → (l₁.lt q p ↔ l₂.lt q p) := by
    intro p q hpq
    by_cases heq : q = p
    · subst heq
      exact iff_of_false (linearOrder_lt_irrefl l₁ q) (linearOrder_lt_irrefl l₂ q)
    · constructor <;> intro hqp
      · exact ((linearOrder_lt_trichotomy l₂ q p).resolve_right
          fun h ↦ h.elim (fun e ↦ heq e) fun h' ↦ linearOrder_lt_asymm l₁ hqp (hpq.mpr h'))
      · exact ((linearOrder_lt_trichotomy l₁ q p).resolve_right
          fun h ↦ h.elim (fun e ↦ heq e) fun h' ↦ linearOrder_lt_asymm l₂ hqp (hpq.mp h'))
  have huy := opp_iff hyu
  have hvy := opp_iff hyv
  have hyw := opp_iff hwy
  have huw₁ := linearOrder_lt_trans l₁ huv₁ hvw₁
  have huw₂ := linearOrder_lt_trans l₂ huv₂ hvw₂
  intro x hx z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl <;>
    first
    | exact iff_of_false (linearOrder_lt_irrefl l₁ _) (linearOrder_lt_irrefl l₂ _)
    | assumption
    | exact iff_of_true huv₁ huv₂
    | exact iff_of_true huw₁ huw₂
    | exact iff_of_true hvw₁ hvw₂
    | exact iff_of_false (linearOrder_lt_asymm l₁ huv₁) (linearOrder_lt_asymm l₂ huv₂)
    | exact iff_of_false (linearOrder_lt_asymm l₁ huw₁) (linearOrder_lt_asymm l₂ huw₂)
    | exact iff_of_false (linearOrder_lt_asymm l₁ hvw₁) (linearOrder_lt_asymm l₂ hvw₂)

/-- No pseudometric betweenness containing a four-point cycle admits a compatible linear order. -/
theorem not_exists_isBetweennessLinearOrder_of_isBetweennessFourCycle {V : Type*}
    {B : V → V → V → Prop} [IsPseudometricBetweenness B] {a b c d : V}
    (hcyc : IsBetweennessFourCycle B a b c d) :
    ¬ ∃ l : LinearOrder V, IsBetweennessLinearOrder B l := by
  rintro ⟨l, hl⟩
  obtain ⟨habc, hbcd, hcda, _⟩ := hcyc
  suffices ∀ l' : LinearOrder V, IsBetweennessLinearOrder B l' →
      l'.lt a b → l'.lt b c → False by
    rcases (hl.rel_iff).mp habc with ⟨hab, hbc⟩ | ⟨hcb, hba⟩
    · exact this l hl hab hbc
    · exact this (reverseLinearOrder l) hl.reverseLinearOrder hba hcb
  intro l' hl' hab' hbc'
  have hcd' : l'.lt c d := ((hl'.rel_iff).mp hbcd).elim And.right
    fun ⟨_, hcb'⟩ ↦ absurd hcb' (linearOrder_lt_asymm l' hbc')
  have hacd : B a c d := hl' (linearOrder_lt_trans l' hab' hbc') hcd'
  exact IsPseudometricBetweenness.not_swap_right hacd (IsPseudometricBetweenness.symm hcda)

@[instance_reducible]
private noncomputable def linearOrderOfStrictTotalOrder {V : Type*} (lt : V → V → Prop)
    (hirrefl : ∀ x, ¬ lt x x) (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (htrich : ∀ x y, lt x y ∨ x = y ∨ lt y x) : LinearOrder V where
  le x y := lt x y ∨ x = y
  lt := lt
  le_refl x := Or.inr rfl
  le_trans x y z hxy hyz := by
    rcases hxy with hxy | rfl
    · exact hyz.elim (fun hyz ↦ Or.inl (htrans hxy hyz)) (fun h ↦ h ▸ Or.inl hxy)
    · exact hyz
  le_antisymm x y hxy hyx := by
    rcases hxy with hxy | rfl
    · exact hyx.elim (fun hyx ↦ absurd (htrans hxy hyx) (hirrefl x)) Eq.symm
    · rfl
  lt_iff_le_not_ge x y := by
    refine ⟨fun hxy ↦ ⟨Or.inl hxy, ?_⟩,
      fun ⟨hxy, hnyx⟩ ↦ hxy.resolve_right fun h ↦ hnyx (Or.inr h.symm)⟩
    rintro (hyx | rfl)
    · exact hirrefl x (htrans hxy hyx)
    · exact hirrefl _ hxy
  le_total x y := (htrich x y).elim (Or.inl ∘ Or.inl)
    (fun h ↦ h.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inl))
  toDecidableLE := Classical.decRel _

/-- On any finite type `V` with `Fintype.card V ≤ 3`, if every `3`-element subset is degenerate
for `B`, then `V` admits a `B`-compatible linear order. -/
theorem exists_isBetweennessLinearOrder_of_card_le_three {V : Type*} [Fintype V]
    {B : V → V → V → Prop} [IsPseudometricBetweenness B] (hV : Fintype.card V ≤ 3)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateFor B T) :
    ∃ l : LinearOrder V, IsBetweennessLinearOrder B l := by
  classical
  by_cases hlt : Fintype.card V < 3
  · obtain ⟨e⟩ := Fintype.truncEquivFin V
    refine ⟨linearOrderOfStrictTotalOrder (fun x y ↦ e x < e y) (fun x ↦ lt_irrefl (e x))
      (fun _ _ _ ↦ lt_trans) (fun x y ↦ (lt_trichotomy (e x) (e y)).imp_right
        fun h ↦ h.imp_left fun h' ↦ e.injective h'), fun r s t hrs hst ↦ ?_⟩
    have hrs' : (e r).val < (e s).val := hrs
    have hst' : (e s).val < (e t).val := hst
    have hts : (e t).val < Fintype.card V := (e t).isLt
    omega
  · have huniv : (Set.univ : Set V).ncard = 3 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega
    obtain ⟨a, b, c, habc_eq, habc⟩ := hdeg Set.univ huniv
    obtain ⟨hab, hbc, hac⟩ := IsPseudometricBetweenness.ne_of_rel habc
    have hmem : ∀ x : V, x = a ∨ x = b ∨ x = c := fun x ↦ by
      have hx : x ∈ ({a, b, c} : Set V) := habc_eq ▸ Set.mem_univ x
      simpa using hx
    let idx : V → Fin 3 := fun x ↦ if x = a then 0 else if x = b then 1 else 2
    have hidx_inj : Function.Injective idx := by
      intro x y hxy
      rcases hmem x with rfl | rfl | rfl <;> rcases hmem y with rfl | rfl | rfl <;>
        simp only [idx, ↓reduceIte, hab.symm, hac.symm, hbc.symm] at hxy <;>
        first | rfl | exact absurd hxy (by decide)
    refine ⟨linearOrderOfStrictTotalOrder (fun x y ↦ idx x < idx y) (fun x ↦ lt_irrefl (idx x))
      (fun _ _ _ ↦ lt_trans) (fun x y ↦ (lt_trichotomy (idx x) (idx y)).imp_right
        fun h ↦ h.imp_left fun h' ↦ hidx_inj h'), fun r s t hrs hst ↦ ?_⟩
    have hrs' : (idx r).val < (idx s).val := hrs
    have hst' : (idx s).val < (idx t).val := hst
    have hts : (idx t).val < 3 := (idx t).isLt
    have hr0 : idx r = 0 := Fin.ext (by simp; omega)
    have hs1 : idx s = 1 := Fin.ext (by simp; omega)
    have ht2 : idx t = 2 := Fin.ext (by simp; omega)
    have hra : r = a := hidx_inj (hr0.trans (by simp [idx]))
    have hsb : s = b := hidx_inj (hs1.trans (by simp [idx, hab.symm]))
    have htc : t = c := hidx_inj (ht2.trans (by simp [idx, hac.symm, hbc.symm]))
    subst hra hsb htc; exact habc

end CompatibleLinearOrders

section PseudometricRichmond

private lemma fourChain_of_rel_of_card {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] (hcard : 5 ≤ ENat.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateFor B T)
    {p q r : V} (hpqr : B p q r) {s : V} (hsp : s ≠ p) (hsq : s ≠ q) (hsr : s ≠ r) :
    IsBetweennessFourChain B s p q r ∨ IsBetweennessFourChain B p s q r ∨
      IsBetweennessFourChain B p q s r ∨ IsBetweennessFourChain B p q r s := by
  classical
  obtain ⟨hpq, hqr, hpr⟩ := IsPseudometricBetweenness.ne_of_rel hpqr
  rcases isBetweennessFourChain_or_cycle_of_isDegenerateFor hpqr hsp hsq hsr
      (hdeg _ (ncard_triple_eq_three hpq hsq.symm hsp.symm))
      (hdeg _ (ncard_triple_eq_three hpr hsr.symm hsp.symm))
      (hdeg _ (ncard_triple_eq_three hqr hsr.symm hsq.symm)) with h1 | h2 | h3 | h4 | hcyc
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))
  · exfalso
    let F : Finset V := {p, q, r, s}
    have hF_le : #F ≤ 4 := by
      calc #F ≤ #({q, r, s} : Finset V) + 1 := Finset.card_insert_le p _
        _ ≤ #({r, s} : Finset V) + 1 + 1 := by gcongr; exact Finset.card_insert_le q _
        _ ≤ #({s} : Finset V) + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le r _
        _ = 4 := by simp
    have hF_lt : (#F : ENat) < ENat.card V :=
      lt_of_le_of_lt (Nat.cast_le.mpr hF_le) (lt_of_lt_of_le (by decide : (4 : ENat) < 5) hcard)
    obtain ⟨e, heF⟩ := Finset.exists_notMem_of_card_lt_enatCard hF_lt
    simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at heF
    exact not_isBetweennessFourCycle_of_fifth heF.1 heF.2.1 heF.2.2.1 heF.2.2.2
      (fun T _ hT3 ↦ hdeg T hT3) hcyc

private def anchorLt {V : Type*} (B : V → V → V → Prop) (a b x y : V) : Prop :=
  (B x a b ∧ B y a b ∧ B x y a) ∨
  (B x a b ∧ ¬ B y a b) ∨
  (x = a ∧ y ≠ a ∧ ¬ B y a b) ∨
  (x ≠ a ∧ ¬ B x a b ∧ y ≠ a ∧ ¬ B y a b ∧ B a x y)

/-- **Pseudometric Richmond–Richmond Theorem**: if `V` has extended cardinality `5 ≤ ENat.card V`
(finite or infinite) and every `3`-element subset of `V` is degenerate for a pseudometric
betweenness `B`, then `V` admits a linear order compatible with `B`. -/
theorem exists_isBetweennessLinearOrder_of_forall_isDegenerateFor {V : Type*}
    {B : V → V → V → Prop} [IsPseudometricBetweenness B] (hcard : 5 ≤ ENat.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateFor B T) :
    ∃ l : LinearOrder V, IsBetweennessLinearOrder B l := by
  classical
  have h0_lt : (#(∅ : Finset V) : ENat) < ENat.card V := by
    simpa using lt_of_lt_of_le (by decide : (0 : ENat) < 5) hcard
  obtain ⟨a, _⟩ := Finset.exists_notMem_of_card_lt_enatCard h0_lt
  have ha_lt : (#({a} : Finset V) : ENat) < ENat.card V := by
    simpa using lt_of_lt_of_le (by decide : (1 : ENat) < 5) hcard
  obtain ⟨b, hba_mem⟩ := Finset.exists_notMem_of_card_lt_enatCard ha_lt
  have hab : a ≠ b := Ne.symm (Finset.notMem_singleton.mp hba_mem)
  have memR_cases : ∀ y : V, y ≠ a → ¬ B y a b → y = b ∨ B a y b ∨ B a b y := fun y hya hnyab ↦ by
    by_cases hyb : y = b
    · exact Or.inl hyb
    · exact ((isDegenerateFor_triple_iff hya hab hyb).mp
        (hdeg _ (ncard_triple_eq_three hya hab hyb))).elim (fun h ↦ absurd h hnyab)
        fun h ↦ Or.inr (h.imp_right IsPseudometricBetweenness.symm)
  have sep_LR : ∀ {x y : V}, B x a b → y ≠ a → ¬ B y a b → B x a y := fun {x y} hxab hya hnyab ↦ by
    by_cases hyb : y = b
    · exact hyb ▸ hxab
    · rcases fourChain_of_rel_of_card hcard hdeg hxab (fun h : y = x ↦ hnyab (h ▸ hxab)) hya hyb
          with h1 | h2 | h3 | h4
      · exact absurd h1.2.2.1 hnyab
      · exact absurd h2.2.2.2 hnyab
      · exact h3.1
      · exact h4.2.1
  have trich_L : ∀ {x y : V}, B x a b → B y a b → x ≠ y → B x y a ∨ B y x a :=
    fun {x y} hxab hyab hxy ↦ by
      obtain ⟨hya, _, hyb⟩ := IsPseudometricBetweenness.ne_of_rel hyab
      rcases fourChain_of_rel_of_card hcard hdeg hxab hxy.symm hya hyb with h1 | h2 | h3 | h4
      · exact Or.inr h1.1
      · exact Or.inl h2.1
      · exact absurd h3.2.2.2 (IsPseudometricBetweenness.not_swap_left hyab)
      · exact absurd (IsPseudometricBetweenness.symm h4.2.2.2)
          (IsPseudometricBetweenness.not_swap_right hyab)
  have trich_R : ∀ {x y : V}, x ≠ a → ¬ B x a b → y ≠ a → ¬ B y a b → x ≠ y →
      B a x y ∨ B a y x := fun {x y} hxa hnLx hya hnLy hxy ↦ by
    rcases memR_cases x hxa hnLx with rfl | haxb | habx
    · exact (memR_cases y hya hnLy).elim (fun e ↦ absurd e.symm hxy) Or.symm
    · exact if hyb : y = b then Or.inl (hyb ▸ haxb) else
        (fourChain_of_rel_of_card hcard hdeg haxb hya hxy.symm hyb).elim
          (fun h1 ↦ absurd h1.2.1 hnLy) fun h ↦ h.elim (fun h2 ↦ Or.inr h2.1)
            fun h ↦ Or.inl (h.elim (·.1) (·.2.1))
    · exact if hyb : y = b then Or.inr (hyb ▸ habx) else
        (fourChain_of_rel_of_card hcard hdeg habx hya hyb hxy.symm).elim
          (fun h1 ↦ absurd h1.1 hnLy) fun h ↦ h.elim (fun h2 ↦ Or.inr h2.2.1)
            fun h ↦ h.elim (fun h3 ↦ Or.inr h3.2.2.1) (fun h4 ↦ Or.inl h4.2.2.1)
  have hirrefl : ∀ x : V, ¬ anchorLt B a b x x := by
    rintro x (⟨_, _, hxxa⟩ | ⟨hx, hnx⟩ | ⟨_, hna, _⟩ | ⟨_, _, _, _, haxx⟩)
    · exact IsPseudometricBetweenness.not_rel_self_left x a hxxa
    · exact hnx hx
    · exact hna ‹x = a›
    · exact IsPseudometricBetweenness.not_rel_self_right a x haxx
  have htrich : ∀ x y : V, anchorLt B a b x y ∨ x = y ∨ anchorLt B a b y x := fun x y ↦ by
    by_cases hxL : B x a b
    · exact if hyL : B y a b then
        if hxy : x = y then Or.inr (Or.inl hxy) else
          (trich_L hxL hyL hxy).elim (fun h ↦ Or.inl (Or.inl ⟨hxL, hyL, h⟩))
            (fun h ↦ Or.inr (Or.inr (Or.inl ⟨hyL, hxL, h⟩)))
      else Or.inl (Or.inr (Or.inl ⟨hxL, hyL⟩))
    · exact if hyL : B y a b then Or.inr (Or.inr (Or.inr (Or.inl ⟨hyL, hxL⟩))) else
        if hxa : x = a then
          if hya : y = a then Or.inr (Or.inl (hxa.trans hya.symm))
          else Or.inl (Or.inr (Or.inr (Or.inl ⟨hxa, hya, hyL⟩)))
        else if hya : y = a then Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hya, hxa, hxL⟩))))
        else if hxy : x = y then Or.inr (Or.inl hxy)
        else (trich_R hxa hxL hya hyL hxy).elim
          (fun h ↦ Or.inl (Or.inr (Or.inr (Or.inr ⟨hxa, hxL, hya, hyL, h⟩))))
          (fun h ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hya, hyL, hxa, hxL, h⟩)))))
  have htrans_and_btw : ∀ ⦃r s t : V⦄, anchorLt B a b r s → anchorLt B a b s t →
      anchorLt B a b r t ∧ B r s t := by
    intro r s t hrs hst
    rcases hrs with ⟨hrL, hsL, hrsa⟩ | ⟨hrL, hnsL⟩ | ⟨hra_eq, hsa, hnsL⟩ |
        ⟨hra, hnrL, hsa, hnsL, hars⟩
    · rcases hst with ⟨_, htL, hsta⟩ | ⟨_, hntL⟩ | ⟨hsa_eq, _, _⟩ | ⟨_, hnsL', _, _, _⟩
      · exact ⟨Or.inl ⟨hrL, htL, (IsPseudometricBetweenness.inner_right hrsa hsta).2⟩,
          (IsPseudometricBetweenness.inner_right hrsa hsta).1⟩
      · exact ⟨Or.inr (Or.inl ⟨hrL, hntL⟩), if hta : t = a then hta ▸ hrsa else
          (IsPseudometricBetweenness.menger hrsa (sep_LR hrL hta hntL)).1⟩
      · exact (IsPseudometricBetweenness.not_rel_self_left a b (hsa_eq ▸ hsL)).elim
      · exact absurd hsL hnsL'
    · rcases hst with ⟨hsL, _, _⟩ | ⟨hsL, _⟩ | ⟨hsa_eq, hta, hntL⟩ | ⟨_, _, hta, hntL, hast⟩ <;>
        try exact absurd hsL hnsL
      · exact ⟨Or.inr (Or.inl ⟨hrL, hntL⟩), hsa_eq.symm ▸ sep_LR hrL hta hntL⟩
      · exact ⟨Or.inr (Or.inl ⟨hrL, hntL⟩), IsPseudometricBetweenness.symm
          (IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm hast)
            (IsPseudometricBetweenness.symm (sep_LR hrL hta hntL))).1⟩
    · rcases hst with ⟨hsL, _, _⟩ | ⟨hsL, _⟩ | ⟨hsa_eq, _, _⟩ | ⟨_, _, hta, hntL, hast⟩ <;>
        first | exact absurd hsL hnsL | exact absurd hsa_eq hsa |
          exact ⟨Or.inr (Or.inr (Or.inl ⟨hra_eq, hta, hntL⟩)), hra_eq.symm ▸ hast⟩
    · rcases hst with ⟨hsL, _, _⟩ | ⟨hsL, _⟩ | ⟨hsa_eq, _, _⟩ | ⟨_, _, hta, hntL, hast⟩ <;>
        try first | exact absurd hsL hnsL | exact absurd hsa_eq hsa
      obtain ⟨hart, hrst⟩ := IsPseudometricBetweenness.menger hars hast
      exact ⟨Or.inr (Or.inr (Or.inr ⟨hra, hnrL, hta, hntL, hart⟩)), hrst⟩
  exact ⟨linearOrderOfStrictTotalOrder (anchorLt B a b) hirrefl
    (fun _ _ _ hrs hst ↦ (htrans_and_btw hrs hst).1) htrich,
    fun _ _ _ hrs hst ↦ (htrans_and_btw hrs hst).2⟩

/-- Finite-type specialization of `Metric.exists_isBetweennessLinearOrder_of_forall_isDegenerateFor`
for `5 ≤ Fintype.card V`. -/
theorem exists_isBetweennessLinearOrder_of_fintype {V : Type*} [Fintype V]
    {B : V → V → V → Prop} [IsPseudometricBetweenness B] (hcard : 5 ≤ Fintype.card V)
    (hdeg : ∀ T : Set V, T.ncard = 3 → IsDegenerateFor B T) :
    ∃ l : LinearOrder V, IsBetweennessLinearOrder B l := by
  apply exists_isBetweennessLinearOrder_of_forall_isDegenerateFor _ hdeg
  rw [ENat.card_eq_coe_fintype_card]
  exact Nat.cast_le.mpr hcard

end PseudometricRichmond

section SixPointNineteen

private instance instSubtypePseudometricBetweenness {V : Type*} (B : V → V → V → Prop)
    [IsPseudometricBetweenness B] (P : V → Prop) :
    IsPseudometricBetweenness (fun a b c : {x : V // P x} ↦ B a.val b.val c.val) where
  ne_of_rel h := by
    obtain ⟨h1, h2, h3⟩ := IsPseudometricBetweenness.ne_of_rel h
    exact ⟨fun e ↦ h1 (congrArg Subtype.val e), fun e ↦ h2 (congrArg Subtype.val e),
      fun e ↦ h3 (congrArg Subtype.val e)⟩
  symm h := IsPseudometricBetweenness.symm h
  not_swap_left h := IsPseudometricBetweenness.not_swap_left h
  menger h1 h2 := IsPseudometricBetweenness.menger h1 h2

private lemma exists_deleted_betweennessOrder {V : Type*} [Fintype V] {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] (hV : Fintype.card V = 6) {T₀ : Finset V}
    (hdeg_ne : ∀ T : Set V, T.ncard = 3 → T ≠ (T₀ : Set V) → IsDegenerateFor B T)
    {p : V} (hp : p ∈ T₀) :
    ∃ l : LinearOrder {x : V // x ≠ p},
      IsBetweennessLinearOrder (fun a b c : {x : V // x ≠ p} ↦ B a.val b.val c.val) l := by
  classical
  have hcard5 : 5 ≤ Fintype.card {x : V // x ≠ p} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq p, hV]
  apply exists_isBetweennessLinearOrder_of_fintype hcard5
  intro S hS
  have himg_card : (Subtype.val '' S : Set V).ncard = 3 := by
    rwa [Set.ncard_image_of_injective S Subtype.val_injective]
  have himg_ne : (Subtype.val '' S : Set V) ≠ (T₀ : Set V) := by
    intro heq
    have hp_in : p ∈ (Subtype.val '' S : Set V) := heq ▸ Finset.mem_coe.mpr hp
    rcases hp_in with ⟨⟨q, hqp⟩, _, hqp_eq⟩
    exact hqp hqp_eq
  obtain ⟨r, s, t, hrst_eq, hrst⟩ := hdeg_ne (Subtype.val '' S) himg_card himg_ne
  rcases (hrst_eq ▸ by simp : r ∈ Subtype.val '' S) with ⟨r', hr'S, rfl⟩
  rcases (hrst_eq ▸ by simp : s ∈ Subtype.val '' S) with ⟨s', hs'S, rfl⟩
  rcases (hrst_eq ▸ by simp : t ∈ Subtype.val '' S) with ⟨t', ht'S, rfl⟩
  refine ⟨r', s', t', Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, hrst⟩
  · have hx_val : x.val ∈ ({r'.val, s'.val, t'.val} : Set V) := hrst_eq ▸ ⟨x, hx, rfl⟩
    exact hx_val.imp Subtype.ext fun h ↦ h.imp Subtype.ext Subtype.ext
  · rcases hx with rfl | rfl | rfl <;> assumption

private lemma six_point_rel_of_aligned_orders {V : Type*} {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] {T₀ : Finset V}
    (hdeg_ne : ∀ T : Set V, T.ncard = 3 → T ≠ (T₀ : Set V) → IsDegenerateFor B T)
    {u v w : V} (hu_not : u ∉ T₀) (hv_not : v ∉ T₀) (hw_not : w ∉ T₀)
    {x y z : V} (hx : x ∈ T₀) (hy : y ∈ T₀) (hz : z ∈ T₀)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (lx : LinearOrder {q : V // q ≠ x}) (lz : LinearOrder {q : V // q ≠ z})
    (hlx : IsBetweennessLinearOrder (fun r s t : {q : V // q ≠ x} ↦ B r.val s.val t.val) lx)
    (hlz : IsBetweennessLinearOrder (fun r s t : {q : V // q ≠ z} ↦ B r.val s.val t.val) lz)
    (huvx : lx.lt ⟨u, fun h ↦ hu_not (h ▸ hx)⟩ ⟨v, fun h ↦ hv_not (h ▸ hx)⟩)
    (hvwx : lx.lt ⟨v, fun h ↦ hv_not (h ▸ hx)⟩ ⟨w, fun h ↦ hw_not (h ▸ hx)⟩)
    (huvz : lz.lt ⟨u, fun h ↦ hu_not (h ▸ hz)⟩ ⟨v, fun h ↦ hv_not (h ▸ hz)⟩)
    (hvwz : lz.lt ⟨v, fun h ↦ hv_not (h ▸ hz)⟩ ⟨w, fun h ↦ hw_not (h ▸ hz)⟩)
    (hxzy : lz.lt ⟨x, hxz⟩ ⟨y, hyz⟩)
    (hyxz : lx.lt ⟨y, hxy.symm⟩ ⟨z, hxz.symm⟩) :
    B x y z := by
  have hyu : lx.lt ⟨y, hxy.symm⟩ ⟨u, fun h ↦ hu_not (h ▸ hx)⟩ ↔
      lz.lt ⟨y, hyz⟩ ⟨u, fun h ↦ hu_not (h ▸ hz)⟩ :=
    (hlx.lt_left_iff_of_lt huvx ⟨y, hxy.symm⟩).trans (hlz.lt_left_iff_of_lt huvz ⟨y, hyz⟩).symm
  have hyv : lx.lt ⟨y, hxy.symm⟩ ⟨v, fun h ↦ hv_not (h ▸ hx)⟩ ↔
      lz.lt ⟨y, hyz⟩ ⟨v, fun h ↦ hv_not (h ▸ hz)⟩ :=
    (hlx.lt_left_iff_of_lt hvwx ⟨y, hxy.symm⟩).trans (hlz.lt_left_iff_of_lt hvwz ⟨y, hyz⟩).symm
  have hwy : lx.lt ⟨w, fun h ↦ hw_not (h ▸ hx)⟩ ⟨y, hxy.symm⟩ ↔
      lz.lt ⟨w, fun h ↦ hw_not (h ▸ hz)⟩ ⟨y, hyz⟩ :=
    (hlx.lt_right_iff_of_lt hvwx ⟨y, hxy.symm⟩).trans (hlz.lt_right_iff_of_lt hvwz ⟨y, hyz⟩).symm
  have ne_not_mem : ∀ {p : V → Prop} {q r : V} {hq : p q} {hr : p r},
      q ∉ T₀ → r ∈ T₀ → (⟨q, hq⟩ : {s // p s}) ≠ ⟨r, hr⟩ := by
    rintro p q r hq hr hqT hrT e
    have hqr : q = r := congrArg Subtype.val e
    exact hqT (hqr ▸ hrT)
  by_cases h_case1 : lz.lt ⟨u, fun h ↦ hu_not (h ▸ hz)⟩ ⟨x, hxz⟩
  · have huxy : B u x y := hlz h_case1 hxzy
    have huz_yz := linearOrder_lt_trans lz h_case1 hxzy
    have hux_yx :=
      (linearOrder_lt_trichotomy lx ⟨u, fun h ↦ hu_not (h ▸ hx)⟩ ⟨y, hxy.symm⟩).resolve_right
        fun h ↦ h.elim (fun e ↦ ne_not_mem hu_not hy e)
          (fun h' ↦ linearOrder_lt_asymm lz huz_yz (hyu.mp h'))
    exact (IsPseudometricBetweenness.menger huxy (hlx hux_yx hyxz)).2
  · by_cases h_case2 : lx.lt ⟨z, hxz.symm⟩ ⟨w, fun h ↦ hw_not (h ▸ hx)⟩
    · have hyzw : B y z w := hlx hyxz h_case2
      have hyx_wx := linearOrder_lt_trans lx hyxz h_case2
      have hyz_wz :=
        (linearOrder_lt_trichotomy lz ⟨y, hyz⟩ ⟨w, fun h ↦ hw_not (h ▸ hz)⟩).resolve_right
          fun h ↦ h.elim (fun e ↦ ne_not_mem hw_not hy e.symm)
            (fun h' ↦ linearOrder_lt_asymm lx hyx_wx (hwy.mpr h'))
      exact IsPseudometricBetweenness.symm
        (IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm hyzw)
          (IsPseudometricBetweenness.symm (hlz hxzy hyz_wz))).2
    · have hxzu :=
        ((linearOrder_lt_trichotomy lz ⟨u, fun h ↦ hu_not (h ▸ hz)⟩ ⟨x, hxz⟩).resolve_left
          h_case1).resolve_left fun e ↦ ne_not_mem hu_not hx e
      have hwxz :=
        ((linearOrder_lt_trichotomy lx ⟨z, hxz.symm⟩ ⟨w, fun h ↦ hw_not (h ▸ hx)⟩).resolve_left
          h_case2).resolve_left fun e ↦ ne_not_mem hw_not hz e.symm
      have hxuv : B x u v := hlz hxzu huvz
      have hxvw : B x v w := hlz (linearOrder_lt_trans lz hxzu huvz) hvwz
      have hvwz' : B v w z := hlx hvwx hwxz
      have huvz' : B u v z := hlx huvx (linearOrder_lt_trans lx hvwx hwxz)
      have hxv : x ≠ v := fun h ↦ hv_not (h ▸ hx)
      have hvz : v ≠ z := fun h ↦ hv_not (h ▸ hz)
      have hxvz_deg : IsDegenerateFor B {x, v, z} :=
        hdeg_ne {x, v, z} (ncard_triple_eq_three hxv hvz hxz) fun heq ↦ by
          have hv_in : v ∈ (T₀ : Set V) := heq ▸ by simp
          exact hv_not hv_in
      have hxvz : B x v z := by
        rw [isDegenerateFor_triple_iff hxv hvz hxz] at hxvz_deg
        rcases hxvz_deg with hxvz | hvxz | hxzv
        · exact hxvz
        · exact absurd (IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm hvxz)
            (IsPseudometricBetweenness.symm huvz')).2
            (IsPseudometricBetweenness.not_swap_right hxuv)
        · exact absurd (IsPseudometricBetweenness.menger hxzv hxvw).2
            (IsPseudometricBetweenness.not_swap_right (IsPseudometricBetweenness.symm hvwz'))
      rcases linearOrder_lt_trichotomy lx ⟨v, fun h ↦ hv_not (h ▸ hx)⟩ ⟨y, hxy.symm⟩
          with hvxy | h_eq | hyxv
      · exact IsPseudometricBetweenness.symm
          (IsPseudometricBetweenness.menger (IsPseudometricBetweenness.symm (hlx hvxy hyxz))
            (IsPseudometricBetweenness.symm hxvz)).1
      · exact absurd h_eq (ne_not_mem hv_not hy)
      · exact (IsPseudometricBetweenness.menger (hlz hxzy (hyv.mp hyxv)) hxvz).1

/-- **Chvátal–Kantor Six-Point 19-of-20 Theorem (Pseudometric Generalization)**: in any `6`-point
type `V` equipped with a pseudometric betweenness `B`, if at least `19` three-element subsets of
`V` are degenerate for `B`, then all `20` three-element subsets of `V` are degenerate for `B`. -/
theorem forall_isDegenerateFor_of_card_eq_six {V : Type*} [Fintype V] {B : V → V → V → Prop}
    [IsPseudometricBetweenness B] (hV : Fintype.card V = 6) {E : Finset (Finset V)}
    (hE_card : ∀ T ∈ E, #T = 3) (hE_nineteen : 19 ≤ #E)
    (hE_deg : ∀ T ∈ E, IsDegenerateFor B (T : Set V)) :
    ∀ T : Set V, T.ncard = 3 → IsDegenerateFor B T := by
  classical
  let U3 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 3
  have hU3_card : #U3 = 20 := by
    rw [Finset.card_powersetCard, Finset.card_univ, hV]; rfl
  have hE_sub : E ⊆ U3 := fun T hT ↦ by simp [U3, Finset.mem_powersetCard, hE_card T hT]
  have hE_le : #E ≤ 20 := hU3_card ▸ Finset.card_le_card hE_sub
  by_cases hE20 : #E = 20
  · have hE_eq : E = U3 := Finset.eq_of_subset_of_card_le hE_sub (by omega)
    intro T hT
    have hTf : T.toFinset ∈ E := by
      rw [hE_eq]; simp [U3, Finset.mem_powersetCard, ← Set.ncard_eq_toFinset_card' T, hT]
    simpa using hE_deg T.toFinset hTf
  · have hsdiff_card : #(U3 \ E) = 1 := by
      rw [Finset.card_sdiff_of_subset hE_sub, hU3_card]; omega
    obtain ⟨T₀, hT₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hT₀_card : #T₀ = 3 :=
      (Finset.mem_powersetCard.mp
        (Finset.mem_sdiff.mp (hT₀_eq ▸ Finset.mem_singleton_self T₀)).1).2
    have hdeg_ne : ∀ T : Set V, T.ncard = 3 → T ≠ (T₀ : Set V) → IsDegenerateFor B T := by
      intro T hT hne
      have hTf_U3 : T.toFinset ∈ U3 := by
        simp [U3, Finset.mem_powersetCard, ← Set.ncard_eq_toFinset_card' T, hT]
      have hTf_E : T.toFinset ∈ E := by
        by_contra hnotE
        have hmem : T.toFinset ∈ U3 \ E := Finset.mem_sdiff.mpr ⟨hTf_U3, hnotE⟩
        rw [hT₀_eq, Finset.mem_singleton] at hmem
        exact hne (by simpa using congrArg (fun F : Finset V ↦ (F : Set V)) hmem)
      simpa using hE_deg T.toFinset hTf_E
    suffices hT₀_deg : IsDegenerateFor B (T₀ : Set V) by
      exact fun T hT ↦ if h : T = (T₀ : Set V) then h ▸ hT₀_deg else hdeg_ne T hT h
    have hcompl_card : #(Finset.univ \ T₀) = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T₀), Finset.card_univ, hV, hT₀_card]
    obtain ⟨u₀, v₀, w₀, hu₀v₀, hu₀w₀, hv₀w₀, hcompl_eq⟩ := Finset.card_eq_three.mp hcompl_card
    obtain ⟨a₀, b₀, c₀, ha₀b₀, ha₀c₀, hb₀c₀, hT₀_abc⟩ := Finset.card_eq_three.mp hT₀_card
    have not_mem_of_compl : ∀ q : V, q ∈ ({u₀, v₀, w₀} : Finset V) → q ∉ T₀ := fun q hq ↦
      (Finset.mem_sdiff.mp (hcompl_eq ▸ hq)).2
    have hu₀_not : u₀ ∉ T₀ := not_mem_of_compl u₀ (by simp)
    obtain ⟨u, v, w, huvw_set, huvw_B⟩ :=
      hdeg_ne {u₀, v₀, w₀} (ncard_triple_eq_three hu₀v₀ hv₀w₀ hu₀w₀) fun heq ↦ by
        have : u₀ ∈ (T₀ : Set V) := heq ▸ by simp
        exact hu₀_not this
    have not_mem_of_uvw : ∀ q ∈ ({u, v, w} : Set V), q ∉ T₀ := fun q hq ↦ by
      rw [← huvw_set] at hq
      rcases hq with rfl | rfl | rfl <;> exact not_mem_of_compl _ (by simp)
    have hu_not : u ∉ T₀ := not_mem_of_uvw u (by simp)
    have hv_not : v ∉ T₀ := not_mem_of_uvw v (by simp)
    have hw_not : w ∉ T₀ := not_mem_of_uvw w (by simp)
    have aligned_order : ∀ (p : V) (hp : p ∈ T₀), ∃ l : LinearOrder {q : V // q ≠ p},
        IsBetweennessLinearOrder (fun r s t : {q : V // q ≠ p} ↦ B r.val s.val t.val) l ∧
          l.lt ⟨u, fun h ↦ hu_not (h ▸ hp)⟩ ⟨v, fun h ↦ hv_not (h ▸ hp)⟩ ∧
          l.lt ⟨v, fun h ↦ hv_not (h ▸ hp)⟩ ⟨w, fun h ↦ hw_not (h ▸ hp)⟩ := by
      intro p hp
      obtain ⟨l, hl⟩ := exists_deleted_betweennessOrder hV hdeg_ne hp
      have h_rel : B (⟨u, fun h ↦ hu_not (h ▸ hp)⟩ : {q : V // q ≠ p}).val
          (⟨v, fun h ↦ hv_not (h ▸ hp)⟩ : {q : V // q ≠ p}).val
          (⟨w, fun h ↦ hw_not (h ▸ hp)⟩ : {q : V // q ≠ p}).val := huvw_B
      rcases (hl.rel_iff).mp h_rel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨l, hl, h1, h2⟩
      · exact ⟨reverseLinearOrder l, hl.reverseLinearOrder, h2, h1⟩
    have ha₀_mem : a₀ ∈ T₀ := hT₀_abc ▸ by simp
    have hb₀_mem : b₀ ∈ T₀ := hT₀_abc ▸ by simp
    have hc₀_mem : c₀ ∈ T₀ := hT₀_abc ▸ by simp
    obtain ⟨la₀, hla₀, huva₀, hvwa₀⟩ := aligned_order a₀ ha₀_mem
    obtain ⟨lb₀, hlb₀, huvb₀, hvwb₀⟩ := aligned_order b₀ hb₀_mem
    obtain ⟨lc₀, hlc₀, huvc₀, hvwc₀⟩ := aligned_order c₀ hc₀_mem
    have hab_c₀ := (linearOrder_lt_trichotomy lc₀ ⟨a₀, ha₀c₀⟩ ⟨b₀, hb₀c₀⟩).imp_right
      fun h ↦ h.resolve_left fun e ↦ ha₀b₀ (congrArg Subtype.val e)
    have hbc_a₀ := (linearOrder_lt_trichotomy la₀ ⟨b₀, ha₀b₀.symm⟩ ⟨c₀, ha₀c₀.symm⟩).imp_right
      fun h ↦ h.resolve_left fun e ↦ hb₀c₀ (congrArg Subtype.val e)
    have hac_b₀ := (linearOrder_lt_trichotomy lb₀ ⟨a₀, ha₀b₀⟩ ⟨c₀, hb₀c₀.symm⟩).imp_right
      fun h ↦ h.resolve_left fun e ↦ ha₀c₀ (congrArg Subtype.val e)
    have hT₀_set : (T₀ : Set V) = {a₀, b₀, c₀} := by simp [hT₀_abc]
    rcases hab_c₀ with hab_c | hba_c
    · rcases hbc_a₀ with hbc_a | hcb_a
      · exact ⟨a₀, b₀, c₀, hT₀_set, six_point_rel_of_aligned_orders hdeg_ne hu_not hv_not hw_not
          ha₀_mem hb₀_mem hc₀_mem ha₀b₀ hb₀c₀ ha₀c₀ la₀ lc₀ hla₀ hlc₀ huva₀ hvwa₀ huvc₀ hvwc₀
          hab_c hbc_a⟩
      · rcases hac_b₀ with hac_b | hca_b
        · exact ⟨a₀, c₀, b₀, by rw [hT₀_set]; ext; simp; tauto,
            six_point_rel_of_aligned_orders hdeg_ne hu_not hv_not hw_not ha₀_mem hc₀_mem hb₀_mem
              ha₀c₀ hb₀c₀.symm ha₀b₀ la₀ lb₀ hla₀ hlb₀ huva₀ hvwa₀ huvb₀ hvwb₀ hac_b hcb_a⟩
        · exact ⟨c₀, a₀, b₀, by rw [hT₀_set]; ext; simp; tauto,
            six_point_rel_of_aligned_orders hdeg_ne hu_not hv_not hw_not hc₀_mem ha₀_mem hb₀_mem
              ha₀c₀.symm ha₀b₀ hb₀c₀.symm lc₀ lb₀ hlc₀ hlb₀ huvc₀ hvwc₀ huvb₀ hvwb₀ hca_b hab_c⟩
    · rcases hac_b₀ with hac_b | hca_b
      · exact ⟨b₀, a₀, c₀, by rw [hT₀_set]; ext; simp; tauto,
          six_point_rel_of_aligned_orders hdeg_ne hu_not hv_not hw_not hb₀_mem ha₀_mem hc₀_mem
            ha₀b₀.symm ha₀c₀ hb₀c₀ lb₀ lc₀ hlb₀ hlc₀ huvb₀ hvwb₀ huvc₀ hvwc₀ hba_c hac_b⟩
      · rcases hbc_a₀ with hbc_a | hcb_a
        · exact ⟨b₀, c₀, a₀, by rw [hT₀_set]; ext; simp; tauto,
            six_point_rel_of_aligned_orders hdeg_ne hu_not hv_not hw_not hb₀_mem hc₀_mem ha₀_mem
              hb₀c₀ ha₀c₀.symm ha₀b₀.symm lb₀ la₀ hlb₀ hla₀ huvb₀ hvwb₀ huva₀ hvwa₀ hbc_a hca_b⟩
        · exact ⟨c₀, b₀, a₀, by rw [hT₀_set]; ext; simp; tauto,
            six_point_rel_of_aligned_orders hdeg_ne hu_not hv_not hw_not hc₀_mem hb₀_mem ha₀_mem
              hb₀c₀.symm ha₀b₀.symm ha₀c₀.symm lc₀ la₀ hlc₀ hla₀ huvc₀ hvwc₀ huva₀ hvwa₀
              hcb_a hba_c⟩

end SixPointNineteen

end Metric

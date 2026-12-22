module

public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Hom.CompleteLattice

/-!
# The Well-Below Relation and Raney's Completely Distributive Lattice Theorem

This file develops Raney's (1953) / Flagg's totally-below (well-below) relation
`PaperLib.Order.WellBelow` ($a \lhd b$) on an arbitrary complete lattice `L`: an element `a` is
*well below* `b` if every subset `S : Set L` with `b ≤ sSup S` contains an element `s ∈ S` such
that `a ≤ s`.

We establish the basic order-theoretic calculus of `PaperLib.Order.WellBelow`, prove **Raney's
Theorem** characterizing completely distributive lattices as precisely those complete lattices in
which every element is the supremum of the elements well below it, prove the resulting
interpolation property on completely distributive lattices, and give concrete characterizations on
complete linear orders (including densely ordered ones) and on powersets `Set α`. All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.Order.WellBelow`: the totally-below / well-below relation $a \lhd b$ on a complete
  lattice.
- `PaperLib.Order.completelyDistribLatticeOfEqsSupWellBelow`: Raney's constructor of a
  `CompletelyDistribLattice` from `∀ b, b = sSup {a | WellBelow a b}`.

## Main results

- `PaperLib.Order.wellBelow_def`, `PaperLib.Order.wellBelow_iff`: definitional and `grind`-indexed
  characterizations.
- `PaperLib.Order.WellBelow.le`, `PaperLib.Order.WellBelow.trans_le`,
  `PaperLib.Order.WellBelow.le_trans`, `PaperLib.Order.WellBelow.trans`: order compatibility and
  transitivity.
- `PaperLib.Order.bot_wellBelow_iff`, `PaperLib.Order.not_wellBelow_bot`,
  `PaperLib.Order.bot_wellBelow_top_iff`: behavior at `⊥` and `⊤`.
- `PaperLib.Order.wellBelow_sSup_iff`, `PaperLib.Order.wellBelow_iSup_iff`,
  `PaperLib.Order.wellBelow_sup_iff`, `PaperLib.OrderIso.wellBelow_iff`: interaction with suprema
  and order isomorphisms.
- `PaperLib.Order.eq_sSup_wellBelow`,
  `PaperLib.Order.completelyDistribLatticeOfEqsSupWellBelow_def`,
  `PaperLib.Order.nonempty_completelyDistribLattice_iff_forall_eq_sSup_wellBelow`: **Raney's
  Theorem**.
- `PaperLib.Order.WellBelow.exists_between`: interpolation property in completely distributive
  lattices.
- `PaperLib.Order.wellBelow_of_lt`, `PaperLib.Order.wellBelow_iff_lt`,
  `PaperLib.Order.wellBelow_set_iff`: concrete characterizations on complete linear orders and
  powersets.

## References

- G. N. Raney, *Completely Distributive Complete Lattices*, Proc. Amer. Math. Soc. **3** (1952),
  677--680, doi:10.1090/s0002-9939-1952-0052392-3.
- G. N. Raney, *A Subdirect-Union Representation for Completely Distributive Complete Lattices*,
  Proc. Amer. Math. Soc. **4** (1953), 518--522, doi:10.1090/s0002-9939-1953-0058568-4.
- R. C. Flagg, *Quantales and continuity spaces*, Algebra Universalis **37** (1997), 257--276,
  doi:10.1007/s000120050018.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin-New York, 1980,
  ISBN 3-540-10111-X, doi:10.1007/978-3-642-67678-9, MR614752.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, ISBN 0-521-78451-4, doi:10.1017/cbo9780511809088, MR1902334.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011, ISBN 978-3-0348-0018-1,
  doi:10.1007/978-3-0348-0018-1, MR2768581.
* César López-Pastor, Tatiana Pedraza, Jesús Rodríguez-López, *Quasi-pseudometric modular spaces
  as $\mathscr{Q}$-categories*, arXiv:2604.27588 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Order

section CompleteLattice

variable {L : Type*} [CompleteLattice L]

/-- An element `a` of a complete lattice `L` is **well below** (or **totally below**) `b` if every
subset `S : Set L` satisfying `b ≤ sSup S` contains an element `s ∈ S` with `a ≤ s`. -/
@[expose]
def WellBelow (a b : L) : Prop :=
  ∀ S : Set L, b ≤ sSup S → ∃ s ∈ S, a ≤ s

/-- Definitional formula for `PaperLib.Order.WellBelow`. -/
theorem wellBelow_def (a b : L) :
    WellBelow a b = ∀ S : Set L, b ≤ sSup S → ∃ s ∈ S, a ≤ s := rfl

/-- Characterization of `PaperLib.Order.WellBelow`. -/
@[grind =]
theorem wellBelow_iff {a b : L} :
    WellBelow a b ↔ ∀ S : Set L, b ≤ sSup S → ∃ s ∈ S, a ≤ s := Iff.rfl

/-- If `a` is well below `b`, then `a ≤ b`. -/
theorem WellBelow.le {a b : L} (h : WellBelow a b) : a ≤ b := by
  obtain ⟨s, hs, has⟩ := h {b} (by rw [sSup_singleton])
  rw [Set.mem_singleton_iff] at hs
  exact hs ▸ has

/-- Right monotonicity of `PaperLib.Order.WellBelow`: `WellBelow a b` and `b ≤ c` imply
`WellBelow a c`. -/
theorem WellBelow.trans_le {a b c : L} (hab : WellBelow a b) (hbc : b ≤ c) : WellBelow a c :=
  fun S hcS ↦ hab S (hbc.trans hcS)

/-- Left anti-monotonicity of `PaperLib.Order.WellBelow`: `a ≤ b` and `WellBelow b c` imply
`WellBelow a c`. -/
theorem WellBelow.le_trans {a b c : L} (hab : a ≤ b) (hbc : WellBelow b c) : WellBelow a c :=
  fun S hcS ↦ let ⟨s, hs, hbs⟩ := hbc S hcS; ⟨s, hs, hab.trans hbs⟩

/-- Transitivity of `PaperLib.Order.WellBelow`. -/
theorem WellBelow.trans {a b c : L} (hab : WellBelow a b) (hbc : WellBelow b c) : WellBelow a c :=
  hab.trans_le hbc.le

/-- `⊥` is well below `a` if and only if `a ≠ ⊥`. -/
@[simp, grind =]
theorem bot_wellBelow_iff {a : L} : WellBelow (⊥ : L) a ↔ a ≠ ⊥ := by
  refine ⟨fun h ha ↦ ?_, fun ha S hS ↦ ?_⟩
  · obtain ⟨s, hs, -⟩ := h ∅ (by rw [ha, sSup_empty])
    exact hs.elim
  · rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact (ha (le_bot_iff.mp (hS.trans_eq sSup_empty))).elim
    · exact ⟨s, hs, bot_le⟩

/-- No element is well below `⊥`. -/
@[simp]
theorem not_wellBelow_bot {a : L} : ¬ WellBelow a (⊥ : L) := fun h ↦ by
  obtain ⟨_, hs, -⟩ := h ∅ (by rw [sSup_empty])
  exact hs.elim

/-- `⊥` is well below `⊤` if and only if `L` is nontrivial. -/
@[grind =]
theorem bot_wellBelow_top_iff : WellBelow (⊥ : L) (⊤ : L) ↔ Nontrivial L := by
  rw [bot_wellBelow_iff]
  exact ⟨fun h ↦ ⟨⟨⊤, ⊥, h⟩⟩, fun _ h ↦ top_ne_bot h⟩

/-- `a` is well below `sSup B` if and only if `a` is well below some `b ∈ B`. -/
@[grind =]
theorem wellBelow_sSup_iff {a : L} {B : Set L} :
    WellBelow a (sSup B) ↔ ∃ b ∈ B, WellBelow a b := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hbB, hab⟩ ↦ hab.trans_le (le_sSup hbB)⟩
  by_contra hnot
  push Not at hnot
  have hS : ∀ b ∈ B, ∃ S : Set L, b ≤ sSup S ∧ ∀ s ∈ S, ¬ a ≤ s := fun b hbB ↦ by
    have hnb := hnot b hbB
    rw [wellBelow_iff] at hnb
    push Not at hnb
    exact hnb
  choose S hS using hS
  let U : Set L := ⋃ (b : L) (hb : b ∈ B), S b hb
  have hsup : sSup B ≤ sSup U := sSup_le fun b hbB ↦
    (hS b hbB).1.trans (sSup_le_sSup fun s hs ↦ Set.mem_iUnion₂.mpr ⟨b, hbB, hs⟩)
  obtain ⟨s, hsU, has⟩ := h U hsup
  obtain ⟨b, hbB, hsS⟩ := Set.mem_iUnion₂.mp hsU
  exact (hS b hbB).2 s hsS has

/-- `a` is well below `⨆ i, f i` if and only if `a` is well below `f i` for some `i`. -/
@[grind =]
theorem wellBelow_iSup_iff {ι : Sort*} {a : L} {f : ι → L} :
    WellBelow a (⨆ i, f i) ↔ ∃ i, WellBelow a (f i) := by
  rw [iSup, wellBelow_sSup_iff]
  simp only [Set.mem_range, exists_exists_eq_and]

/-- `a` is well below `b ⊔ c` if and only if `a` is well below `b` or well below `c`. -/
@[simp, grind =]
theorem wellBelow_sup_iff {a b c : L} :
    WellBelow a (b ⊔ c) ↔ WellBelow a b ∨ WellBelow a c := by
  rw [← sSup_pair, wellBelow_sSup_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]

end CompleteLattice

end Order

namespace OrderIso

section OrderIso

variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- An order isomorphism between complete lattices preserves and reflects
`PaperLib.Order.WellBelow`. -/
@[simp, grind =]
theorem wellBelow_iff (e : L ≃o M) {a b : L} :
    Order.WellBelow (e a) (e b) ↔ Order.WellBelow a b := by
  refine ⟨fun h S hbS ↦ ?_, fun h T hebT ↦ ?_⟩
  · have h' : e b ≤ sSup (e '' S) := by
      rw [← sSupHomClass.map_sSup e]
      exact e.monotone hbS
    obtain ⟨t, ⟨s, hsS, rfl⟩, hle⟩ := h (e '' S) h'
    exact ⟨s, hsS, e.le_iff_le.mp hle⟩
  · have h' : b ≤ sSup (e.symm '' T) := by
      rw [← sSupHomClass.map_sSup e.symm]
      simpa only [e.symm_apply_apply] using e.symm.monotone hebT
    obtain ⟨s, ⟨t, htT, rfl⟩, hle⟩ := h (e.symm '' T) h'
    exact ⟨t, htT, by simpa only [e.apply_symm_apply] using e.monotone hle⟩

end OrderIso

end OrderIso

namespace Order

section Raney

/-- **Raney's Theorem (forward direction).** In a completely distributive lattice `L`, every element
`b` equals the supremum of all elements well below `b`. -/
theorem eq_sSup_wellBelow {L : Type*} [CompletelyDistribLattice L] (b : L) :
    b = sSup {a : L | WellBelow a b} := by
  refine le_antisymm ?_ (sSup_le fun a ha ↦ ha.le)
  let I : Type _ := {S : Set L // b ≤ sSup S}
  have hle : b ≤ ⨅ S : I, ⨆ s : S.val, (s : L) :=
    le_iInf fun S ↦ by
      rw [← sSup_eq_iSup']
      exact S.property
  rw [iInf_iSup_eq] at hle
  refine hle.trans (iSup_le fun g ↦ le_sSup ?_)
  intro S hbS
  refine ⟨(g ⟨S, hbS⟩ : L), (g ⟨S, hbS⟩).property, iInf_le (fun T : I ↦ (g T : L)) ⟨S, hbS⟩⟩

/-- **Raney's Theorem (converse).** A complete lattice `L` in which every element is the supremum of
the elements well below it is a completely distributive lattice. -/
@[expose, instance_reducible]
def completelyDistribLatticeOfEqsSupWellBelow {L : Type*} [CompleteLattice L]
    (h : ∀ b : L, b = sSup {a : L | WellBelow a b}) : CompletelyDistribLattice L :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun {ι} {κ} f ↦ by
        refine le_antisymm ?_ le_iInf_iSup
        rw [h (⨅ i, ⨆ j, f i j)]
        refine sSup_le fun a ha ↦ ?_
        have hchoice : ∀ i : ι, ∃ j : κ i, a ≤ f i j := fun i ↦ by
          have hai : WellBelow a (⨆ j, f i j) := ha.trans_le (iInf_le _ i)
          obtain ⟨s, ⟨j, rfl⟩, has⟩ := hai (Set.range (f i)) le_rfl
          exact ⟨j, has⟩
        choose g hg using hchoice
        exact le_iSup_of_le g (le_iInf hg) }

/-- Definitional formula for `PaperLib.Order.completelyDistribLatticeOfEqsSupWellBelow`. -/
theorem completelyDistribLatticeOfEqsSupWellBelow_def {L : Type*} [CompleteLattice L]
    (h : ∀ b : L, b = sSup {a : L | WellBelow a b}) :
    completelyDistribLatticeOfEqsSupWellBelow h =
      CompletelyDistribLattice.ofMinimalAxioms
        { iInf_iSup_eq := fun {ι} {κ} f ↦ by
            refine le_antisymm ?_ le_iInf_iSup
            rw [h (⨅ i, ⨆ j, f i j)]
            refine sSup_le fun a ha ↦ ?_
            have hchoice : ∀ i : ι, ∃ j : κ i, a ≤ f i j := fun i ↦ by
              have hai : WellBelow a (⨆ j, f i j) := ha.trans_le (iInf_le _ i)
              obtain ⟨s, ⟨j, rfl⟩, has⟩ := hai (Set.range (f i)) le_rfl
              exact ⟨j, has⟩
            choose g hg using hchoice
            exact le_iSup_of_le g (le_iInf hg) } := rfl

/-- **Raney's Theorem (1953).** A complete lattice `L` admits a compatible
`CompletelyDistribLattice` structure (with the same `CompleteLattice`) if and only if every element
`b : L` is the supremum of all elements well below `b`. -/
theorem nonempty_completelyDistribLattice_iff_forall_eq_sSup_wellBelow {L : Type*}
    [inst : CompleteLattice L] :
    (∃ c : CompletelyDistribLattice L, c.toCompleteLattice = inst) ↔
      ∀ b : L, b = sSup {a : L | WellBelow a b} :=
  ⟨fun ⟨c, hc⟩ ↦ hc ▸ @eq_sSup_wellBelow L c,
    fun h ↦ ⟨completelyDistribLatticeOfEqsSupWellBelow h, rfl⟩⟩

/-- **Interpolation property.** In a completely distributive lattice, whenever `WellBelow a b`,
there exists `c` with `WellBelow a c` and `WellBelow c b`. -/
theorem WellBelow.exists_between {L : Type*} [CompletelyDistribLattice L] {a b : L}
    (hab : WellBelow a b) : ∃ c : L, WellBelow a c ∧ WellBelow c b := by
  have hmem : WellBelow a (sSup {c : L | WellBelow c b}) := by
    rwa [← eq_sSup_wellBelow b]
  obtain ⟨c, hcb, hac⟩ := wellBelow_sSup_iff.mp hmem
  exact ⟨c, hac, hcb⟩

end Raney

section Concrete

/-- In a complete linear order, strict inequality `x < y` implies `WellBelow x y`. -/
theorem wellBelow_of_lt {L : Type*} [CompleteLinearOrder L] {x y : L} (hxy : x < y) :
    WellBelow x y := fun S hyS ↦ by
  by_contra hnot
  push Not at hnot
  have hle : sSup S ≤ x := sSup_le fun s hs ↦ le_of_lt (hnot s hs)
  exact not_lt_of_ge (hyS.trans hle) hxy

/-- In a densely ordered complete linear order, `WellBelow x y` holds if and only if `x < y`. -/
@[simp, grind =]
theorem wellBelow_iff_lt {L : Type*} [CompleteLinearOrder L] [DenselyOrdered L] {x y : L} :
    WellBelow x y ↔ x < y := by
  refine ⟨fun h ↦ ?_, wellBelow_of_lt⟩
  rcases lt_or_eq_of_le h.le with hlt | rfl
  · exact hlt
  · obtain ⟨s, hs, hxs⟩ := h {z : L | z < x} (by
      by_contra hnot
      have hlt : sSup {z : L | z < x} < x := lt_of_not_ge hnot
      obtain ⟨w, hlw, hwx⟩ := exists_between hlt
      exact not_lt_of_ge (le_sSup hwx) hlw)
    exact (not_le_of_gt hs hxs).elim

/-- In a powerset `Set α`, a nonempty set `A` is well below a set `B` if and only if
`A = {b}` for some `b ∈ B`. -/
theorem wellBelow_set_iff {α : Type*} {A B : Set α} (hA : A.Nonempty) :
    WellBelow A B ↔ ∃ b ∈ B, A = {b} := by
  refine ⟨fun h ↦ ?_, fun ⟨b, hbB, hAb⟩ S hBS ↦ ?_⟩
  · have hcov : B ≤ sSup ((fun b : α ↦ ({b} : Set α)) '' B) := by
      intro b hbB
      rw [Set.sSup_eq_sUnion]
      exact Set.mem_sUnion.mpr ⟨{b}, ⟨b, hbB, rfl⟩, Set.mem_singleton b⟩
    obtain ⟨s, ⟨b, hbB, rfl⟩, hAs⟩ := h _ hcov
    refine ⟨b, hbB, Set.Subset.antisymm hAs ?_⟩
    obtain ⟨a, haA⟩ := hA
    have hab : a = b := Set.mem_singleton_iff.mp (hAs haA)
    exact Set.singleton_subset_iff.mpr (hab ▸ haA)
  · have hbU : b ∈ ⋃₀ S := by
      rw [← Set.sSup_eq_sUnion]
      exact hBS hbB
    obtain ⟨s, hsS, hbs⟩ := Set.mem_sUnion.mp hbU
    exact ⟨s, hsS, by rw [hAb]; exact Set.singleton_subset_iff.mpr hbs⟩

end Concrete

end Order

end PaperLib

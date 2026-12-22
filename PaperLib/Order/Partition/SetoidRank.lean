module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Equivalence Relation Rank, Two-Element Merges, and Sylvester Inequality

The class-count rank `Setoid.numClasses` on equivalence relations (`Setoid X`), the elementary
two-element merge equivalence relation `Setoid.pairSetoid` relating a pair `x, y : X`, the exact
one-step class-count decrement formula for adjoining `pairSetoid x y`, and the Sylvester-type
submodularity inequality
`ε.numClasses + η.numClasses ≤ (ε ⊔ η).numClasses + Fintype.card X`
(with its `[Finite X]` `Nat.card X` form) together with nontrivial equality and strict-inequality
witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- `Setoid.numClasses`, `Setoid.numClasses_def`, `Setoid.numClasses_eq_fintype_card`:
  cardinality `Nat.card (Quotient ε)` of equivalence classes of `ε : Setoid X`.
- `Setoid.numClasses_bot_eq_natCard`, `Setoid.numClasses_bot`, `Setoid.numClasses_top`,
  `Setoid.numClasses_of_isEmpty`, `Setoid.numClasses_pos`, `Setoid.numClasses_le_natCard`,
  `Setoid.numClasses_le_card`: boundary values and basic bounds for `Setoid.numClasses`.
- `Setoid.numClasses_anti`, `Setoid.numClasses_eq_iff_eq_of_le`, `Setoid.numClasses_lt_of_lt`,
  `Setoid.numClasses_eq_natCard_iff`, `Setoid.numClasses_eq_card_iff`,
  `Setoid.numClasses_eq_one_iff`: antitonicity, strict decrease under strict coarsening, and
  extremal characterizations on finite types.
- `Setoid.pairSetoid`, `Setoid.pairSetoid_def`, `Setoid.pairSetoid_iff`,
  `Setoid.pairSetoid_self`, `Setoid.pairSetoid_comm`, `Setoid.pairSetoid_le_iff`,
  `Setoid.sup_pairSetoid_eq_left`, `Setoid.sup_pairSetoid_r_iff`:
  elementary two-element merge equivalence relation and explicit formula for `ε ⊔ pairSetoid x y`.
- `Setoid.numClasses_sup_pairSetoid_add_one`,
  `Setoid.numClasses_le_numClasses_sup_pairSetoid_add_one`,
  `Setoid.exists_eq_sup_pairSetoid_of_ne_bot`:
  one-step class-count decrement and splitting of non-discrete equivalence relations.
- `Setoid.numClasses_add_numClasses_le_natCard`, `Setoid.numClasses_add_numClasses_le`:
  Sylvester inequality for equivalence relations on finite types.
- `Setoid.nontrivial_setoid_fin_three`, `Setoid.exists_numClasses_sup_pairSetoid_add_one_fin_three`,
  `Setoid.exists_sylvester_eq_fin_three`, `Setoid.exists_sylvester_strict_fin_four`:
  non-vacuity, active decrement witness, equality case, and strict-inequality case on `Fin 3`
  and `Fin 4`.

## References

* James East, Robert D. Gray, P. A. Azeef Muhammed, Nik Ruškuc, *Twisted products of monoids*,
  arXiv:2507.04486 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Setoid

section NumClasses

variable {X : Type*}

/-- Number of equivalence classes of an equivalence relation `ε : Setoid X`, defined as
`Nat.card (Quotient ε)`. -/
noncomputable def numClasses (ε : Setoid X) : ℕ :=
  Nat.card (Quotient ε)

/-- Definitional formula for `Setoid.numClasses`. -/
theorem numClasses_def (ε : Setoid X) : ε.numClasses = Nat.card (Quotient ε) :=
  rfl

/-- When `Quotient ε` carries a `Fintype` instance, `ε.numClasses` equals
`Fintype.card (Quotient ε)`. -/
theorem numClasses_eq_fintype_card (ε : Setoid X) [Fintype (Quotient ε)] :
    ε.numClasses = Fintype.card (Quotient ε) :=
  Nat.card_eq_fintype_card

/-- The discrete equivalence relation `⊥ : Setoid X` has `Nat.card X` classes. -/
theorem numClasses_bot_eq_natCard (X : Type*) :
    (⊥ : Setoid X).numClasses = Nat.card X :=
  Nat.card_congr quotientBotEquiv

/-- On a `Fintype X`, the discrete equivalence relation `⊥ : Setoid X` has `Fintype.card X`
classes. -/
@[simp]
theorem numClasses_bot (X : Type*) [Fintype X] :
    (⊥ : Setoid X).numClasses = Fintype.card X := by
  rw [numClasses_bot_eq_natCard, Nat.card_eq_fintype_card]

/-- On a nonempty type `X`, the indiscrete equivalence relation `⊤ : Setoid X` has `1` class. -/
@[simp]
theorem numClasses_top (X : Type*) [Nonempty X] :
    (⊤ : Setoid X).numClasses = 1 := by
  have : Subsingleton (Quotient (⊤ : Setoid X)) := Quotient.subsingleton_iff.mpr rfl
  have : Nonempty (Quotient (⊤ : Setoid X)) := Nonempty.map Quotient.mk'' ‹_›
  exact Nat.card_unique

/-- On an empty type `X`, every equivalence relation `ε : Setoid X` has `0` classes. -/
@[simp]
theorem numClasses_of_isEmpty [IsEmpty X] (ε : Setoid X) :
    ε.numClasses = 0 :=
  Nat.card_of_isEmpty

/-- On a finite nonempty type `X`, every equivalence relation `ε : Setoid X` has at least one
class. -/
theorem numClasses_pos [Finite X] [Nonempty X] (ε : Setoid X) :
    0 < ε.numClasses := by
  have : Nonempty (Quotient ε) := Nonempty.map Quotient.mk'' ‹_›
  exact Nat.card_pos

/-- On a finite type `X`, the number of classes of `ε : Setoid X` is at most `Nat.card X`. -/
theorem numClasses_le_natCard [Finite X] (ε : Setoid X) :
    ε.numClasses ≤ Nat.card X :=
  Nat.card_le_card_of_surjective Quotient.mk'' Quotient.mk''_surjective

/-- On a `Fintype X`, the number of classes of `ε : Setoid X` is at most `Fintype.card X`. -/
theorem numClasses_le_card [Fintype X] (ε : Setoid X) :
    ε.numClasses ≤ Fintype.card X := by
  simpa only [Nat.card_eq_fintype_card] using ε.numClasses_le_natCard

/-- On a finite type `X`, coarsening an equivalence relation (`ε ≤ η`) does not increase the
number of equivalence classes. -/
theorem numClasses_anti [Finite X] {ε η : Setoid X} (h : ε ≤ η) :
    η.numClasses ≤ ε.numClasses :=
  Nat.card_le_card_of_surjective (map_of_le h)
    (Quotient.ind fun x ↦ ⟨Quotient.mk ε x, rfl⟩)

/-- For finite equivalence relations satisfying `ε ≤ η`, equality of class counts characterizes
equality `ε = η`. -/
theorem numClasses_eq_iff_eq_of_le [Finite X] {ε η : Setoid X} (h : ε ≤ η) :
    η.numClasses = ε.numClasses ↔ ε = η := by
  refine ⟨fun hcard ↦ le_antisymm h fun x y hxy ↦ ?_, fun heq ↦ by rw [heq]⟩
  have hsurj : Function.Surjective (map_of_le h) :=
    Quotient.ind fun a ↦ ⟨Quotient.mk ε a, rfl⟩
  have hinj : Function.Injective (map_of_le h) :=
    (hsurj.bijective_of_nat_card_le hcard.ge).injective
  exact Quotient.exact (hinj (Quotient.sound hxy))

/-- On a finite type `X`, strictly coarsening an equivalence relation (`ε < η`) strictly decreases
the number of equivalence classes. -/
theorem numClasses_lt_of_lt [Finite X] {ε η : Setoid X} (h : ε < η) :
    η.numClasses < ε.numClasses := by
  refine lt_of_le_of_ne (numClasses_anti h.le) fun hcard ↦ ?_
  exact h.ne ((numClasses_eq_iff_eq_of_le h.le).mp hcard)

/-- On a finite type `X`, `ε.numClasses = Nat.card X` if and only if `ε = ⊥`. -/
theorem numClasses_eq_natCard_iff [Finite X] {ε : Setoid X} :
    ε.numClasses = Nat.card X ↔ ε = ⊥ := by
  rw [← numClasses_bot_eq_natCard X, numClasses_eq_iff_eq_of_le bot_le, eq_comm]

/-- On a `Fintype X`, `ε.numClasses = Fintype.card X` if and only if `ε = ⊥`. -/
theorem numClasses_eq_card_iff [Fintype X] {ε : Setoid X} :
    ε.numClasses = Fintype.card X ↔ ε = ⊥ := by
  simpa only [Nat.card_eq_fintype_card] using (numClasses_eq_natCard_iff (ε := ε))

/-- On a nonempty type `X`, `ε.numClasses = 1` if and only if `ε = ⊤`. -/
theorem numClasses_eq_one_iff [Nonempty X] {ε : Setoid X} :
    ε.numClasses = 1 ↔ ε = ⊤ := by
  have : Nonempty (Quotient ε) := Nonempty.map Quotient.mk'' ‹_›
  rw [numClasses_def, Nat.card_eq_one_iff_unique, Quotient.subsingleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ‹_›⟩⟩

end NumClasses

section PairSetoid

variable {X : Type*}

/-- The smallest equivalence relation on `X` relating `x` and `y`: its relation holds between `a`
and `b` if and only if `a = b`, or `{a, b} = {x, y}`. -/
def pairSetoid (x y : X) : Setoid X where
  r a b := a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro a b (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [Or.inl rfl, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inr (Or.inl ⟨rfl, rfl⟩)]
      trans := by
        rintro a b c (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hbc
        · exact hbc
        · rcases hbc with rfl | ⟨hxy, rfl⟩ | ⟨-, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl hxy.symm
          · exact Or.inl rfl
        · rcases hbc with rfl | ⟨-, rfl⟩ | ⟨hyx, rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inl hyx.symm }

/-- Definitional formula for `Setoid.pairSetoid`. -/
theorem pairSetoid_def (x y a b : X) :
    (pairSetoid x y).r a b = (a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)) :=
  rfl

/-- Relational characterization of `Setoid.pairSetoid`. -/
@[simp]
theorem pairSetoid_iff {x y a b : X} :
    pairSetoid x y a b ↔ a = b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) :=
  Iff.rfl

/-- Merging an element with itself yields the discrete equivalence relation `⊥`. -/
@[simp]
theorem pairSetoid_self (x : X) : pairSetoid x x = ⊥ := by
  ext a b
  simp only [pairSetoid_iff, bot_def, or_self]
  exact ⟨fun h ↦ h.elim id fun ⟨ha, hb⟩ ↦ ha.trans hb.symm, Or.inl⟩

/-- `Setoid.pairSetoid` is symmetric in its two arguments. -/
theorem pairSetoid_comm (x y : X) : pairSetoid x y = pairSetoid y x := by
  ext a b
  simp only [pairSetoid_iff]
  tauto

/-- `pairSetoid x y ≤ ε` if and only if `ε x y`. -/
@[simp]
theorem pairSetoid_le_iff {x y : X} {ε : Setoid X} :
    pairSetoid x y ≤ ε ↔ ε x y := by
  refine ⟨fun h ↦ h (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun hxy a b hab ↦ ?_⟩
  rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [ε.refl' a, hxy, ε.symm' hxy]

/-- Adjoining `pairSetoid x y` to `ε` leaves `ε` unchanged if and only if `ε x y`. -/
theorem sup_pairSetoid_eq_left {ε : Setoid X} {x y : X} :
    ε ⊔ pairSetoid x y = ε ↔ ε x y :=
  sup_eq_left.trans pairSetoid_le_iff

private def supPairSetoidAux (ε : Setoid X) (x y : X) : Setoid X where
  r a b := ε a b ∨ (ε a x ∧ ε b y) ∨ (ε a y ∧ ε b x)
  iseqv :=
    { refl := fun a ↦ Or.inl (ε.refl' a)
      symm := by
        rintro a b (hab | ⟨hax, hby⟩ | ⟨hay, hbx⟩)
        exacts [Or.inl (ε.symm' hab), Or.inr (Or.inr ⟨hby, hax⟩), Or.inr (Or.inl ⟨hbx, hay⟩)]
      trans := by
        rintro a b c (hab | ⟨hax, hby⟩ | ⟨hay, hbx⟩) hbc
        · rcases hbc with hbc | ⟨hbx, hcy⟩ | ⟨hby, hcx⟩
          · exact Or.inl (ε.trans' hab hbc)
          · exact Or.inr (Or.inl ⟨ε.trans' hab hbx, hcy⟩)
          · exact Or.inr (Or.inr ⟨ε.trans' hab hby, hcx⟩)
        · rcases hbc with hbc | ⟨hbx, hcy⟩ | ⟨hby', hcx⟩
          · exact Or.inr (Or.inl ⟨hax, ε.trans' (ε.symm' hbc) hby⟩)
          · exact Or.inl (ε.trans' hax (ε.trans' (ε.symm' hbx) (ε.trans' hby (ε.symm' hcy))))
          · exact Or.inl (ε.trans' hax (ε.symm' hcx))
        · rcases hbc with hbc | ⟨hbx', hcy⟩ | ⟨hby, hcx⟩
          · exact Or.inr (Or.inr ⟨hay, ε.trans' (ε.symm' hbc) hbx⟩)
          · exact Or.inl (ε.trans' hay (ε.symm' hcy))
          · exact Or.inl (ε.trans' hay (ε.trans' (ε.symm' hby) (ε.trans' hbx (ε.symm' hcx)))) }

/-- Explicit relational formula for the join `ε ⊔ pairSetoid x y`. -/
theorem sup_pairSetoid_r_iff (ε : Setoid X) (x y a b : X) :
    (ε ⊔ pairSetoid x y).r a b ↔ ε a b ∨ (ε a x ∧ ε b y) ∨ (ε a y ∧ ε b x) := by
  have heq : ε ⊔ pairSetoid x y = supPairSetoidAux ε x y := by
    refine le_antisymm (sup_le (fun _ _ h ↦ Or.inl h) ?_) ?_
    · exact pairSetoid_le_iff.mpr (Or.inr (Or.inl ⟨ε.refl' x, ε.refl' y⟩))
    · have hleft : ε ≤ ε ⊔ pairSetoid x y := le_sup_left
      have hright : pairSetoid x y ≤ ε ⊔ pairSetoid x y := le_sup_right
      rintro a b (hab | ⟨hax, hby⟩ | ⟨hay, hbx⟩)
      · exact hleft hab
      · have hxy : (ε ⊔ pairSetoid x y) x y := hright (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact (ε ⊔ pairSetoid x y).trans' (hleft hax)
          ((ε ⊔ pairSetoid x y).trans' hxy (hleft (ε.symm' hby)))
      · have hyx : (ε ⊔ pairSetoid x y) y x := hright (Or.inr (Or.inr ⟨rfl, rfl⟩))
        exact (ε ⊔ pairSetoid x y).trans' (hleft hay)
          ((ε ⊔ pairSetoid x y).trans' hyx (hleft (ε.symm' hbx)))
  exact Setoid.ext_iff.mp heq a b

end PairSetoid

section Decrement

variable {X : Type*}

/-- Merging two `ε`-unrelated elements `x` and `y` via `ε ⊔ pairSetoid x y` decreases the number
of equivalence classes by exactly `1` on a finite type `X`. -/
theorem numClasses_sup_pairSetoid_add_one [Finite X] {ε : Setoid X} {x y : X} (h : ¬ ε x y) :
    (ε ⊔ pairSetoid x y).numClasses + 1 = ε.numClasses := by
  classical
  let η : Setoid X := ε ⊔ pairSetoid x y
  let qy : Quotient ε := Quotient.mk ε y
  have hxy_ne : Quotient.mk ε x ≠ qy := fun heq ↦ h (Quotient.exact heq)
  let f : { q : Quotient ε // q ≠ qy } → Quotient η :=
    fun q ↦ map_of_le (le_sup_left : ε ≤ η) q.val
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
      induction q₁ using Quotient.ind with | _ a
      induction q₂ using Quotient.ind with | _ b
      have hab : (ε ⊔ pairSetoid x y) a b := Quotient.exact heq
      rcases (sup_pairSetoid_r_iff ε x y a b).mp hab with hab | ⟨-, hby⟩ | ⟨hay, -⟩
      · exact Subtype.ext (Quotient.sound hab)
      · exact False.elim (hq₂ (Quotient.sound hby))
      · exact False.elim (hq₁ (Quotient.sound hay))
    · intro r
      induction r using Quotient.ind with | _ a
      by_cases ha : Quotient.mk ε a = qy
      · refine ⟨⟨Quotient.mk ε x, hxy_ne⟩, ?_⟩
        have hay : ε a y := Quotient.exact ha
        have hleft : ε ≤ ε ⊔ pairSetoid x y := le_sup_left
        have hright : pairSetoid x y ≤ ε ⊔ pairSetoid x y := le_sup_right
        have hxy : (ε ⊔ pairSetoid x y) x y := hright (Or.inr (Or.inl ⟨rfl, rfl⟩))
        exact Quotient.sound ((ε ⊔ pairSetoid x y).trans' hxy (hleft (ε.symm' hay)))
      · exact ⟨⟨Quotient.mk ε a, ha⟩, rfl⟩
  let eOpt : Option { q : Quotient ε // q ≠ qy } ≃ Quotient ε :=
    { toFun := fun o ↦ o.elim qy Subtype.val
      invFun := fun q ↦ if hq : q = qy then none else some ⟨q, hq⟩
      left_inv := by
        rintro (_ | ⟨q, hq⟩)
        · simp
        · simp [hq]
      right_inv := fun q ↦ by
        by_cases hq : q = qy
        · simp [hq]
        · simp [hq] }
  have : Fintype (Quotient ε) := Fintype.ofFinite (Quotient ε)
  have : Fintype { q : Quotient ε // q ≠ qy } := inferInstance
  calc
    η.numClasses + 1 = Nat.card (Quotient η) + 1 := rfl
    _ = Nat.card { q : Quotient ε // q ≠ qy } + 1 := by
        rw [Nat.card_eq_of_bijective f hf_bij]
    _ = Fintype.card { q : Quotient ε // q ≠ qy } + 1 := by
        rw [Nat.card_eq_fintype_card]
    _ = Fintype.card (Option { q : Quotient ε // q ≠ qy }) :=
        Fintype.card_option.symm
    _ = Nat.card (Option { q : Quotient ε // q ≠ qy }) :=
        Nat.card_eq_fintype_card.symm
    _ = ε.numClasses := Nat.card_congr eOpt

/-- Adjoining `pairSetoid x y` to `ε` decreases the number of equivalence classes by at most `1` on
a finite type `X`. -/
theorem numClasses_le_numClasses_sup_pairSetoid_add_one [Finite X]
    (ε : Setoid X) (x y : X) :
    ε.numClasses ≤ (ε ⊔ pairSetoid x y).numClasses + 1 := by
  by_cases h : ε x y
  · rw [sup_pairSetoid_eq_left.mpr h]
    exact Nat.le_succ _
  · exact (numClasses_sup_pairSetoid_add_one h).ge

/-- Every non-discrete equivalence relation `η ≠ ⊥` on `X` is obtained by adjoining a single
two-element merge `pairSetoid x y` (with `x ≠ y` and `¬ η' x y`) to a strictly finer equivalence
relation `η'`. -/
theorem exists_eq_sup_pairSetoid_of_ne_bot {η : Setoid X} (hη : η ≠ ⊥) :
    ∃ (x y : X) (η' : Setoid X), x ≠ y ∧ ¬ η' x y ∧ η' ⊔ pairSetoid x y = η := by
  have hex : ∃ x y : X, η x y ∧ x ≠ y := by
    by_contra hnot
    push Not at hnot
    apply hη
    ext a b
    exact ⟨fun hab ↦ hnot a b hab, fun hab ↦ hab ▸ η.refl' a⟩
  obtain ⟨x, y, hxy, hne⟩ := hex
  let η' : Setoid X := η ⊓ ker (fun a : X ↦ a = x)
  refine ⟨x, y, η', hne, fun hrel ↦ hne ((hrel.2.mp rfl).symm), ?_⟩
  ext a b
  rw [sup_pairSetoid_r_iff]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro (hab | ⟨hax, hby⟩ | ⟨hay, hbx⟩)
    · exact hab.1
    · exact η.trans' hax.1 (η.trans' hxy (η.symm' hby.1))
    · exact η.trans' hay.1 (η.trans' (η.symm' hxy) (η.symm' hbx.1))
  · by_cases hax : a = x <;> by_cases hbx : b = x
    · exact Or.inl ⟨hab, by simp [hax, hbx]⟩
    · refine Or.inr (Or.inl ⟨⟨?_, by simp [hax]⟩, ⟨?_, ?_⟩⟩)
      · exact hax ▸ η.refl' x
      · exact η.trans' (η.symm' hab) (hax ▸ hxy)
      · simp [hbx, hne.symm]
    · refine Or.inr (Or.inr ⟨⟨?_, ?_⟩, ⟨?_, by simp [hbx]⟩⟩)
      · exact η.trans' hab (hbx ▸ hxy)
      · simp [hax, hne.symm]
      · exact hbx ▸ η.refl' x
    · exact Or.inl ⟨hab, by simp [hax, hbx]⟩

end Decrement

section Sylvester

variable {X : Type*}

/-- **Sylvester inequality for equivalence relations** (general `[Finite X]` form): for any
`ε, η : Setoid X`, `ε.numClasses + η.numClasses ≤ (ε ⊔ η).numClasses + Nat.card X`. -/
theorem numClasses_add_numClasses_le_natCard [Finite X] (ε η : Setoid X) :
    ε.numClasses + η.numClasses ≤ (ε ⊔ η).numClasses + Nat.card X := by
  have haux : ∀ (k : ℕ) (η : Setoid X), η.numClasses + k = Nat.card X →
      ε.numClasses + η.numClasses ≤ (ε ⊔ η).numClasses + Nat.card X := by
    intro k
    induction k with
    | zero =>
        intro η hk
        have hbot : η = ⊥ := numClasses_eq_natCard_iff.mp (by omega)
        rw [hbot, sup_bot_eq, numClasses_bot_eq_natCard]
    | succ k ih =>
        intro η hk
        have hne_bot : η ≠ ⊥ := by
          intro hbot
          have hcard := numClasses_eq_natCard_iff.mpr hbot
          omega
        obtain ⟨x, y, η', -, hnot, hsplit⟩ := exists_eq_sup_pairSetoid_of_ne_bot hne_bot
        have hdec : η.numClasses + 1 = η'.numClasses := by
          rw [← hsplit]
          exact numClasses_sup_pairSetoid_add_one hnot
        have ih_step := ih η' (by omega)
        have hjoin : (ε ⊔ η').numClasses ≤ (ε ⊔ η).numClasses + 1 := by
          rw [← hsplit, ← sup_assoc]
          exact numClasses_le_numClasses_sup_pairSetoid_add_one (ε ⊔ η') x y
        omega
  have hle : η.numClasses ≤ Nat.card X := η.numClasses_le_natCard
  exact haux (Nat.card X - η.numClasses) η (Nat.add_sub_cancel' hle)

/-- **Sylvester inequality for equivalence relations**: for any `ε, η : Setoid X` on a `Fintype X`,
`ε.numClasses + η.numClasses ≤ (ε ⊔ η).numClasses + Fintype.card X`. -/
theorem numClasses_add_numClasses_le [Fintype X] (ε η : Setoid X) :
    ε.numClasses + η.numClasses ≤ (ε ⊔ η).numClasses + Fintype.card X := by
  simpa only [Nat.card_eq_fintype_card] using numClasses_add_numClasses_le_natCard ε η

end Sylvester

section Witnesses

/-- Non-vacuity witness showing that `Setoid (Fin 3)` is nontrivial. -/
theorem nontrivial_setoid_fin_three : Nontrivial (Setoid (Fin 3)) := by
  refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
  have h01 : (⊥ : Setoid (Fin 3)) 0 1 := by rw [h]; trivial
  simp only [bot_def] at h01
  exact absurd h01 (by decide)

/-- Active witness on `Fin 3` for the exact one-step class-count decrement lemma
`Setoid.numClasses_sup_pairSetoid_add_one`. -/
theorem exists_numClasses_sup_pairSetoid_add_one_fin_three :
    ∃ (ε : Setoid (Fin 3)) (x y : Fin 3),
      ¬ ε x y ∧ (ε ⊔ pairSetoid x y).numClasses + 1 = ε.numClasses := by
  have hnot : ¬ (⊥ : Setoid (Fin 3)) 0 1 := by simp
  exact ⟨⊥, 0, 1, hnot, numClasses_sup_pairSetoid_add_one hnot⟩

/-- Equality witness for the Sylvester inequality on `Fin 3` with distinct nontrivial equivalence
relations `⊥ < ε < ⊤` and `⊥ < η < ⊤`. -/
theorem exists_sylvester_eq_fin_three :
    ∃ ε η : Setoid (Fin 3),
      ⊥ < ε ∧ ε < ⊤ ∧ ⊥ < η ∧ η < ⊤ ∧ ε ≠ η ∧
        ε.numClasses + η.numClasses = (ε ⊔ η).numClasses + Fintype.card (Fin 3) := by
  let ε : Setoid (Fin 3) := pairSetoid 0 1
  let η : Setoid (Fin 3) := pairSetoid 1 2
  have h01_bot : ¬ (⊥ : Setoid (Fin 3)) 0 1 := by simp
  have h12_bot : ¬ (⊥ : Setoid (Fin 3)) 1 2 := by simp
  have hε_num : ε.numClasses = 2 := by
    have hdec := numClasses_sup_pairSetoid_add_one h01_bot
    rw [bot_sup_eq, numClasses_bot, Fintype.card_fin] at hdec
    change ε.numClasses + 1 = 3 at hdec
    omega
  have hη_num : η.numClasses = 2 := by
    have hdec := numClasses_sup_pairSetoid_add_one h12_bot
    rw [bot_sup_eq, numClasses_bot, Fintype.card_fin] at hdec
    change η.numClasses + 1 = 3 at hdec
    omega
  have hsup_top : ε ⊔ η = ⊤ := by
    rw [eq_top_iff]
    have hleft : ε ≤ ε ⊔ η := le_sup_left
    have hright : η ≤ ε ⊔ η := le_sup_right
    have h01 : (ε ⊔ η) 0 1 := hleft (by simp [ε])
    have h12 : (ε ⊔ η) 1 2 := hright (by simp [η])
    have h02 : (ε ⊔ η) 0 2 := (ε ⊔ η).trans' h01 h12
    have h0 : ∀ a : Fin 3, (ε ⊔ η) 0 a := by
      intro a
      rcases a with ⟨_ | _ | _ | _, ha⟩
      · exact (ε ⊔ η).refl' 0
      · exact h01
      · exact h02
      · omega
    intro a b
    exact (ε ⊔ η).trans' ((ε ⊔ η).symm' (h0 a)) (h0 b)
  refine ⟨ε, η, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have h01 : (⊥ : Setoid (Fin 3)) 0 1 := by rw [hbot]; simp [ε]
    exact h01_bot h01
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have h02 : ε 0 2 := by rw [htop]; trivial
    simp [ε] at h02
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have h12 : (⊥ : Setoid (Fin 3)) 1 2 := by rw [hbot]; simp [η]
    exact h12_bot h12
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have h02 : η 0 2 := by rw [htop]; trivial
    simp [η] at h02
  · intro heq
    have h01 : η 0 1 := by rw [← heq]; simp [ε]
    simp [η] at h01
  · rw [hε_num, hη_num, hsup_top, numClasses_top, Fintype.card_fin]

/-- Strict-inequality witness for the Sylvester inequality on `Fin 4` with nontrivial equivalence
relations `⊥ < ε < ⊤` and `⊥ < η < ⊤`. -/
theorem exists_sylvester_strict_fin_four :
    ∃ ε η : Setoid (Fin 4),
      ⊥ < ε ∧ ε < ⊤ ∧ ⊥ < η ∧ η < ⊤ ∧
        ε.numClasses + η.numClasses < (ε ⊔ η).numClasses + Fintype.card (Fin 4) := by
  let ε₀ : Setoid (Fin 4) := pairSetoid 0 1
  let ε : Setoid (Fin 4) := ε₀ ⊔ pairSetoid 2 3
  let η₀ : Setoid (Fin 4) := pairSetoid 0 2
  let η : Setoid (Fin 4) := η₀ ⊔ pairSetoid 1 3
  have h01_bot : ¬ (⊥ : Setoid (Fin 4)) 0 1 := by simp
  have h02_bot : ¬ (⊥ : Setoid (Fin 4)) 0 2 := by simp
  have hε₀_num : ε₀.numClasses = 3 := by
    have hdec := numClasses_sup_pairSetoid_add_one h01_bot
    rw [bot_sup_eq, numClasses_bot, Fintype.card_fin] at hdec
    change ε₀.numClasses + 1 = 4 at hdec
    omega
  have hε_num : ε.numClasses = 2 := by
    have hnot : ¬ ε₀ 2 3 := by simp [ε₀]
    have hdec := numClasses_sup_pairSetoid_add_one hnot
    change ε.numClasses + 1 = ε₀.numClasses at hdec
    omega
  have hη₀_num : η₀.numClasses = 3 := by
    have hdec := numClasses_sup_pairSetoid_add_one h02_bot
    rw [bot_sup_eq, numClasses_bot, Fintype.card_fin] at hdec
    change η₀.numClasses + 1 = 4 at hdec
    omega
  have hη_num : η.numClasses = 2 := by
    have hnot : ¬ η₀ 1 3 := by simp [η₀]
    have hdec := numClasses_sup_pairSetoid_add_one hnot
    change η.numClasses + 1 = η₀.numClasses at hdec
    omega
  have hsup_top : ε ⊔ η = ⊤ := by
    rw [eq_top_iff]
    have hε_sup : ε ≤ ε ⊔ η := le_sup_left
    have hη_sup : η ≤ ε ⊔ η := le_sup_right
    have hε₀_ε : ε₀ ≤ ε := le_sup_left
    have h23_ε : pairSetoid (2 : Fin 4) 3 ≤ ε := le_sup_right
    have hη₀_η : η₀ ≤ η := le_sup_left
    have h01 : (ε ⊔ η) 0 1 := hε_sup (hε₀_ε (by simp [ε₀]))
    have h02 : (ε ⊔ η) 0 2 := hη_sup (hη₀_η (by simp [η₀]))
    have h23 : (ε ⊔ η) 2 3 := hε_sup (h23_ε (by simp))
    have h03 : (ε ⊔ η) 0 3 := (ε ⊔ η).trans' h02 h23
    have h0 : ∀ a : Fin 4, (ε ⊔ η) 0 a := by
      intro a
      rcases a with ⟨_ | _ | _ | _ | _, ha⟩
      · exact (ε ⊔ η).refl' 0
      · exact h01
      · exact h02
      · exact h03
      · omega
    intro a b
    exact (ε ⊔ η).trans' ((ε ⊔ η).symm' (h0 a)) (h0 b)
  refine ⟨ε, η, ?_, ?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have h01 : (⊥ : Setoid (Fin 4)) 0 1 := by
      rw [hbot]
      exact (le_sup_left : ε₀ ≤ ε) (by simp [ε₀])
    exact h01_bot h01
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have h02 : ε 0 2 := by rw [htop]; trivial
    have h02' : (ε₀ ⊔ pairSetoid 2 3) 0 2 := h02
    rcases (sup_pairSetoid_r_iff ε₀ 2 3 0 2).mp h02' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [ε₀] at *
  · refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have h02 : (⊥ : Setoid (Fin 4)) 0 2 := by
      rw [hbot]
      exact (le_sup_left : η₀ ≤ η) (by simp [η₀])
    exact h02_bot h02
  · refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have h01 : η 0 1 := by rw [htop]; trivial
    have h01' : (η₀ ⊔ pairSetoid 1 3) 0 1 := h01
    rcases (sup_pairSetoid_r_iff η₀ 1 3 0 1).mp h01' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [η₀] at *
  · rw [hε_num, hη_num, hsup_top, numClasses_top, Fintype.card_fin]
    omega

end Witnesses

end Setoid

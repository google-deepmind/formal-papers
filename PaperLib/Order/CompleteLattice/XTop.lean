module

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.Minimal
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Data.Nat.Prime.Int

/-!
# X-Top Lattices and Zariski-Like Topologies

This module develops relative lattice irreducibility notions, extremality classes (absolutely
minimal and barely maximal elements, pointwise variants, max-properties, relative atomicity and
coatomicity, and finite joinability of `⊤`), Zariski-like topologies on subsets `X : Set L` of a
complete lattice via varieties and the `X`-radical closure, the Abuhlail–Lomp characterization of
`Order.IsXTop` in terms of `Order.IsStronglyIrredIn (Order.radicalElems X)`, Noetherian and
quasi-sober / spectral consequences, subspace inheritance, finite extremality remarks, the bridge
to `PrimeSpectrum R` for any commutative semiring `R`, and concrete lattice witnesses.

## Main declarations

- `Order.IsIrredIn`, `Order.IsCompletelyIrredIn`, `Order.IsStronglyIrredIn`,
  `Order.IsCompletelyStronglyIrredIn`: finite and complete (strong) irreducibility relative to a
  subset `B : Set L`, with antitonicity in `B`, `≠ ⊤`, the implication chain, finite collapse, and
  the binary-meet characterization `Order.isStronglyIrredIn_iff_binary`.
- `Order.minElems`, `Order.maxElems`, `Order.IsAbsMin`, `Order.IsBarelyMax`,
  `Order.absMinElems`, `Order.barelyMaxElems`, `Order.IsAMin`, `Order.IsBMax`, `Order.IsPAMin`,
  `Order.IsPBMax`, `Order.HasMaxPropertyOn`, `Order.HasCompleteMaxPropertyOn`,
  `Order.HasMaxProperty`, `Order.HasCompleteMaxProperty`, `Order.IsXAtomic`, `Order.IsXCoatomic`,
  `Order.IsFinitelyJoinableTop`: extremality and relative atomicity classes, with
  `Order.isAbsMin_iff_mem_minElems_and_csi`, `Order.isBarelyMax_iff_mem_maxElems_and_csi`, and
  `Order.isFinitelyJoinableTop_iff_isCompactElement_top`.
- `Order.XTop`, `Order.XTop.variety`, `Order.XTop.basicOpen`, `Order.XTop.vanishingInf`,
  `Order.xRadical`, `Order.radicalElems`, `Order.IsXTop`: carrier, Galois connection, radical
  closure, Zariski-like topology (`Order.XTop.instTopologicalSpace`), specialization order
  (`Order.XTop.specializes_iff_le`), `Order.XTop.instT0Space`,
  `Order.XTop.closedsOrderIsoRadicalElems`, and `Order.XTop.maxElems_eq_maxElems_radicalElems`.
- `Order.XTop.noetherianSpace_iff_wellFoundedGT_radicalElems`,
  `Order.XTop.isIrreducible_variety_iff`, `Order.XTop.mem_of_isStronglyIrredIn_of_quasiSober`,
  `Order.XTop.mem_of_isStronglyIrredIn_of_spectralSpace`,
  `Order.XTop.finite_minElems_of_noetherianSpace`: Noetherian and sober/spectral characterizations.
- `Order.isXTop_iff_forall_isStronglyIrredIn_radicalElems`: the Abuhlail–Lomp characterization of
  `Order.IsXTop`.
- `Order.IsXTop.of_subset`, `Order.XTop.isEmbedding_inclusion`: subspace inheritance for `X`-top
  subsets.
- `Ideal.primeSet`, `Ideal.isXTop_primeSet`, `PrimeSpectrum.orderIsoXTop`,
  `PrimeSpectrum.homeomorphXTop`, `Ideal.isFinitelyJoinableTop`: prime spectrum and ideal-top
  compactness bridges.

## Formalization notes

None.

## References

* J. Abuhlail, A. Alfaraj, *Lower Separation Axioms for X-top Lattices*, arXiv:2510.22355 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open OrderDual Set Topology

namespace Order

/-! ### Minimal and maximal elements in a partial order -/

section MinMaxElems

variable {L : Type*} [PartialOrder L] {X : Set L} {q : L}

/-- The set of minimal elements of `X : Set L`. -/
def minElems (X : Set L) : Set L :=
  {q ∈ X | ∀ x ∈ X, x ≤ q → x = q}

/-- The set of maximal elements of `X : Set L`. -/
def maxElems (X : Set L) : Set L :=
  {q ∈ X | ∀ x ∈ X, q ≤ x → x = q}

/-- Definitional unfolding of `Order.minElems`. -/
theorem minElems_def (X : Set L) : minElems X = {q ∈ X | ∀ x ∈ X, x ≤ q → x = q} := rfl

/-- Definitional unfolding of `Order.maxElems`. -/
theorem maxElems_def (X : Set L) : maxElems X = {q ∈ X | ∀ x ∈ X, q ≤ x → x = q} := rfl

@[simp, grind =]
theorem mem_minElems_iff : q ∈ minElems X ↔ q ∈ X ∧ ∀ x ∈ X, x ≤ q → x = q := Iff.rfl

@[simp, grind =]
theorem mem_maxElems_iff : q ∈ maxElems X ↔ q ∈ X ∧ ∀ x ∈ X, q ≤ x → x = q := Iff.rfl

/-- Every minimal element of `X` belongs to `X`. -/
theorem minElems_subset (X : Set L) : minElems X ⊆ X := fun _ hq ↦ hq.1

/-- Every maximal element of `X` belongs to `X`. -/
theorem maxElems_subset (X : Set L) : maxElems X ⊆ X := fun _ hq ↦ hq.1

/-- `Order.minElems X` coincides with `{q | Minimal (· ∈ X) q}`. -/
theorem minElems_eq_setOf_minimal (X : Set L) : minElems X = {q | Minimal (· ∈ X) q} := by
  ext q; simp only [mem_minElems_iff, Set.mem_ofPred_eq, minimal_mem_iff, eq_comm]

/-- `Order.maxElems X` coincides with `{q | Maximal (· ∈ X) q}`. -/
theorem maxElems_eq_setOf_maximal (X : Set L) : maxElems X = {q | Maximal (· ∈ X) q} := by
  ext q; simp only [mem_maxElems_iff, Set.mem_ofPred_eq, maximal_mem_iff, eq_comm]

end MinMaxElems

/-! ### Relative lattice irreducibility, extremality classes, and finite joinability -/

section IrredAndExtremal

variable {L : Type*} [CompleteLattice L]

/-- An element `q : L` is `B`-irreducible if whenever a finite subset `A ⊆ B` has `q ≤ a` for
all `a ∈ A` and `sInf A = q`, one has `a = q` for some `a ∈ A`. -/
def IsIrredIn (B : Set L) (q : L) : Prop :=
  ∀ A : Set L, A.Finite → A ⊆ B → (∀ a ∈ A, q ≤ a) → sInf A = q → ∃ a ∈ A, a = q

/-- An element `q : L` is completely `B`-irreducible if whenever `A ⊆ B` has `q ≤ a` for all
`a ∈ A` and `sInf A = q`, one has `a = q` for some `a ∈ A`. -/
def IsCompletelyIrredIn (B : Set L) (q : L) : Prop :=
  ∀ A : Set L, A ⊆ B → (∀ a ∈ A, q ≤ a) → sInf A = q → ∃ a ∈ A, a = q

/-- An element `q : L` is strongly `B`-irreducible if whenever a finite subset `A ⊆ B` satisfies
`sInf A ≤ q`, one has `a ≤ q` for some `a ∈ A`. -/
def IsStronglyIrredIn (B : Set L) (q : L) : Prop :=
  ∀ A : Set L, A.Finite → A ⊆ B → sInf A ≤ q → ∃ a ∈ A, a ≤ q

/-- An element `q : L` is completely strongly `B`-irreducible if whenever `A ⊆ B` satisfies
`sInf A ≤ q`, one has `a ≤ q` for some `a ∈ A`. -/
def IsCompletelyStronglyIrredIn (B : Set L) (q : L) : Prop :=
  ∀ A : Set L, A ⊆ B → sInf A ≤ q → ∃ a ∈ A, a ≤ q

/-- Definitional unfolding of `Order.IsIrredIn`. -/
theorem isIrredIn_def (B : Set L) (q : L) : IsIrredIn B q =
    (∀ A : Set L, A.Finite → A ⊆ B → (∀ a ∈ A, q ≤ a) → sInf A = q → ∃ a ∈ A, a = q) := rfl

/-- Definitional unfolding of `Order.IsCompletelyIrredIn`. -/
theorem isCompletelyIrredIn_def (B : Set L) (q : L) : IsCompletelyIrredIn B q =
    (∀ A : Set L, A ⊆ B → (∀ a ∈ A, q ≤ a) → sInf A = q → ∃ a ∈ A, a = q) := rfl

/-- Definitional unfolding of `Order.IsStronglyIrredIn`. -/
theorem isStronglyIrredIn_def (B : Set L) (q : L) :
    IsStronglyIrredIn B q = (∀ A : Set L, A.Finite → A ⊆ B → sInf A ≤ q → ∃ a ∈ A, a ≤ q) := rfl

/-- Definitional unfolding of `Order.IsCompletelyStronglyIrredIn`. -/
theorem isCompletelyStronglyIrredIn_def (B : Set L) (q : L) :
    IsCompletelyStronglyIrredIn B q = (∀ A : Set L, A ⊆ B → sInf A ≤ q → ∃ a ∈ A, a ≤ q) := rfl

/-- Definitional equivalence for `Order.IsIrredIn`. -/
theorem isIrredIn_iff {B : Set L} {q : L} : IsIrredIn B q ↔
    ∀ A : Set L, A.Finite → A ⊆ B → (∀ a ∈ A, q ≤ a) → sInf A = q → ∃ a ∈ A, a = q := Iff.rfl

/-- Definitional equivalence for `Order.IsCompletelyIrredIn`. -/
theorem isCompletelyIrredIn_iff {B : Set L} {q : L} : IsCompletelyIrredIn B q ↔
    ∀ A : Set L, A ⊆ B → (∀ a ∈ A, q ≤ a) → sInf A = q → ∃ a ∈ A, a = q := Iff.rfl

/-- Definitional equivalence for `Order.IsStronglyIrredIn`. -/
theorem isStronglyIrredIn_iff {B : Set L} {q : L} : IsStronglyIrredIn B q ↔
    ∀ A : Set L, A.Finite → A ⊆ B → sInf A ≤ q → ∃ a ∈ A, a ≤ q := Iff.rfl

/-- Definitional equivalence for `Order.IsCompletelyStronglyIrredIn`. -/
theorem isCompletelyStronglyIrredIn_iff {B : Set L} {q : L} : IsCompletelyStronglyIrredIn B q ↔
    ∀ A : Set L, A ⊆ B → sInf A ≤ q → ∃ a ∈ A, a ≤ q := Iff.rfl

/-- `Order.IsIrredIn` is antitone in the reference subset `B`. -/
theorem IsIrredIn.anti {B₁ B₂ : Set L} {q : L} (h : IsIrredIn B₂ q) (hB : B₁ ⊆ B₂) :
    IsIrredIn B₁ q := fun A hAfin hAB hle hs ↦ h A hAfin (hAB.trans hB) hle hs

/-- `Order.IsCompletelyIrredIn` is antitone in the reference subset `B`. -/
theorem IsCompletelyIrredIn.anti {B₁ B₂ : Set L} {q : L}
    (h : IsCompletelyIrredIn B₂ q) (hB : B₁ ⊆ B₂) : IsCompletelyIrredIn B₁ q :=
  fun A hAB hle hs ↦ h A (hAB.trans hB) hle hs

/-- `Order.IsStronglyIrredIn` is antitone in the reference subset `B`. -/
theorem IsStronglyIrredIn.anti {B₁ B₂ : Set L} {q : L}
    (h : IsStronglyIrredIn B₂ q) (hB : B₁ ⊆ B₂) : IsStronglyIrredIn B₁ q :=
  fun A hAfin hAB hs ↦ h A hAfin (hAB.trans hB) hs

/-- `Order.IsCompletelyStronglyIrredIn` is antitone in the reference subset `B`. -/
theorem IsCompletelyStronglyIrredIn.anti {B₁ B₂ : Set L} {q : L}
    (h : IsCompletelyStronglyIrredIn B₂ q) (hB : B₁ ⊆ B₂) : IsCompletelyStronglyIrredIn B₁ q :=
  fun A hAB hs ↦ h A (hAB.trans hB) hs

/-- No `B`-irreducible element equals `⊤` (tested via `A = ∅`). -/
theorem IsIrredIn.ne_top {B : Set L} {q : L} (hq : IsIrredIn B q) : q ≠ ⊤ := by
  rintro rfl
  obtain ⟨a, ha, _⟩ :=
    hq ∅ Set.finite_empty (Set.empty_subset B) (fun _ h ↦ False.elim h) sInf_empty
  exact ha

/-- Every completely strongly `B`-irreducible element is strongly `B`-irreducible. -/
theorem IsCompletelyStronglyIrredIn.isStronglyIrredIn {B : Set L} {q : L}
    (hq : IsCompletelyStronglyIrredIn B q) : IsStronglyIrredIn B q :=
  fun A _ hAB hle ↦ hq A hAB hle

/-- Every completely strongly `B`-irreducible element is completely `B`-irreducible. -/
theorem IsCompletelyStronglyIrredIn.isCompletelyIrredIn {B : Set L} {q : L}
    (hq : IsCompletelyStronglyIrredIn B q) : IsCompletelyIrredIn B q := by
  intro A hAB hle hs
  obtain ⟨a, haA, haq⟩ := hq A hAB hs.le
  exact ⟨a, haA, le_antisymm haq (hle a haA)⟩

/-- Every strongly `B`-irreducible element is `B`-irreducible. -/
theorem IsStronglyIrredIn.isIrredIn {B : Set L} {q : L}
    (hq : IsStronglyIrredIn B q) : IsIrredIn B q := by
  intro A hAfin hAB hle hs
  obtain ⟨a, haA, haq⟩ := hq A hAfin hAB hs.le
  exact ⟨a, haA, le_antisymm haq (hle a haA)⟩

/-- Every completely `B`-irreducible element is `B`-irreducible. -/
theorem IsCompletelyIrredIn.isIrredIn {B : Set L} {q : L}
    (hq : IsCompletelyIrredIn B q) : IsIrredIn B q :=
  fun A _ hAB hle hs ↦ hq A hAB hle hs

/-- No strongly `B`-irreducible element equals `⊤`. -/
theorem IsStronglyIrredIn.ne_top {B : Set L} {q : L} (hq : IsStronglyIrredIn B q) : q ≠ ⊤ :=
  hq.isIrredIn.ne_top

/-- No completely `B`-irreducible element equals `⊤`. -/
theorem IsCompletelyIrredIn.ne_top {B : Set L} {q : L} (hq : IsCompletelyIrredIn B q) : q ≠ ⊤ :=
  hq.isIrredIn.ne_top

/-- No completely strongly `B`-irreducible element equals `⊤`. -/
theorem IsCompletelyStronglyIrredIn.ne_top {B : Set L} {q : L}
    (hq : IsCompletelyStronglyIrredIn B q) : q ≠ ⊤ :=
  hq.isStronglyIrredIn.ne_top

/-- When `B` is finite, `IsCompletelyStronglyIrredIn B q` coincides with
`IsStronglyIrredIn B q`. -/
theorem isCompletelyStronglyIrredIn_iff_isStronglyIrredIn_of_finite {B : Set L}
    (hB : B.Finite) {q : L} :
    IsCompletelyStronglyIrredIn B q ↔ IsStronglyIrredIn B q :=
  ⟨IsCompletelyStronglyIrredIn.isStronglyIrredIn, fun h A hAB hle ↦ h A (hB.subset hAB) hAB hle⟩

/-- When `B` is finite, `IsCompletelyIrredIn B q` coincides with `IsIrredIn B q`. -/
theorem isCompletelyIrredIn_iff_isIrredIn_of_finite {B : Set L} (hB : B.Finite) {q : L} :
    IsCompletelyIrredIn B q ↔ IsIrredIn B q :=
  ⟨IsCompletelyIrredIn.isIrredIn, fun h A hAB hle hs ↦ h A (hB.subset hAB) hAB hle hs⟩

private lemma sInf_mem_of_closed_inf {B : Set L} (hB : ∀ a ∈ B, ∀ b ∈ B, a ⊓ b ∈ B)
    {A : Set L} (hAfin : A.Finite) (hAne : A.Nonempty) (hAB : A ⊆ B) : sInf A ∈ B := by
  revert hAne hAB
  induction A, hAfin using Set.Finite.induction_on with
  | empty => intro hne; exact False.elim (Set.not_nonempty_empty hne)
  | @insert a s has hs ih =>
    intro _ hsub
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simpa using hsub (Set.mem_insert a ∅)
    · rw [sInf_insert]
      exact hB a (hsub (Set.mem_insert a s)) (sInf s)
        (ih hsne fun x hx ↦ hsub (Set.mem_insert_of_mem a hx))

/-- When `B` is closed under binary meets `⊓` and `q ≠ ⊤`, strong `B`-irreducibility reduces to
the binary meet condition `a ⊓ b ≤ q → a ≤ q ∨ b ≤ q` for `a, b ∈ B`. -/
theorem isStronglyIrredIn_iff_binary {B : Set L} {q : L}
    (hB : ∀ a ∈ B, ∀ b ∈ B, a ⊓ b ∈ B) (hq : q ≠ ⊤) :
    IsStronglyIrredIn B q ↔ ∀ a ∈ B, ∀ b ∈ B, a ⊓ b ≤ q → a ≤ q ∨ b ≤ q := by
  refine ⟨fun h a ha b hb hab ↦ ?_, fun h A hAfin hAB hs ↦ ?_⟩
  · have hpair : ({a, b} : Set L) ⊆ B := by
      rintro x (rfl | rfl) <;> assumption
    obtain ⟨c, hc, hcq⟩ :=
      h {a, b} (Set.toFinite _) hpair (by simpa only [sInf_pair] using hab)
    rcases hc with rfl | rfl
    · exact Or.inl hcq
    · exact Or.inr hcq
  · revert hAB hs
    induction A, hAfin using Set.Finite.induction_on with
    | empty =>
      intro _ htop
      rw [sInf_empty] at htop
      exact False.elim (hq (top_unique htop))
    | @insert a s has hsfin ih =>
      intro hsub hinf
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · refine ⟨a, Set.mem_insert a ∅, ?_⟩
        simpa using hinf
      · rw [sInf_insert] at hinf
        have haB : a ∈ B := hsub (Set.mem_insert a s)
        have hsB : s ⊆ B := fun x hx ↦ hsub (Set.mem_insert_of_mem a hx)
        have hsinfB : sInf s ∈ B := sInf_mem_of_closed_inf hB hsfin hsne hsB
        rcases h a haB (sInf s) hsinfB hinf with haq | hsq
        · exact ⟨a, Set.mem_insert a s, haq⟩
        · obtain ⟨b, hbs, hbq⟩ := ih hsB hsq
          exact ⟨b, Set.mem_insert_of_mem a hbs, hbq⟩

/-- An element `q` is absolutely minimal in `X` if `q ∈ minElems X` and
`¬ sInf (minElems X \ {q}) ≤ q`. -/
def IsAbsMin (X : Set L) (q : L) : Prop :=
  q ∈ minElems X ∧ ¬ sInf (minElems X \ {q}) ≤ q

/-- An element `q` is barely maximal in `X` if `q ∈ maxElems X` and
`¬ sInf (maxElems X \ {q}) ≤ q`. -/
def IsBarelyMax (X : Set L) (q : L) : Prop :=
  q ∈ maxElems X ∧ ¬ sInf (maxElems X \ {q}) ≤ q

/-- Definitional unfolding of `Order.IsAbsMin`. -/
theorem isAbsMin_def (X : Set L) (q : L) :
    IsAbsMin X q = (q ∈ minElems X ∧ ¬ sInf (minElems X \ {q}) ≤ q) := rfl

/-- Definitional unfolding of `Order.IsBarelyMax`. -/
theorem isBarelyMax_def (X : Set L) (q : L) :
    IsBarelyMax X q = (q ∈ maxElems X ∧ ¬ sInf (maxElems X \ {q}) ≤ q) := rfl

/-- Definitional equivalence for `Order.IsAbsMin`. -/
theorem isAbsMin_iff {X : Set L} {q : L} :
    IsAbsMin X q ↔ q ∈ minElems X ∧ ¬ sInf (minElems X \ {q}) ≤ q := Iff.rfl

/-- Definitional equivalence for `Order.IsBarelyMax`. -/
theorem isBarelyMax_iff {X : Set L} {q : L} :
    IsBarelyMax X q ↔ q ∈ maxElems X ∧ ¬ sInf (maxElems X \ {q}) ≤ q := Iff.rfl

/-- The set of absolutely minimal elements of `X`. -/
def absMinElems (X : Set L) : Set L := {q | IsAbsMin X q}

/-- The set of barely maximal elements of `X`. -/
def barelyMaxElems (X : Set L) : Set L := {q | IsBarelyMax X q}

/-- Definitional unfolding of `Order.absMinElems`. -/
theorem absMinElems_def (X : Set L) : absMinElems X = {q | IsAbsMin X q} := rfl

/-- Definitional unfolding of `Order.barelyMaxElems`. -/
theorem barelyMaxElems_def (X : Set L) : barelyMaxElems X = {q | IsBarelyMax X q} := rfl

@[simp, grind =]
theorem mem_absMinElems_iff {X : Set L} {q : L} : q ∈ absMinElems X ↔ IsAbsMin X q := Iff.rfl

@[simp, grind =]
theorem mem_barelyMaxElems_iff {X : Set L} {q : L} :
    q ∈ barelyMaxElems X ↔ IsBarelyMax X q := Iff.rfl

private lemma not_sInf_sdiff_le_iff_csi {E : Set L}
    (hE : ∀ a ∈ E, ∀ b ∈ E, a ≤ b → a = b) {q : L} (hq : q ∈ E) :
    ¬ sInf (E \ {q}) ≤ q ↔ IsCompletelyStronglyIrredIn E q := by
  refine ⟨fun hnot A hAE hAq ↦ ?_, fun hcsi hle ↦ ?_⟩
  · by_cases hqA : q ∈ A
    · exact ⟨q, hqA, le_rfl⟩
    · refine False.elim (hnot ((sInf_le_sInf fun x hx ↦ ?_).trans hAq))
      exact ⟨hAE hx, fun hxq ↦ hqA (hxq ▸ hx)⟩
  · obtain ⟨a, ha, haq⟩ := hcsi (E \ {q}) Set.sdiff_subset hle
    exact ha.2 (hE a ha.1 q hq haq)

/-- An element `q` is absolutely minimal in `X` if and only if `q ∈ minElems X` and `q` is
completely strongly `minElems X`-irreducible. -/
theorem isAbsMin_iff_mem_minElems_and_csi {X : Set L} {q : L} :
    IsAbsMin X q ↔ q ∈ minElems X ∧ IsCompletelyStronglyIrredIn (minElems X) q := by
  have hanti : ∀ a ∈ minElems X, ∀ b ∈ minElems X, a ≤ b → a = b :=
    fun a ha b hb hab ↦ (mem_minElems_iff.mp hb).2 a (mem_minElems_iff.mp ha).1 hab
  exact ⟨fun h ↦ ⟨h.1, (not_sInf_sdiff_le_iff_csi hanti h.1).mp h.2⟩,
    fun h ↦ ⟨h.1, (not_sInf_sdiff_le_iff_csi hanti h.1).mpr h.2⟩⟩

/-- An element `q` is barely maximal in `X` if and only if `q ∈ maxElems X` and `q` is
completely strongly `maxElems X`-irreducible. -/
theorem isBarelyMax_iff_mem_maxElems_and_csi {X : Set L} {q : L} :
    IsBarelyMax X q ↔ q ∈ maxElems X ∧ IsCompletelyStronglyIrredIn (maxElems X) q := by
  have hanti : ∀ a ∈ maxElems X, ∀ b ∈ maxElems X, a ≤ b → a = b :=
    fun a ha b hb hab ↦ ((mem_maxElems_iff.mp ha).2 b (mem_maxElems_iff.mp hb).1 hab).symm
  exact ⟨fun h ↦ ⟨h.1, (not_sInf_sdiff_le_iff_csi hanti h.1).mp h.2⟩,
    fun h ↦ ⟨h.1, (not_sInf_sdiff_le_iff_csi hanti h.1).mpr h.2⟩⟩

/-- `X` is an AMin-set if every minimal element of `X` is absolutely minimal in `X`. -/
def IsAMin (X : Set L) : Prop := ∀ q ∈ minElems X, IsAbsMin X q

/-- `X` is a BMax-set if every maximal element of `X` is barely maximal in `X`. -/
def IsBMax (X : Set L) : Prop := ∀ q ∈ maxElems X, IsBarelyMax X q

/-- `X` is a pointwise AMin-set if every element of `X` is absolutely minimal in `X`. -/
def IsPAMin (X : Set L) : Prop := ∀ q ∈ X, IsAbsMin X q

/-- `X` is a pointwise BMax-set if every element of `X` is barely maximal in `X`. -/
def IsPBMax (X : Set L) : Prop := ∀ q ∈ X, IsBarelyMax X q

/-- Definitional unfolding of `Order.IsAMin`. -/
theorem isAMin_def (X : Set L) : IsAMin X = ∀ q ∈ minElems X, IsAbsMin X q := rfl

/-- Definitional unfolding of `Order.IsBMax`. -/
theorem isBMax_def (X : Set L) : IsBMax X = ∀ q ∈ maxElems X, IsBarelyMax X q := rfl

/-- Definitional unfolding of `Order.IsPAMin`. -/
theorem isPAMin_def (X : Set L) : IsPAMin X = ∀ q ∈ X, IsAbsMin X q := rfl

/-- Definitional unfolding of `Order.IsPBMax`. -/
theorem isPBMax_def (X : Set L) : IsPBMax X = ∀ q ∈ X, IsBarelyMax X q := rfl

/-- `Order.IsAMin X` holds if and only if `minElems X = absMinElems X`. -/
theorem isAMin_iff_minElems_eq_absMinElems {X : Set L} :
    IsAMin X ↔ minElems X = absMinElems X :=
  ⟨fun h ↦ Set.Subset.antisymm (fun q hq ↦ h q hq) fun _ hq ↦ hq.1,
    fun h q hq ↦ show q ∈ absMinElems X from h ▸ hq⟩

/-- `Order.IsBMax X` holds if and only if `maxElems X = barelyMaxElems X`. -/
theorem isBMax_iff_maxElems_eq_barelyMaxElems {X : Set L} :
    IsBMax X ↔ maxElems X = barelyMaxElems X :=
  ⟨fun h ↦ Set.Subset.antisymm (fun q hq ↦ h q hq) fun _ hq ↦ hq.1,
    fun h q hq ↦ show q ∈ barelyMaxElems X from h ▸ hq⟩

/-- `Order.IsPAMin X` holds if and only if `X = absMinElems X`. -/
theorem isPAMin_iff_eq_absMinElems {X : Set L} : IsPAMin X ↔ X = absMinElems X :=
  ⟨fun h ↦ Set.Subset.antisymm (fun q hq ↦ h q hq) fun _ hq ↦ hq.1.1,
    fun h q hq ↦ show q ∈ absMinElems X from h ▸ hq⟩

/-- `Order.IsPBMax X` holds if and only if `X = barelyMaxElems X`. -/
theorem isPBMax_iff_eq_barelyMaxElems {X : Set L} : IsPBMax X ↔ X = barelyMaxElems X :=
  ⟨fun h ↦ Set.Subset.antisymm (fun q hq ↦ h q hq) fun _ hq ↦ hq.1.1,
    fun h q hq ↦ show q ∈ barelyMaxElems X from h ▸ hq⟩

/-- A subset `S : Set L` has the max-property on `S` if every maximal element of `S \ {⊤}` is
strongly `maxElems (S \ {⊤})`-irreducible. -/
def HasMaxPropertyOn (S : Set L) : Prop :=
  ∀ q ∈ maxElems (S \ {⊤}), IsStronglyIrredIn (maxElems (S \ {⊤})) q

/-- A subset `S : Set L` has the complete max-property on `S` if every maximal element of
`S \ {⊤}` is completely strongly `maxElems (S \ {⊤})`-irreducible. -/
def HasCompleteMaxPropertyOn (S : Set L) : Prop :=
  ∀ q ∈ maxElems (S \ {⊤}), IsCompletelyStronglyIrredIn (maxElems (S \ {⊤})) q

/-- Definitional unfolding of `Order.HasMaxPropertyOn`. -/
theorem hasMaxPropertyOn_def (S : Set L) :
    HasMaxPropertyOn S =
      ∀ q ∈ maxElems (S \ {⊤}), IsStronglyIrredIn (maxElems (S \ {⊤})) q := rfl

/-- Definitional unfolding of `Order.HasCompleteMaxPropertyOn`. -/
theorem hasCompleteMaxPropertyOn_def (S : Set L) :
    HasCompleteMaxPropertyOn S =
      ∀ q ∈ maxElems (S \ {⊤}), IsCompletelyStronglyIrredIn (maxElems (S \ {⊤})) q := rfl

/-- Every `Order.HasCompleteMaxPropertyOn` subset satisfies `Order.HasMaxPropertyOn`. -/
theorem HasCompleteMaxPropertyOn.hasMaxPropertyOn {S : Set L}
    (h : HasCompleteMaxPropertyOn S) : HasMaxPropertyOn S :=
  fun q hq ↦ (h q hq).isStronglyIrredIn

/-- `Order.HasCompleteMaxPropertyOn S` is equivalent to `Order.IsBMax (S \ {⊤})`. -/
theorem hasCompleteMaxPropertyOn_iff_isBMax {S : Set L} :
    HasCompleteMaxPropertyOn S ↔ IsBMax (S \ {⊤}) :=
  ⟨fun h q hq ↦ isBarelyMax_iff_mem_maxElems_and_csi.mpr ⟨hq, h q hq⟩,
    fun h q hq ↦ (isBarelyMax_iff_mem_maxElems_and_csi.mp (h q hq)).2⟩

/-- A pair `(X, A)` is `X`-atomic if every element of `A` lies above a minimal element of `X`. -/
def IsXAtomic (X A : Set L) : Prop :=
  ∀ a ∈ A, ∃ m ∈ minElems X, m ≤ a

/-- A pair `(X, A)` is `X`-coatomic if every element of `A` lies below a maximal element of
`X`. -/
def IsXCoatomic (X A : Set L) : Prop :=
  ∀ a ∈ A, ∃ m ∈ maxElems X, a ≤ m

/-- Definitional unfolding of `Order.IsXAtomic`. -/
theorem isXAtomic_def (X A : Set L) :
    IsXAtomic X A = ∀ a ∈ A, ∃ m ∈ minElems X, m ≤ a := rfl

/-- Definitional unfolding of `Order.IsXCoatomic`. -/
theorem isXCoatomic_def (X A : Set L) :
    IsXCoatomic X A = ∀ a ∈ A, ∃ m ∈ maxElems X, a ≤ m := rfl

end IrredAndExtremal

section GlobalMaxAndCompactTop

/-- A complete lattice `L` has the max-property if `Set.univ : Set L` has `HasMaxPropertyOn`. -/
def HasMaxProperty (L : Type*) [CompleteLattice L] : Prop :=
  HasMaxPropertyOn (Set.univ : Set L)

/-- A complete lattice `L` has the complete max-property if `Set.univ : Set L` has
`HasCompleteMaxPropertyOn`. -/
def HasCompleteMaxProperty (L : Type*) [CompleteLattice L] : Prop :=
  HasCompleteMaxPropertyOn (Set.univ : Set L)

/-- Definitional unfolding of `Order.HasMaxProperty`. -/
theorem hasMaxProperty_def (L : Type*) [CompleteLattice L] :
    HasMaxProperty L = HasMaxPropertyOn (Set.univ : Set L) := rfl

/-- Definitional unfolding of `Order.HasCompleteMaxProperty`. -/
theorem hasCompleteMaxProperty_def (L : Type*) [CompleteLattice L] :
    HasCompleteMaxProperty L = HasCompleteMaxPropertyOn (Set.univ : Set L) := rfl

/-- Every `Order.HasCompleteMaxProperty` complete lattice satisfies `Order.HasMaxProperty`. -/
theorem HasCompleteMaxProperty.hasMaxProperty {L : Type*} [CompleteLattice L]
    (h : HasCompleteMaxProperty L) : HasMaxProperty L :=
  HasCompleteMaxPropertyOn.hasMaxPropertyOn h

/-- A complete lattice `L` has a finitely joinable top element if every subset `S` with
`sSup S = ⊤` contains a finite subset `F` with `F.sup id = ⊤`. -/
def IsFinitelyJoinableTop (L : Type*) [CompleteLattice L] : Prop :=
  ∀ S : Set L, sSup S = ⊤ → ∃ F : Finset L, (F : Set L) ⊆ S ∧ F.sup id = ⊤

/-- Definitional unfolding of `Order.IsFinitelyJoinableTop`. -/
theorem isFinitelyJoinableTop_def (L : Type*) [CompleteLattice L] :
    IsFinitelyJoinableTop L =
      ∀ S : Set L, sSup S = ⊤ → ∃ F : Finset L, (F : Set L) ⊆ S ∧ F.sup id = ⊤ := rfl

/-- Definitional equivalence for `Order.IsFinitelyJoinableTop`. -/
theorem isFinitelyJoinableTop_iff (L : Type*) [CompleteLattice L] :
    IsFinitelyJoinableTop L ↔
      ∀ S : Set L, sSup S = ⊤ → ∃ F : Finset L, (F : Set L) ⊆ S ∧ F.sup id = ⊤ := Iff.rfl

/-- A complete lattice has a finitely joinable top element if and only if `⊤` is a compact
element (`IsCompactElement`). -/
theorem isFinitelyJoinableTop_iff_isCompactElement_top (L : Type*) [CompleteLattice L] :
    IsFinitelyJoinableTop L ↔ IsCompactElement (⊤ : L) := by
  rw [isFinitelyJoinableTop_iff, isCompactElement_iff_exists_le_sSup_of_le_sSup]
  simp only [top_le_iff]

/-- Every complete lattice with a finitely joinable top element is coatomic (`IsCoatomic`). -/
theorem IsFinitelyJoinableTop.isCoatomic {L : Type*} [CompleteLattice L]
    (h : IsFinitelyJoinableTop L) : IsCoatomic L :=
  CompleteLattice.coatomic_of_top_compact ((isFinitelyJoinableTop_iff_isCompactElement_top L).mp h)

end GlobalMaxAndCompactTop

/-! ### `XTop` carrier, variety, radical, and Zariski-like topology -/

/-- The carrier type `XTop X` of elements of a subset `X : Set L` of a complete lattice. -/
@[ext]
structure XTop {L : Type*} [CompleteLattice L] (X : Set L) where
  /-- The underlying lattice element. -/
  val : L
  /-- Witness that the element belongs to `X`. -/
  mem : val ∈ X

section XTopSection

variable {L : Type*} [CompleteLattice L]

namespace XTop

section OrderPart

variable {X : Set L}

/-- Induced partial order on `Order.XTop X`. -/
instance instPartialOrder : PartialOrder (XTop X) :=
  PartialOrder.lift XTop.val (fun _ _ h ↦ XTop.ext h)

@[simp, grind =]
theorem le_iff {x y : XTop X} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =]
theorem lt_iff {x y : XTop X} : x < y ↔ x.val < y.val := Iff.rfl

variable (X) in
/-- The canonical order isomorphism between `Order.XTop X` and the subtype `X`. -/
@[simps]
def orderIsoSubtype : XTop X ≃o X where
  toFun x := ⟨x.val, x.mem⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A point `x : Order.XTop X` is order-minimal (`IsMin`) iff `x.val ∈ Order.minElems X`. -/
theorem isMin_iff_val_mem_minElems {x : XTop X} : IsMin x ↔ x.val ∈ minElems X := by
  refine ⟨fun h ↦ ⟨x.mem, fun z hz hzx ↦ ?_⟩, fun h y hyx ↦ ?_⟩
  · have hle : (⟨z, hz⟩ : XTop X) ≤ x := hzx
    exact le_antisymm hzx (h hle)
  · exact (h.2 y.val y.mem hyx).ge

/-- A point `x : Order.XTop X` is order-maximal (`IsMax`) iff `x.val ∈ Order.maxElems X`. -/
theorem isMax_iff_val_mem_maxElems {x : XTop X} : IsMax x ↔ x.val ∈ maxElems X := by
  refine ⟨fun h ↦ ⟨x.mem, fun z hz hxz ↦ ?_⟩, fun h y hxy ↦ ?_⟩
  · have hle : x ≤ (⟨z, hz⟩ : XTop X) := hxz
    exact le_antisymm (h hle) hxz
  · exact (h.2 y.val y.mem hxy).le

/-- The Zariski-like variety of `a : L` inside `Order.XTop X`: all `x ∈ X` with `a ≤ x`. -/
def variety (X : Set L) (a : L) : Set (XTop X) :=
  {x | a ≤ x.val}

/-- The basic open complement of `Order.XTop.variety X a`. -/
def basicOpen (X : Set L) (a : L) : Set (XTop X) :=
  (variety X a)ᶜ

/-- The vanishing infimum of a subset `Y : Set (Order.XTop X)` in `L`. -/
def vanishingInf (X : Set L) (Y : Set (XTop X)) : L :=
  sInf (XTop.val '' Y)

/-- Definitional unfolding of `Order.XTop.variety`. -/
theorem variety_def (X : Set L) (a : L) : variety X a = {x | a ≤ x.val} := rfl

/-- Definitional unfolding of `Order.XTop.basicOpen`. -/
theorem basicOpen_def (X : Set L) (a : L) : basicOpen X a = (variety X a)ᶜ := rfl

/-- Definitional unfolding of `Order.XTop.vanishingInf`. -/
theorem vanishingInf_def (X : Set L) (Y : Set (XTop X)) :
    vanishingInf X Y = sInf (XTop.val '' Y) := rfl

@[simp, grind =]
theorem mem_variety_iff {a : L} {x : XTop X} : x ∈ variety X a ↔ a ≤ x.val := Iff.rfl

@[simp, grind =]
theorem mem_basicOpen_iff {a : L} {x : XTop X} : x ∈ basicOpen X a ↔ ¬ a ≤ x.val := Iff.rfl

@[simp]
theorem compl_variety_eq_basicOpen (X : Set L) (a : L) :
    (variety X a)ᶜ = basicOpen X a := rfl

@[simp]
theorem compl_basicOpen_eq_variety (X : Set L) (a : L) :
    (basicOpen X a)ᶜ = variety X a := compl_compl _

/-- Upper-bound characterization of `Order.XTop.vanishingInf`. -/
theorem le_vanishingInf_iff {a : L} {Y : Set (XTop X)} :
    a ≤ vanishingInf X Y ↔ ∀ x ∈ Y, a ≤ x.val := by
  simp only [vanishingInf, le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

@[simp]
theorem vanishingInf_singleton (x : XTop X) : vanishingInf X {x} = x.val := by
  simp only [vanishingInf, Set.image_singleton, sInf_singleton]

variable (X) in
/-- `Order.XTop.variety` and `Order.XTop.vanishingInf` form an antitone Galois connection between
`L` and `(Set (Order.XTop X))ᵒᵈ`. -/
theorem gc_variety_vanishingInf :
    GaloisConnection
      (fun a : L ↦ OrderDual.toDual (variety X a))
      (fun Y : (Set (XTop X))ᵒᵈ ↦ vanishingInf X (OrderDual.ofDual Y)) := by
  intro a Y
  simp only [OrderDual.toDual_le, Set.subset_def, mem_variety_iff, le_vanishingInf_iff]

/-- Inclusion into a variety is equivalent to bounding the vanishing infimum from below. -/
theorem subset_variety_iff_le_vanishingInf {a : L} {Y : Set (XTop X)} :
    Y ⊆ variety X a ↔ a ≤ vanishingInf X Y :=
  gc_variety_vanishingInf X a (OrderDual.toDual Y)

/-- `Order.XTop.variety` is antitone. -/
theorem variety_anti {a b : L} (hab : a ≤ b) : variety X b ⊆ variety X a :=
  (gc_variety_vanishingInf X).monotone_l hab

/-- `Order.XTop.vanishingInf` is antitone. -/
theorem vanishingInf_anti {Y₁ Y₂ : Set (XTop X)} (hY : Y₁ ⊆ Y₂) :
    vanishingInf X Y₂ ≤ vanishingInf X Y₁ :=
  (gc_variety_vanishingInf X).monotone_u hY

@[simp]
theorem variety_bot (X : Set L) : variety X (⊥ : L) = Set.univ := by
  ext x
  simp only [mem_variety_iff, bot_le, Set.mem_univ]

/-- When `⊤ ∉ X`, the variety of `⊤` is empty. -/
theorem variety_top (hX : (⊤ : L) ∉ X) : variety X (⊤ : L) = ∅ := by
  ext x
  simp only [mem_variety_iff, top_le_iff, Set.mem_empty_iff_false, iff_false]
  intro hx
  exact hX (hx ▸ x.mem)

/-- `Order.XTop.variety` converts arbitrary suprema into intersections. -/
theorem variety_sSup (X : Set L) (S : Set L) :
    variety X (sSup S) = ⋂ a ∈ S, variety X a := by
  ext x
  simp only [mem_variety_iff, sSup_le_iff, Set.mem_iInter]

/-- `Order.XTop.variety` converts indexed suprema into intersections. -/
theorem variety_iSup {ι : Sort*} (X : Set L) (f : ι → L) :
    variety X (⨆ i, f i) = ⋂ i, variety X (f i) := by
  ext x
  simp only [mem_variety_iff, iSup_le_iff, Set.mem_iInter]

/-- `Order.XTop.variety` converts binary joins into binary intersections. -/
theorem variety_sup (X : Set L) (a b : L) :
    variety X (a ⊔ b) = variety X a ∩ variety X b := by
  ext x
  simp only [mem_variety_iff, sup_le_iff, Set.mem_inter_iff]

end OrderPart

end XTop

section RadicalClosure

variable {X : Set L}

/-- The `X`-radical of `a : L`, defined as the infimum of all elements of `X` above `a`. -/
def xRadical (X : Set L) (a : L) : L :=
  XTop.vanishingInf X (XTop.variety X a)

/-- The set of `X`-radical elements of `L`, i.e., fixed points of `Order.xRadical X`. -/
def radicalElems (X : Set L) : Set L :=
  {a : L | xRadical X a = a}

/-- Definitional unfolding of `Order.xRadical`. -/
theorem xRadical_def (X : Set L) (a : L) :
    xRadical X a = XTop.vanishingInf X (XTop.variety X a) := rfl

/-- Explicit infimum formula for `Order.xRadical`. -/
theorem xRadical_eq_sInf (X : Set L) (a : L) :
    xRadical X a = sInf {q ∈ X | a ≤ q} := by
  have himg : XTop.val '' XTop.variety X a = {q ∈ X | a ≤ q} := by
    ext q
    simp only [Set.mem_image, XTop.mem_variety_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx, hxq⟩ ↦ hxq ▸ ⟨x.mem, hx⟩, fun ⟨hqX, haq⟩ ↦ ⟨⟨q, hqX⟩, haq, rfl⟩⟩
  rw [xRadical_def, XTop.vanishingInf_def, himg]

/-- Definitional unfolding of `Order.radicalElems`. -/
theorem radicalElems_def (X : Set L) :
    radicalElems X = {a : L | xRadical X a = a} := rfl

@[simp, grind =]
theorem mem_radicalElems_iff {a : L} : a ∈ radicalElems X ↔ xRadical X a = a := Iff.rfl

/-- `Order.xRadical` is extensive: `a ≤ xRadical X a`. -/
theorem le_xRadical (X : Set L) (a : L) : a ≤ xRadical X a :=
  (XTop.gc_variety_vanishingInf X).le_u_l a

/-- `Order.xRadical` is monotone. -/
theorem xRadical_mono (X : Set L) : Monotone (xRadical X) :=
  (XTop.gc_variety_vanishingInf X).monotone_u.comp (XTop.gc_variety_vanishingInf X).monotone_l

/-- Applying `Order.XTop.variety` after `Order.xRadical` leaves the variety unchanged. -/
@[simp]
theorem XTop.variety_xRadical (X : Set L) (a : L) :
    XTop.variety X (xRadical X a) = XTop.variety X a :=
  OrderDual.toDual.injective ((XTop.gc_variety_vanishingInf X).l_u_l_eq_l a)

/-- `Order.xRadical` is idempotent. -/
@[simp]
theorem xRadical_idem (X : Set L) (a : L) : xRadical X (xRadical X a) = xRadical X a := by
  rw [xRadical_def, XTop.variety_xRadical, ← xRadical_def]

/-- `Order.xRadical X a` always belongs to `Order.radicalElems X`. -/
theorem xRadical_mem_radicalElems (X : Set L) (a : L) : xRadical X a ∈ radicalElems X :=
  xRadical_idem X a

/-- Every vanishing infimum belongs to `Order.radicalElems X`. -/
theorem XTop.vanishingInf_mem_radicalElems (X : Set L) (Y : Set (XTop X)) :
    XTop.vanishingInf X Y ∈ radicalElems X :=
  (XTop.gc_variety_vanishingInf X).u_l_u_eq_u (OrderDual.toDual Y)

/-- Every element of `X` is `X`-radical. -/
theorem subset_radicalElems (X : Set L) : X ⊆ radicalElems X := by
  intro q hq
  refine le_antisymm ?_ (le_xRadical X q)
  rw [xRadical_eq_sInf]
  exact sInf_le ⟨hq, le_rfl⟩

/-- The `X`-radical of `⊤` is `⊤`. -/
@[simp]
theorem xRadical_top (X : Set L) : xRadical X ⊤ = ⊤ :=
  le_antisymm le_top (le_xRadical X ⊤)

/-- `⊤` always belongs to `Order.radicalElems X`. -/
theorem top_mem_radicalElems (X : Set L) : (⊤ : L) ∈ radicalElems X :=
  xRadical_top X

/-- `Order.radicalElems X` is closed under arbitrary infima. -/
theorem sInf_mem_radicalElems {S : Set L} (hS : S ⊆ radicalElems X) :
    sInf S ∈ radicalElems X := by
  refine le_antisymm ?_ (le_xRadical X (sInf S))
  refine le_sInf fun a ha ↦ ?_
  calc
    xRadical X (sInf S) ≤ xRadical X a := xRadical_mono X (sInf_le ha)
    _ = a := hS ha

/-- `Order.radicalElems X` is closed under binary meets. -/
theorem inf_mem_radicalElems {a b : L} (ha : a ∈ radicalElems X) (hb : b ∈ radicalElems X) :
    a ⊓ b ∈ radicalElems X := by
  rw [← sInf_pair]
  refine sInf_mem_radicalElems ?_
  rintro x (rfl | rfl) <;> assumption

/-- Two elements have the same variety iff they have the same `X`-radical. -/
theorem XTop.variety_eq_iff (X : Set L) (a b : L) :
    XTop.variety X a = XTop.variety X b ↔ xRadical X a = xRadical X b := by
  refine ⟨fun h ↦ by simp only [xRadical_def, h], fun h ↦ ?_⟩
  rw [← XTop.variety_xRadical X a, h, XTop.variety_xRadical X b]

end RadicalClosure

end XTopSection

/-! ### `IsXTop` class and Zariski-like topology -/

/-- A subset `X : Set L` of a complete lattice is `X`-top (`IsXTop L X`) if `⊤ ∉ X` and
the varieties `Order.XTop.variety X a` are closed under binary unions. -/
class IsXTop (L : Type*) [CompleteLattice L] (X : Set L) : Prop where
  /-- The top element does not belong to `X`. -/
  top_notMem : (⊤ : L) ∉ X
  /-- Finite unions of varieties are again varieties. -/
  exists_variety_union : ∀ a b : L, ∃ c : L, XTop.variety X a ∪ XTop.variety X b = XTop.variety X c

/-- Equivalence unfolding `Order.IsXTop`. -/
theorem isXTop_iff (L : Type*) [CompleteLattice L] (X : Set L) :
    IsXTop L X ↔
      (⊤ : L) ∉ X ∧ ∀ a b : L, ∃ c : L, XTop.variety X a ∪ XTop.variety X b = XTop.variety X c :=
  ⟨fun h ↦ ⟨h.top_notMem, h.exists_variety_union⟩, fun h ↦ ⟨h.1, h.2⟩⟩

section XTopTheory

variable {L : Type*} [CompleteLattice L]

namespace XTop

section Topology

variable {X : Set L} [IsXTop L X]

/-- The Zariski-like topology on `Order.XTop X` generated by the closed sets
`Set.range (Order.XTop.variety X)`. -/
instance instTopologicalSpace : TopologicalSpace (XTop X) :=
  TopologicalSpace.ofClosed (Set.range (variety X))
    ⟨⊤, variety_top IsXTop.top_notMem⟩
    (by
      intro Zs hZs
      rw [Set.sInter_eq_iInter]
      choose f hf using fun i : Zs ↦ hZs i.prop
      refine ⟨⨆ i : Zs, f i, ?_⟩
      simp_rw [← hf, variety_iSup])
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      obtain ⟨c, hc⟩ := IsXTop.exists_variety_union (X := X) a b
      exact ⟨c, hc.symm⟩)

private lemma isOpen_iff_compl_mem_range_variety (U : Set (XTop X)) :
    IsOpen U ↔ Uᶜ ∈ Set.range (variety X) := Iff.rfl

/-- A subset `Z` of `Order.XTop X` is closed iff `Z = Order.XTop.variety X a` for some
`a : L`. -/
theorem isClosed_iff_exists_variety {Z : Set (XTop X)} :
    IsClosed Z ↔ ∃ a : L, Z = variety X a := by
  rw [← isOpen_compl_iff, isOpen_iff_compl_mem_range_variety, compl_compl]
  simp only [Set.mem_range, eq_comm]

/-- A subset `Z` of `Order.XTop X` is closed iff `Z = Order.XTop.variety X a` for some
`a ∈ Order.radicalElems X`. -/
theorem isClosed_iff_exists_radicalElems {Z : Set (XTop X)} :
    IsClosed Z ↔ ∃ a ∈ radicalElems X, Z = variety X a := by
  rw [isClosed_iff_exists_variety]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨xRadical X a, xRadical_mem_radicalElems X a, ?_⟩,
    fun ⟨a, _, ha⟩ ↦ ⟨a, ha⟩⟩
  simpa only [variety_xRadical] using ha

/-- A subset `U` of `Order.XTop X` is open iff `U = Order.XTop.basicOpen X a` for some
`a : L`. -/
theorem isOpen_iff_exists_basicOpen {U : Set (XTop X)} :
    IsOpen U ↔ ∃ a : L, U = basicOpen X a := by
  rw [← isClosed_compl_iff, isClosed_iff_exists_variety]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [basicOpen_def, ← ha, compl_compl]
  · rintro ⟨a, rfl⟩
    exact ⟨a, compl_basicOpen_eq_variety X a⟩

/-- Every variety `Order.XTop.variety X a` is closed in `Order.XTop X`. -/
@[simp]
theorem isClosed_variety (a : L) : IsClosed (variety X a) :=
  isClosed_iff_exists_variety.mpr ⟨a, rfl⟩

/-- Every basic open set `Order.XTop.basicOpen X a` is open in `Order.XTop X`. -/
@[simp]
theorem isOpen_basicOpen (a : L) : IsOpen (basicOpen X a) :=
  isOpen_iff_exists_basicOpen.mpr ⟨a, rfl⟩

/-- The topological closure of `Y` in `Order.XTop X` equals the variety of its vanishing
infimum. -/
theorem closure_eq_variety_vanishingInf (Y : Set (XTop X)) :
    closure Y = variety X (vanishingInf X Y) := by
  obtain ⟨a, ha⟩ := isClosed_iff_exists_variety.mp (isClosed_closure (s := Y))
  refine Set.Subset.antisymm (closure_minimal ?_ (isClosed_variety _)) ?_
  · exact subset_variety_iff_le_vanishingInf.mpr le_rfl
  · rw [ha]
    exact variety_anti (subset_variety_iff_le_vanishingInf.mp (ha ▸ subset_closure))

/-- The closure of a singleton `{x}` in `Order.XTop X` equals `Order.XTop.variety X x.val`. -/
theorem closure_singleton_eq_variety (x : XTop X) :
    closure ({x} : Set (XTop X)) = variety X x.val := by
  rw [closure_eq_variety_vanishingInf, vanishingInf_singleton]

/-- Specialization in `Order.XTop X` coincides with the induced lattice order `x ≤ y`. -/
theorem specializes_iff_le (x y : XTop X) : x ⤳ y ↔ x ≤ y := by
  rw [specializes_iff_mem_closure, closure_singleton_eq_variety, mem_variety_iff, le_iff]

/-- Every `Order.XTop X` space is `T0Space`. -/
instance instT0Space : T0Space (XTop X) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  rw [inseparable_iff_specializes_and, specializes_iff_le, specializes_iff_le] at hxy
  exact le_antisymm hxy.1 hxy.2

variable (X) in
/-- Antitone order isomorphism between closed subsets of `Order.XTop X` and
`Order.radicalElems X`. -/
def closedsOrderIsoRadicalElems :
    (TopologicalSpace.Closeds (XTop X))ᵒᵈ ≃o radicalElems X where
  toFun C :=
    ⟨vanishingInf X ((OrderDual.ofDual C : TopologicalSpace.Closeds (XTop X)) : Set (XTop X)),
      vanishingInf_mem_radicalElems X _⟩
  invFun a := OrderDual.toDual ⟨variety X a.val, isClosed_variety a.val⟩
  left_inv C := by
    apply OrderDual.ofDual.injective
    ext1
    let K : TopologicalSpace.Closeds (XTop X) := OrderDual.ofDual C
    change variety X (vanishingInf X (K : Set (XTop X))) = (K : Set (XTop X))
    rw [← closure_eq_variety_vanishingInf, K.isClosed.closure_eq]
  right_inv a := by
    ext1
    exact a.property
  map_rel_iff' {C₁ C₂} := by
    let K₁ : TopologicalSpace.Closeds (XTop X) := OrderDual.ofDual C₁
    let K₂ : TopologicalSpace.Closeds (XTop X) := OrderDual.ofDual C₂
    change vanishingInf X (K₁ : Set (XTop X)) ≤ vanishingInf X (K₂ : Set (XTop X)) ↔
      (K₂ : Set (XTop X)) ⊆ (K₁ : Set (XTop X))
    rw [← subset_variety_iff_le_vanishingInf, ← closure_eq_variety_vanishingInf,
      K₁.isClosed.closure_eq]

@[simp]
theorem closedsOrderIsoRadicalElems_apply (C : (TopologicalSpace.Closeds (XTop X))ᵒᵈ) :
    (closedsOrderIsoRadicalElems X C : L) =
      vanishingInf X ((OrderDual.ofDual C : TopologicalSpace.Closeds (XTop X)) : Set (XTop X)) :=
  rfl

@[simp]
theorem closedsOrderIsoRadicalElems_symm_apply (a : radicalElems X) :
    ((OrderDual.ofDual ((closedsOrderIsoRadicalElems X).symm a) :
      TopologicalSpace.Closeds (XTop X)) : Set (XTop X)) = variety X a.val :=
  rfl

/-- `Order.XTop X` is a Noetherian space if and only if `Order.radicalElems X` satisfies the
ascending chain condition (`WellFoundedGT`). -/
theorem noetherianSpace_iff_wellFoundedGT_radicalElems :
    TopologicalSpace.NoetherianSpace (XTop X) ↔ WellFoundedGT (radicalElems X) := by
  have h1 : TopologicalSpace.NoetherianSpace (XTop X) ↔
      WellFoundedLT (TopologicalSpace.Closeds (XTop X)) :=
    (TopologicalSpace.noetherianSpace_tfae (XTop X)).out 1 2
  have h2 : WellFoundedLT (TopologicalSpace.Closeds (XTop X)) ↔
      WellFoundedGT (TopologicalSpace.Closeds (XTop X))ᵒᵈ :=
    ⟨fun ⟨h⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨h⟩⟩
  rw [h1, h2]
  let e := closedsOrderIsoRadicalElems X
  exact ⟨fun _ ↦ e.symm.toOrderEmbedding.wellFoundedGT, fun _ ↦ e.toOrderEmbedding.wellFoundedGT⟩

end Topology

private lemma exists_mem_ge_of_mem_radicalElems_ne_top {X : Set L} {a : L}
    (haR : a ∈ radicalElems X) (hatop : a ≠ ⊤) : ∃ q ∈ X, a ≤ q := by
  by_contra hempty
  push Not at hempty
  have heq : {q ∈ X | a ≤ q} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦ hempty q hq.1 hq.2
  have htop : a = ⊤ := by
    rw [← haR, xRadical_eq_sInf, heq, sInf_empty]
  exact hatop htop

/-- When `⊤ ∉ X`, maximal elements of `X` coincide with maximal elements of
`Order.radicalElems X \ {⊤}`. -/
theorem maxElems_eq_maxElems_radicalElems_of_top_notMem {X : Set L} (hX : (⊤ : L) ∉ X) :
    maxElems X = maxElems (radicalElems X \ {⊤}) := by
  have hXR : X ⊆ radicalElems X \ {⊤} :=
    fun q hq ↦ ⟨subset_radicalElems X hq, fun htop ↦ hX (htop ▸ hq)⟩
  ext a
  constructor
  · rintro ⟨haX, hamax⟩
    refine ⟨hXR haX, fun b ⟨hbR, hbtop⟩ hab ↦ ?_⟩
    obtain ⟨q, hqX, hbq⟩ := exists_mem_ge_of_mem_radicalElems_ne_top hbR hbtop
    exact le_antisymm (hbq.trans (hamax q hqX (hab.trans hbq)).le) hab
  · rintro ⟨⟨haR, hatop⟩, hamax⟩
    obtain ⟨q, hqX, haq⟩ := exists_mem_ge_of_mem_radicalElems_ne_top haR hatop
    have hqa : q = a := hamax q (hXR hqX) haq
    exact ⟨hqa ▸ hqX, fun x hx hax ↦ hamax x (hXR hx) hax⟩

/-- For any `[Order.IsXTop L X]`, maximal elements of `X` coincide with maximal elements of
`Order.radicalElems X \ {⊤}`. -/
theorem maxElems_eq_maxElems_radicalElems (X : Set L) [IsXTop L X] :
    maxElems X = maxElems (radicalElems X \ {⊤}) :=
  maxElems_eq_maxElems_radicalElems_of_top_notMem IsXTop.top_notMem

end XTop

/-! ### Abuhlail–Lomp Theorem, Noetherian/spectral results, and subspace inheritance -/

/-- **Abuhlail–Lomp Theorem**: assuming `⊤ ∉ X`, `Order.IsXTop L X` holds if and only if every
`x ∈ X` is strongly `Order.radicalElems X`-irreducible. -/
theorem isXTop_iff_forall_isStronglyIrredIn_radicalElems {X : Set L} (hX : (⊤ : L) ∉ X) :
    IsXTop L X ↔ ∀ x ∈ X, IsStronglyIrredIn (radicalElems X) x := by
  constructor
  · intro hinst x hx
    have hne : x ≠ ⊤ := fun htop ↦ hX (htop ▸ hx)
    rw [isStronglyIrredIn_iff_binary (fun a ha b hb ↦ inf_mem_radicalElems ha hb) hne]
    intro a ha b hb hab
    obtain ⟨c, hc⟩ := hinst.exists_variety_union a b
    have hca : c ≤ a := by
      calc
        c ≤ xRadical X a :=
          XTop.subset_variety_iff_le_vanishingInf.mp (hc ▸ Set.subset_union_left)
        _ = a := ha
    have hcb : c ≤ b := by
      calc
        c ≤ xRadical X b :=
          XTop.subset_variety_iff_le_vanishingInf.mp (hc ▸ Set.subset_union_right)
        _ = b := hb
    have hcx : c ≤ x := (le_inf hca hcb).trans hab
    have hxmem : (⟨x, hx⟩ : XTop X) ∈ XTop.variety X c := hcx
    rw [← hc] at hxmem
    exact hxmem
  · refine fun h ↦ ⟨hX, fun a b ↦ ⟨xRadical X a ⊓ xRadical X b, ?_⟩⟩
    ext x
    simp only [Set.mem_union, XTop.mem_variety_iff]
    constructor
    · rintro (hax | hbx)
      · have hrx : x ∈ XTop.variety X (xRadical X a) := by
          rw [XTop.variety_xRadical]
          exact hax
        exact inf_le_left.trans hrx
      · have hrx : x ∈ XTop.variety X (xRadical X b) := by
          rw [XTop.variety_xRadical]
          exact hbx
        exact inf_le_right.trans hrx
    · intro hinf
      have hpair : ({xRadical X a, xRadical X b} : Set L) ⊆ radicalElems X := by
        rintro y (rfl | rfl)
        · exact xRadical_mem_radicalElems X a
        · exact xRadical_mem_radicalElems X b
      obtain ⟨r, hr, hrx⟩ :=
        h x.val x.mem {xRadical X a, xRadical X b} (Set.toFinite _) hpair (by simpa using hinf)
      rcases hr with rfl | rfl
      · exact Or.inl ((le_xRadical X a).trans hrx)
      · exact Or.inr ((le_xRadical X b).trans hrx)

namespace XTop

section IrredAndSober

variable {X : Set L} [IsXTop L X]

/-- For a radical element `a ∈ Order.radicalElems X`, the variety `Order.XTop.variety X a` is
irreducible in `Order.XTop X` iff `a ≠ ⊤` and `a` is strongly `Order.radicalElems X`-irreducible. -/
theorem isIrreducible_variety_iff {a : L} (ha : a ∈ radicalElems X) :
    IsIrreducible (variety X a) ↔ a ≠ ⊤ ∧ IsStronglyIrredIn (radicalElems X) a := by
  constructor
  · intro h
    have hatop : a ≠ ⊤ := by
      rintro rfl
      rw [variety_top IsXTop.top_notMem] at h
      exact h.nonempty.ne_empty rfl
    refine ⟨hatop, ?_⟩
    rw [isStronglyIrredIn_iff_binary (fun u hu v hv ↦ inf_mem_radicalElems hu hv) hatop]
    intro b hb c hc hbc
    have hsub : variety X a ⊆ variety X b ∪ variety X c := by
      intro x hx
      have hle : b ⊓ c ≤ x.val := hbc.trans hx
      have hsi : IsStronglyIrredIn (radicalElems X) x.val :=
        (isXTop_iff_forall_isStronglyIrredIn_radicalElems IsXTop.top_notMem).mp ‹_› x.val x.mem
      have hxne : x.val ≠ ⊤ := fun htop ↦ IsXTop.top_notMem (L := L) (X := X) (htop ▸ x.mem)
      rw [isStronglyIrredIn_iff_binary (fun u hu v hv ↦ inf_mem_radicalElems hu hv) hxne] at hsi
      exact hsi b hb c hc hle
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp h.isPreirreducible)
        (variety X b) (variety X c) (isClosed_variety b) (isClosed_variety c) hsub with
      hbsub | hcsub
    · exact Or.inl (ha ▸ subset_variety_iff_le_vanishingInf.mp hbsub)
    · exact Or.inr (ha ▸ subset_variety_iff_le_vanishingInf.mp hcsub)
  · rintro ⟨hatop, hasi⟩
    refine ⟨?_, ?_⟩
    · by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have htop : a = ⊤ := by
        calc
          a = xRadical X a := ha.symm
          _ = vanishingInf X (variety X a) := rfl
          _ = sInf (XTop.val '' ∅) := by rw [hempty, vanishingInf_def]
          _ = ⊤ := by simp only [Set.image_empty, sInf_empty]
      exact hatop htop
    · rw [isPreirreducible_iff_isClosed_union_isClosed]
      intro C₁ C₂ hC₁ hC₂ hsub
      obtain ⟨b, hb, rfl⟩ := isClosed_iff_exists_radicalElems.mp hC₁
      obtain ⟨c, hc, rfl⟩ := isClosed_iff_exists_radicalElems.mp hC₂
      have hsub_inf : variety X a ⊆ variety X (b ⊓ c) := by
        intro x hx
        rcases hsub hx with hbx | hcx
        · exact inf_le_left.trans hbx
        · exact inf_le_right.trans hcx
      have hbc_le : b ⊓ c ≤ a := ha ▸ subset_variety_iff_le_vanishingInf.mp hsub_inf
      rw [isStronglyIrredIn_iff_binary (fun u hu v hv ↦ inf_mem_radicalElems hu hv) hatop] at hasi
      rcases hasi b hb c hc hbc_le with hba | hca
      · exact Or.inl (variety_anti hba)
      · exact Or.inr (variety_anti hca)

/-- In a quasi-sober `Order.XTop X` space, every non-top strongly
`Order.radicalElems X`-irreducible radical element belongs to `X`. -/
theorem mem_of_isStronglyIrredIn_of_quasiSober [QuasiSober (XTop X)] {a : L}
    (ha : a ∈ radicalElems X \ {⊤}) (hsi : IsStronglyIrredIn (radicalElems X) a) : a ∈ X := by
  have hirr : IsIrreducible (variety X a) :=
    (isIrreducible_variety_iff ha.1).mpr ⟨ha.2, hsi⟩
  obtain ⟨x, hx⟩ := QuasiSober.sober hirr (isClosed_variety a)
  have heq : variety X x.val = variety X a := by
    rw [← closure_singleton_eq_variety]
    exact hx.def
  have hrad : xRadical X x.val = xRadical X a :=
    (variety_eq_iff X x.val a).mp heq
  rw [subset_radicalElems X x.mem, ha.1] at hrad
  exact hrad ▸ x.mem

end IrredAndSober

section SpectralAndNoetherian

/-- In a spectral `Order.XTop X` space, every non-top strongly
`Order.radicalElems X`-irreducible radical element belongs to `X`. -/
theorem mem_of_isStronglyIrredIn_of_spectralSpace (X : Set L) [IsXTop L X]
    [SpectralSpace (XTop X)] {a : L}
    (ha : a ∈ radicalElems X \ {⊤}) (hsi : IsStronglyIrredIn (radicalElems X) a) : a ∈ X :=
  mem_of_isStronglyIrredIn_of_quasiSober ha hsi

/-- If `Order.XTop X` is Noetherian and every non-top strongly `Order.radicalElems X`-irreducible
radical element belongs to `X`, then `Order.minElems X` is finite. -/
theorem finite_minElems_of_noetherianSpace (X : Set L) [IsXTop L X]
    [TopologicalSpace.NoetherianSpace (XTop X)]
    (hsober : ∀ a ∈ radicalElems X \ {⊤}, IsStronglyIrredIn (radicalElems X) a → a ∈ X) :
    (minElems X).Finite := by
  have hcomp : variety X '' minElems X ⊆ irreducibleComponents (XTop X) := by
    rintro _ ⟨m, hm, rfl⟩
    rw [irreducibleComponents_eq_maximals_closed, Set.mem_ofPred_eq, maximal_subset_iff]
    refine ⟨⟨isClosed_variety m, ?_⟩, fun W ⟨hWc, hWi⟩ hmW ↦ ?_⟩
    · rw [← closure_singleton_eq_variety ⟨m, hm.1⟩]
      exact isIrreducible_singleton.closure
    · have hWvar : W = variety X (vanishingInf X W) := by
        rw [← closure_eq_variety_vanishingInf, hWc.closure_eq]
      have haR : vanishingInf X W ∈ radicalElems X := vanishingInf_mem_radicalElems X W
      rw [hWvar] at hWi
      obtain ⟨hatop, hasi⟩ := (isIrreducible_variety_iff haR).mp hWi
      have haX : vanishingInf X W ∈ X := hsober _ ⟨haR, hatop⟩ hasi
      have ham : vanishingInf X W ≤ m := by
        have hmW' : (⟨m, hm.1⟩ : XTop X) ∈ W := hmW (le_rfl : m ≤ m)
        rw [hWvar] at hmW'
        exact hmW'
      have heq : vanishingInf X W = m := hm.2 _ haX ham
      exact (heq ▸ hWvar).symm
  have hinj : Set.InjOn (variety X) (minElems X) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hrad : xRadical X m₁ = xRadical X m₂ := (variety_eq_iff X m₁ m₂).mp heq
    rwa [subset_radicalElems X hm₁.1, subset_radicalElems X hm₂.1] at hrad
  exact Set.Finite.of_finite_image
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset hcomp) hinj

end SpectralAndNoetherian

end XTop

/-- Monotonicity of `Order.radicalElems`: if `Y ⊆ X`, then
`Order.radicalElems Y ⊆ Order.radicalElems X`. -/
theorem radicalElems_subset_of_subset {Y X : Set L} (hYX : Y ⊆ X) :
    radicalElems Y ⊆ radicalElems X := by
  intro a ha
  rw [← ha, xRadical_eq_sInf]
  exact sInf_mem_radicalElems fun q hq ↦ subset_radicalElems X (hYX hq.1)

/-- Subspace inheritance for `Order.IsXTop`: any subset `Y ⊆ X` of an `X`-top set is itself
`X`-top. -/
theorem IsXTop.of_subset {Y X : Set L} [IsXTop L X] (hYX : Y ⊆ X) : IsXTop L Y := by
  have hYtop : (⊤ : L) ∉ Y := fun h ↦ IsXTop.top_notMem (L := L) (X := X) (hYX h)
  rw [isXTop_iff_forall_isStronglyIrredIn_radicalElems hYtop]
  intro y hy
  have hx : IsStronglyIrredIn (radicalElems X) y :=
    (isXTop_iff_forall_isStronglyIrredIn_radicalElems IsXTop.top_notMem).mp ‹_› y (hYX hy)
  exact hx.anti (radicalElems_subset_of_subset hYX)

namespace XTop

/-- Canonical inclusion map `Order.XTop Y → Order.XTop X` associated with `Y ⊆ X`. -/
def inclusion {Y X : Set L} (hYX : Y ⊆ X) (y : XTop Y) : XTop X :=
  ⟨y.val, hYX y.mem⟩

@[simp, grind =]
theorem inclusion_apply_val {Y X : Set L} (hYX : Y ⊆ X) (y : XTop Y) :
    (inclusion hYX y).val = y.val := rfl

/-- The inclusion map `Order.XTop.inclusion hYX` is injective. -/
theorem inclusion_injective {Y X : Set L} (hYX : Y ⊆ X) :
    Function.Injective (inclusion hYX) :=
  fun _ _ h ↦ XTop.ext (congrArg (XTop.val (X := X)) h)

/-- When `Y ⊆ X` and both `X` and `Y` carry `Order.IsXTop`, the inclusion
`Order.XTop.inclusion hYX` is a topological embedding (`Topology.IsEmbedding`). -/
theorem isEmbedding_inclusion {Y X : Set L} [IsXTop L X] [IsXTop L Y] (hYX : Y ⊆ X) :
    IsEmbedding (inclusion hYX) where
  eq_induced := by
    rw [TopologicalSpace.ext_iff]
    intro U
    rw [isOpen_induced_iff, isOpen_iff_exists_basicOpen]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨basicOpen X a, isOpen_basicOpen a, ?_⟩
      ext y
      rfl
    · rintro ⟨V, hV, rfl⟩
      obtain ⟨a, rfl⟩ := isOpen_iff_exists_basicOpen.mp hV
      exact ⟨a, by ext y; rfl⟩
  injective := inclusion_injective hYX

end XTop

/-- In an `X`-top subset `X`, every `x ∈ X` is strongly `X`-irreducible. -/
theorem IsXTop.isStronglyIrredIn_self {X : Set L} [IsXTop L X] {x : L} (hx : x ∈ X) :
    IsStronglyIrredIn X x :=
  ((isXTop_iff_forall_isStronglyIrredIn_radicalElems IsXTop.top_notMem).mp ‹_› x hx).anti
    (subset_radicalElems X)

/-- In a finite `X`-top subset `X`, every `x ∈ X` is completely strongly `X`-irreducible. -/
theorem IsXTop.isCompletelyStronglyIrredIn_self_of_finite {X : Set L} [IsXTop L X]
    (hX : X.Finite) {x : L} (hx : x ∈ X) :
    IsCompletelyStronglyIrredIn X x :=
  (isCompletelyStronglyIrredIn_iff_isStronglyIrredIn_of_finite hX).mpr
    (IsXTop.isStronglyIrredIn_self hx)

/-- If `X` is `X`-top, then `Order.radicalElems X` satisfies `Order.HasMaxPropertyOn`. -/
theorem IsXTop.hasMaxPropertyOn_radicalElems (X : Set L) [IsXTop L X] :
    HasMaxPropertyOn (radicalElems X) := by
  intro q hq
  rw [← XTop.maxElems_eq_maxElems_radicalElems X] at hq
  have hsi : IsStronglyIrredIn (radicalElems X) q :=
    (isXTop_iff_forall_isStronglyIrredIn_radicalElems IsXTop.top_notMem).mp ‹_› q hq.1
  exact hsi.anti ((maxElems_subset _).trans Set.sdiff_subset)

/-- If `X` is `X`-top and `Order.maxElems X` is finite, then `X` is a `BMax`-set. -/
theorem IsXTop.isBMax_of_finite_maxElems {X : Set L} [IsXTop L X]
    (hmax : (maxElems X).Finite) : IsBMax X := by
  intro q hq
  rw [isBarelyMax_iff_mem_maxElems_and_csi,
    isCompletelyStronglyIrredIn_iff_isStronglyIrredIn_of_finite hmax]
  exact ⟨hq, (IsXTop.isStronglyIrredIn_self hq.1).anti (maxElems_subset X)⟩

/-- If `X` is `X`-top and `Order.minElems X` is finite, then `X` is an `AMin`-set. -/
theorem IsXTop.isAMin_of_finite_minElems {X : Set L} [IsXTop L X]
    (hmin : (minElems X).Finite) : IsAMin X := by
  intro q hq
  rw [isAbsMin_iff_mem_minElems_and_csi,
    isCompletelyStronglyIrredIn_iff_isStronglyIrredIn_of_finite hmin]
  exact ⟨hq, (IsXTop.isStronglyIrredIn_self hq.1).anti (minElems_subset X)⟩

end XTopTheory

end Order

/-! ### Prime spectrum bridge and finitely joinable top of ideals -/

section PrimeSpectrumBridge

open Order

namespace Ideal

/-- The set of prime ideals of a commutative semiring `R`. -/
def primeSet (R : Type*) [CommSemiring R] : Set (Ideal R) :=
  {P : Ideal R | P.IsPrime}

/-- Definitional unfolding of `Ideal.primeSet`. -/
theorem primeSet_def (R : Type*) [CommSemiring R] :
    primeSet R = {P : Ideal R | P.IsPrime} := rfl

@[simp, grind =]
theorem mem_primeSet_iff {R : Type*} [CommSemiring R] {P : Ideal R} :
    P ∈ primeSet R ↔ P.IsPrime := Iff.rfl

/-- For any commutative semiring `R`, the set of prime ideals `Ideal.primeSet R` is `X`-top in
the complete lattice `Ideal R`. -/
theorem isXTop_primeSet (R : Type*) [CommSemiring R] :
    IsXTop (Ideal R) (primeSet R) where
  top_notMem h := h.ne_top rfl
  exists_variety_union I J := ⟨I ⊓ J, by
    ext P
    simp only [Set.mem_union, XTop.mem_variety_iff]
    exact P.mem.inf_le.symm⟩

attribute [instance] isXTop_primeSet

/-- In `Ideal R`, the `primeSet R`-radical of an ideal `I` equals `I.radical`. -/
@[simp]
theorem xRadical_primeSet {R : Type*} [CommSemiring R] (I : Ideal R) :
    xRadical (primeSet R) I = I.radical := by
  rw [xRadical_eq_sInf, Ideal.radical_eq_sInf]
  congr 1
  ext J
  simp only [Set.mem_ofPred_eq, mem_primeSet_iff, and_comm]

/-- An ideal of a commutative semiring `R` lies in `Order.radicalElems (Ideal.primeSet R)` iff
it is a radical ideal (`Ideal.IsRadical`). -/
theorem mem_radicalElems_primeSet_iff {R : Type*} [CommSemiring R] {I : Ideal R} :
    I ∈ radicalElems (primeSet R) ↔ I.IsRadical := by
  rw [mem_radicalElems_iff, xRadical_primeSet, Ideal.radical_eq_iff]

/-- For any semiring `R`, the complete lattice `Ideal R` has a finitely joinable top element. -/
theorem isFinitelyJoinableTop (R : Type*) [Semiring R] :
    IsFinitelyJoinableTop (Ideal R) :=
  (isFinitelyJoinableTop_iff_isCompactElement_top (Ideal R)).mpr Ideal.isCompactElement_top

end Ideal

namespace PrimeSpectrum

variable (R : Type*) [CommSemiring R]

/-- Canonical order isomorphism between `PrimeSpectrum R` and `Order.XTop (Ideal.primeSet R)`. -/
@[simps]
def orderIsoXTop : PrimeSpectrum R ≃o XTop (Ideal.primeSet R) where
  toFun P := ⟨P.asIdeal, P.isPrime⟩
  invFun P := ⟨P.val, P.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Canonical homeomorphism between `PrimeSpectrum R` with the Zariski topology and
`Order.XTop (Ideal.primeSet R)` with the Zariski-like topology. -/
@[simps]
def homeomorphXTop : PrimeSpectrum R ≃ₜ XTop (Ideal.primeSet R) where
  toFun P := ⟨P.asIdeal, P.isPrime⟩
  invFun P := ⟨P.val, P.mem⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨I, rfl⟩ := XTop.isClosed_iff_exists_variety.mp hZ
    have hpre : (fun P : PrimeSpectrum R ↦ (⟨P.asIdeal, P.isPrime⟩ : XTop (Ideal.primeSet R))) ⁻¹'
        XTop.variety (Ideal.primeSet R) I = PrimeSpectrum.zeroLocus (I : Set R) := by
      ext P
      simp only [Set.mem_preimage, XTop.mem_variety_iff, PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe]
    rw [hpre]
    exact PrimeSpectrum.isClosed_zeroLocus (I : Set R)
  continuous_invFun := by
    rw [continuous_iff_isClosed]
    intro Z hZ
    obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus Z).mp hZ
    have hpre : (fun P : XTop (Ideal.primeSet R) ↦ (⟨P.val, P.mem⟩ : PrimeSpectrum R)) ⁻¹'
        PrimeSpectrum.zeroLocus s = XTop.variety (Ideal.primeSet R) (Ideal.span s) := by
      ext P
      simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, XTop.mem_variety_iff, Ideal.span_le]
    rw [hpre]
    exact XTop.isClosed_variety (Ideal.span s)

end PrimeSpectrum

end PrimeSpectrumBridge

/-! ### Nontrivial witnesses and counterexamples -/

namespace Order

section Witnesses

/-- Arithmetic witness: the set of prime ideals of `ℤ` satisfies `Order.IsXTop`. -/
theorem isXTop_primeSet_int : IsXTop (_root_.Ideal ℤ) (_root_.Ideal.primeSet ℤ) :=
  _root_.Ideal.isXTop_primeSet ℤ

/-- In `Ideal.primeSet ℤ`, the principal ideal `(2)` belongs to `Order.maxElems`. -/
theorem span_two_mem_maxElems_primeSet_int :
    _root_.Ideal.span {(2 : ℤ)} ∈ maxElems (_root_.Ideal.primeSet ℤ) := by
  have h2prime : (_root_.Ideal.span {(2 : ℤ)}).IsPrime :=
    (_root_.Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  refine ⟨h2prime, fun P hP h2P ↦ le_antisymm (fun x hxP ↦ ?_) h2P⟩
  have h2inP : (2 : ℤ) ∈ P := h2P (_root_.Ideal.subset_span (Set.mem_singleton 2))
  rcases Int.emod_two_eq_zero_or_one x with hmod | hmod
  · rw [_root_.Ideal.mem_span_singleton]
    exact Int.dvd_of_emod_eq_zero hmod
  · exfalso
    have h1in : (1 : ℤ) ∈ P := by
      have hsub := P.sub_mem hxP (P.mul_mem_right (x / 2) h2inP)
      have heq : x - 2 * (x / 2) = 1 := by omega
      rwa [heq] at hsub
    exact hP.one_notMem h1in

/-- In `Ideal.primeSet ℤ`, the zero ideal `⊥` belongs to `Order.minElems`. -/
theorem bot_mem_minElems_primeSet_int :
    (⊥ : _root_.Ideal ℤ) ∈ minElems (_root_.Ideal.primeSet ℤ) :=
  ⟨_root_.Ideal.isPrime_bot, fun _ _ hx ↦ bot_unique hx⟩

/-- Finite Boolean witness: on `Set (Fin 3)`, the set of coatoms `{{0}ᶜ, {1}ᶜ, {2}ᶜ}` satisfies
`Order.IsXTop`. -/
theorem isXTop_coatomSet_fin3 :
    IsXTop (Set (Fin 3)) {({0}ᶜ : Set (Fin 3)), {1}ᶜ, {2}ᶜ} where
  top_notMem h := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h0 | h1 | h2
    · exact absurd (show (0 : Fin 3) ∈ ({0}ᶜ : Set (Fin 3)) from h0 ▸ Set.mem_univ 0) (by simp)
    · exact absurd (show (1 : Fin 3) ∈ ({1}ᶜ : Set (Fin 3)) from h1 ▸ Set.mem_univ 1) (by simp)
    · exact absurd (show (2 : Fin 3) ∈ ({2}ᶜ : Set (Fin 3)) from h2 ▸ Set.mem_univ 2) (by simp)
  exists_variety_union a b := ⟨a ⊓ b, by
    ext x
    simp only [Set.mem_union, XTop.mem_variety_iff]
    have hxmem := x.mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxmem
    rcases hxmem with hx | hx | hx <;>
      · simp only [hx, Set.subset_compl_singleton_iff, Set.mem_inter_iff]
        tauto⟩

/-- The set of singletons `{{0}, {1}, {2}}` in `Set (Fin 3)` excludes `⊤ = Set.univ`. -/
theorem top_notMem_atomSet_fin3 :
    (⊤ : Set (Fin 3)) ∉ ({({0} : Set (Fin 3)), {1}, {2}} : Set (Set (Fin 3))) := by
  intro h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h0 | h1 | h2
  · exact absurd (show (1 : Fin 3) ∈ ({0} : Set (Fin 3)) from h0 ▸ Set.mem_univ 1) (by decide)
  · exact absurd (show (0 : Fin 3) ∈ ({1} : Set (Fin 3)) from h1 ▸ Set.mem_univ 0) (by decide)
  · exact absurd (show (0 : Fin 3) ∈ ({2} : Set (Fin 3)) from h2 ▸ Set.mem_univ 0) (by decide)

/-- Negative finite witness: on `Set (Fin 3)`, the set of atoms `{{0}, {1}, {2}}` (though
excluding `⊤`) is not `Order.IsXTop`. -/
theorem not_isXTop_atomSet_fin3 :
    ¬ IsXTop (Set (Fin 3)) {({0} : Set (Fin 3)), {1}, {2}} := by
  intro hinst
  let X : Set (Set (Fin 3)) := {({0} : Set (Fin 3)), {1}, {2}}
  let x₀ : XTop X := ⟨{0}, Set.mem_insert _ _⟩
  let x₁ : XTop X := ⟨{1}, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
  let x₂ : XTop X := ⟨{2}, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  obtain ⟨c, hc⟩ := hinst.exists_variety_union {0} {1}
  have hc0 : c ≤ {0} := by
    have hx₀ : x₀ ∈ XTop.variety X c := hc ▸ Or.inl (show x₀ ∈ XTop.variety X {0} from Subset.rfl)
    exact hx₀
  have hc1 : c ≤ {1} := by
    have hx₁ : x₁ ∈ XTop.variety X c := hc ▸ Or.inr (show x₁ ∈ XTop.variety X {1} from Subset.rfl)
    exact hx₁
  have hcempty : c = ∅ := by
    ext i
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hi
    have hi0 : i = 0 := hc0 hi
    have hi1 : i = 1 := hc1 hi
    exact absurd (hi0.symm.trans hi1) (by decide)
  have hx₂ : x₂ ∈ XTop.variety X c := hcempty ▸ Set.empty_subset {2}
  rw [← hc] at hx₂
  rcases hx₂ with h02 | h12
  · exact absurd (h02 (Set.mem_singleton (0 : Fin 3))) (by decide)
  · exact absurd (h12 (Set.mem_singleton (1 : Fin 3))) (by decide)

end Witnesses

end Order

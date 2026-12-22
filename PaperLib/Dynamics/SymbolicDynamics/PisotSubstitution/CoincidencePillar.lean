module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPair

import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.BalancedPairTermination
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum

/-!
# Hollander–Solomyak Coincidence Criterion and Barge–Diamond Binary Pisot Theorem

The balanced-pair algorithm and pure discrete spectrum are proved separately under the
irreducible Pisot hypothesis. The former uses bounded population displacements and common
descendants of overlapping tiles. The latter follows from the general Pisot theorem.
Both arguments use only standard Lean axioms.

1. **Hollander–Solomyak coincidence criterion**
   (`hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence`): an irreducible Pisot
   substitution `φ` admitting a fixed point `u` has pure discrete spectrum if and only if there
   exists a nonempty prefix on which the balanced-pair algorithm terminates with coincidence.
   In fact every nonempty prefix works.
2. **Barge–Diamond binary Pisot theorem** (`bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two`):
   every irreducible Pisot substitution on a two-letter finite discrete alphabet has pure discrete
   spectrum (`pisotSubstitutionConjectureFor_fin_two`), and hence terminates with coincidence on
   some nonempty prefix of any fixed point.
3. **Conditional, directional, and Fibonacci corollaries**: conditional termination under
   `PisotSubstitutionConjecture`, separated forward/converse directions of Hollander–Solomyak,
   and `hasPureDiscreteSpectrum_fibonacciSubstitution`.

## Main results

* `hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence`
* `bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two`
* `pisotSubstitutionConjectureFor_fin_two`
* `exists_terminatesWithCoincidence_of_isIrreduciblePisot_card_eq_two`
* `exists_terminatesWithCoincidence_of_pisotSubstitutionConjecture`
* `exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum`
* `hasPureDiscreteSpectrum_of_terminatesWithCoincidence`
* `hasPureDiscreteSpectrum_fibonacciSubstitution`

## References

* M. Hollander and B. Solomyak, *Two-symbol Pisot substitutions have pure discrete spectrum*,
  Ergodic Theory Dynam. Systems 23 (2003), no. 2, 533–540. DOI 10.1017/S0143385702001384.
* M. Barge and B. Diamond, *Coincidence for substitutions of Pisot type*,
  Bull. Soc. Math. France 130 (2002), no. 4, 619–626. DOI 10.24033/bsmf.2433.
* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot substitution
  conjecture*, in Mathematics of Aperiodic Order, Progr. Math. 309 (2015), 33–72, Thm. 5.3.
  DOI 10.1007/978-3-0348-0903-0_2.
* Chunqing Liu and Chuyu Liu, *Pure discrete spectrum for irreducible Pisot substitutions*
  (2026).
* Pavol Kebis, Florian Luca, Joel Ouaknine, Andrew Scoones, James Worrell, *Transcendence for
  Pisot Morphic Words over an Algebraic Base*, arXiv:2405.05279 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open _root_.SymbolicDynamics.Substitution

namespace PaperLib.SymbolicDynamics.Substitution

/-! ### 1. Coincidence criterion and binary spectrum -/

/-- **Hollander–Solomyak coincidence criterion**. An irreducible Pisot substitution `φ` on
a finite discrete alphabet with fixed point `u` has pure discrete spectrum if and only if the
balanced-pair algorithm terminates with coincidence for some nonempty prefix of `u`.
See Hollander–Solomyak (2003, DOI 10.1017/S0143385702001384) and Akiyama et al.
(2015, Thm. 5.3, DOI 10.1007/978-3-0348-0903-0_2). -/
theorem hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u) :
    HasPureDiscreteSpectrum φ ↔ ∃ x : List α, TerminatesWithCoincidence φ u x :=
  ⟨fun _ ↦ ⟨[u 0], terminatesWithCoincidence_of_isIrreduciblePisot hφ hu
    ⟨List.cons_ne_nil (u 0) [], by simp⟩⟩,
    fun _ ↦ hasPureDiscreteSpectrum_of_isIrreduciblePisot hφ⟩

/-- **Barge–Diamond binary Pisot substitution theorem**. Every irreducible Pisot substitution
on a two-letter finite discrete alphabet has pure discrete spectrum. See Barge–Diamond
(2002, DOI 10.24033/bsmf.2433) and Hollander–Solomyak (2003, DOI 10.1017/S0143385702001384). -/
theorem bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    (_hcard : Fintype.card α = 2) {φ : α → List α} (hφ : IsIrreduciblePisot φ) :
    HasPureDiscreteSpectrum φ :=
  hasPureDiscreteSpectrum_of_isIrreduciblePisot hφ

/-! ### 2. Consequences -/

/-- **Binary case of the Pisot Substitution Conjecture**: every irreducible Pisot substitution on
`Fin 2` has pure discrete spectrum. -/
theorem pisotSubstitutionConjectureFor_fin_two : PisotSubstitutionConjectureFor (Fin 2) :=
  fun _ hφ ↦ bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two (Fintype.card_fin 2) hφ

/-- **Forward Hollander–Solomyak direction**: if an irreducible Pisot substitution `φ` with fixed
point `u` has pure discrete spectrum, then the balanced-pair algorithm terminates with coincidence
on some nonempty prefix `x` of `u`. -/
theorem exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    (hpds : HasPureDiscreteSpectrum φ) :
    ∃ x : List α, IsNonemptyPrefix x u ∧ TerminatesWithCoincidence φ u x := by
  obtain ⟨x, hx⟩ :=
    (hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence hφ hu).mp hpds
  exact ⟨x, hx.left, hx⟩

/-- **Converse Hollander–Solomyak direction**: if an irreducible Pisot substitution `φ` with fixed
point `u` terminates with coincidence on some word `x`, then `φ` has pure discrete spectrum. -/
theorem hasPureDiscreteSpectrum_of_terminatesWithCoincidence
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u)
    {x : List α} (hx : TerminatesWithCoincidence φ u x) :
    HasPureDiscreteSpectrum φ :=
  (hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence hφ hu).mpr ⟨x, hx⟩

/-- **Barge–Diamond binary coincidence termination**: every irreducible Pisot substitution `φ` on a
two-letter finite discrete alphabet admitting a fixed point `u` terminates with coincidence on some
nonempty prefix `x` of `u`. -/
theorem exists_terminatesWithCoincidence_of_isIrreduciblePisot_card_eq_two
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    (hcard : Fintype.card α = 2) {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α}
    (hu : IsFixedPoint φ u) :
    ∃ x : List α, IsNonemptyPrefix x u ∧ TerminatesWithCoincidence φ u x :=
  exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum hφ hu
    (bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two hcard hφ)

/-- **Conditional general coincidence termination**: assuming `PisotSubstitutionConjecture`, every
irreducible Pisot substitution `φ` over any finite discrete alphabet `α` admitting a fixed point `u`
terminates with coincidence on some nonempty prefix `x` of `u`. -/
theorem exists_terminatesWithCoincidence_of_pisotSubstitutionConjecture
    (hconj : PisotSubstitutionConjecture)
    {α : Type*} [Fintype α] [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α]
    {φ : α → List α} (hφ : IsIrreduciblePisot φ) {u : ℕ → α} (hu : IsFixedPoint φ u) :
    ∃ x : List α, IsNonemptyPrefix x u ∧ TerminatesWithCoincidence φ u x :=
  exists_terminatesWithCoincidence_of_hasPureDiscreteSpectrum hφ hu
    (pisotSubstitutionConjecture_iff_forall_fintype.mp hconj α φ hφ)

/-- **Non-vacuity witness for both theorems**: the binary Fibonacci substitution
`fibonacciSubstitution` has pure discrete spectrum, verifying via Hollander–Solomyak and
`terminatesWithCoincidence_fibonacciSubstitution` that the hypotheses of both theorems are jointly
satisfied on a concrete intended-domain substitution. -/
theorem hasPureDiscreteSpectrum_fibonacciSubstitution :
    HasPureDiscreteSpectrum fibonacciSubstitution :=
  pisotSubstitutionConjectureFor_fin_two fibonacciSubstitution
    isIrreduciblePisot_fibonacciSubstitution

end PaperLib.SymbolicDynamics.Substitution

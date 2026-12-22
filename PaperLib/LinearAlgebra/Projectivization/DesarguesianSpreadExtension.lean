module

public import PaperLib.LinearAlgebra.Projectivization.PlanarConic
public import PaperLib.LinearAlgebra.Projectivization.PseudoArc
public import PaperLib.LinearAlgebra.Projectivization.Spread

import PaperLib.LinearAlgebra.Projectivization.EvenOvalSpread
import PaperLib.LinearAlgebra.Projectivization.LineSpreadBound
import PaperLib.LinearAlgebra.Projectivization.LineSpreadCounterexample
import PaperLib.LinearAlgebra.Projectivization.OddConicArc
import PaperLib.LinearAlgebra.Projectivization.OddPseudoSpread
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Desarguesian Spread Extension Theorems for Projective Pseudo-Arcs

This module provides shared containment and planar-arc threshold predicates together with three
spread-extension theorems characterizing when a projective pseudo-arc or pseudo-oval whose
projections lie in Desarguesian spreads is itself contained in a Desarguesian spread, proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Odd characteristic (`PaperLib.Projectivization.penttila_van_de_voorde_pseudoArc_spread`)**:
   T. Penttila and G. Van de Voorde, *Extending pseudo-arcs in odd characteristic*,
   Finite Fields Appl. 22 (2013), 101–113, Theorem 3.1 (cf. Theorem 1.2).
2. **Even characteristic
   (`PaperLib.Projectivization.rottey_van_de_voorde_thas_pseudoOval_spread`)**:
   S. Rottey and G. Van de Voorde, *Pseudo-ovals in even characteristic and ovoidal Laguerre
   planes*, J. Combin. Theory Ser. A 129 (2015), 105–121; J. A. Thas, *Regular
   pseudo-hyperovals and regular pseudo-ovals in even characteristic*, Innov. Incidence Geom.
   17(2) (2019), 77–84, Theorem 3.1.
3. **Pseudo-arcs of lines (`PaperLib.Projectivization.ball_gamboa_lavrauw_pseudoArc_line_spread`,
   `PaperLib.Projectivization.ball_gamboa_lavrauw_pseudoArc_line_spread_of_odd`)**:
   proved via `PaperLib.LinearAlgebra.Projectivization.LineSpreadBound`, establishing the sharp
   threshold `Nat.card F + k < Fintype.card ι` for general finite fields `F` (and
   `Nat.card F + k ≤ Fintype.card ι` when `Nat.card F` is odd), together with an explicit
   sharpness counterexample at `|F| = 4`, `|E| = 16`, `k = 3`, `|ι| = 7 = |F| + k`
   (`PaperLib.Projectivization.exists_counterexample_ball_gamboa_lavrauw_card_four`).

## Main definitions

* `PaperLib.Projectivization.SubsetDesarguesianSpread`
* `PaperLib.Projectivization.ExceedsNonConicPlanarArcCard`

## Main results

* `PaperLib.Projectivization.penttila_van_de_voorde_pseudoArc_spread`
* `PaperLib.Projectivization.rottey_van_de_voorde_thas_pseudoOval_spread`
* `PaperLib.Projectivization.ball_gamboa_lavrauw_pseudoArc_line_spread`
* `PaperLib.Projectivization.ball_gamboa_lavrauw_pseudoArc_line_spread_of_odd`
* `PaperLib.Projectivization.exists_counterexample_ball_gamboa_lavrauw_card_four`
* `PaperLib.Projectivization.exists_isDesarguesianSpread_of_finrank_eq_one_base`
* `PaperLib.Projectivization.ball_gamboa_lavrauw_k_eq_two`
* `PaperLib.Projectivization.not_exists_isDesarguesianSpread_of_not_disjoint`

## References

* T. Penttila and G. Van de Voorde, *Extending pseudo-arcs in odd characteristic*,
  Finite Fields Appl. **22** (2013), 101–113.
* S. Rottey and G. Van de Voorde, *Pseudo-ovals in even characteristic and ovoidal Laguerre
  planes*, J. Combin. Theory Ser. A **129** (2015), 105–121.
* J. A. Thas, *Regular pseudo-hyperovals and regular pseudo-ovals in even characteristic*,
  Innov. Incidence Geom. **17**(2) (2019), 77–84.
* S. Ball, G. Gamboa, and M. Lavrauw, *On additive MDS codes over small fields*,
  Adv. Math. Commun. **17**(4) (2023), 828–844.
-/

public section

open Projectivization

namespace PaperLib

namespace Projectivization

/-! ### 1. Shared Containment and Planar-Arc Threshold Predicates -/

section SharedPredicates

/-- A subspace family `π : ι → Submodule F V` is *contained in a Desarguesian spread* modeled on
`Fin k → E` if there exists a Desarguesian spread `S` modeled on `Fin k → E` containing every
member `π j`. -/
def SubsetDesarguesianSpread {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (E : Type*) [Field E] [Algebra F E] (k : ℕ) (π : ι → Submodule F V) : Prop :=
  ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S

/-- Definitional unfolding of `PaperLib.Projectivization.SubsetDesarguesianSpread`. -/
theorem subsetDesarguesianSpread_def {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    (E : Type*) [Field E] [Algebra F E] (k : ℕ) (π : ι → Submodule F V) :
    SubsetDesarguesianSpread E k π =
      (∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S) := by
  unfold SubsetDesarguesianSpread
  rfl

/-- Explicit characterization of `PaperLib.Projectivization.SubsetDesarguesianSpread`. -/
@[grind =]
theorem subsetDesarguesianSpread_iff {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    {E : Type*} [Field E] [Algebra F E] {k : ℕ} {π : ι → Submodule F V} :
    SubsetDesarguesianSpread E k π ↔
      ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S := by
  rw [subsetDesarguesianSpread_def]

/-- A natural number `n` strictly exceeds the cardinality of every planar arc in
`Projectivization E (Fin 3 → E)` not contained in any nondegenerate projective conic. -/
def ExceedsNonConicPlanarArcCard (E : Type*) [Field E] (n : ℕ) : Prop :=
  ∀ A : Set (Projectivization E (Fin 3 → E)), IsPlanarArc A →
    (∀ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate → ¬ A ⊆ projectiveQuadric Q) →
    A.ncard < n

/-- Definitional unfolding of `PaperLib.Projectivization.ExceedsNonConicPlanarArcCard`. -/
theorem exceedsNonConicPlanarArcCard_def (E : Type*) [Field E] (n : ℕ) :
    ExceedsNonConicPlanarArcCard E n =
      (∀ A : Set (Projectivization E (Fin 3 → E)), IsPlanarArc A →
        (∀ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate → ¬ A ⊆ projectiveQuadric Q) →
        A.ncard < n) := by
  unfold ExceedsNonConicPlanarArcCard
  rfl

/-- Explicit characterization of `PaperLib.Projectivization.ExceedsNonConicPlanarArcCard`. -/
@[grind =]
theorem exceedsNonConicPlanarArcCard_iff {E : Type*} [Field E] {n : ℕ} :
    ExceedsNonConicPlanarArcCard E n ↔
      ∀ A : Set (Projectivization E (Fin 3 → E)), IsPlanarArc A →
        (∀ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate → ¬ A ⊆ projectiveQuadric Q) →
        A.ncard < n := by
  rw [exceedsNonConicPlanarArcCard_def]

/-- Positive witness for `ExceedsNonConicPlanarArcCard`: over `ZMod 2`, every planar arc in
`Projectivization (ZMod 2) (Fin 3 → ZMod 2)` has cardinality at most `4 < 5`. -/
theorem exceedsNonConicPlanarArcCard_zmod_two_five :
    ExceedsNonConicPlanarArcCard (ZMod 2) 5 := by
  rw [exceedsNonConicPlanarArcCard_iff]
  intro A hA _
  have hfin : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
  have hle := hA.ncard_le_card_add_two hfin
  have hcard : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  omega

/-- Negative witness for `ExceedsNonConicPlanarArcCard`: over `ZMod 2`, a `4`-point hyperoval is a
planar arc not contained in any nondegenerate conic (which has `3` points), so `4` does not strictly
exceed all non-conic planar arc cardinalities. -/
theorem not_exceedsNonConicPlanarArcCard_zmod_two_four :
    ¬ ExceedsNonConicPlanarArcCard (ZMod 2) 4 := by
  rw [exceedsNonConicPlanarArcCard_iff]
  intro h
  obtain ⟨H, hH, hHcard, _⟩ := exists_hyperoval_fin_three_zmod_two
  have hnot : ∀ Q : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2), Q.Nondegenerate →
      ¬ H ⊆ projectiveQuadric Q := by
    intro Q hQ hsub
    have hfin : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
    have hQcard : (projectiveQuadric Q).ncard = 3 := by
      rw [ncard_projectiveQuadric_of_nondegenerate_finrank_three hfin hQ, Nat.card_zmod]
    have hle : H.ncard ≤ (projectiveQuadric Q).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hlt := h H hH hnot
  omega

end SharedPredicates

/-! ### 2. Odd Characteristic Pseudo-Arc Extension and Degree-One Base Case -/

section DegreeOneBaseCase

/-- Unconditional degree-one base case of Desarguesian spread containment for pseudo-arcs: when
`Module.finrank F E = 1` and `1 ≤ k`, every pseudo-arc of parameter `k` in `V` is contained in a
Desarguesian spread modeled on `Fin k → E`. -/
theorem exists_isDesarguesianSpread_of_finrank_eq_one_base
    {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V]
    {k : ℕ} (hk : 1 ≤ k) (hE : Module.finrank F E = 1)
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc (Module.finrank F E) k π) :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S := by
  obtain ⟨hV, hdim, _, _⟩ := isPseudoArc_iff.mp hπ
  rw [hE, mul_one] at hV
  rw [hE] at hdim
  have : FiniteDimensional F V := Module.finite_of_finrank_pos (by omega)
  exact exists_isDesarguesianSpread_of_finrank_eq_one hE hV hdim

end DegreeOneBaseCase

section PenttilaVanDeVoorde

/-- **Penttila–Van de Voorde odd-characteristic pseudo-arc spread extension** (proved strictly
under standard Lean axioms):
Let `F` be a finite field of odd order, `E / F` a finite field extension, and `π` a pseudo-arc of
`(Module.finrank F E - 1)`-spaces of parameter `3` in `V` whose cardinality strictly exceeds that
of every planar arc in `ℙ E (Fin 3 → E)` not contained in a nondegenerate conic. If the projection
of `π` from at least one element `π i` is contained in a Desarguesian spread modeled on
`Fin 2 → E`, then `π` itself is contained in a Desarguesian spread modeled on `Fin 3 → E`.

Citation: T. Penttila and G. Van de Voorde, *Extending pseudo-arcs in odd characteristic*,
Finite Fields Appl. 22 (2013), 101–113, Theorem 3.1 (cf. Theorem 1.2). -/
theorem penttila_van_de_voorde_pseudoArc_spread
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (hodd : Odd (Nat.card F))
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc (Module.finrank F E) 3 π)
    (hsize : ExceedsNonConicPlanarArcCard E (Fintype.card ι))
    (hproj : ∃ i : ι, SubsetDesarguesianSpread E 2 (projSystemProj π i)) :
    SubsetDesarguesianSpread E 3 π := by
  rw [subsetDesarguesianSpread_iff]
  have hh_pos : 0 < Module.finrank F E := Module.finrank_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hh_pos) with h1 | hh2
  · exact exists_isDesarguesianSpread_of_finrank_eq_one_base (by decide) h1.symm hπ
  · have : Module.Finite F E := Module.Finite.of_finite
    have hq3 : 3 ≤ Nat.card F := by
      have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
      have hmod : Nat.card F % 2 = 1 := Nat.odd_iff.mp hodd
      omega
    have hcardE : Nat.card E = Nat.card F ^ Module.finrank F E := Module.natCard_eq_pow_finrank
    have hoddE : Odd (Nat.card E) := hcardE ▸ hodd.pow
    have h9E : 9 ≤ Nat.card E := by
      rw [hcardE]
      calc
        9 = 3 ^ 2 := by norm_num
        _ ≤ Nat.card F ^ 2 := Nat.pow_le_pow_left hq3 2
        _ ≤ Nat.card F ^ Module.finrank F E := Nat.pow_le_pow_right (by omega) hh2
    obtain ⟨A₀, hA₀_arc, hA₀_card, hA₀_not⟩ :=
      PaperLib.Projectivization.exists_nonconic_planarArc_six_of_odd hoddE h9E
    have hlt6 : 6 < Fintype.card ι := by
      have hlt := (exceedsNonConicPlanarArcCard_iff.mp hsize) A₀ hA₀_arc hA₀_not
      omega
    have hconic : ∀ A : Set (Projectivization E (Fin 3 → E)), IsPlanarArc A →
        A.ncard = Fintype.card ι →
        ∃ Q : QuadraticForm E (Fin 3 → E), Q.Nondegenerate ∧ A ⊆ projectiveQuadric Q := by
      intro A hA hAc
      by_contra! hnot
      have hlt := (exceedsNonConicPlanarArcCard_iff.mp hsize) A hA hnot
      omega
    exact PaperLib.Projectivization.exists_isDesarguesianSpread_of_odd_pseudoArc_proj
      hodd hh2 (by omega) hπ hconic
      (hproj.elim fun i hi ↦ ⟨i, subsetDesarguesianSpread_iff.mp hi⟩)

end PenttilaVanDeVoorde

/-! ### 3. Even Characteristic Pseudo-Oval Extension and Positive Witness -/

section BallGamboaLavrauwBaseCase

/-- Unconditional `k = 2` base case of the Ball–Gamboa–Lavrauw spread-extension statement:
instantiating the projection hypothesis at `A = ∅` (where `⨆ i ∈ ∅, π i = ⊥`) and transporting
along `V ⧸ ⊥ ≃ₗ[F] V` yields a Desarguesian spread modeled on `Fin 2 → E` containing `π`. -/
theorem ball_gamboa_lavrauw_k_eq_two
    {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V]
    {π : ι → Submodule F V}
    (S₀ : Finset ι)
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = 2 - 2 →
      ∃ S' : Set (Submodule F (V ⧸ (⨆ i ∈ (A : Set ι), π i))),
        IsDesarguesianSpread E 2 S' ∧ Set.range (projSystemProjSet π (A : Set ι)) ⊆ S') :
    ∃ S : Set (Submodule F V), IsDesarguesianSpread E 2 S ∧ Set.range π ⊆ S := by
  obtain ⟨S', hS', hrange⟩ := hproj ∅ (Finset.empty_subset S₀) (by simp)
  obtain ⟨e', rfl⟩ := (isDesarguesianSpread_iff E).mp hS'
  have hbot : (⨆ i ∈ ((∅ : Finset ι) : Set ι), π i) = ⊥ := by simp
  let eQ : (V ⧸ (⨆ i ∈ ((∅ : Finset ι) : Set ι), π i)) ≃ₗ[F] V :=
    Submodule.quotEquivOfEqBot _ hbot
  let e : (Fin 2 → E) ≃ₗ[F] V := e'.trans eQ
  refine ⟨(Submodule.map e.toLinearMap) '' stdDesarguesianSpread F E 2,
    (isDesarguesianSpread_iff E).mpr ⟨e, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  have hmem : projSystemProjSet π ((∅ : Finset ι) : Set ι) ⟨j, by simp⟩ ∈
      (Submodule.map e'.toLinearMap) '' stdDesarguesianSpread F E 2 :=
    hrange ⟨⟨j, by simp⟩, rfl⟩
  obtain ⟨U, hU, hUe⟩ := hmem
  refine ⟨U, hU, ?_⟩
  have hcomp : U.map e.toLinearMap = (U.map e'.toLinearMap).map eQ.toLinearMap := by
    rw [← Submodule.map_comp]
    rfl
  rw [hcomp, hUe, projSystemProjSet_apply, ← Submodule.map_comp]
  have hid : eQ.toLinearMap.comp (⨆ i ∈ ((∅ : Finset ι) : Set ι), π i).mkQ = LinearMap.id := by
    ext v
    change eQ ((⨆ i ∈ ((∅ : Finset ι) : Set ι), π i).mkQ v) = v
    exact Submodule.quotEquivOfEqBot_apply_mk _ hbot v
  rw [hid, Submodule.map_id]

end BallGamboaLavrauwBaseCase

section BallGamboaLavrauw

/-- **Ball–Gamboa–Lavrauw pseudo-arc of lines spread extension** (proved strictly under standard
Lean axioms):
Let `F` be a finite field, `E / F` a quadratic field extension (`Module.finrank F E = 2`), `k ≥ 2`,
and `π` a pseudo-arc of lines of parameter `k` in `V` of size strictly greater than
`Nat.card F + k`. If there exists a `(k + 1)`-element subset `S₀` of indices such that the
projection of `π` from every `(k - 2)`-element subset of `S₀` is contained in a Desarguesian
spread modeled on `Fin 2 → E`, then `π` itself is contained in a Desarguesian spread modeled on
`Fin k → E`.

The strict inequality `Nat.card F + k < Fintype.card ι` is sharp in even characteristic (see
`PaperLib.Projectivization.exists_counterexample_ball_gamboa_lavrauw_card_four` at `|F| = 4`,
`k = 3`, `|ι| = 7`); for odd `Nat.card F`, the weaker bound `Nat.card F + k ≤ Fintype.card ι`
suffices (see `PaperLib.Projectivization.ball_gamboa_lavrauw_pseudoArc_line_spread_of_odd`). -/
theorem ball_gamboa_lavrauw_pseudoArc_line_spread
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    {k : ℕ} (hh : Module.finrank F E = 2) (hk : 2 ≤ k)
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc 2 k π)
    (hsize : Nat.card F + k < Fintype.card ι)
    (S₀ : Finset ι) (hS₀ : S₀.card = k + 1)
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      SubsetDesarguesianSpread E 2 (projSystemProjSet π (A : Set ι))) :
    SubsetDesarguesianSpread E k π := by
  rw [subsetDesarguesianSpread_iff]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact ball_gamboa_lavrauw_k_eq_two S₀
      (fun A hAS₀ hAc ↦ subsetDesarguesianSpread_iff.mp (hproj A hAS₀ hAc))
  · by_contra hnot
    have hbound := card_le_of_not_subsetDesarguesianSpread_line_pseudoArc hh hk3 hπ S₀ hS₀
      (fun A hAS₀ hAc ↦ subsetDesarguesianSpread_iff.mp (hproj A hAS₀ hAc)) hnot
    omega

/-- **Odd-order refinement of the Ball–Gamboa–Lavrauw spread-extension theorem** (proved strictly
under standard Lean axioms): when `Nat.card F` is odd, `Nat.card F + k ≤ Fintype.card ι`
already forces `π` to lie in a Desarguesian spread modeled on `Fin k → E`. -/
theorem ball_gamboa_lavrauw_pseudoArc_line_spread_of_odd
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (hodd : Odd (Nat.card F))
    {k : ℕ} (hh : Module.finrank F E = 2) (hk : 2 ≤ k)
    {π : ι → Submodule F V}
    (hπ : IsPseudoArc 2 k π)
    (hsize : Nat.card F + k ≤ Fintype.card ι)
    (S₀ : Finset ι) (hS₀ : S₀.card = k + 1)
    (hproj : ∀ A : Finset ι, A ⊆ S₀ → A.card = k - 2 →
      SubsetDesarguesianSpread E 2 (projSystemProjSet π (A : Set ι))) :
    SubsetDesarguesianSpread E k π := by
  rw [subsetDesarguesianSpread_iff]
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact ball_gamboa_lavrauw_k_eq_two S₀
      (fun A hAS₀ hAc ↦ subsetDesarguesianSpread_iff.mp (hproj A hAS₀ hAc))
  · by_contra hnot
    have hbound := card_le_of_not_subsetDesarguesianSpread_line_pseudoArc hh hk3 hπ S₀ hS₀
      (fun A hAS₀ hAc ↦ subsetDesarguesianSpread_iff.mp (hproj A hAS₀ hAc)) hnot
    have hodd_le := hbound.2 hodd
    omega

end BallGamboaLavrauw

section RotteyVanDeVoordeThas

/-- **Rottey–Van de Voorde–Thas even-characteristic pseudo-oval spread extension** (proved strictly
under standard Lean axioms):
Let `F` be a finite field of even order `Nat.card F > 2`, `E / F` a finite field extension of
prime degree `Module.finrank F E`, and `π` a pseudo-oval of `(Module.finrank F E - 1)`-spaces
in `V`. If the projection of `π` from every element `π i` is contained in a Desarguesian spread
modeled on `Fin 2 → E`, then `π` itself is contained in a Desarguesian spread modeled on
`Fin 3 → E`.

Citation: S. Rottey and G. Van de Voorde, *Pseudo-ovals in even characteristic and ovoidal
Laguerre planes*, J. Combin. Theory Ser. A 129 (2015), 105–121; J. A. Thas, *Regular
pseudo-hyperovals and regular pseudo-ovals in even characteristic*, Innov. Incidence Geom.
17(2) (2019), 77–84, Theorem 3.1. -/
theorem rottey_van_de_voorde_thas_pseudoOval_spread
    {F E V ι : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Fintype ι]
    (heven : Even (Nat.card F)) (hq : 2 < Nat.card F)
    (hprime : Nat.Prime (Module.finrank F E))
    {π : ι → Submodule F V}
    (hπ : IsPseudoOval (Module.finrank F E) π)
    (hproj : ∀ i : ι, SubsetDesarguesianSpread E 2 (projSystemProj π i)) :
    SubsetDesarguesianSpread E 3 π := by
  classical
  have h2le : 2 ≤ Module.finrank F E := hprime.two_le
  rcases eq_or_lt_of_le h2le with hh2 | hh3
  · have hq4 : 4 ≤ Nat.card F := by
      rcases heven with ⟨m, hm⟩
      omega
    obtain ⟨harc, hcard⟩ := (isPseudoOval_iff (F := F) (V := V)).mp hπ
    have harc2 : IsPseudoArc 2 3 π := hh2 ▸ harc
    have hcard2 : Fintype.card ι = Nat.card F ^ 2 + 1 := by rw [hh2]; exact hcard
    have hsize : Nat.card F + 3 < Fintype.card ι := by
      rw [hcard2]
      nlinarith
    have h4le : 4 ≤ Fintype.card ι := by omega
    obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) h4le
    refine ball_gamboa_lavrauw_pseudoArc_line_spread hh2.symm (by decide) harc2 hsize S₀ hS₀ ?_
    intro A _hAS₀ hAc
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hAc
    have hsup : (⨆ j ∈ (({i} : Finset ι) : Set ι), π j) = π i := by simp
    let eQ : (V ⧸ (⨆ j ∈ (({i} : Finset ι) : Set ι), π j)) ≃ₗ[F] (V ⧸ π i) :=
      Submodule.quotEquivOfEq _ _ hsup
    obtain ⟨S', hS', hrange⟩ := subsetDesarguesianSpread_iff.mp (hproj i)
    rw [subsetDesarguesianSpread_iff]
    refine ⟨(Submodule.map eQ.symm.toLinearMap) '' S', ?_, ?_⟩
    · obtain ⟨e, rfl⟩ := (isDesarguesianSpread_iff E).mp hS'
      refine (isDesarguesianSpread_iff E).mpr ⟨e.trans eQ.symm, ?_⟩
      have hcomp (U : Submodule F (Fin 2 → E)) :
          U.map (e.trans eQ.symm).toLinearMap = (U.map e.toLinearMap).map eQ.symm.toLinearMap := by
        rw [← Submodule.map_comp]
        rfl
      ext M
      simp only [Set.mem_image]
      constructor
      · rintro ⟨N, ⟨U, hU, rfl⟩, rfl⟩
        exact ⟨U, hU, hcomp U⟩
      · rintro ⟨U, hU, rfl⟩
        exact ⟨U.map e.toLinearMap, ⟨U, hU, rfl⟩, (hcomp U).symm⟩
    · rintro _ ⟨j, rfl⟩
      have hj_ne : j.val ≠ i := by
        simpa [Finset.coe_singleton, Set.mem_singleton_iff] using j.property
      have hmem : projSystemProj π i ⟨j.val, hj_ne⟩ ∈ S' := hrange ⟨⟨j.val, hj_ne⟩, rfl⟩
      have hmk_comp : eQ.symm.toLinearMap.comp (π i).mkQ =
          (⨆ l ∈ (({i} : Finset ι) : Set ι), π l).mkQ := by
        ext v
        exact (Submodule.quotEquivOfEq _ _ hsup).symm_apply_eq.mpr
          (Submodule.quotEquivOfEq_mk _ _ hsup v).symm
      refine ⟨projSystemProj π i ⟨j.val, hj_ne⟩, hmem, ?_⟩
      rw [projSystemProj_apply, projSystemProjSet_apply, ← Submodule.map_comp, hmk_comp]
  · rw [subsetDesarguesianSpread_iff]
    exact PaperLib.Projectivization.exists_isDesarguesianSpread_of_even_pseudoOval_proj
      heven hq hprime hh3 hπ fun i ↦ subsetDesarguesianSpread_iff.mp (hproj i)

end RotteyVanDeVoordeThas

section PositivePseudoOvalWitness

/-- Concrete positive witness: in `(ZMod 2)^3`, there exists a `3`-element pseudo-oval contained
in a Desarguesian spread modeled on `Fin 3 → ZMod 2`. -/
theorem exists_isPseudoOval_subset_isDesarguesianSpread_zmod_two :
    ∃ (π : Fin 3 → Submodule (ZMod 2) (Fin 3 → ZMod 2))
      (S : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))),
      IsPseudoOval 1 π ∧ IsDesarguesianSpread (ZMod 2) 3 S ∧ Set.range π ⊆ S := by
  obtain ⟨π, hπ⟩ := exists_isPseudoOval_fin_three_zmod_two
  have hE : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  have harc : IsPseudoArc (Module.finrank (ZMod 2) (ZMod 2)) 3 π := by
    rw [hE]
    exact (isPseudoOval_iff.mp hπ).1
  obtain ⟨S, hS, hsub⟩ := exists_isDesarguesianSpread_of_finrank_eq_one_base (by decide) hE harc
  exact ⟨π, S, hπ, hS, hsub⟩

/-- Concrete positive witness phrased directly with `SubsetDesarguesianSpread`: in `(ZMod 2)^3`,
there exists a `3`-element pseudo-oval satisfying `SubsetDesarguesianSpread (ZMod 2) 3 π`. -/
theorem exists_isPseudoOval_subsetDesarguesianSpread_zmod_two :
    ∃ π : Fin 3 → Submodule (ZMod 2) (Fin 3 → ZMod 2),
      IsPseudoOval 1 π ∧ SubsetDesarguesianSpread (ZMod 2) 3 π := by
  obtain ⟨π, S, hπ, hS, hsub⟩ := exists_isPseudoOval_subset_isDesarguesianSpread_zmod_two
  exact ⟨π, hπ, subsetDesarguesianSpread_iff.mpr ⟨S, hS, hsub⟩⟩

end PositivePseudoOvalWitness

/-! ### 4. Sharpness Obstructions and Explicit `GF(4)` Counterexample at `|ι| = |F| + k` -/

section CounterexampleGF4

/-- **Sharpness counterexample at `|F| = 4`, `|E| = 16`, `k = 3`, `|ι| = 7 = |F| + k`** (proved
strictly under standard Lean axioms):
over `GF(4)` with quadratic extension `GF(16)`, there exists a `7`-element pseudo-arc of lines
`π` in `GF(4)^6` and a `4`-element subset `S₀` such that the projection of `π` from every
`1`-element subset of `S₀` is contained in a Desarguesian spread modeled on `Fin 2 → GF(16)`,
yet `π` itself is not contained in any Desarguesian spread modeled on `Fin 3 → GF(16)`.

This proves that the strict threshold `Nat.card F + k < Fintype.card ι` in
`PaperLib.Projectivization.ball_gamboa_lavrauw_pseudoArc_line_spread` cannot be relaxed to
`Nat.card F + k ≤ Fintype.card ι` in even characteristic. -/
theorem exists_counterexample_ball_gamboa_lavrauw_card_four :
    ∃ (F E : Type) (_ : Field F) (_ : Finite F) (_ : Field E) (_ : Finite E) (_ : Algebra F E)
      (π : Fin 7 → Submodule F (Fin 3 → Fin 2 → F)) (S₀ : Finset (Fin 7)),
      Nat.card F = 4 ∧
      Module.finrank F E = 2 ∧
      IsPseudoArc 2 3 π ∧
      Fintype.card (Fin 7) = Nat.card F + 3 ∧
      S₀.card = 3 + 1 ∧
      (∀ A : Finset (Fin 7), A ⊆ S₀ → A.card = 3 - 2 →
        SubsetDesarguesianSpread E 2 (projSystemProjSet π (A : Set (Fin 7)))) ∧
      ¬ SubsetDesarguesianSpread E 3 π := by
  obtain ⟨F, E, hFf, hFfin, hEf, hEfin, hAlg, π, S₀, hq, hE, hπ, hcard, hS₀, hproj, hnot⟩ :=
    exists_counterexample_line_pseudoArc_card_four
  exact ⟨F, E, hFf, hFfin, hEf, hEfin, hAlg, π, S₀, hq, hE, hπ, hcard, hS₀,
    fun A hAS₀ hAc ↦ subsetDesarguesianSpread_iff.mpr (hproj A hAS₀ hAc),
    fun hS ↦ hnot (subsetDesarguesianSpread_iff.mp hS)⟩

end CounterexampleGF4

section SharpnessObstructions

/-- Sharpness obstruction: any subspace family containing two distinct non-disjoint members cannot
be contained in any Desarguesian spread. -/
theorem not_exists_isDesarguesianSpread_of_not_disjoint
    {F E V ι : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V]
    {k : ℕ} {π : ι → Submodule F V} {i j : ι}
    (hne : π i ≠ π j) (hnd : ¬ Disjoint (π i) (π j)) :
    ¬ ∃ S : Set (Submodule F V), IsDesarguesianSpread E k S ∧ Set.range π ⊆ S := by
  rintro ⟨S, hS, hsub⟩
  have hpair : S.Pairwise Disjoint := (isPartialSpread_iff.mp (isSpread_iff.mp hS.isSpread).1).2
  exact hnd (hpair (hsub ⟨i, rfl⟩) (hsub ⟨j, rfl⟩) hne)

private theorem finrank_span_pair_zmod_two {u v : Fin 4 → ZMod 2}
    (hli : LinearIndependent (ZMod 2) ![u, v]) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set (Fin 4 → ZMod 2))) = 2 := by
  have hrange : Set.range (![u, v] : Fin 2 → Fin 4 → ZMod 2) = {u, v} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Concrete negative sharpness witness: in `(ZMod 2)^4`, there exist two distinct `2`-dimensional
subspaces sharing a nonzero vector, so the family is injective of constant dimension `2` yet cannot
be contained in any Desarguesian spread over any field extension `E` of `ZMod 2`. -/
theorem exists_not_subset_isDesarguesianSpread_fin_four_zmod_two
    (E : Type*) [Field E] [Algebra (ZMod 2) E] (k : ℕ) :
    ∃ π : Fin 2 → Submodule (ZMod 2) (Fin 4 → ZMod 2),
      (∀ j, Module.finrank (ZMod 2) (π j) = 2) ∧ Function.Injective π ∧
        ¬ ∃ S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
          IsDesarguesianSpread E k S ∧ Set.range π ⊆ S := by
  let e₀ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
  let e₁ : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
  let e₂ : Fin 4 → ZMod 2 := ![0, 0, 1, 0]
  let π : Fin 2 → Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
    ![Submodule.span (ZMod 2) {e₀, e₁}, Submodule.span (ZMod 2) {e₀, e₂}]
  have hli0 : LinearIndependent (ZMod 2) ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp [Fin.sum_univ_two, e₀, e₁] at h0 h1
    fin_cases i <;> assumption
  have hli1 : LinearIndependent (ZMod 2) ![e₀, e₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congr_fun hc 0
    have h2 := congr_fun hc 2
    simp [Fin.sum_univ_two, e₀, e₂] at h0 h2
    fin_cases i <;> assumption
  have hne : π 0 ≠ π 1 := by
    intro heq
    let H : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
      { carrier := {x | x 1 = 0}
        add_mem' := fun {a b} ha hb ↦ by change a 1 + b 1 = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha ↦ by change c * a 1 = 0; rw [ha, mul_zero] }
    have hle : π 1 ≤ H := Submodule.span_le.mpr (by
      rintro x (rfl | rfl) <;> rfl)
    have hmem : e₁ ∈ π 1 := heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    exact one_ne_zero (hle hmem)
  have hnd : ¬ Disjoint (π 0) (π 1) := by
    intro hd
    have hzero : e₀ = 0 := Submodule.disjoint_def.mp hd e₀
      (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (Set.mem_insert _ _))
    exact one_ne_zero (congr_fun hzero 0)
  refine ⟨π, fun j ↦ ?_, fun i j hij ↦ ?_,
    not_exists_isDesarguesianSpread_of_not_disjoint hne hnd⟩
  · fin_cases j
    · exact finrank_span_pair_zmod_two hli0
    · exact finrank_span_pair_zmod_two hli1
  · fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne hij)
    · exact False.elim (hne hij.symm)
    · rfl

/-- Concrete negative sharpness witness phrased directly with `SubsetDesarguesianSpread`: in
`(ZMod 2)^4`, there exists an injective pair of `2`-dimensional subspaces failing
`SubsetDesarguesianSpread E k π`. -/
theorem exists_not_subsetDesarguesianSpread_fin_four_zmod_two
    (E : Type*) [Field E] [Algebra (ZMod 2) E] (k : ℕ) :
    ∃ π : Fin 2 → Submodule (ZMod 2) (Fin 4 → ZMod 2),
      (∀ j, Module.finrank (ZMod 2) (π j) = 2) ∧ Function.Injective π ∧
        ¬ SubsetDesarguesianSpread E k π := by
  obtain ⟨π, hdim, hinj, hnot⟩ := exists_not_subset_isDesarguesianSpread_fin_four_zmod_two E k
  exact ⟨π, hdim, hinj, fun hsub ↦ hnot (subsetDesarguesianSpread_iff.mp hsub)⟩

end SharpnessObstructions

end Projectivization

end PaperLib

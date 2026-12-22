module

public import PaperLib.Computability.ComputableAnalysis.WordMachine
public import PaperLib.Computability.TuringDegree.Enumeration.Operator

import TauCeti.Computability.Primrec.Bitwise
import TauCeti.Computability.Primrec.FiniteSet
import TauCeti.Computability.Primrec.List

/-!
# Total, Cototal, Introenumerable Sets, and Hyper-Enumeration Reducibility

Canonical computability definitions and foundational theory for total sets, cototal sets and
enumeration degrees, uniformly introenumerable and introenumerable sets and enumeration degrees,
Sanchis's hyper-enumeration operators and hyper-enumeration reducibility $\le_{\mathrm{he}}$,
hyper-cototal sets and enumeration degrees, and non-degenerate computably enumerable witnesses on
`Set ℕ` and `PaperLib.Enumeration`:

- Friedberg--Rogers total sets `PaperLib.Computability.IsTotalSet`, cototal sets
  `PaperLib.Computability.IsCototal`, and cototal enumeration degrees
  `PaperLib.Computability.HasCototalEDegree`
  (Andrews--Ganchev--Kuyper--Lempp--Miller--Soskova--Soskova 2019).
- Jockusch uniformly introenumerable sets `PaperLib.Computability.IsUniformlyIntroenumerable`,
  introenumerable sets `PaperLib.Computability.IsIntroenumerable`, and their enumeration-degree
  classes `PaperLib.Computability.HasUniformlyIntroenumerableEDegree` and
  `PaperLib.Computability.HasIntroenumerableEDegree` (Jockusch 1969;
  Greenberg--Harrison-Trainor--Patey--Turetsky 2021).
- Sanchis's hyper-enumeration operators `PaperLib.Computability.hyperEnumOp` and
  `PaperLib.Computability.ceHyperEnumOp`, hyper-enumeration reducibility
  `PaperLib.Computability.HyperEnumerationReducible` ($\le_{\mathrm{he}}$), hyper-enumeration
  equivalence `PaperLib.Computability.HyperEnumerationEquiv` ($\equiv_{\mathrm{he}}$),
  hyper-cototal sets `PaperLib.Computability.IsHyperCototal`, and hyper-cototal enumeration
  degrees `PaperLib.Computability.HasHyperCototalEDegree` (Sanchis 1978).
- Sanchis's embedding and complement lemma (`A ≤_e B → A ≤_he B ∧ Aᶜ ≤_he Bᶜ`), reflexivity and
  tree-indexed composition/transitivity of $\le_{\mathrm{he}}$, and equivalence closure of
  $\equiv_{\mathrm{he}}$.
- Computably enumerable and diagonal halting-set witnesses (`Nat.Partrec.diagonalHaltingSet` and
  `Nat.Partrec.diagonalHaltingSetᶜ`) separating total sets from cototal, hyper-cototal, and
  (uniformly) introenumerable sets.

## Main declarations

- `PaperLib.Computability.IsTotalSet`, `PaperLib.Computability.IsCototal`,
  `PaperLib.Computability.HasCototalEDegree`: total sets, cototal sets, and cototal enumeration
  degrees.
- `PaperLib.Computability.IsUniformlyIntroenumerable`,
  `PaperLib.Computability.HasUniformlyIntroenumerableEDegree`,
  `PaperLib.Computability.IsIntroenumerable`,
  `PaperLib.Computability.HasIntroenumerableEDegree`: uniform and non-uniform introenumerability
  and their enumeration-degree closures.
- `PaperLib.Computability.hyperEnumOp`, `PaperLib.Computability.ceHyperEnumOp`,
  `PaperLib.Computability.HyperEnumerationReducible`,
  `PaperLib.Computability.HyperEnumerationEquiv`, `PaperLib.Computability.IsHyperCototal`,
  `PaperLib.Computability.HasHyperCototalEDegree`: Sanchis hyper-enumeration operators,
  $\le_{\mathrm{he}}$, $\equiv_{\mathrm{he}}$, and hyper-cototality.
- `PaperLib.Computability.hyperEnumOp_mono`, `PaperLib.Computability.hyperEnumOp_mono_right`,
  `PaperLib.Computability.hyperEnumOp_empty_left`,
  `PaperLib.Computability.hyperEnumerationReducible_of_enumerationReducible`,
  `PaperLib.Computability.hyperEnumerationReducible_compl_of_enumerationReducible`,
  `PaperLib.Computability.HyperEnumerationReducible.refl`,
  `PaperLib.Computability.HyperEnumerationReducible.rfl`,
  `PaperLib.Computability.HyperEnumerationReducible.trans`,
  `PaperLib.Computability.HyperEnumerationEquiv.refl`,
  `PaperLib.Computability.HyperEnumerationEquiv.symm`,
  `PaperLib.Computability.HyperEnumerationEquiv.trans`,
  `PaperLib.Computability.HyperEnumerationEquiv.equivalence`,
  `PaperLib.Computability.hyperEnumerationEquiv_of_enumerationEquiv`,
  `PaperLib.Computability.hyperEnumerationEquiv_compl_of_enumerationEquiv`: calculus of Sanchis's
  hyper-enumeration reducibility and equivalence.
- `PaperLib.Computability.isCototal_to_isHyperCototal`,
  `PaperLib.Computability.hasHyperCototalEDegree_of_hasCototalEDegree`,
  `PaperLib.Computability.isUniformlyIntroenumerable_to_isIntroenumerable`,
  `PaperLib.Computability.hasUniformlyIntroenumerableEDegree_to_hasIntroenumerableEDegree`: basic
  elementary inclusions among classes and enumeration degrees.
- `PaperLib.Computability.isTotalSet_empty`,
  `PaperLib.Computability.isTotalSet_compl_diagonalHaltingSet`,
  `PaperLib.Computability.not_isTotalSet_diagonalHaltingSet`,
  `PaperLib.Computability.isCototal_of_rePred`,
  `PaperLib.Computability.isCototal_diagonalHaltingSet`,
  `PaperLib.Computability.isHyperCototal_diagonalHaltingSet`,
  `PaperLib.Computability.isUniformlyIntroenumerable_of_rePred_of_infinite`,
  `PaperLib.Computability.isUniformlyIntroenumerable_univ`,
  `PaperLib.Computability.isIntroenumerable_univ`,
  `PaperLib.Computability.isUniformlyIntroenumerable_diagonalHaltingSet`,
  `PaperLib.Computability.isIntroenumerable_diagonalHaltingSet`: non-degenerate witnesses and
  separation.

## References

* Ang Li, *Introenumerability, Autoreducibility, and Randomness*, arXiv:2402.08247 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

open Encodable Denumerable _root_.Nat.Partrec TauCeti.Enumeration PaperLib PaperLib.Enumeration
open _root_.Computability (prefixWord prefixWord_zero prefixWord_succ length_prefixWord
  getElem_prefixWord)

/-! ### Total, cototal, uniformly introenumerable, and introenumerable definitions -/

/-- A set `A : Set ℕ` is *total* if `Aᶜ ≤_e A`. -/
def IsTotalSet (A : Set ℕ) : Prop := EnumerationReducible Aᶜ A

/-- Definitional unfolding of `PaperLib.Computability.IsTotalSet`. -/
theorem isTotalSet_def (A : Set ℕ) : IsTotalSet A = EnumerationReducible Aᶜ A := (rfl)

/-- Characterization of `PaperLib.Computability.IsTotalSet`. -/
@[simp, grind =]
theorem isTotalSet_iff {A : Set ℕ} : IsTotalSet A ↔ EnumerationReducible Aᶜ A := Iff.rfl

/-- A set `A : Set ℕ` is *cototal* if `A ≤_e Aᶜ`. -/
def IsCototal (A : Set ℕ) : Prop := EnumerationReducible A Aᶜ

/-- Definitional unfolding of `PaperLib.Computability.IsCototal`. -/
theorem isCototal_def (A : Set ℕ) : IsCototal A = EnumerationReducible A Aᶜ := (rfl)

/-- Characterization of `PaperLib.Computability.IsCototal`. -/
@[simp, grind =]
theorem isCototal_iff {A : Set ℕ} : IsCototal A ↔ EnumerationReducible A Aᶜ := Iff.rfl

/-- A set `A : Set ℕ` has *cototal enumeration degree* if its enumeration degree contains a
cototal set. -/
def HasCototalEDegree (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, EnumerationEquiv A B ∧ IsCototal B

/-- Definitional unfolding of `PaperLib.Computability.HasCototalEDegree`. -/
theorem hasCototalEDegree_def (A : Set ℕ) :
    HasCototalEDegree A = (∃ B : Set ℕ, EnumerationEquiv A B ∧ IsCototal B) := (rfl)

/-- Characterization of `PaperLib.Computability.HasCototalEDegree`. -/
@[grind =]
theorem hasCototalEDegree_iff {A : Set ℕ} :
    HasCototalEDegree A ↔ ∃ B : Set ℕ, EnumerationEquiv A B ∧ IsCototal B := Iff.rfl

/-- An infinite set `X : Set ℕ` is *uniformly introenumerable* if there exists a computably
enumerable enumeration operator `enumOp W` such that `enumOp W Y = X` for every infinite subset
`Y ⊆ X`. -/
def IsUniformlyIntroenumerable (X : Set ℕ) : Prop :=
  X.Infinite ∧ ∃ W : Set ℕ, REPred (· ∈ W) ∧ ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite → enumOp W Y = X

/-- Definitional unfolding of `PaperLib.Computability.IsUniformlyIntroenumerable`. -/
theorem isUniformlyIntroenumerable_def (X : Set ℕ) :
    IsUniformlyIntroenumerable X =
      (X.Infinite ∧ ∃ W : Set ℕ, REPred (· ∈ W) ∧
        ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite → enumOp W Y = X) := (rfl)

/-- Characterization of `PaperLib.Computability.IsUniformlyIntroenumerable`. -/
@[grind =]
theorem isUniformlyIntroenumerable_iff {X : Set ℕ} :
    IsUniformlyIntroenumerable X ↔
      X.Infinite ∧ ∃ W : Set ℕ, REPred (· ∈ W) ∧ ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite → enumOp W Y = X :=
  Iff.rfl

/-- Index form of `PaperLib.Computability.IsUniformlyIntroenumerable` via
`PaperLib.Enumeration.ceEnumOp`. -/
theorem isUniformlyIntroenumerable_iff_exists_ceEnumOp {X : Set ℕ} :
    IsUniformlyIntroenumerable X ↔
      X.Infinite ∧ ∃ e : ℕ, ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite → ceEnumOp e Y = X := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨W, hW, h⟩
    obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet_eq.mp hW
    exact ⟨e, fun Y hY hYinf ↦ (ceEnumOp_apply e Y).trans (h Y hY hYinf)⟩
  · rintro ⟨e, h⟩
    refine ⟨ceSet e, rePred_mem_ceSet e, fun Y hY hYinf ↦ ?_⟩
    exact (ceEnumOp_apply e Y).symm.trans (h Y hY hYinf)

/-- A set `A : Set ℕ` has *uniformly introenumerable enumeration degree* if its enumeration degree
contains a uniformly introenumerable set. -/
def HasUniformlyIntroenumerableEDegree (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, EnumerationEquiv A B ∧ IsUniformlyIntroenumerable B

/-- Definitional unfolding of `PaperLib.Computability.HasUniformlyIntroenumerableEDegree`. -/
theorem hasUniformlyIntroenumerableEDegree_def (A : Set ℕ) :
    HasUniformlyIntroenumerableEDegree A =
      (∃ B : Set ℕ, EnumerationEquiv A B ∧ IsUniformlyIntroenumerable B) := (rfl)

/-- Characterization of `PaperLib.Computability.HasUniformlyIntroenumerableEDegree`. -/
@[grind =]
theorem hasUniformlyIntroenumerableEDegree_iff {A : Set ℕ} :
    HasUniformlyIntroenumerableEDegree A ↔
      ∃ B : Set ℕ, EnumerationEquiv A B ∧ IsUniformlyIntroenumerable B := Iff.rfl

/-- An infinite set `X : Set ℕ` is *introenumerable* if `X ≤_e Y` for every infinite subset
`Y ⊆ X`. -/
def IsIntroenumerable (X : Set ℕ) : Prop :=
  X.Infinite ∧ ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite → EnumerationReducible X Y

/-- Definitional unfolding of `PaperLib.Computability.IsIntroenumerable`. -/
theorem isIntroenumerable_def (X : Set ℕ) :
    IsIntroenumerable X =
      (X.Infinite ∧ ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite → EnumerationReducible X Y) := (rfl)

/-- Characterization of `PaperLib.Computability.IsIntroenumerable`. -/
@[grind =]
theorem isIntroenumerable_iff {X : Set ℕ} :
    IsIntroenumerable X ↔
      X.Infinite ∧ ∀ Y : Set ℕ, Y ⊆ X → Y.Infinite → EnumerationReducible X Y := Iff.rfl

/-- A set `A : Set ℕ` has *introenumerable enumeration degree* if its enumeration degree contains
an introenumerable set. -/
def HasIntroenumerableEDegree (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, EnumerationEquiv A B ∧ IsIntroenumerable B

/-- Definitional unfolding of `PaperLib.Computability.HasIntroenumerableEDegree`. -/
theorem hasIntroenumerableEDegree_def (A : Set ℕ) :
    HasIntroenumerableEDegree A =
      (∃ B : Set ℕ, EnumerationEquiv A B ∧ IsIntroenumerable B) := (rfl)

/-- Characterization of `PaperLib.Computability.HasIntroenumerableEDegree`. -/
@[grind =]
theorem hasIntroenumerableEDegree_iff {A : Set ℕ} :
    HasIntroenumerableEDegree A ↔ ∃ B : Set ℕ, EnumerationEquiv A B ∧ IsIntroenumerable B :=
  Iff.rfl

/-! ### Sanchis hyper-enumeration operators and hyper-cototality -/

/-- Sanchis's hyper-enumeration operator determined by a clause set `W : Set ℕ`:
`x ∈ hyperEnumOp W A` iff for every Baire sequence `f : ℕ → ℕ`, there exist `n : ℕ` and a
finite-set code `u : ℕ` such that `⟨encode (f ↾ n), ⟨x, u⟩⟩ ∈ W` and `D_u ⊆ A`. -/
def hyperEnumOp (W A : Set ℕ) : Set ℕ :=
  {x : ℕ | ∀ f : ℕ → ℕ, ∃ n u : ℕ,
    Nat.pair (encode (prefixWord f n)) (Nat.pair x u) ∈ W ∧
      (Finset.equivBitIndices u : Set ℕ) ⊆ A}

/-- Definitional unfolding of `PaperLib.Computability.hyperEnumOp`. -/
theorem hyperEnumOp_def (W A : Set ℕ) :
    hyperEnumOp W A =
      {x : ℕ | ∀ f : ℕ → ℕ, ∃ n u : ℕ,
        Nat.pair (encode (prefixWord f n)) (Nat.pair x u) ∈ W ∧
          (Finset.equivBitIndices u : Set ℕ) ⊆ A} := (rfl)

/-- Membership characterization for `PaperLib.Computability.hyperEnumOp`. -/
@[simp, grind =]
theorem mem_hyperEnumOp {W A : Set ℕ} {x : ℕ} :
    x ∈ hyperEnumOp W A ↔
      ∀ f : ℕ → ℕ, ∃ n u : ℕ,
        Nat.pair (encode (prefixWord f n)) (Nat.pair x u) ∈ W ∧
          (Finset.equivBitIndices u : Set ℕ) ⊆ A := Iff.rfl

/-- Hyper-enumeration operators are monotone in both the clause set `W` and the oracle set `A`. -/
theorem hyperEnumOp_mono {W W' A B : Set ℕ} (hW : W ⊆ W') (hA : A ⊆ B) :
    hyperEnumOp W A ⊆ hyperEnumOp W' B := by
  intro x hx f
  obtain ⟨n, u, huW, huA⟩ := hx f
  exact ⟨n, u, hW huW, huA.trans hA⟩

/-- Hyper-enumeration operators are monotone in the oracle set argument. -/
theorem hyperEnumOp_mono_right (W : Set ℕ) {B C : Set ℕ} (hBC : B ⊆ C) :
    hyperEnumOp W B ⊆ hyperEnumOp W C :=
  hyperEnumOp_mono Set.Subset.rfl hBC

/-- The hyper-enumeration operator with empty clause set `∅` maps every oracle set to `∅`. -/
@[simp, grind =]
theorem hyperEnumOp_empty_left (A : Set ℕ) : hyperEnumOp ∅ A = ∅ := by
  ext x
  simp

/-- Indexed computably enumerable hyper-enumeration operator `hyperEnumOp (ceSet e)`. -/
def ceHyperEnumOp (e : ℕ) (A : Set ℕ) : Set ℕ := hyperEnumOp (ceSet e) A

/-- Definitional unfolding of `PaperLib.Computability.ceHyperEnumOp`. -/
theorem ceHyperEnumOp_def (e : ℕ) : ceHyperEnumOp e = hyperEnumOp (ceSet e) := (rfl)

/-- Evaluation of `PaperLib.Computability.ceHyperEnumOp e` at `A : Set ℕ`. -/
theorem ceHyperEnumOp_apply (e : ℕ) (A : Set ℕ) :
    ceHyperEnumOp e A = hyperEnumOp (ceSet e) A := (rfl)

/-- Membership characterization for `PaperLib.Computability.ceHyperEnumOp`. -/
@[simp, grind =]
theorem mem_ceHyperEnumOp {e : ℕ} {A : Set ℕ} {x : ℕ} :
    x ∈ ceHyperEnumOp e A ↔
      ∀ f : ℕ → ℕ, ∃ n u : ℕ,
        Nat.pair (encode (prefixWord f n)) (Nat.pair x u) ∈ ceSet e ∧
          (Finset.equivBitIndices u : Set ℕ) ⊆ A := Iff.rfl

/-- `B` is *hyper-enumeration reducible* to `A` ($B \le_{\mathrm{he}} A$) if `hyperEnumOp W A = B`
for some computably enumerable set `W : Set ℕ`. -/
def HyperEnumerationReducible (B A : Set ℕ) : Prop :=
  ∃ W : Set ℕ, REPred (· ∈ W) ∧ hyperEnumOp W A = B

/-- Definitional unfolding of `PaperLib.Computability.HyperEnumerationReducible`. -/
theorem hyperEnumerationReducible_def (B A : Set ℕ) :
    HyperEnumerationReducible B A = (∃ W : Set ℕ, REPred (· ∈ W) ∧ hyperEnumOp W A = B) := (rfl)

/-- Index characterization of `PaperLib.Computability.HyperEnumerationReducible`. -/
theorem hyperEnumerationReducible_iff_exists_ceHyperEnumOp {B A : Set ℕ} :
    HyperEnumerationReducible B A ↔ ∃ e : ℕ, ceHyperEnumOp e A = B := by
  refine ⟨fun ⟨W, hW, hWA⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨ceSet e, rePred_mem_ceSet e, he⟩⟩
  obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet_eq.mp hW
  exact ⟨e, hWA⟩

/-- `A` and `B` are *hyper-enumeration equivalent* ($A \equiv_{\mathrm{he}} B$) when each is
hyper-enumeration reducible to the other. -/
def HyperEnumerationEquiv (A B : Set ℕ) : Prop :=
  HyperEnumerationReducible A B ∧ HyperEnumerationReducible B A

/-- Definitional unfolding of `PaperLib.Computability.HyperEnumerationEquiv`. -/
theorem hyperEnumerationEquiv_def (A B : Set ℕ) :
    HyperEnumerationEquiv A B =
      (HyperEnumerationReducible A B ∧ HyperEnumerationReducible B A) := (rfl)

/-- Characterization of `PaperLib.Computability.HyperEnumerationEquiv`. -/
@[simp, grind =]
theorem hyperEnumerationEquiv_iff {A B : Set ℕ} :
    HyperEnumerationEquiv A B ↔
      HyperEnumerationReducible A B ∧ HyperEnumerationReducible B A := Iff.rfl

/-- A set `A : Set ℕ` is *hyper-cototal* if `A ≤_he Aᶜ`. -/
def IsHyperCototal (A : Set ℕ) : Prop := HyperEnumerationReducible A Aᶜ

/-- Definitional unfolding of `PaperLib.Computability.IsHyperCototal`. -/
theorem isHyperCototal_def (A : Set ℕ) : IsHyperCototal A = HyperEnumerationReducible A Aᶜ := (rfl)

/-- Characterization of `PaperLib.Computability.IsHyperCototal`. -/
@[simp, grind =]
theorem isHyperCototal_iff {A : Set ℕ} : IsHyperCototal A ↔ HyperEnumerationReducible A Aᶜ :=
  Iff.rfl

/-- A set `A : Set ℕ` has *hyper-cototal enumeration degree* if its enumeration degree contains a
hyper-cototal set. -/
def HasHyperCototalEDegree (A : Set ℕ) : Prop :=
  ∃ B : Set ℕ, EnumerationEquiv A B ∧ IsHyperCototal B

/-- Definitional unfolding of `PaperLib.Computability.HasHyperCototalEDegree`. -/
theorem hasHyperCototalEDegree_def (A : Set ℕ) :
    HasHyperCototalEDegree A = (∃ B : Set ℕ, EnumerationEquiv A B ∧ IsHyperCototal B) := (rfl)

/-- Characterization of `PaperLib.Computability.HasHyperCototalEDegree`. -/
@[grind =]
theorem hasHyperCototalEDegree_iff {A : Set ℕ} :
    HasHyperCototalEDegree A ↔ ∃ B : Set ℕ, EnumerationEquiv A B ∧ IsHyperCototal B := Iff.rfl

/-! ### Sanchis's calculus for hyper-enumeration reducibility -/

/-- Enumeration reducibility implies hyper-enumeration reducibility (`A ≤_e B → A ≤_he B`;
Sanchis 1978, Lemma 2.3). -/
theorem hyperEnumerationReducible_of_enumerationReducible {A B : Set ℕ}
    (hAB : EnumerationReducible A B) : HyperEnumerationReducible A B := by
  rw [enumerationReducible_def] at hAB
  obtain ⟨W, hW, rfl⟩ := hAB
  let W' : Set ℕ := {z | z.unpair.1 = encode ([] : List ℕ) ∧ z.unpair.2 ∈ W}
  have hW' : REPred (· ∈ W') :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.const (encode ([] : List ℕ)))).computablePred.to_re).and
      (REPred.preimage (Primrec.snd.comp Primrec.unpair).to_comp hW)
  refine ⟨W', hW', Set.ext fun x ↦ ?_⟩
  rw [mem_hyperEnumOp, mem_enumOp]
  refine ⟨fun hx ↦ ?_, fun ⟨u, huW, huB⟩ f ↦ ?_⟩
  · obtain ⟨_, u, huW', huB⟩ := hx fun _ ↦ 0
    simp only [W', Set.mem_ofPred_eq, Nat.unpair_pair] at huW'
    exact ⟨u, huW'.2, huB⟩
  · exact ⟨0, u, by simp [W', huW], huB⟩

private def complClause (c : Code) (z n : ℕ) : Prop :=
  let x := z.unpair.2.unpair.1
  let u := z.unpair.2.unpair.2
  let k := n.unpair.1
  let s := n.unpair.2
  z = Nat.pair (encode [n]) (Nat.pair x u) ∧
    ((Nat.pair x k ∉ c.domStage s ∧ u = 0) ∨
      (Nat.pair x k ∈ c.domStage s ∧ ∃ y ∈ k.bitIndices, u = 2 ^ y))

private lemma primrecRel_complClause (c : Code) : PrimrecRel (complClause c) := by
  have hx : Primrec fun z : ℕ ↦ z.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hu : Primrec fun z : ℕ ↦ z.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hk : Primrec fun n : ℕ ↦ n.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hs : Primrec fun n : ℕ ↦ n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hpair_xk : Primrec fun p : ℕ × ℕ ↦ Nat.pair p.1.unpair.2.unpair.1 p.2.unpair.1 :=
    Primrec₂.natPair.comp (hx.comp Primrec.fst) (hk.comp Primrec.snd)
  have hstage : PrimrecRel fun (p : ℕ × ℕ) (_ : Unit) ↦
      Nat.pair p.1.unpair.2.unpair.1 p.2.unpair.1 ∈ c.domStage p.2.unpair.2 :=
    Code.primrecRel_mem_domStage.comp
      ((Primrec.const c).pair (hs.comp (Primrec.snd.comp Primrec.fst)))
      (hpair_xk.comp Primrec.fst)
  have hstagePred : PrimrecPred fun p : ℕ × ℕ ↦
      Nat.pair p.1.unpair.2.unpair.1 p.2.unpair.1 ∈ c.domStage p.2.unpair.2 :=
    hstage.comp Primrec.id (Primrec.const ())
  have hex_rel : PrimrecRel fun (y : ℕ) (p : ℕ × ℕ) ↦ p.1.unpair.2.unpair.2 = 2 ^ y :=
    Primrec.eq.comp (hu.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_pow.comp (Primrec.const 2) Primrec.fst)
  have hex_y : PrimrecPred fun p : ℕ × ℕ ↦
      ∃ y ∈ p.2.unpair.1.bitIndices, p.1.unpair.2.unpair.2 = 2 ^ y :=
    (hex_rel.exists_mem_list.comp
      (Primrec.nat_bitIndices.comp (hk.comp Primrec.snd)) Primrec.id).of_eq fun _ ↦ Iff.rfl
  have hz_eq : PrimrecPred fun p : ℕ × ℕ ↦
      p.1 = Nat.pair (encode [p.2]) (Nat.pair p.1.unpair.2.unpair.1 p.1.unpair.2.unpair.2) :=
    Primrec.eq.comp Primrec.fst
      (Primrec₂.natPair.comp
        (Primrec.encode.comp (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
        (Primrec₂.natPair.comp (hx.comp Primrec.fst) (hu.comp Primrec.fst)))
  have hu0 : PrimrecPred fun p : ℕ × ℕ ↦ p.1.unpair.2.unpair.2 = 0 :=
    Primrec.eq.comp (hu.comp Primrec.fst) (Primrec.const 0)
  exact hz_eq.and ((hstagePred.not.and hu0).or (hstagePred.and hex_y))

/-- Sanchis's complement lemma (1978, Lemma 2.3): enumeration reducibility `A ≤_e B` implies
hyper-enumeration reducibility `Aᶜ ≤_he Bᶜ`. -/
theorem hyperEnumerationReducible_compl_of_enumerationReducible {A B : Set ℕ}
    (hAB : EnumerationReducible A B) : HyperEnumerationReducible Aᶜ Bᶜ := by
  rw [enumerationReducible_def] at hAB
  obtain ⟨W, hW, rfl⟩ := hAB
  obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet_eq.mp hW
  let c : Code := ofNat Code e
  let W' : Set ℕ := {z | ∃ n : ℕ, complClause c z n}
  have hW' : REPred (· ∈ W') :=
    (REPred.exists_primcodable (primrecRel_complClause c).computablePred.to_re).of_eq
      fun _ ↦ Iff.rfl
  have hsingle : ∀ y : ℕ, (Finset.equivBitIndices (2 ^ y) : Set ℕ) = {y} := by
    intro y; ext w; simp
  refine ⟨W', hW', Set.ext fun x ↦ ?_⟩
  rw [mem_hyperEnumOp, Set.mem_compl_iff, mem_enumOp]
  constructor
  · intro hx' ⟨k, hkW, hkB⟩
    obtain ⟨s, hs_dom⟩ := c.exists_mem_domStage_iff.mpr (mem_ceSet.mp hkW)
    obtain ⟨m, u, hmW', huBc⟩ := hx' fun _ ↦ Nat.pair k s
    obtain ⟨n, hclause⟩ := hmW'
    dsimp only [complClause] at hclause
    simp only [Nat.unpair_pair] at hclause
    obtain ⟨hlen_eq, hcases⟩ := hclause
    have hpref : prefixWord (fun _ : ℕ ↦ Nat.pair k s) m = [n] :=
      encode_injective (Nat.pair_eq_pair.mp hlen_eq).1
    have hm1 : m = 1 := by simpa using congrArg List.length hpref
    subst hm1
    rw [prefixWord_succ, prefixWord_zero, List.nil_append, List.singleton_inj] at hpref
    subst hpref
    simp only [Nat.unpair_pair] at hcases
    rcases hcases with ⟨hnot_dom, -⟩ | ⟨-, y, hy_bits, rfl⟩
    · exact hnot_dom hs_dom
    · have hyk : y ∈ Finset.equivBitIndices k := by simpa using hy_bits
      have hyBc : y ∈ Bᶜ := by simpa [hsingle y] using huBc
      exact hyBc (hkB hyk)
  · intro hx_not f
    let n := f 0
    let k := n.unpair.1
    let s := n.unpair.2
    have hpref1 : prefixWord f 1 = [n] := by
      rw [prefixWord_succ, prefixWord_zero, List.nil_append]
    by_cases hs_dom : Nat.pair x k ∈ c.domStage s
    · have hkW : Nat.pair x k ∈ ceSet e :=
        mem_ceSet.mpr (c.exists_mem_domStage_iff.mp ⟨s, hs_dom⟩)
      have hnot_sub : ¬ ((Finset.equivBitIndices k : Set ℕ) ⊆ B) := fun hsub ↦ hx_not ⟨k, hkW, hsub⟩
      obtain ⟨y, hyk, hyB⟩ := Set.not_subset.mp hnot_sub
      refine ⟨1, 2 ^ y, ⟨n, ?_⟩, ?_⟩
      · dsimp only [complClause]
        simp only [Nat.unpair_pair, hpref1]
        exact ⟨trivial, Or.inr ⟨hs_dom, y, by simpa using hyk, rfl⟩⟩
      · simp [hyB]
    · refine ⟨1, 0, ⟨n, ?_⟩, by simp⟩
      dsimp only [complClause]
      simp only [Nat.unpair_pair, hpref1]
      exact ⟨trivial, Or.inl ⟨hs_dom, trivial⟩⟩

section HyperCompHelpers

private def cwSigma (q : ℕ) : List ℕ := ofNat (List ℕ) q.unpair.1

private def cwList (q : ℕ) : List ℕ := ofNat (List ℕ) q.unpair.2.unpair.1

private def cwN₂ (q : ℕ) : ℕ := q.unpair.2.unpair.2.unpair.1

private def cwU₂ (q : ℕ) : ℕ := q.unpair.2.unpair.2.unpair.2

private def mkCompWitness (σ L : List ℕ) (n₂ u₂ : ℕ) : ℕ :=
  Nat.pair (encode σ) (Nat.pair (encode L) (Nat.pair n₂ u₂))

private lemma cwSigma_mk (σ L : List ℕ) (n₂ u₂ : ℕ) :
    cwSigma (mkCompWitness σ L n₂ u₂) = σ := by
  simp [cwSigma, mkCompWitness]

private lemma cwList_mk (σ L : List ℕ) (n₂ u₂ : ℕ) :
    cwList (mkCompWitness σ L n₂ u₂) = L := by
  simp [cwList, mkCompWitness]

private lemma cwN₂_mk (σ L : List ℕ) (n₂ u₂ : ℕ) :
    cwN₂ (mkCompWitness σ L n₂ u₂) = n₂ := by
  simp [cwN₂, mkCompWitness]

private lemma cwU₂_mk (σ L : List ℕ) (n₂ u₂ : ℕ) :
    cwU₂ (mkCompWitness σ L n₂ u₂) = u₂ := by
  simp [cwU₂, mkCompWitness]

private lemma primrec_cwSigma : Primrec cwSigma :=
  (Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair)

private lemma primrec_cwList : Primrec cwList :=
  (Primrec.ofNat (List ℕ)).comp
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))

private lemma primrec_cwN₂ : Primrec cwN₂ :=
  Primrec.fst.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))

private lemma primrec_cwU₂ : Primrec cwU₂ :=
  Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))

private def sliceWord (σ : List ℕ) (n₂ u₂ y k : ℕ) : List ℕ :=
  (List.range k).map fun j ↦ (σ.getD (Nat.pair (Nat.pair n₂ u₂) (Nat.pair y j)) 0).unpair.2

private def unionMask (u₂ : ℕ) (L : List ℕ) : ℕ :=
  (u₂.bitIndices.map fun y ↦ (L.getD y 0).unpair.2).foldr Nat.lor 0

private lemma finset_equivBitIndices_foldr_lor (bs : List ℕ) (g : ℕ → ℕ) :
    Finset.equivBitIndices ((bs.map g).foldr Nat.lor 0) =
      bs.toFinset.biUnion fun y ↦ Finset.equivBitIndices (g y) := by
  have hlor : ∀ a b : ℕ,
      Finset.equivBitIndices (a.lor b) = Finset.equivBitIndices a ∪ Finset.equivBitIndices b := by
    intro a b; ext i; simp
  induction bs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [hlor, ih, List.toFinset_cons, Finset.biUnion_insert]

private lemma primrec_unionMask : Primrec₂ unionMask :=
  (Primrec.list_foldr
    (Primrec.list_map (Primrec.nat_bitIndices.comp Primrec.fst)
      (Primrec.snd.comp (Primrec.unpair.comp
        ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂)
    (Primrec.const 0)
    (Primrec.nat_lor.comp
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).to₂.of_eq
    fun _ _ ↦ rfl

private def hyperCompSlice (q y : ℕ) : List ℕ :=
  sliceWord (cwSigma q) (cwN₂ q) (cwU₂ q) y ((cwList q).getD y 0).unpair.1

private lemma primrec_hyperCompSlice : Primrec₂ hyperCompSlice := by
  have h_len : Primrec fun p : ℕ × ℕ ↦ ((cwList p.1).getD p.2 0).unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp
      ((Primrec.list_getD 0).comp (primrec_cwList.comp Primrec.fst) Primrec.snd))
  have h_elem : Primrec fun r : (ℕ × ℕ) × ℕ ↦
      ((cwSigma r.1.1).getD (Nat.pair (Nat.pair (cwN₂ r.1.1) (cwU₂ r.1.1))
        (Nat.pair r.1.2 r.2)) 0).unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp
      ((Primrec.list_getD 0).comp (primrec_cwSigma.comp (Primrec.fst.comp Primrec.fst))
        (Primrec₂.natPair.comp
          (Primrec₂.natPair.comp (primrec_cwN₂.comp (Primrec.fst.comp Primrec.fst))
            (primrec_cwU₂.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))
  exact (Primrec.list_map (Primrec.list_range.comp h_len) h_elem.to₂).to₂.of_eq fun _ _ ↦ rfl

private lemma primrec_encode_hyperCompSlice :
    Primrec₂ fun q y ↦ encode (hyperCompSlice q y) :=
  (Primrec.encode.comp primrec_hyperCompSlice).to₂

private def hyperCompElemArg (q y : ℕ) : ℕ :=
  Nat.pair (encode (hyperCompSlice q y)) (Nat.pair y ((cwList q).getD y 0).unpair.2)

private lemma primrec_hyperCompElemArg : Primrec₂ hyperCompElemArg :=
  (Primrec₂.natPair.comp
    (primrec_encode_hyperCompSlice.comp Primrec.fst Primrec.snd)
    (Primrec₂.natPair.comp Primrec.snd
      (Primrec.snd.comp (Primrec.unpair.comp
        ((Primrec.list_getD 0).comp (primrec_cwList.comp Primrec.fst) Primrec.snd))))).to₂

private def hyperCompPart1 (z q : ℕ) : Prop :=
  z = Nat.pair (encode (cwSigma q)) (Nat.pair z.unpair.2.unpair.1 z.unpair.2.unpair.2) ∧
    cwN₂ q ≤ (cwSigma q).length ∧
    (cwList q).length = cwU₂ q ∧
    z.unpair.2.unpair.2 = unionMask (cwU₂ q) (cwList q) ∧
    ∀ y ∈ (cwU₂ q).bitIndices, ∀ j < ((cwList q).getD y 0).unpair.1,
      Nat.pair (Nat.pair (cwN₂ q) (cwU₂ q)) (Nat.pair y j) < (cwSigma q).length

private def hyperCompClause (W₂ W₁ : Set ℕ) (z q : ℕ) : Prop :=
  hyperCompPart1 z q ∧
    Nat.pair (encode (((cwSigma q).take (cwN₂ q)).map fun v ↦ v.unpair.1))
      (Nat.pair z.unpair.2.unpair.1 (cwU₂ q)) ∈ W₂ ∧
    ∀ y ∈ (cwU₂ q).bitIndices, hyperCompElemArg q y ∈ W₁

private def hyperCompSet (W₂ W₁ : Set ℕ) : Set ℕ :=
  {z | ∃ q : ℕ, hyperCompClause W₂ W₁ z q}

private lemma primrecPred_hyperCompPart1 :
    PrimrecPred fun p : ℕ × ℕ ↦ hyperCompPart1 p.1 p.2 := by
  have h_z : Primrec fun p : ℕ × ℕ ↦ p.1 := Primrec.fst
  have h_σ : Primrec fun p : ℕ × ℕ ↦ cwSigma p.2 := primrec_cwSigma.comp Primrec.snd
  have h_L : Primrec fun p : ℕ × ℕ ↦ cwList p.2 := primrec_cwList.comp Primrec.snd
  have h_n₂ : Primrec fun p : ℕ × ℕ ↦ cwN₂ p.2 := primrec_cwN₂.comp Primrec.snd
  have h_u₂ : Primrec fun p : ℕ × ℕ ↦ cwU₂ p.2 := primrec_cwU₂.comp Primrec.snd
  have h_x : Primrec fun z : ℕ ↦ z.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have h_u : Primrec fun z : ℕ ↦ z.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have h_bound_j : PrimrecRel fun (j : ℕ) (r : (ℕ × ℕ) × ℕ) ↦
      Nat.pair (Nat.pair (cwN₂ r.1.2) (cwU₂ r.1.2)) (Nat.pair r.2 j) < (cwSigma r.1.2).length :=
    Primrec.nat_lt.comp
      (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (h_n₂.comp (Primrec.fst.comp Primrec.snd))
          (h_u₂.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.snd) Primrec.fst))
      (Primrec.list_length.comp (h_σ.comp (Primrec.fst.comp Primrec.snd)))
  have h_inner : PrimrecRel fun (y : ℕ) (p : ℕ × ℕ) ↦
      ∀ j ∈ List.range ((cwList p.2).getD y 0).unpair.1,
        Nat.pair (Nat.pair (cwN₂ p.2) (cwU₂ p.2)) (Nat.pair y j) < (cwSigma p.2).length :=
    (h_bound_j.forall_mem_list.comp
      (Primrec.list_range.comp
        (Primrec.fst.comp (Primrec.unpair.comp
          ((Primrec.list_getD 0).comp (h_L.comp Primrec.snd) Primrec.fst))))
      (Primrec.snd.pair Primrec.fst)).primrecRel
  have h_bounds : PrimrecPred fun p : ℕ × ℕ ↦
      ∀ y ∈ (cwU₂ p.2).bitIndices, ∀ j < ((cwList p.2).getD y 0).unpair.1,
        Nat.pair (Nat.pair (cwN₂ p.2) (cwU₂ p.2)) (Nat.pair y j) < (cwSigma p.2).length :=
    (h_inner.forall_mem_list.comp (Primrec.nat_bitIndices.comp h_u₂) Primrec.id).of_eq
      fun _ ↦ by simp [List.mem_range]
  exact ((Primrec.eq.comp h_z
      (Primrec₂.natPair.comp (Primrec.encode.comp h_σ)
        (Primrec₂.natPair.comp (h_x.comp h_z) (h_u.comp h_z)))).and
      ((Primrec.nat_le.comp h_n₂ (Primrec.list_length.comp h_σ)).and
        ((Primrec.eq.comp (Primrec.list_length.comp h_L) h_u₂).and
          ((Primrec.eq.comp (h_u.comp h_z) (primrec_unionMask.comp h_u₂ h_L)).and h_bounds)))).of_eq
    fun _ ↦ Iff.rfl

private lemma rePred_hyperCompPart2 {W₂ : Set ℕ} (hW₂ : REPred (· ∈ W₂)) :
    REPred fun p : ℕ × ℕ ↦
      Nat.pair (encode (((cwSigma p.2).take (cwN₂ p.2)).map fun v ↦ v.unpair.1))
        (Nat.pair p.1.unpair.2.unpair.1 (cwU₂ p.2)) ∈ W₂ := by
  have h_σ : Primrec fun p : ℕ × ℕ ↦ cwSigma p.2 := primrec_cwSigma.comp Primrec.snd
  have h_n₂ : Primrec fun p : ℕ × ℕ ↦ cwN₂ p.2 := primrec_cwN₂.comp Primrec.snd
  have h_u₂ : Primrec fun p : ℕ × ℕ ↦ cwU₂ p.2 := primrec_cwU₂.comp Primrec.snd
  have h_x : Primrec fun p : ℕ × ℕ ↦ p.1.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  exact REPred.preimage
    (Primrec₂.natPair.comp
      (Primrec.encode.comp
        (Primrec.list_map (Primrec.list_take.comp h_n₂ h_σ)
          (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to₂))
      (Primrec₂.natPair.comp h_x h_u₂)).to_comp hW₂

private lemma rePred_hyperCompPart3 {W₁ : Set ℕ} (hW₁ : REPred (· ∈ W₁)) :
    REPred fun p : ℕ × ℕ ↦
      ∀ y ∈ (cwU₂ p.2).bitIndices, hyperCompElemArg p.2 y ∈ W₁ := by
  have h_u₂ : Primrec fun p : ℕ × ℕ ↦ cwU₂ p.2 := primrec_cwU₂.comp Primrec.snd
  have hl : Computable fun p : ℕ × ℕ ↦ (cwU₂ p.2).bitIndices :=
    (Primrec.nat_bitIndices.comp h_u₂).to_comp
  have h_one : REPred fun r : (ℕ × ℕ) × ℕ ↦ hyperCompElemArg r.1.2 r.2 ∈ W₁ :=
    REPred.preimage
      (primrec_hyperCompElemArg.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp hW₁
  exact (REPred.forall_mem_list
    (R := fun r : (ℕ × ℕ) × ℕ ↦ hyperCompElemArg r.1.2 r.2 ∈ W₁) hl h_one).of_eq
    fun _ ↦ Iff.rfl

private lemma rePred_hyperCompSet {W₂ W₁ : Set ℕ}
    (hW₂ : REPred (· ∈ W₂)) (hW₁ : REPred (· ∈ W₁)) :
    REPred (· ∈ hyperCompSet W₂ W₁) :=
  (REPred.exists_primcodable
    ((primrecPred_hyperCompPart1.computablePred.to_re).and
      ((rePred_hyperCompPart2 hW₂).and (rePred_hyperCompPart3 hW₁)))).of_eq fun _ ↦ Iff.rfl

private lemma hyperEnumOp_hyperCompSet (W₂ W₁ C : Set ℕ) :
    hyperEnumOp (hyperCompSet W₂ W₁) C = hyperEnumOp W₂ (hyperEnumOp W₁ C) := by
  classical
  ext x
  rw [mem_hyperEnumOp, mem_hyperEnumOp]
  constructor
  · intro hx f₂
    by_contra! hbad
    have hex_bad : ∀ p : ℕ × ℕ,
        Nat.pair (encode (prefixWord f₂ p.1)) (Nat.pair x p.2) ∈ W₂ →
        ∃ y ∈ Finset.equivBitIndices p.2, ∃ f₁ : ℕ → ℕ,
          ∀ n₁ u₁ : ℕ,
            Nat.pair (encode (prefixWord f₁ n₁)) (Nat.pair y u₁) ∈ W₁ →
            ¬ ((Finset.equivBitIndices u₁ : Set ℕ) ⊆ C) := by
      intro p hpW₂
      have hnot_sub : ¬ ((Finset.equivBitIndices p.2 : Set ℕ) ⊆ hyperEnumOp W₁ C) :=
        hbad p.1 p.2 hpW₂
      obtain ⟨y, hyu₂, hy_not⟩ := Set.not_subset.mp hnot_sub
      rw [mem_hyperEnumOp] at hy_not
      push Not at hy_not
      obtain ⟨f₁, hf₁⟩ := hy_not
      exact ⟨y, hyu₂, f₁, hf₁⟩
    let yBad (n₂ u₂ : ℕ) : ℕ :=
      if h : Nat.pair (encode (prefixWord f₂ n₂)) (Nat.pair x u₂) ∈ W₂ then
        (hex_bad (n₂, u₂) h).choose
      else 0
    let f₁Bad (n₂ u₂ : ℕ) : ℕ → ℕ :=
      if h : Nat.pair (encode (prefixWord f₂ n₂)) (Nat.pair x u₂) ∈ W₂ then
        (hex_bad (n₂, u₂) h).choose_spec.2.choose
      else fun _ ↦ 0
    let f : ℕ → ℕ := fun m ↦
      Nat.pair (f₂ m) (f₁Bad m.unpair.1.unpair.1 m.unpair.1.unpair.2 m.unpair.2.unpair.2)
    obtain ⟨N, u, hmW₃, huC⟩ := hx f
    obtain ⟨q, ⟨hz_eq, hn₂_le, _, hu_eq, hbounds⟩, hW₂_mem, hW₁_mem⟩ := hmW₃
    set σ := cwSigma q
    set L := cwList q
    set n₂ := cwN₂ q
    set u₂ := cwU₂ q
    simp only [Nat.unpair_pair] at hz_eq hu_eq hW₂_mem
    have hσ : prefixWord f N = σ := encode_injective (Nat.pair_eq_pair.mp hz_eq).1
    rw [← hσ] at hn₂_le hbounds hW₂_mem
    rw [length_prefixWord] at hn₂_le hbounds
    have htake : ((prefixWord f N).take n₂).map (fun v ↦ v.unpair.1) = prefixWord f₂ n₂ := by
      refine List.ext_getElem (by simp [Nat.min_eq_left hn₂_le]) fun i hi₁ hi₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_take, getElem_prefixWord, f, Nat.unpair_pair]
    rw [htake] at hW₂_mem
    have hy₀ : yBad n₂ u₂ ∈ Finset.equivBitIndices u₂ := by
      dsimp only [yBad]
      simp only [hW₂_mem, ↓reduceDIte]
      exact (hex_bad (n₂, u₂) hW₂_mem).choose_spec.1
    have hy₀_bits : yBad n₂ u₂ ∈ u₂.bitIndices := by simpa using hy₀
    have hW₁_y₀ := hW₁_mem (yBad n₂ u₂) hy₀_bits
    dsimp only [hyperCompElemArg, hyperCompSlice] at hW₁_y₀
    change Nat.pair
        (encode (sliceWord σ n₂ u₂ (yBad n₂ u₂) (L.getD (yBad n₂ u₂) 0).unpair.1))
        (Nat.pair (yBad n₂ u₂) (L.getD (yBad n₂ u₂) 0).unpair.2) ∈ W₁ at hW₁_y₀
    rw [← hσ] at hW₁_y₀
    have hslice_eq :
        sliceWord (prefixWord f N) n₂ u₂ (yBad n₂ u₂) (L.getD (yBad n₂ u₂) 0).unpair.1 =
          prefixWord (f₁Bad n₂ u₂) (L.getD (yBad n₂ u₂) 0).unpair.1 := by
      refine List.ext_getElem (by simp [sliceWord]) fun j hj₁ hj₂ ↦ ?_
      have hj_lt : j < (L.getD (yBad n₂ u₂) 0).unpair.1 := by simpa using hj₂
      have hidx_len :
          Nat.pair (Nat.pair n₂ u₂) (Nat.pair (yBad n₂ u₂) j) < (prefixWord f N).length := by
        rw [length_prefixWord]
        exact hbounds (yBad n₂ u₂) hy₀_bits j hj_lt
      simp only [sliceWord, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidx_len, Option.getD_some, getElem_prefixWord, f, Nat.unpair_pair]
    rw [hslice_eq] at hW₁_y₀
    have hsub_u₂ : (Finset.equivBitIndices (L.getD (yBad n₂ u₂) 0).unpair.2 : Set ℕ) ⊆ C := by
      intro w hw
      apply huC
      dsimp only [unionMask] at hu_eq
      rw [hu_eq, Finset.mem_coe, finset_equivBitIndices_foldr_lor, Finset.mem_biUnion]
      exact ⟨yBad n₂ u₂, List.mem_toFinset.mpr hy₀_bits, Finset.mem_coe.mp hw⟩
    have hf₁_spec : ∀ n₁ u₁ : ℕ,
        Nat.pair (encode (prefixWord (f₁Bad n₂ u₂) n₁)) (Nat.pair (yBad n₂ u₂) u₁) ∈ W₁ →
        ¬ ((Finset.equivBitIndices u₁ : Set ℕ) ⊆ C) := by
      dsimp only [yBad, f₁Bad]
      simp only [hW₂_mem, ↓reduceDIte]
      exact (hex_bad (n₂, u₂) hW₂_mem).choose_spec.2.choose_spec
    exact hf₁_spec (L.getD (yBad n₂ u₂) 0).unpair.1 (L.getD (yBad n₂ u₂) 0).unpair.2
      hW₁_y₀ hsub_u₂
  · intro hx f
    obtain ⟨n₂, u₂, hu₂W₂, hu₂_sub⟩ := hx fun i ↦ (f i).unpair.1
    let fSub (y : ℕ) : ℕ → ℕ :=
      fun j ↦ (f (Nat.pair (Nat.pair n₂ u₂) (Nat.pair y j))).unpair.2
    have hex₁ : ∀ y : ℕ, ∃ p : ℕ × ℕ,
        y ∈ Finset.equivBitIndices u₂ →
          Nat.pair (encode (prefixWord (fSub y) p.1)) (Nat.pair y p.2) ∈ W₁ ∧
          (Finset.equivBitIndices p.2 : Set ℕ) ⊆ C := by
      intro y
      by_cases hy : y ∈ Finset.equivBitIndices u₂
      · obtain ⟨n₁, u₁, hu₁W₁, hu₁C⟩ := hu₂_sub hy (fSub y)
        exact ⟨(n₁, u₁), fun _ ↦ ⟨hu₁W₁, hu₁C⟩⟩
      · exact ⟨(0, 0), fun h ↦ absurd h hy⟩
    let g (y : ℕ) : ℕ × ℕ := (hex₁ y).choose
    let L : List ℕ := (List.range u₂).map fun y ↦ Nat.pair (g y).1 (g y).2
    have hy_lt_u₂ : ∀ y ∈ Finset.equivBitIndices u₂, y < u₂ := by
      intro y hy
      have hbit : u₂.testBit y = true := by simpa using hy
      exact y.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hbit)
    have hL_getD : ∀ y ∈ Finset.equivBitIndices u₂, L.getD y 0 = Nat.pair (g y).1 (g y).2 := by
      intro y hy
      have hy_lt : y < L.length := by simpa [L] using hy_lt_u₂ y hy
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy_lt, Option.getD_some]
      simp [L]
    let boundY (y : ℕ) : ℕ :=
      (Finset.range (g y).1).sup fun j ↦ Nat.pair (Nat.pair n₂ u₂) (Nat.pair y j) + 1
    let N : ℕ := max n₂ ((Finset.equivBitIndices u₂).sup boundY)
    let u := unionMask u₂ L
    have hn₂_le : n₂ ≤ (prefixWord f N).length := by
      rw [length_prefixWord]; exact le_max_left _ _
    have hbounds : ∀ y ∈ u₂.bitIndices, ∀ j < (L.getD y 0).unpair.1,
        Nat.pair (Nat.pair n₂ u₂) (Nat.pair y j) < (prefixWord f N).length := by
      intro y hy_bits j hj
      have hy : y ∈ Finset.equivBitIndices u₂ := by simpa using hy_bits
      rw [hL_getD y hy, Nat.unpair_pair] at hj
      rw [length_prefixWord]
      have hle_j : Nat.pair (Nat.pair n₂ u₂) (Nat.pair y j) + 1 ≤ boundY y :=
        Finset.le_sup (f := fun j' ↦ Nat.pair (Nat.pair n₂ u₂) (Nat.pair y j') + 1)
          (Finset.mem_range.mpr hj)
      have hle_y : boundY y ≤ N :=
        (Finset.le_sup (f := boundY) hy).trans (le_max_right _ _)
      exact Nat.lt_of_succ_le (hle_j.trans hle_y)
    have htake : ((prefixWord f N).take n₂).map (fun v ↦ v.unpair.1) =
        prefixWord (fun i ↦ (f i).unpair.1) n₂ := by
      refine List.ext_getElem (by simp [Nat.min_eq_left (by simpa using hn₂_le)]) fun i hi₁ hi₂ ↦ ?_
      simp
    have hW₁_all : ∀ y ∈ u₂.bitIndices,
        Nat.pair (encode (sliceWord (prefixWord f N) n₂ u₂ y (L.getD y 0).unpair.1))
          (Nat.pair y (L.getD y 0).unpair.2) ∈ W₁ := by
      intro y hy_bits
      have hy : y ∈ Finset.equivBitIndices u₂ := by simpa using hy_bits
      have hspec := (hex₁ y).choose_spec hy
      rw [hL_getD y hy, Nat.unpair_pair]
      have hslice_eq :
          sliceWord (prefixWord f N) n₂ u₂ y (g y).1 = prefixWord (fSub y) (g y).1 := by
        refine List.ext_getElem (by simp [sliceWord]) fun j hj₁ hj₂ ↦ ?_
        have hj_lt : j < (g y).1 := by simpa using hj₂
        have hidx_len : Nat.pair (Nat.pair n₂ u₂) (Nat.pair y j) < (prefixWord f N).length :=
          hbounds y hy_bits j (by rw [hL_getD y hy, Nat.unpair_pair]; exact hj_lt)
        simp only [sliceWord, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hidx_len, Option.getD_some, getElem_prefixWord, fSub]
      rw [hslice_eq]
      exact hspec.1
    refine ⟨N, u, ⟨mkCompWitness (prefixWord f N) L n₂ u₂, ?_⟩, ?_⟩
    · dsimp only [hyperCompClause, hyperCompPart1, hyperCompElemArg, hyperCompSlice, u]
      simp only [cwSigma_mk, cwList_mk, cwN₂_mk, cwU₂_mk, Nat.unpair_pair]
      exact ⟨⟨trivial, hn₂_le, by simp [L], trivial, hbounds⟩, by rwa [htake], hW₁_all⟩
    · intro w hw
      dsimp only [u, unionMask] at hw
      rw [Finset.mem_coe, finset_equivBitIndices_foldr_lor, Finset.mem_biUnion] at hw
      obtain ⟨y, hy_mem, hw_y⟩ := hw
      have hy : y ∈ Finset.equivBitIndices u₂ := by simpa using List.mem_toFinset.mp hy_mem
      rw [hL_getD y hy, Nat.unpair_pair] at hw_y
      exact ((hex₁ y).choose_spec hy).2 (Finset.mem_coe.mpr hw_y)

end HyperCompHelpers

/-- Hyper-enumeration reducibility is reflexive. -/
@[refl]
protected theorem HyperEnumerationReducible.refl (A : Set ℕ) : HyperEnumerationReducible A A :=
  hyperEnumerationReducible_of_enumerationReducible (.refl A)

/-- Implicit-argument reflexivity of `HyperEnumerationReducible`. -/
protected theorem HyperEnumerationReducible.rfl {A : Set ℕ} : HyperEnumerationReducible A A :=
  .refl A

/-- Sanchis's composition theorem (1978, Theorem 2.4): hyper-enumeration reducibility is
transitive. -/
@[trans]
theorem HyperEnumerationReducible.trans {A B C : Set ℕ}
    (hAB : HyperEnumerationReducible A B) (hBC : HyperEnumerationReducible B C) :
    HyperEnumerationReducible A C := by
  obtain ⟨W₂, hW₂, rfl⟩ := hAB
  obtain ⟨W₁, hW₁, rfl⟩ := hBC
  exact ⟨hyperCompSet W₂ W₁, rePred_hyperCompSet hW₂ hW₁, hyperEnumOp_hyperCompSet W₂ W₁ C⟩

/-- Hyper-enumeration equivalence is reflexive. -/
@[refl]
protected theorem HyperEnumerationEquiv.refl (A : Set ℕ) : HyperEnumerationEquiv A A :=
  ⟨.refl A, .refl A⟩

/-- Hyper-enumeration equivalence is symmetric. -/
@[symm]
theorem HyperEnumerationEquiv.symm {A B : Set ℕ} (h : HyperEnumerationEquiv A B) :
    HyperEnumerationEquiv B A :=
  ⟨h.2, h.1⟩

/-- Hyper-enumeration equivalence is transitive. -/
@[trans]
theorem HyperEnumerationEquiv.trans {A B C : Set ℕ}
    (hAB : HyperEnumerationEquiv A B) (hBC : HyperEnumerationEquiv B C) :
    HyperEnumerationEquiv A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

/-- `HyperEnumerationEquiv` is an equivalence relation on `Set ℕ`. -/
theorem HyperEnumerationEquiv.equivalence : Equivalence HyperEnumerationEquiv :=
  ⟨HyperEnumerationEquiv.refl, @HyperEnumerationEquiv.symm, @HyperEnumerationEquiv.trans⟩

/-- Enumeration equivalence implies hyper-enumeration equivalence (`A ≡_e B → A ≡_he B`). -/
theorem hyperEnumerationEquiv_of_enumerationEquiv {A B : Set ℕ} (hAB : EnumerationEquiv A B) :
    HyperEnumerationEquiv A B := by
  obtain ⟨h₁, h₂⟩ := enumerationEquiv_iff.mp hAB
  exact ⟨hyperEnumerationReducible_of_enumerationReducible h₁,
    hyperEnumerationReducible_of_enumerationReducible h₂⟩

/-- Enumeration equivalence implies hyper-enumeration equivalence of complements
(`A ≡_e B → Aᶜ ≡_he Bᶜ`). -/
theorem hyperEnumerationEquiv_compl_of_enumerationEquiv {A B : Set ℕ} (hAB : EnumerationEquiv A B) :
    HyperEnumerationEquiv Aᶜ Bᶜ := by
  obtain ⟨h₁, h₂⟩ := enumerationEquiv_iff.mp hAB
  exact ⟨hyperEnumerationReducible_compl_of_enumerationReducible h₁,
    hyperEnumerationReducible_compl_of_enumerationReducible h₂⟩

/-! ### Elementary inclusions and computably enumerable witnesses -/

/-- Every cototal set is hyper-cototal. -/
theorem isCototal_to_isHyperCototal {A : Set ℕ} (hA : IsCototal A) : IsHyperCototal A :=
  hyperEnumerationReducible_of_enumerationReducible hA

/-- Every cototal enumeration degree is a hyper-cototal enumeration degree. -/
theorem hasHyperCototalEDegree_of_hasCototalEDegree {A : Set ℕ} (hA : HasCototalEDegree A) :
    HasHyperCototalEDegree A :=
  let ⟨B, hAB, hB⟩ := hA
  ⟨B, hAB, isCototal_to_isHyperCototal hB⟩

/-- Every uniformly introenumerable set is introenumerable. -/
theorem isUniformlyIntroenumerable_to_isIntroenumerable {X : Set ℕ}
    (hX : IsUniformlyIntroenumerable X) : IsIntroenumerable X := by
  refine ⟨hX.1, fun Y hY hYinf ↦ ?_⟩
  obtain ⟨W, hW, h⟩ := hX.2
  rw [enumerationReducible_def]
  exact ⟨W, hW, h Y hY hYinf⟩

/-- Every uniformly introenumerable enumeration degree is an introenumerable enumeration degree. -/
theorem hasUniformlyIntroenumerableEDegree_to_hasIntroenumerableEDegree {A : Set ℕ}
    (hA : HasUniformlyIntroenumerableEDegree A) : HasIntroenumerableEDegree A :=
  let ⟨B, hAB, hB⟩ := hA
  ⟨B, hAB, isUniformlyIntroenumerable_to_isIntroenumerable hB⟩

/-- The empty set `∅` is total. -/
theorem isTotalSet_empty : IsTotalSet ∅ := by
  refine (enumerationReducible_empty_iff (A := (∅ : Set ℕ)ᶜ)).mpr ?_
  simpa using REPred.univ

/-- Every computably enumerable set is cototal. -/
theorem isCototal_of_rePred {A : Set ℕ} (hA : REPred (· ∈ A)) : IsCototal A :=
  rePred_iff_forall_enumerationReducible.mp hA Aᶜ

/-- Every infinite computably enumerable set is uniformly introenumerable. -/
theorem isUniformlyIntroenumerable_of_rePred_of_infinite {A : Set ℕ}
    (hA : REPred (· ∈ A)) (hinf : A.Infinite) : IsUniformlyIntroenumerable A := by
  let W : Set ℕ := {z : ℕ | z.unpair.2 = 0 ∧ z.unpair.1 ∈ A}
  have hW : REPred (· ∈ W) :=
    ((Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
      (Primrec.const 0)).computablePred.to_re).and
      (REPred.preimage (Primrec.fst.comp Primrec.unpair).to_comp hA)
  refine ⟨hinf, W, hW, fun Y _ _ ↦ Set.ext fun x ↦ ?_⟩
  rw [mem_enumOp]
  constructor
  · rintro ⟨_, ⟨-, hxA⟩, -⟩
    simpa using hxA
  · intro hxA
    exact ⟨0, by simp [W, hxA], by simp⟩

/-- `Set.univ : Set ℕ` is uniformly introenumerable. -/
theorem isUniformlyIntroenumerable_univ : IsUniformlyIntroenumerable (Set.univ : Set ℕ) :=
  isUniformlyIntroenumerable_of_rePred_of_infinite REPred.univ Set.infinite_univ

/-- `Set.univ : Set ℕ` is introenumerable. -/
theorem isIntroenumerable_univ : IsIntroenumerable (Set.univ : Set ℕ) :=
  isUniformlyIntroenumerable_to_isIntroenumerable isUniformlyIntroenumerable_univ

/-- The complement `Nat.Partrec.diagonalHaltingSetᶜ` of the diagonal halting set is total. -/
theorem isTotalSet_compl_diagonalHaltingSet :
    IsTotalSet _root_.Nat.Partrec.diagonalHaltingSetᶜ := by
  rw [isTotalSet_iff, compl_compl]
  exact rePred_iff_forall_enumerationReducible.mp
    PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet _

/-- `Nat.Partrec.diagonalHaltingSet` is not total, separating total sets from cototal,
hyper-cototal, and uniformly introenumerable sets. -/
theorem not_isTotalSet_diagonalHaltingSet :
    ¬ IsTotalSet _root_.Nat.Partrec.diagonalHaltingSet := by
  intro htot
  rw [isTotalSet_iff, enumerationReducible_def] at htot
  obtain ⟨W, hW, hWA⟩ := htot
  have hre : REPred (· ∈ _root_.Nat.Partrec.diagonalHaltingSetᶜ) := by
    rw [← hWA]
    exact REPred.enumOp hW PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet
  exact PaperLib.Nat.Partrec.not_rePred_compl_diagonalHaltingSet hre

/-- `Nat.Partrec.diagonalHaltingSet` is cototal. -/
theorem isCototal_diagonalHaltingSet : IsCototal _root_.Nat.Partrec.diagonalHaltingSet :=
  isCototal_of_rePred PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet

/-- `Nat.Partrec.diagonalHaltingSet` is hyper-cototal. -/
theorem isHyperCototal_diagonalHaltingSet :
    IsHyperCototal _root_.Nat.Partrec.diagonalHaltingSet :=
  isCototal_to_isHyperCototal isCototal_diagonalHaltingSet

private lemma infinite_diagonalHaltingSet : _root_.Nat.Partrec.diagonalHaltingSet.Infinite := by
  obtain ⟨g, _, hg_mono, hg_eval⟩ :=
    PaperLib.Nat.Partrec.Code.exists_strictMono_encode_computable_eq_eval
      (Computable.const Code.id)
  refine Set.infinite_of_injective_forall_mem hg_mono.injective fun n ↦ ?_
  rw [diagonalHaltingSet_eq_setOf_mem_ceSet, Set.mem_ofPred_eq, mem_ceSet,
    ofNat_encode, hg_eval n, Code.eval_id]
  exact Part.some_dom _

/-- `Nat.Partrec.diagonalHaltingSet` is uniformly introenumerable. -/
theorem isUniformlyIntroenumerable_diagonalHaltingSet :
    IsUniformlyIntroenumerable _root_.Nat.Partrec.diagonalHaltingSet :=
  isUniformlyIntroenumerable_of_rePred_of_infinite
    PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet infinite_diagonalHaltingSet

/-- `Nat.Partrec.diagonalHaltingSet` is introenumerable. -/
theorem isIntroenumerable_diagonalHaltingSet :
    IsIntroenumerable _root_.Nat.Partrec.diagonalHaltingSet :=
  isUniformlyIntroenumerable_to_isIntroenumerable isUniformlyIntroenumerable_diagonalHaltingSet

end PaperLib.Computability

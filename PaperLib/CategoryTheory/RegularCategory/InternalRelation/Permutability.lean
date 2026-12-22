/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveEpi.Descent
public import PaperLib.CategoryTheory.RegularCategory.InternalRelation.Composition

/-!
# Iterated Alternating Composition, $n$-Permutable Categories, and Gumm Categories

This module develops the Carboni--Kelly--Pedicchio theory of iterated alternating relational
composition and $n$-permutable regular categories together with Gumm's shifting lemma, the Goursat
to Gumm implication, and positive and negative categorical witnesses. All results are proved under
standard Lean axioms.

1. Iterated alternating composition `altRelComp R S n : Subobject (A ⨯ A)` in a regular category,
   parity-indexed right recurrences, opposite-relation involutions, monotonicity, reflexivity and
   equivalence-relation closure bounds, regular functor preservation, and `(n + 1)`-chains.
2. `n`-permutable (`IsPermutableCategory`), Mal'tsev (`IsRegularMaltsevCategory`), and Goursat
   (`IsGoursatCategory`) regular categories, the Carboni--Kelly--Pedicchio characterization and
   hierarchy, and the equivalence-relation join `IsPermutableCategory.eqRelJoin` and lattice
   `IsPermutableCategory.eqRelLattice`.
3. Gumm categories (`IsGummCategory`), their regular relational characterization
   `isGummCategory_iff_rel`, and the theorem that every Goursat and Mal'tsev regular category is a
   Gumm category (`IsPermutableCategory.isGummCategory_of_three`).
4. Group permutability (`GrpCat.isRegularMaltsevCategory`, `GrpCat.isGoursatCategory`,
   `GrpCat.isPermutableCategory`, `GrpCat.isGummCategory`), regularity of `Type u`
   (`CategoryTheory.Types.instRegular`), failure of `n`-permutability (`n ≥ 2`) and Gumm's
   shifting lemma in `Type u`, and `3`-permutability on finite sets of cardinality at most `3`.

## Main definitions

- `CategoryTheory.altRelComp`: `n`-fold iterated alternating composition `(R, S)_n` of internal
  binary relations.
- `CategoryTheory.IsPermutableCategory`, `CategoryTheory.IsRegularMaltsevCategory`,
  `CategoryTheory.IsGoursatCategory`: `n`-permutable, Mal'tsev (`n = 2`), and Goursat (`n = 3`)
  regular categories.
- `CategoryTheory.IsPermutableCategory.eqRelJoin`,
  `CategoryTheory.IsPermutableCategory.eqRelLattice`: equivalence-relation join formula and
  lattice structure on `EqRel A` in an `n`-permutable regular category (`2 ≤ n`).
- `CategoryTheory.IsGummCategory`: categories satisfying Gumm's shifting lemma.

## Main results

- `CategoryTheory.altRelComp_succ_of_even`, `CategoryTheory.altRelComp_succ_of_odd`,
  `CategoryTheory.opRel_altRelComp_of_odd`, `CategoryTheory.opRel_altRelComp_of_even`,
  `CategoryTheory.Functor.mapRel_altRelComp`, `CategoryTheory.relates_altRelComp_iff_chain`:
  right recurrences, opposite-relation involution, regular functor preservation, and generalized
  `(n + 1)`-chain characterization.
- `CategoryTheory.isPermutableCategory_iff_forall_isEquivRel`,
  `CategoryTheory.IsPermutableCategory.altRelComp_eq_of_ge`,
  `CategoryTheory.IsPermutableCategory.mono`, `CategoryTheory.IsPermutableCategory.isLUB_eqRelJoin`,
  `CategoryTheory.EqRel.map_eqRelJoin`: the Carboni--Kelly--Pedicchio characterization,
  stabilization hierarchy, and functorial equivalence-relation join lattice.
- `CategoryTheory.isGummCategory_iff_rel`,
  `CategoryTheory.IsPermutableCategory.isGummCategory_of_three`,
  `CategoryTheory.IsGoursatCategory.isGummCategory`,
  `CategoryTheory.IsRegularMaltsevCategory.isGummCategory`: relational characterization of Gumm
  regular categories and the Goursat-implies-Gumm theorem.
- `GrpCat.isRegularMaltsevCategory`, `GrpCat.isPermutableCategory`, `GrpCat.isGummCategory`,
  `CategoryTheory.not_isPermutableCategory_type`, `CategoryTheory.not_isGummCategory_type`,
  `CategoryTheory.altRelComp_three_comm_of_card_le_three`: positive group and negative finite-set
  witnesses.

## References

- A. Carboni, G. M. Kelly, and M. C. Pedicchio, *Some remarks on Maltsev and Goursat categories*,
  Appl. Categ. Structures **1** (1993), no. 4, 385–421, doi:10.1007/bf00872942.
- H. P. Gumm, *Geometrical methods in congruence modular algebras*, Mem. Amer. Math. Soc. **45**
  (1983), no. 286, doi:10.1090/memo/0286.
- F. Borceux and D. Bourn, *Mal'cev, Protomodular, Homological and Semi-Abelian Categories*,
  Mathematics and Its Applications 566, Kluwer Academic Publishers, Dordrecht, 2004,
  doi:10.1007/978-1-4020-1962-3.
- F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Encyclopedia
  of Mathematics and its Applications 51, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525865.
* Michael Hoefnagel, Diana Rodelo, *Categorical aspects of congruence distributivity*,
  arXiv:2401.05325 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open scoped CategoryTheory.InternalRelation PaperLib.CategoryTheory

namespace CategoryTheory
universe v₂ u₂ v₁ u₁ v u

section AlternatingComposition
variable {C : Type u} [Category.{v} C] [Regular C]

/-- The `n`-fold iterated alternating relational composition `(R, S)_n : Subobject (A ⨯ A)` of
internal binary relations `R, S : Subobject (A ⨯ A)` in a regular category `C`, defined by
`(R, S)_0 = diagRel A` and `(R, S)_{n+1} = relComp R (S, R)_n`. -/
@[expose] noncomputable def altRelComp {A : C} (R S : Subobject (A ⨯ A)) :
    ℕ → Subobject (A ⨯ A)
  | 0 => diagRel A
  | n + 1 => relComp R (altRelComp S R n)

/-- Base case of `altRelComp`: `altRelComp R S 0 = diagRel A`. -/
@[simp, grind =] lemma altRelComp_zero {A : C} (R S : Subobject (A ⨯ A)) :
    altRelComp R S 0 = diagRel A := rfl

/-- Defining left recurrence of `altRelComp`:
`altRelComp R S (n + 1) = relComp R (altRelComp S R n)`. -/
lemma altRelComp_succ_left {A : C} (R S : Subobject (A ⨯ A)) (n : ℕ) :
    altRelComp R S (n + 1) = relComp R (altRelComp S R n) := rfl

/-- First iterate of `altRelComp`: `altRelComp R S 1 = R`. -/
@[simp, grind =] lemma altRelComp_one {A : C} (R S : Subobject (A ⨯ A)) :
    altRelComp R S 1 = R := by rw [altRelComp_succ_left, altRelComp_zero, relComp_diagRel]

/-- Second iterate of `altRelComp`: `altRelComp R S 2 = relComp R S`. -/
lemma altRelComp_two {A : C} (R S : Subobject (A ⨯ A)) : altRelComp R S 2 = relComp R S := by
  rw [altRelComp_succ_left, altRelComp_one]

/-- Third iterate of `altRelComp`: `altRelComp R S 3 = relComp (relComp R S) R`. -/
lemma altRelComp_three {A : C} (R S : Subobject (A ⨯ A)) :
    altRelComp R S 3 = relComp (relComp R S) R := by
  rw [altRelComp_succ_left, altRelComp_two, relComp_assoc]

private lemma altRelComp_succ_right_aux {A : C} :
    ∀ (j : ℕ) (R S : Subobject (A ⨯ A)),
      (Even j → altRelComp R S (j + 1) = relComp (altRelComp R S j) R) ∧
        (Odd j → altRelComp R S (j + 1) = relComp (altRelComp R S j) S)
  | 0, R, S => ⟨fun _ ↦ by rw [altRelComp_one, altRelComp_zero, diagRel_relComp],
      fun h ↦ absurd h (by simp)⟩
  | j + 1, R, S => by
      refine ⟨fun hj1 ↦ ?_, fun hj1 ↦ ?_⟩
      · have hj : Odd j := Nat.even_add_one.mp hj1 |> Nat.not_even_iff_odd.mp
        rw [altRelComp_succ_left, (altRelComp_succ_right_aux j S R).2 hj, ← relComp_assoc,
          ← altRelComp_succ_left]
      · have hj : Even j := (Nat.even_or_odd j).resolve_right fun h ↦
          Nat.not_even_iff_odd.mpr hj1 (h.add_odd odd_one)
        rw [altRelComp_succ_left, (altRelComp_succ_right_aux j S R).1 hj, ← relComp_assoc,
          ← altRelComp_succ_left]

/-- Right recurrence of `altRelComp` at even indices: if `Even j`, then
`altRelComp R S (j + 1) = relComp (altRelComp R S j) R`. -/
theorem altRelComp_succ_of_even {A : C} (R S : Subobject (A ⨯ A)) {j : ℕ} (hj : Even j) :
    altRelComp R S (j + 1) = relComp (altRelComp R S j) R :=
  (altRelComp_succ_right_aux j R S).1 hj

/-- Right recurrence of `altRelComp` at odd indices: if `Odd j`, then
`altRelComp R S (j + 1) = relComp (altRelComp R S j) S`. -/
theorem altRelComp_succ_of_odd {A : C} (R S : Subobject (A ⨯ A)) {j : ℕ} (hj : Odd j) :
    altRelComp R S (j + 1) = relComp (altRelComp R S j) S :=
  (altRelComp_succ_right_aux j R S).2 hj

private lemma altRelComp_succ_ite {A : C} (R S : Subobject (A ⨯ A)) (n : ℕ) :
    altRelComp R S (n + 1) = relComp (altRelComp R S n) (if Even n then R else S) := by
  rcases Nat.even_or_odd n with hn | hn
  · simp only [hn, ↓reduceIte, altRelComp_succ_of_even R S hn]
  · simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte, altRelComp_succ_of_odd R S hn]

private lemma opRel_altRelComp_aux {A : C} :
    ∀ (n : ℕ) (R S : Subobject (A ⨯ A)),
      (Even n → opRel (altRelComp R S n) = altRelComp (opRel S) (opRel R) n) ∧
        (Odd n → opRel (altRelComp R S n) = altRelComp (opRel R) (opRel S) n)
  | 0, _, _ => ⟨fun _ ↦ by simp, fun h ↦ absurd h (by simp)⟩
  | n + 1, R, S => by
      refine ⟨fun hn1 ↦ ?_, fun hn1 ↦ ?_⟩
      · have hn : Odd n := Nat.even_add_one.mp hn1 |> Nat.not_even_iff_odd.mp
        rw [altRelComp_succ_left, opRel_relComp, (opRel_altRelComp_aux n S R).2 hn,
          ← altRelComp_succ_of_odd (opRel S) (opRel R) hn]
      · have hn : Even n := (Nat.even_or_odd n).resolve_right fun h ↦
          Nat.not_even_iff_odd.mpr hn1 (h.add_odd odd_one)
        rw [altRelComp_succ_left, opRel_relComp, (opRel_altRelComp_aux n S R).1 hn,
          ← altRelComp_succ_of_even (opRel R) (opRel S) hn]

/-- Opposite of `altRelComp` at odd indices: if `Odd n`, then
`opRel (altRelComp R S n) = altRelComp (opRel R) (opRel S) n`. -/
theorem opRel_altRelComp_of_odd {A : C} (R S : Subobject (A ⨯ A)) {n : ℕ} (hn : Odd n) :
    opRel (altRelComp R S n) = altRelComp (opRel R) (opRel S) n :=
  (opRel_altRelComp_aux n R S).2 hn

/-- Opposite of `altRelComp` at even indices: if `Even n`, then
`opRel (altRelComp R S n) = altRelComp (opRel S) (opRel R) n`. -/
theorem opRel_altRelComp_of_even {A : C} (R S : Subobject (A ⨯ A)) {n : ℕ} (hn : Even n) :
    opRel (altRelComp R S n) = altRelComp (opRel S) (opRel R) n :=
  (opRel_altRelComp_aux n R S).1 hn

/-- If `R` and `S` are symmetric and `Odd n`, then `opRel (altRelComp R S n) = altRelComp R S n`. -/
lemma IsSymmRel.opRel_altRelComp_of_odd {A : C} {R S : Subobject (A ⨯ A)}
    (hR : IsSymmRel R) (hS : IsSymmRel S) {n : ℕ} (hn : Odd n) :
    CategoryTheory.opRel (altRelComp R S n) = altRelComp R S n := by
  rw [CategoryTheory.opRel_altRelComp_of_odd R S hn, hR.opRel_eq, hS.opRel_eq]

/-- If `R` and `S` are symmetric and `Even n`, then
`opRel (altRelComp R S n) = altRelComp S R n`. -/
lemma IsSymmRel.opRel_altRelComp_of_even {A : C} {R S : Subobject (A ⨯ A)}
    (hR : IsSymmRel R) (hS : IsSymmRel S) {n : ℕ} (hn : Even n) :
    CategoryTheory.opRel (altRelComp R S n) = altRelComp S R n := by
  rw [CategoryTheory.opRel_altRelComp_of_even R S hn, hR.opRel_eq, hS.opRel_eq]

/-- For symmetric binary relations `R` and `S` and odd `n`, `altRelComp R S n` is symmetric. -/
lemma IsSymmRel.altRelComp_of_odd {A : C} {R S : Subobject (A ⨯ A)}
    (hR : IsSymmRel R) (hS : IsSymmRel S) {n : ℕ} (hn : Odd n) :
    IsSymmRel (altRelComp R S n) := by
  rw [isSymmRel_iff, hR.opRel_altRelComp_of_odd hS hn]

/-- Monotonicity of `altRelComp` in both binary-relation arguments. -/
lemma altRelComp_mono {A : C} {R R' S S' : Subobject (A ⨯ A)}
    (hR : R ≤ R') (hS : S ≤ S') : ∀ n : ℕ, altRelComp R S n ≤ altRelComp R' S' n
  | 0 => le_rfl
  | n + 1 => by
      rw [altRelComp_succ_left, altRelComp_succ_left]
      exact relComp_mono hR (altRelComp_mono hS hR n)

/-- Iterated alternating composition preserves reflexivity of binary relations. -/
lemma IsReflRel.altRelComp {A : C} {R S : Subobject (A ⨯ A)}
    (hR : IsReflRel R) (hS : IsReflRel S) : ∀ n : ℕ, IsReflRel (CategoryTheory.altRelComp R S n)
  | 0 => isReflRel_diagRel A
  | n + 1 => by rw [altRelComp_succ_left]; exact hR.relComp (hS.altRelComp hR n)

/-- When `R` is reflexive, `altRelComp S R m ≤ altRelComp R S (m + 1)`. -/
lemma altRelComp_swap_le_succ {A : C} {R S : Subobject (A ⨯ A)} (hR : IsReflRel R) (m : ℕ) :
    altRelComp S R m ≤ altRelComp R S (m + 1) := by
  rw [altRelComp_succ_left]; exact le_relComp_of_isReflRel_left hR (altRelComp S R m)

/-- When `R` and `S` are reflexive, `altRelComp R S j ≤ altRelComp R S (j + 1)`. -/
lemma altRelComp_le_succ {A : C} {R S : Subobject (A ⨯ A)}
    (hR : IsReflRel R) (hS : IsReflRel S) (j : ℕ) :
    altRelComp R S j ≤ altRelComp R S (j + 1) := by
  rcases Nat.even_or_odd j with hj | hj
  · rw [altRelComp_succ_of_even R S hj]; exact le_relComp_of_isReflRel_right _ hR
  · rw [altRelComp_succ_of_odd R S hj]; exact le_relComp_of_isReflRel_right _ hS

/-- Monotonicity of `altRelComp R S` in the iteration index when `R` and `S` are reflexive. -/
lemma altRelComp_mono_nat {A : C} {R S : Subobject (A ⨯ A)} {m k : ℕ}
    (hmk : m ≤ k) (hR : IsReflRel R) (hS : IsReflRel S) :
    altRelComp R S m ≤ altRelComp R S k := by
  induction hmk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (altRelComp_le_succ hR hS _)

/-- When `R` and `S` are reflexive and `1 ≤ n`, `R ≤ altRelComp R S n`. -/
lemma le_altRelComp_left {A : C} {R S : Subobject (A ⨯ A)} {n : ℕ}
    (hn : 1 ≤ n) (hR : IsReflRel R) (hS : IsReflRel S) : R ≤ altRelComp R S n :=
  (altRelComp_one R S).symm.trans_le (altRelComp_mono_nat hn hR hS)

/-- When `R` and `S` are reflexive and `2 ≤ n`, `S ≤ altRelComp R S n`. -/
lemma le_altRelComp_right {A : C} {R S : Subobject (A ⨯ A)} {n : ℕ}
    (hn : 2 ≤ n) (hR : IsReflRel R) (hS : IsReflRel S) : S ≤ altRelComp R S n :=
  (le_relComp_of_isReflRel_left hR S).trans
    ((altRelComp_two R S).symm.trans_le (altRelComp_mono_nat hn hR hS))

/-- Any internal equivalence relation `T` bounding `R` and `S` above also bounds
`altRelComp R S n` for every `n : ℕ`. -/
lemma altRelComp_le_of_isEquivRel {A : C} {R S T : Subobject (A ⨯ A)}
    (hT : IsEquivRel T) (hR : R ≤ T) (hS : S ≤ T) : ∀ n : ℕ, altRelComp R S n ≤ T
  | 0 => (isReflRel_iff_diagRel_le T).mp hT.isRefl
  | n + 1 => by
      rw [altRelComp_succ_left]
      exact (relComp_mono hR (altRelComp_le_of_isEquivRel hT hS hR n)).trans_eq hT.relComp_self

/-- Idempotence of `altRelComp` on an internal equivalence relation `T` for `1 ≤ n`. -/
lemma altRelComp_self_of_isEquivRel {A : C} {T : Subobject (A ⨯ A)}
    (hT : IsEquivRel T) {n : ℕ} (hn : 1 ≤ n) : altRelComp T T n = T :=
  le_antisymm (altRelComp_le_of_isEquivRel hT le_rfl le_rfl n)
    (le_altRelComp_left hn hT.isRefl hT.isRefl)

/-- Every regular functor `F : C ⥤ E` preserves iterated alternating relational composition:
`F.mapRel (altRelComp R S n) = altRelComp (F.mapRel R) (F.mapRel S) n`. -/
theorem Functor.mapRel_altRelComp {A : C} {E : Type u₁} [Category.{v₁} E] [Regular E]
    (F : C ⥤ E) [PreservesFiniteLimits F]
    (hF : ∀ ⦃U V : C⦄ (e : U ⟶ V), IsRegularEpi e → IsRegularEpi (F.map e))
    (R S : Subobject (A ⨯ A)) :
    ∀ n : ℕ, F.mapRel (altRelComp R S n) = altRelComp (F.mapRel R) (F.mapRel S) n
  | 0 => by simp
  | n + 1 => by
      rw [altRelComp_succ_left, F.mapRel_relComp hF, F.mapRel_altRelComp hF S R n,
        altRelComp_succ_left]

/-- Evaluation at `d : D` commutes with `altRelComp` in `D ⥤ C` when `C` is regular. -/
@[simp] lemma evaluation_obj_mapRel_altRelComp {D : Type u₂} [Category.{v₂} D]
    (d : D) {G : D ⥤ C} (R S : Subobject (G ⨯ G)) (n : ℕ) :
    ((evaluation D C).obj d).mapRel (altRelComp R S n) =
      altRelComp (((evaluation D C).obj d).mapRel R) (((evaluation D C).obj d).mapRel S) n :=
  Functor.mapRel_altRelComp ((evaluation D C).obj d)
    (fun _ _ e he ↦ (NatTrans.isRegularEpi_iff_app e).mp he d) R S n

/-- Direct chain builder for `altRelComp`: an `(n + 1)`-chain `w : Fin (n + 1) → (W ⟶ A)` whose
even steps satisfy `Relates R` and whose odd steps satisfy `Relates S` witnesses
`Relates (altRelComp R S n) (w 0) (w (Fin.last n))` at the same stage `W`. -/
lemma Relates.of_altRelComp_chain {A W : C} {R S : Subobject (A ⨯ A)} :
    ∀ {n : ℕ} (w : Fin (n + 1) → (W ⟶ A)),
      (∀ k : Fin n,
        if Even k.val then Relates R (w k.castSucc) (w k.succ)
        else Relates S (w k.castSucc) (w k.succ)) →
      Relates (altRelComp R S n) (w 0) (w (Fin.last n))
  | 0, w, _ => by
      have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [hlast, altRelComp_zero]; exact isReflRel_diagRel A (w 0)
  | n + 1, w, hStep => by
      have ih : Relates (altRelComp R S n) (w 0) (w (Fin.last n).castSucc) := by
        have h0 : (fun i : Fin (n + 1) ↦ w i.castSucc) 0 = w 0 := rfl
        rw [← h0]; refine Relates.of_altRelComp_chain (fun i ↦ w i.castSucc) fun k ↦ ?_
        simpa only [Fin.val_castSucc, Fin.succ_castSucc] using hStep k.castSucc
      have hLast := hStep (Fin.last n)
      simp only [Fin.val_last, Fin.succ_last] at hLast
      rw [altRelComp_succ_ite R S n]
      by_cases hn : Even n <;> simp only [hn, ↓reduceIte] at hLast ⊢ <;> exact ih.relComp hLast

/-- Generalized-element `(n + 1)`-chain characterization of `altRelComp`:
`Relates (altRelComp R S n) x y` holds at stage `W` if and only if there exist a regular
epimorphism `e : E ⟶ W` and a chain `w : Fin (n + 1) → (E ⟶ A)` from `e ≫ x` to `e ≫ y`
alternating between `R` (at even indices) and `S` (at odd indices). -/
theorem relates_altRelComp_iff_chain {A W : C} (R S : Subobject (A ⨯ A)) (n : ℕ)
    (x y : W ⟶ A) :
    Relates (altRelComp R S n) x y ↔
      ∃ (E : C) (e : E ⟶ W) (_ : IsRegularEpi e) (w : Fin (n + 1) → (E ⟶ A)),
        w 0 = e ≫ x ∧ w (Fin.last n) = e ≫ y ∧
          ∀ k : Fin n,
            if Even k.val then Relates R (w k.castSucc) (w k.succ)
            else Relates S (w k.castSucc) (w k.succ) := by
  refine ⟨?_, fun ⟨E, e, he, w, hw0, hwn, hStep⟩ ↦ ?_⟩
  · induction n generalizing W x y with
    | zero =>
        intro hxy; rw [altRelComp_zero, relates_diagRel_iff] at hxy
        exact ⟨W, 𝟙 W, inferInstance, fun _ ↦ x, (id_comp x).symm,
          by rw [hxy, id_comp], fun k ↦ k.elim0⟩
    | succ n ih =>
        intro hxy
        let U : Subobject (A ⨯ A) := if Even n then R else S
        rw [altRelComp_succ_ite R S n] at hxy
        obtain ⟨E₁, e₁, he₁, z, hxz, hzy⟩ := (relates_relComp_iff _ U x y).mp hxy
        obtain ⟨E₂, e₂, he₂, w₀, hw₀_zero, hw₀_last, hw₀_step⟩ := ih (e₁ ≫ x) z hxz
        have : IsRegularEpi e₁ := he₁; have : IsRegularEpi e₂ := he₂
        let w : Fin (n + 2) → (E₂ ⟶ A) := Fin.lastCases (e₂ ≫ e₁ ≫ y) w₀
        have hw0 : w 0 = (e₂ ≫ e₁) ≫ x := by
          change Fin.lastCases (e₂ ≫ e₁ ≫ y) w₀ (0 : Fin (n + 1)).castSucc = (e₂ ≫ e₁) ≫ x
          rw [Fin.lastCases_castSucc, hw₀_zero, assoc]
        refine ⟨E₂, e₂ ≫ e₁, Regular.isRegularEpi_comp e₂ e₁, w, hw0,
          by simp only [w, Fin.lastCases_last, assoc], Fin.lastCases ?_ fun j ↦ ?_⟩
        · simp only [w, Fin.val_last, Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last,
            hw₀_last]
          have hzy' : Relates U (e₂ ≫ z) (e₂ ≫ e₁ ≫ y) := hzy.precomp e₂
          split_ifs with hn <;> simpa only [U, hn, ↓reduceIte] using hzy'
        · simp only [w, Fin.val_castSucc, Fin.lastCases_castSucc, ← Fin.castSucc_succ]
          exact hw₀_step j
  · have : IsRegularEpi e := he
    have hchain := Relates.of_altRelComp_chain w hStep
    rw [hw0, hwn] at hchain
    exact (relates_comp_iff_of_isRegularEpi (altRelComp R S n) e x y).mp hchain

end AlternatingComposition

section PermutableCategories
variable (C : Type u) [Category.{v} C] [Regular C]

/-- A regular category `C` is `n`-permutable if
`altRelComp R.rel S.rel n = altRelComp S.rel R.rel n` holds for every object `A : C` and all
internal equivalence relations `R, S : EqRel A`. -/
@[expose] def IsPermutableCategory (n : ℕ) : Prop :=
  ∀ (A : C) (R S : EqRel A), altRelComp R.rel S.rel n = altRelComp S.rel R.rel n

/-- Definitional unfolding of `CategoryTheory.IsPermutableCategory`. -/
lemma isPermutableCategory_def (n : ℕ) :
    IsPermutableCategory C n =
      ∀ (A : C) (R S : EqRel A), altRelComp R.rel S.rel n = altRelComp S.rel R.rel n := rfl

/-- Characterization of `IsPermutableCategory C n`. -/
@[grind =] lemma isPermutableCategory_iff (n : ℕ) :
    IsPermutableCategory C n ↔
      ∀ (A : C) (R S : EqRel A), altRelComp R.rel S.rel n = altRelComp S.rel R.rel n := Iff.rfl

/-- A regular category `C` is a Mal'tsev regular category if it is `2`-permutable
(`relComp R.rel S.rel = relComp S.rel R.rel` for all `R, S : EqRel A`). -/
@[expose] def IsRegularMaltsevCategory : Prop := IsPermutableCategory C 2

/-- Definitional unfolding of `CategoryTheory.IsRegularMaltsevCategory`. -/
lemma isRegularMaltsevCategory_def :
    IsRegularMaltsevCategory C = IsPermutableCategory C 2 := rfl

/-- A regular category `C` is a Mal'tsev regular category if and only if every pair of internal
equivalence relations on the same object permutes under relational composition. -/
@[grind =] lemma isRegularMaltsevCategory_iff :
    IsRegularMaltsevCategory C ↔
      ∀ (A : C) (R S : EqRel A), relComp R.rel S.rel = relComp S.rel R.rel := by
  simp only [isRegularMaltsevCategory_def, isPermutableCategory_iff, altRelComp_two]

/-- A regular category `C` is a Goursat regular category if it is `3`-permutable
(`R ∘ S ∘ R = S ∘ R ∘ S` for all `R, S : EqRel A`). -/
@[expose] def IsGoursatCategory : Prop := IsPermutableCategory C 3

/-- Definitional unfolding of `CategoryTheory.IsGoursatCategory`. -/
lemma isGoursatCategory_def : IsGoursatCategory C = IsPermutableCategory C 3 := rfl

/-- A regular category `C` is Goursat if and only if every pair of internal equivalence relations
on the same object satisfies `relComp (relComp R.rel S.rel) R.rel =
relComp (relComp S.rel R.rel) S.rel`. -/
@[grind =] lemma isGoursatCategory_iff :
    IsGoursatCategory C ↔
      ∀ (A : C) (R S : EqRel A),
        relComp (relComp R.rel S.rel) R.rel = relComp (relComp S.rel R.rel) S.rel := by
  simp only [isGoursatCategory_def, isPermutableCategory_iff, altRelComp_three]

variable {C}

private lemma altRelComp_succ_eq_of_comm {n : ℕ} (hn : 2 ≤ n) (hC : IsPermutableCategory C n)
    {A : C} (R S : EqRel A) : altRelComp R.rel S.rel (n + 1) = altRelComp R.rel S.rel n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  calc altRelComp R.rel S.rel (m + 2 + 1)
    _ = relComp R.rel (altRelComp R.rel S.rel (m + 2)) := by
          rw [altRelComp_succ_left, hC A S R]
    _ = relComp (relComp R.rel R.rel) (altRelComp S.rel R.rel (m + 1)) :=
          (relComp_assoc R.rel R.rel (altRelComp S.rel R.rel (m + 1))).symm
    _ = altRelComp R.rel S.rel (m + 2) := by rw [R.relComp_self]; rfl

private lemma altRelComp_relComp_left_of_comm {n : ℕ} (hn : 2 ≤ n)
    (hC : IsPermutableCategory C n) {A : C} (R S : EqRel A) :
    relComp (altRelComp R.rel S.rel n) R.rel = altRelComp R.rel S.rel n := by
  rcases Nat.even_or_odd n with hpar | hpar
  · exact (altRelComp_succ_of_even R.rel S.rel hpar).symm.trans
      (altRelComp_succ_eq_of_comm hn hC R S)
  · exact (congrArg (relComp · R.rel) (hC A R S)).trans
      ((altRelComp_succ_of_odd S.rel R.rel hpar).symm.trans
        ((altRelComp_succ_eq_of_comm hn hC S R).trans (hC A S R)))

/-- Stabilization of iterated alternating composition in an `n`-permutable regular category
(`2 ≤ n`): for every `k ≥ n` and all `R, S : EqRel A`,
`altRelComp R.rel S.rel k = altRelComp R.rel S.rel n`. -/
theorem IsPermutableCategory.altRelComp_eq_of_ge {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k)
    (hC : IsPermutableCategory C n) {A : C} (R S : EqRel A) :
    altRelComp R.rel S.rel k = altRelComp R.rel S.rel n := by
  suffices ∀ j : ℕ, n ≤ j → IsPermutableCategory C j ∧
      ∀ (B : C) (U V : EqRel B), altRelComp U.rel V.rel j = altRelComp U.rel V.rel n from
    (this k hnk).2 A R S
  intro j hj; induction hj with
  | refl => exact ⟨hC, fun _ _ _ ↦ rfl⟩
  | @step m hnm ih =>
      have hstep : ∀ (B : C) (U V : EqRel B),
          altRelComp U.rel V.rel (m + 1) = altRelComp U.rel V.rel n := fun B U V ↦
        (altRelComp_succ_eq_of_comm (hn.trans hnm) ih.1 U V).trans (ih.2 B U V)
      exact ⟨fun B U V ↦ (hstep B U V).trans ((hC B U V).trans (hstep B V U).symm), hstep⟩

/-- Monotonicity of `n`-permutability in `n`: if `C` is `n`-permutable with `2 ≤ n` and `n ≤ k`,
then `C` is `k`-permutable. -/
theorem IsPermutableCategory.mono {n k : ℕ} (hn : 2 ≤ n) (hnk : n ≤ k)
    (hC : IsPermutableCategory C n) : IsPermutableCategory C k := fun A R S ↦ by
  rw [hC.altRelComp_eq_of_ge hn hnk R S, hC.altRelComp_eq_of_ge hn hnk S R, hC A R S]

/-- Every Mal'tsev (`2`-permutable) regular category is Goursat (`3`-permutable). -/
lemma IsRegularMaltsevCategory.isGoursatCategory (hC : IsRegularMaltsevCategory C) :
    IsGoursatCategory C :=
  hC.mono le_rfl (by omega)

/-- In an `n`-permutable regular category (`2 ≤ n`), `altRelComp R.rel S.rel n` is an internal
equivalence relation on `A` for all `R, S : EqRel A`. -/
theorem IsPermutableCategory.isEquivRel_altRelComp {n : ℕ} (hn : 2 ≤ n)
    (hC : IsPermutableCategory C n) {A : C} (R S : EqRel A) :
    IsEquivRel (altRelComp R.rel S.rel n) := by
  let J := altRelComp R.rel S.rel n
  have hsymm : IsSymmRel J := by
    rcases Nat.even_or_odd n with hpar | hpar
    · rw [isSymmRel_iff, R.isSymm.opRel_altRelComp_of_even S.isSymm hpar, hC A S R]
    · exact R.isSymm.altRelComp_of_odd S.isSymm hpar
  have hJR : relComp J R.rel = J := altRelComp_relComp_left_of_comm hn hC R S
  have hJS : relComp J S.rel = J :=
    (congrArg (relComp · S.rel) (hC A R S)).trans
      ((altRelComp_relComp_left_of_comm hn hC S R).trans (hC A S R))
  have habsorb : ∀ m : ℕ,
      relComp J (altRelComp R.rel S.rel m) = J ∧ relComp J (altRelComp S.rel R.rel m) = J := by
    intro m; induction m with
    | zero => exact ⟨by simp, by simp⟩
    | succ m ih => exact ⟨by rw [altRelComp_succ_left, ← relComp_assoc, hJR, ih.2],
        by rw [altRelComp_succ_left, ← relComp_assoc, hJS, ih.1]⟩
  exact ⟨R.isRefl.altRelComp S.isRefl n, hsymm,
    (isTransRel_iff_relComp_le J).mpr (habsorb n).1.le⟩

/-- **Carboni--Kelly--Pedicchio Theorem**: for `2 ≤ n`, a regular category `C` is `n`-permutable if
and only if `altRelComp R.rel S.rel n` is an internal equivalence relation for every `A : C` and all
`R, S : EqRel A`. -/
theorem isPermutableCategory_iff_forall_isEquivRel {n : ℕ} (hn : 2 ≤ n) :
    IsPermutableCategory C n ↔
      ∀ (A : C) (R S : EqRel A), IsEquivRel (altRelComp R.rel S.rel n) := by
  refine ⟨fun hC A R S ↦ hC.isEquivRel_altRelComp hn R S, fun H A R S ↦ ?_⟩
  have hle : ∀ U V : EqRel A, altRelComp V.rel U.rel n ≤ altRelComp U.rel V.rel n := fun U V ↦
    altRelComp_le_of_isEquivRel (H A U V)
      (le_altRelComp_right hn U.isRefl V.isRefl)
      (le_altRelComp_left (by omega) U.isRefl V.isRefl) n
  exact le_antisymm (hle S R) (hle R S)

section JoinLattice
variable {n : ℕ} (hn : 2 ≤ n) (hC : IsPermutableCategory C n)

/-- Bundled join `R ⊔ S = altRelComp R.rel S.rel n` in `EqRel A` for an `n`-permutable regular
category `C` (`2 ≤ n`). -/
@[expose] noncomputable def IsPermutableCategory.eqRelJoin {A : C} (R S : EqRel A) : EqRel A :=
  ⟨altRelComp R.rel S.rel n, hC.isEquivRel_altRelComp hn R S⟩

/-- Definitional unfolding of `CategoryTheory.IsPermutableCategory.eqRelJoin`. -/
lemma IsPermutableCategory.eqRelJoin_def {A : C} (R S : EqRel A) :
    hC.eqRelJoin hn R S = ⟨altRelComp R.rel S.rel n, hC.isEquivRel_altRelComp hn R S⟩ := rfl

/-- The underlying binary relation of `hC.eqRelJoin hn R S` is `altRelComp R.rel S.rel n`. -/
@[simp, grind =] lemma IsPermutableCategory.eqRelJoin_rel {A : C} (R S : EqRel A) :
    (hC.eqRelJoin hn R S).rel = altRelComp R.rel S.rel n := rfl

/-- Left upper-bound property `R ≤ hC.eqRelJoin hn R S` in `EqRel A`. -/
lemma IsPermutableCategory.le_eqRelJoin_left {A : C} (R S : EqRel A) :
    R ≤ hC.eqRelJoin hn R S := EqRel.le_def.mpr (le_altRelComp_left (by omega) R.isRefl S.isRefl)

/-- Right upper-bound property `S ≤ hC.eqRelJoin hn R S` in `EqRel A`. -/
lemma IsPermutableCategory.le_eqRelJoin_right {A : C} (R S : EqRel A) :
    S ≤ hC.eqRelJoin hn R S := EqRel.le_def.mpr (le_altRelComp_right hn R.isRefl S.isRefl)

/-- Least-upper-bound universal property of `hC.eqRelJoin hn R S` in `EqRel A`. -/
lemma IsPermutableCategory.eqRelJoin_le {A : C} {R S T : EqRel A}
    (hR : R ≤ T) (hS : S ≤ T) : hC.eqRelJoin hn R S ≤ T :=
  EqRel.le_def.mpr (altRelComp_le_of_isEquivRel T.isEquiv hR hS n)

/-- Universal property of `hC.eqRelJoin hn R S` as an equivalence. -/
lemma IsPermutableCategory.eqRelJoin_le_iff {A : C} (R S T : EqRel A) :
    hC.eqRelJoin hn R S ≤ T ↔ R ≤ T ∧ S ≤ T :=
  ⟨fun h ↦ ⟨(hC.le_eqRelJoin_left hn R S).trans h, (hC.le_eqRelJoin_right hn R S).trans h⟩,
    fun ⟨hR, hS⟩ ↦ hC.eqRelJoin_le hn hR hS⟩

/-- Commutativity of `hC.eqRelJoin hn`. -/
lemma IsPermutableCategory.eqRelJoin_comm {A : C} (R S : EqRel A) :
    hC.eqRelJoin hn R S = hC.eqRelJoin hn S R := EqRel.ext (hC A R S)

/-- `hC.eqRelJoin hn R S` is the least upper bound `IsLUB {R, S}` in `EqRel A`. -/
theorem IsPermutableCategory.isLUB_eqRelJoin {A : C} (R S : EqRel A) :
    IsLUB {R, S} (hC.eqRelJoin hn R S) := by
  refine ⟨fun U hU ↦ ?_, fun T hT ↦ hC.eqRelJoin_le hn (hT (by simp)) (hT (by simp))⟩
  rcases hU with rfl | rfl
  · exact hC.le_eqRelJoin_left hn _ _
  · exact hC.le_eqRelJoin_right hn _ _

/-- Lattice structure on `EqRel A` in an `n`-permutable regular category `C` (`2 ≤ n`), extending
`EqRel.instSemilatticeInf` definitionally with join `hC.eqRelJoin hn`. -/
@[expose, instance_reducible]
noncomputable def IsPermutableCategory.eqRelLattice (A : C) : Lattice (EqRel A) where
  __ := EqRel.instSemilatticeInf
  sup := hC.eqRelJoin hn
  le_sup_left := hC.le_eqRelJoin_left hn
  le_sup_right := hC.le_eqRelJoin_right hn
  sup_le _ _ _ := hC.eqRelJoin_le hn

/-- Every regular functor `F : C ⥤ E` between `n`-permutable regular categories (`2 ≤ n`) preserves
bundled equivalence-relation joins `eqRelJoin`. -/
theorem EqRel.map_eqRelJoin {E : Type u₁} [Category.{v₁} E] [Regular E]
    (hE : IsPermutableCategory E n) (F : C ⥤ E) [PreservesFiniteLimits F]
    (hF : ∀ ⦃U V : C⦄ (e : U ⟶ V), IsRegularEpi e → IsRegularEpi (F.map e))
    {A : C} (R S : EqRel A) :
    EqRel.map F (hC.eqRelJoin hn R S) = hE.eqRelJoin hn (EqRel.map F R) (EqRel.map F S) := by
  ext : 1; simp [F.mapRel_altRelComp hF]

end JoinLattice
end PermutableCategories

section GummCategories

/-- A category `C` with binary products and pullbacks is a Gumm category (satisfies Gumm's shifting
lemma) if for all internal equivalence relations `R, S, T : EqRel A` with `R ⊓ S ≤ T` and all
generalized elements `x, u, v, y : W ⟶ A`, `Relates S.rel x u`, `Relates (R ⊓ T).rel u v`,
`Relates S.rel y v`, and `Relates R.rel x y` imply `Relates T.rel x y`. -/
@[expose] def IsGummCategory (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    [HasPullbacks C] : Prop :=
  ∀ ⦃A : C⦄ (R S T : EqRel A), R ⊓ S ≤ T →
    ∀ ⦃W : C⦄ {x u v y : W ⟶ A},
      Relates S.rel x u → Relates (R ⊓ T).rel u v → Relates S.rel y v → Relates R.rel x y →
        Relates T.rel x y

/-- Definitional unfolding of `CategoryTheory.IsGummCategory`. -/
lemma isGummCategory_def (C : Type u) [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C] :
    IsGummCategory C =
      ∀ ⦃A : C⦄ (R S T : EqRel A), R ⊓ S ≤ T →
        ∀ ⦃W : C⦄ {x u v y : W ⟶ A},
          Relates S.rel x u → Relates (R ⊓ T).rel u v → Relates S.rel y v → Relates R.rel x y →
            Relates T.rel x y := rfl

/-- Characterization of `IsGummCategory C` via Gumm's shifting lemma. -/
@[grind =] lemma isGummCategory_iff (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    [HasPullbacks C] :
    IsGummCategory C ↔
      ∀ ⦃A : C⦄ (R S T : EqRel A), R ⊓ S ≤ T →
        ∀ ⦃W : C⦄ {x u v y : W ⟶ A},
          Relates S.rel x u → Relates (R ⊓ T).rel u v → Relates S.rel y v → Relates R.rel x y →
            Relates T.rel x y := Iff.rfl

/-- Applying Gumm's shifting lemma in a Gumm category `C`. -/
lemma IsGummCategory.shift {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C]
    (hC : IsGummCategory C) {A W : C} {R S T : EqRel A} (hle : R ⊓ S ≤ T)
    {x u v y : W ⟶ A} (hSu : Relates S.rel x u) (hRT : Relates (R ⊓ T).rel u v)
    (hSv : Relates S.rel y v) (hRxy : Relates R.rel x y) : Relates T.rel x y :=
  hC R S T hle hSu hRT hSv hRxy

section GummRegular
variable {C : Type u} [Category.{v} C] [Regular C]

private lemma relates_gumm_unpack {A W : C} (R S T : EqRel A) {x y : W ⟶ A}
    (hxy : Relates (R.rel ⊓ relComp (relComp S.rel (R ⊓ T).rel) S.rel) x y) :
    ∃ (E : C) (e : E ⟶ W) (_ : IsRegularEpi e) (u z : E ⟶ A),
      Relates R.rel (e ≫ x) (e ≫ y) ∧ Relates S.rel (e ≫ x) u ∧
        Relates (R ⊓ T).rel u z ∧ Relates S.rel (e ≫ y) z := by
  obtain ⟨hRxy, hComp⟩ := (inf_relates R.rel _ x y).mp hxy
  obtain ⟨E₁, e₁, he₁, z₁, hComp₁, hSz₁⟩ := (relates_relComp_iff _ S.rel x y).mp hComp
  obtain ⟨E, e₂, he₂, u, hSu, hRT⟩ :=
    (relates_relComp_iff S.rel (R ⊓ T).rel (e₁ ≫ x) z₁).mp hComp₁
  have : IsRegularEpi e₁ := he₁; have : IsRegularEpi e₂ := he₂
  exact ⟨E, e₂ ≫ e₁, Regular.isRegularEpi_comp e₂ e₁, u, e₂ ≫ z₁, hRxy.precomp (e₂ ≫ e₁),
    by simpa only [assoc] using hSu, hRT,
    by simpa only [assoc] using (S.isSymm.symm hSz₁).precomp e₂⟩

/-- Relational characterization of Gumm regular categories: a regular category `C` is a Gumm
category if and only if `R ⊓ S ≤ T` implies
`R.rel ⊓ relComp (relComp S.rel (R ⊓ T).rel) S.rel ≤ T.rel` for all `R, S, T : EqRel A`. -/
theorem isGummCategory_iff_rel :
    IsGummCategory C ↔
      ∀ (A : C) (R S T : EqRel A), R ⊓ S ≤ T →
        R.rel ⊓ relComp (relComp S.rel (R ⊓ T).rel) S.rel ≤ T.rel := by
  refine ⟨fun hGumm A R S T hle ↦ ?_, fun hRel A R S T hle W x u v y hSu hRT hSv hRxy ↦ ?_⟩
  · rw [rel_le_iff_relates]; intro W x y hxy
    obtain ⟨E, e, he, u, z, hR', hSu, hRT, hSz⟩ := relates_gumm_unpack R S T hxy
    have : IsRegularEpi e := he
    exact (relates_comp_iff_of_isRegularEpi T.rel e x y).mp (hGumm.shift hle hSu hRT hSz hR')
  · exact ((inf_relates R.rel _ x y).mpr
      ⟨hRxy, (hSu.relComp hRT).relComp (S.isSymm.symm hSv)⟩).of_le (hRel A R S T hle)

/-- **Goursat-implies-Gumm Theorem**: every `3`-permutable regular category is a Gumm category. -/
theorem IsPermutableCategory.isGummCategory_of_three (hC : IsPermutableCategory C 3) :
    IsGummCategory C := by
  rw [isGummCategory_iff_rel]; intro A R S T hle
  -- Step 1: Set up the equivalence relations `E₁` and `E₂` on `S₀` with reflexivity section `ρ`.
  let S₀ : C := (S.rel : C)
  let s₁ : S₀ ⟶ A := S.rel.arrow ≫ Limits.prod.fst
  let s₂ : S₀ ⟶ A := S.rel.arrow ≫ Limits.prod.snd
  obtain ⟨ρ, hρ₁₀, hρ₂₀⟩ := (relates_iff_exists S.rel (𝟙 A) (𝟙 A)).mp (S.isRefl (𝟙 A))
  have hρ₁ : ρ ≫ s₁ = 𝟙 A := hρ₁₀; have hρ₂ : ρ ≫ s₂ = 𝟙 A := hρ₂₀
  let E₁ : EqRel S₀ := EqRel.kerPair s₁
  let E₂ : EqRel S₀ := EqRel.pullback s₁ R ⊓ EqRel.pullback s₂ (R ⊓ T)
  -- Step 2: Embed `R ⊓ (S ∘ (R ⊓ T) ∘ S)` into `pullbackRel ρ (altRelComp E₁ E₂ 3)`.
  have hle₁ : R.rel ⊓ relComp (relComp S.rel (R ⊓ T).rel) S.rel ≤
      pullbackRel ρ (altRelComp E₁.rel E₂.rel 3) := by
    rw [rel_le_iff_relates]; intro W x y hxy
    obtain ⟨E, e, he, u, z, hRxy, hSu, hRT, hSz⟩ := relates_gumm_unpack R S T hxy
    obtain ⟨α, hα₁₀, hα₂₀⟩ := (relates_iff_exists S.rel (e ≫ x) u).mp hSu
    obtain ⟨β, hβ₁₀, hβ₂₀⟩ := (relates_iff_exists S.rel (e ≫ y) z).mp hSz
    have hα₁ : α ≫ s₁ = e ≫ x := hα₁₀; have hα₂ : α ≫ s₂ = u := hα₂₀
    have hβ₁ : β ≫ s₁ = e ≫ y := hβ₁₀; have hβ₂ : β ≫ s₂ = z := hβ₂₀
    rw [relates_pullbackRel_iff]
    let w : Fin 4 → (E ⟶ S₀)
      | ⟨0, _⟩ => (e ≫ x) ≫ ρ | ⟨1, _⟩ => α | ⟨2, _⟩ => β | ⟨3, _⟩ => (e ≫ y) ≫ ρ
    refine (relates_altRelComp_iff_chain E₁.rel E₂.rel 3 (x ≫ ρ) (y ≫ ρ)).mpr
      ⟨E, e, he, w, assoc e x ρ, assoc e y ρ, fun ⟨k, hk⟩ ↦ ?_⟩
    match k, hk with
    | 0, _ =>
        simp only [w, E₁, EqRel.kerPair_rel, Even.zero, ↓reduceIte, Fin.castSucc_mk, Fin.succ_mk,
          relates_kerPairRel_iff]
        rw [assoc, hρ₁, comp_id, hα₁]
    | 1, _ =>
        have hnot : ¬ Even (1 : ℕ) := by decide
        simp only [w, E₂, EqRel.inf_rel, EqRel.pullback_rel, hnot, ↓reduceIte, Fin.castSucc_mk,
          Fin.succ_mk, inf_relates, relates_pullbackRel_iff]
        rw [hα₁, hβ₁, hα₂, hβ₂]; exact ⟨hRxy, (inf_relates R.rel T.rel u z).mp hRT⟩
    | 2, _ =>
        have hev : Even (2 : ℕ) := ⟨1, rfl⟩
        simp only [w, E₁, EqRel.kerPair_rel, hev, ↓reduceIte, Fin.castSucc_mk, Fin.succ_mk,
          relates_kerPairRel_iff]
        rw [hβ₁, assoc (e ≫ y) ρ s₁, hρ₁, comp_id]
  -- Step 3: Project `pullbackRel ρ (altRelComp E₂ E₁ 3)` into `T` using `R ⊓ S ≤ T`.
  have hle₂ : pullbackRel ρ (altRelComp E₂.rel E₁.rel 3) ≤ T.rel := by
    rw [rel_le_iff_relates]; intro W x y hxy; rw [relates_pullbackRel_iff] at hxy
    obtain ⟨E, e, he, γ, hγ0, hγ3, hStep⟩ :=
      (relates_altRelComp_iff_chain E₂.rel E₁.rel 3 (x ≫ ρ) (y ≫ ρ)).mp hxy
    have : IsRegularEpi e := he
    have hSγ (i : Fin 4) : Relates S.rel (γ i ≫ s₁) (γ i ≫ s₂) :=
      (relates_arrow S.rel).precomp (γ i)
    let i₁ : Fin 4 := (⟨0, by omega⟩ : Fin 3).succ
    let i₂ : Fin 4 := (⟨2, by omega⟩ : Fin 3).castSucc
    have h0_1 : γ ((⟨0, by omega⟩ : Fin 3).castSucc) ≫ s₁ = e ≫ x := by
      change γ 0 ≫ s₁ = e ≫ x; rw [hγ0, assoc, assoc, hρ₁, comp_id]
    have h0_2 : γ ((⟨0, by omega⟩ : Fin 3).castSucc) ≫ s₂ = e ≫ x := by
      change γ 0 ≫ s₂ = e ≫ x; rw [hγ0, assoc, assoc, hρ₂, comp_id]
    have h3_1 : γ ((⟨2, by omega⟩ : Fin 3).succ) ≫ s₁ = e ≫ y := by
      change γ (Fin.last 3) ≫ s₁ = e ≫ y; rw [hγ3, assoc, assoc, hρ₁, comp_id]
    have h3_2 : γ ((⟨2, by omega⟩ : Fin 3).succ) ≫ s₂ = e ≫ y := by
      change γ (Fin.last 3) ≫ s₂ = e ≫ y; rw [hγ3, assoc, assoc, hρ₂, comp_id]
    have h01 := hStep ⟨0, by omega⟩
    simp only [Even.zero, ↓reduceIte, E₂, EqRel.inf_rel, EqRel.pullback_rel, inf_relates,
      relates_pullbackRel_iff, h0_1, h0_2] at h01
    obtain ⟨hR_x_a1, hR_x_b1, hT_x_b1⟩ := h01
    have hT_a1_b1 : Relates T.rel (γ i₁ ≫ s₁) (γ i₁ ≫ s₂) := ((inf_relates R.rel S.rel _ _).mpr
      ⟨R.isTrans.trans (R.isSymm.symm hR_x_a1) hR_x_b1, hSγ i₁⟩).of_le hle
    have hT_x_a1 : Relates T.rel (e ≫ x) (γ i₁ ≫ s₁) :=
      T.isTrans.trans hT_x_b1 (T.isSymm.symm hT_a1_b1)
    have h12 := hStep ⟨1, by omega⟩; have hnot1 : ¬ Even (1 : ℕ) := by decide
    simp only [hnot1, ↓reduceIte, E₁, EqRel.kerPair_rel, relates_kerPairRel_iff] at h12
    have h23 := hStep ⟨2, by omega⟩; have hev2 : Even (2 : ℕ) := ⟨1, rfl⟩
    simp only [hev2, ↓reduceIte, E₂, EqRel.inf_rel, EqRel.pullback_rel, inf_relates,
      relates_pullbackRel_iff, h3_1, h3_2] at h23
    obtain ⟨hR_a2_y, hR_b2_y, hT_b2_y⟩ := h23
    have hT_a2_b2 : Relates T.rel (γ i₂ ≫ s₁) (γ i₂ ≫ s₂) := ((inf_relates R.rel S.rel _ _).mpr
      ⟨R.isTrans.trans hR_a2_y (R.isSymm.symm hR_b2_y), hSγ i₂⟩).of_le hle
    have ha1_eq_a2 : γ i₁ ≫ s₁ = γ i₂ ≫ s₁ := h12; rw [ha1_eq_a2] at hT_x_a1
    exact (relates_comp_iff_of_isRegularEpi T.rel e x y).mp
      (T.isTrans.trans hT_x_a1 (T.isTrans.trans hT_a2_b2 hT_b2_y))
  exact hle₁.trans ((congrArg (pullbackRel ρ) (hC S₀ E₁ E₂)).le.trans hle₂)

/-- Every Goursat (`3`-permutable) regular category is a Gumm category. -/
lemma IsGoursatCategory.isGummCategory (hC : IsGoursatCategory C) : IsGummCategory C :=
  hC.isGummCategory_of_three

/-- Every Mal'tsev (`2`-permutable) regular category is a Gumm category. -/
lemma IsRegularMaltsevCategory.isGummCategory (hC : IsRegularMaltsevCategory C) :
    IsGummCategory C :=
  hC.isGoursatCategory.isGummCategory

end GummRegular
end GummCategories

end CategoryTheory

section GroupPermutability
universe u
namespace GrpCat

private lemma relates_iff_forall_elements {G W : GrpCat.{u}} (T : Subobject (G ⨯ G))
    (x z : W ⟶ G) :
    Relates T x z ↔
      ∀ w : W, ∃ u : (T : GrpCat.{u}),
        (T.arrow ≫ Limits.prod.fst) u = x w ∧ (T.arrow ≫ Limits.prod.snd) u = z w := by
  let R₀ : GrpCat.{u} := (T : GrpCat.{u})
  let t₁ : R₀ ⟶ G := T.arrow ≫ Limits.prod.fst; let t₂ : R₀ ⟶ G := T.arrow ≫ Limits.prod.snd
  refine ⟨fun h w ↦ ?_, fun hex ↦ ?_⟩
  · obtain ⟨f, hf₁, hf₂⟩ := (relates_iff_exists T x z).mp h
    exact ⟨f w, ConcreteCategory.congr_hom hf₁ w, ConcreteCategory.congr_hom hf₂ w⟩
  · have hinj {u₁ u₂ : R₀} (h₁ : t₁ u₁ = t₁ u₂) (h₂ : t₂ u₁ = t₂ u₂) : u₁ = u₂ := by
      refine elHom_inj ((cancel_mono T.arrow).mp (Limits.prod.hom_ext ?_ ?_))
      · change elHom u₁ ≫ t₁ = elHom u₂ ≫ t₁; rw [elHom_comp, elHom_comp, h₁]
      · change elHom u₁ ≫ t₂ = elHom u₂ ≫ t₂; rw [elHom_comp, elHom_comp, h₂]
    let u (w : W) : R₀ := Classical.choose (hex w)
    have hu₁ (w : W) : t₁.hom (u w) = x.hom w := (Classical.choose_spec (hex w)).1
    have hu₂ (w : W) : t₂.hom (u w) = z.hom w := (Classical.choose_spec (hex w)).2
    let f : W ⟶ R₀ := ofHom
      { toFun := u
        map_one' := hinj ((hu₁ 1).trans (x.hom.map_one.trans t₁.hom.map_one.symm))
          ((hu₂ 1).trans (z.hom.map_one.trans t₂.hom.map_one.symm))
        map_mul' a b := hinj
          ((hu₁ (a * b)).trans ((x.hom.map_mul a b).trans ((congrArg₂ (· * ·)
            (hu₁ a).symm (hu₁ b).symm).trans (t₁.hom.map_mul (u a) (u b)).symm)))
          ((hu₂ (a * b)).trans ((z.hom.map_mul a b).trans ((congrArg₂ (· * ·)
            (hu₂ a).symm (hu₂ b).symm).trans (t₂.hom.map_mul (u a) (u b)).symm))) }
    exact (relates_iff_exists T x z).mpr
      ⟨f, ConcreteCategory.hom_ext _ _ hu₁, ConcreteCategory.hom_ext _ _ hu₂⟩

/-- The category `GrpCat` of (not necessarily abelian) groups is a `2`-permutable (Mal'tsev)
regular category. -/
theorem isRegularMaltsevCategory : IsRegularMaltsevCategory GrpCat.{u} := by
  rw [isRegularMaltsevCategory_iff]
  suffices hsub : ∀ (G : GrpCat.{u}) (R S : EqRel G),
      relComp S.rel R.rel ≤ relComp R.rel S.rel from
    fun G R S ↦ le_antisymm (hsub G S R) (hsub G R S)
  intro G R S; rw [rel_le_iff_relates]; intro W x z hSR
  rw [relates_iff_forall_elements]; intro w
  -- Step 1: Unpack `(x w, y e₀) ∈ S` and `(y e₀, z w) ∈ R` along a regular epi `e : E ⟶ W`.
  obtain ⟨E, e, he, y, hS, hR⟩ := (relates_relComp_iff S.rel R.rel x z).mp hSR
  obtain ⟨e₀, he₀⟩ := (isRegularEpi_iff_surjective e).mp he w
  let R₀ : GrpCat.{u} := (R.rel : GrpCat.{u}); let S₀ : GrpCat.{u} := (S.rel : GrpCat.{u})
  let r₁ : R₀ ⟶ G := R.rel.arrow ≫ Limits.prod.fst
  let r₂ : R₀ ⟶ G := R.rel.arrow ≫ Limits.prod.snd
  let s₁ : S₀ ⟶ G := S.rel.arrow ≫ Limits.prod.fst
  let s₂ : S₀ ⟶ G := S.rel.arrow ≫ Limits.prod.snd
  have refl_el {U : EqRel G} (g : G) :
      ∃ u : (U.rel : GrpCat.{u}),
        (U.rel.arrow ≫ Limits.prod.fst) u = g ∧ (U.rel.arrow ≫ Limits.prod.snd) u = g :=
    (relates_iff_forall_elements U.rel (𝟙 G) (𝟙 G)).mp (U.isRefl (𝟙 G)) g
  obtain ⟨v_ab, hv₁, hv₂⟩ := (relates_iff_forall_elements S.rel (e ≫ x) y).mp hS e₀
  obtain ⟨u_bc, hu₁, hu₂⟩ := (relates_iff_forall_elements R.rel y (e ≫ z)).mp hR e₀
  let a : G := x w; let b : G := y e₀; let c : G := z w
  have hva : s₁ v_ab = a := hv₁.trans (congrArg x he₀); have hvb : s₂ v_ab = b := hv₂
  have hub : r₁ u_bc = b := hu₁; have huc : r₂ u_bc = c := hu₂.trans (congrArg z he₀)
  -- Step 2: Apply the Mal'tsev term `m := a * b⁻¹ * c` in `R₀` and `S₀` to witness `(a, m) ∈ R`
  -- and `(m, c) ∈ S`.
  obtain ⟨u_aa, hua₁, hua₂⟩ := refl_el (U := R) a; obtain ⟨u_bb, hub₁, hub₂⟩ := refl_el (U := R) b
  obtain ⟨v_bb, hvb₁, hvb₂⟩ := refl_el (U := S) b; obtain ⟨v_cc, hvc₁, hvc₂⟩ := refl_el (U := S) c
  let m : G := a * b⁻¹ * c
  let uR : R₀ := u_aa * u_bb⁻¹ * u_bc; let vS : S₀ := v_ab * v_bb⁻¹ * v_cc
  have huR₁ : r₁ uR = a := by
    change r₁ (u_aa * u_bb⁻¹ * u_bc) = a
    rw [map_mul, map_mul, map_inv]; exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) hua₁
      (congrArg Inv.inv hub₁)) hub).trans (inv_mul_cancel_right a b)
  have huR₂ : r₂ uR = m := by
    change r₂ (u_aa * u_bb⁻¹ * u_bc) = a * b⁻¹ * c
    rw [map_mul, map_mul, map_inv]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hua₂ (congrArg Inv.inv hub₂)) huc
  have hvS₁ : s₁ vS = m := by
    change s₁ (v_ab * v_bb⁻¹ * v_cc) = a * b⁻¹ * c
    rw [map_mul, map_mul, map_inv]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hva (congrArg Inv.inv hvb₁)) hvc₁
  have hvS₂ : s₂ vS = c := by
    change s₂ (v_ab * v_bb⁻¹ * v_cc) = c
    rw [map_mul, map_mul, map_inv]; exact (congrArg₂ (· * ·) (congrArg₂ (· * ·) hvb
      (congrArg Inv.inv hvb₂)) hvc₂).trans (by rw [mul_inv_cancel, one_mul])
  -- Step 3: Compose via `elHom` and evaluate at `1 : ULift (Multiplicative ℤ)`.
  have hRelR : Relates R.rel (elHom a) (elHom m) :=
    (relates_iff_exists R.rel _ _).mpr ⟨elHom uR, (elHom_comp uR r₁).trans (congrArg elHom huR₁),
      (elHom_comp uR r₂).trans (congrArg elHom huR₂)⟩
  have hRelS : Relates S.rel (elHom m) (elHom c) :=
    (relates_iff_exists S.rel _ _).mpr ⟨elHom vS, (elHom_comp vS s₁).trans (congrArg elHom hvS₁),
      (elHom_comp vS s₂).trans (congrArg elHom hvS₂)⟩
  obtain ⟨q, hq₁, hq₂⟩ := (relates_iff_forall_elements (relComp R.rel S.rel)
    (elHom a) (elHom c)).mp (hRelR.relComp hRelS) (ULift.up (Multiplicative.ofAdd (1 : ℤ)))
  exact ⟨q, hq₁.trans (elHom_up_one a), hq₂.trans (elHom_up_one c)⟩

/-- The category `GrpCat` of groups is a `3`-permutable (Goursat) regular category. -/
theorem isGoursatCategory : IsGoursatCategory GrpCat.{u} :=
  isRegularMaltsevCategory.isGoursatCategory

/-- The category `GrpCat` of groups is `n`-permutable for every `2 ≤ n`. -/
theorem isPermutableCategory {n : ℕ} (hn : 2 ≤ n) : IsPermutableCategory GrpCat.{u} n :=
  isRegularMaltsevCategory.mono le_rfl hn

/-- The category `GrpCat` of groups is a Gumm category. -/
theorem isGummCategory : IsGummCategory GrpCat.{u} := isRegularMaltsevCategory.isGummCategory

end GrpCat
end GroupPermutability

namespace CategoryTheory
universe u
section TypeCounterexamples

namespace Types

/-- A morphism `f : X ⟶ Y` in `Type u` is a regular epimorphism if and only if it is surjective. -/
theorem isRegularEpi_iff_surjective {X Y : Type u} (f : X ⟶ Y) :
    IsRegularEpi f ↔ Function.Surjective f :=
  (isRegularEpi_iff_effectiveEpi f).trans
    (PaperLib.CategoryTheory.Types.effectiveEpi_iff_surjective f)

end Types

/-- Positive non-vacuity witness: `GrpCat.{u}` is a nontrivial Mal'tsev regular category. -/
lemma exists_nontrivial_isRegularMaltsevCategory :
    ∃ (C : Type (u + 1)) (_ : Category.{u} C) (_ : Regular C) (_ : Nontrivial C),
      IsRegularMaltsevCategory C :=
  ⟨GrpCat.{u}, inferInstance, inferInstance, inferInstance, GrpCat.isRegularMaltsevCategory⟩

private def ptHom {X : Type u} (a : X) : PUnit.{u + 1} ⟶ X := TypeCat.ofHom fun _ ↦ a

/-- For every `n ≥ 2`, the category `Type u` is not `n`-permutable, witnessed on
`ULift.{u} (Fin (n + 1))` by the partitions `i ↦ i.down.val / 2` and
`i ↦ (i.down.val + 1) / 2`. -/
theorem not_isPermutableCategory_type {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsPermutableCategory (Type u) n := by
  intro hC
  -- Step 1: Define the overlapping size-2 block partitions `R` (`i / 2`) and `S` (`(i + 1) / 2`).
  let fR : ULift.{u} (Fin (n + 1)) ⟶ ULift.{u} ℕ :=
    TypeCat.ofHom fun i ↦ ULift.up (i.down.val / 2)
  let fS : ULift.{u} (Fin (n + 1)) ⟶ ULift.{u} ℕ :=
    TypeCat.ofHom fun i ↦ ULift.up ((i.down.val + 1) / 2)
  let R : EqRel (ULift.{u} (Fin (n + 1))) := EqRel.kerPair fR
  let S : EqRel (ULift.{u} (Fin (n + 1))) := EqRel.kerPair fS
  have hchain : Relates (altRelComp R.rel S.rel n)
      (ptHom (ULift.up (0 : Fin (n + 1)))) (ptHom (ULift.up (Fin.last n))) := by
    refine Relates.of_altRelComp_chain (fun i : Fin (n + 1) ↦ ptHom (ULift.up i)) fun k ↦ ?_
    split_ifs with hk
    · obtain ⟨m, hm⟩ := hk; simp only [R, EqRel.kerPair_rel, relates_kerPairRel_iff]
      ext _
      change k.castSucc.val / 2 = k.succ.val / 2; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hk
      simp only [S, EqRel.kerPair_rel, relates_kerPairRel_iff]
      ext _
      change (k.castSucc.val + 1) / 2 = (k.succ.val + 1) / 2
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
  -- Step 2: Unpack the `(S, R)_n`-chain from `0` to `n` obtained from `n`-permutability.
  rw [hC (ULift.{u} (Fin (n + 1))) R S] at hchain
  obtain ⟨E, e, he, w, hw0, hwn, hStep⟩ :=
    (relates_altRelComp_iff_chain S.rel R.rel n
      (ptHom (ULift.up (0 : Fin (n + 1)))) (ptHom (ULift.up (Fin.last n)))).mp hchain
  obtain ⟨e₀, _⟩ := (Types.isRegularEpi_iff_surjective e).mp he PUnit.unit
  have ha0 : (w 0 e₀).down.val = 0 := by
    simpa [ptHom] using congrArg (fun z : ULift.{u} (Fin (n + 1)) ↦ z.down.val)
      (ConcreteCategory.congr_hom hw0 e₀)
  have han : (w (Fin.last n) e₀).down.val = n := by
    simpa [ptHom] using congrArg (fun z : ULift.{u} (Fin (n + 1)) ↦ z.down.val)
      (ConcreteCategory.congr_hom hwn e₀)
  -- Step 3: Show step `0` is trapped at `0` (`S`-class `{0}`) and each later step advances ≤ `1`.
  have hstep_le (k : Fin n) : (k.val = 0 → (w k.succ e₀).down.val = 0) ∧
      (w k.succ e₀).down.val ≤ (w k.castSucc e₀).down.val + 1 := by
    have hk := hStep k; split_ifs at hk with hev
    · simp only [S, EqRel.kerPair_rel, relates_kerPairRel_iff] at hk
      have heq : ((w k.castSucc e₀).down.val + 1) / 2 = ((w k.succ e₀).down.val + 1) / 2 :=
        congrArg ULift.down (ConcreteCategory.congr_hom hk e₀)
      exact ⟨fun hk0 ↦ by
        have hc : k.castSucc = 0 := Fin.ext (by simp [hk0])
        have h0 : (w k.castSucc e₀).down.val = 0 := by rwa [hc]
        omega, by omega⟩
    · simp only [R, EqRel.kerPair_rel, relates_kerPairRel_iff] at hk
      have heq : (w k.castSucc e₀).down.val / 2 = (w k.succ e₀).down.val / 2 :=
        congrArg ULift.down (ConcreteCategory.congr_hom hk e₀)
      exact ⟨fun hk0 ↦ absurd (hk0 ▸ Even.zero) hev, by omega⟩
  have hbound (m : ℕ) (hm : m ≤ n) (hm1 : 1 ≤ m) :
      (w ⟨m, by omega⟩ e₀).down.val ≤ m - 1 := by
    induction m with
    | zero => omega
    | succ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have h1 := (hstep_le ⟨0, by omega⟩).1 rfl; simpa using h1
        · have hprev := ih (by omega) hj; have hcur := (hstep_le ⟨j, by omega⟩).2
          change (w ⟨j + 1, by omega⟩ e₀).down.val ≤ (w ⟨j, by omega⟩ e₀).down.val + 1 at hcur
          omega
  have hlast := hbound n le_rfl (by omega)
  have hfin : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hfin, han] at hlast; omega

/-- Negative witness on `ULift.{u} (Fin 3)`: `Type u` is not a Mal'tsev (`2`-permutable) regular
category. -/
theorem not_isRegularMaltsevCategory_type : ¬ IsRegularMaltsevCategory (Type u) :=
  not_isPermutableCategory_type.{u} le_rfl

/-- Negative witness on `ULift.{u} (Fin 4)`: `Type u` is not a Goursat (`3`-permutable) category.
-/
theorem not_isGoursatCategory_type : ¬ IsGoursatCategory (Type u) :=
  not_isPermutableCategory_type.{u} (by omega)

/-- Negative witness on `ULift.{u} (Fin 4)`: `Type u` is not a Gumm category (witnessed by the
partitions `{{0, 1}, {2, 3}}`, `{{0, 2}, {1, 3}}`, and `{{0, 1}, {2}, {3}}`). -/
theorem not_isGummCategory_type : ¬ IsGummCategory (Type u) := by
  intro hGumm
  let fR : ULift.{u} (Fin 4) ⟶ ULift.{u} ℕ :=
    TypeCat.ofHom fun i ↦ ULift.up (i.down.val / 2)
  let fS : ULift.{u} (Fin 4) ⟶ ULift.{u} ℕ :=
    TypeCat.ofHom fun i ↦ ULift.up (i.down.val % 2)
  let fT : ULift.{u} (Fin 4) ⟶ ULift.{u} ℕ :=
    TypeCat.ofHom fun i ↦ ULift.up (if i.down.val ≤ 1 then 0 else i.down.val)
  let R : EqRel (ULift.{u} (Fin 4)) := EqRel.kerPair fR
  let S : EqRel (ULift.{u} (Fin 4)) := EqRel.kerPair fS
  let T : EqRel (ULift.{u} (Fin 4)) := EqRel.kerPair fT
  have hle : R ⊓ S ≤ T := by
    rw [EqRel.le_def, rel_le_iff_relates]; intro W a b hab
    rw [EqRel.inf_rel, inf_relates, EqRel.kerPair_rel, EqRel.kerPair_rel,
      relates_kerPairRel_iff, relates_kerPairRel_iff] at hab
    have heq : a = b := ConcreteCategory.hom_ext _ _ fun w ↦ by
      have hdiv : (a w).down.val / 2 = (b w).down.val / 2 :=
        congrArg ULift.down (ConcreteCategory.congr_hom hab.1 w)
      have hmod : (a w).down.val % 2 = (b w).down.val % 2 :=
        congrArg ULift.down (ConcreteCategory.congr_hom hab.2 w)
      exact ULift.down_injective (Fin.ext (by omega))
    exact heq ▸ T.isRefl a
  have hSu : Relates S.rel (ptHom (ULift.up (2 : Fin 4))) (ptHom (ULift.up (0 : Fin 4))) :=
    (relates_kerPairRel_iff _ _ _).mpr (ConcreteCategory.hom_ext _ _ fun _ ↦ by dsimp [ptHom, fS])
  have hRT :
      Relates (R ⊓ T).rel (ptHom (ULift.up (0 : Fin 4))) (ptHom (ULift.up (1 : Fin 4))) :=
    (inf_relates R.rel T.rel _ _).mpr
      ⟨(relates_kerPairRel_iff _ _ _).mpr
          (ConcreteCategory.hom_ext _ _ fun _ ↦ by dsimp [ptHom, fR]),
        (relates_kerPairRel_iff _ _ _).mpr
          (ConcreteCategory.hom_ext _ _ fun _ ↦ by dsimp [ptHom, fT])⟩
  have hSv : Relates S.rel (ptHom (ULift.up (3 : Fin 4))) (ptHom (ULift.up (1 : Fin 4))) :=
    (relates_kerPairRel_iff _ _ _).mpr (ConcreteCategory.hom_ext _ _ fun _ ↦ by dsimp [ptHom, fS])
  have hRxy : Relates R.rel (ptHom (ULift.up (2 : Fin 4))) (ptHom (ULift.up (3 : Fin 4))) :=
    (relates_kerPairRel_iff _ _ _).mpr (ConcreteCategory.hom_ext _ _ fun _ ↦ by dsimp [ptHom, fR])
  have hT23 := (relates_kerPairRel_iff _ _ _).mp (hGumm.shift hle hSu hRT hSv hRxy)
  exact absurd (congrArg ULift.down (ConcreteCategory.congr_hom hT23 PUnit.unit) :
    (if (2 : ℕ) ≤ 1 then 0 else 2) = (if (3 : ℕ) ≤ 1 then 0 else 3)) (by decide)

private lemma type_relates_iff_forall_pt {X W : Type u} (T : Subobject (X ⨯ X)) (u v : W ⟶ X) :
    Relates T u v ↔ ∀ w : W, Relates T (ptHom (u w)) (ptHom (v w)) := by
  refine ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · have hu : ptHom w ≫ u = ptHom (u w) := rfl; have hv : ptHom w ≫ v = ptHom (v w) := rfl
    rw [← hu, ← hv]; exact h.precomp (ptHom w)
  · let t₁ : (T : Type u) ⟶ X := T.arrow ≫ Limits.prod.fst
    let t₂ : (T : Type u) ⟶ X := T.arrow ≫ Limits.prod.snd
    have hex (w : W) : ∃ z : (T : Type u), t₁ z = u w ∧ t₂ z = v w := by
      obtain ⟨f, hf₁, hf₂⟩ := (relates_iff_exists T _ _).mp (h w)
      exact ⟨f PUnit.unit, ConcreteCategory.congr_hom hf₁ PUnit.unit,
        ConcreteCategory.congr_hom hf₂ PUnit.unit⟩
    exact (relates_iff_exists T u v).mpr ⟨TypeCat.ofHom (fun w ↦ Classical.choose (hex w)),
      ConcreteCategory.hom_ext _ _ (fun w ↦ (Classical.choose_spec (hex w)).1),
      ConcreteCategory.hom_ext _ _ (fun w ↦ (Classical.choose_spec (hex w)).2)⟩

/-- Cardinality sharpness for Goursat's condition in `Type u`: on every finite type `X` of
cardinality at most `3`, every pair of internal equivalence relations `R, S : EqRel X` satisfies
`altRelComp R.rel S.rel 3 = altRelComp S.rel R.rel 3`. -/
theorem altRelComp_three_comm_of_card_le_three {X : Type u} [Finite X] (hcard : Nat.card X ≤ 3)
    (R S : EqRel X) : altRelComp R.rel S.rel 3 = altRelComp S.rel R.rel 3 := by
  suffices hsub : ∀ U V : EqRel X, altRelComp U.rel V.rel 3 ≤ altRelComp V.rel U.rel 3 from
    le_antisymm (hsub R S) (hsub S R)
  intro U V; rw [rel_le_iff_relates]; intro W x y hxy; rw [type_relates_iff_forall_pt]; intro w
  -- Step 1: Extract the `4`-element `(U, V, U)` chain `a -U- b -V- c -U- d` at `w : W`.
  obtain ⟨E, e, he, γ, hγ0, hγ3, hStep⟩ :=
    (relates_altRelComp_iff_chain U.rel V.rel 3 x y).mp hxy
  obtain ⟨e₀, he₀⟩ := (Types.isRegularEpi_iff_surjective e).mp he w
  let i₁ : Fin 4 := (⟨0, by omega⟩ : Fin 3).succ; let i₂ : Fin 4 := (⟨2, by omega⟩ : Fin 3).castSucc
  let a : X := x w; let b : X := γ i₁ e₀; let c : X := γ i₂ e₀; let d : X := y w
  have ha : γ ((⟨0, by omega⟩ : Fin 3).castSucc) e₀ = a :=
    (ConcreteCategory.congr_hom hγ0 e₀).trans (congrArg x he₀)
  have hd : γ ((⟨2, by omega⟩ : Fin 3).succ) e₀ = d :=
    (ConcreteCategory.congr_hom hγ3 e₀).trans (congrArg y he₀)
  have h01 : Relates U.rel (ptHom a) (ptHom b) := by
    have h := hStep ⟨0, by omega⟩; simp only [Even.zero, ↓reduceIte] at h
    simpa only [ha] using (type_relates_iff_forall_pt U.rel _ _).mp h e₀
  have h12 : Relates V.rel (ptHom b) (ptHom c) := by
    have h := hStep ⟨1, by omega⟩; have hnot : ¬ Even (1 : ℕ) := by decide
    simp only [hnot, ↓reduceIte] at h; exact (type_relates_iff_forall_pt V.rel _ _).mp h e₀
  have h23 : Relates U.rel (ptHom c) (ptHom d) := by
    have h := hStep ⟨2, by omega⟩; have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp only [hev, ↓reduceIte] at h
    simpa only [hd] using (type_relates_iff_forall_pt U.rel _ _).mp h e₀
  have mkChain (p q : X) (hVp : Relates V.rel (ptHom a) (ptHom p))
      (hUqq : Relates U.rel (ptHom p) (ptHom q)) (hVqd : Relates V.rel (ptHom q) (ptHom d)) :
      Relates (altRelComp V.rel U.rel 3) (ptHom a) (ptHom d) := by
    rw [altRelComp_three]; exact (hVp.relComp hUqq).relComp hVqd
  -- Step 2: Collapse whenever any two of `a, b, c, d` coincide; otherwise `Nat.card X ≥ 4`.
  classical
  by_cases hab : a = b; · exact mkChain c d (hab ▸ h12) h23 (V.isRefl (ptHom d))
  by_cases hbc : b = c
  · exact mkChain a d (V.isRefl (ptHom a)) (U.isTrans.trans (hbc ▸ h01) h23) (V.isRefl (ptHom d))
  by_cases hcd : c = d; · exact mkChain a b (V.isRefl (ptHom a)) h01 (hcd ▸ h12)
  by_cases hac : a = c; · exact mkChain a d (V.isRefl (ptHom a)) (hac ▸ h23) (V.isRefl (ptHom d))
  by_cases hbd : b = d; · exact mkChain a d (V.isRefl (ptHom a)) (hbd ▸ h01) (V.isRefl (ptHom d))
  by_cases had : a = d
  · exact mkChain a a (V.isRefl (ptHom a)) (U.isRefl (ptHom a)) (had ▸ V.isRefl (ptHom a))
  let f : Fin 4 → X := fun i ↦
    if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d
  have hinj : Function.Injective f := fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;>
      simp only [f, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff] at hij
    all_goals first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  have hle4 : 4 ≤ Nat.card X := by simpa using Nat.card_le_card_of_injective f hinj
  omega

end TypeCounterexamples
end CategoryTheory

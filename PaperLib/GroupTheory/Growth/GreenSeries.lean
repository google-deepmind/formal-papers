/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.MarkedGroup.Basic
public import PaperLib.RingTheory.PowerSeries.DFinite

import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Green Series (Cogrowth Series) of Groups with Generating Multisets

This module develops walk counts, closed walk counts, and Green (cogrowth) power series for groups
equipped with generating multisets, finite subsets, or finitely indexed generating families,
together with direct-product multiset-to-set lifting, overgroup congruence lifting, the exact
algebraic and D-finite Green series of `Multiplicative ℤ` with `{x, x⁻¹}`, and concrete finite and
infinite witnesses, all proved under standard Lean axioms.

## Main definitions

* `Group.multisetWalkCount`, `Group.walkCount`, `Group.closedWalkCount`: length-`n` walk counts
  and closed walk counts for multisets and indexed families.
* `Group.multisetGreenSeries`, `Group.greenSeries`, `Group.finsetGreenSeries`: Green (cogrowth)
  formal power series in `ℤ⟦X⟧`.
* `Group.IsGeneratingMultiset`: generating predicate for multisets.
* `Group.intSymmetricMultiset`: the symmetric generating multiset `{x, x⁻¹}` of
  `Multiplicative ℤ`.

## Main results

* `Group.multisetWalkCount_map_univ`, `Group.multisetWalkCount_map_univ_one`,
  `Group.greenSeries_eq_multisetGreenSeries`, `Group.isGeneratingMultiset_map_univ_iff`:
  bridge between finitely indexed families and pushforward multisets.
* `Group.multisetWalkCount_map_of_injective`, `Group.multisetGreenSeries_map_of_injective`,
  `Group.multisetWalkCount_map_mulEquiv`, `Group.multisetGreenSeries_map_mulEquiv`:
  functoriality under injective group homomorphisms and group isomorphisms.
* `Group.multisetWalkCount_prod_lift`, `Group.multisetGreenSeries_prod_lift`,
  `Group.nodup_prod_lift`, `Group.isGeneratingMultiset_prod_lift`: direct-product multiset-to-set
  lifting identity for `A + |K| • B` via `G × K`.
* `Group.multisetWalkCount_add_nsmul_modEq`, `Group.dvd_coeff_multisetGreenSeries_add_nsmul_sub`,
  `Group.isGeneratingMultiset_add_nsmul_of_right`: overgroup congruence lifting modulo `M`.
* `Group.multisetWalkCount_intSymmetric_eq`, `Group.multisetWalkCount_intSymmetric_even`,
  `Group.multisetWalkCount_intSymmetric_odd`,
  `Group.one_sub_four_X_sq_mul_intSymmetric_greenSeries_sq`,
  `Group.isAlgebraic_multisetGreenSeries_intSymmetric`,
  `Group.isDFinite_multisetGreenSeries_intSymmetric`: exact binomial walk counts, central binomial
  return counts, quadratic equation `(1 - 4 X²) G(X)² = 1`, algebraicity, and D-finiteness of the
  Green series of `Multiplicative ℤ` with `{x, x⁻¹}`.
* `Group.multisetWalkCount_zmodTwo_one`, `Group.multisetWalkCount_zmodTwo_ofAdd_one`,
  `Group.multisetWalkCount_intSymmetric_two`, `Group.multisetWalkCount_intSymmetric_four`:
  concrete finite and infinite witnesses.

## References

* R. I. Grigorchuk, *Symmetrical random walks on discrete groups*, in *Multicomponent Random
  Systems* (R. L. Dobrushin and Ya. G. Sinai, eds.), Adv. Probab. Related Topics 6, Dekker, New
  York, 1980, pp. 285–325.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Mathematics 138,
  Cambridge University Press, 2000, doi:10.1017/cbo9780511470967.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Cambridge Studies in Advanced Mathematics 62,
  Cambridge University Press, 1999, doi:10.1017/cbo9780511609589.
* Corentin Bodart, *A virtually nilpotent group whose Green series is not D-finite*,
  arXiv:2409.13395 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial PowerSeries

namespace Group

/-! ### Walk Counts, Green Series, and Generating Predicates -/

section BasicDefinitions

variable {G : Type*} [Group G]

/-- Number of length-`n` words drawn with multiplicity from a multiset `S : Multiset G` whose
product equals `g`, defined recursively by step convolution on the right. -/
@[expose]
noncomputable def multisetWalkCount (S : Multiset G) : ℕ → G → ℕ
  | 0, g => by classical exact if g = 1 then 1 else 0
  | n + 1, g => (S.map fun s ↦ multisetWalkCount S n (g * s⁻¹)).sum

/-- Definitional unfolding of `Group.multisetWalkCount` at length `0`. -/
theorem multisetWalkCount_zero (S : Multiset G) (g : G) :
    multisetWalkCount S 0 g = by classical exact if g = 1 then 1 else 0 := rfl

/-- Definitional unfolding of `Group.multisetWalkCount` at length `n + 1`. -/
@[simp]
theorem multisetWalkCount_succ (S : Multiset G) (n : ℕ) (g : G) :
    multisetWalkCount S (n + 1) g = (S.map fun s ↦ multisetWalkCount S n (g * s⁻¹)).sum := rfl

/-- At length `0`, there is exactly one walk ending at the identity `1`. -/
@[simp]
theorem multisetWalkCount_zero_one (S : Multiset G) : multisetWalkCount S 0 1 = 1 := by
  classical simp [multisetWalkCount_zero]

/-- At length `0`, there are no walks ending at any non-identity element `g ≠ 1`. -/
theorem multisetWalkCount_zero_of_ne_one (S : Multiset G) {g : G} (hg : g ≠ 1) :
    multisetWalkCount S 0 g = 0 := by
  classical simp [multisetWalkCount_zero, hg]

/-- At length `1`, `multisetWalkCount S 1 g` equals the multiplicity of `g` in `S`. -/
theorem multisetWalkCount_one [DecidableEq G] (S : Multiset G) (g : G) :
    multisetWalkCount S 1 g = S.count g := by
  classical
  rw [multisetWalkCount_succ]
  simp_rw [multisetWalkCount_zero]
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : g = a
    · subst h; simp [add_comm]
    · have hmul : g * a⁻¹ ≠ 1 := fun h1 ↦ h (eq_of_mul_inv_eq_one h1)
      simp [hmul, h]

/-- Number of length-`n` words over an indexed family `gen : ι → G` whose product equals `g`. -/
@[expose]
noncomputable def walkCount {ι : Type*} (gen : ι → G) (n : ℕ) (g : G) : ℕ :=
  Nat.card { w : Fin n → ι // (List.ofFn fun i ↦ gen (w i)).prod = g }

/-- Definitional unfolding of `Group.walkCount`. -/
theorem walkCount_def {ι : Type*} (gen : ι → G) (n : ℕ) (g : G) :
    walkCount gen n g = Nat.card { w : Fin n → ι // (List.ofFn fun i ↦ gen (w i)).prod = g } :=
  rfl

/-- Number of length-`n` closed walks (words evaluating to `1`) over an indexed family
`gen : ι → G`. -/
@[expose]
noncomputable def closedWalkCount {ι : Type*} (gen : ι → G) (n : ℕ) : ℕ :=
  Nat.card { w : Fin n → ι // (List.ofFn fun i ↦ gen (w i)).prod = 1 }

/-- Definitional unfolding of `Group.closedWalkCount`. -/
theorem closedWalkCount_def {ι : Type*} (gen : ι → G) (n : ℕ) :
    closedWalkCount gen n =
      Nat.card { w : Fin n → ι // (List.ofFn fun i ↦ gen (w i)).prod = 1 } := rfl

/-- `Group.closedWalkCount gen n` is `Group.walkCount gen n 1`. -/
theorem closedWalkCount_eq_walkCount_one {ι : Type*} (gen : ι → G) (n : ℕ) :
    closedWalkCount gen n = walkCount gen n 1 := rfl

private theorem card_finZeroWord_eq_one {ι : Type*} (gen : ι → G) :
    Nat.card { w : Fin 0 → ι // (List.ofFn fun i ↦ gen (w i)).prod = 1 } = 1 := by
  have : Unique { w : Fin 0 → ι // (List.ofFn fun i ↦ gen (w i)).prod = 1 } :=
    { default := ⟨Fin.elim0, by simp⟩
      uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0) }
  exact Nat.card_unique

/-- At length `0`, there is exactly one closed walk (the empty word). -/
@[simp]
theorem closedWalkCount_zero {ι : Type*} (gen : ι → G) : closedWalkCount gen 0 = 1 := by
  rw [closedWalkCount_def]
  exact card_finZeroWord_eq_one gen

/-- Exact bridge between multiset walk counts and indexed-family walk counts: for `[Fintype ι]`,
`multisetWalkCount (Finset.univ.val.map gen) n g = walkCount gen n g`. -/
theorem multisetWalkCount_map_univ {ι : Type*} [Fintype ι] (gen : ι → G) (n : ℕ) (g : G) :
    multisetWalkCount (Finset.univ.val.map gen) n g = walkCount gen n g := by
  classical
  induction n generalizing g with
  | zero =>
    rw [multisetWalkCount_zero, walkCount_def]
    by_cases hg : g = 1
    · subst hg
      rw [ite_eq_left rfl, card_finZeroWord_eq_one gen]
    · have : IsEmpty { w : Fin 0 → ι // (List.ofFn fun i ↦ gen (w i)).prod = g } :=
        ⟨fun ⟨_, hw⟩ ↦ hg (by simpa using hw.symm)⟩
      rw [ite_eq_right hg, Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  | succ n ih =>
    rw [multisetWalkCount_succ, Multiset.map_map]
    change ∑ i : ι, multisetWalkCount (Finset.univ.val.map gen) n (g * (gen i)⁻¹) =
      walkCount gen (n + 1) g
    simp_rw [ih, walkCount_def]
    let e : { w : Fin (n + 1) → ι // (List.ofFn fun i ↦ gen (w i)).prod = g } ≃
        Σ a : ι, { v : Fin n → ι // (List.ofFn fun i ↦ gen (v i)).prod = g * (gen a)⁻¹ } :=
      { toFun := fun ⟨w, hw⟩ ↦
          ⟨w (Fin.last n), ⟨fun i ↦ w i.castSucc, by
            rw [List.ofFn_succ'] at hw
            rw [List.prod_concat] at hw
            exact eq_mul_inv_of_mul_eq hw⟩⟩
        invFun := fun ⟨a, ⟨v, hv⟩⟩ ↦
          ⟨Fin.snoc (α := fun _ ↦ ι) v a, by
            rw [List.ofFn_succ', List.prod_concat]
            have hcast :
                (fun i : Fin n ↦ gen (Fin.snoc (α := fun _ ↦ ι) v a i.castSucc)) =
                  fun i ↦ gen (v i) :=
              funext fun i ↦ by rw [Fin.snoc_castSucc]
            rw [hcast, Fin.snoc_last, hv, inv_mul_cancel_right]⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Fin.snoc_init_self w)
        right_inv := fun ⟨a, ⟨v, hv⟩⟩ ↦ by
          dsimp only
          have h1 : Fin.snoc (α := fun _ ↦ ι) v a (Fin.last n) = a := by simp
          refine Sigma.ext h1 ?_
          rw [Subtype.heq_iff_coe_eq (fun _ ↦ ?_)]
          · funext i; simp
          · dsimp only; rw [h1] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.card_eq_fintype_card

/-- Exact bridge at the identity: `multisetWalkCount (Finset.univ.val.map gen) n 1` equals
`closedWalkCount gen n`. -/
theorem multisetWalkCount_map_univ_one {ι : Type*} [Fintype ι] (gen : ι → G) (n : ℕ) :
    multisetWalkCount (Finset.univ.val.map gen) n 1 = closedWalkCount gen n :=
  multisetWalkCount_map_univ gen n 1

/-- Green series (cogrowth series) of a group `G` with respect to a multiset `S : Multiset G`,
defined as `∑_{n ≥ 0} multisetWalkCount S n 1 * Xⁿ ∈ ℤ⟦X⟧`. -/
@[expose]
noncomputable def multisetGreenSeries (S : Multiset G) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (multisetWalkCount S n 1 : ℤ)

/-- Definitional unfolding of `Group.multisetGreenSeries`. -/
theorem multisetGreenSeries_def (S : Multiset G) :
    multisetGreenSeries S = PowerSeries.mk fun n ↦ (multisetWalkCount S n 1 : ℤ) := rfl

/-- The `n`-th coefficient of `Group.multisetGreenSeries S` is `multisetWalkCount S n 1`. -/
@[simp]
theorem coeff_multisetGreenSeries (S : Multiset G) (n : ℕ) :
    PowerSeries.coeff n (multisetGreenSeries S) = (multisetWalkCount S n 1 : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `Group.multisetGreenSeries S` is `1`. -/
@[simp]
theorem constantCoeff_multisetGreenSeries (S : Multiset G) :
    PowerSeries.constantCoeff (multisetGreenSeries S) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_multisetGreenSeries,
    multisetWalkCount_zero_one, Nat.cast_one]

/-- Green series of a group `G` with respect to an indexed family `gen : ι → G`,
defined as `∑_{n ≥ 0} closedWalkCount gen n * Xⁿ ∈ ℤ⟦X⟧`. -/
@[expose]
noncomputable def greenSeries {ι : Type*} (gen : ι → G) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ (closedWalkCount gen n : ℤ)

/-- Definitional unfolding of `Group.greenSeries`. -/
theorem greenSeries_def {ι : Type*} (gen : ι → G) :
    greenSeries gen = PowerSeries.mk fun n ↦ (closedWalkCount gen n : ℤ) := rfl

/-- The `n`-th coefficient of `Group.greenSeries gen` is `closedWalkCount gen n`. -/
@[simp]
theorem coeff_greenSeries {ι : Type*} (gen : ι → G) (n : ℕ) :
    PowerSeries.coeff n (greenSeries gen) = (closedWalkCount gen n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `Group.greenSeries gen` is `1`. -/
@[simp]
theorem constantCoeff_greenSeries {ι : Type*} (gen : ι → G) :
    PowerSeries.constantCoeff (greenSeries gen) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_greenSeries,
    closedWalkCount_zero, Nat.cast_one]

/-- Green series of a finite subset `T : Finset G`, defined as `multisetGreenSeries T.val`. -/
@[expose]
noncomputable def finsetGreenSeries (T : Finset G) : ℤ⟦X⟧ :=
  multisetGreenSeries T.val

/-- Definitional unfolding of `Group.finsetGreenSeries`. -/
theorem finsetGreenSeries_def (T : Finset G) :
    finsetGreenSeries T = multisetGreenSeries T.val := rfl

/-- The `n`-th coefficient of `Group.finsetGreenSeries T` is `multisetWalkCount T.val n 1`. -/
@[simp]
theorem coeff_finsetGreenSeries (T : Finset G) (n : ℕ) :
    PowerSeries.coeff n (finsetGreenSeries T) = (multisetWalkCount T.val n 1 : ℤ) :=
  coeff_multisetGreenSeries T.val n

/-- For a finitely indexed family `gen : ι → G`, `greenSeries gen` agrees with
`multisetGreenSeries (Finset.univ.val.map gen)`. -/
theorem greenSeries_eq_multisetGreenSeries {ι : Type*} [Fintype ι] (gen : ι → G) :
    greenSeries gen = multisetGreenSeries (Finset.univ.val.map gen) := by
  ext n
  rw [coeff_greenSeries, coeff_multisetGreenSeries, multisetWalkCount_map_univ_one]

/-- A multiset `S : Multiset G` is a *generating multiset* of `G` if its underlying set generates
`G` as a subgroup. -/
@[expose]
def IsGeneratingMultiset (S : Multiset G) : Prop :=
  Subgroup.closure {g : G | g ∈ S} = ⊤

/-- Definitional unfolding of `Group.IsGeneratingMultiset`. -/
theorem isGeneratingMultiset_def (S : Multiset G) :
    IsGeneratingMultiset S = (Subgroup.closure {g : G | g ∈ S} = ⊤) := rfl

/-- Unfolding equivalence for `Group.IsGeneratingMultiset`. -/
theorem isGeneratingMultiset_iff {S : Multiset G} :
    IsGeneratingMultiset S ↔ Subgroup.closure {g : G | g ∈ S} = ⊤ := Iff.rfl

/-- For `[Fintype ι]`, the image multiset `Finset.univ.val.map gen` generates `G` if and only if
the family `gen` generates `G`. -/
theorem isGeneratingMultiset_map_univ_iff {ι : Type*} [Fintype ι] (gen : ι → G) :
    IsGeneratingMultiset (Finset.univ.val.map gen) ↔ IsGeneratingFamily gen := by
  rw [isGeneratingMultiset_iff, isGeneratingFamily_iff]
  have hset : {g : G | g ∈ Finset.univ.val.map gen} = Set.range gen := by
    ext g; simp
  rw [hset]

end BasicDefinitions

/-! ### Functoriality Under Injective Homomorphisms and Group Isomorphisms -/

section Functoriality

variable {H G : Type*} [Group H] [Group G]

/-- An injective group homomorphism `φ : H →* G` preserves multiset walk counts at every image
element `φ h`. -/
theorem multisetWalkCount_map_of_injective {φ : H →* G} (hφ : Function.Injective φ)
    (S : Multiset H) (n : ℕ) (h : H) :
    multisetWalkCount (S.map φ) n (φ h) = multisetWalkCount S n h := by
  classical
  induction n generalizing h with
  | zero =>
    rw [multisetWalkCount_zero, multisetWalkCount_zero]
    have hiff : φ h = 1 ↔ h = 1 := by
      rw [← map_one φ]
      exact hφ.eq_iff
    simp [hiff]
  | succ n ih =>
    rw [multisetWalkCount_succ, multisetWalkCount_succ, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun s _ ↦ ?_
    change multisetWalkCount (S.map φ) n (φ h * (φ s)⁻¹) = multisetWalkCount S n (h * s⁻¹)
    rw [← map_inv φ, ← map_mul φ, ih]

/-- An injective group homomorphism `φ : H →* G` preserves the multiset Green series:
`multisetGreenSeries (S.map φ) = multisetGreenSeries S`. -/
theorem multisetGreenSeries_map_of_injective {φ : H →* G} (hφ : Function.Injective φ)
    (S : Multiset H) :
    multisetGreenSeries (S.map φ) = multisetGreenSeries S := by
  ext n
  rw [coeff_multisetGreenSeries, coeff_multisetGreenSeries, ← map_one φ,
    multisetWalkCount_map_of_injective hφ S n 1]

/-- A group isomorphism `e : G ≃* H` preserves multiset walk counts. -/
theorem multisetWalkCount_map_mulEquiv (e : G ≃* H) (S : Multiset G) (n : ℕ) (g : G) :
    multisetWalkCount (S.map e) n (e g) = multisetWalkCount S n g :=
  multisetWalkCount_map_of_injective (φ := e.toMonoidHom) e.injective S n g

/-- A group isomorphism `e : G ≃* H` preserves the multiset Green series. -/
theorem multisetGreenSeries_map_mulEquiv (e : G ≃* H) (S : Multiset G) :
    multisetGreenSeries (S.map e) = multisetGreenSeries S :=
  multisetGreenSeries_map_of_injective (φ := e.toMonoidHom) e.injective S

end Functoriality

/-! ### Direct-Product Multiset-to-Set Lifting -/

section ProductLift

variable {G K : Type*} [Group G] [Group K] [Fintype K]

/-- Total walk count across the `K`-fiber of the direct-product lift equals the multiset walk count
for `A + Fintype.card K • B`. -/
private theorem sum_multisetWalkCount_prod_lift (A B : Multiset G) (n : ℕ) (g : G) :
    ∑ k : K, multisetWalkCount
        (A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)) n (g, k) =
      multisetWalkCount (A + Fintype.card K • B) n g := by
  classical
  set T : Multiset (G × K) :=
    A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)
  set S : Multiset G := A + Fintype.card K • B
  induction n generalizing g with
  | zero =>
    rw [multisetWalkCount_zero]
    by_cases hg : g = 1
    · subst hg
      rw [ite_eq_left rfl, Finset.sum_eq_single (1 : K)]
      · simp [multisetWalkCount_zero]
      · intro k _ hk
        have hne : ((1 : G), k) ≠ (1 : G × K) := fun h ↦ hk (congrArg Prod.snd h)
        simp [multisetWalkCount_zero, hne]
      · intro h; exact absurd (Finset.mem_univ 1) h
    · rw [ite_eq_right hg]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : (g, k) ≠ (1 : G × K) := fun h ↦ hg (congrArg Prod.fst h)
      simp [multisetWalkCount_zero, hne]
  | succ n ih =>
    have hstep : ∀ k : K, multisetWalkCount T (n + 1) (g, k) =
        (A.map fun a ↦ multisetWalkCount T n (g * a⁻¹, k)).sum +
        (B.map fun b ↦ ∑ h : K, multisetWalkCount T n (g * b⁻¹, k * h⁻¹)).sum := fun k ↦ by
      rw [multisetWalkCount_succ]
      simp only [T, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_bind,
        Multiset.sum_bind, Function.comp_def, Prod.inv_mk, Prod.mk_mul_mk, inv_one, mul_one]
      rfl
    simp_rw [hstep, Finset.sum_add_distrib]
    have hA : ∑ k : K, (A.map fun a ↦ multisetWalkCount T n (g * a⁻¹, k)).sum =
        (A.map fun a ↦ multisetWalkCount S n (g * a⁻¹)).sum := by
      have hgen : ∀ M : Multiset G,
          ∑ k : K, (M.map fun a ↦ multisetWalkCount T n (g * a⁻¹, k)).sum =
            (M.map fun a ↦ multisetWalkCount S n (g * a⁻¹)).sum := fun M ↦ by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons a s ihs =>
          simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih, ihs]
      exact hgen A
    have hB : ∑ k : K, (B.map fun b ↦ ∑ h : K, multisetWalkCount T n (g * b⁻¹, k * h⁻¹)).sum =
        Fintype.card K * (B.map fun b ↦ multisetWalkCount S n (g * b⁻¹)).sum := by
      have hinner : ∀ (b : G) (k : K),
          ∑ h : K, multisetWalkCount T n (g * b⁻¹, k * h⁻¹) =
            multisetWalkCount S n (g * b⁻¹) := fun b k ↦ by
        rw [← ih (g * b⁻¹)]
        exact Fintype.sum_equiv ((Equiv.inv K).trans (Equiv.mulLeft k)) _ _ fun h ↦ rfl
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hA, hB]
    rw [multisetWalkCount_succ]
    simp only [S, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      smul_eq_mul]

/-- Fiberwise lifting identity on `G × K`: for every `k : K`,
`d * W_T(n, (g, k)) + W_A(n, g) = (if k = 1 then d * W_A(n, g) else 0) + W_S(n, g)` where
`d = Fintype.card K`, `S = A + d • B`, and `T = A × {1} + B × K`. -/
private theorem card_mul_multisetWalkCount_prod_lift_aux (A B : Multiset G) (n : ℕ) (g : G)
    (k : K) :
    Fintype.card K * multisetWalkCount
        (A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)) n (g, k) +
      multisetWalkCount A n g =
    (by classical exact if k = 1 then Fintype.card K * multisetWalkCount A n g else 0) +
      multisetWalkCount (A + Fintype.card K • B) n g := by
  classical
  set d : ℕ := Fintype.card K
  set T : Multiset (G × K) :=
    A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)
  set S : Multiset G := A + d • B
  induction n generalizing g k with
  | zero =>
    by_cases hk : k = 1
    · subst hk
      by_cases hg : g = 1
      · subst hg; simp [multisetWalkCount_zero]
      · have hne : (g, (1 : K)) ≠ (1 : G × K) := fun h ↦ hg (congrArg Prod.fst h)
        simp [multisetWalkCount_zero, hg, hne]
    · have hne : (g, k) ≠ (1 : G × K) := fun h ↦ hk (congrArg Prod.snd h)
      simp [multisetWalkCount_zero, hk, hne]
  | succ n ih =>
    have hTsucc : multisetWalkCount T (n + 1) (g, k) =
        (A.map fun a ↦ multisetWalkCount T n (g * a⁻¹, k)).sum +
        (B.map fun b ↦ multisetWalkCount S n (g * b⁻¹)).sum := by
      rw [multisetWalkCount_succ]
      simp only [T, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_bind,
        Multiset.sum_bind, Function.comp_def, Prod.inv_mk, Prod.mk_mul_mk, inv_one, mul_one]
      congr 1
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun b _ ↦ ?_)
      change ∑ h : K, multisetWalkCount T n (g * b⁻¹, k * h⁻¹) = multisetWalkCount S n (g * b⁻¹)
      rw [← sum_multisetWalkCount_prod_lift A B n (g * b⁻¹)]
      exact Fintype.sum_equiv ((Equiv.inv K).trans (Equiv.mulLeft k)) _ _ fun h ↦ rfl
    have hSsucc : multisetWalkCount S (n + 1) g =
        (A.map fun a ↦ multisetWalkCount S n (g * a⁻¹)).sum +
        d * (B.map fun b ↦ multisetWalkCount S n (g * b⁻¹)).sum := by
      rw [multisetWalkCount_succ]
      simp only [S, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
        smul_eq_mul]
    have hA_ih : d * (A.map fun a ↦ multisetWalkCount T n (g * a⁻¹, k)).sum +
        (A.map fun a ↦ multisetWalkCount A n (g * a⁻¹)).sum =
        (if k = 1 then d * (A.map fun a ↦ multisetWalkCount A n (g * a⁻¹)).sum else 0) +
        (A.map fun a ↦ multisetWalkCount S n (g * a⁻¹)).sum := by
      have hterm : ∀ x : G, d * multisetWalkCount T n (g * x⁻¹, k) +
          multisetWalkCount A n (g * x⁻¹) =
          (if k = 1 then d * multisetWalkCount A n (g * x⁻¹) else 0) +
          multisetWalkCount S n (g * x⁻¹) := fun x ↦ ih (g * x⁻¹) k
      have hgen : ∀ M : Multiset G,
          d * (M.map fun a ↦ multisetWalkCount T n (g * a⁻¹, k)).sum +
          (M.map fun a ↦ multisetWalkCount A n (g * a⁻¹)).sum =
          (if k = 1 then d * (M.map fun a ↦ multisetWalkCount A n (g * a⁻¹)).sum else 0) +
          (M.map fun a ↦ multisetWalkCount S n (g * a⁻¹)).sum := fun M ↦ by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons a s ihs =>
          simp only [Multiset.map_cons, Multiset.sum_cons, mul_add]
          have ha := hterm a
          split_ifs at ha ihs ⊢ <;> omega
      exact hgen A
    rw [hTsucc, mul_add, hSsucc, multisetWalkCount_succ A n g]
    split_ifs at hA_ih ⊢ <;> omega

/-- **Direct-product multiset-to-set lifting for walk counts**: for any finite group `K` and
multisets `A, B : Multiset G`,
`multisetWalkCount (A + |K| • B) n g + (|K| - 1) * multisetWalkCount A n g`
equals `|K|` times the walk count in `G × K` with multiset `A × {1} + B × K` ending at `(g, 1)`. -/
theorem multisetWalkCount_prod_lift (A B : Multiset G) (n : ℕ) (g : G) :
    multisetWalkCount (A + Fintype.card K • B) n g +
      (Fintype.card K - 1) * multisetWalkCount A n g =
    Fintype.card K * multisetWalkCount
      (A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)) n (g, 1) := by
  have h := card_mul_multisetWalkCount_prod_lift_aux (K := K) A B n g 1
  simp only [ite_true] at h
  have hd : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
  have hsub : (Fintype.card K - 1) * multisetWalkCount A n g + multisetWalkCount A n g =
      Fintype.card K * multisetWalkCount A n g := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hd]
  omega

/-- **Direct-product multiset-to-set lifting for Green series**: in `ℤ⟦X⟧`,
`multisetGreenSeries (A + |K| • B)` equals
`|K| • multisetGreenSeries T - (|K| - 1) • multisetGreenSeries A` where `T = A × {1} + B × K`
in `G × K`. -/
theorem multisetGreenSeries_prod_lift (A B : Multiset G) :
    multisetGreenSeries (A + Fintype.card K • B) =
      (Fintype.card K : ℤ) • multisetGreenSeries
        (A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)) -
      ((Fintype.card K - 1 : ℕ) : ℤ) • multisetGreenSeries A := by
  ext n
  have hsmul : ∀ (c : ℤ) (f : ℤ⟦X⟧), PowerSeries.coeff n (c • f) = c * PowerSeries.coeff n f := by
    intro c f
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
  rw [map_sub, hsmul, hsmul, coeff_multisetGreenSeries, coeff_multisetGreenSeries,
    coeff_multisetGreenSeries]
  have hd : 1 ≤ Fintype.card K := Fintype.card_pos_iff.mpr ⟨1⟩
  have h := congrArg (Nat.cast : ℕ → ℤ) (multisetWalkCount_prod_lift (K := K) A B n 1)
  have h11 : ((1 : G), (1 : K)) = (1 : G × K) := rfl
  rw [h11] at h
  push_cast [hd] at h ⊢
  linarith

omit [Group G] in
/-- If `A` and `B` have no duplicate elements and are disjoint, then the lifted multiset
`A.map (·, 1) + B.bind (fun b ↦ Finset.univ.val.map (b, ·))` in `G × K` has no duplicates. -/
theorem nodup_prod_lift {A B : Multiset G} (hA : A.Nodup) (hB : B.Nodup)
    (hdisj : ∀ x : G, x ∈ A → x ∉ B) :
    (A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)).Nodup := by
  rw [Multiset.nodup_add]
  refine ⟨?_, ?_, ?_⟩
  · exact hA.map fun x y h ↦ congrArg Prod.fst h
  · rw [Multiset.nodup_bind]
    refine ⟨fun b _ ↦ (Finset.univ.nodup).map fun k₁ k₂ h ↦ congrArg Prod.snd h, ?_⟩
    obtain ⟨l, rfl, hl⟩ := Multiset.nodup_iff_pairwise.mp hB
    refine ⟨l, rfl, hl.imp fun {b₁ b₂} hne ↦ ?_⟩
    rw [Function.onFun, Multiset.disjoint_left]
    intro p hp₁ hp₂
    rw [Multiset.mem_map] at hp₁ hp₂
    obtain ⟨k₁, _, rfl⟩ := hp₁
    obtain ⟨k₂, _, hk⟩ := hp₂
    exact hne (congrArg Prod.fst hk).symm
  · rw [Multiset.disjoint_left]
    intro p hpA hpB
    rw [Multiset.mem_map] at hpA
    rw [Multiset.mem_bind] at hpB
    obtain ⟨a, ha, rfl⟩ := hpA
    obtain ⟨b, hb, hbk⟩ := hpB
    rw [Multiset.mem_map] at hbk
    obtain ⟨k, _, heq⟩ := hbk
    have hab : b = a := congrArg Prod.fst heq
    exact hdisj a ha (hab ▸ hb)

/-- If `A + B` generates `G` and `B` is nonempty, then the lifted multiset
`A.map (·, 1) + B.bind (fun b ↦ Finset.univ.val.map (b, ·))` generates `G × K`. -/
theorem isGeneratingMultiset_prod_lift {A B : Multiset G} (hAB : IsGeneratingMultiset (A + B))
    (hB : B ≠ 0) :
    IsGeneratingMultiset (A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)) := by
  rw [isGeneratingMultiset_iff] at hAB ⊢
  set T : Multiset (G × K) := A.map (·, (1 : K)) + B.bind fun b ↦ Finset.univ.val.map (b, ·)
  set H := Subgroup.closure {p : G × K | p ∈ T}
  obtain ⟨b₀, hb₀⟩ := Multiset.exists_mem_of_ne_zero hB
  have hmemB : ∀ b ∈ B, ∀ k : K, (b, k) ∈ T := fun b hb k ↦
    Multiset.mem_add.mpr (Or.inr (Multiset.mem_bind.mpr
      ⟨b, hb, Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩))
  have hmemA : ∀ a ∈ A, (a, (1 : K)) ∈ T := fun a ha ↦
    Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨a, ha, rfl⟩))
  have hK : ∀ k : K, ((1 : G), k) ∈ H := fun k ↦ by
    have hbk : (b₀, k) ∈ H := Subgroup.subset_closure (hmemB b₀ hb₀ k)
    have hb1 : (b₀, (1 : K)) ∈ H := Subgroup.subset_closure (hmemB b₀ hb₀ 1)
    simpa [Prod.inv_mk, Prod.mk_mul_mk] using H.mul_mem hbk (H.inv_mem hb1)
  have hG : ∀ g : G, (g, (1 : K)) ∈ H := fun g ↦ by
    have hinl : Subgroup.map (MonoidHom.inl G K) (Subgroup.closure {x : G | x ∈ A + B}) ≤ H := by
      rw [MonoidHom.map_closure]
      refine Subgroup.closure_mono ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases Multiset.mem_add.mp hx with hxA | hxB
      · exact hmemA x hxA
      · exact hmemB x hxB 1
    exact hinl ⟨g, hAB ▸ Subgroup.mem_top g, rfl⟩
  refine eq_top_iff.mpr fun ⟨g, k⟩ _ ↦ ?_
  simpa [Prod.mk_mul_mk] using H.mul_mem (hG g) (hK k)

end ProductLift

/-! ### Overgroup Congruence Lifting -/

section OvergroupCongruence

variable {H G : Type*} [Group H] [Group G]

/-- Adding a multiple `M • U` to a multiset `S` leaves all walk counts unchanged modulo `M`. -/
theorem multisetWalkCount_add_nsmul_modEq (S U : Multiset G) (M n : ℕ) (g : G) :
    multisetWalkCount (S + M • U) n g ≡ multisetWalkCount S n g [MOD M] := by
  induction n generalizing g with
  | zero => exact Nat.ModEq.rfl
  | succ n ih =>
    rw [multisetWalkCount_succ, multisetWalkCount_succ, Multiset.map_add, Multiset.sum_add,
      Multiset.map_nsmul, Multiset.sum_nsmul, smul_eq_mul]
    have hsum : (S.map fun s ↦ multisetWalkCount (S + M • U) n (g * s⁻¹)).sum ≡
        (S.map fun s ↦ multisetWalkCount S n (g * s⁻¹)).sum [MOD M] := by
      have hgen : ∀ A : Multiset G,
          (A.map fun s ↦ multisetWalkCount (S + M • U) n (g * s⁻¹)).sum ≡
          (A.map fun s ↦ multisetWalkCount S n (g * s⁻¹)).sum [MOD M] := fun A ↦ by
        induction A using Multiset.induction_on with
        | empty => exact Nat.ModEq.rfl
        | cons a s ihs =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          exact (ih (g * a⁻¹)).add ihs
      exact hgen S
    have hmul : M * (U.map fun u ↦ multisetWalkCount (S + M • U) n (g * u⁻¹)).sum ≡ 0 [MOD M] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M _)
    simpa only [add_zero] using hsum.add hmul

/-- **Overgroup congruence lifting for Green series**: for any injective homomorphism `φ : H →* G`,
multisets `S_H : Multiset H` and `U : Multiset G`, and modulus `M : ℕ`, every coefficient of
`multisetGreenSeries (S_H.map φ + M • U)` is congruent to the corresponding coefficient of
`multisetGreenSeries S_H` modulo `M`. -/
theorem dvd_coeff_multisetGreenSeries_add_nsmul_sub {φ : H →* G} (hφ : Function.Injective φ)
    (S_H : Multiset H) (U : Multiset G) (M n : ℕ) :
    (M : ℤ) ∣ (PowerSeries.coeff n (multisetGreenSeries (S_H.map φ + M • U)) -
      PowerSeries.coeff n (multisetGreenSeries S_H)) := by
  rw [coeff_multisetGreenSeries, coeff_multisetGreenSeries,
    ← multisetWalkCount_map_of_injective hφ S_H n 1, map_one φ]
  have hmod := multisetWalkCount_add_nsmul_modEq (S_H.map φ) U M n 1
  exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hmod.symm)

/-- Adding a positive multiple `M • U` of a generating multiset `U` to any multiset `S` produces a
generating multiset of `G`. -/
theorem isGeneratingMultiset_add_nsmul_of_right {U : Multiset G} (hU : IsGeneratingMultiset U)
    {M : ℕ} (hM : 0 < M) (S : Multiset G) :
    IsGeneratingMultiset (S + M • U) := by
  rw [isGeneratingMultiset_iff] at hU ⊢
  refine eq_top_iff.mpr (hU ▸ Subgroup.closure_mono fun g hg ↦ ?_)
  exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_nsmul.mpr ⟨hM.ne', hg⟩))

end OvergroupCongruence

/-! ### Green Series of `Multiplicative ℤ` with `{x, x⁻¹}` -/

section IntSymmetric

/-- The symmetric generating multiset `{x, x⁻¹}` of `Multiplicative ℤ`. -/
@[expose]
def intSymmetricMultiset : Multiset (Multiplicative ℤ) :=
  {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)}

/-- Definitional unfolding of `Group.intSymmetricMultiset`. -/
theorem intSymmetricMultiset_def :
    intSymmetricMultiset = {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-1 : ℤ)} := rfl

/-- `Group.intSymmetricMultiset` generates `Multiplicative ℤ`. -/
theorem isGeneratingMultiset_intSymmetricMultiset :
    IsGeneratingMultiset intSymmetricMultiset := by
  rw [isGeneratingMultiset_iff, eq_top_iff]
  intro g _
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure {x | x ∈ intSymmetricMultiset} :=
    Subgroup.subset_closure (by simp [intSymmetricMultiset])
  have hz := Subgroup.zpow_mem _ h1 (Multiplicative.toAdd g)
  have heq : Multiplicative.ofAdd (1 : ℤ) ^ Multiplicative.toAdd g = g := by
    rw [← ofAdd_zsmul, zsmul_eq_mul, mul_one, Int.cast_id, ofAdd_toAdd]
  rwa [heq] at hz

private theorem multisetWalkCount_intSymmetric_succ_ofAdd (n : ℕ) (a : ℤ) :
    multisetWalkCount intSymmetricMultiset (n + 1) (Multiplicative.ofAdd a) =
      multisetWalkCount intSymmetricMultiset n (Multiplicative.ofAdd (a - 1)) +
      multisetWalkCount intSymmetricMultiset n (Multiplicative.ofAdd (a + 1)) := by
  rw [multisetWalkCount_succ, intSymmetricMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  have h1 : Multiplicative.ofAdd a * (Multiplicative.ofAdd (1 : ℤ))⁻¹ =
      Multiplicative.ofAdd (a - 1) := by
    rw [← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
  have h2 : Multiplicative.ofAdd a * (Multiplicative.ofAdd (-1 : ℤ))⁻¹ =
      Multiplicative.ofAdd (a + 1) := by
    rw [← ofAdd_neg, neg_neg, ← ofAdd_add]
  rw [h1, h2]

private theorem walk_pascal_step (n d : ℕ) (hd : 0 < d) :
    (if d + 1 ≤ n ∧ Even (n - (d + 1)) then n.choose ((n - (d + 1)) / 2) else 0) +
    (if d - 1 ≤ n ∧ Even (n - (d - 1)) then n.choose ((n - (d - 1)) / 2) else 0) =
    if d ≤ n + 1 ∧ Even (n + 1 - d) then (n + 1).choose ((n + 1 - d) / 2) else 0 := by
  by_cases hcond : d ≤ n + 1 ∧ Even (n + 1 - d)
  · rw [ite_eq_left hcond]
    have hle2 : d - 1 ≤ n := by omega
    have hev2 : Even (n - (d - 1)) := by
      rw [Nat.even_iff]; have := Nat.even_iff.mp hcond.2; omega
    have hcond2 : d - 1 ≤ n ∧ Even (n - (d - 1)) := ⟨hle2, hev2⟩
    rw [ite_eq_left hcond2]
    by_cases hle1 : d + 1 ≤ n
    · have hev1 : Even (n - (d + 1)) := by
        rw [Nat.even_iff]; have := Nat.even_iff.mp hcond.2; omega
      have hcond1 : d + 1 ≤ n ∧ Even (n - (d + 1)) := ⟨hle1, hev1⟩
      rw [ite_eq_left hcond1]
      have hidx1 : (n - (d - 1)) / 2 = (n - (d + 1)) / 2 + 1 := by
        have := Nat.even_iff.mp hcond.2; omega
      have hidx2 : (n + 1 - d) / 2 = (n - (d + 1)) / 2 + 1 := by
        have := Nat.even_iff.mp hcond.2; omega
      rw [hidx1, hidx2, Nat.choose_succ_succ]
    · rw [ite_eq_right (fun h ↦ hle1 h.1), zero_add]
      have hdeq : d = n + 1 := by have := Nat.even_iff.mp hcond.2; omega
      subst hdeq
      simp
  · rw [ite_eq_right hcond]
    have hnot1 : ¬ (d + 1 ≤ n ∧ Even (n - (d + 1))) := fun ⟨_, hev⟩ ↦
      hcond ⟨by omega, by rw [Nat.even_iff]; have := Nat.even_iff.mp hev; omega⟩
    have hnot2 : ¬ (d - 1 ≤ n ∧ Even (n - (d - 1))) := fun ⟨_, hev⟩ ↦
      hcond ⟨by omega, by rw [Nat.even_iff]; have := Nat.even_iff.mp hev; omega⟩
    rw [ite_eq_right hnot1, ite_eq_right hnot2]

/-- Exact binomial formula for walk counts on `Multiplicative ℤ` with `{x, x⁻¹}`:
`multisetWalkCount intSymmetricMultiset n (ofAdd a)` equals `n.choose ((n - |a|) / 2)` when
`|a| ≤ n` and `n - |a|` is even, and `0` otherwise. -/
theorem multisetWalkCount_intSymmetric_eq (n : ℕ) (a : ℤ) :
    multisetWalkCount intSymmetricMultiset n (Multiplicative.ofAdd a) =
      if a.natAbs ≤ n ∧ Even (n - a.natAbs) then n.choose ((n - a.natAbs) / 2) else 0 := by
  induction n generalizing a with
  | zero =>
    rw [multisetWalkCount_zero]
    by_cases ha : a = 0
    · subst ha; simp
    · have hne : Multiplicative.ofAdd a ≠ (1 : Multiplicative ℤ) := by
        intro h; exact ha (Multiplicative.ofAdd.injective h)
      have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
      simp [hne, Nat.not_le.mpr hpos]
  | succ n ih =>
    rw [multisetWalkCount_intSymmetric_succ_ofAdd, ih (a - 1), ih (a + 1)]
    rcases lt_trichotomy a 0 with hneg | rfl | hpos
    · have hd : 0 < a.natAbs := Int.natAbs_pos.mpr hneg.ne
      have h1 : (a - 1).natAbs = a.natAbs + 1 := by omega
      have h2 : (a + 1).natAbs = a.natAbs - 1 := by omega
      rw [h1, h2]
      exact walk_pascal_step n a.natAbs hd
    · simp only [zero_sub, zero_add, Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero,
        Nat.zero_le, true_and, Nat.sub_zero]
      by_cases hev : Even (n + 1)
      · rw [ite_eq_left hev]
        have h1le : 1 ≤ n := by have := Nat.even_iff.mp hev; omega
        have hev' : Even (n - 1) := by rw [Nat.even_iff]; have := Nat.even_iff.mp hev; omega
        rw [ite_eq_left ⟨h1le, hev'⟩]
        obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := by
          have := Nat.even_iff.mp hev
          exact ⟨(n - 1) / 2, by omega⟩
        subst hm
        have hsub1 : (2 * m + 1 - 1) / 2 = m := by omega
        have hsub2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [hsub1, hsub2, ← two_mul, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
        have hsym : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
          rw [Nat.choose_symm_of_eq_add (by omega : 2 * m + 1 = m + (m + 1))]
        rw [Nat.choose_succ_succ (2 * m + 1) m, ← hsym, two_mul]
      · rw [ite_eq_right hev]
        have hnot : ¬ (1 ≤ n ∧ Even (n - 1)) := fun ⟨_, hev'⟩ ↦
          hev (by rw [Nat.even_iff]; have := Nat.even_iff.mp hev'; omega)
        rw [ite_eq_right hnot]
    · have hd : 0 < a.natAbs := Int.natAbs_pos.mpr hpos.ne'
      have h1 : (a - 1).natAbs = a.natAbs - 1 := by omega
      have h2 : (a + 1).natAbs = a.natAbs + 1 := by omega
      rw [h1, h2, add_comm]
      exact walk_pascal_step n a.natAbs hd

/-- Even-length closed walk count on `Multiplicative ℤ` with `{x, x⁻¹}` is `Nat.centralBinom k`. -/
theorem multisetWalkCount_intSymmetric_even (k : ℕ) :
    multisetWalkCount intSymmetricMultiset (2 * k) 1 = Nat.centralBinom k := by
  have h := multisetWalkCount_intSymmetric_eq (2 * k) 0
  have h1 : Multiplicative.ofAdd (0 : ℤ) = (1 : Multiplicative ℤ) := rfl
  rw [h1] at h
  rw [h]
  simp [Nat.centralBinom_eq_two_mul_choose]

/-- Odd-length closed walk count on `Multiplicative ℤ` with `{x, x⁻¹}` vanishes. -/
theorem multisetWalkCount_intSymmetric_odd (k : ℕ) :
    multisetWalkCount intSymmetricMultiset (2 * k + 1) 1 = 0 := by
  have h := multisetWalkCount_intSymmetric_eq (2 * k + 1) 0
  have h1 : Multiplicative.ofAdd (0 : ℤ) = (1 : Multiplicative ℤ) := rfl
  rw [h1] at h
  rw [h]
  simp

/-- The central binomial power series `∑_{k ≥ 0} C(2k, k) X^k ∈ ℤ⟦X⟧`. -/
private noncomputable def centralBinomSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (Nat.centralBinom k : ℤ)

private theorem coeff_centralBinomSeries (k : ℕ) :
    PowerSeries.coeff k centralBinomSeries = (Nat.centralBinom k : ℤ) :=
  PowerSeries.coeff_mk k _

private theorem one_sub_four_X_mul_centralBinomSeries_sq :
    (1 - 4 * PowerSeries.X) * centralBinomSeries ^ 2 = 1 := by
  let Q : ℤ⟦X⟧ := PowerSeries.rescale (-1 : ℤ) TauCeti.sqrtOneAddFour
  have hQ_sq : Q ^ 2 = 1 - 4 * PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (-1 : ℤ)) TauCeti.sqrtOneAddFour_sq
    simp only [map_pow, map_add, map_one, map_mul, map_ofNat, PowerSeries.rescale_neg_one_X] at h
    linear_combination h
  have hQ_deriv : PowerSeries.derivative Q = -2 * centralBinomSeries := by
    ext n
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale,
      TauCeti.coeff_succ_sqrtOneAddFour]
    have hcoeff : PowerSeries.coeff n (-2 * centralBinomSeries) =
        -2 * (Nat.centralBinom n : ℤ) := by
      rw [show (-2 : ℤ⟦X⟧) * centralBinomSeries = PowerSeries.C (-2 : ℤ) * centralBinomSeries by
        simp, PowerSeries.coeff_C_mul, coeff_centralBinomSeries]
    rw [hcoeff]
    have hcat : ((n + 1 : ℕ) : ℤ) * (catalan n : ℤ) = (Nat.centralBinom n : ℤ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom n
    have hsign : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ n = -1 := by
      rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc (-1 : ℤ) ^ (n + 1) * (2 * (-1 : ℤ) ^ n * (catalan n : ℤ)) * ((n : ℤ) + 1)
        = 2 * ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ n) * (((n + 1 : ℕ) : ℤ) * (catalan n : ℤ)) := by
          push_cast; ring
      _ = -2 * (Nat.centralBinom n : ℤ) := by rw [hsign, hcat]; ring
  have hderiv_sq := congrArg PowerSeries.derivative hQ_sq
  have hd_rhs : PowerSeries.derivative (1 - 4 * PowerSeries.X : ℤ⟦X⟧) = -4 := by
    rw [map_sub, PowerSeries.derivative_one,
      show (4 : ℤ⟦X⟧) * PowerSeries.X = PowerSeries.C (4 : ℤ) * PowerSeries.X by simp,
      Derivation.leibniz, PowerSeries.derivative_C, PowerSeries.derivative_X]
    simp
  rw [PowerSeries.derivative_pow, hd_rhs] at hderiv_sq
  simp only [Nat.cast_ofNat] at hderiv_sq
  rw [hQ_deriv] at hderiv_sq
  have h4 : (-4 : ℤ⟦X⟧) * (Q * centralBinomSeries - 1) = 0 := by
    linear_combination hderiv_sq
  have h4ne : (-4 : ℤ⟦X⟧) ≠ 0 := by
    intro h0
    have hconst := congrArg PowerSeries.constantCoeff h0
    simp only [map_neg, map_ofNat, map_zero] at hconst
    norm_num at hconst
  have hQmul : Q * centralBinomSeries = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h4ne)
  calc (1 - 4 * PowerSeries.X) * centralBinomSeries ^ 2
      = Q ^ 2 * centralBinomSeries ^ 2 := by rw [hQ_sq]
    _ = (Q * centralBinomSeries) ^ 2 := by ring
    _ = 1 := by rw [hQmul, one_pow]

/-- **Algebraic identity for the Green series of `Multiplicative ℤ` with `{x, x⁻¹}`**:
`(1 - 4 * X ^ 2) * (multisetGreenSeries intSymmetricMultiset) ^ 2 = 1` in `ℤ⟦X⟧`. -/
theorem one_sub_four_X_sq_mul_intSymmetric_greenSeries_sq :
    (1 - 4 * PowerSeries.X ^ 2) * (multisetGreenSeries intSymmetricMultiset) ^ 2 = 1 := by
  have hexp : PowerSeries.expand 2 (by decide) centralBinomSeries =
      multisetGreenSeries intSymmetricMultiset := by
    ext n
    rw [PowerSeries.coeff_expand, coeff_multisetGreenSeries]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, ite_eq_left (dvd_mul_right 2 k), Nat.mul_div_cancel_left k (by decide),
        coeff_centralBinomSeries, multisetWalkCount_intSymmetric_even]
    · have hndvd : ¬ 2 ∣ (2 * k + 1) := by omega
      rw [ite_eq_right hndvd, multisetWalkCount_intSymmetric_odd, Nat.cast_zero]
  have h := congrArg (PowerSeries.expand 2 (by decide)) one_sub_four_X_mul_centralBinomSeries_sq
  simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, PowerSeries.expand_X, hexp] at h
  exact h

/-- The rational Green series of `Multiplicative ℤ` with `{x, x⁻¹}` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_multisetGreenSeries_intSymmetric :
    IsAlgebraic (Polynomial ℚ)
      ((multisetGreenSeries intSymmetricMultiset).map (Int.castRingHom ℚ)) := by
  set F : ℚ⟦X⟧ := (multisetGreenSeries intSymmetricMultiset).map (Int.castRingHom ℚ)
  have hFsq : (1 - 4 * PowerSeries.X ^ 2) * F ^ 2 = 1 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℚ))
      one_sub_four_X_sq_mul_intSymmetric_greenSeries_sq
    simp only [map_mul, map_sub, map_one, map_ofNat, map_pow, PowerSeries.map_X] at h
    exact h
  refine ⟨Polynomial.C (1 - 4 * Polynomial.X ^ 2) * Polynomial.X ^ 2 - 1, fun h0 ↦ ?_, ?_⟩
  · have h2 := congrArg (fun p : (ℚ[X])[X] ↦ p.coeff 0) h0
    simp [Polynomial.coeff_C] at h2
  · simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
      map_ofNat]
    have hX : algebraMap ℚ[X] ℚ⟦X⟧ Polynomial.X = PowerSeries.X := by
      rw [PowerSeries.algebraMap_apply', Polynomial.coe_X, PowerSeries.map_X]
    rw [hX, hFsq, sub_self]

/-- The rational Green series of `Multiplicative ℤ` with `{x, x⁻¹}` is D-finite over `ℚ`. -/
theorem isDFinite_multisetGreenSeries_intSymmetric :
    PowerSeries.IsDFinite ℚ
      ((multisetGreenSeries intSymmetricMultiset).map (Int.castRingHom ℚ)) :=
  PowerSeries.isDFinite_of_isAlgebraic isAlgebraic_multisetGreenSeries_intSymmetric

end IntSymmetric

/-! ### Concrete Finite and Infinite Witnesses -/

section Witnesses

/-- Finite witness (`Multiplicative (ZMod 2)` with `{1}`): every length has exactly `1` closed
walk. -/
theorem multisetWalkCount_zmodTwo_one (n : ℕ) :
    multisetWalkCount ({(1 : Multiplicative (ZMod 2))} : Multiset (Multiplicative (ZMod 2))) n 1 =
      1 := by
  induction n with
  | zero => exact multisetWalkCount_zero_one _
  | succ n ih =>
    rw [multisetWalkCount_succ, Multiset.map_singleton, Multiset.sum_singleton, inv_one, mul_one,
      ih]

/-- Finite witness (`Multiplicative (ZMod 2)` with `{ofAdd 1}`): closed walk count is `1` at even
lengths and `0` at odd lengths. -/
theorem multisetWalkCount_zmodTwo_ofAdd_one (n : ℕ) :
    multisetWalkCount
        ({Multiplicative.ofAdd (1 : ZMod 2)} : Multiset (Multiplicative (ZMod 2))) n 1 =
      if Even n then 1 else 0 := by
  have hboth : ∀ m : ℕ,
      multisetWalkCount
          ({Multiplicative.ofAdd (1 : ZMod 2)} : Multiset (Multiplicative (ZMod 2))) m 1 =
        (if Even m then 1 else 0) ∧
      multisetWalkCount
          ({Multiplicative.ofAdd (1 : ZMod 2)} : Multiset (Multiplicative (ZMod 2))) m
          (Multiplicative.ofAdd (1 : ZMod 2)) =
        (if Even m then 0 else 1) := by
    intro m
    induction m with
    | zero =>
      have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := by
        intro h
        have h10 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
        exact one_ne_zero h10
      simp [multisetWalkCount_zero, hne]
    | succ m ih =>
      have hinv : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd (1 : ZMod 2) := by
        rw [← ofAdd_neg]; congr 1
      have hsq : Multiplicative.ofAdd (1 : ZMod 2) * (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = 1 :=
        mul_inv_cancel _
      constructor
      · rw [multisetWalkCount_succ, Multiset.map_singleton, Multiset.sum_singleton, one_mul, hinv,
          ih.2]
        by_cases hm : Even m <;> simp [Nat.even_add_one, ← Nat.not_even_iff_odd, hm]
      · rw [multisetWalkCount_succ, Multiset.map_singleton, Multiset.sum_singleton, hsq, ih.1]
        by_cases hm : Even m <;> simp [Nat.even_add_one, ← Nat.not_even_iff_odd, hm]
  exact (hboth n).1

/-- Infinite witness (`Multiplicative ℤ` with `{x, x⁻¹}`): there are `2` closed walks of length
`2`. -/
theorem multisetWalkCount_intSymmetric_two :
    multisetWalkCount intSymmetricMultiset 2 1 = 2 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, multisetWalkCount_intSymmetric_even 1]
  decide

/-- Infinite witness (`Multiplicative ℤ` with `{x, x⁻¹}`): there are `6` closed walks of length
`4`. -/
theorem multisetWalkCount_intSymmetric_four :
    multisetWalkCount intSymmetricMultiset 4 1 = 6 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, multisetWalkCount_intSymmetric_even 2]
  decide

end Witnesses

end Group

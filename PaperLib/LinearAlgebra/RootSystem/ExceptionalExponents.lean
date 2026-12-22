/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Element.Eigen
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Assembly
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SimplyLaced

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E6.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E7.Datum
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.E8.Datum

/-!
# Coxeter Exponents and Exceptional Root-Height Layer Counts

Defines `TauCeti.DynkinType.exponent`, `exponentList`, and `exponentPartition`, proves basic
positivity and sum identities for Coxeter exponents, provides shared height-counting lemmas on
simply connected root data, and establishes the height-layer vs. Coxeter-exponent equality for
the five exceptional Dynkin types `E₆`, `E₇`, `E₈`, `F₄`, and `G₂`.

## References

* Gennadiy Ilyuta, *The generalized Gassert-Shor formula as combinatorial Stokes theorem*,
  arXiv:2012.11505 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

/-! ## Coxeter Exponents of Dynkin Types -/

namespace TauCeti.DynkinType

open TauCeti.Coxeter (e6Exponents e7Exponents e8Exponents f4Exponents g2Exponents)

/-- The `i`-th Coxeter exponent of a Dynkin type `t`, indexed by `Fin t.rank`. -/
@[expose] def exponent (t : DynkinType) (i : Fin t.rank) : ℕ :=
  match t with
  | .A _ => i.val + 1 | .B _ => 2 * i.val + 1 | .C _ => 2 * i.val + 1
  | .D n => if i.val + 1 < n then 2 * i.val + 1 else n - 1
  | .E6 => e6Exponents.getD i.val 0 | .E7 => e7Exponents.getD i.val 0
  | .E8 => e8Exponents.getD i.val 0 | .F4 => f4Exponents.getD i.val 0
  | .G2 => g2Exponents.getD i.val 0

@[simp] theorem exponent_A (n : ℕ) (i : Fin n) : (A n).exponent i = i.val + 1 := rfl

@[simp] theorem exponent_B (n : ℕ) (i : Fin n) : (B n).exponent i = 2 * i.val + 1 := rfl

@[simp] theorem exponent_C (n : ℕ) (i : Fin n) : (C n).exponent i = 2 * i.val + 1 := rfl

theorem exponent_D (n : ℕ) (i : Fin n) :
    (D n).exponent i = if i.val + 1 < n then 2 * i.val + 1 else n - 1 := rfl

@[simp] theorem exponent_D_of_lt {n : ℕ} {i : Fin n} (hi : i.val + 1 < n) :
    (D n).exponent i = 2 * i.val + 1 := ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp] theorem exponent_D_last {n : ℕ} {i : Fin n} (hi : ¬ i.val + 1 < n) :
    (D n).exponent i = n - 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hi

@[simp] theorem exponent_E6 (i : Fin 6) : E6.exponent i = e6Exponents.getD i.val 0 := rfl

@[simp] theorem exponent_E7 (i : Fin 7) : E7.exponent i = e7Exponents.getD i.val 0 := rfl

@[simp] theorem exponent_E8 (i : Fin 8) : E8.exponent i = e8Exponents.getD i.val 0 := rfl

@[simp] theorem exponent_F4 (i : Fin 4) : F4.exponent i = f4Exponents.getD i.val 0 := rfl

@[simp] theorem exponent_G2 (i : Fin 2) : G2.exponent i = g2Exponents.getD i.val 0 := rfl

/-- The list of Coxeter exponents of a Dynkin type `t`. -/
def exponentList (t : DynkinType) : List ℕ := List.ofFn t.exponent

@[simp] theorem exponentList_length (t : DynkinType) : t.exponentList.length = t.rank := by
  simp [exponentList]

theorem getD_exponentList (t : DynkinType) (i : Fin t.rank) :
    t.exponentList.getD i.val 0 = t.exponent i := by simp [exponentList]

theorem exponentList_E6 : E6.exponentList = e6Exponents := by decide

theorem exponentList_E7 : E7.exponentList = e7Exponents := by decide

theorem exponentList_E8 : E8.exponentList = e8Exponents := by decide

theorem exponentList_F4 : F4.exponentList = f4Exponents := by decide

theorem exponentList_G2 : G2.exponentList = g2Exponents := by decide

/-- Every Coxeter exponent of a valid Dynkin type is at least `1`. -/
theorem one_le_exponent {t : DynkinType} (ht : t.Valid) (i : Fin t.rank) :
    1 ≤ t.exponent i := by
  cases t with
  | A _ | B _ | C _ => dsimp only [exponent]; omega
  | D _ => have := valid_D.mp ht; dsimp only [exponent]; split_ifs <;> omega
  | E6 | E7 | E8 | F4 | G2 => fin_cases i <;> decide

private lemma sum_exponent_congr {t : DynkinType} {r : ℕ} (hr : t.rank = r) (f : Fin r → ℕ)
    (hf : ∀ i : Fin r, t.exponent (Fin.cast hr.symm i) = f i) :
    ∑ i : Fin t.rank, t.exponent i = ∑ i : Fin r, f i := by
  rw [← Equiv.sum_comp (finCongr hr).symm t.exponent]; exact Finset.sum_congr rfl fun i _ ↦ hf i

private lemma card_filter_exponent_congr {t : DynkinType} {r : ℕ} (hr : t.rank = r)
    (f : Fin r → ℕ) (hf : ∀ i : Fin r, t.exponent (Fin.cast hr.symm i) = f i) (j : ℕ) :
    (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card =
      (Finset.univ.filter (fun i : Fin r ↦ j ≤ f i)).card := by
  subst hr; simp only [Fin.cast_refl, id_eq] at hf
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf i]

private lemma sum_fin_two_mul_add_one (n : ℕ) : ∑ i : Fin n, (2 * i.val + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, ih]; ring

/-- The sum of the Coxeter exponents of a valid Dynkin type equals the number of positive
roots. -/
theorem sum_exponent_eq_ncard_posRoots {t : DynkinType} (ht : t.Valid) :
    ∑ i : Fin t.rank, t.exponent i = t.numRoots / 2 := by
  cases t with
  | A n =>
    clear ht
    have h2 : 2 * ∑ i : Fin n, (i.val + 1) = n * (n + 1) := by
      induction n with | zero => simp | succ n ih =>
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; linarith
    rw [sum_exponent_congr (rank_A n) (fun i ↦ i.val + 1) (fun _ ↦ rfl), numRoots_A, ← h2,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  | B n =>
    rw [sum_exponent_congr (rank_B n) (fun i ↦ 2 * i.val + 1) (fun _ ↦ rfl), numRoots_B,
      sum_fin_two_mul_add_one]
    exact (Nat.mul_div_right (n ^ 2) (by decide : 0 < 2)).symm
  | C n =>
    rw [sum_exponent_congr (rank_C n) (fun i ↦ 2 * i.val + 1) (fun _ ↦ rfl), numRoots_C,
      sum_fin_two_mul_add_one]
    exact (Nat.mul_div_right (n ^ 2) (by decide : 0 < 2)).symm
  | D n =>
    have hn : 4 ≤ n := valid_D.mp ht
    rcases Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    rw [sum_exponent_congr (rank_D (m + 1))
      (fun i : Fin (m + 1) ↦ if i.val + 1 < m + 1 then 2 * i.val + 1 else m) (fun _ ↦ rfl),
      Fin.sum_univ_castSucc, numRoots_D]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hhead : ∑ j : Fin m, (if j.val + 1 < m + 1 then 2 * j.val + 1 else m) =
        ∑ j : Fin m, (2 * j.val + 1) :=
      Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt (by omega)
    rw [hhead, ite_eq_right_iff.mpr (by omega), sum_fin_two_mul_add_one, Nat.add_sub_cancel,
      show m ^ 2 + m = (m + 1) * m by ring, mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2)]
  | E6 | E7 | E8 | F4 | G2 => decide

/-- The partition of `∑ i, t.exponent i` whose parts are the Coxeter exponents of `t`. -/
@[expose] def exponentPartition {t : DynkinType} (ht : t.Valid) :
    Nat.Partition (∑ i : Fin t.rank, t.exponent i) where
  parts := Finset.univ.val.map t.exponent
  parts_pos := fun {m} hm ↦ by
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hm; exact one_le_exponent ht i
  parts_sum := by simp [Finset.sum_eq_multiset_sum]

@[simp] theorem exponentPartition_parts {t : DynkinType} (ht : t.Valid) :
    (exponentPartition ht).parts = Finset.univ.val.map t.exponent := rfl

/-! ## Shared Height-Counting Tools on Root Data -/

/-- The number of positive roots in the pinned simply connected root datum of `t` is
`t.numRoots / 2`. -/
theorem card_posRootsFinset_simplyConnected (t : DynkinType) (ht : t.Valid) :
    (posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)).card =
      t.numRoots / 2 := by
  rw [TauCeti.card_posRootsFinset, TauCeti.ncard_posRoots_eq_natCard_div_two, Nat.card_fin]

/-- If root `r` of the pinned simply connected root datum expands as `∑ i, c i • αᵢ` over the
simple roots `αᵢ`, then its height with respect to the pinned base equals `∑ i, c i`. -/
theorem height_eq_sum_simpleIndex (t : DynkinType) (ht : t.Valid) (r : Fin t.numRoots)
    {c : Fin t.rank → ℤ} (hroot : (t.simplyConnectedRootDatum ht).root r =
      ∑ i : Fin t.rank, c i • (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) :
    (t.simplyConnectedBase ht).height r = ∑ i : Fin t.rank, c i := by
  let coeff : Fin t.numRoots → ℤ := fun m ↦ if h : m.val < t.rank then c ⟨m.val, h⟩ else 0
  have hbij : ∀ {A : Type} [AddCommMonoid A] (g : Fin t.numRoots → A),
      ∑ m ∈ (t.simplyConnectedBase ht).support, g m = ∑ i : Fin t.rank, g (t.simpleIndex ht i) :=
    fun g ↦ (Finset.sum_bij (fun i _ ↦ t.simpleIndex ht i)
      (fun i _ ↦ (mem_support_simplyConnectedBase t ht).mpr (by rw [val_simpleIndex]; exact i.isLt))
      (fun _ _ _ _ h ↦ Fin.ext (by simpa [val_simpleIndex] using congrArg Fin.val h))
      (fun m hm ↦ ⟨⟨m.val, (mem_support_simplyConnectedBase t ht).mp hm⟩, Finset.mem_univ _,
        Fin.ext (val_simpleIndex t ht _)⟩) (fun _ _ ↦ rfl)).symm
  have hsup : (t.simplyConnectedRootDatum ht).root r = ∑ m ∈ (t.simplyConnectedBase ht).support,
      coeff m • (t.simplyConnectedRootDatum ht).root m := by
    rw [hroot, hbij (fun m ↦ coeff m • (t.simplyConnectedRootDatum ht).root m)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [coeff, val_simpleIndex]
  rw [RootPairing.Base.height_eq_sum hsup, hbij coeff]; simp [coeff, val_simpleIndex]

/-- For any valid simply-laced Dynkin type `t`, the height of root `r` in the pinned simply
connected root datum equals the sum of its coroot coordinates. -/
theorem height_simplyLaced (t : DynkinType) (ht : t.Valid) (hs : t.IsSimplyLaced)
    (r : Fin t.numRoots) :
    (t.simplyConnectedBase ht).height r =
      ∑ i : Fin t.rank, (t.simplyConnectedRootDatum ht).coroot r i :=
  height_eq_sum_simpleIndex t ht r (t.root_eq_sum_coroot_smul_root_simpleIndex ht hs r)

end TauCeti.DynkinType

namespace RootPairing.Base

open TauCeti (posRootsFinset mem_posRootsFinset mem_posRoots)

/-- Counting positive roots of height `j` via an injective map from a finite type `α` of the
same cardinality into `Φ⁺(P, b)` whose image roots all have positive integer heights `hht_val`. -/
theorem card_filter_height_eq_of_bij
    {ι R M N α : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Finite ι] [Fintype α] {P : RootPairing ι R M N} {b : P.Base}
    (toFun : α → ι) (hinj : Function.Injective toFun) (hht_val : α → ℕ)
    (hht : ∀ a : α, b.height (toFun a) = hht_val a) (hpos : ∀ a : α, 0 < hht_val a)
    (hcard : Fintype.card α = (posRootsFinset P b).card) (j : ℕ) :
    ((posRootsFinset P b).filter (fun r ↦ b.height r = (j : ℤ))).card =
      (Finset.univ.filter (fun a : α ↦ hht_val a = j)).card := by
  classical
  have hsub : Finset.univ.image toFun ⊆ posRootsFinset P b := by
    rintro _ ha; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
    rw [mem_posRootsFinset, mem_posRoots, RootPairing.Base.isPos_iff, hht a]
    exact Nat.cast_pos.mpr (hpos a)
  have himg : Finset.univ.image toFun = posRootsFinset P b :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard])
  refine (Finset.card_bij (fun a _ ↦ toFun a)
    (fun a ha ↦ Finset.mem_filter.mpr
      ⟨hsub (Finset.mem_image_of_mem _ (Finset.mem_univ a)),
       by rw [hht a, (Finset.mem_filter.mp ha).2]⟩)
    (fun _ _ _ _ h ↦ hinj h)
    (fun r hr ↦ by
      rw [Finset.mem_filter, ← himg, Finset.mem_image] at hr
      obtain ⟨⟨a, _, rfl⟩, hq⟩ := hr
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hht a] at hq; exact Int.ofNat.inj hq⟩, rfl⟩)).symm

end RootPairing.Base

/-! ## Exceptional Types E₆, E₇, E₈, F₄, G₂ -/

namespace TauCeti.DynkinType

section Exceptional

private lemma exceptional_count_eq {t : DynkinType} (ht : t.Valid) (K R maxH : ℕ)
    (hrank : t.rank = R) (hcard : t.numRoots / 2 = K) (posIdx : Fin K → Fin t.numRoots)
    (hinj : Function.Injective posIdx) (hval : Fin K → ℕ)
    (hht : ∀ k, (t.simplyConnectedBase ht).height (posIdx k) = (hval k : ℤ))
    (hpos : ∀ k, 0 < hval k) (exps : Fin R → ℕ)
    (hexp : ∀ i : Fin R, t.exponent (Fin.cast hrank.symm i) = exps i)
    (hmax1 : ∀ k, hval k ≤ maxH) (hmax2 : ∀ i, exps i ≤ maxH)
    (hcheck : ∀ j' : Fin maxH,
      (List.finRange K).countP (fun k ↦ decide (hval k = j'.val + 1)) =
      (List.finRange R).countP (fun i ↦ decide (j'.val + 1 ≤ exps i))) {j : ℕ} (hj : 1 ≤ j) :
    ((posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)).filter
      (fun r ↦ (t.simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin t.rank ↦ j ≤ t.exponent i)).card := by
  have hc : Fintype.card (Fin K) =
      (posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)).card := by
    rw [Fintype.card_fin, card_posRootsFinset_simplyConnected t ht, hcard]
  rw [RootPairing.Base.card_filter_height_eq_of_bij posIdx hinj hval hht hpos hc j,
    card_filter_exponent_congr hrank exps hexp]
  by_cases hjle : j ≤ maxH
  · have hck := hcheck ⟨j - 1, by omega⟩; rw [show j - 1 + 1 = j by omega] at hck
    have hl : ∀ {T : ℕ} (p : Fin T → Prop) [DecidablePred p],
        (Finset.univ.filter p).card = (List.finRange T).countP (fun x ↦ decide (p x)) :=
      fun {T} p _ ↦ by
        rw [Finset.card_filter, ← Finset.sum_filter_count_eq_countP, List.toFinset_finRange,
          Finset.sum_filter]
        exact Finset.sum_congr rfl fun x _ ↦ by
          rw [List.count_eq_one_of_mem (List.nodup_finRange T) (List.mem_finRange x)]
    rw [hl, hl]; exact hck
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
        have := hmax1 k; omega),
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ by
        have := hmax2 i; omega)]

private lemma sum_toNat_eq {n : ℕ} (v : Fin n → ℤ) (hnn : ∀ i, 0 ≤ v i) :
    ((∑ i : Fin n, (v i).toNat : ℕ) : ℤ) = ∑ i : Fin n, v i := by
  push_cast; exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnn i)

private noncomputable def weylWord (t : DynkinType) (ht : t.Valid) :
    List (Fin t.rank) → Fin t.rank → Fin t.numRoots
  | [], i => t.simpleIndex ht i
  | s :: rest, i => (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht s)
      (weylWord t ht rest i)

private def evalWeylCoroot {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    List (Fin r) → Fin r → (Fin r → ℤ)
  | [], i => Pi.single i 1
  | s :: rest, i => let v := evalWeylCoroot A rest i; v - (A s ⬝ᵥ v) • Pi.single s 1

private lemma coroot_weylWord (t : DynkinType) (ht : t.Valid) (w : List (Fin t.rank))
    (i : Fin t.rank) : (t.simplyConnectedRootDatum ht).coroot (weylWord t ht w i) =
      evalWeylCoroot t.cartanMatrix w i := by
  induction w with
  | nil => simp [weylWord, evalWeylCoroot]
  | cons s rest ih =>
    simp only [weylWord, evalWeylCoroot]
    rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot,
      t.coroot_simpleIndex ht s, ← RootPairing.root_coroot_eq_pairing,
      t.toLinearMap_simplyConnectedRootDatum_apply_apply ht, t.root_simpleIndex ht s, ih]

private def e6PosVec : Fin 36 → (Fin 6 → ℤ) := ![
  ![1,0,0,0,0,0], ![0,1,0,0,0,0], ![0,0,1,0,0,0], ![0,0,0,1,0,0], ![0,0,0,0,1,0], ![0,0,0,0,0,1],
  ![0,0,0,0,1,1], ![0,0,0,1,1,0], ![0,0,1,1,0,0], ![0,1,0,1,0,0], ![1,0,1,0,0,0], ![0,0,0,1,1,1],
  ![0,0,1,1,1,0], ![0,1,0,1,1,0], ![0,1,1,1,0,0], ![1,0,1,1,0,0], ![0,0,1,1,1,1], ![0,1,0,1,1,1],
  ![0,1,1,1,1,0], ![1,0,1,1,1,0], ![1,1,1,1,0,0], ![0,1,1,1,1,1], ![0,1,1,2,1,0], ![1,0,1,1,1,1],
  ![1,1,1,1,1,0], ![0,1,1,2,1,1], ![1,1,1,1,1,1], ![1,1,1,2,1,0], ![0,1,1,2,2,1], ![1,1,1,2,1,1],
  ![1,1,2,2,1,0], ![1,1,1,2,2,1], ![1,1,2,2,1,1], ![1,1,2,2,2,1], ![1,1,2,3,2,1], ![1,2,2,3,2,1]]

private def e6PosWord : Fin 36 → List (Fin 6) × Fin 6 := ![
  ([],0), ([],1), ([],2), ([],3), ([],4), ([],5), ([5],4), ([4],3), ([3],2), ([3],1), ([2],0),
  ([5,4],3), ([4,3],2), ([4,3],1), ([2,3],1), ([3,2],0), ([5,4,3],2), ([5,4,3],1), ([4,2,3],1),
  ([4,3,2],0), ([1,3,2],0), ([5,4,2,3],1), ([3,4,2,3],1), ([5,4,3,2],0), ([4,1,3,2],0),
  ([5,3,4,2,3],1), ([5,4,1,3,2],0), ([3,4,1,3,2],0), ([4,5,3,4,2,3],1), ([5,3,4,1,3,2],0),
  ([2,3,4,1,3,2],0), ([4,5,3,4,1,3,2],0), ([5,2,3,4,1,3,2],0), ([4,5,2,3,4,1,3,2],0),
  ([3,4,5,2,3,4,1,3,2],0), ([1,3,4,5,2,3,4,1,3,2],0)]

private lemma e6PosVec_nn : ∀ (k : Fin 36) (i : Fin 6), 0 ≤ e6PosVec k i := by decide

private lemma e6PosVec_pos : ∀ k : Fin 36, 0 < ∑ i : Fin 6, e6PosVec k i := by decide

/-- Root-height layer count matches the Coxeter-exponent tail count on the pinned simply
connected `E₆` root datum. -/
theorem simplyConnected_card_posRootsFinset_height_eq_E6 (ht : E6.Valid) {j : ℕ}
    (hj : 1 ≤ j) :
    ((posRootsFinset (E6.simplyConnectedRootDatum ht) (E6.simplyConnectedBase ht)).filter
      (fun r ↦ (E6.simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin E6.rank ↦ j ≤ E6.exponent i)).card := by
  let posIdx : Fin 36 → Fin E6.numRoots := fun k ↦ weylWord E6 ht (e6PosWord k).1 (e6PosWord k).2
  have heval : ∀ k : Fin 36,
      evalWeylCoroot (CartanMatrix.E 6) (e6PosWord k).1 (e6PosWord k).2 = e6PosVec k := by decide
  have hinjVec : Function.Injective e6PosVec := by decide
  have hcor : ∀ k : Fin 36, (E6.simplyConnectedRootDatum ht).coroot (posIdx k) =
      fun i : Fin E6.rank ↦ e6PosVec k ⟨i.val, i.isLt⟩ := fun k ↦ by
    have h1 := coroot_weylWord E6 ht (e6PosWord k).1 (e6PosWord k).2
    rw [cartanMatrix_E6] at h1; exact h1.trans (heval k)
  exact exceptional_count_eq ht 36 6 11 rank_E6 rfl posIdx
    (fun x y h ↦ hinjVec (funext fun i ↦ by
      have hc := congrFun (congrArg (E6.simplyConnectedRootDatum ht).coroot h) ⟨i.val, i.isLt⟩
      rwa [hcor x, hcor y] at hc))
    (fun k ↦ ∑ i : Fin 6, (e6PosVec k i).toNat)
    (fun k ↦ by
      rw [height_simplyLaced E6 ht isSimplyLaced_E6, hcor]
      exact (sum_toNat_eq _ (e6PosVec_nn k)).symm)
    (fun k ↦ by have := sum_toNat_eq (e6PosVec k) (e6PosVec_nn k); have := e6PosVec_pos k; omega)
    (fun i : Fin 6 ↦ E6.exponent i) (fun _ ↦ rfl) (by decide) (fun i ↦ by fin_cases i <;> decide)
    (by decide) hj

private lemma e7_pos_vec : ∀ k : Fin 63, 0 < ∑ i : Fin 7, e7PositiveCoroot k i := by decide

private lemma e7_nn : ∀ (k : Fin 63) (i : Fin 7), 0 ≤ e7PositiveCoroot k i := by decide

/-- Root-height layer count matches the Coxeter-exponent tail count on the pinned simply
connected `E₇` root datum. -/
theorem simplyConnected_card_posRootsFinset_height_eq_E7 (ht : E7.Valid) {j : ℕ}
    (hj : 1 ≤ j) :
    ((posRootsFinset (E7.simplyConnectedRootDatum ht) (E7.simplyConnectedBase ht)).filter
      (fun r ↦ (E7.simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin E7.rank ↦ j ≤ E7.exponent i)).card :=
  exceptional_count_eq ht 63 7 17 rank_E7 rfl (fun k ↦ Fin.castAdd 63 k)
    (Fin.castAdd_injective 63 63) (fun k ↦ ∑ i : Fin 7, (e7PositiveCoroot k i).toNat)
    (fun k ↦ by
      have hh := height_simplyLaced E7 ht isSimplyLaced_E7 (Fin.castAdd 63 k)
      have hcor : (E7.simplyConnectedRootDatum ht).coroot (Fin.castAdd 63 k) =
          e7Coroot (Fin.castAdd 63 k) := by
        rw [simplyConnectedRootDatum_E7 ht, e7SimplyConnectedRootDatum_coroot]; rfl
      rw [hh, Finset.sum_congr rfl fun i _ ↦ congrFun hcor i]
      simp only [e7Coroot_apply, Fin.val_castAdd, k.isLt, ↓reduceDIte, Fin.eta]
      exact (sum_toNat_eq _ (e7_nn k)).symm)
    (fun k ↦ by have := sum_toNat_eq (e7PositiveCoroot k) (e7_nn k); have := e7_pos_vec k; omega)
    (fun i : Fin 7 ↦ E7.exponent i) (fun _ ↦ rfl) (by decide) (fun i ↦ by fin_cases i <;> decide)
    (by decide) hj

private def e8PosTable : Fin 12 → Fin 10 → (Fin 8 → ℤ) := ![
  ![![1,0,0,0,0,0,0,0], ![0,1,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0], ![0,0,0,1,0,0,0,0],
    ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,1,0,0], ![0,0,0,0,0,0,1,0], ![0,0,0,0,0,0,0,1],
    ![0,0,0,0,0,0,1,1], ![0,0,0,0,0,1,1,0]],
  ![![0,0,0,0,1,1,0,0], ![0,0,0,1,1,0,0,0], ![0,0,1,1,0,0,0,0], ![0,1,0,1,0,0,0,0],
    ![1,0,1,0,0,0,0,0], ![0,0,0,0,0,1,1,1], ![0,0,0,0,1,1,1,0], ![0,0,0,1,1,1,0,0],
    ![0,0,1,1,1,0,0,0], ![0,1,0,1,1,0,0,0]],
  ![![0,1,1,1,0,0,0,0], ![1,0,1,1,0,0,0,0], ![0,0,0,0,1,1,1,1], ![0,0,0,1,1,1,1,0],
    ![0,0,1,1,1,1,0,0], ![0,1,0,1,1,1,0,0], ![0,1,1,1,1,0,0,0], ![1,0,1,1,1,0,0,0],
    ![1,1,1,1,0,0,0,0], ![0,0,0,1,1,1,1,1]],
  ![![0,0,1,1,1,1,1,0], ![0,1,0,1,1,1,1,0], ![0,1,1,1,1,1,0,0], ![0,1,1,2,1,0,0,0],
    ![1,0,1,1,1,1,0,0], ![1,1,1,1,1,0,0,0], ![0,0,1,1,1,1,1,1], ![0,1,0,1,1,1,1,1],
    ![0,1,1,1,1,1,1,0], ![0,1,1,2,1,1,0,0]],
  ![![1,0,1,1,1,1,1,0], ![1,1,1,1,1,1,0,0], ![1,1,1,2,1,0,0,0], ![0,1,1,1,1,1,1,1],
    ![0,1,1,2,1,1,1,0], ![0,1,1,2,2,1,0,0], ![1,0,1,1,1,1,1,1], ![1,1,1,1,1,1,1,0],
    ![1,1,1,2,1,1,0,0], ![1,1,2,2,1,0,0,0]],
  ![![0,1,1,2,1,1,1,1], ![0,1,1,2,2,1,1,0], ![1,1,1,1,1,1,1,1], ![1,1,1,2,1,1,1,0],
    ![1,1,1,2,2,1,0,0], ![1,1,2,2,1,1,0,0], ![0,1,1,2,2,1,1,1], ![0,1,1,2,2,2,1,0],
    ![1,1,1,2,1,1,1,1], ![1,1,1,2,2,1,1,0]],
  ![![1,1,2,2,1,1,1,0], ![1,1,2,2,2,1,0,0], ![0,1,1,2,2,2,1,1], ![1,1,1,2,2,1,1,1],
    ![1,1,1,2,2,2,1,0], ![1,1,2,2,1,1,1,1], ![1,1,2,2,2,1,1,0], ![1,1,2,3,2,1,0,0],
    ![0,1,1,2,2,2,2,1], ![1,1,1,2,2,2,1,1]],
  ![![1,1,2,2,2,1,1,1], ![1,1,2,2,2,2,1,0], ![1,1,2,3,2,1,1,0], ![1,2,2,3,2,1,0,0],
    ![1,1,1,2,2,2,2,1], ![1,1,2,2,2,2,1,1], ![1,1,2,3,2,1,1,1], ![1,1,2,3,2,2,1,0],
    ![1,2,2,3,2,1,1,0], ![1,1,2,2,2,2,2,1]],
  ![![1,1,2,3,2,2,1,1], ![1,1,2,3,3,2,1,0], ![1,2,2,3,2,1,1,1], ![1,2,2,3,2,2,1,0],
    ![1,1,2,3,2,2,2,1], ![1,1,2,3,3,2,1,1], ![1,2,2,3,2,2,1,1], ![1,2,2,3,3,2,1,0],
    ![1,1,2,3,3,2,2,1], ![1,2,2,3,2,2,2,1]],
  ![![1,2,2,3,3,2,1,1], ![1,2,2,4,3,2,1,0], ![1,1,2,3,3,3,2,1], ![1,2,2,3,3,2,2,1],
    ![1,2,2,4,3,2,1,1], ![1,2,3,4,3,2,1,0], ![1,2,2,3,3,3,2,1], ![1,2,2,4,3,2,2,1],
    ![1,2,3,4,3,2,1,1], ![2,2,3,4,3,2,1,0]],
  ![![1,2,2,4,3,3,2,1], ![1,2,3,4,3,2,2,1], ![2,2,3,4,3,2,1,1], ![1,2,2,4,4,3,2,1],
    ![1,2,3,4,3,3,2,1], ![2,2,3,4,3,2,2,1], ![1,2,3,4,4,3,2,1], ![2,2,3,4,3,3,2,1],
    ![1,2,3,5,4,3,2,1], ![2,2,3,4,4,3,2,1]],
  ![![1,3,3,5,4,3,2,1], ![2,2,3,5,4,3,2,1], ![2,2,4,5,4,3,2,1], ![2,3,3,5,4,3,2,1],
    ![2,3,4,5,4,3,2,1], ![2,3,4,6,4,3,2,1], ![2,3,4,6,5,3,2,1], ![2,3,4,6,5,4,2,1],
    ![2,3,4,6,5,4,3,1], ![2,3,4,6,5,4,3,2]]]

private def e8PosVec (k : Fin 120) : Fin 8 → ℤ :=
  e8PosTable ⟨k.val / 10, by omega⟩ ⟨k.val % 10, by omega⟩

private lemma e8PosVec_nn : ∀ (k : Fin 120) (i : Fin 8), 0 ≤ e8PosVec k i := by decide +kernel

private lemma e8PosVec_pos : ∀ k : Fin 120, 0 < ∑ i : Fin 8, e8PosVec k i := by decide +kernel

private lemma e8PosVec_norm_chunk (c : Fin 12) (i : Fin 10) :
    (e8PosVec ⟨10 * c + i, by omega⟩ ᵥ* CartanMatrix.E 8) ⬝ᵥ
      e8PosVec ⟨10 * c + i, by omega⟩ = 2 := by fin_cases c <;> decide +kernel +revert

/-- Root-height layer count matches the Coxeter-exponent tail count on the pinned simply
connected `E₈` root datum. -/
theorem simplyConnected_card_posRootsFinset_height_eq_E8 (ht : E8.Valid) {j : ℕ}
    (hj : 1 ≤ j) :
    ((posRootsFinset (E8.simplyConnectedRootDatum ht) (E8.simplyConnectedBase ht)).filter
      (fun r ↦ (E8.simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin E8.rank ↦ j ≤ E8.exponent i)).card := by
  have hnorm : ∀ k : Fin 120, (e8PosVec k ᵥ* CartanMatrix.E 8) ⬝ᵥ e8PosVec k = 2 := fun k ↦ by
    have hk : k = ⟨10 * (⟨k.val / 10, by omega⟩ : Fin 12) + (⟨k.val % 10, by omega⟩ : Fin 10),
        by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hk]; exact e8PosVec_norm_chunk _ _
  have hex : ∀ k : Fin 120, ∃ r : Fin 240, e8Coroot r = e8PosVec k :=
    fun k ↦ exists_e8Coroot_eq (hnorm k)
  let posIdx : Fin 120 → Fin E8.numRoots := fun k ↦ Classical.choose (hex k)
  have hcor : ∀ k : Fin 120, (E8.simplyConnectedRootDatum ht).coroot (posIdx k) = e8PosVec k :=
    fun k ↦ by
      rw [simplyConnectedRootDatum_E8, e8SimplyConnectedRootDatum_coroot]
      exact Classical.choose_spec (hex k)
  have hinjVec : Function.Injective e8PosVec := by decide +kernel
  exact exceptional_count_eq ht 120 8 29 rank_E8 rfl posIdx
    (fun x y h ↦ hinjVec (by rw [← hcor x, ← hcor y, h]))
    (fun k ↦ ∑ i : Fin 8, (e8PosVec k i).toNat)
    (fun k ↦ by
      rw [height_simplyLaced E8 ht isSimplyLaced_E8, hcor]
      exact (sum_toNat_eq _ (e8PosVec_nn k)).symm)
    (fun k ↦ by have := sum_toNat_eq (e8PosVec k) (e8PosVec_nn k); have := e8PosVec_pos k; omega)
    (fun i : Fin 8 ↦ E8.exponent i) (fun _ ↦ rfl) (by decide +kernel)
    (fun i ↦ by fin_cases i <;> decide) (by decide +kernel) hj

private def f4Inv : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 3, 4, 2; 3, 6, 8, 4; 2, 4, 6, 3; 1, 2, 3, 2]

private lemma f4_nn : ∀ (k : Fin 24) (i : Fin 4), 0 ≤ (f4Root (Fin.castAdd 24 k) ᵥ* f4Inv) i := by
  decide

private lemma f4_pos_vec : ∀ k : Fin 24,
    0 < ∑ i : Fin 4, (f4Root (Fin.castAdd 24 k) ᵥ* f4Inv) i := by decide

/-- Root-height layer count matches the Coxeter-exponent tail count on the pinned simply
connected `F₄` root datum. -/
theorem simplyConnected_card_posRootsFinset_height_eq_F4 (ht : F4.Valid) {j : ℕ}
    (hj : 1 ≤ j) :
    ((posRootsFinset (F4.simplyConnectedRootDatum ht) (F4.simplyConnectedBase ht)).filter
      (fun r ↦ (F4.simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin F4.rank ↦ j ≤ F4.exponent i)).card := by
  have hmul : f4Inv * CartanMatrix.F₄ = 1 := by decide
  have hexp : ∀ r : Fin 48, (F4.simplyConnectedRootDatum ht).root r =
      ∑ i : Fin 4, (f4Root r ᵥ* f4Inv) i •
        (F4.simplyConnectedRootDatum ht).root (F4.simpleIndex ht i) := fun r ↦ by
    rw [simplyConnectedRootDatum_F4]
    change f4SimplyConnectedRootDatum.root r =
      ∑ i : Fin 4, (f4Root r ᵥ* f4Inv) i • f4SimplyConnectedRootDatum.root (F4.simpleIndex ht i)
    rw [f4SimplyConnectedRootDatum_root]
    have hvec : (f4Root r ᵥ* f4Inv) ᵥ* CartanMatrix.F₄ = f4Root r := by
      rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]
    conv_lhs => rw [← hvec]
    ext k; rw [Matrix.vecMul_apply, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, simpleIndex_F4, f4Root_castAdd]
  exact exceptional_count_eq ht 24 4 11 rank_F4 rfl (Fin.castAdd 24) (Fin.castAdd_injective 24 24)
    (fun k ↦ ∑ i : Fin 4, ((f4Root (Fin.castAdd 24 k) ᵥ* f4Inv) i).toNat)
    (fun k ↦ by
      rw [height_eq_sum_simpleIndex F4 ht _ (hexp _)]; exact (sum_toNat_eq _ (f4_nn k)).symm)
    (fun k ↦ by have := sum_toNat_eq _ (f4_nn k); have := f4_pos_vec k; omega)
    (fun i : Fin 4 ↦ F4.exponent i) (fun _ ↦ rfl) (by decide) (fun i ↦ by fin_cases i <;> decide)
    (by decide) hj

private def g2PosVec : Fin 6 → Fin 2 → ℕ :=
  ![![1, 0], ![0, 1], ![1, 1], ![2, 1], ![3, 1], ![3, 2]]

/-- Root-height layer count matches the Coxeter-exponent tail count on the pinned simply
connected `G₂` root datum. -/
theorem simplyConnected_card_posRootsFinset_height_eq_G2 (ht : G2.Valid) {j : ℕ}
    (hj : 1 ≤ j) :
    ((posRootsFinset (G2.simplyConnectedRootDatum ht) (G2.simplyConnectedBase ht)).filter
      (fun r ↦ (G2.simplyConnectedBase ht).height r = (j : ℤ))).card =
      (Finset.univ.filter (fun i : Fin G2.rank ↦ j ≤ G2.exponent i)).card := by
  have hsum : ∀ k : Fin 6, g2Coeff (Fin.castAdd 6 k) 0 + g2Coeff (Fin.castAdd 6 k) 1 =
      ((g2PosVec k 0 + g2PosVec k 1 : ℕ) : ℤ) := fun k ↦ by
    simp only [g2Coeff_apply]; revert k; decide
  have hht : ∀ r : Fin 12,
      (G2.simplyConnectedBase ht).height r = g2Coeff r 0 + g2Coeff r 1 := fun r ↦ by
    have hexp : (G2.simplyConnectedRootDatum ht).root r = ∑ i : Fin 2, g2Coeff r i •
        (G2.simplyConnectedRootDatum ht).root (G2.simpleIndex ht i) := by
      rw [simplyConnectedRootDatum_G2]
      change g2SimplyConnectedRootDatum.root r =
        ∑ i : Fin 2, g2Coeff r i • g2SimplyConnectedRootDatum.root (G2.simpleIndex ht i)
      rw [g2SimplyConnectedRootDatum_root, g2Root_eq_smul_add_smul r,
        Fin.sum_univ_two, simpleIndex_G2, simpleIndex_G2]; rfl
    have hs := height_eq_sum_simpleIndex G2 ht r hexp
    change (G2.simplyConnectedBase ht).height r = ∑ i : Fin 2, g2Coeff r i at hs
    rw [hs, Fin.sum_univ_two]
  exact exceptional_count_eq ht 6 2 5 rank_G2 rfl (Fin.castAdd 6) (Fin.castAdd_injective 6 6)
    (fun k ↦ g2PosVec k 0 + g2PosVec k 1) (fun k ↦ (hht (Fin.castAdd 6 k)).trans (hsum k))
    (by decide) (fun i : Fin 2 ↦ G2.exponent i) (fun _ ↦ rfl) (by decide)
    (fun i ↦ by fin_cases i <;> decide) (by decide) hj

end Exceptional

end TauCeti.DynkinType

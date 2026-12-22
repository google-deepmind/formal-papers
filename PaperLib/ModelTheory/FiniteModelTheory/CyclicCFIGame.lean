/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.CyclicCFI
public import PaperLib.ModelTheory.FiniteModelTheory.RankLogicGame

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank-Logic Indistinguishability of Cyclic Prime-Power CFI Structures

This module constructs an explicit algebraic back-and-forth invariant (`cfiRankGameInvariant`)
between the untwisted and singly twisted cyclic `ZMod (2 ^ i)` CFI structures from
`PaperLib.ModelTheory.FiniteModelTheory.CyclicCFI`, using the `3`-ary tree group-algebra
operators from `PaperLib.ModelTheory.FiniteModelTheory.TreeChainAlgebra`. As a consequence, no
fixed uniform rank-logic (`FP + rk`) sentence can distinguish these non-isomorphic abelian-colored
structures.

## Main definitions

* `PaperLib.FiniteModelTheory.chainAlgMat`: matrix representation of an element of
  `(ZMod p)[Chain m q]` acting on ambient `r`-tuples.
* `PaperLib.FiniteModelTheory.cfiRankGameInvariant`: explicit `RankGameInvariant` of pebble bound
  `K` between `cfiStruct m i 0` and `cfiStruct m i (twistAt i 0)` for `i = 2 * K + 1` and
  `m = 2 * K + treeSize (2 * K) + 4`.

## Main results

* `PaperLib.FiniteModelTheory.chainAlgMat_one`, `PaperLib.FiniteModelTheory.chainAlgMat_mul`:
  `chainAlgMat` is a unital multiplicative representation of the `1`-chain group algebra.
* `PaperLib.FiniteModelTheory.cfiRankGameInvariant_rel_nil`: the empty tuple pair belongs to
  `cfiRankGameInvariant K`.
* `PaperLib.FiniteModelTheory.cfiFinStruct_fpRk_equiv`: every `FP + rk` sentence `φ` agrees on
  `cfiFinStruct m i 0` and `cfiFinStruct m i (twistAt i 0)` for `K = φ.elemVarDepth`.

## References

* A. Dawar and B. Holm, *Pebble games with algebraic rules*, Fundamenta Informaticae **150**(3–4),
  pp. 281–316, 2017.
* M. Lichter, *Separating Rank Logic from Polynomial Time*, Journal of the ACM **70**(2),
  pp. 14:1–14:53, 2023, DOI `10.1145/3572916`.
* Anatole Dahan, *Group Order Logic*, arXiv:2505.15359 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FiniteModelTheory

local instance instNeZeroTwoPowGame (i : ℕ) : NeZero (2 ^ i) :=
  ⟨Nat.ne_of_gt (Nat.two_pow_pos i)⟩

/-! ### 1. Ambient Chain-Algebra Matrix Representation -/

/-- Matrix representation of an element `α : AddMonoidAlgebra (ZMod p) (Chain m q)` acting on
ambient `r`-tuples `Fin r → AmbElem m q`. -/
noncomputable def chainAlgMat {m q p : ℕ} [NeZero q] (r : ℕ)
    (α : AddMonoidAlgebra (ZMod p) (Chain m q)) :
    Matrix (Fin r → AmbElem m q) (Fin r → AmbElem m q) (ZMod p) :=
  let _ := Classical.decEq (Fin r → AmbElem m q)
  Matrix.of fun y x => ∑ d : Chain m q, if (fun j => ambShift d (x j)) = y then α.coeff d else 0

/-- `chainAlgMat` maps `1` in the chain group algebra to the identity matrix. -/
@[simp] theorem chainAlgMat_one {m q p : ℕ} [NeZero q] (r : ℕ)
    [DecidableEq (Fin r → AmbElem m q)] :
    chainAlgMat (m := m) (q := q) (p := p) r 1 = 1 := by
  classical
  ext y x
  simp only [chainAlgMat, Matrix.of_apply, Matrix.one_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single (0 : Chain m q)]
  · simp [eq_comm]
  · intro d _ hd; simp [hd]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem coeff_sum_apply_game {R M ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R M) (a : M) :
    (∑ i ∈ s, f i).coeff a = ∑ i ∈ s, (f i).coeff a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx _ => simp [Finset.sum_insert hx]

private theorem coeff_mul_fintype {R M : Type*} [Semiring R] [AddCommMonoid M] [Fintype M]
    [DecidableEq M] (α β : AddMonoidAlgebra R M) (d : M) :
    (α * β).coeff d =
      ∑ d₁ : M, ∑ d₂ : M, if d₁ + d₂ = d then α.coeff d₁ * β.coeff d₂ else 0 := by
  classical
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum]
  rw [coeff_sum_apply_game]
  have h1 : ∑ d₁ ∈ α.coeff.support, (∑ d₂ ∈ β.coeff.support,
      AddMonoidAlgebra.single (d₁ + d₂) (α.coeff d₁ * β.coeff d₂)).coeff d =
      ∑ d₁ ∈ α.coeff.support, ∑ d₂ ∈ β.coeff.support,
        if d₁ + d₂ = d then α.coeff d₁ * β.coeff d₂ else 0 := by
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [coeff_sum_apply_game]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    simp [Finsupp.single_apply, eq_comm (a := d)]
  rw [h1, ← Finset.sum_subset (Finset.subset_univ α.coeff.support)]
  · refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ β.coeff.support)]
    intro d₂ _ hd₂
    have h0 : β.coeff d₂ = 0 := Classical.not_not.mp (mt Finsupp.mem_support_iff.mpr hd₂)
    simp [h0]
  · intro d₁ _ hd₁
    have h0 : α.coeff d₁ = 0 := Classical.not_not.mp (mt Finsupp.mem_support_iff.mpr hd₁)
    simp [h0]

/-- `chainAlgMat` is multiplicative on the chain group algebra. -/
@[simp] theorem chainAlgMat_mul {m q p : ℕ} [NeZero q] (r : ℕ)
    (α β : AddMonoidAlgebra (ZMod p) (Chain m q)) :
    chainAlgMat r (α * β) = chainAlgMat r α * chainAlgMat r β := by
  classical
  ext y x
  simp only [Matrix.mul_apply, chainAlgMat, Matrix.of_apply, coeff_mul_fintype]
  have hLHS : ∑ d : Chain m q, (if (fun j => ambShift d (x j)) = y then
        ∑ d₁ : Chain m q, ∑ d₂ : Chain m q, if d₁ + d₂ = d then α.coeff d₁ * β.coeff d₂ else 0
      else 0) =
      ∑ d₁ : Chain m q, ∑ d₂ : Chain m q,
        if (fun j => ambShift (d₁ + d₂) (x j)) = y then α.coeff d₁ * β.coeff d₂ else 0 := by
    trans ∑ d : Chain m q, ∑ d₁ : Chain m q, ∑ d₂ : Chain m q,
        if (fun j => ambShift d (x j)) = y ∧ d₁ + d₂ = d then α.coeff d₁ * β.coeff d₂ else 0
    · refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h
      · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => by simp [h]
      · simp [h]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Finset.sum_eq_single (d₁ + d₂)]
      · simp
      · intro d _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hRHS : ∑ z : Fin r → AmbElem m q,
      (∑ d₁ : Chain m q, if (fun j => ambShift d₁ (z j)) = y then α.coeff d₁ else 0) *
      (∑ d₂ : Chain m q, if (fun j => ambShift d₂ (x j)) = z then β.coeff d₂ else 0) =
      ∑ d₁ : Chain m q, ∑ d₂ : Chain m q,
        if (fun j => ambShift (d₁ + d₂) (x j)) = y then α.coeff d₁ * β.coeff d₂ else 0 := by
    trans ∑ z : Fin r → AmbElem m q, ∑ d₁ : Chain m q, ∑ d₂ : Chain m q,
        if (fun j => ambShift d₁ (z j)) = y ∧ (fun j => ambShift d₂ (x j)) = z then
          α.coeff d₁ * β.coeff d₂ else 0
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs <;> simp_all
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Finset.sum_eq_single (fun j => ambShift d₂ (x j))]
      · simp [ambShift_add]
      · intro z _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact hLHS.trans hRHS.symm

private theorem coeff_mapDomain_fintype {R M N : Type*} [Semiring R] [Fintype M] [DecidableEq N]
    (f : M → N) (α : AddMonoidAlgebra R M) (c₀ : N) :
    (AddMonoidAlgebra.mapDomain f α).coeff c₀ =
      ∑ d : M, if f d = c₀ then α.coeff d else 0 := by
  classical
  have hα : α = ∑ d ∈ α.coeff.support, AddMonoidAlgebra.single d (α.coeff d) := by
    ext d
    rw [coeff_sum_apply_game]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq,
      Finsupp.mem_support_iff, ne_eq, ite_not]
    split_ifs with h <;> simp [h]
  have hmap : AddMonoidAlgebra.mapDomain f α =
      ∑ d ∈ α.coeff.support, AddMonoidAlgebra.single (f d) (α.coeff d) := by
    conv_lhs => rw [hα]
    induction α.coeff.support using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.mapDomain_add,
        AddMonoidAlgebra.mapDomain_single, ih]
  rw [hmap, coeff_sum_apply_game]
  trans ∑ d ∈ α.coeff.support, if f d = c₀ then α.coeff d else 0
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp [Finsupp.single_apply, eq_comm (a := c₀)]
  · rw [← Finset.sum_subset (Finset.subset_univ α.coeff.support)]
    intro d _ hd
    have h0 : α.coeff d = 0 := Classical.not_not.mp (mt Finsupp.mem_support_iff.mpr hd)
    simp [h0]

private theorem chainAlgMat_eq_projChain {m q p : ℕ} [NeZero q] (r : ℕ)
    (U : Finset (Fin m)) (α : AddMonoidAlgebra (ZMod p) (Chain m q))
    (y x : Fin r → AmbElem m q) (hU : ambTupleSupport x ⊆ U ∨ ambTupleSupport y ⊆ U) :
    chainAlgMat r α y x =
      chainAlgMat r (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U) α) y x := by
  classical
  have hsupp_eq : ∀ d : Chain m q, (fun j => ambShift d (x j)) = y →
      ambTupleSupport x = ambTupleSupport y := by
    intro d hxy
    subst hxy
    simp [ambTupleSupport_eq_biUnion]
  have hcond : ∀ d : Chain m q,
      ((fun j => ambShift d (x j)) = y) ↔ ((fun j => ambShift (projChain U d) (x j)) = y) := by
    intro d
    by_cases hUx : ambTupleSupport x ⊆ U
    · have hact : (fun j => ambShift (projChain U d) (x j)) = (fun j => ambShift d (x j)) :=
        funext fun j => ambShift_projChain d
          ((Finset.subset_biUnion_of_mem _ (Finset.mem_univ j)).trans hUx)
      rw [hact]
    · have hUy : ambTupleSupport y ⊆ U := hU.resolve_left hUx
      constructor
      · intro h; exact absurd (hsupp_eq d h ▸ hUy) hUx
      · intro h; exact absurd (hsupp_eq (projChain U d) h ▸ hUy) hUx
  simp only [chainAlgMat, Matrix.of_apply]
  trans ∑ d : Chain m q, if (fun j => ambShift (projChain U d) (x j)) = y then α.coeff d else 0
  · refine Finset.sum_congr rfl fun d _ => by simp only [hcond d]
  · trans ∑ c₀ : Chain m q, ∑ d : Chain m q,
        if (fun j => ambShift c₀ (x j)) = y ∧ projChain U d = c₀ then α.coeff d else 0
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single (projChain U d)]
      · simp
      · intro c₀ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_congr rfl fun c₀ _ => ?_
      rw [AddMonoidAlgebra.mapDomainRingHom_apply, coeff_mapDomain_fintype]
      split_ifs with h
      · refine Finset.sum_congr rfl fun d _ => by simp [h]
      · simp [h]

/-! ### 2. Partial Isomorphisms and the `FP + rk` Game Invariant -/

/-- Partial identity map from `CFIElem m (2^i) 0` to `CFIElem m (2^i) (twistAt i u₀)` on all
elements whose support excludes `u₀`. -/
noncomputable def castAway {m i : ℕ} (hm : 2 ≤ m) (u₀ : Fin m) :
    CFIElem m (2 ^ i) 0 → CFIElem m (2 ^ i) (twistAt i u₀)
  | .inl ⟨v, α⟩ =>
      if h : v = u₀ then .inl ⟨v, (nonempty_vertGadget hm (twistAt i u₀) v).some⟩
      else .inl ⟨v, ⟨α.val, by simp [α.property, h]⟩⟩
  | .inr p => .inr p

private theorem ambOfElem_castAway {m i : ℕ} (hm : 2 ≤ m) (u₀ : Fin m)
    {x : CFIElem m (2 ^ i) 0} (hx : u₀ ∉ elemSupport x) :
    ambOfElem (castAway hm u₀ x) = ambOfElem x := by
  rcases x with ⟨v, α⟩ | ⟨e, a⟩
  · have hne : v ≠ u₀ := fun h => hx (by simp [h])
    simp [castAway, hne]
  · rfl

/-- Helper map combining `castAway` away from `u₀` with the global isomorphism `shiftElem c`
moving the twist from `u₀` to `v0`. -/
noncomputable def cfiPartialIso {m i : ℕ} (hm : 2 ≤ m) (v0 u₀ : Fin m) (c : Chain m (2 ^ i))
    (hbd : ∀ w, boundary c w = twistAt i v0 w - twistAt i u₀ w) :
    CFIElem m (2 ^ i) 0 → CFIElem m (2 ^ i) (twistAt i v0) :=
  shiftElem c (fun w => by rw [hbd w]; ring) ∘ castAway hm u₀

private theorem ambOfElem_cfiPartialIso {m i : ℕ} (hm : 2 ≤ m) (v0 u₀ : Fin m)
    (c : Chain m (2 ^ i)) (hbd : ∀ w, boundary c w = twistAt i v0 w - twistAt i u₀ w)
    {x : CFIElem m (2 ^ i) 0} (hx : u₀ ∉ elemSupport x) :
    ambOfElem (cfiPartialIso hm v0 u₀ c hbd x) = ambShift c (ambOfElem x) := by
  simp only [cfiPartialIso, Function.comp_apply, ambOfElem_shiftElem, ambOfElem_castAway hm u₀ hx]

private theorem exists_three_outside {m : ℕ} (S : Finset (Fin m)) (h : S.card + 3 ≤ m) :
    ∃ w₁ w₂ w₃ : Fin m, w₁ ∉ S ∧ w₂ ∉ S ∧ w₃ ∉ S ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ := by
  have h1 : S.card < (Finset.univ : Finset (Fin m)).card := by simp; omega
  obtain ⟨w₁, _, hw₁⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  have h2 : (insert w₁ S).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_insert_of_notMem hw₁]; simp; omega
  obtain ⟨w₂, _, hw₂⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
  have h3 : (insert w₂ (insert w₁ S)).card < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_insert_of_notMem hw₂, Finset.card_insert_of_notMem hw₁]; simp; omega
  obtain ⟨w₃, _, hw₃⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  simp only [Finset.mem_insert, not_or] at hw₂ hw₃
  exact ⟨w₁, w₂, w₃, hw₁, hw₂.2, hw₃.2.2, Ne.symm hw₂.1, Ne.symm hw₃.2.1, Ne.symm hw₃.1⟩

/-- The back-and-forth tuple relation for `cfiRankGameInvariant`. -/
@[expose] def cfiGameRel (K : ℕ) {k : ℕ} (_hk : k ≤ K)
    (u : Fin k → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1)) 0)
    (v : Fin k → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1))
      (twistAt (2 * K + 1) ⟨0, by omega⟩)) : Prop :=
  ∃ (u₀ : Fin (2 * K + treeSize (2 * K) + 4))
    (c : Chain (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1)))
    (hbd : ∀ w, boundary c w =
      twistAt (2 * K + 1) ⟨0, by omega⟩ w - twistAt (2 * K + 1) u₀ w),
    u₀ ∉ tupleSupport u ∧ ∀ j, cfiPartialIso (by omega) ⟨0, by omega⟩ u₀ c hbd (u j) = v j

private theorem cfiGame_reindex (K : ℕ) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ K) (hk₂ : k₂ ≤ K)
    (g : Fin k₁ → Fin k₂)
    (u : Fin k₂ → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1)) 0)
    (v : Fin k₂ → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1))
      (twistAt (2 * K + 1) ⟨0, by omega⟩))
    (hrel : cfiGameRel K hk₂ u v) : cfiGameRel K hk₁ (u ∘ g) (v ∘ g) := by
  rcases hrel with ⟨u₀, c, hbd, hu₀, hmap⟩
  refine ⟨u₀, c, hbd, fun hmem => hu₀ ?_, fun j => hmap (g j)⟩
  rw [mem_tupleSupport] at hmem ⊢
  rcases hmem with ⟨j, hj⟩
  exact ⟨g j, hj⟩

private theorem cfiGame_eq_iff (K : ℕ) {k : ℕ} (hk : k ≤ K)
    (u : Fin k → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1)) 0)
    (v : Fin k → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1))
      (twistAt (2 * K + 1) ⟨0, by omega⟩))
    (hrel : cfiGameRel K hk u v) (j₁ j₂ : Fin k) : u j₁ = u j₂ ↔ v j₁ = v j₂ := by
  rcases hrel with ⟨u₀, c, hbd, hu₀, hmap⟩
  have hnot : ∀ j, u₀ ∉ elemSupport (u j) := fun j hj =>
    hu₀ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
  rw [← hmap j₁, ← hmap j₂]
  constructor
  · intro h; rw [h]
  · intro h
    have hamb := congrArg ambOfElem h
    rw [ambOfElem_cfiPartialIso (by omega) ⟨0, by omega⟩ u₀ c hbd (hnot j₁),
      ambOfElem_cfiPartialIso (by omega) ⟨0, by omega⟩ u₀ c hbd (hnot j₂)] at hamb
    have hback := congrArg (ambShift (-c)) hamb
    rw [← ambShift_add, ← ambShift_add, neg_add_cancel, ambShift_zero, ambShift_zero] at hback
    exact ambOfElem_injective hback

private theorem cfiGame_rel_iff (K : ℕ) {k : ℕ} (hk : k ≤ K)
    (u : Fin k → (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1) 0).A)
    (v : Fin k → (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1)
      (twistAt (2 * K + 1) ⟨0, Nat.zero_lt_succ _⟩)).A)
    (hrel : cfiGameRel K hk u v) (r : (abelianColoredSig cfiSig).Rel)
    (aE : Fin ((abelianColoredSig cfiSig).arity r).1 → Fin k)
    (ns : Fin ((abelianColoredSig cfiSig).arity r).2 →
      NumSort (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1) 0).A) :
    (u ∘ aE, ns) ∈ (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1) 0).relMap r ↔
      (v ∘ aE, Fin.cast (congrArg (· + 1) (card_cfiElem_eq (by omega) 0
        (twistAt (2 * K + 1) (⟨0, Nat.zero_lt_succ _⟩ : Fin (2 * K + treeSize (2 * K) + 4))))) ∘
        ns) ∈ (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1)
          (twistAt (2 * K + 1)
            (⟨0, Nat.zero_lt_succ _⟩ : Fin (2 * K + treeSize (2 * K) + 4)))).relMap r := by
  rcases hrel with ⟨u₀, c, hbd, hu₀, hmap⟩
  let m : ℕ := 2 * K + treeSize (2 * K) + 4
  let i : ℕ := 2 * K + 1
  have hm : 2 ≤ m := by omega
  let v0 : Fin m := ⟨0, by omega⟩
  have hcard : Fintype.card (cfiStruct m i 0).A = Fintype.card (cfiStruct m i (twistAt i v0)).A :=
    card_cfiElem_eq hm 0 (twistAt i v0)
  have hnot : ∀ j, u₀ ∉ elemSupport (u j) := fun j hj =>
    hu₀ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
  let iso := shiftElemIso (i := i) (f := twistAt i u₀) (g := twistAt i v0) c
    (fun w => by rw [hbd w]; ring)
  have hcard_0u : Fintype.card (cfiStruct m i 0).A + 1 =
      Fintype.card (cfiStruct m i (twistAt i u₀)).A + 1 :=
    congrArg (· + 1) (card_cfiElem_eq hm 0 (twistAt i u₀))
  have hcard_uv : Fintype.card (cfiStruct m i (twistAt i u₀)).A + 1 =
      Fintype.card (cfiStruct m i (twistAt i v0)).A + 1 :=
    congrArg (· + 1) (Fintype.card_congr iso.toEquiv)
  have hiso_rel := iso.map_rel_iff' r (castAway hm u₀ ∘ u ∘ aE) (Fin.cast hcard_0u ∘ ns)
  have hcomp_v : iso.toEquiv ∘ castAway hm u₀ ∘ u ∘ aE = v ∘ aE := by
    funext j
    simp only [Function.comp_apply, iso, shiftElemIso_toEquiv]
    exact (shiftElemEquiv_apply c (fun w => by rw [hbd w]; ring)
      (castAway hm u₀ (u (aE j)))).trans (hmap (aE j))
  have hcast_ns : Fin.cast hcard_uv ∘ Fin.cast hcard_0u ∘ ns =
      Fin.cast (congrArg (· + 1) hcard) ∘ ns := funext fun j => Fin.ext rfl
  rw [hcomp_v, hcast_ns] at hiso_rel
  refine Iff.trans ?_ hiso_rel.symm
  cases r with
  | base b =>
    cases b
    · change cfiEdge (u (aE ⟨0, by decide⟩)) (u (aE ⟨1, by decide⟩)) ↔
        cfiEdge (castAway hm u₀ (u (aE ⟨0, by decide⟩)))
          (castAway hm u₀ (u (aE ⟨1, by decide⟩)))
      have h0 := hnot (aE ⟨0, by decide⟩)
      rcases hx0 : u (aE ⟨0, by decide⟩) with ⟨w₀, α₀⟩ | ⟨e₀, a₀⟩ <;>
        rcases hx1 : u (aE ⟨1, by decide⟩) with ⟨w₁, α₁⟩ | ⟨e₁, a₁⟩
      · have hw0 : w₀ ≠ u₀ := fun h => by
          rw [hx0] at h0; exact h0 (by simp [h])
        by_cases hw1 : w₁ = u₀ <;> simp [castAway, hw0, hw1]
      · have hw0 : w₀ ≠ u₀ := fun h => by
          rw [hx0] at h0; exact h0 (by simp [h])
        simp only [castAway, hw0, ↓reduceDIte]
        rfl
      · by_cases hw1 : w₁ = u₀ <;> simp [castAway, hw1]
      · simp [castAway]
    · change (u (aE ⟨0, by decide⟩)).isLeft ↔ (castAway hm u₀ (u (aE ⟨0, by decide⟩))).isLeft
      rcases u (aE ⟨0, by decide⟩) with ⟨w₀, α₀⟩ | ⟨e₀, a₀⟩
      · by_cases hw : w₀ = u₀ <;> simp [castAway, hw]
      · rfl
  | preord =>
    let x0 : CFIElem m (2 ^ i) 0 := u (aE ⟨0, by decide⟩)
    let x1 : CFIElem m (2 ^ i) 0 := u (aE ⟨1, by decide⟩)
    change (cfiColorKey x0).val ≤ (cfiColorKey x1).val ↔
      (cfiColorKey (castAway hm u₀ x0)).val ≤ (cfiColorKey (castAway hm u₀ x1)).val
    have hk : ∀ x : CFIElem m (2 ^ i) 0, cfiColorKey (castAway hm u₀ x) = cfiColorKey x := by
      rintro (⟨w, α⟩ | ⟨e, a⟩)
      · by_cases hw : w = u₀ <;> simp [castAway, hw]
      · rfl
    rw [hk x0, hk x1]
  | phi =>
    let xs' : Fin 2 → CFIElem m (2 ^ i) 0 := fun z => u (aE z)
    let ns' : Fin 2 → NumSort (cfiStruct m i 0).A := ns
    have h0 : u₀ ∉ elemSupport (xs' ⟨0, by decide⟩) := hnot (aE ⟨0, by decide⟩)
    have h1 : u₀ ∉ elemSupport (xs' ⟨1, by decide⟩) := hnot (aE ⟨1, by decide⟩)
    refine (cfiStruct_phi_iff xs' ns').trans
      (Iff.trans ?_ (cfiStruct_phi_iff (fun z => castAway hm u₀ (xs' z))
        (fun z => Fin.cast hcard_0u (ns' z))).symm)
    dsimp only [Fin.val_cast]
    generalize xs' ⟨0, by decide⟩ = x0 at h0 ⊢
    generalize xs' ⟨1, by decide⟩ = x1 at h1 ⊢
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨w, α, β, hj, hn0, hx0, hx1, hsum⟩
      have hw : w ≠ u₀ := fun h => h0 (by rw [hx0]; simp [h])
      rw [hx0, hx1]
      exact ⟨w, ⟨α.val, by simp [α.property, hw]⟩, ⟨β.val, by simp [β.property, hw]⟩,
        hj, hn0, by simp only [castAway, hw, ↓reduceDIte]; rfl,
        by simp only [castAway, hw, ↓reduceDIte]; rfl, hsum⟩
    · rintro ⟨w, α, β, hj, hn0, hx0, hx1, hsum⟩
      rcases x0 with ⟨w₀, α₀⟩ | ⟨e₀, a₀⟩
      · rcases x1 with ⟨w₁, α₁⟩ | ⟨e₁, a₁⟩
        · have hw0 : w₀ ≠ u₀ := fun h => h0 (by simp [h])
          have hw1 : w₁ ≠ u₀ := fun h => h1 (by simp [h])
          simp only [castAway, hw0, hw1, ↓reduceDIte] at hx0 hx1
          rcases Sigma.mk.inj (Sum.inl.inj hx0) with ⟨hv0, hα⟩
          subst w₀
          rcases Sigma.mk.inj (Sum.inl.inj hx1) with ⟨hv1, hβ⟩
          subst w₁
          have hα' : α.val = α₀.val := (congrArg Subtype.val (eq_of_heq hα)).symm
          have hβ' : β.val = α₁.val := (congrArg Subtype.val (eq_of_heq hβ)).symm
          exact ⟨w, α₀, α₁, hj, hn0, rfl, rfl, by rw [← hα', ← hβ']; exact hsum⟩
        · simp [castAway] at hx1
      · simp [castAway] at hx0
    · rintro ⟨e, a, b, hn0, hn1, hx0, hx1, hsum⟩
      rw [hx0, hx1]
      exact ⟨e, a, b, hn0, hn1, rfl, rfl, hsum⟩
    · rintro ⟨e, a, b, hn0, hn1, hx0, hx1, hsum⟩
      rcases x0 with ⟨w₀, α₀⟩ | ⟨e₀, a₀⟩
      · by_cases hw0 : w₀ = u₀ <;> simp [castAway, hw0] at hx0
      · rcases x1 with ⟨w₁, α₁⟩ | ⟨e₁, a₁⟩
        · by_cases hw1 : w₁ = u₀ <;> simp [castAway, hw1] at hx1
        · simp only [castAway] at hx0 hx1
          rcases Prod.mk.inj (Sum.inr.inj hx0) with ⟨he0, ha0⟩
          rcases Prod.mk.inj (Sum.inr.inj hx1) with ⟨he1, ha1⟩
          subst e₀; subst e₁; subst a₀; subst a₁
          exact ⟨e, a, b, hn0, hn1, rfl, rfl, hsum⟩

private theorem cfiGame_bij_ext (K : ℕ) {k : ℕ} (hk : k + 1 ≤ K)
    (u : Fin k → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1)) 0)
    (v : Fin k → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1))
      (twistAt (2 * K + 1) ⟨0, by omega⟩))
    (hrel : cfiGameRel K (Nat.le_of_succ_le hk) u v) :
    ∃ f : CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1)) 0 ≃
        CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1))
          (twistAt (2 * K + 1) ⟨0, by omega⟩),
      ∀ a, cfiGameRel K hk (Fin.cons a u) (Fin.cons (f a) v) := by
  rcases hrel with ⟨u₀, c, hbd, hu₀, hmap⟩
  let m : ℕ := 2 * K + treeSize (2 * K) + 4
  let i : ℕ := 2 * K + 1
  have hm : 2 ≤ m := by omega
  let v0 : Fin m := ⟨0, by omega⟩
  have hcard : Fintype.card (CFIElem m (2 ^ i) 0) =
      Fintype.card (CFIElem m (2 ^ i) (twistAt i v0)) := card_cfiElem_eq hm 0 (twistAt i v0)
  let P : Finset (Fin m) := tupleSupport u
  have hPcard : (insert u₀ P).card + 3 ≤ m := by
    have h1 : (insert u₀ P).card ≤ P.card + 1 := Finset.card_insert_le u₀ P
    have h2 : P.card ≤ 2 * k := card_tupleSupport_le u
    have h3 : 1 ≤ treeSize (2 * K) := one_le_treeSize (2 * K)
    omega
  obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, h12, h13, h23⟩ := exists_three_outside (insert u₀ P) hPcard
  simp only [Finset.mem_insert, not_or] at hw₁ hw₂ hw₃
  let s : ZMod (2 ^ i) := ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i))
  let wOf : Fin 3 → Fin m := fun r => match r with | 0 => w₁ | 1 => w₂ | 2 => w₃
  let cOf : Fin 3 → Chain m (2 ^ i) := fun r => c + directedEdgeChain u₀ (wOf r) s
  have hwP : ∀ r : Fin 3, wOf r ∉ P := fun r => by
    fin_cases r
    · exact hw₁.2
    · exact hw₂.2
    · exact hw₃.2
  have hbdOf : ∀ r : Fin 3, ∀ w, boundary (cOf r) w = twistAt i v0 w - twistAt i (wOf r) w := by
    intro r w
    rw [show cOf r = c + directedEdgeChain u₀ (wOf r) s from rfl, boundary_add, hbd w,
      boundary_directedEdgeChain]
    simp only [twistAt_eq_ite, s, eq_comm (a := u₀), eq_comm (a := wOf r)]
    ring
  let region : Finset (Fin m) → Fin 3 := fun S =>
    if w₁ ∉ S then 0 else if w₂ ∉ S then 1 else 2
  have hreg_notMem : ∀ (S : Finset (Fin m)), S.card ≤ 2 → wOf (region S) ∉ S := by
    intro S hSc
    simp only [region]
    by_cases h1 : w₁ ∉ S
    · simp [h1, wOf]
    · by_cases h2 : w₂ ∉ S
      · simp [h1, h2, wOf]
      · simp only [h1, h2, ↓reduceIte, wOf]
        push Not at h1 h2
        intro h3
        have hsub : ({w₁, w₂, w₃} : Finset (Fin m)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3c : ({w₁, w₂, w₃} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
            Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
        have := Finset.card_le_card hsub
        omega
  let fFun : CFIElem m (2 ^ i) 0 → CFIElem m (2 ^ i) (twistAt i v0) := fun a =>
    let r := region (elemSupport a)
    cfiPartialIso hm v0 (wOf r) (cOf r) (hbdOf r) a
  have hsupp_f : ∀ a : CFIElem m (2 ^ i) 0, elemSupport (fFun a) = elemSupport a := fun a =>
    (congrArg ambSupport (ambOfElem_cfiPartialIso hm v0 _ _ _
      (hreg_notMem _ (card_ambSupport_le _)))).trans (ambSupport_ambShift _ _)
  have hfinj : Function.Injective fFun := by
    intro a b hab
    have hseq : elemSupport a = elemSupport b := by
      rw [← hsupp_f a, ← hsupp_f b, hab]
    let r := region (elemSupport a)
    have ha_not : wOf r ∉ elemSupport a := hreg_notMem _ (card_ambSupport_le _)
    have hb_not : wOf r ∉ elemSupport b := hseq ▸ ha_not
    have hamb := congrArg ambOfElem hab
    simp only [fFun, ← hseq] at hamb
    rw [ambOfElem_cfiPartialIso hm v0 _ _ _ ha_not,
      ambOfElem_cfiPartialIso hm v0 _ _ _ hb_not] at hamb
    have hback := congrArg (ambShift (-(cOf r))) hamb
    rw [← ambShift_add, ← ambShift_add, neg_add_cancel, ambShift_zero, ambShift_zero] at hback
    exact ambOfElem_injective hback
  have hfbij : Function.Bijective fFun :=
    (Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hfinj, hcard⟩
  refine ⟨Equiv.ofBijective fFun hfbij, fun a => ?_⟩
  let r := region (elemSupport a)
  refine ⟨wOf r, cOf r, hbdOf r, ?_, ?_⟩
  · intro hmem
    rw [mem_tupleSupport] at hmem
    obtain ⟨j, hj⟩ := hmem
    refine Fin.cases ?_ (fun j' => ?_) j hj
    · intro ha; exact hreg_notMem (elemSupport a) (card_ambSupport_le _) ha
    · intro hu; exact hwP r (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, hu⟩)
  · intro j
    refine Fin.cases rfl (fun j' => ?_) j
    simp only [Fin.cons_succ]
    rw [← hmap j']
    apply ambOfElem_injective
    have hj_not_u0 : u₀ ∉ elemSupport (u j') := fun h =>
      hu₀ (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, h⟩)
    have hj_not_wr : wOf r ∉ elemSupport (u j') := fun h =>
      hwP r (Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ _, h⟩)
    rw [ambOfElem_cfiPartialIso hm v0 (wOf r) (cOf r) (hbdOf r) hj_not_wr,
      ambOfElem_cfiPartialIso hm v0 u₀ c hbd hj_not_u0]
    have hsub_j' : ambSupport (ambOfElem (u j')) ⊆ P :=
      Finset.subset_biUnion_of_mem
        (fun t : Fin k => ambSupport (ambOfElem (u t))) (Finset.mem_univ j')
    refine ambShift_eq_of_eq_on (U := P) (fun e he => ?_) hsub_j'
    have hzero : directedEdgeChain u₀ (wOf r) s e = 0 := by
      have h1 : ¬ (e.src = u₀ ∧ e.dst = wOf r) := fun ⟨hs, hd⟩ => by
        rcases he with hP1 | hP2
        · rw [hs] at hP1; exact hu₀ hP1
        · rw [hd] at hP2; exact hwP r hP2
      have h2 : ¬ (e.src = wOf r ∧ e.dst = u₀) := fun ⟨hs, hd⟩ => by
        rcases he with hP1 | hP2
        · rw [hs] at hP1; exact hwP r hP1
        · rw [hd] at hP2; exact hu₀ hP2
      exact directedEdgeChain_eq_zero h1 h2
    simp [cOf, Pi.add_apply, hzero]

private theorem cfiGame_inv_map (K : ℕ) {k xe ye : ℕ} (hk : k + xe + ye ≤ K)
    [DecidableEq (CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1)) 0)]
    [DecidableEq (CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1))
      (twistAt (2 * K + 1) ⟨0, Nat.zero_lt_succ _⟩))]
    (u : Fin k → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1)) 0)
    (v : Fin k → CFIElem (2 * K + treeSize (2 * K) + 4) (2 ^ (2 * K + 1))
      (twistAt (2 * K + 1) ⟨0, Nat.zero_lt_succ _⟩))
    (hrel : cfiGameRel K (by omega) u v) (p : ℕ) [Fact (Nat.Prime p)] :
    let m := 2 * K + treeSize (2 * K) + 4
    let i := 2 * K + 1
    let A₁ := CFIElem m (2 ^ i) 0
    let A₂ := CFIElem m (2 ^ i) (twistAt i (⟨0, Nat.zero_lt_succ _⟩ : Fin m))
    ∃ (L : Matrix (Fin xe → A₂) (Fin xe → A₁) (ZMod p))
      (L' : Matrix (Fin xe → A₁) (Fin xe → A₂) (ZMod p))
      (R : Matrix (Fin ye → A₂) (Fin ye → A₁) (ZMod p))
      (R' : Matrix (Fin ye → A₁) (Fin ye → A₂) (ZMod p)),
      L * L' = 1 ∧ L' * L = 1 ∧ R * R' = 1 ∧ R' * R = 1 ∧
      ∀ (R₁ : Set ((Fin xe → A₁) × (Fin ye → A₁)))
        (R₂ : Set ((Fin xe → A₂) × (Fin ye → A₂))),
        (∀ x₁ y₁ x₂ y₂,
          cfiGameRel K hk (Fin.append (Fin.append u x₁) y₁) (Fin.append (Fin.append v x₂) y₂) →
          ((x₁, y₁) ∈ R₁ ↔ (x₂, y₂) ∈ R₂)) →
        (let _ := Classical.decPred (fun p => p ∈ R₁)
         let _ := Classical.decPred (fun p => p ∈ R₂)
         L * Matrix.of (fun x₁ y₁ => if (x₁, y₁) ∈ R₁ then (1 : ZMod p) else 0) =
           Matrix.of (fun x₂ y₂ => if (x₂, y₂) ∈ R₂ then (1 : ZMod p) else 0) * R) := by
  intro m i A₁ A₂
  classical
  rcases hrel with ⟨u₀, c, hbd, hu₀, hmap⟩
  have hm : 2 ≤ m := by omega
  have hi : 1 ≤ i := by omega
  let v0 : Fin m := ⟨0, by omega⟩
  let P : Finset (Fin m) := tupleSupport u
  let avail : Finset (Fin m) := Finset.univ \ P
  have hu₀_avail : u₀ ∈ avail := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu₀⟩
  have havail_card : treeSize (2 * K) ≤ avail.card := by
    have hP_le : P.card ≤ 2 * k := card_tupleSupport_le u
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTdisj, hTroot, hTverts⟩ :=
    exists_embeddedTree_of_treeSize (2 * K) avail u₀ hu₀_avail havail_card
  have hPT_disj : Disjoint P T.verts :=
    Finset.disjoint_left.mpr fun x hxP hxT => (Finset.mem_sdiff.mp (hTverts hxT)).2 hxP
  have hex_ab : ∃ (α β : AddMonoidAlgebra (ZMod p) (Chain m (2 ^ i))),
      α * β = 1 ∧ β * α = 1 ∧
      (∀ (U : Finset (Fin m)), U.card ≤ 2 * K →
        ∀ c₀ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U) α).coeff.support,
          (∀ e : EdgeIdx m, c₀ e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts) ∧
          (∀ w ∈ U, boundary c₀ w = twistAt i u₀ w)) ∧
      (∀ (U : Finset (Fin m)), U.card ≤ 2 * K →
        ∀ c₀ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U) β).coeff.support,
          (∀ e : EdgeIdx m, c₀ e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts) ∧
          (∀ w ∈ U, boundary c₀ w = twistAt i u₀ w)) := by
    by_cases hp2 : p = 2
    · subst hp2
      let α := treeAlphaTwo (i := i) T
      let β := α ^ (2 ^ i - 1)
      have hmul1 : α * β = 1 := by
        have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
        calc α * α ^ (2 ^ i - 1) = α ^ (2 ^ i - 1 + 1) := (pow_succ' α (2 ^ i - 1)).symm
          _ = α ^ (2 ^ i) := congrArg (α ^ ·) (Nat.sub_add_cancel hpos)
          _ = 1 := treeAlphaTwo_pow_eq_one T
      have hmul2 : β * α = 1 := by rw [mul_comm]; exact hmul1
      have hclean_pow : ∀ (k_pow : ℕ) (hk_odd : (k_pow : ZMod (2 ^ i)) *
          ((2 ^ (2 * K) : ℕ) : ZMod (2 ^ i)) = ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)))
          (U : Finset (Fin m)), U.card ≤ 2 * K →
          ∀ c₀ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (projChain U)
            (α ^ k_pow)).coeff.support,
            (∀ e : EdgeIdx m, c₀ e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts) ∧
            (∀ w ∈ U, boundary c₀ w = twistAt i u₀ w) := by
        intro k_pow hk_odd U hUc c₀ hc₀
        have hUT : (U ∩ T.verts).card ≤ 2 * K :=
          (Finset.card_le_card Finset.inter_subset_left).trans hUc
        have hcl := treeAlphaTwo_pow_clean T hTdisj U hUT k_pow c₀ hc₀
        refine ⟨hcl.1, fun w hw => ?_⟩
        by_cases hwT : w ∈ T.verts
        · by_cases hwu : w = u₀
          · subst hwu
            have hwr : w = T.root := hTroot.symm
            rw [twistAt_self, hwr, hcl.2.2 (hwr ▸ hw), hk_odd]
          · rw [twistAt_of_ne i hwu]
            exact hcl.2.1 w (Finset.mem_inter.mpr ⟨hw, hwT⟩) (hTroot.symm ▸ hwu)
        · have hwu : w ≠ u₀ := fun h => hwT (h ▸ hTroot ▸ T.root_mem_verts)
          rw [twistAt_of_ne i hwu]
          exact boundary_eq_zero_of_notMem_verts hcl.1 hwT
      have h1_odd : ((1 : ℕ) : ZMod (2 ^ i)) * ((2 ^ (2 * K) : ℕ) : ZMod (2 ^ i)) =
          ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) := by simp [i]
      have hinv_odd : ((2 ^ i - 1 : ℕ) : ZMod (2 ^ i)) * ((2 ^ (2 * K) : ℕ) : ZMod (2 ^ i)) =
          ((2 ^ (i - 1) : ℕ) : ZMod (2 ^ i)) := by
        have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by decide)
        have hsub : ((2 ^ i - 1 : ℕ) : ZMod (2 ^ i)) = -1 := by
          apply eq_neg_of_add_eq_zero_left
          rw [show (1 : ZMod (2 ^ i)) = ((1 : ℕ) : ZMod (2 ^ i)) from Nat.cast_one.symm,
            ← Nat.cast_add, Nat.sub_add_cancel hpos, ZMod.natCast_self]
        rw [hsub, neg_one_mul]
        have hs2 := twistAt_add_self (m := m) hi v0 v0
        rw [twistAt_self] at hs2
        have hi_eq : 2 * K = i - 1 := by omega
        rw [hi_eq]
        exact (eq_neg_of_add_eq_zero_left hs2).symm
      refine ⟨α, β, hmul1, hmul2, ?_, hclean_pow (2 ^ i - 1) hinv_odd⟩
      intro U hUc c₀ hc₀
      rw [← pow_one α] at hc₀
      exact hclean_pow 1 h1_odd U hUc c₀ hc₀
    · let α := treeAlphaOdd (i := i) (p := p) T
      have hsq : α * α = 1 := by rw [← sq]; exact treeAlphaOdd_sq_eq_one hp2 hi T
      have hclean : ∀ (U : Finset (Fin m)), U.card ≤ 2 * K →
          ∀ c₀ ∈ (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U) α).coeff.support,
            (∀ e : EdgeIdx m, c₀ e ≠ 0 → e.src ∈ T.verts ∧ e.dst ∈ T.verts) ∧
            (∀ w ∈ U, boundary c₀ w = twistAt i u₀ w) := by
        intro U hUc c₀ hc₀
        have hUT : (U ∩ T.verts).card ≤ 2 * K :=
          (Finset.card_le_card Finset.inter_subset_left).trans hUc
        have hsupp := treeAlphaOdd_proj_support_verts T U hc₀
        have hcl := treeAlphaOdd_clean hp2 hi T hTdisj U hUT c₀ hc₀
        refine ⟨hsupp, fun w hw => ?_⟩
        by_cases hwT : w ∈ T.verts
        · by_cases hwu : w = u₀
          · subst hwu
            have hwr : w = T.root := hTroot.symm
            rw [twistAt_self, hwr, hcl.2 (hwr ▸ hw)]
          · rw [twistAt_of_ne i hwu]
            exact hcl.1 w (Finset.mem_inter.mpr ⟨hw, hwT⟩) (hTroot.symm ▸ hwu)
        · have hwu : w ≠ u₀ := fun h => hwT (h ▸ hTroot ▸ T.root_mem_verts)
          rw [twistAt_of_ne i hwu]
          exact boundary_eq_zero_of_notMem_verts hsupp hwT
      exact ⟨α, α, hsq, hsq, hclean, hclean⟩
  obtain ⟨α, β, hαβ, hβα, hα_clean, hβ_clean⟩ := hex_ab
  let eC : CFIElem m (2 ^ i) (twistAt i u₀) ≃ A₂ :=
    shiftElemEquiv c (fun w => by rw [hbd w]; ring)
  have hmap_to : ∀ (r : ℕ), r ≤ K → ∀ (x : Fin r → A₁) (z : Fin r → AmbElem m (2 ^ i)),
      chainAlgMat r α z (ambOfElem ∘ x) ≠ 0 →
      ∃ y : Fin r → CFIElem m (2 ^ i) (twistAt i u₀), ambOfElem ∘ y = z := by
    intro r hr x z hne
    classical
    let U := tupleSupport x
    have hUc : U.card ≤ 2 * K := (card_tupleSupport_le x).trans (by omega)
    rw [chainAlgMat_eq_projChain r U α z (ambOfElem ∘ x) (Or.inl le_rfl)] at hne
    simp only [chainAlgMat, Matrix.of_apply] at hne
    have hex_c0 : ∃ c₀ : Chain m (2 ^ i),
        (if (fun j => ambShift c₀ (ambOfElem (x j))) = z then
          (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U) α).coeff c₀ else 0) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finset.sum_eq_zero fun c₀ _ => h c₀)
    obtain ⟨c₀, hc₀⟩ := hex_c0
    split_ifs at hc₀ with hact
    · have hmem : c₀ ∈
          (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U) α).coeff.support :=
        Finsupp.mem_support_iff.mpr hc₀
      have hcl := (hα_clean U hUc c₀ hmem).2
      refine ⟨fun j => match hx : x j with
        | .inl ⟨w, γ⟩ => .inl ⟨w, ⟨fun u' => γ.val u' + chainAt c₀ w u', by
            have hwU : w ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by
              dsimp only [Function.comp_apply]; rw [hx]; simp⟩
            have hadd : (fun u' => γ.val u' + chainAt c₀ w u') = γ.val + chainAt c₀ w := rfl
            rw [hadd, vertSum_add, γ.property, Pi.zero_apply, zero_add, vertSum_chainAt, hcl w
                hwU]⟩⟩
        | .inr ⟨e, a⟩ => .inr ⟨e, a + c₀ e⟩, ?_⟩
      rw [← hact]
      funext j
      simp only [Function.comp_apply]
      split <;> (rename_i heq; conv_rhs => rw [heq]) <;> rfl
    · exact absurd rfl hc₀
  have hmap_back : ∀ (r : ℕ), r ≤ K →
      ∀ (y : Fin r → CFIElem m (2 ^ i) (twistAt i u₀)) (z : Fin r → AmbElem m (2 ^ i)),
      chainAlgMat r β z (ambOfElem ∘ y) ≠ 0 →
      ∃ x : Fin r → A₁, ambOfElem ∘ x = z := by
    intro r hr y z hne
    classical
    let U := tupleSupport y
    have hUc : U.card ≤ 2 * K := (card_tupleSupport_le y).trans (by omega)
    rw [chainAlgMat_eq_projChain r U β z (ambOfElem ∘ y) (Or.inl le_rfl)] at hne
    simp only [chainAlgMat, Matrix.of_apply] at hne
    have hex_c0 : ∃ c₀ : Chain m (2 ^ i),
        (if (fun j => ambShift c₀ (ambOfElem (y j))) = z then
          (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U) β).coeff c₀ else 0) ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (Finset.sum_eq_zero fun c₀ _ => h c₀)
    obtain ⟨c₀, hc₀⟩ := hex_c0
    split_ifs at hc₀ with hact
    · have hmem : c₀ ∈
          (AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain U) β).coeff.support :=
        Finsupp.mem_support_iff.mpr hc₀
      have hcl := (hβ_clean U hUc c₀ hmem).2
      refine ⟨fun j => match hy : y j with
        | .inl ⟨w, γ⟩ => .inl ⟨w, ⟨fun u' => γ.val u' + chainAt c₀ w u', by
            have hwU : w ∈ U := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by
              dsimp only [Function.comp_apply]; rw [hy]; simp⟩
            have hadd : (fun u' => γ.val u' + chainAt c₀ w u') = γ.val + chainAt c₀ w := rfl
            rw [hadd, vertSum_add, γ.property, vertSum_chainAt, hcl w hwU,
              twistAt_add_self hi u₀ w]; rfl⟩⟩
        | .inr ⟨e, a⟩ => .inr ⟨e, a + c₀ e⟩, ?_⟩
      rw [← hact]
      funext j
      simp only [Function.comp_apply]
      split <;> (rename_i heq; conv_rhs => rw [heq]) <;> rfl
    · exact absurd rfl hc₀
  let mkL (r : ℕ) : Matrix (Fin r → A₂) (Fin r → A₁) (ZMod p) :=
    Matrix.of fun y x => chainAlgMat r α (ambOfElem ∘ (eC.symm ∘ y)) (ambOfElem ∘ x)
  let mkL' (r : ℕ) : Matrix (Fin r → A₁) (Fin r → A₂) (ZMod p) :=
    Matrix.of fun x y => chainAlgMat r β (ambOfElem ∘ x) (ambOfElem ∘ (eC.symm ∘ y))
  have hinv_left : ∀ r, r ≤ K → mkL r * mkL' r = 1 := by
    intro r hr
    classical
    ext y₁ y₂
    simp only [Matrix.mul_apply, mkL, mkL', Matrix.of_apply, Matrix.one_apply]
    let emb : (Fin r → A₁) → (Fin r → AmbElem m (2 ^ i)) := fun x => ambOfElem ∘ x
    have hemb_inj : Function.Injective emb := fun x₁ x₂ h =>
      funext fun j => ambOfElem_injective (congrFun h j)
    have hsum_eq : ∑ x : Fin r → A₁,
        chainAlgMat r α (ambOfElem ∘ (eC.symm ∘ y₁)) (emb x) *
          chainAlgMat r β (emb x) (ambOfElem ∘ (eC.symm ∘ y₂)) =
        ∑ z : Fin r → AmbElem m (2 ^ i),
          chainAlgMat r α (ambOfElem ∘ (eC.symm ∘ y₁)) z *
            chainAlgMat r β z (ambOfElem ∘ (eC.symm ∘ y₂)) := by
      rw [← Finset.sum_image (f := fun z =>
        chainAlgMat r α (ambOfElem ∘ (eC.symm ∘ y₁)) z *
          chainAlgMat r β z (ambOfElem ∘ (eC.symm ∘ y₂)))
        (g := emb) (fun a _ b _ h => hemb_inj h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      have hβ0 : chainAlgMat r β z (ambOfElem ∘ (eC.symm ∘ y₂)) = 0 := by
        by_contra hne
        obtain ⟨x, hx⟩ := hmap_back r hr (eC.symm ∘ y₂) z hne
        exact hz (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      rw [hβ0, mul_zero]
    rw [hsum_eq, ← Matrix.mul_apply, ← chainAlgMat_mul, hαβ, chainAlgMat_one, Matrix.one_apply]
    have hiff : (ambOfElem ∘ (eC.symm ∘ y₁) = ambOfElem ∘ (eC.symm ∘ y₂)) ↔ y₁ = y₂ := by
      constructor
      · intro h
        funext j
        exact eC.symm.injective (ambOfElem_injective (congrFun h j))
      · rintro rfl; rfl
    simp [hiff]
  have hinv_right : ∀ r, r ≤ K → mkL' r * mkL r = 1 := by
    intro r hr
    classical
    ext x₁ x₂
    simp only [Matrix.mul_apply, mkL, mkL', Matrix.of_apply, Matrix.one_apply]
    let emb : (Fin r → A₂) → (Fin r → AmbElem m (2 ^ i)) :=
      fun y => ambOfElem ∘ (eC.symm ∘ y)
    have hemb_inj : Function.Injective emb := fun y₁ y₂ h =>
      funext fun j => eC.symm.injective (ambOfElem_injective (congrFun h j))
    have hsum_eq : ∑ y : Fin r → A₂,
        chainAlgMat r β (ambOfElem ∘ x₁) (emb y) *
          chainAlgMat r α (emb y) (ambOfElem ∘ x₂) =
        ∑ z : Fin r → AmbElem m (2 ^ i),
          chainAlgMat r β (ambOfElem ∘ x₁) z * chainAlgMat r α z (ambOfElem ∘ x₂) := by
      rw [← Finset.sum_image (f := fun z =>
        chainAlgMat r β (ambOfElem ∘ x₁) z * chainAlgMat r α z (ambOfElem ∘ x₂))
        (g := emb) (fun a _ b _ h => hemb_inj h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      have hα0 : chainAlgMat r α z (ambOfElem ∘ x₂) = 0 := by
        by_contra hne
        obtain ⟨y, hy⟩ := hmap_to r hr x₂ z hne
        exact hz (Finset.mem_image.mpr ⟨eC ∘ y, Finset.mem_univ _, by
          funext j; simp only [emb, Function.comp_apply, Equiv.symm_apply_apply]
          exact congrFun hy j⟩)
      rw [hα0, mul_zero]
    rw [hsum_eq, ← Matrix.mul_apply, ← chainAlgMat_mul, hβα, chainAlgMat_one, Matrix.one_apply]
    have hiff : (ambOfElem ∘ x₁ = ambOfElem ∘ x₂) ↔ x₁ = x₂ := by
      constructor
      · intro h; funext j; exact ambOfElem_injective (congrFun h j)
      · rintro rfl; rfl
    simp [hiff]
  refine ⟨mkL xe, mkL' xe, mkL ye, mkL' ye,
    hinv_left xe (by omega), hinv_right xe (by omega),
    hinv_left ye (by omega), hinv_right ye (by omega), ?_⟩
  intro R₁ R₂ hR
  classical
  ext x₂ y₁
  let x₂₀ : Fin xe → CFIElem m (2 ^ i) (twistAt i u₀) := eC.symm ∘ x₂
  let U : Finset (Fin m) := tupleSupport x₂₀ ∪ tupleSupport y₁
  have hUc_xy : U.card ≤ 2 * xe + 2 * ye := by
    have h1 : U.card ≤ (tupleSupport x₂₀).card + (tupleSupport y₁).card := Finset.card_union_le _ _
    have h2 : (tupleSupport x₂₀).card ≤ 2 * xe := card_tupleSupport_le x₂₀
    have h3 : (tupleSupport y₁).card ≤ 2 * ye := card_tupleSupport_le y₁
    omega
  have hUc : U.card ≤ 2 * K := by omega
  have hPU_lt : (P ∪ U).card < m := by
    have h1 : (P ∪ U).card ≤ P.card + U.card := Finset.card_union_le P U
    have h2 : P.card ≤ 2 * k := card_tupleSupport_le u
    have h3 : 1 ≤ treeSize (2 * K) := one_le_treeSize (2 * K)
    omega
  let φU := AddMonoidAlgebra.mapDomainRingHom (ZMod p) (projChain (q := 2 ^ i) U)
  simp only [Matrix.mul_apply, mkL, Matrix.of_apply]
  have hLHS : ∑ x₁ : Fin xe → A₁,
      chainAlgMat xe α (ambOfElem ∘ x₂₀) (ambOfElem ∘ x₁) *
        (if (x₁, y₁) ∈ R₁ then (1 : ZMod p) else 0) =
      ∑ c₀ : Chain m (2 ^ i), (φU α).coeff c₀ *
        (if ∃ x₁ : Fin xe → A₁, (fun j => ambShift c₀ (ambOfElem (x₁ j))) = ambOfElem ∘ x₂₀ ∧
            (x₁, y₁) ∈ R₁ then 1 else 0) := by
    have hstep : ∀ x₁ : Fin xe → A₁,
        chainAlgMat xe α (ambOfElem ∘ x₂₀) (ambOfElem ∘ x₁) =
          ∑ c₀ : Chain m (2 ^ i),
            if (fun j => ambShift c₀ (ambOfElem (x₁ j))) = ambOfElem ∘ x₂₀ then
              (φU α).coeff c₀ else 0 := fun x₁ => by
      rw [chainAlgMat_eq_projChain xe U α (ambOfElem ∘ x₂₀) (ambOfElem ∘ x₁)
        (Or.inr Finset.subset_union_left)]
      rfl
    simp_rw [hstep, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    by_cases hex : ∃ x₁ : Fin xe → A₁,
        (fun j => ambShift c₀ (ambOfElem (x₁ j))) = ambOfElem ∘ x₂₀
    · obtain ⟨x₁₀, hx₁₀⟩ := hex
      have huniq : ∀ x₁ : Fin xe → A₁,
          (fun j => ambShift c₀ (ambOfElem (x₁ j))) = ambOfElem ∘ x₂₀ → x₁ = x₁₀ := by
        intro x₁ hx₁
        funext j
        have h1 := congrFun (hx₁.trans hx₁₀.symm) j
        have h2 := congrArg (ambShift (-c₀)) h1
        rw [← ambShift_add, ← ambShift_add, neg_add_cancel, ambShift_zero, ambShift_zero] at h2
        exact ambOfElem_injective h2
      rw [Finset.sum_eq_single x₁₀]
      · simp only [hx₁₀, ↓reduceIte]
        by_cases hmem : (x₁₀, y₁) ∈ R₁
        · have hex' : ∃ x₁ : Fin xe → A₁,
              (fun j => ambShift c₀ (ambOfElem (x₁ j))) = ambOfElem ∘ x₂₀ ∧ (x₁, y₁) ∈ R₁ :=
            ⟨x₁₀, hx₁₀, hmem⟩
          simp only [hmem, hex', ↓reduceIte]
        · have hnot : ¬ ∃ x₁ : Fin xe → A₁,
              (fun j => ambShift c₀ (ambOfElem (x₁ j))) = ambOfElem ∘ x₂₀ ∧ (x₁, y₁) ∈ R₁ :=
            fun ⟨x₁, hx₁, hr⟩ => hmem (huniq x₁ hx₁ ▸ hr)
          simp only [hmem, hnot, ↓reduceIte]
      · intro x₁ _ hne
        have : (fun j => ambShift c₀ (ambOfElem (x₁ j))) ≠ ambOfElem ∘ x₂₀ :=
          fun h => hne (huniq x₁ h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnot : ¬ ∃ x₁ : Fin xe → A₁,
          (fun j => ambShift c₀ (ambOfElem (x₁ j))) = ambOfElem ∘ x₂₀ ∧ (x₁, y₁) ∈ R₁ :=
        fun ⟨x₁, hx₁, _⟩ => hex ⟨x₁, hx₁⟩
      simp only [hnot, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun x₁ _ => ?_
      have : (fun j => ambShift c₀ (ambOfElem (x₁ j))) ≠ ambOfElem ∘ x₂₀ :=
        fun h => hex ⟨x₁, h⟩
      simp [this]
  have hRHS : ∑ y₂ : Fin ye → A₂,
      (if (x₂, y₂) ∈ R₂ then (1 : ZMod p) else 0) *
        chainAlgMat ye α (ambOfElem ∘ (eC.symm ∘ y₂)) (ambOfElem ∘ y₁) =
      ∑ c₀ : Chain m (2 ^ i), (φU α).coeff c₀ *
        (if ∃ y₂ : Fin ye → A₂, (fun j => ambShift c₀ (ambOfElem (y₁ j))) =
            ambOfElem ∘ (eC.symm ∘ y₂) ∧ (x₂, y₂) ∈ R₂ then 1 else 0) := by
    have hstep : ∀ y₂ : Fin ye → A₂,
        chainAlgMat ye α (ambOfElem ∘ (eC.symm ∘ y₂)) (ambOfElem ∘ y₁) =
          ∑ c₀ : Chain m (2 ^ i),
            if (fun j => ambShift c₀ (ambOfElem (y₁ j))) = ambOfElem ∘ (eC.symm ∘ y₂) then
              (φU α).coeff c₀ else 0 := fun y₂ => by
      rw [chainAlgMat_eq_projChain ye U α (ambOfElem ∘ (eC.symm ∘ y₂)) (ambOfElem ∘ y₁)
        (Or.inl Finset.subset_union_right)]
      rfl
    simp_rw [hstep, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    by_cases hex : ∃ y₂ : Fin ye → A₂,
        (fun j => ambShift c₀ (ambOfElem (y₁ j))) = ambOfElem ∘ (eC.symm ∘ y₂)
    · obtain ⟨y₂₀, hy₂₀⟩ := hex
      have huniq : ∀ y₂ : Fin ye → A₂,
          (fun j => ambShift c₀ (ambOfElem (y₁ j))) = ambOfElem ∘ (eC.symm ∘ y₂) →
            y₂ = y₂₀ := by
        intro y₂ hy₂
        funext j
        exact eC.symm.injective (ambOfElem_injective (congrFun (hy₂.symm.trans hy₂₀) j))
      rw [Finset.sum_eq_single y₂₀]
      · conv_lhs => simp only [hy₂₀, ↓reduceIte]
        by_cases hmem : (x₂, y₂₀) ∈ R₂
        · have hex' : ∃ y₂ : Fin ye → A₂,
              (fun j => ambShift c₀ (ambOfElem (y₁ j))) = ambOfElem ∘ (eC.symm ∘ y₂) ∧
                (x₂, y₂) ∈ R₂ := ⟨y₂₀, hy₂₀, hmem⟩
          simp only [hmem, hex', ↓reduceIte, one_mul, mul_one]
        · have hnot : ¬ ∃ y₂ : Fin ye → A₂,
              (fun j => ambShift c₀ (ambOfElem (y₁ j))) = ambOfElem ∘ (eC.symm ∘ y₂) ∧
                (x₂, y₂) ∈ R₂ := fun ⟨y₂, hy₂, hr⟩ => hmem (huniq y₂ hy₂ ▸ hr)
          simp only [hmem, hnot, ↓reduceIte, zero_mul, mul_zero]
      · intro y₂ _ hne
        have : (fun j => ambShift c₀ (ambOfElem (y₁ j))) ≠ ambOfElem ∘ (eC.symm ∘ y₂) :=
          fun h => hne (huniq y₂ h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hnot : ¬ ∃ y₂ : Fin ye → A₂,
          (fun j => ambShift c₀ (ambOfElem (y₁ j))) = ambOfElem ∘ (eC.symm ∘ y₂) ∧
            (x₂, y₂) ∈ R₂ := fun ⟨y₂, hy₂, _⟩ => hex ⟨y₂, hy₂⟩
      simp only [hnot, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun y₂ _ => ?_
      have : (fun j => ambShift c₀ (ambOfElem (y₁ j))) ≠ ambOfElem ∘ (eC.symm ∘ y₂) :=
        fun h => hex ⟨y₂, h⟩
      simp [this]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  by_cases hcoeff : (φU α).coeff c₀ = 0
  · simp [hcoeff]
  · have hc₀_mem : c₀ ∈ (φU α).coeff.support := Finsupp.mem_support_iff.mpr hcoeff
    obtain ⟨hsuppT, hbdU⟩ := hα_clean U hUc c₀ hc₀_mem
    have hc₀_P : ∀ e : EdgeIdx m, (e.src ∈ P ∨ e.dst ∈ P) → c₀ e = 0 := by
      intro e heP
      by_contra hne
      have heT := hsuppT e hne
      rcases heP with h1 | h2
      · exact Finset.disjoint_left.mp hPT_disj h1 heT.1
      · exact Finset.disjoint_left.mp hPT_disj h2 heT.2
    let x₁ : Fin xe → A₁ := fun j => match hx : x₂₀ j with
      | .inl ⟨w, γ⟩ => .inl ⟨w, ⟨fun u' => γ.val u' + chainAt (-c₀) w u', by
          have hwU : w ∈ U := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,
            Finset.mem_univ _, by dsimp only [Function.comp_apply]; rw [hx]; simp⟩)
          have hadd : (fun u' => γ.val u' + chainAt (-c₀) w u') = γ.val + chainAt (-c₀) w := rfl
          rw [hadd, vertSum_add, γ.property, vertSum_chainAt, boundary_neg, hbdU w hwU,
            add_neg_cancel]; rfl⟩⟩
      | .inr ⟨e, a⟩ => .inr ⟨e, a + (-c₀) e⟩
    have hx₁_act : (fun j => ambShift c₀ (ambOfElem (x₁ j))) = ambOfElem ∘ x₂₀ := by
      funext j
      have h1 : ambOfElem (x₁ j) = ambShift (-c₀) (ambOfElem (x₂₀ j)) := by
        simp only [x₁]
        split <;> (rename_i heq; conv_rhs => rw [heq]) <;> rfl
      rw [h1, ← ambShift_add, add_neg_cancel, ambShift_zero]; rfl
    let y₂₀ : Fin ye → CFIElem m (2 ^ i) (twistAt i u₀) := fun j => match hy : y₁ j with
      | .inl ⟨w, γ⟩ => .inl ⟨w, ⟨fun u' => γ.val u' + chainAt c₀ w u', by
          have hwU : w ∈ U := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,
            Finset.mem_univ _, by dsimp only [Function.comp_apply]; rw [hy]; simp⟩)
          have hadd : (fun u' => γ.val u' + chainAt c₀ w u') = γ.val + chainAt c₀ w := rfl
          rw [hadd, vertSum_add, γ.property, Pi.zero_apply, zero_add, vertSum_chainAt, hbdU w hwU]⟩⟩
      | .inr ⟨e, a⟩ => .inr ⟨e, a + c₀ e⟩
    let y₂ : Fin ye → A₂ := eC ∘ y₂₀
    have hy₂_act : (fun j => ambShift c₀ (ambOfElem (y₁ j))) = ambOfElem ∘ (eC.symm ∘ y₂) := by
      funext j
      have h1 : ambOfElem (y₂₀ j) = ambShift c₀ (ambOfElem (y₁ j)) := by
        simp only [y₂₀]
        split <;> (rename_i heq; conv_rhs => rw [heq]) <;> rfl
      simp [y₂, h1]
    obtain ⟨w_fresh, c_ext, hw_not, hc_ext_eq, hc_ext_bd⟩ :=
      exists_chain_extension P U u₀ hu₀ hPU_lt c₀ hc₀_P hbdU
    have hrel_xy : cfiGameRel K hk (Fin.append (Fin.append u x₁) y₁)
        (Fin.append (Fin.append v x₂) y₂) := by
      let c_tot : Chain m (2 ^ i) := c + c_ext
      have hbd_tot : ∀ w, boundary c_tot w = twistAt i v0 w - twistAt i w_fresh w := fun w => by
        rw [boundary_add, hbd w, hc_ext_bd w]
        simp only [twistAt_eq_ite]
        ring
      have hsupp_x1 : tupleSupport x₁ = tupleSupport x₂₀ := by
        rw [tupleSupport_eq_biUnion, tupleSupport_eq_biUnion]
        refine Finset.biUnion_congr rfl fun j _ => ?_
        have hj : ambSupport (ambOfElem (x₁ j)) = ambSupport (ambOfElem (x₂₀ j)) := by
          simpa only [Function.comp_apply, ambSupport_ambShift] using
            congrArg ambSupport (congrFun hx₁_act j)
        exact hj
      have hw_not_all : w_fresh ∉ tupleSupport (Fin.append (Fin.append u x₁) y₁) := by
        intro hmem
        rw [mem_tupleSupport] at hmem
        obtain ⟨j, hj⟩ := hmem
        refine Fin.addCases (fun j12 => ?_) (fun j3 => ?_) j hj
        · rw [Fin.append_left]
          refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j12
          · rw [Fin.append_left]
            intro h1; exact hw_not (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j1,
              Finset.mem_univ _, h1⟩))
          · rw [Fin.append_right]
            intro h2
            have h2' : w_fresh ∈ tupleSupport x₁ :=
              Finset.mem_biUnion.mpr ⟨j2, Finset.mem_univ _, h2⟩
            rw [hsupp_x1] at h2'
            exact hw_not (Finset.mem_union_right _ (Finset.mem_union_left _ h2'))
        · rw [Fin.append_right]
          intro h3
          exact hw_not (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j3, Finset.mem_univ _, h3⟩)))
      refine ⟨w_fresh, c_tot, hbd_tot, hw_not_all, fun j => ?_⟩
      have hj_not : w_fresh ∉ elemSupport (Fin.append (Fin.append u x₁) y₁ j) := fun h =>
        hw_not_all (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
      apply ambOfElem_injective
      rw [ambOfElem_cfiPartialIso hm v0 w_fresh c_tot hbd_tot hj_not]
      refine Fin.addCases (fun j12 => ?_) (fun j3 => ?_) j
      · simp only [Fin.append_left]
        refine Fin.addCases (fun j1 => ?_) (fun j2 => ?_) j12
        · simp only [Fin.append_left, ← hmap j1]
          have hu_not : u₀ ∉ elemSupport (u j1) := fun h =>
            hu₀ (Finset.mem_biUnion.mpr ⟨j1, Finset.mem_univ _, h⟩)
          rw [ambOfElem_cfiPartialIso hm v0 u₀ c hbd hu_not]
          have hsub_j1 : ambSupport (ambOfElem (u j1)) ⊆ P :=
            Finset.subset_biUnion_of_mem (fun t : Fin k => ambSupport (ambOfElem (u t)))
              (Finset.mem_univ j1)
          refine ambShift_eq_of_eq_on (U := P) (fun e he => ?_) hsub_j1
          have hePU : e.src ∈ P ∪ U ∨ e.dst ∈ P ∪ U :=
            he.elim (fun h => Or.inl (Finset.mem_union_left _ h))
              (fun h => Or.inr (Finset.mem_union_left _ h))
          simp [c_tot, Pi.add_apply, hc_ext_eq e hePU, hc₀_P e he]
        · simp only [Fin.append_right]
          have hx2_eq : x₂ j2 = eC (x₂₀ j2) := (eC.apply_symm_apply (x₂ j2)).symm
          rw [hx2_eq, show eC (x₂₀ j2) = shiftElem c (fun w => by rw [hbd w]; ring) (x₂₀ j2) from
            shiftElemEquiv_apply c _ (x₂₀ j2), ambOfElem_shiftElem, ambShift_add]
          congr 1
          have hsub : ambSupport (ambOfElem (x₁ j2)) ⊆ P ∪ U := by
            have hs1 : ambSupport (ambOfElem (x₁ j2)) = ambSupport (ambOfElem (x₂₀ j2)) := by
              have := congrArg ambSupport (congrFun hx₁_act j2)
              simpa using this
            rw [hs1]
            exact (Finset.subset_biUnion_of_mem (fun t : Fin xe => ambSupport (ambOfElem (x₂₀ t)))
              (Finset.mem_univ j2)).trans
              (Finset.subset_union_left.trans Finset.subset_union_right)
          rw [ambShift_eq_of_eq_on hc_ext_eq hsub]
          exact congrFun hx₁_act j2
      · simp only [Fin.append_right]
        rw [show y₂ j3 = shiftElem c (fun w => by rw [hbd w]; ring) (y₂₀ j3) from
          shiftElemEquiv_apply c _ (y₂₀ j3), ambOfElem_shiftElem, ambShift_add]
        congr 1
        have hsub : ambSupport (ambOfElem (y₁ j3)) ⊆ P ∪ U :=
          (Finset.subset_biUnion_of_mem (fun t : Fin ye => ambSupport (ambOfElem (y₁ t)))
            (Finset.mem_univ j3)).trans
            (Finset.subset_union_right.trans Finset.subset_union_right)
        rw [ambShift_eq_of_eq_on hc_ext_eq hsub]
        have h1 := congrFun hy₂_act j3
        simpa [y₂] using h1
    have hR_iff : (x₁, y₁) ∈ R₁ ↔ (x₂, y₂) ∈ R₂ := hR x₁ y₁ x₂ y₂ hrel_xy
    have hiff1 : (∃ x₁' : Fin xe → A₁,
        (fun j => ambShift c₀ (ambOfElem (x₁' j))) = ambOfElem ∘ x₂₀ ∧ (x₁', y₁) ∈ R₁) ↔
        (x₁, y₁) ∈ R₁ := by
      constructor
      · rintro ⟨x₁', hx₁', hr⟩
        have heq : x₁' = x₁ := by
          funext j
          have h1 := congrFun (hx₁'.trans hx₁_act.symm) j
          have h2 := congrArg (ambShift (-c₀)) h1
          rw [← ambShift_add, ← ambShift_add, neg_add_cancel, ambShift_zero, ambShift_zero] at h2
          exact ambOfElem_injective h2
        rwa [← heq]
      · intro hr; exact ⟨x₁, hx₁_act, hr⟩
    have hiff2 : (∃ y₂' : Fin ye → A₂,
        (fun j => ambShift c₀ (ambOfElem (y₁ j))) = ambOfElem ∘ (eC.symm ∘ y₂') ∧
          (x₂, y₂') ∈ R₂) ↔ (x₂, y₂) ∈ R₂ := by
      constructor
      · rintro ⟨y₂', hy₂', hr⟩
        have heq : y₂' = y₂ := by
          funext j
          exact eC.symm.injective (ambOfElem_injective (congrFun (hy₂'.symm.trans hy₂_act) j))
        rwa [← heq]
      · intro hr; exact ⟨y₂, hy₂_act, hr⟩
    simp only [hiff1, hiff2, hR_iff]

/-- **Main Algebraic Back-and-Forth Theorem**: for every pebble bound `K : ℕ`, setting
`i = 2 * K + 1` and `m = 2 * K + treeSize (2 * K) + 4`, the untwisted and singly twisted cyclic
`ZMod (2 ^ i)` CFI structures admit a `RankGameInvariant _ _ K`. -/
noncomputable def cfiRankGameInvariant (K : ℕ) :
    RankGameInvariant
      (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1) 0)
      (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1)
        (twistAt (2 * K + 1) ⟨0, by omega⟩)) K where
  card_eq := card_cfiElem_eq (by omega) 0 (twistAt (2 * K + 1) ⟨0, by omega⟩)
  relSet := fun {_} hk => {p | cfiGameRel K hk p.1 p.2}
  reindex hk₁ hk₂ g u v hrel := cfiGame_reindex K hk₁ hk₂ g u v hrel
  eq_iff hk u v hrel j₁ j₂ := cfiGame_eq_iff K hk u v hrel j₁ j₂
  rel_iff hk u v hrel r aE ns := cfiGame_rel_iff K hk u v hrel r aE ns
  bij_ext hk u v hrel := cfiGame_bij_ext K hk u v hrel
  inv_map hk u v hrel p _ := by
    obtain ⟨L, L', R, R', h1, h2, h3, h4, h5⟩ :=
      @cfiGame_inv_map K _ _ _ hk
        (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1) 0).decidableEqA
        (cfiStruct (2 * K + treeSize (2 * K) + 4) (2 * K + 1)
          (twistAt (2 * K + 1) ⟨0, Nat.zero_lt_succ _⟩)).decidableEqA
        u v hrel p _
    exact ⟨L, L', R, R', h1, h2, h3, h4, fun R₁ R₂ hR => h5 R₁ R₂ hR⟩

/-- The empty tuple pair `(Fin.elim0, Fin.elim0)` belongs to `cfiRankGameInvariant K`. -/
theorem cfiRankGameInvariant_rel_nil (K : ℕ) :
    (cfiRankGameInvariant K).rel (Nat.zero_le K) Fin.elim0 Fin.elim0 := by
  change cfiGameRel K (Nat.zero_le K) Fin.elim0 Fin.elim0
  exact ⟨⟨0, by omega⟩, 0, fun w => by simp,
    by rw [tupleSupport_elim0]; exact Finset.notMem_empty _, fun j => j.elim0⟩

/-- **Indistinguishability of Cyclic CFI Structures in Uniform Rank Logic (`FP + rk`)**:
for every `FP + rk` sentence `φ` over `abelianColoredSig cfiSig`, setting `K = φ.elemVarDepth`,
`m = 2 * K + treeSize (2 * K) + 4`, and `i = 2 * K + 1`, `φ` cannot distinguish
`cfiFinStruct m i 0` from `cfiFinStruct m i (twistAt i 0)`. -/
theorem cfiFinStruct_fpRk_equiv (φ : Formula (abelianColoredSig cfiSig) .fpRk [] Empty Empty) :
    let K := φ.elemVarDepth
    let m := 2 * K + treeSize (2 * K) + 4
    let i := 2 * K + 1
    φ.Realize (cfiFinStruct m i 0).toTwoSorted RelEnv.empty Empty.elim Empty.elim ↔
      φ.Realize (cfiFinStruct m i (twistAt i ⟨0, by omega⟩)).toTwoSorted
        RelEnv.empty Empty.elim Empty.elim := by
  intro K m i
  let I := cfiRankGameInvariant K
  have hbase : I.rel (Nat.zero_le K) Fin.elim0 Fin.elim0 := cfiRankGameInvariant_rel_nil K
  have hS := I.realize_iff_sentence hbase φ le_rfl
  have h1 := Formula.realize_iso (cfiFinStructIso m i 0) φ RelEnv.empty Empty.elim Empty.elim
  have h2 := Formula.realize_iso (cfiFinStructIso m i (twistAt i ⟨0, by omega⟩)) φ
    RelEnv.empty Empty.elim Empty.elim
  have hE1 : (cfiFinStructIso m i 0).toEquiv ∘ Empty.elim = Empty.elim := funext fun x => x.elim
  have hN1 : Fin.cast (congrArg (· + 1) (Fintype.card_congr (cfiFinStructIso m i 0).toEquiv)) ∘
      Empty.elim = Empty.elim := funext fun x => x.elim
  have hE2 : (cfiFinStructIso m i (twistAt i ⟨0, by omega⟩)).toEquiv ∘ Empty.elim = Empty.elim :=
    funext fun x => x.elim
  have hN2 : Fin.cast (congrArg (· + 1)
      (Fintype.card_congr (cfiFinStructIso m i (twistAt i ⟨0, by omega⟩)).toEquiv)) ∘
      Empty.elim = Empty.elim := funext fun x => x.elim
  have hρ1 : (RelEnv.map (cfiFinStructIso m i 0).toEquiv
      (RelEnv.empty (A := (cfiFinStruct m i 0).toTwoSorted.A)) :
      RelEnv [] (cfiStruct m i 0).A) = (fun {ar} => RelEnv.empty) := by
    funext ar r; nomatch r
  have hρ2 : (RelEnv.map (cfiFinStructIso m i (twistAt i ⟨0, by omega⟩)).toEquiv
      (RelEnv.empty (A := (cfiFinStruct m i (twistAt i ⟨0, by omega⟩)).toTwoSorted.A)) :
      RelEnv [] (cfiStruct m i (twistAt i ⟨0, by omega⟩)).A) = (fun {ar} => RelEnv.empty) := by
    funext ar r; nomatch r
  rw [hE1, hN1] at h1
  rw [hE2, hN2] at h2
  have h1' : φ.Realize (cfiFinStruct m i 0).toTwoSorted RelEnv.empty Empty.elim Empty.elim ↔
      φ.Realize (cfiStruct m i 0) RelEnv.empty Empty.elim Empty.elim :=
    h1.symm.trans (Iff.of_eq (congrArg (fun (ρ0 : RelEnv [] (cfiStruct m i 0).A) =>
      φ.Realize (cfiStruct m i 0) ρ0 Empty.elim Empty.elim) hρ1))
  have h2' : φ.Realize (cfiFinStruct m i (twistAt i ⟨0, by omega⟩)).toTwoSorted
        RelEnv.empty Empty.elim Empty.elim ↔
      φ.Realize (cfiStruct m i (twistAt i ⟨0, by omega⟩)) RelEnv.empty Empty.elim Empty.elim :=
    h2.symm.trans (Iff.of_eq (congrArg (fun (ρ0 : RelEnv []
        (cfiStruct m i (twistAt i ⟨0, by omega⟩)).A) =>
      φ.Realize (cfiStruct m i (twistAt i ⟨0, by omega⟩)) ρ0 Empty.elim Empty.elim) hρ2))
  exact h1'.trans (hS.trans h2'.symm)

end PaperLib.FiniteModelTheory

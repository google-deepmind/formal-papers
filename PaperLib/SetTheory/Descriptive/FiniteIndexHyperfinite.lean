/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Descriptive.AsymptoticDimension

import PaperLib.SetTheory.Descriptive.BorelGraph
import PaperLib.SetTheory.Descriptive.EOne
import PaperLib.SetTheory.Descriptive.HyperfiniteEquivalence
import Mathlib.Analysis.Real.Cardinality

/-!
# Subrelations, Finite-Index Extensions, and Smooth Unions of Hyperfinite Borel Relations

This module establishes the fundamental subrelation, finite-index, and increasing-smooth-union
permanence properties of `Setoid.IsHyperfiniteBorel`, together with canonical witnesses on `ℤ` and
`ℝ`. All results are proved under standard Lean axioms.

## Main definitions

* `Descriptive.parityModTwoSetoid`: congruence modulo `2` on `ℤ` as a `Setoid ℤ`.

## Main results

* `Setoid.IsHyperfiniteBorel.of_le`, `Setoid.IsHyperfiniteBorel.inf_right`,
  `Setoid.IsHyperfiniteBorel.inf_left`: hyperfiniteness of Borel subrelations and intersections.
* `Setoid.IsHyperfiniteBorel.of_finiteIndex`,
  `Setoid.IsHyperfiniteBorel.of_meetsAtMostClasses`: finite-index superrelation permanence of
  hyperfiniteness on standard Borel spaces.
* `Setoid.IsHyperfiniteBorel.of_exists_isSmooth`,
  `Setoid.IsSmooth.isHyperfiniteBorel`: hyperfiniteness of increasing unions of smooth
  subequivalence relations and of smooth countable Borel equivalence relations.
* `Descriptive.isHyperfiniteBorel_top_int_of_parityModTwo`,
  `Descriptive.not_isHyperfiniteBorel_top_real`: positive and sharpness witnesses on `ℤ` and `ℝ`.

## References

* S. Jackson, A. S. Kechris, and A. Louveau, *Countable Borel Equivalence Relations*,
  J. Math. Logic **2** (2002), 1–80, doi:10.1142/s0219061302000138, Proposition 1.3(i) and (vii).
* R. Dougherty, S. Jackson, and A. S. Kechris, *The Structure of Hyperfinite Borel Equivalence
  Relations*, Trans. Amer. Math. Soc. **341** (1994), 193–225,
  doi:10.1090/s0002-9947-1994-1149121-0, Lemma 5.2.
* S. Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, Boca Raton, 2009,
  doi:10.1201/9781584887942, ISBN 978-1-58488-793-5.
* Petr Naryshkin, Andrea Vaccaro, *Hyperfiniteness and Borel asymptotic dimension of boundary
  actions of hyperbolic groups*, arXiv:2306.02056 (2023) (source licensed under CC BY 4.0).
-/

public section

open Descriptive Function MeasureTheory Set

namespace Setoid

section Subrelation

variable {X : Type*} [MeasurableSpace X]

/-- **Borel subrelation permanence (JKL Proposition 1.3(i))**: every Borel subequivalence relation
`F ≤ E` of a hyperfinite Borel equivalence relation `E` is hyperfinite Borel. -/
theorem IsHyperfiniteBorel.of_le {E F : Setoid X} (hE : E.IsHyperfiniteBorel) (hF : F.IsBorel)
    (hle : F ≤ E) : F.IsHyperfiniteBorel := by
  obtain ⟨S, hS⟩ := hE.exists_hasFiniteBorelExhaustion
  refine IsHyperfiniteBorel.of_exists_isFiniteBorel (F := fun n ↦ F ⊓ S n) ?_ ?_ ?_
  · intro n
    rw [isFiniteBorel_iff, isBorel_iff]
    refine ⟨?_, fun x ↦ ((hS.isFiniteBorel n).finite_equivClass x).subset fun _ h ↦ h.2⟩
    have hgraph : {p : X × X | (F ⊓ S n) p.1 p.2} =
        {p : X × X | F p.1 p.2} ∩ {p : X × X | S n p.1 p.2} := rfl
    rw [hgraph]
    exact hF.measurableSet_setOf.inter (hS.isFiniteBorel n).isBorel.measurableSet_setOf
  · intro n x y hxy
    exact ⟨hxy.1, hS.mono (Nat.le_succ n) hxy.2⟩
  · intro x y
    refine ⟨fun hxy ↦ ?_, fun ⟨_, h⟩ ↦ h.1⟩
    obtain ⟨n, hn⟩ := (hS.rel_iff x y).mp (hle hxy)
    exact ⟨n, hxy, hn⟩

/-- The intersection `F ⊓ E` of a hyperfinite Borel equivalence relation `F` with any Borel
equivalence relation `E` is hyperfinite Borel. -/
theorem IsHyperfiniteBorel.inf_right {F E : Setoid X} (hF : F.IsHyperfiniteBorel)
    (hE : E.IsBorel) : (F ⊓ E).IsHyperfiniteBorel := by
  refine hF.of_le ?_ inf_le_left
  rw [isBorel_iff]
  exact hF.isBorel.measurableSet_setOf.inter hE.measurableSet_setOf

/-- The intersection `E ⊓ F` of any Borel equivalence relation `E` with a hyperfinite Borel
equivalence relation `F` is hyperfinite Borel. -/
theorem IsHyperfiniteBorel.inf_left {E F : Setoid X} (hE : E.IsBorel)
    (hF : F.IsHyperfiniteBorel) : (E ⊓ F).IsHyperfiniteBorel := by
  refine hF.of_le ?_ inf_le_right
  rw [isBorel_iff]
  exact hE.measurableSet_setOf.inter hF.isBorel.measurableSet_setOf

end Subrelation

section FiniteIndex

variable {X : Type*} [MeasurableSpace X]

private def symmTupleSetoid (k : ℕ) (R : Setoid X) : Setoid (Fin k → X) where
  r u v := ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, R (u i) (v (σ i))
  iseqv :=
    { refl := fun u ↦ ⟨1, fun i ↦ R.refl (u i)⟩
      symm := fun ⟨σ, hσ⟩ ↦ ⟨σ⁻¹, fun i ↦ R.symm (by simpa using hσ (σ⁻¹ i))⟩
      trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ ↦ ⟨σ.trans τ, fun i ↦ R.trans (hσ i) (hτ (σ i))⟩ }

omit [MeasurableSpace X] in
private lemma symmTupleSetoid_rel (k : ℕ) (R : Setoid X) (u v : Fin k → X) :
    symmTupleSetoid k R u v ↔ ∃ σ : Equiv.Perm (Fin k), ∀ i : Fin k, R (u i) (v (σ i)) :=
  Iff.rfl

private lemma isFiniteBorel_symmTupleSetoid (k : ℕ) {R : Setoid X} (hR : R.IsFiniteBorel) :
    (symmTupleSetoid k R).IsFiniteBorel := by
  rw [isFiniteBorel_iff, isBorel_iff]
  refine ⟨?_, fun u ↦ ?_⟩
  · have hgraph : {p : (Fin k → X) × (Fin k → X) | symmTupleSetoid k R p.1 p.2} =
        ⋃ σ : Equiv.Perm (Fin k), ⋂ i : Fin k,
          {p : (Fin k → X) × (Fin k → X) | R (p.1 i) (p.2 (σ i))} := by
      ext ⟨u, v⟩; simp [symmTupleSetoid_rel]
    rw [hgraph]
    refine MeasurableSet.iUnion fun σ : Equiv.Perm (Fin k) ↦ MeasurableSet.iInter fun i ↦ ?_
    exact hR.isBorel.measurableSet_setOf.preimage
      (Measurable.prodMk ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply (σ i)).comp measurable_snd))
  · have hsub : {v : Fin k → X | symmTupleSetoid k R u v} ⊆
        ⋃ σ : Equiv.Perm (Fin k),
          Set.univ.pi fun j : Fin k ↦ {y : X | R (u (σ.symm j)) y} := by
      rintro v ⟨σ, hσ⟩
      refine Set.mem_iUnion.mpr ⟨σ, fun j _ ↦ ?_⟩
      simpa using hσ (σ.symm j)
    refine (Set.finite_iUnion fun σ : Equiv.Perm (Fin k) ↦
      Set.Finite.pi fun j ↦ hR.finite_equivClass (u (σ.symm j))).subset hsub

private lemma isHyperfiniteBorel_symmTupleSetoid (k : ℕ) {F : Setoid X}
    (hF : F.IsHyperfiniteBorel) : (symmTupleSetoid k F).IsHyperfiniteBorel := by
  obtain ⟨S, hS⟩ := hF.exists_hasFiniteBorelExhaustion
  refine IsHyperfiniteBorel.of_exists_isFiniteBorel (F := fun n ↦ symmTupleSetoid k (S n))
    (fun n ↦ isFiniteBorel_symmTupleSetoid k (hS.isFiniteBorel n))
    (fun n _ _ ⟨σ, hσ⟩ ↦ ⟨σ, fun i ↦ hS.mono (Nat.le_succ n) (hσ i)⟩) fun u v ↦ ?_
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨n, σ, hσ⟩ ↦ ⟨σ, fun i ↦ (hS.rel_iff _ _).mpr ⟨n, hσ i⟩⟩⟩
  choose m hm using fun i : Fin k ↦ (hS.rel_iff (u i) (v (σ i))).mp (hσ i)
  refine ⟨Finset.univ.sup m, σ, fun i ↦ ?_⟩
  exact hS.mono (Finset.le_sup (f := m) (Finset.mem_univ i)) (hm i)

private def HasTupleGen {k : ℕ} (F : Setoid X) (g : ℕ → X → X) (x : X) (idx : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, i.val = 0 → idx i = 0) ∧
    (∀ i j : Fin k, i ≠ j → ¬ F (g (idx i) x) (g (idx j) x)) ∧
    ∀ m : ℕ, ∃ i : Fin k, F (g m x) (g (idx i) x)

private lemma measurableSet_hasTupleGen {k : ℕ} {F : Setoid X} (hF : F.IsBorel)
    {g : ℕ → X → X} (hg : ∀ n : ℕ, Measurable (g n)) (idx : Fin k → ℕ) :
    MeasurableSet {x : X | HasTupleGen F g x idx} := by
  have heq : {x : X | HasTupleGen F g x idx} =
      {x : X | ∀ i : Fin k, i.val = 0 → idx i = 0} ∩
        ((⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j), {x : X | F (g (idx i) x) (g (idx j) x)}ᶜ) ∩
        (⋂ m : ℕ, ⋃ i : Fin k, {x : X | F (g m x) (g (idx i) x)})) := by
    ext x
    simp [HasTupleGen]
  rw [heq]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact (hF.measurableSet_setOf.preimage ((hg (idx i)).prodMk (hg (idx j)))).compl
  · refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun i ↦ ?_
    exact hF.measurableSet_setOf.preimage ((hg m).prodMk (hg (idx i)))

omit [MeasurableSpace X] in
private lemma exists_hasTupleGen_of_ncard_eq {k : ℕ} (hk : 1 ≤ k) {E F : Setoid X}
    {g : ℕ → X → X} (hg0 : g 0 = id) (hgen : ∀ x y : X, E x y ↔ ∃ n : ℕ, g n x = y)
    {x : X} (hfin : (classesMeeting F {y : X | E x y}).Finite)
    (hcard : (classesMeeting F {y : X | E x y}).ncard = k) :
    ∃ idx : Fin k → ℕ, HasTupleGen F g x idx := by
  classical
  have hmem_x : {z : X | F x z} ∈ classesMeeting F {y : X | E x y} := ⟨x, E.refl x, rfl⟩
  let Sfin : Finset (Set X) := hfin.toFinset
  have hSfin_card : Sfin.card = k := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have hC0 : {z : X | F x z} ∈ Sfin := hfin.mem_toFinset.mpr hmem_x
  have hrest_card : (Sfin.erase {z : X | F x z}).card = k - 1 := by
    rw [Finset.card_erase_of_mem hC0, hSfin_card]
  let eRest : Fin (k - 1) ≃ {C : Set X // C ∈ Sfin.erase {z : X | F x z}} :=
    Fintype.equivOfCardEq (by simp [hrest_card])
  let enumC : Fin k → Set X := fun i ↦
    if h0 : i.val = 0 then {z : X | F x z}
    else (eRest ⟨i.val - 1, by omega⟩).val
  have henum_mem : ∀ i : Fin k, enumC i ∈ classesMeeting F {y : X | E x y} := fun i ↦ by
    dsimp only [enumC]
    split_ifs with h0
    · exact hmem_x
    · exact hfin.mem_toFinset.mp (Finset.mem_of_mem_erase (eRest ⟨i.val - 1, by omega⟩).property)
  have henum_inj : Function.Injective enumC := by
    intro i j hij
    dsimp only [enumC] at hij
    split_ifs at hij with hi hj
    · exact Fin.ext (by omega)
    · exfalso
      have hne := (Finset.mem_erase.mp (eRest ⟨j.val - 1, by omega⟩).property).1
      exact hne hij.symm
    · exfalso
      have hne := (Finset.mem_erase.mp (eRest ⟨i.val - 1, by omega⟩).property).1
      exact hne hij
    · have hsub : eRest ⟨i.val - 1, by omega⟩ = eRest ⟨j.val - 1, by omega⟩ := Subtype.ext hij
      have hfin_eq := eRest.injective hsub
      have hval : i.val - 1 = j.val - 1 := congrArg Fin.val hfin_eq
      exact Fin.ext (by omega)
  have henum_surj : ∀ C ∈ classesMeeting F {y : X | E x y}, ∃ i : Fin k, enumC i = C := by
    intro C hC
    by_cases hCx : C = {z : X | F x z}
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [enumC, hCx]
    · have hC_er : C ∈ Sfin.erase {z : X | F x z} :=
        Finset.mem_erase.mpr ⟨hCx, hfin.mem_toFinset.mpr hC⟩
      let j := eRest.symm ⟨C, hC_er⟩
      refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
      have hne0 : j.val + 1 ≠ 0 := Nat.succ_ne_zero _
      dsimp only [enumC]
      rw [dite_eq_right hne0]
      have hjj : (⟨j.val + 1 - 1, by omega⟩ : Fin (k - 1)) = j := Fin.ext (by simp)
      rw [hjj]
      exact congrArg Subtype.val (eRest.apply_symm_apply ⟨C, hC_er⟩)
  have hex_n : ∀ i : Fin k, ∃ n : ℕ, (i.val = 0 → n = 0) ∧ {z : X | F (g n x) z} = enumC i := by
    intro i
    by_cases hi0 : i.val = 0
    · refine ⟨0, fun _ ↦ rfl, ?_⟩
      simp [enumC, hi0, hg0]
    · obtain ⟨y, hyE, hyC⟩ := henum_mem i
      obtain ⟨n, rfl⟩ := (hgen x y).mp hyE
      exact ⟨n, fun h ↦ absurd h hi0, hyC⟩
  choose idx hidx0 hidxC using hex_n
  refine ⟨idx, fun i hi0 ↦ hidx0 i hi0, ?_, ?_⟩
  · intro i j hij hrel
    have hEq : enumC i = enumC j := by
      rw [← hidxC i, ← hidxC j]
      exact (equivClass_eq_iff F.iseqv).mpr hrel
    exact hij (henum_inj hEq)
  · intro m
    have hm_mem : {z : X | F (g m x) z} ∈ classesMeeting F {y : X | E x y} :=
      ⟨g m x, (hgen x (g m x)).mpr ⟨m, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := henum_surj _ hm_mem
    refine ⟨i, (equivClass_eq_iff F.iseqv).mp ?_⟩
    rw [hi.symm, hidxC i]

private lemma isHyperfiniteBorel_fixedIndex {k : ℕ} (hk : 1 ≤ k)
    {E F : Setoid X} (hF : F.IsHyperfiniteBorel) (hle : F ≤ E)
    {g : ℕ → X → X} (hg0 : g 0 = id) (hg : ∀ n : ℕ, Measurable (g n))
    (hgen : ∀ x y : X, E x y ↔ ∃ n : ℕ, g n x = y)
    (hcard : ∀ x : X, (classesMeeting F {y : X | E x y}).Finite ∧
      (classesMeeting F {y : X | E x y}).ncard = k) :
    E.IsHyperfiniteBorel := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin k → ℕ)
  have hex_nat : ∀ x : X, ∃ n : ℕ, HasTupleGen F g x (e n) := fun x ↦ by
    obtain ⟨idx, hidx⟩ := exists_hasTupleGen_of_ncard_eq hk hg0 hgen (hcard x).1 (hcard x).2
    obtain ⟨n, rfl⟩ := he idx
    exact ⟨n, hidx⟩
  let nPick : X → ℕ := fun x ↦ @Nat.find _ (Classical.decPred _) (hex_nat x)
  have hnPick_spec : ∀ x : X, HasTupleGen F g x (e (nPick x)) := fun x ↦
    @Nat.find_spec _ (Classical.decPred _) (hex_nat x)
  have hnPick_meas : Measurable nPick := by
    classical
    refine measurable_to_countable' fun n ↦ ?_
    have hpre : nPick ⁻¹' {n} =
        {x : X | HasTupleGen F g x (e n)} \ ⋃ m < n, {x : X | HasTupleGen F g x (e m)} := by
      ext x; simp [nPick, Nat.find_eq_iff]
    rw [hpre]
    exact (measurableSet_hasTupleGen hF.isBorel hg (e n)).diff
      (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_hasTupleGen hF.isBorel hg (e m))
  let ψ : X → Fin k → X := fun x i ↦ g (e (nPick x) i) x
  have hψ_meas : Measurable ψ := by
    refine Measurable.of_eval fun i s hs ↦ ?_
    have hpre : (fun x ↦ ψ x i) ⁻¹' s =
        ⋃ n : ℕ, (nPick ⁻¹' {n}) ∩ (g (e n i) ⁻¹' s) := by
      ext x; simp [ψ]
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (hnPick_meas (measurableSet_singleton n)).inter (hg (e n i) hs)
  have hψ_zero : ∀ x : X, ψ x ⟨0, by omega⟩ = x := fun x ↦ by
    have h0 : e (nPick x) ⟨0, by omega⟩ = 0 := (hnPick_spec x).1 ⟨0, by omega⟩ rfl
    change g (e (nPick x) ⟨0, by omega⟩) x = x
    rw [h0, hg0]; rfl
  have hψ_inj : Function.Injective ψ := fun x y hxy ↦ by
    have h0 := congr_fun hxy ⟨0, by omega⟩
    rwa [hψ_zero x, hψ_zero y] at h0
  have hψ_red : ∀ x y : X, E x y ↔ symmTupleSetoid k F (ψ x) (ψ y) := by
    intro x y
    constructor
    · intro hxy
      have huniq : ∀ i : Fin k, ∃! j : Fin k, F (ψ x i) (ψ y j) := by
        intro i
        have hEy : E y (ψ x i) :=
          E.trans (E.symm hxy) ((hgen x (ψ x i)).mpr ⟨e (nPick x) i, rfl⟩)
        obtain ⟨m, hm⟩ := (hgen y (ψ x i)).mp hEy
        obtain ⟨j, hj⟩ := (hnPick_spec y).2.2 m
        refine ⟨j, hm ▸ hj, fun j' hj' ↦ ?_⟩
        by_contra hne
        exact (hnPick_spec y).2.1 j' j hne (F.trans (F.symm hj') (hm ▸ hj))
      choose σ hσ_rel hσ_uniq using huniq
      have hσ_inj : Function.Injective σ := by
        intro i₁ i₂ heq
        by_contra hne
        exact (hnPick_spec x).2.1 i₁ i₂ hne
          (F.trans (hσ_rel i₁) (heq ▸ F.symm (hσ_rel i₂)))
      exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj), hσ_rel⟩
    · rintro ⟨σ, hσ⟩
      have h0 : F (ψ x ⟨0, by omega⟩) (ψ y (σ ⟨0, by omega⟩)) := hσ ⟨0, by omega⟩
      rw [hψ_zero x] at h0
      have hE_y : E y (ψ y (σ ⟨0, by omega⟩)) :=
        (hgen y _).mpr ⟨e (nPick y) (σ ⟨0, by omega⟩), rfl⟩
      exact E.trans (hle h0) (E.symm hE_y)
  exact IsHyperfiniteBorel.of_injective_borelReduction hψ_meas hψ_inj hψ_red
    (isHyperfiniteBorel_symmTupleSetoid k hF)

/-- **Finite-index extension of hyperfinite Borel equivalence relations
(JKL Proposition 1.3(vii))**:
if `F ≤ E` are Borel equivalence relations on a standard Borel space `X`, `F` is hyperfinite Borel,
and every `E`-class meets only finitely many `F`-classes, then `E` is hyperfinite Borel. -/
theorem IsHyperfiniteBorel.of_finiteIndex [StandardBorelSpace X] {E F : Setoid X}
    (hE : E.IsBorel) (hF : F.IsHyperfiniteBorel) (hle : F ≤ E)
    (hfin : ∀ x : X, (classesMeeting F {y : X | E x y}).Finite) :
    E.IsHyperfiniteBorel := by
  -- Step 1: E has countable classes as a finite union of countable F-classes.
  have hE_cnt : E.IsCountableBorel := by
    refine ⟨hE, fun x ↦ ?_⟩
    have hEq : {y : X | E x y} = ⋃ C ∈ classesMeeting F {y : X | E x y}, C := by
      ext y
      simp only [mem_ofPred_eq, mem_iUnion, mem_classesMeeting_iff, exists_prop]
      refine ⟨fun hxy ↦ ⟨{z : X | F y z}, ⟨y, hxy, rfl⟩, F.refl y⟩, ?_⟩
      rintro ⟨_, ⟨z, hxz, rfl⟩, hzy⟩
      exact E.trans hxz (hle hzy)
    rw [hEq]
    refine (hfin x).countable.biUnion fun C hC ↦ ?_
    obtain ⟨z, _, rfl⟩ := hC
    exact hF.isCountableBorel.countable_equivClass z
  obtain ⟨g, hg0, hg, hgen⟩ := hE_cnt.exists_measurable_generators_id
  -- Step 2: Partition X into E-invariant Borel strata S k of points with k F-classes in [x]_E.
  let S : ℕ → Set X := fun k ↦ {x : X | (classesMeeting F {y : X | E x y}).ncard = k}
  have hS_inv : ∀ (k : ℕ) ⦃x y : X⦄, x ∈ S k → E x y → y ∈ S k := fun k x y hx hxy ↦ by
    have hcls : {z : X | E x z} = {z : X | E y z} := (equivClass_eq_iff E.iseqv).mpr hxy
    simpa [S, hcls] using hx
  have hS0_empty : S 0 = ∅ := by
    ext x
    simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact (Set.ncard_pos (hfin x)).mpr ⟨{z : X | F x z}, ⟨x, E.refl x, rfl⟩⟩ |>.ne'
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := by
    intro k
    cases k with
    | zero => exact hS0_empty ▸ MeasurableSet.empty
    | succ m =>
      have heq : S (m + 1) = ⋃ idx : Fin (m + 1) → ℕ, {x : X | HasTupleGen F g x idx} := by
        ext x
        simp only [S, mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hcard
          exact exists_hasTupleGen_of_ncard_eq (Nat.succ_pos m) hg0 hgen (hfin x) hcard
        · rintro ⟨idx, _, hdisj, hcov⟩
          let φ : Fin (m + 1) → Set X := fun i ↦ {z : X | F (g (idx i) x) z}
          have hrange : Set.range φ = classesMeeting F {y : X | E x y} := by
            ext C
            simp only [Set.mem_range, mem_classesMeeting_iff, φ]
            constructor
            · rintro ⟨i, rfl⟩
              exact ⟨g (idx i) x, (hgen x _).mpr ⟨idx i, rfl⟩, rfl⟩
            · rintro ⟨y, hyE, rfl⟩
              obtain ⟨n, rfl⟩ := (hgen x y).mp hyE
              obtain ⟨i, hi⟩ := hcov n
              exact ⟨i, (equivClass_eq_iff F.iseqv).mpr (F.symm hi)⟩
          have hφ_inj : Function.Injective φ := fun i j hij ↦ by
            by_contra hne
            exact hdisj i j hne ((equivClass_eq_iff F.iseqv).mp hij)
          rw [← hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card,
            Fintype.card_fin]
      rw [heq]
      exact MeasurableSet.iUnion fun idx ↦ measurableSet_hasTupleGen hF.isBorel hg idx
  -- Step 3: Glue hyperfiniteness across the countable Borel E-invariant partition S.
  refine IsHyperfiniteBorel.of_countable_disjoint_cover hS_meas
    (fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.symm.trans h₂))
    (fun x ↦ ⟨(classesMeeting F {y : X | E x y}).ncard, rfl⟩) hS_inv fun k ↦ ?_
  cases k with
  | zero =>
    have hE0 : IsEmpty (S 0) := ⟨fun ⟨x, hx⟩ ↦ (hS0_empty ▸ hx).elim⟩
    exact ⟨(hE.subtype (S 0)), fun _ ↦ E.comap Subtype.val,
      fun _ ↦ ⟨hE.subtype (S 0), fun x ↦ hE0.elim x⟩, monotone_const,
      fun x _ ↦ hE0.elim x⟩
  | succ m =>
    have : StandardBorelSpace (S (m + 1)) :=
      (MeasurableEmbedding.subtypeVal (hS_meas (m + 1))).standardBorel
    let E' : Setoid (S (m + 1)) := E.comap Subtype.val
    let F' : Setoid (S (m + 1)) := F.comap Subtype.val
    let g' : ℕ → S (m + 1) → S (m + 1) := fun n x ↦
      ⟨g n x.val, hS_inv (m + 1) x.property ((hgen x.val _).mpr ⟨n, rfl⟩)⟩
    have hg'0 : g' 0 = id := by ext x; simp [g', hg0]
    have hg'_meas : ∀ n : ℕ, Measurable (g' n) := fun n ↦
      ((hg n).comp measurable_subtypeVal).subtype_mk
    have hgen' : ∀ x y : S (m + 1), E' x y ↔ ∃ n : ℕ, g' n x = y := fun x y ↦ by
      simp only [E', Setoid.comap_rel, hgen x.val y.val, Subtype.ext_iff, g']
    refine isHyperfiniteBorel_fixedIndex (Nat.succ_pos m) (hF.subtype (S (m + 1)))
      (fun _ _ h ↦ hle h) hg'0 hg'_meas hgen' fun x ↦ ?_
    let f : Set (S (m + 1)) → Set X := fun A ↦ Subtype.val '' A
    have hImg : f '' classesMeeting F' {y : S (m + 1) | E' x y} =
        classesMeeting F {y : X | E x.val y} := by
      ext C
      simp only [Set.mem_image, mem_classesMeeting_iff, f]
      constructor
      · rintro ⟨_, ⟨y, hyE, rfl⟩, rfl⟩
        refine ⟨y.val, hyE, ?_⟩
        ext z
        simp only [Set.mem_image, mem_ofPred_eq, Subtype.exists]
        exact ⟨fun hzy ↦ ⟨z, hS_inv (m + 1) y.property (hle hzy), hzy, rfl⟩,
          fun ⟨_, _, hzy, heq⟩ ↦ heq ▸ hzy⟩
      · rintro ⟨y, hyE, rfl⟩
        have hyS : y ∈ S (m + 1) := hS_inv (m + 1) x.property hyE
        refine ⟨{z : S (m + 1) | F' ⟨y, hyS⟩ z}, ⟨⟨y, hyS⟩, hyE, rfl⟩, ?_⟩
        ext z
        simp only [Set.mem_image, mem_ofPred_eq, Subtype.exists]
        exact ⟨fun ⟨_, _, hzy, heq⟩ ↦ heq ▸ hzy,
          fun hzy ↦ ⟨z, hS_inv (m + 1) hyS (hle hzy), hzy, rfl⟩⟩
    have hf_inj : Function.Injective f := Set.image_injective.mpr Subtype.coe_injective
    have hfin' : (classesMeeting F' {y : S (m + 1) | E' x y}).Finite :=
      (hImg ▸ hfin x.val).of_finite_image hf_inj.injOn
    have hcard' : (classesMeeting F' {y : S (m + 1) | E' x y}).ncard = m + 1 := by
      rw [← Set.ncard_image_of_injective _ hf_inj, hImg]
      exact x.property
    exact ⟨hfin', hcard'⟩

/-- Bounded-index corollary of `Setoid.IsHyperfiniteBorel.of_finiteIndex`: if every `E`-class meets
at most `M` `F`-classes (`MeetsAtMostClasses F {y | E x y} M`), then `E` is hyperfinite Borel. -/
theorem IsHyperfiniteBorel.of_meetsAtMostClasses [StandardBorelSpace X] {E F : Setoid X} {M : ℕ}
    (hE : E.IsBorel) (hF : F.IsHyperfiniteBorel) (hle : F ≤ E)
    (hM : ∀ x : X, MeetsAtMostClasses F {y : X | E x y} M) :
    E.IsHyperfiniteBorel :=
  hF.of_finiteIndex hE hle fun x ↦ (meetsAtMostClasses_iff_finite_and_ncard_le.mp (hM x)).1

end FiniteIndex

section SmoothExhaustion

private lemma measurableSet_boundedStepGraph_adj {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (F : ℕ → Setoid X) (hF_borel : ∀ n : ℕ, (F n).IsBorel)
    (σ : ℕ → X → X) (hσ_meas : ∀ n : ℕ, Measurable (σ n)) (g : ℕ → X → X)
    (hg_meas : ∀ k : ℕ, Measurable (g k)) (n m : ℕ) :
    MeasurableSet {p : X × X | p.1 ≠ p.2 ∧ ∃ j ≤ m,
      F j p.1 p.2 ∧
        borelSectionIndex g (σ j) p.1 ≤ n ∧ borelSectionIndex g (σ j) p.2 ≤ n} := by
  have hne : MeasurableSet {p : X × X | p.1 ≠ p.2} :=
    (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).compl
  have heq : {p : X × X | p.1 ≠ p.2 ∧ ∃ j ≤ m,
      F j p.1 p.2 ∧
        borelSectionIndex g (σ j) p.1 ≤ n ∧ borelSectionIndex g (σ j) p.2 ≤ n} =
      {p : X × X | p.1 ≠ p.2} ∩
      ⋃ j : Fin (m + 1),
        ({p : X × X | F j.val p.1 p.2} ∩
          ({p : X × X | borelSectionIndex g (σ j.val) p.1 ≤ n} ∩
            {p : X × X | borelSectionIndex g (σ j.val) p.2 ≤ n})) := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, Fin.exists_iff]
    exact ⟨fun ⟨hne, j, hj, h⟩ ↦ ⟨hne, j, Nat.lt_succ_of_le hj, h⟩,
      fun ⟨hne, j, hj, h⟩ ↦ ⟨hne, j, Nat.lt_succ_iff.mp hj, h⟩⟩
  rw [heq]
  refine hne.inter (MeasurableSet.iUnion fun j ↦ ?_)
  have hidx := measurable_borelSectionIndex hg_meas (hσ_meas j.val)
  refine (hF_borel j.val).measurableSet_setOf.inter ?_
  exact ((hidx.comp measurable_fst) measurableSet_Iic).inter
    ((hidx.comp measurable_snd) measurableSet_Iic)

private noncomputable def smoothStageGraph {X : Type*} (F : ℕ → Setoid X) (σ : ℕ → X → X)
    (g : ℕ → X → X) (n m : ℕ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ∃ j ≤ m, F j x y ∧
    borelSectionIndex g (σ j) x ≤ n ∧ borelSectionIndex g (σ j) y ≤ n
  symm := ⟨fun _ _ ⟨hne, j, hjm, hF, h1, h2⟩ ↦ ⟨hne.symm, j, hjm, (F j).symm hF, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma ncard_finset_biUnion_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ (s : Set α), f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    have heq' : (⋃ b ∈ insert a (s : Set α), f b) = f a ∪ ⋃ b ∈ (s : Set α), f b := by
      simp
    rw [Finset.coe_insert, Finset.sum_insert has, heq']
    calc (f a ∪ ⋃ b ∈ (s : Set α), f b).ncard
        ≤ (f a).ncard + (⋃ b ∈ (s : Set α), f b).ncard := Set.ncard_union_le _ _
      _ ≤ (f a).ncard + ∑ b ∈ s, (f b).ncard := Nat.add_le_add_left ih _

private lemma smoothStageGraph_slice_finite_ncard {X : Type*} {E : Setoid X} (F : ℕ → Setoid X)
    (hF_le : ∀ n : ℕ, F n ≤ E) (σ : ℕ → X → X) (hσ_rel : ∀ n x, F n x (σ n x))
    (hσ_inv : ∀ n x y, F n x y → σ n x = σ n y) (g : ℕ → X → X)
    (hg_rel : ∀ x y, E x y ↔ ∃ k, g k x = y) (n j : ℕ) (u : X) :
    {y : X | F j u y ∧ borelSectionIndex g (σ j) y ≤ n}.Finite ∧
      {y : X | F j u y ∧ borelSectionIndex g (σ j) y ≤ n}.ncard ≤ n + 1 := by
  let B : Set X := {y : X | F j u y ∧ borelSectionIndex g (σ j) y ≤ n}
  have hinj : Set.InjOn (borelSectionIndex g (σ j)) {y : X | F j u y} :=
    injOn_borelSectionIndex (hσ_inv j)
      (fun z ↦ (hg_rel (σ j z) z).mp (E.symm (hF_le j (hσ_rel j z)))) u
  have himg : borelSectionIndex g (σ j) '' B ⊆ (Finset.Iic n : Set ℕ) := by
    rintro k ⟨y, hy, rfl⟩
    exact Finset.mem_Iic.mpr hy.2
  have hinjB : Set.InjOn (borelSectionIndex g (σ j)) B := hinj.mono fun _ hy ↦ hy.1
  have hfinB : B.Finite :=
    ((Finset.finite_toSet (Finset.Iic n)).subset himg).of_finite_image hinjB
  have hcardB : B.ncard ≤ n + 1 := by
    rw [← hinjB.ncard_image]
    refine (Set.ncard_le_ncard himg (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset, Nat.card_Iic]
  exact ⟨hfinB, hcardB⟩

private lemma smoothStageGraph_reachable_zero {X : Type*} {E : Setoid X} (F : ℕ → Setoid X)
    (hF_le : ∀ n : ℕ, F n ≤ E) (σ : ℕ → X → X) (hσ_rel : ∀ n x, F n x (σ n x))
    (hσ_inv : ∀ n x y, F n x y → σ n x = σ n y) (g : ℕ → X → X)
    (hg_rel : ∀ x y, E x y ↔ ∃ k, g k x = y) (n : ℕ) (x : X) :
    {y : X | (smoothStageGraph F σ g n 0).Reachable x y}.Finite ∧
      {y : X | (smoothStageGraph F σ g n 0).Reachable x y}.ncard ≤ (n + 1) ^ 1 := by
  have hsub : {y : X | (smoothStageGraph F σ g n 0).Reachable x y} ⊆
      insert x {y : X | F 0 x y ∧ borelSectionIndex g (σ 0) y ≤ n} := by
    intro y ⟨p⟩
    induction p with
    | nil => exact mem_insert _ _
    | @cons u v w hadj _ ih =>
      have hstep : F 0 u v ∧ borelSectionIndex g (σ 0) u ≤ n ∧
          borelSectionIndex g (σ 0) v ≤ n := by
        obtain ⟨_, j, hj0, hF, h1, h2⟩ := hadj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj0
        exact ⟨hF, h1, h2⟩
      rcases ih with rfl | hwx
      · exact Or.inr ⟨hstep.1, hstep.2.2⟩
      · exact Or.inr ⟨(F 0).trans hstep.1 hwx.1, hwx.2⟩
  rcases em (borelSectionIndex g (σ 0) x ≤ n) with hx0 | hx0
  · have hsub' : {y : X | (smoothStageGraph F σ g n 0).Reachable x y} ⊆
        {y : X | F 0 x y ∧ borelSectionIndex g (σ 0) y ≤ n} := by
      intro y hy
      rcases hsub hy with hmem | hmem
      · rw [Set.mem_singleton_iff.mp hmem]; exact ⟨(F 0).refl x, hx0⟩
      · exact hmem
    have hb := smoothStageGraph_slice_finite_ncard F hF_le σ hσ_rel hσ_inv g hg_rel n 0 x
    exact ⟨hb.1.subset hsub', (Set.ncard_le_ncard hsub' hb.1).trans
      (by simpa [pow_one] using hb.2)⟩
  · have hsub' : {y : X | (smoothStageGraph F σ g n 0).Reachable x y} ⊆ {x} := by
      intro y ⟨p⟩
      cases p with
      | nil => rfl
      | cons hadj _ =>
        obtain ⟨_, j, hj0, _, h1, _⟩ := hadj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj0
        exact absurd h1 hx0
    exact ⟨(Set.finite_singleton x).subset hsub',
      (Set.ncard_le_ncard hsub' (Set.finite_singleton x)).trans (by simp)⟩

private lemma smoothStageGraph_reachable_succ_crossing {X : Type*} {E : Setoid X} (F : ℕ → Setoid X)
    (hF_le : ∀ n : ℕ, F n ≤ E) (hF_mono : ∀ n : ℕ, F n ≤ F (n + 1))
    (σ : ℕ → X → X) (hσ_rel : ∀ n x, F n x (σ n x))
    (hσ_inv : ∀ n x y, F n x y → σ n x = σ n y) (g : ℕ → X → X)
    (hg_rel : ∀ x y, E x y ↔ ∃ k, g k x = y) (n m : ℕ) (x : X)
    (ih : ∀ z : X, {y : X | (smoothStageGraph F σ g n m).Reachable z y}.Finite ∧
      {y : X | (smoothStageGraph F σ g n m).Reachable z y}.ncard ≤ (n + 1) ^ (m + 1))
    (hcross : ∃ z ∈ {z : X | F (m + 1) x z ∧ borelSectionIndex g (σ (m + 1)) z ≤ n},
      (smoothStageGraph F σ g n m).Reachable x z) :
    {y : X | (smoothStageGraph F σ g n (m + 1)).Reachable x y}.Finite ∧
      {y : X | (smoothStageGraph F σ g n (m + 1)).Reachable x y}.ncard ≤ (n + 1) ^ (m + 2) := by
  have hF_le_of : ∀ {a b : ℕ}, a ≤ b → F a ≤ F b := fun hab ↦ monotone_nat_of_le_succ hF_mono hab
  let B : Set X := {z : X | F (m + 1) x z ∧ borelSectionIndex g (σ (m + 1)) z ≤ n}
  have hB := smoothStageGraph_slice_finite_ncard F hF_le σ hσ_rel hσ_inv g hg_rel n (m + 1) x
  obtain ⟨z₀, hz₀B, hz₀R⟩ := hcross
  have hsub : {y : X | (smoothStageGraph F σ g n (m + 1)).Reachable x y} ⊆
      ⋃ z ∈ B, {y : X | (smoothStageGraph F σ g n m).Reachable z y} := by
    intro y ⟨p⟩
    have hreach_all : ∀ {u v : X}, (smoothStageGraph F σ g n (m + 1)).Reachable u v →
        F (m + 1) u v ∧
        ((smoothStageGraph F σ g n m).Reachable u v ∨
          ∃ z, F (m + 1) u z ∧ borelSectionIndex g (σ (m + 1)) z ≤ n ∧
            (smoothStageGraph F σ g n m).Reachable z v) := by
      intro u v ⟨q⟩
      induction q with
      | nil => exact ⟨(F (m + 1)).refl _, Or.inl (.refl _)⟩
      | @cons a b c hadj _ ihq =>
        have hFab : F (m + 1) a b := by
          obtain ⟨_, j, hjm, hFj, _, _⟩ := hadj
          exact hF_le_of hjm hFj
        refine ⟨(F (m + 1)).trans hFab ihq.1, ?_⟩
        obtain ⟨hne, j, hjm, hFj, h1, h2⟩ := hadj
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjm) with hlt | rfl
        · have hadj_m : (smoothStageGraph F σ g n m).Adj a b :=
            ⟨hne, j, Nat.lt_succ_iff.mp hlt, hFj, h1, h2⟩
          rcases ihq.2 with hbc | ⟨z, hFz, hzidx, hzc⟩
          · exact Or.inl (hadj_m.reachable.trans hbc)
          · exact Or.inr ⟨z, (F (m + 1)).trans hFab hFz, hzidx, hzc⟩
        · rcases ihq.2 with hbc | ⟨z, hFz, hzidx, hzc⟩
          · exact Or.inr ⟨b, hFab, h2, hbc⟩
          · exact Or.inr ⟨z, (F (m + 1)).trans hFab hFz, hzidx, hzc⟩
    rcases (hreach_all ⟨p⟩).2 with hxy_m | ⟨z, hxz, hzidx, hzy_m⟩
    · exact Set.mem_biUnion hz₀B (hz₀R.symm.trans hxy_m)
    · exact Set.mem_biUnion ⟨hxz, hzidx⟩ hzy_m
  have hfin_u : (⋃ z ∈ B, {y : X | (smoothStageGraph F σ g n m).Reachable z y}).Finite :=
    hB.1.biUnion fun z _ ↦ (ih z).1
  refine ⟨hfin_u.subset hsub, (Set.ncard_le_ncard hsub hfin_u).trans ?_⟩
  classical
  let tB := hB.1.toFinset
  have heq_u : (⋃ z ∈ B, {y : X | (smoothStageGraph F σ g n m).Reachable z y}) =
      ⋃ z ∈ (tB : Set X), {y : X | (smoothStageGraph F σ g n m).Reachable z y} := by
    ext y; simp [tB, B]
  rw [heq_u]
  refine (ncard_finset_biUnion_le tB _).trans ?_
  calc ∑ z ∈ tB, {y : X | (smoothStageGraph F σ g n m).Reachable z y}.ncard
      ≤ ∑ _z ∈ tB, (n + 1) ^ (m + 1) := Finset.sum_le_sum fun z _ ↦ (ih z).2
    _ = tB.card * (n + 1) ^ (m + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (n + 1) * (n + 1) ^ (m + 1) := by
      rw [← Set.ncard_eq_toFinset_card B hB.1]
      exact Nat.mul_le_mul_right _ hB.2
    _ = (n + 1) ^ (m + 2) := by ring

private lemma smoothStageGraph_reachable_succ_no_crossing {X : Type*}
    (F : ℕ → Setoid X) (hF_mono : ∀ n : ℕ, F n ≤ F (n + 1)) (σ : ℕ → X → X) (g : ℕ → X → X)
    (n m : ℕ) (x : X)
    (ihx : {y : X | (smoothStageGraph F σ g n m).Reachable x y}.Finite ∧
      {y : X | (smoothStageGraph F σ g n m).Reachable x y}.ncard ≤ (n + 1) ^ (m + 1))
    (hcross : ¬ ∃ z ∈ {z : X | F (m + 1) x z ∧ borelSectionIndex g (σ (m + 1)) z ≤ n},
      (smoothStageGraph F σ g n m).Reachable x z) :
    {y : X | (smoothStageGraph F σ g n (m + 1)).Reachable x y}.Finite ∧
      {y : X | (smoothStageGraph F σ g n (m + 1)).Reachable x y}.ncard ≤ (n + 1) ^ (m + 2) := by
  have hF_le_of : ∀ {a b : ℕ}, a ≤ b → F a ≤ F b := fun hab ↦ monotone_nat_of_le_succ hF_mono hab
  let B : Set X := {z : X | F (m + 1) x z ∧ borelSectionIndex g (σ (m + 1)) z ≤ n}
  have hsub : {y : X | (smoothStageGraph F σ g n (m + 1)).Reachable x y} ⊆
      {y : X | (smoothStageGraph F σ g n m).Reachable x y} := by
    intro y ⟨p⟩
    suffices h : ∀ {u v : X}, (smoothStageGraph F σ g n (m + 1)).Walk u v →
        (∀ z ∈ B, ¬ (smoothStageGraph F σ g n m).Reachable u z) →
        F (m + 1) x u → (smoothStageGraph F σ g n m).Reachable u v from
      h p (fun z hz hrz ↦ hcross ⟨z, hz, hrz⟩) ((F (m + 1)).refl x)
    intro u v q hno hxu
    induction q with
    | nil => exact .refl _
    | @cons a b c hadj _ ihq =>
      obtain ⟨hne, j, hjm, hFj, h1, h2⟩ := hadj
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hjm) with hlt | rfl
      · have hadj_m : (smoothStageGraph F σ g n m).Adj a b :=
          ⟨hne, j, Nat.lt_succ_iff.mp hlt, hFj, h1, h2⟩
        have hno_b : ∀ z ∈ B, ¬ (smoothStageGraph F σ g n m).Reachable b z :=
          fun z hz hbz ↦ hno z hz (hadj_m.reachable.trans hbz)
        exact hadj_m.reachable.trans (ihq hno_b ((F (m + 1)).trans hxu (hF_le_of hjm hFj)))
      · exact False.elim (hno a ⟨hxu, h1⟩ (.refl a))
  refine ⟨ihx.1.subset hsub, (Set.ncard_le_ncard hsub ihx.1).trans (ihx.2.trans ?_)⟩
  exact Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ _)

private lemma smoothStageGraph_reachable_finite_ncard {X : Type*} {E : Setoid X} (F : ℕ → Setoid X)
    (hF_le : ∀ n : ℕ, F n ≤ E) (hF_mono : ∀ n : ℕ, F n ≤ F (n + 1))
    (σ : ℕ → X → X) (hσ_rel : ∀ n x, F n x (σ n x))
    (hσ_inv : ∀ n x y, F n x y → σ n x = σ n y)
    (g : ℕ → X → X) (hg_rel : ∀ x y, E x y ↔ ∃ k, g k x = y)
    (n m : ℕ) (x : X) :
    {y : X | (smoothStageGraph F σ g n m).Reachable x y}.Finite ∧
      {y : X | (smoothStageGraph F σ g n m).Reachable x y}.ncard ≤ (n + 1) ^ (m + 1) := by
  induction m generalizing x with
  | zero => exact smoothStageGraph_reachable_zero F hF_le σ hσ_rel hσ_inv g hg_rel n x
  | succ m ih =>
    by_cases hcross : ∃ z ∈ {z : X | F (m + 1) x z ∧ borelSectionIndex g (σ (m + 1)) z ≤ n},
        (smoothStageGraph F σ g n m).Reachable x z
    · exact smoothStageGraph_reachable_succ_crossing F hF_le hF_mono σ hσ_rel hσ_inv g hg_rel
        n m x ih hcross
    · exact smoothStageGraph_reachable_succ_no_crossing F hF_mono σ g n m x (ih x) hcross

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- **Increasing smooth union theorem (`[DJK, Lemma 5.2]`)**: if `E` is a countable Borel
equivalence relation on a standard Borel space `X` and `E` is the union of an increasing sequence
`F : ℕ → Setoid X` of smooth Borel equivalence relations, then `E` is hyperfinite Borel. -/
theorem IsHyperfiniteBorel.of_exists_isSmooth {E : Setoid X} (hE : E.IsCountableBorel)
    {F : ℕ → Setoid X} (hF_smooth : ∀ n : ℕ, (F n).IsSmooth)
    (hF_mono : ∀ (n : ℕ) ⦃x y : X⦄, F n x y → F (n + 1) x y)
    (hF_eq : ∀ x y : X, E x y ↔ ∃ n : ℕ, F n x y) :
    E.IsHyperfiniteBorel := by
  -- Step 1: Uniformize Borel selectors σ n for each F n and measurable generators g for E.
  have hF_borel : ∀ n : ℕ, (F n).IsBorel := fun n ↦ (hF_smooth n).isBorel
  have hF_le : ∀ n : ℕ, F n ≤ E := fun n _ _ hxy ↦ (hF_eq _ _).mpr ⟨n, hxy⟩
  have hF_cnt : ∀ n : ℕ, (F n).IsCountableBorel := fun n ↦
    ⟨hF_borel n, fun x ↦ (hE.countable_equivClass x).mono fun _ hy ↦ hF_le n hy⟩
  choose σ hσ_meas hσ_rel hσ_inv using fun n : ℕ ↦
    (hF_smooth n).exists_borel_selector (hF_cnt n)
  obtain ⟨g, _, hg_meas, hg_rel⟩ := hE.exists_measurable_generators_id
  -- Step 2: Form the finite Borel stage subrelations H n from bounded-index smoothStageGraph.
  let H : ℕ → Setoid X := fun n ↦ (smoothStageGraph F σ g n n).reachableSetoid
  refine IsHyperfiniteBorel.of_exists_isFiniteBorel (F := H) ?_ ?_ ?_
  · intro n
    rw [isFiniteBorel_iff]
    have hfin : ∀ x : X, {y : X | H n x y}.Finite := fun x ↦
      (smoothStageGraph_reachable_finite_ncard F hF_le hF_mono σ hσ_rel hσ_inv
        g hg_rel n n x).1
    refine ⟨?_, hfin⟩
    have hgraph : (smoothStageGraph F σ g n n).IsBorelGraph := by
      rw [SimpleGraph.isBorelGraph_iff]
      exact measurableSet_boundedStepGraph_adj F hF_borel σ hσ_meas g hg_meas n n
    have hlf : (smoothStageGraph F σ g n n).IsLocallyFiniteBorelGraph :=
      ⟨hgraph, fun x ↦ (hfin x).subset fun _ hy ↦ hy.reachable⟩
    exact hlf.isBorel_reachableSetoid
  -- Step 3: Verify monotonicity H n ≤ H (n + 1) and exhaustion E = ⋃ n, H n.
  · intro n x y ⟨p⟩
    refine ⟨p.map (SimpleGraph.Hom.ofLE ?_)⟩
    intro u v ⟨hne, j, hjn, hFj, h1, h2⟩
    exact ⟨hne, j, hjn.trans (Nat.le_succ n), hFj, h1.trans (Nat.le_succ n),
      h2.trans (Nat.le_succ n)⟩
  · intro x y
    constructor
    · intro hxy
      obtain ⟨n₀, hn₀⟩ := (hF_eq x y).mp hxy
      let N := max n₀ (max (borelSectionIndex g (σ n₀) x) (borelSectionIndex g (σ n₀) y))
      refine ⟨N, ?_⟩
      rcases eq_or_ne x y with rfl | hne
      · exact .refl x
      · exact SimpleGraph.Adj.reachable ⟨hne, n₀, le_max_left _ _, hn₀,
          (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
    · rintro ⟨n, ⟨p⟩⟩
      induction p with
      | nil => exact E.refl _
      | @cons u v w hadj _ ih =>
        obtain ⟨_, j, _, hFj, _, _⟩ := hadj
        exact E.trans (hF_le j hFj) ih

/-- Every smooth countable Borel equivalence relation on a standard Borel space is hyperfinite
Borel. -/
theorem IsSmooth.isHyperfiniteBorel {E : Setoid X} (hS : E.IsSmooth) (hE : E.IsCountableBorel) :
    E.IsHyperfiniteBorel :=
  IsHyperfiniteBorel.of_exists_isSmooth hE (F := fun _ ↦ E) (fun _ ↦ hS)
    (fun _ _ _ h ↦ h) (fun _ _ ↦ ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩)

end SmoothExhaustion

end Setoid

namespace Descriptive

section Witnesses

/-- Congruence modulo `2` on `ℤ` as a `Setoid ℤ`. -/
@[expose] def parityModTwoSetoid : Setoid ℤ where
  r x y := x % 2 = y % 2
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma parityModTwoSetoid_def :
    parityModTwoSetoid = ⟨fun x y ↦ x % 2 = y % 2, parityModTwoSetoid.iseqv⟩ := rfl

@[simp, grind =]
lemma parityModTwoSetoid_rel {x y : ℤ} : parityModTwoSetoid x y ↔ x % 2 = y % 2 := Iff.rfl

/-- Positive witness on `ℤ`: `parityModTwoSetoid` is hyperfinite Borel of index `2` in
`(⊤ : Setoid ℤ)`, so `Setoid.IsHyperfiniteBorel.of_finiteIndex` yields hyperfiniteness of
`(⊤ : Setoid ℤ)`. -/
theorem isHyperfiniteBorel_top_int_of_parityModTwo :
    parityModTwoSetoid.IsHyperfiniteBorel ∧ (⊤ : Setoid ℤ).IsHyperfiniteBorel := by
  have hP_hyp : parityModTwoSetoid.IsHyperfiniteBorel := by
    let S : ℕ → Setoid ℤ := fun n ↦
      { r := fun x y ↦ x = y ∨ (x.natAbs ≤ n ∧ y.natAbs ≤ n ∧ x % 2 = y % 2)
        iseqv :=
          { refl := fun _ ↦ Or.inl rfl
            symm := fun h ↦
              h.elim (fun h ↦ Or.inl h.symm) fun ⟨hx, hy, hm⟩ ↦ Or.inr ⟨hy, hx, hm.symm⟩
            trans := fun h₁ h₂ ↦ by
              rcases h₁ with rfl | ⟨hx, hy, hm₁⟩
              · exact h₂
              · rcases h₂ with rfl | ⟨_, hz, hm₂⟩
                · exact Or.inr ⟨hx, hy, hm₁⟩
                · exact Or.inr ⟨hx, hz, hm₁.trans hm₂⟩ } }
    refine Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel (F := S) ?_ ?_ ?_
    · intro n
      refine ⟨MeasurableSet.of_discrete, fun x ↦ ?_⟩
      have hfin : (insert x (Set.Icc (-(n : ℤ)) n)).Finite :=
        (Set.finite_Icc (-(n : ℤ)) n).insert x
      refine hfin.subset fun y hy ↦ ?_
      rcases hy with rfl | ⟨_, hy, _⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨by omega, by omega⟩
    · intro n x y hxy
      exact hxy.elim Or.inl fun ⟨hx, hy, hm⟩ ↦ Or.inr ⟨by omega, by omega, hm⟩
    · intro x y
      refine ⟨fun hm ↦ ⟨max x.natAbs y.natAbs, Or.inr ⟨le_max_left _ _, le_max_right _ _, hm⟩⟩,
        fun ⟨_, h⟩ ↦ h.elim (fun h ↦ h ▸ rfl) fun h ↦ h.2.2⟩
  refine ⟨hP_hyp, hP_hyp.of_finiteIndex Setoid.isBorel_top (fun _ _ _ ↦ trivial) fun x ↦ ?_⟩
  have hsub : classesMeeting parityModTwoSetoid {y : ℤ | (⊤ : Setoid ℤ) x y} ⊆
      {{z : ℤ | parityModTwoSetoid 0 z}, {z : ℤ | parityModTwoSetoid 1 z}} := by
    rintro _ ⟨y, _, rfl⟩
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hy with h0 | h1
    · left; exact (equivClass_eq_iff parityModTwoSetoid.iseqv).mpr (by simp [h0])
    · right; exact (equivClass_eq_iff parityModTwoSetoid.iseqv).mpr (by simp [h1])
  exact ((Set.finite_singleton _).insert _).subset hsub

/-- Sharpness witness on `ℝ`: `(⊥ : Setoid ℝ)` is hyperfinite Borel and `⊥ ≤ ⊤`, yet
`(⊤ : Setoid ℝ)` is not hyperfinite Borel because its equivalence class is uncountable (infinite
index). -/
theorem not_isHyperfiniteBorel_top_real :
    (⊥ : Setoid ℝ).IsHyperfiniteBorel ∧ ¬ (⊤ : Setoid ℝ).IsHyperfiniteBorel := by
  refine ⟨Setoid.isFiniteBorel_bot.isHyperfiniteBorel, fun h ↦ ?_⟩
  have hcnt : (Set.univ : Set ℝ).Countable := by
    simpa [Setoid.top_def] using h.isCountableBorel.countable_equivClass (0 : ℝ)
  exact Cardinal.not_countable_real (Set.countable_coe_iff.mpr hcnt)

end Witnesses

end Descriptive

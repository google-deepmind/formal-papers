module

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.KinserInequality
public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.Truncation
public import PaperLib.Combinatorics.MatroidRelaxation.Basic
public import PaperLib.Combinatorics.Polymatroid.MatroidMinor

import PaperLib.Combinatorics.Matroid.Flat
import PaperLib.Combinatorics.Matroid.Rado
import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# The Non-Fano Matroid, Infinite-Field Transversal Realizations, and Kinser's Matroids

This module establishes the foundational representability tools and the infinite family of Kinser
matroids separating the linear rank-inequality classes `\mathcal{K}_r` from linear representability:

1. **Infinite-field subspace avoidance and the Non-Fano matroid ($F_7^-$)**: proves finite-union
   subspace avoidance on a submodule over any infinite field
   (`Matroid.exists_notMem_biUnion_proper_subspaces`) and constructs the Non-Fano matroid
   `Matroid.nonFanoMatroid` with exact field-characteristic characterization
   (`Matroid.nonFanoMatroid_isRepresentableOver_iff`: representable over `K` iff `(2 : K) ≠ 0`).
2. **Transversal and truncation representability over infinite fields**: proves via subspace
   avoidance and Hall's marriage theorem that every finite transversal matroid is representable over
   every infinite field (`Matroid.transversalMatroid_isRepresentableOver`), and deduces via
   `Matroid.freeExtend ／ {none}` that truncation preserves representability over infinite fields
   (`Matroid.IsRepresentableOver.truncation_sub_one`, `Matroid.IsRepresentableOver.truncation`).
3. **Kinser's matroids (`Kin(r)`, `Kin(r)^-`, and `Kin(r)_i^=`)**: defines the ground type
   `Matroid.kinserElem r`, block partition `Matroid.kinserPart r i`, cyclic transversal family
   `Matroid.kinserTransversalFamily r`, transversal matroid `Matroid.kinserTransversalMatroid r`,
   rank-`r` truncation `Matroid.kinserMatroid r`, single circuit–hyperplane relaxation
   `Matroid.kinserMatroidRelax r`, and double relaxation `Matroid.kinserMatroidDoubleRelax r i`.
4. **Exact rank formulas, non-representability, and infinite-field double relaxations**: proves
   exact rank formulas (`Matroid.kinserMatroid_rk_eq`, `Matroid.kinserMatroid_rank`), clone-set
   invariance (`Matroid.kinserPart_isCloneSet`), circuit–hyperplane pairs
   (`Matroid.kinserMatroid_isCircuitHyperplane_pair`), failure of the `r`-th Kinser inequality and
   total non-representability for `Kin(r)^-` (`Matroid.kinserMatroidRelax_not_isInKinserClass`),
   and linear representability of `Kin(r)` and `Kin(r)_i^=` over every infinite field.

## Main declarations

- **Avoidance & Non-Fano**: `Matroid.exists_notMem_biUnion_proper_subspaces`, `Matroid.nonFanoVec`,
  `Matroid.nonFanoMatroid`, `Matroid.nonFanoMatroid_ground`, `Matroid.nonFanoMatroid_rank`,
  `Matroid.nonFanoMatroid_isRepresentableOver_iff`.
- **Transversal & Truncation**: `Matroid.transversalMatroid_isRepresentableOver`,
  `Matroid.IsRepresentableOver.truncation_sub_one`, `Matroid.IsRepresentableOver.truncation`.
- **Kinser Matroids**: `Matroid.kinserElem`, `Matroid.kinserPart`, `Matroid.kinserCycle`,
  `Matroid.kinserCycleNext`, `Matroid.kinserTransversalFamily`, `Matroid.kinserTransversalMatroid`,
  `Matroid.kinserMatroid`, `Matroid.kinserMatroidRelax`, `Matroid.kinserMatroidDoubleRelax`.
- **Properties & Separation**: `Matroid.kinserMatroid_rk_eq`, `Matroid.kinserMatroid_rank`,
  `Matroid.kinserPart_isCloneSet`, `Matroid.kinserMatroid_isCircuitHyperplane_pair`,
  `Matroid.kinserMatroidRelax_isCircuitHyperplane_pair`,
  `Matroid.kinserMatroidRelax_not_isInKinserClass`,
  `Matroid.kinserMatroid_isRepresentableOver`,
  `Matroid.kinserMatroidDoubleRelax_isRepresentableOver`.

## References

* Amanda Cameron, *Kinser inequalities and related matroids*, arXiv:1401.0500 (2014) (source
  licensed under CC BY 3.0).
-/

public section

open Set Function Submodule Finset

namespace Matroid

/-! ### 1. Infinite-Field Subspace Avoidance and the Non-Fano Matroid ($F_7^-$) -/

section AvoidanceAndNonFano

/-- **Infinite-field subspace avoidance**: over an infinite field `K`, a submodule `S` of a
`K`-vector space `W` that is not contained in any member of a finite family of subspaces
`P : ι → Submodule K W` indexed by `s : Finset ι` contains a vector outside every `P i`
(`i ∈ s`). -/
theorem exists_notMem_biUnion_proper_subspaces {K W ι : Type*} [Field K] [Infinite K]
    [AddCommGroup W] [Module K W] (S : Submodule K W) (s : Finset ι)
    (P : ι → Submodule K W) (hP : ∀ i ∈ s, ¬ S ≤ P i) : ∃ v ∈ S, ∀ i ∈ s, v ∉ P i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, S.zero_mem, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a t hat ih =>
    obtain ⟨u, huS, hut⟩ := ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    by_cases hua : u ∈ P a
    · obtain ⟨w, hwS, hwa⟩ : ∃ w ∈ S, w ∉ P a := by
        by_contra h; push Not at h; exact hP a (Finset.mem_insert_self a t) fun x hx ↦ h x hx
      have hbad : ({(0 : K)} ∪ ⋃ i ∈ t, {c : K | u + c • w ∈ P i}).Finite :=
        (finite_singleton 0).union <| t.finite_toSet.biUnion fun i hi ↦ Set.Subsingleton.finite
          fun c₁ hc₁ c₂ hc₂ ↦ by_contra fun hne ↦ hut i hi <| by
            have hsub : (c₁ - c₂) • w ∈ P i := by simpa [sub_smul] using (P i).sub_mem hc₁ hc₂
            have hw_in : w ∈ P i := by
              simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using
                (P i).smul_mem (c₁ - c₂)⁻¹ hsub
            simpa using (P i).sub_mem hc₁ ((P i).smul_mem c₁ hw_in)
      obtain ⟨c, _, hc⟩ := Set.infinite_univ.exists_notMem_finite hbad
      simp only [Set.mem_union, mem_singleton_iff, mem_iUnion, mem_ofPred_eq,
        not_or, not_exists] at hc
      refine ⟨u + c • w, S.add_mem huS (S.smul_mem c hwS), fun i hi ↦ (Finset.mem_insert.mp hi).elim
        (fun hia hmem ↦ hwa ?_) (hc.2 i)⟩
      have hcw : c • w ∈ P a := add_sub_cancel_left u (c • w) ▸ (P a).sub_mem (hia ▸ hmem) hua
      simpa [smul_smul, inv_mul_cancel₀ hc.1] using (P a).smul_mem c⁻¹ hcw
    · exact ⟨u, huS, fun i hi ↦ (Finset.mem_insert.mp hi).elim (· ▸ hua) (hut i)⟩

/-- Integer matrix of the Non-Fano matroid $F_7^-$ on `Fin 7` in `ℤ^3`. -/
private def nonFanoIntVec : Fin 7 → Fin 3 → ℤ
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 1 | 5, 0 => 1 | 5, 1 => 0 | 5, 2 => 1
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1

/-- The 7 vectors in `Fin 3 → ZMod 3` representing the Non-Fano matroid $F_7^-$. -/
def nonFanoVec : Fin 7 → Fin 3 → ZMod 3
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 1 | 5, 0 => 1 | 5, 1 => 0 | 5, 2 => 1
  | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1

/-- Definitional evaluation of `Matroid.nonFanoVec`. -/
theorem nonFanoVec_def : nonFanoVec = fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0
      | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 1 | 5, 0 => 1 | 5, 1 => 0 | 5, 2 => 1
      | 6, 0 => 1 | 6, 1 => 1 | 6, 2 => 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nonFanoVec]

/-- The 7-element Non-Fano matroid $F_7^-$ on `Fin 7`, realized over `ZMod 3`. -/
noncomputable def nonFanoMatroid : Matroid (Fin 7) := vectorMatroid (ZMod 3) nonFanoVec Set.univ

/-- Definitional expansion of `Matroid.nonFanoMatroid`. -/
theorem nonFanoMatroid_def :
    nonFanoMatroid = vectorMatroid (ZMod 3) nonFanoVec Set.univ := by rw [nonFanoMatroid]

/-- The ground set of `nonFanoMatroid` is `Set.univ`. -/
@[simp, grind =] theorem nonFanoMatroid_ground : nonFanoMatroid.E = Set.univ := by
  rw [nonFanoMatroid_def, vectorMatroid_ground]

/-- `nonFanoMatroid` is finite. -/
instance instFiniteNonFanoMatroid : nonFanoMatroid.Finite := ⟨Set.finite_univ⟩

private lemma nonFanoVec_eq_intCast : nonFanoVec = fun i j ↦ (nonFanoIntVec i j : ZMod 3) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma nonFanoIntVec_pair_minor : ∀ a b : Fin 7, a ≠ b → ∃ j₁ j₂ : Fin 3,
    let d := nonFanoIntVec a j₁ * nonFanoIntVec b j₂ - nonFanoIntVec a j₂ * nonFanoIntVec b j₁
    d = 1 ∨ d = -1 := by decide

private lemma nonFanoIntVec_triple_det_mem : ∀ a b c : Fin 7,
    let d := (Matrix.of ![nonFanoIntVec a, nonFanoIntVec b, nonFanoIntVec c]).det
    d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by decide

private def fin3EquivTriple {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ≃ ({a, b, c} : Set (Fin 7)) where
  toFun := fun | 0 => ⟨a, by simp⟩ | 1 => ⟨b, by simp⟩ | 2 => ⟨c, by simp⟩
  invFun := fun ⟨x, _⟩ ↦ if x = a then 0 else if x = b then 1 else 2
  left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
  right_inv := fun ⟨_, hx⟩ ↦ by
    rcases hx with rfl | rfl | rfl <;> simp [hab.symm, hac.symm, hbc.symm]

private lemma nonFanoInt_triple_linearIndepOn_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b c : Fin 7} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndepOn F (fun i j ↦ (nonFanoIntVec i j : F)) {a, b, c} ↔
      (Matrix.of ![nonFanoIntVec a, nonFanoIntVec b, nonFanoIntVec c]).det ≠ 0 := by
  let u : Fin 7 → Fin 3 → F := fun i j ↦ (nonFanoIntVec i j : F)
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of ![u a, u b, u c]
  have hcast : M.det = ((Matrix.of ![nonFanoIntVec a, nonFanoIntVec b, nonFanoIntVec c]).det
      : F) := by simp [M, u, Matrix.det_fin_three]
  let e := fin3EquivTriple hab hac hbc
  have hcomp : (fun r : Fin 3 ↦ M r) = (fun x : ({a, b, c} : Set (Fin 7)) ↦ u x.val) ∘ e :=
    funext fun r ↦ by fin_cases r <;> rfl
  refine ⟨fun hli hdet ↦ ?_, fun hdet ↦ (linearIndependent_equiv e).mp (hcomp ▸
    Matrix.linearIndependent_rows_of_det_ne_zero (by
      rw [hcast]; rcases nonFanoIntVec_triple_det_mem a b c with h0 | h1 | h1 | h2d | h2d
      exacts [(hdet h0).elim, by simp [h1], by simp [h1], by simpa [h2d] using h2,
        by simpa [h2d] using neg_ne_zero.mpr h2]))⟩
  obtain ⟨w, hw0, hwM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (by rw [hcast, hdet]; simp)
  exact hw0 (funext ((Fintype.linearIndependent_iff.mp (hcomp ▸ hli.comp e e.injective)) w
    (by ext j; simpa [Matrix.vecMul, dotProduct] using congr_fun hwM j)))

private lemma nonFanoInt_linearIndepOn_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (I : Set (Fin 7)) : LinearIndepOn F (fun i j ↦ (nonFanoIntVec i j : F)) I ↔ I.ncard ≤ 2 ∨
      ∃ a b c : Fin 7, I = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (Matrix.of ![nonFanoIntVec a, nonFanoIntVec b, nonFanoIntVec c]).det ≠ 0 := by
  classical
  let u : Fin 7 → Fin 3 → F := fun i j ↦ (nonFanoIntVec i j : F)
  have hsing : ∀ x : Fin 7, LinearIndepOn F u {x} := fun x ↦ by
    obtain ⟨j, hj⟩ := (by decide : ∀ y : Fin 7, ∃ j : Fin 3, nonFanoIntVec y j = 1) x
    exact LinearIndepOn.singleton fun h0 ↦
      (one_ne_zero : (1 : F) ≠ 0) (by simpa [u, hj] using congr_fun h0 j)
  constructor
  · intro hli; by_cases hle : I.ncard ≤ 2; · exact Or.inl hle
    have hle3 : I.ncard ≤ 3 := by
      let _ : Fintype I := (Set.toFinite I).fintype; have hcard := hli.fintype_card_le_finrank
      rwa [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hcard
    obtain ⟨a, haI⟩ := Set.nonempty_of_ncard_ne_zero (by omega : I.ncard ≠ 0)
    obtain ⟨b, c, hbc, hS⟩ := ncard_eq_two.mp
      (by rw [Set.ncard_sdiff_singleton_of_mem haI, show I.ncard = 3 by omega])
    have hIeq : I = {a, b, c} := by rw [← hS, Set.insert_sdiff_singleton, Set.insert_eq_of_mem haI]
    have hab : a ≠ b := fun h ↦ (hS ▸ Set.mem_insert b {c} : b ∈ I \ {a}).2 h.symm
    have hac : a ≠ c := fun h ↦ (hS ▸ Set.mem_insert_of_mem b rfl : c ∈ I \ {a}).2 h.symm
    exact Or.inr ⟨a, b, c, hIeq, hab, hac, hbc,
      (nonFanoInt_triple_linearIndepOn_iff h2 hab hac hbc).mp (hIeq ▸ hli)⟩
  · rintro (hle | ⟨a, b, c, rfl, hab, hac, hbc, hdet⟩)
    · rcases le_or_gt I.ncard 1 with h1 | h2c
      · exact I.eq_empty_or_nonempty.elim (· ▸ linearIndepOn_empty F u) fun ⟨a, ha⟩ ↦
          Set.Subsingleton.eq_singleton_of_mem
            ((Set.ncard_le_one (Set.toFinite I)).mp h1) ha ▸ hsing a
      · obtain ⟨a, b, hab, rfl⟩ := ncard_eq_two.mp (by omega : I.ncard = 2)
        obtain ⟨j₁, j₂, hd⟩ := nonFanoIntVec_pair_minor a b hab
        rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hab)]; refine ⟨hsing b, fun hmem ↦ ?_⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Set.image_singleton ▸ hmem)
        have hzero : ((nonFanoIntVec a j₁ * nonFanoIntVec b j₂ -
            nonFanoIntVec a j₂ * nonFanoIntVec b j₁ : ℤ) : F) = 0 := by
          have hc1 := congr_fun hc j₁; have hc2 := congr_fun hc j₂
          simp only [Pi.smul_apply, smul_eq_mul] at hc1 hc2; push_cast
          linear_combination -(nonFanoIntVec b j₂ : F) * hc1 + (nonFanoIntVec b j₁ : F) * hc2
        rcases hd with hd1 | hd1 <;> rw [hd1] at hzero <;> simp at hzero
    · exact (nonFanoInt_triple_linearIndepOn_iff h2 hab hac hbc).mpr hdet

private lemma nonFanoMatroid_indep_iff (I : Set (Fin 7)) :
    nonFanoMatroid.Indep I ↔ I.ncard ≤ 2 ∨
      ∃ a b c : Fin 7, I = {a, b, c} ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (Matrix.of ![nonFanoIntVec a, nonFanoIntVec b, nonFanoIntVec c]).det ≠ 0 := by
  rw [nonFanoMatroid_def, vectorMatroid_indep_iff_linearIndepOn, and_iff_right (subset_univ _),
    nonFanoVec_eq_intCast]; exact nonFanoInt_linearIndepOn_iff (by decide : (2 : ZMod 3) ≠ 0) I

/-- The rank of `nonFanoMatroid` is `3`. -/
theorem nonFanoMatroid_rank : nonFanoMatroid.rank = 3 := by
  have hle : nonFanoMatroid.rank ≤ 3 := by
    rw [nonFanoMatroid_def, vectorMatroid_rank_eq_finrank]
    exact (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun _)
  have h012 : nonFanoMatroid.Indep {0, 1, 2} := (nonFanoMatroid_indep_iff _).mpr <|
    Or.inr ⟨0, 1, 2, rfl, by decide, by decide, by decide, by decide⟩
  have := (by rw [ncard_insert_of_notMem (by decide), ncard_pair (by decide)] :
    ({0, 1, 2} : Set (Fin 7)).ncard = 3).symm.trans_le
    (h012.rk_eq_ncard.symm.trans_le (nonFanoMatroid.rk_le_rank _)); omega

private lemma linearIndepOn_triple_unique {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {v : Fin 7 → V} (hli : LinearIndepOn K v {0, 1, 2}) {c₀ c₁ c₂ d₀ d₁ d₂ : K}
    (heq : c₀ • v 0 + c₁ • v 1 + c₂ • v 2 = d₀ • v 0 + d₁ • v 1 + d₂ • v 2) :
    c₀ = d₀ ∧ c₁ = d₁ ∧ c₂ = d₂ := by
  let g : Fin 7 → K := fun i ↦ if i = 0 then c₀ - d₀ else if i = 1 then c₁ - d₁ else c₂ - d₂
  have hg := (linearIndepOn_iff'.mp hli) {0, 1, 2} g (by simp) <| by
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simpa [g, add_assoc] using (by simp only [sub_smul]; rw [← sub_eq_zero.mpr heq]; abel :
      (c₀ - d₀) • v 0 + (c₁ - d₁) • v 1 + (c₂ - d₂) • v 2 = 0)
  exact ⟨sub_eq_zero.mp (by simpa [g] using hg 0 (by simp)), sub_eq_zero.mp
    (by simpa [g] using hg 1 (by simp)), sub_eq_zero.mp (by simpa [g] using hg 2 (by simp))⟩

/-- **Characteristic characterization of the Non-Fano matroid**: `nonFanoMatroid` ($F_7^-$) is
representable over a field `K` if and only if `char K ≠ 2` (equivalently `(2 : K) ≠ 0`). -/
theorem nonFanoMatroid_isRepresentableOver_iff {K : Type*} [Field K] :
    nonFanoMatroid.IsRepresentableOver K ↔ (2 : K) ≠ 0 := by
  refine ⟨fun hrep ↦ by_contra fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨V, _, _, v, hMv⟩ := (isRepresentableOver_iff_exists_module K).mp hrep
    have hind_iff : ∀ I : Set (Fin 7), nonFanoMatroid.Indep I ↔ LinearIndepOn K v I := fun I ↦ by
      rw [hMv, vectorMatroid_indep_iff_linearIndepOn, nonFanoMatroid_ground,
        and_iff_right (subset_univ _)]
    have hpair : ∀ a b : Fin 7, a ≠ b → LinearIndepOn K v {a, b} := fun a b hab ↦
      (hind_iff _).mp ((nonFanoMatroid_indep_iff _).mpr <| Or.inl <| by rw [ncard_pair hab])
    have hdep : ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
        (∀ j, nonFanoIntVec a j + nonFanoIntVec b j = nonFanoIntVec c j) →
        ∃ α β : K, v c = α • v a + β • v b := fun a b c hab hac hbc hadd ↦ by
      have hmem : v c ∈ Submodule.span K (v '' {a, b}) := by_contra fun hnm ↦ by
        have h3 := (hind_iff (insert c {a, b})).mpr
          ((linearIndepOn_insert (by simp [hac.symm, hbc.symm])).mpr ⟨hpair a b hab, hnm⟩)
        rw [nonFanoMatroid_def, vectorMatroid_indep_iff_linearIndepOn,
          linearIndepOn_insert (by simp [hac.symm, hbc.symm])] at h3
        exact h3.2.2 (Set.image_pair nonFanoVec a b ▸ Submodule.mem_span_pair.mpr ⟨1, 1, by
          ext j; simp [nonFanoVec_eq_intCast, ← Int.cast_add, hadd j]⟩)
      obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp (Set.image_pair v a b ▸ hmem)
      exact ⟨α, β, h.symm⟩
    have h012 : LinearIndepOn K v {0, 1, 2} := (hind_iff _).mp ((nonFanoMatroid_indep_iff _).mpr <|
      Or.inr ⟨0, 1, 2, rfl, by decide, by decide, by decide, by decide⟩)
    have h345 : LinearIndepOn K v {3, 4, 5} := (hind_iff _).mp ((nonFanoMatroid_indep_iff _).mpr <|
      Or.inr ⟨3, 4, 5, rfl, by decide, by decide, by decide, by decide⟩)
    obtain ⟨a₁, b₁, hv3⟩ := hdep 0 1 3 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨a₂, b₂, hv4⟩ := hdep 1 2 4 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨a₃, b₃, hv5⟩ := hdep 0 2 5 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c₀, d₀, hv60⟩ := hdep 0 4 6 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c₁, d₁, hv61⟩ := hdep 1 5 6 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨c₂, d₂, hv62⟩ := hdep 2 3 6 (by decide) (by decide) (by decide) (by decide)
    have h6a : c₀ • v 0 + (d₀ * a₂) • v 1 + (d₀ * b₂) • v 2 = v 6 := by
      rw [hv60, hv4, smul_add, smul_smul, smul_smul]; abel
    have h6b : (d₁ * a₃) • v 0 + c₁ • v 1 + (d₁ * b₃) • v 2 = v 6 := by
      rw [hv61, hv5, smul_add, smul_smul, smul_smul]; abel
    have h6c : (d₂ * a₁) • v 0 + (d₂ * b₁) • v 1 + c₂ • v 2 = v 6 := by
      rw [hv62, hv3, smul_add, smul_smul, smul_smul]; abel
    obtain ⟨hc₀1, hc₁1, hc₂1⟩ := linearIndepOn_triple_unique h012 (h6a.trans h6b.symm)
    obtain ⟨hc₀2, hc₁2, hc₂2⟩ := linearIndepOn_triple_unique h012 (h6b.trans h6c.symm)
    have hsum345 : d₂ • v 3 + d₀ • v 4 + d₁ • v 5 = 0 := by
      rw [show d₂ • v 3 + d₀ • v 4 + d₁ • v 5 = (d₂ * a₁ + d₁ * a₃) • v 0 +
          (d₂ * b₁ + d₀ * a₂) • v 1 + (d₀ * b₂ + d₁ * b₃) • v 2 by
          rw [hv3, hv4, hv5]; simp only [smul_add, smul_smul, add_smul]; abel,
        ← hc₀2, ← hc₀1, hc₁1, ← hc₁2, hc₂1, hc₂2]; simp [← two_mul, not_not.mp h2]
    have hd2 : d₂ = 0 := by
      let g : Fin 7 → K := fun i ↦ if i = 3 then d₂ else if i = 4 then d₀ else d₁
      simpa [g] using (linearIndepOn_iff'.mp h345) {3, 4, 5} g (by simp) (by
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
        simpa [g, add_assoc] using hsum345) 3 (by simp)
    have h26 := ((linearIndepOn_insert (by decide : (6 : Fin 7) ∉ ({2} : Set (Fin 7)))).mp
      (Set.pair_comm (2 : Fin 7) 6 ▸ hpair 2 6 (by decide))).2
    exact h26 (Set.image_singleton (f := v) ▸ (by rw [hv62, hd2, zero_smul, add_zero] :
      v 6 = c₂ • v 2) ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  · refine IsRepresentableOver.of_vectorMatroid (v := fun i j ↦ (nonFanoIntVec i j : K))
      (ext_indep rfl fun I _ ↦ ?_)
    rw [nonFanoMatroid_indep_iff, vectorMatroid_indep_iff_linearIndepOn, nonFanoMatroid_ground,
      and_iff_right (Set.subset_univ _)]; exact (nonFanoInt_linearIndepOn_iff h2 I).symm

end AvoidanceAndNonFano

/-! ### 2. Infinite-Field Representability of Transversal Matroids and Truncations -/

section TransversalAndTruncation

private lemma linearIndepOn_inl_of_sum {K α ι V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {v : α → V} {e : ι → V} {I : Set α}
    (h : LinearIndepOn K (Sum.elim v e) (Sum.inl '' I)) : LinearIndepOn K v I := by
  classical
  rw [linearIndepOn_iff'] at h ⊢; intro t g ht hsum a ha
  exact h (t.image Sum.inl) (Sum.elim g fun _ ↦ 0) (by rw [Finset.coe_image]; exact image_mono ht)
    (by rw [Finset.sum_image (fun _ _ _ _ heq ↦ Sum.inl.inj heq)]; simpa using hsum)
    (Sum.inl a) (Finset.mem_image_of_mem _ ha)

private lemma transversal_inductive_vec {K α ι : Type*} [Field K] [Infinite K] [Finite ι]
    [DecidableEq ι] (A : ι → Set α) (T : Finset α) : ∃ v : α → (ι → K),
      (∀ x ∈ T, v x ∈ Submodule.span K ((fun i ↦ Pi.single i (1 : K)) '' {i | x ∈ A i})) ∧
      ∀ (Q : Finset α), Q ⊆ T → ∀ (σ : Q → ι), Injective σ → (∀ q : Q, q.val ∈ A (σ q)) →
        ∀ (J : Finset ι), (∀ q : Q, σ q ∉ J) →
          LinearIndepOn K (Sum.elim v (fun i ↦ Pi.single i (1 : K)))
            (Sum.inl '' (Q : Set α) ∪ Sum.inr '' (J : Set ι)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι; let e : ι → (ι → K) := fun i ↦ Pi.single i (1 : K)
  let W : α → Submodule K (ι → K) := fun x ↦ Submodule.span K (e '' {i | x ∈ A i})
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun Q hQ _ _ _ J _ ↦ ?_⟩
    obtain rfl := Finset.subset_empty.mp hQ
    simp only [Finset.coe_empty, Set.image_empty, Set.empty_union, linearIndepOn_iff']
    intro t g ht hsum x hx; obtain ⟨i, _, rfl⟩ := ht hx; have hco := congr_fun hsum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hco
    rw [Finset.sum_eq_single (Sum.inr i) (fun y hy hne ↦ by
        obtain ⟨j, _, rfl⟩ := ht hy
        simp [Pi.single_eq_of_ne (fun h : i = j ↦ hne (congrArg Sum.inr h.symm))])
      (fun h ↦ (h hx).elim)] at hco; simpa [e] using hco
  | @insert s T hsT ih =>
    obtain ⟨v, hvW, hv_li⟩ := ih
    let P : Finset α × Finset ι → Submodule K (ι → K) := fun p ↦ Submodule.span K
      ((Sum.elim v e) '' (Sum.inl '' (p.1 : Set α) ∪ Sum.inr '' (p.2 : Set ι)))
    obtain ⟨w, hwW, hw_not⟩ := exists_notMem_biUnion_proper_subspaces (W s)
      ((T.powerset ×ˢ Finset.univ).filter fun p ↦ ¬ W s ≤ P p) P
      fun _ hp ↦ (Finset.mem_filter.mp hp).2
    let v' : α → (ι → K) := fun x ↦ if x = s then w else v x
    have hv'_eq : ∀ x ∈ T, v' x = v x := fun x hx ↦ by
      dsimp [v']; split_ifs with h <;> [exact (hsT (h ▸ hx)).elim; rfl]
    have hEq : ∀ {R : Finset α} {K' : Finset ι}, R ⊆ T → EqOn (Sum.elim v' e) (Sum.elim v e)
        (Sum.inl '' (R : Set α) ∪ Sum.inr '' (K' : Set ι)) := by
      rintro R K' hRT _ (⟨q, hq, rfl⟩ | ⟨i, _, rfl⟩); exacts [hv'_eq q (hRT hq), rfl]
    refine ⟨v', fun x hx ↦ (Finset.mem_insert.mp hx).elim (fun h ↦ by simpa [v', h] using hwW)
      fun hxT ↦ by simpa [v', hv'_eq x hxT] using hvW x hxT, fun Q hQ σ hσ hσA J hJ ↦ ?_⟩
    by_cases hsQ : s ∈ Q
    · let Q₀ := Q.erase s; let i₀ := σ ⟨s, hsQ⟩
      have hQ₀T : Q₀ ⊆ T := fun x hx ↦ (Finset.mem_insert.mp
        (hQ (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
      have hli₀ := hv_li Q₀ hQ₀T (fun q ↦ σ ⟨q.val, (Finset.mem_erase.mp q.property).2⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hσ h)))
        (fun q ↦ hσA ⟨q.val, (Finset.mem_erase.mp q.property).2⟩) (insert i₀ J) fun q hmem ↦
          (Finset.mem_insert.mp hmem).elim (fun heq ↦ (Finset.mem_erase.mp q.property).1
            (Subtype.mk.inj (hσ heq))) (hJ ⟨q.val, (Finset.mem_erase.mp q.property).2⟩)
      rw [Finset.coe_insert, Set.image_insert_eq, Set.union_insert,
        linearIndepOn_insert (by simpa [i₀] using hJ ⟨s, hsQ⟩)] at hli₀
      have hw_not_mem := hw_not (Q₀, J) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hQ₀T, Finset.mem_univ _⟩,
        fun hle ↦ hli₀.2 (hle (Submodule.subset_span ⟨i₀, hσA ⟨s, hsQ⟩, rfl⟩))⟩)
      have hQins : (Q : Set α) = insert s (Q₀ : Set α) := by
        rw [← Finset.coe_insert, Finset.insert_erase hsQ]
      rw [hQins, Set.image_insert_eq, Set.insert_union, linearIndepOn_insert (by simp [Q₀])]
      refine ⟨(linearIndepOn_congr (hEq hQ₀T)).mpr hli₀.1, ?_⟩
      rw [(hEq hQ₀T).image_eq]; simpa [v', P] using hw_not_mem
    · have hQT : Q ⊆ T := fun x hx ↦
        (Finset.mem_insert.mp (hQ hx)).resolve_left fun h ↦ hsQ (h ▸ hx)
      exact (linearIndepOn_congr (hEq hQT)).mpr (hv_li Q hQT σ hσ hσA J hJ)

/-- **Infinite-field representability of finite transversal matroids**: every transversal matroid
`Matroid.transversalMatroid S A` on a finite ground set `S` (over a finite index type `ι`) is
linearly representable over every infinite field `K`. -/
theorem transversalMatroid_isRepresentableOver {K α ι : Type*} [Field K] [Infinite K] [Finite ι]
    {S : Set α} (hS : S.Finite) (A : ι → Set α) :
    (Matroid.transversalMatroid S A).IsRepresentableOver K := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι; let e : ι → (ι → K) := fun i ↦ Pi.single i (1 : K)
  obtain ⟨v, hvW, hv_li⟩ := transversal_inductive_vec (K := K) A hS.toFinset
  refine IsRepresentableOver.of_vectorMatroid (v := v) (ext_indep rfl fun I hIE ↦ ?_)
  rw [transversalMatroid_ground] at hIE
  rw [transversalMatroid_indep_iff, vectorMatroid_indep_iff_linearIndepOn,
    transversalMatroid_ground, and_iff_right hIE, and_iff_right hIE]
  have hIfin : I.Finite := hS.subset hIE; let If : Finset α := hIfin.toFinset
  have hIf_sub : If ⊆ hS.toFinset := Finset.coe_subset.mp (by simpa [If] using hIE)
  constructor
  · rintro ⟨σ, hσ, hσA⟩
    have hli := hv_li If hIf_sub (fun q ↦ σ ⟨q.val, hIfin.mem_toFinset.mp q.property⟩)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hσ h)))
      (fun q ↦ hσA ⟨q.val, hIfin.mem_toFinset.mp q.property⟩) ∅ (fun _ h ↦ Finset.notMem_empty _ h)
    rw [Finset.coe_empty, Set.image_empty, Set.union_empty, hIfin.coe_toFinset] at hli
    exact linearIndepOn_inl_of_sum hli
  · intro hli; let B : If → Finset ι := fun x ↦ Finset.univ.filter fun i ↦ x.val ∈ A i
    have hhall : ∀ J : Finset If, J.card ≤ (J.biUnion B).card := fun J ↦ by
      have hli' : LinearIndependent K (fun x : J ↦ v x.val.val) :=
        (hli.mono (show (↑) '' (J : Set If) ⊆ I from fun _ ⟨x, _, h⟩ ↦
          h ▸ hIfin.mem_toFinset.mp x.property)).comp
              (fun x : J ↦ ⟨x.val.val, x.val, x.property, rfl⟩)
          (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
      have hspan : Submodule.span K (v '' ((↑) '' (J : Set If))) ≤
          Submodule.span K ((Finset.image e (J.biUnion B) : Finset (ι → K)) : Set (ι → K)) := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨_, ⟨x, hxJ, rfl⟩, rfl⟩
        refine Submodule.span_le.mpr ?_ (hvW x.val (hIf_sub x.property)); rintro _ ⟨i, hi, rfl⟩
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_biUnion.mpr ⟨x, hxJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)))
      have hle1 : J.card = Module.finrank K ↥(Submodule.span K (v '' ((↑) '' (J : Set If)))) := by
        rw [show v '' ((↑) '' (J : Set If)) = Set.range (fun x : J ↦ v x.val.val) by ext y; simp,
          finrank_span_eq_card hli', Fintype.card_coe]
      exact hle1.trans_le ((Submodule.finrank_mono hspan).trans
        ((finrank_span_finset_le_card _).trans Finset.card_image_le))
    obtain ⟨f, hf_inj, hf_mem⟩ := (exists_injective_mem_iff_of_rado B).mpr hhall
    exact ⟨fun x ↦ f ⟨x.val, hIfin.mem_toFinset.mpr x.property⟩,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hf_inj h)),
      fun x ↦ (Finset.mem_filter.mp (hf_mem ⟨x.val, hIfin.mem_toFinset.mpr x.property⟩)).2⟩

/-- Over any infinite field `K`, truncating a finite `K`-representable matroid `M` by one rank
(`M.truncation (M.rank - 1)`) preserves `K`-representability via `M.freeExtend ／ {none}`. -/
theorem IsRepresentableOver.truncation_sub_one {K α : Type*} [Field K] [Infinite K]
    {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) :
    (M.truncation (M.rank - 1)).IsRepresentableOver K := by
  by_cases hr : M.rank = 0; · rw [hr, Nat.zero_sub, truncation_eq_self M (by omega)]; exact hM
  have hnone : M.freeExtend.IsNonloop none := by
    rw [← indep_singleton, freeExtend_indep_iff]
    refine ⟨Set.singleton_subset_iff.mpr (Set.mem_insert _ _), ?_, ?_⟩
    · rw [show (Option.some ⁻¹' ({none} : Set (Option α))) = ∅ by ext; simp]; exact M.empty_indep
    · rw [Set.encard_singleton, ← M.cast_rank_eq]; exact_mod_cast Nat.pos_of_ne_zero hr
  let E₂ := (M.freeExtend ／ ({none} : Set (Option α))).E
  have hE₂ : ∀ y : Option α, y ∈ E₂ ↔ ∃ a ∈ M.E, y = some a := fun y ↦ by
    rcases y with rfl | a <;> simp [E₂, eq_comm]
  let f : (M.truncation (M.rank - 1)).E ≃ E₂ :=
    { toFun := fun x ↦ ⟨some x.val, (hE₂ (some x.val)).mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨(hE₂ y.val).mp y.property |>.choose,
          (hE₂ y.val).mp y.property |>.choose_spec.1⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| Option.some.inj
        ((hE₂ (some x)).mp ((hE₂ (some x)).mpr ⟨x, hx, rfl⟩)).choose_spec.2.symm
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext ((hE₂ y).mp hy).choose_spec.2.symm }
  refine (Iso.ofForallIndep f fun I ↦ ?_).isRepresentableOver_iff.mpr (hM.freeExtend.contract _)
  let J : Set α := (↑) '' I
  have hJE : J ⊆ M.E := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.property; have hJfin : J.Finite :=
      M.set_finite J hJE
  have himg : ((↑) '' (f '' I) : Set (Option α)) = Option.some '' J := by
    ext (_ | a)
    · exact ⟨fun ⟨_, ⟨x, _, rfl⟩, h⟩ ↦ (by cases h), fun ⟨_, _, h⟩ ↦ (by cases h)⟩
    · exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x.val, ⟨x, hx, rfl⟩, h⟩,
        fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, h⟩⟩
  rw [himg, hnone.contractElem_indep_iff, freeExtend_indep_iff, truncation_indep_iff]
  have hnot : none ∉ Option.some '' J := by simp
  have hcard_eq : (insert none (Option.some '' J)).encard = ((J.ncard + 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_insert_of_notMem hnot, (Option.some_injective α).encard_image,
      ← hJfin.cast_ncard_eq]; rfl
  have hpre : Option.some ⁻¹' insert none (Option.some '' J) = J := by ext a; simp
  rw [show ((↑) '' I : Set α) = J from rfl, hpre, hcard_eq, ← hJfin.cast_ncard_eq,
    ← M.cast_rank_eq, Nat.cast_le, Nat.cast_le]
  exact ⟨fun ⟨h, hl⟩ ↦ ⟨hnot, Set.insert_subset_insert (Set.image_mono hJE), h, by omega⟩,
    fun ⟨_, _, h, hl⟩ ↦ ⟨h, by omega⟩⟩

/-- Over any infinite field `K`, every rank-`s` truncation `M.truncation s` of a finite
`K`-representable matroid `M` is `K`-representable. -/
theorem IsRepresentableOver.truncation {K α : Type*} [Field K] [Infinite K]
    {M : Matroid α} [M.Finite] (hM : M.IsRepresentableOver K) (s : ℕ) :
    (M.truncation s).IsRepresentableOver K := by
  suffices hgen : ∀ k : ℕ, ∀ (N : Matroid α) [N.Finite], N.IsRepresentableOver K →
      N.rank - s ≤ k → (N.truncation s).IsRepresentableOver K from hgen (M.rank - s) M hM le_rfl
  intro k; induction k with
  | zero => intro N _ hN hle; rw [truncation_eq_self N (by omega)]; exact hN
  | succ k ih =>
    intro N _ hN hle; by_cases hNs : N.rank ≤ s; · rw [truncation_eq_self N hNs]; exact hN
    rw [show N.truncation s = (N.truncation (N.rank - 1)).truncation s by
      rw [truncation_truncation, min_eq_right (by omega)]]; exact ih _ hN.truncation_sub_one
      (by rw [truncation_rank_eq, min_eq_right (Nat.sub_le _ _)]; omega)

end TransversalAndTruncation

/-! ### 3. Kinser's Matroids (`Kin(r)`, `Kin(r)^-`, and `Kin(r)_i^=`) -/

section KinserDefinitions

/-- Ground-set elements of Kinser's rank-`r` matroids: block `1` (representing $V_2$) has size
`2`, and each cyclic block `i ≠ 1` (representing $V_1, V_3, \dots, V_r$) has size `r - 2`. -/
@[expose] def kinserElem (r : ℕ) : Type := Σ i : Fin r, Fin (if i.val = 1 then 2 else r - 2)

/-- Decidable equality on `Matroid.kinserElem r`. -/
instance instDecidableEqKinserElem (r : ℕ) : DecidableEq (kinserElem r) :=
  inferInstanceAs (DecidableEq (Σ i : Fin r, Fin (if i.val = 1 then 2 else r - 2)))

/-- `Matroid.kinserElem r` is a finite type. -/
instance instFintypeKinserElem (r : ℕ) : Fintype (kinserElem r) :=
  inferInstanceAs (Fintype (Σ i : Fin r, Fin (if i.val = 1 then 2 else r - 2)))

/-- The `i`-th block `kinserPart r i` of `kinserElem r`. -/
def kinserPart (r : ℕ) (i : Fin r) : Set (kinserElem r) := {x | x.1 = i}

/-- Definitional expansion of `Matroid.kinserPart`. -/
theorem kinserPart_def (r : ℕ) (i : Fin r) : kinserPart r i = {x | x.1 = i} := by rw [kinserPart]

/-- The cyclic block index set `{i : Fin r | i.1 ≠ 1}` of `kinserElem r`. -/
def kinserCycle (r : ℕ) : Set (Fin r) := {i | i.val ≠ 1}

/-- Definitional expansion of `Matroid.kinserCycle`. -/
theorem kinserCycle_def (r : ℕ) : kinserCycle r = {i | i.val ≠ 1} := by rw [kinserCycle]

/-- Cyclic successor on `kinserCycle r` (`0 ↦ 2 ↦ 3 ↦ ... ↦ r - 1 ↦ 0` for `4 ≤ r`). -/
def kinserCycleNext (r : ℕ) (i : Fin r) : Fin r :=
  if _ : 4 ≤ r then if i.val = 0 then ⟨2, by omega⟩ else if i.val = 1 then i
  else if h : i.val + 1 < r then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩ else i

/-- Definitional expansion of `Matroid.kinserCycleNext`. -/
theorem kinserCycleNext_def (r : ℕ) (i : Fin r) :
    kinserCycleNext r i =
      if _ : 4 ≤ r then if i.val = 0 then ⟨2, by omega⟩ else if i.val = 1 then i
      else if h : i.val + 1 < r then ⟨i.val + 1, h⟩ else ⟨0, by omega⟩ else i := by
  rw [kinserCycleNext]

/-- Defining presentation family on `Option (Fin r)` for `Matroid.kinserTransversalMatroid r`. -/
def kinserTransversalFamily (r : ℕ) : Option (Fin r) → Set (kinserElem r)
  | none => Set.univ
  | some i => if i.val = 1 then kinserPart r i
      else {x | x.1 ∈ kinserCycle r ∧ x.1 ≠ i ∧ kinserCycleNext r x.1 ≠ i}

/-- Definitional expansion of `Matroid.kinserTransversalFamily`. -/
theorem kinserTransversalFamily_def (r : ℕ) (ι : Option (Fin r)) :
    kinserTransversalFamily r ι = match ι with
      | none => Set.univ
      | some i => if i.val = 1 then kinserPart r i
          else {x | x.1 ∈ kinserCycle r ∧ x.1 ≠ i ∧ kinserCycleNext r x.1 ≠ i} := by
  cases ι <;> rw [kinserTransversalFamily]

/-- Un-truncated transversal matroid underlying `Matroid.kinserMatroid r`. -/
noncomputable def kinserTransversalMatroid (r : ℕ) : Matroid (kinserElem r) :=
  Matroid.transversalMatroid Set.univ (kinserTransversalFamily r)

/-- Definitional expansion of `Matroid.kinserTransversalMatroid`. -/
theorem kinserTransversalMatroid_def (r : ℕ) :
    kinserTransversalMatroid r =
      Matroid.transversalMatroid Set.univ (kinserTransversalFamily r) := by
  rw [kinserTransversalMatroid]

/-- Ground set of `kinserTransversalMatroid r`. -/
@[simp, grind =] theorem kinserTransversalMatroid_ground (r : ℕ) :
    (kinserTransversalMatroid r).E = Set.univ := by
  rw [kinserTransversalMatroid, transversalMatroid_ground]

/-- `kinserTransversalMatroid r` is finite. -/
instance instFiniteKinserTransversalMatroid (r : ℕ) : (kinserTransversalMatroid r).Finite :=
  ⟨by rw [kinserTransversalMatroid_ground]; exact Set.finite_univ⟩

/-- `kinserTransversalMatroid r` has finite rank. -/
instance instRankFiniteKinserTransversalMatroid (r : ℕ) :
    (kinserTransversalMatroid r).RankFinite := by rw [kinserTransversalMatroid]; infer_instance

/-- **Kinser's matroid `Kin(r)`**: rank-`r` truncation of `kinserTransversalMatroid r`. -/
noncomputable def kinserMatroid (r : ℕ) : Matroid (kinserElem r) :=
  (kinserTransversalMatroid r).truncation r

/-- Definitional expansion of `Matroid.kinserMatroid`. -/
theorem kinserMatroid_def (r : ℕ) :
    kinserMatroid r = (kinserTransversalMatroid r).truncation r := by
  rw [kinserMatroid]

/-- Ground set of `kinserMatroid r`. -/
@[simp, grind =] theorem kinserMatroid_ground (r : ℕ) : (kinserMatroid r).E = Set.univ := by
  rw [kinserMatroid, truncation_ground, kinserTransversalMatroid_ground]

/-- `kinserMatroid r` is finite. -/
instance instFiniteKinserMatroid (r : ℕ) : (kinserMatroid r).Finite :=
  ⟨by rw [kinserMatroid_ground]; exact Set.finite_univ⟩

/-- `kinserMatroid r` has finite rank. -/
instance instRankFiniteKinserMatroid (r : ℕ) : (kinserMatroid r).RankFinite := by
  rw [kinserMatroid]; infer_instance

/-- **Relaxed Kinser matroid `Kin(r)^-`**: circuit–hyperplane relaxation of `kinserMatroid r`
along `kinserPart r 0 ∪ kinserPart r 1` (for `2 ≤ r`). -/
noncomputable def kinserMatroidRelax (r : ℕ) : Matroid (kinserElem r) :=
  if _ : 2 ≤ r then
    (kinserMatroid r).relax (kinserPart r ⟨0, by omega⟩ ∪ kinserPart r ⟨1, by omega⟩)
  else kinserMatroid r

/-- Definitional expansion of `Matroid.kinserMatroidRelax`. -/
theorem kinserMatroidRelax_def (r : ℕ) :
    kinserMatroidRelax r =
      if _ : 2 ≤ r then
        (kinserMatroid r).relax (kinserPart r ⟨0, by omega⟩ ∪ kinserPart r ⟨1, by omega⟩)
      else kinserMatroid r := by
  rw [kinserMatroidRelax]

/-- Ground set of `kinserMatroidRelax r`. -/
@[simp, grind =] theorem kinserMatroidRelax_ground (r : ℕ) :
    (kinserMatroidRelax r).E = Set.univ := by
  rw [kinserMatroidRelax]; split_ifs <;> simp [kinserMatroid_ground]

/-- `kinserMatroidRelax r` is finite. -/
instance instFiniteKinserMatroidRelax (r : ℕ) : (kinserMatroidRelax r).Finite :=
  ⟨by rw [kinserMatroidRelax_ground]; exact Set.finite_univ⟩

/-- **Double-relaxed Kinser matroid `Kin(r)_i^=`**: further relaxation of `kinserMatroidRelax r`
along `kinserPart r 1 ∪ kinserPart r i` (for `2 ≤ r`). -/
noncomputable def kinserMatroidDoubleRelax (r : ℕ) (i : Fin r) : Matroid (kinserElem r) :=
  if _ : 2 ≤ r then (kinserMatroidRelax r).relax (kinserPart r ⟨1, by omega⟩ ∪ kinserPart r i)
  else kinserMatroidRelax r

/-- Definitional expansion of `Matroid.kinserMatroidDoubleRelax`. -/
theorem kinserMatroidDoubleRelax_def (r : ℕ) (i : Fin r) :
    kinserMatroidDoubleRelax r i =
      if _ : 2 ≤ r then
        (kinserMatroidRelax r).relax (kinserPart r ⟨1, by omega⟩ ∪ kinserPart r i)
      else kinserMatroidRelax r := by
  rw [kinserMatroidDoubleRelax]

/-- Ground set of `kinserMatroidDoubleRelax r i`. -/
@[simp, grind =] theorem kinserMatroidDoubleRelax_ground (r : ℕ) (i : Fin r) :
    (kinserMatroidDoubleRelax r i).E = Set.univ := by
  rw [kinserMatroidDoubleRelax]; split_ifs <;> simp [kinserMatroidRelax_ground]

/-- `kinserMatroidDoubleRelax r i` is finite. -/
instance instFiniteKinserMatroidDoubleRelax (r : ℕ) (i : Fin r) :
    (kinserMatroidDoubleRelax r i).Finite :=
  ⟨by rw [kinserMatroidDoubleRelax_ground]; exact Set.finite_univ⟩

end KinserDefinitions

/-! ### 4. Properties, Non-Representability of `Kin(r)^-`, and Separation -/

section KinserPropertiesAndSeparation

private def kinserCycleEquiv {r : ℕ} (hr : 4 ≤ r) : Fin (r - 1) ≃ {i : Fin r // i.val ≠ 1} where
  toFun k :=
    if hk : k.val = 0 then ⟨⟨0, by omega⟩, by simp⟩ else ⟨⟨k.val + 1, by omega⟩, by simp; omega⟩
  invFun i := if i.val.val = 0 then ⟨0, by omega⟩ else ⟨i.val.val - 1, by have := i.property; omega⟩
  left_inv k := by ext; dsimp; split_ifs <;> simp_all
  right_inv := fun ⟨⟨j, hj⟩, hj1⟩ ↦ Subtype.ext <| Fin.ext <| by
    dsimp at hj1 ⊢; by_cases hj0 : j = 0; · simp [hj0]
    · have hne : (⟨j - 1, by omega⟩ : Fin (r - 1)).val ≠ 0 := by simp; omega
      simp [hj0, hne]; omega

private lemma kinserCycleEquiv_val {r : ℕ} (hr : 4 ≤ r) (k : Fin (r - 1)) :
    (kinserCycleEquiv hr k).val.val = if k.val = 0 then 0 else k.val + 1 := by
  dsimp [kinserCycleEquiv]; split_ifs <;> rfl

private lemma fin_sub_one_val_one {r : ℕ} (hr : 4 ≤ r) [NeZero (r - 1)] :
    (1 : Fin (r - 1)).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)

private lemma kinserCycleNext_eq_succ {r : ℕ} (hr : 4 ≤ r) (k : Fin (r - 1)) :
    have : NeZero (r - 1) := ⟨by omega⟩
    kinserCycleNext r (kinserCycleEquiv hr k).val = (kinserCycleEquiv hr (k + 1)).val := by
  have : NeZero (r - 1) := ⟨by omega⟩; have hk_lt := k.isLt; have hone := fin_sub_one_val_one hr
  have hnext : ∀ x : Fin r, x.val ≠ 1 → (kinserCycleNext r x).val =
      if x.val = 0 then 2 else if x.val + 1 < r then x.val + 1 else 0 := fun x _ ↦ by
    dsimp [kinserCycleNext]; split_ifs <;> simp_all
  apply Fin.ext; rw [hnext _ (kinserCycleEquiv hr k).property, kinserCycleEquiv_val hr k,
    kinserCycleEquiv_val hr (k + 1)]; by_cases hk0 : k.val = 0
  · simp [hk0, show (k + 1).val = 1 by rw [Fin.val_add, hone, hk0, Nat.mod_eq_of_lt (by omega)]]
  · by_cases hklast : k.val + 1 = r - 1
    · rw [show (k + 1).val = 0 by rw [Fin.val_add, hone, hklast, Nat.mod_self]]; split_ifs <;> omega
    · rw [show (k + 1).val = k.val + 1 by rw [Fin.val_add, hone, Nat.mod_eq_of_lt (by omega)]]
      split_ifs <;> omega

private lemma kinserCycleEquiv_apply_symm {r : ℕ} (hr : 4 ≤ r) {i : Fin r}
    (hi : i ∈ kinserCycle r) : (kinserCycleEquiv hr ((kinserCycleEquiv hr).symm ⟨i, hi⟩)).val = i :=
  congrArg Subtype.val ((kinserCycleEquiv hr).apply_symm_apply _)

private lemma kinserCycleNext_mem {r : ℕ} (hr : 4 ≤ r) {i : Fin r} (hi : i ∈ kinserCycle r) :
    kinserCycleNext r i ∈ kinserCycle r := by
  have : NeZero (r - 1) := ⟨by omega⟩
  rw [← kinserCycleEquiv_apply_symm hr hi, kinserCycleNext_eq_succ hr]
  exact (kinserCycleEquiv hr _).property

private lemma kinserCycleNext_ne_self {r : ℕ} (hr : 4 ≤ r) {i : Fin r} (hi : i ∈ kinserCycle r) :
    kinserCycleNext r i ≠ i := by
  have : NeZero (r - 1) := ⟨by omega⟩; let k := (kinserCycleEquiv hr).symm ⟨i, hi⟩
  rw [← kinserCycleEquiv_apply_symm hr hi, kinserCycleNext_eq_succ hr k]; intro heq
  have h10 := congrArg Fin.val (add_left_cancel (a := k)
    ((add_zero k).trans ((kinserCycleEquiv hr).injective (Subtype.ext heq)).symm))
  rw [Fin.val_zero, fin_sub_one_val_one hr] at h10; omega

private lemma fin_pair_succ_eq {m : ℕ} (hm : 3 ≤ m) [NeZero m] {a b : Fin m}
    (hset : ({a, a + 1} : Set (Fin m)) = {b, b + 1}) : a = b := by
  by_contra hab
  have h1 : b + 1 = a := (Set.mem_singleton_iff.mp
    ((Set.mem_insert_iff.mp (hset ▸ Set.mem_insert a _)).resolve_left hab)).symm
  have h2 : a + 1 = b := (Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp
    (hset.symm ▸ Set.mem_insert b _)).resolve_left (Ne.symm hab))).symm
  have h1m : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have h20 := congrArg Fin.val
    (add_left_cancel (a := a) (by rw [← add_assoc, h2, h1, add_zero]) : (1 + 1 : Fin m) = 0)
  rw [Fin.val_add, h1m, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h20; omega

private lemma kinserCycleNext_pair_unique {r : ℕ} (hr : 4 ≤ r) {c d : Fin r}
    (hc : c ∈ kinserCycle r) (hd : d ∈ kinserCycle r)
    (hset : ({c, kinserCycleNext r c} : Set (Fin r)) = {d, kinserCycleNext r d}) : c = d := by
  have : NeZero (r - 1) := ⟨by omega⟩
  let kc := (kinserCycleEquiv hr).symm ⟨c, hc⟩; let kd := (kinserCycleEquiv hr).symm ⟨d, hd⟩
  have he : (fun x : Fin (r - 1) ↦ (kinserCycleEquiv hr x).val) '' {kc, kc + 1} =
      (fun x : Fin (r - 1) ↦ (kinserCycleEquiv hr x).val) '' {kd, kd + 1} := by simp only
    [image_pair, ← kinserCycleNext_eq_succ hr, kc, kd, kinserCycleEquiv_apply_symm hr hc,
      kinserCycleEquiv_apply_symm hr hd, hset]
  simpa [kc, kd] using congrArg (fun x ↦ (kinserCycleEquiv hr x).val) (fin_pair_succ_eq
    (by omega : 3 ≤ r - 1) ((image_injective.mpr
      (fun _ _ h ↦ (kinserCycleEquiv hr).injective (Subtype.ext h))) he))

private lemma kinserPart_ncard (r : ℕ) (i : Fin r) :
    (kinserPart r i).ncard = if i.val = 1 then 2 else r - 2 := by
  let e : Fin (if i.val = 1 then 2 else r - 2) ≃ kinserPart r i :=
    { toFun := fun j ↦ ⟨⟨i, j⟩, rfl⟩, invFun := fun ⟨x, hx⟩ ↦ hx ▸ x.2
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, hx⟩ ↦ by subst hx; rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]

private lemma kinserPart_ncard_one {r : ℕ} (hr : 4 ≤ r) :
    (kinserPart r ⟨1, by omega⟩).ncard = 2 := by rw [kinserPart_ncard]; rfl

private lemma kinserPart_ncard_ne {r : ℕ} (hr : 4 ≤ r) {i : Fin r} (hi : i.val ≠ 1) :
    (kinserPart r i).ncard = r - 2 := by rw [kinserPart_ncard]; split_ifs <;> omega

private lemma kinserPart_disjoint (r : ℕ) {i j : Fin r} (hij : i ≠ j) :
    Disjoint (kinserPart r i) (kinserPart r j) :=
  disjoint_left.mpr fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)

/-- Characterization of independent sets in `kinserMatroid r` (`4 ≤ r`). -/
theorem kinserMatroid_indep_iff {r : ℕ} (hr : 4 ≤ r) (I : Set (kinserElem r)) :
    (kinserMatroid r).Indep I ↔ I.ncard ≤ r ∧ (I.ncard = r →
        (∀ k ∈ kinserCycle r, ¬ I ⊆ kinserPart r k ∪ kinserPart r (kinserCycleNext r k)) ∧
        (∀ k ∈ kinserCycle r, I ≠ kinserPart r ⟨1, by omega⟩ ∪ kinserPart r k)) := by
  classical
  have hIfin : I.Finite := toFinite I; let v1 : Fin r := ⟨1, by omega⟩
  rw [kinserMatroid, truncation_indep_iff, kinserTransversalMatroid, transversalMatroid_indep_iff,
    and_iff_right (subset_univ _), ← hIfin.cast_ncard_eq, Nat.cast_le]
  constructor
  · rintro ⟨⟨σ, hσ, hσA⟩, hcard⟩; refine ⟨hcard, fun hcard_eq ↦ ?_⟩
    let _ : Fintype I := hIfin.fintype
    have hno2 : ∀ a b : Option (Fin r), a ≠ b → (∀ x : I, σ x ≠ a ∧ σ x ≠ b) → False :=
      fun a b hab hfor ↦ by
      have hle := Fintype.card_le_of_injective (fun x : I ↦ (⟨σ x, by
        simp [(hfor x).1, (hfor x).2]⟩ : (Finset.univ.erase a).erase b))
        fun _ _ hxy ↦ hσ (Subtype.mk.inj hxy)
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_erase.mpr
          ⟨hab.symm, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_option, Fintype.card_fin,
        show Fintype.card I = r by simpa [Nat.card_coe_set_eq] using hcard_eq] at hle; omega
    have hnot_some : ∀ (x : I) {j : Fin r} (hj : j.val ≠ 1), x.val.1.val = 1 ∨ x.val.1 = j ∨
        kinserCycleNext r x.val.1 = j → σ x ≠ some j := fun x j hj hbad heq ↦ by
      have hxA := hσA x; rw [heq] at hxA
      simp only [kinserTransversalFamily, hj, ↓reduceIte, mem_ofPred_eq, kinserCycle_def] at hxA
      rcases hbad with h1 | h2 | h3 <;> [exact hxA.1 h1; exact hxA.2.1 h2; exact hxA.2.2 h3]
    have hnot_v1 : ∀ x : I, x.val.1.val ≠ 1 → σ x ≠ some v1 := fun x hx heq ↦ by
      have hxA := hσA x; rw [heq] at hxA
      simp only [kinserTransversalFamily, v1, ↓reduceIte, kinserPart_def, mem_ofPred_eq] at hxA
      exact hx (congrArg Fin.val hxA)
    refine ⟨fun k hk hIsub ↦ hno2 (some v1) (some (kinserCycleNext r k))
        (fun h ↦ kinserCycleNext_mem hr hk (congrArg Fin.val (Option.some.inj h)).symm)
        fun x ↦ ⟨hnot_v1 x fun h1 ↦ (hIsub x.property).elim (fun h ↦ hk (congrArg Fin.val h ▸ h1))
            (fun h ↦ kinserCycleNext_mem hr hk (congrArg Fin.val h ▸ h1)),
          hnot_some x (kinserCycleNext_mem hr hk) (Or.inr ((hIsub x.property).elim
            (fun h ↦ Or.inr (congrArg (kinserCycleNext r) h)) Or.inl))⟩,
      fun k hk hIeq ↦ hno2 (some k) (some (kinserCycleNext r k))
        (fun h ↦ kinserCycleNext_ne_self hr hk (Option.some.inj h).symm) fun x ↦
        (hIeq ▸ x.property : x.val ∈ kinserPart r v1 ∪ kinserPart r k).elim
          (fun h1 ↦ ⟨hnot_some x hk (Or.inl (congrArg Fin.val h1)),
            hnot_some x (kinserCycleNext_mem hr hk) (Or.inl (congrArg Fin.val h1))⟩)
          (fun h2 ↦ ⟨hnot_some x hk (Or.inr (Or.inl h2)),
            hnot_some x (kinserCycleNext_mem hr hk) (Or.inr (Or.inr (congrArg _ h2)))⟩)⟩
  · rintro ⟨hcard, hbad⟩; refine ⟨?_, hcard⟩; let If := hIfin.toFinset
    have hIf_card : If.card = I.ncard := by rw [← hIfin.coe_toFinset, ncard_coe_finset]
    let B : If → Finset (Option (Fin r)) :=
      fun x ↦ Finset.univ.filter fun ι ↦ x.val ∈ kinserTransversalFamily r ι
    suffices hhall : ∀ J : Finset If, J.card ≤ (J.biUnion B).card by
      obtain ⟨f, hf_inj, hf_mem⟩ := (exists_injective_mem_iff_of_rado B).mpr hhall
      exact ⟨fun x ↦ f ⟨x.val, hIfin.mem_toFinset.mpr x.property⟩,
        fun _ _ hab ↦ Subtype.ext (Subtype.mk.inj (hf_inj hab)),
        fun x ↦ (Finset.mem_filter.mp (hf_mem ⟨x.val, hIfin.mem_toFinset.mpr x.property⟩)).2⟩
    intro J; by_contra hlt; push Not at hlt
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    have hnone : (none : Option (Fin r)) ∈ J.biUnion B := Finset.mem_biUnion.mpr
      ⟨x₀, hx₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_univ _⟩⟩
    let miss : Finset (Fin r) := Finset.univ.filter fun j ↦ some j ∉ J.biUnion B
    have hcard_union : (J.biUnion B).card + miss.card = r + 1 := by
      have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J.biUnion B))
      rw [show Finset.univ \ J.biUnion B = miss.image some from by ext (_ | j) <;> simp [miss,
        hnone], Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ,
        Fintype.card_option, Fintype.card_fin] at hsum; omega
    have hJle_I : J.card ≤ I.ncard := by simpa [Fintype.card_coe, hIf_card] using J.card_le_univ
    let missC : Finset (Fin r) := miss.filter fun j ↦ j.val ≠ 1
    have hmiss_cyc : ∀ x ∈ J, x.val.1.val ≠ 1 → ∀ k ∈ missC,
        k = x.val.1 ∨ k = kinserCycleNext r x.val.1 := fun x hx hx1 k hk ↦ by
      have hnot_B : ¬ x.val ∈ kinserTransversalFamily r (some k) := fun hm ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩)
      simp only [kinserTransversalFamily, (Finset.mem_filter.mp hk).2, ↓reduceIte,
        mem_ofPred_eq, kinserCycle_def] at hnot_B
      by_contra hnor; push Not at hnor; exact hnot_B ⟨hx1, Ne.symm hnor.1, Ne.symm hnor.2⟩
    have hv1_not : ∀ x ∈ J, x.val.1.val = 1 → v1 ∉ miss := fun x hx hx1 hv1 ↦
      (Finset.mem_filter.mp hv1).2 (Finset.mem_biUnion.mpr ⟨x, hx, by
        simp [B, kinserTransversalFamily, v1, kinserPart_def, (Fin.ext hx1 : x.val.1 = v1)]⟩)
    have hmiss_le : miss.card ≤ missC.card + 1 := (Finset.card_le_card
      (show miss ⊆ insert v1 missC from fun j hj ↦ if hj1 : j = v1 then
        hj1 ▸ Finset.mem_insert_self _ _ else Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hj, fun h ↦ hj1 (Fin.ext h)⟩))).trans (Finset.card_insert_le _ _)
    have hmiss_le_of : v1 ∉ miss → miss.card ≤ missC.card := fun hv1 ↦ Finset.card_le_card
      fun j hj ↦ Finset.mem_filter.mpr ⟨hj, fun h ↦ hv1 ((Fin.ext h : j = v1) ▸ hj)⟩
    have hJ_card_of : ∀ i : Fin r, (∀ x ∈ J, x.val.1.val = i.val) →
        J.card ≤ (if i.val = 1 then 2 else r - 2) := fun i hJi ↦ by
      rw [← kinserPart_ncard r i, ← Finset.card_image_of_injective J Subtype.coe_injective,
        ← ncard_coe_finset]
      exact ncard_le_ncard (fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact Fin.ext (hJi x hx)) (toFinite _)
    have hI_mem_J : J.card = r → ∀ y ∈ I, ∃ x ∈ J, x.val = y := fun hJr y hy ↦ by
      have heq : J.image (fun x : If ↦ x.val) = If := Finset.eq_of_subset_of_card_le
        (fun _ hm ↦ by rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩; exact x.property)
        (by rw [Finset.card_image_of_injective _ Subtype.coe_injective, hJr, hIf_card]; exact hcard)
      exact Finset.mem_image.mp (heq.symm ▸ hIfin.mem_toFinset.mpr hy)
    rcases le_or_gt 3 missC.card with h3 | hlt3
    · have hJ_v1 : ∀ x ∈ J, x.val.1.val = 1 := fun x hx ↦ by_contra fun hx1 ↦ by
        have := (Finset.card_le_card (show missC ⊆ {x.val.1, kinserCycleNext r x.val.1} from
          fun k hk ↦ by rcases hmiss_cyc x hx hx1 k hk with rfl | rfl <;> simp)).trans
          Finset.card_le_two; omega
      have hJc : J.card ≤ 2 := by simpa [v1] using hJ_card_of v1 hJ_v1
      have := ((Finset.card_le_card (show miss ⊆ Finset.univ.erase v1 from fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hv1_not x₀ hx₀ (hJ_v1 x₀ hx₀) (h ▸ hj),
          Finset.mem_univ _⟩)).trans_eq (Finset.card_erase_of_mem (Finset.mem_univ v1))).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin]); omega
    · rcases le_or_gt missC.card 1 with hmc1 | hmc2
      · have hJ_eq_r : J.card = r := by have := hmiss_le; omega
        have hv1_miss : v1 ∈ miss := by_contra fun hv1 ↦ by have := hmiss_le_of hv1; omega
        obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp (by omega : missC.card = 1)
        have hk_mem : k ∈ missC := by simp [hk_eq]
        have : NeZero (r - 1) := ⟨by omega⟩
        let kc := (kinserCycleEquiv hr).symm ⟨k, (Finset.mem_filter.mp hk_mem).2⟩
        let p := (kinserCycleEquiv hr (kc - 1)).val
        refine (hbad (by omega)).1 p (kinserCycleEquiv hr _).property fun y hy ↦ ?_
        obtain ⟨x, hx, rfl⟩ := hI_mem_J hJ_eq_r y hy
        have hx_cyc : x.val.1 ∈ kinserCycle r := fun h1 ↦ hv1_not x hx h1 hv1_miss
        refine (hmiss_cyc x hx hx_cyc k hk_mem).elim (fun h ↦ Or.inr ?_) fun h ↦ Or.inl ?_
        · change x.val.1 = _; rw [← h, kinserCycleNext_eq_succ hr (kc - 1), sub_add_cancel]
          exact (kinserCycleEquiv_apply_symm hr (Finset.mem_filter.mp hk_mem).2).symm
        · have heq : (kinserCycleEquiv hr ((kinserCycleEquiv hr).symm ⟨x.val.1, hx_cyc⟩ + 1)).val =
              (kinserCycleEquiv hr kc).val := by
            rw [← kinserCycleNext_eq_succ hr, kinserCycleEquiv_apply_symm, ← h]
            exact (kinserCycleEquiv_apply_symm hr (Finset.mem_filter.mp hk_mem).2).symm
          change x.val.1 = _; rw [← kinserCycleEquiv_apply_symm hr hx_cyc, eq_sub_of_add_eq
            ((kinserCycleEquiv hr).injective (Subtype.ext heq))]
      · obtain ⟨k₁, k₂, hk12, hmc_eq⟩ := Finset.card_eq_two.mp (by omega : missC.card = 2)
        have hcyc_set : ∀ x ∈ J, x.val.1.val ≠ 1 →
            ({x.val.1, kinserCycleNext r x.val.1} : Set (Fin r)) =
            {k₁, k₂} := fun x hx hx1 ↦ (eq_of_subset_of_ncard_le (fun z hz ↦ by
          rcases (by simpa using hz : z = k₁ ∨ z = k₂) with hzk | hzk
          · rcases hmiss_cyc x hx hx1 k₁ (by simp [hmc_eq]) with h | h <;> simp [hzk, h]
          · rcases hmiss_cyc x hx hx1 k₂ (by simp [hmc_eq]) with h | h <;> simp [hzk, h])
          (by rw [ncard_pair hk12, ncard_pair (kinserCycleNext_ne_self hr hx1).symm])).symm
        by_cases hex : ∃ x₁ ∈ J, x₁.val.1.val ≠ 1
        · obtain ⟨x₁, hx₁J, hx₁1⟩ := hex; let c : Fin r := x₁.val.1
          have hJ_c : ∀ x ∈ J, x.val.1.val ≠ 1 → x.val.1 = c := fun x hx hx1 ↦
            kinserCycleNext_pair_unique hr hx1 hx₁1
              ((hcyc_set x hx hx1).trans (hcyc_set x₁ hx₁J hx₁1).symm)
          by_cases hv1_miss : v1 ∈ miss
          · have hJc := hJ_card_of c fun x hx ↦
              congrArg Fin.val (hJ_c x hx fun h1 ↦ hv1_not x hx h1 hv1_miss)
            have := hmiss_le; split_ifs at hJc with hc1 <;> [exact absurd hc1 hx₁1; omega]
          · have hJ_eq_r : J.card = r := by have := hmiss_le_of hv1_miss; omega
            have hI_sub : I ⊆ kinserPart r v1 ∪ kinserPart r c := fun y hy ↦ by
              obtain ⟨x, hx, rfl⟩ := hI_mem_J hJ_eq_r y hy
              exact if hx1 : x.val.1.val = 1 then Or.inl (Fin.ext hx1) else Or.inr (hJ_c x hx hx1)
            have hH_card : (kinserPart r v1 ∪ kinserPart r c).ncard = r := by
              rw [ncard_union_eq (kinserPart_disjoint r (fun h ↦ hx₁1 (congrArg Fin.val h).symm))
                (toFinite _) (toFinite _), kinserPart_ncard_one hr, kinserPart_ncard_ne hr hx₁1]
              omega
            exact (hbad (by omega)).2 c hx₁1
              (eq_of_subset_of_ncard_le hI_sub (by rw [hH_card]; omega) (toFinite _))
        · push Not at hex; have hJc : J.card ≤ 2 := by simpa [v1] using hJ_card_of v1 hex
          have := hmiss_le_of (hv1_not x₀ hx₀ (hex x₀ hx₀)); omega

private lemma kinserMatroid_indep_of_three_blocks {r : ℕ} (hr : 4 ≤ r)
    {I : Set (kinserElem r)} (hcard : I.ncard ≤ r) {x₁ x₂ x₃ : kinserElem r}
    (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) (hx₃ : x₃ ∈ I) (h12 : x₁.1 ≠ x₂.1)
    (h13 : x₁.1 ≠ x₃.1) (h23 : x₂.1 ≠ x₃.1) : (kinserMatroid r).Indep I := by
  have hpig : ∀ a b : Fin r, (∀ x ∈ I, x.1 = a ∨ x.1 = b) → False := fun a b hm ↦ by
    rcases hm x₁ hx₁ with e1 | e1 <;> rcases hm x₂ hx₂ with e2 | e2 <;>
      rcases hm x₃ hx₃ with e3 | e3 <;>
        (first | exact h12 (e1.trans e2.symm) | exact h13 (e1.trans e3.symm) |
          exact h23 (e2.trans e3.symm))
  exact (kinserMatroid_indep_iff hr I).mpr ⟨hcard, fun _ ↦ ⟨fun k _ hsub ↦
    hpig k (kinserCycleNext r k) fun _ hx ↦ hsub hx,
    fun k _ heq ↦ hpig ⟨1, by omega⟩ k fun _ hx ↦ heq ▸ hx⟩⟩

/-- Exact subset rank formula for `Matroid.kinserMatroid r`. -/
theorem kinserMatroid_rk_eq (r : ℕ) (X : Set (kinserElem r)) :
    (kinserMatroid r).rk X = min ((kinserTransversalMatroid r).rk X) r :=
  truncation_rk_eq (kinserTransversalMatroid r) r X

/-- For `4 ≤ r`, the ambient rank of `kinserMatroid r` is `r`. -/
theorem kinserMatroid_rank {r : ℕ} (hr : 4 ≤ r) : (kinserMatroid r).rank = r := by
  have hle : (kinserMatroid r).rank ≤ r := by
    rw [kinserMatroid, truncation_rank_eq]; exact min_le_right _ _
  let f : Fin r → kinserElem r := fun j ↦ ⟨j, ⟨0, by split_ifs <;> omega⟩⟩
  have hB_card : (range f).ncard = r := by rw [← Nat.card_coe_set_eq,
    Nat.card_range_of_injective (f := f) (fun _ _ h ↦ congrArg Sigma.fst h), Nat.card_fin]
  have hB_ind : (kinserMatroid r).Indep (range f) := kinserMatroid_indep_of_three_blocks hr
    hB_card.le ⟨⟨0, by omega⟩, rfl⟩ ⟨⟨1, by omega⟩, rfl⟩ ⟨⟨2, by omega⟩, rfl⟩
    (by simp [f, Fin.ext_iff]) (by simp [f, Fin.ext_iff]) (by simp [f, Fin.ext_iff])
  have := hB_card.symm.trans_le (hB_ind.rk_eq_ncard.symm.trans_le
    ((kinserMatroid r).rk_le_rank _)); omega

/-- Each block `kinserPart r i` is a clone set in `kinserMatroid r`. -/
theorem kinserPart_isCloneSet (r : ℕ) (i : Fin r) :
    (kinserMatroid r).IsCloneSet (kinserPart r i) := by
  rw [isCloneSet_def]; refine ⟨by simp [kinserMatroid_ground], fun x y hx hy ↦ ?_⟩
  rw [isClone_def]; refine ⟨by simp [kinserMatroid_ground], by simp [kinserMatroid_ground], ?_⟩
  have hfst : ∀ z : kinserElem r, (Equiv.swap x y z).1 = z.1 := fun z ↦ by
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    exacts [hy.trans (h1 ▸ hx).symm, hx.trans (h2 ▸ hy).symm, rfl]
  have htr : (kinserTransversalMatroid r).mapEquiv (Equiv.swap x y) =
      kinserTransversalMatroid r := by
    refine ext_indep (by simp [kinserTransversalMatroid_ground]) fun I _ ↦ ?_
    rw [mapEquiv_indep_iff, Equiv.symm_swap, kinserTransversalMatroid, transversalMatroid_indep_iff,
      transversalMatroid_indep_iff, and_iff_right (Set.subset_univ _),
      and_iff_right (Set.subset_univ _)]; have himg : ∀ (ι : Option (Fin r)) (z : kinserElem r),
        Equiv.swap x y z ∈ kinserTransversalFamily r ι ↔ z ∈ kinserTransversalFamily r ι := by
      rintro (_ | j) z; · simp [kinserTransversalFamily]
      · dsimp only [kinserTransversalFamily]
        split_ifs <;> simp [kinserPart_def, kinserCycle_def, hfst]
    let g : ↥(Equiv.swap x y '' I) → I := fun w ↦
      ⟨Equiv.swap x y w.val, by rcases w.property with ⟨a, ha, hwa⟩; simp [← hwa, ha]⟩
    constructor <;> rintro ⟨σ, hσ, hσA⟩
    · exact ⟨fun z ↦ σ ⟨Equiv.swap x y z.val, z.val, z.property, rfl⟩,
        fun _ _ h ↦ Subtype.ext ((Equiv.swap x y).injective (Subtype.mk.inj (hσ h))),
        fun z ↦ (himg _ z.val).mp (hσA _)⟩
    · refine ⟨fun w ↦ σ (g w), fun _ _ h ↦ Subtype.ext ((Equiv.swap x y).injective
          (congrArg Subtype.val (hσ h))), fun w ↦ ?_⟩
      rcases w.property with ⟨a, ha, hwa⟩; have heq : g w = ⟨a, ha⟩ :=
          Subtype.ext (by simp [g, ← hwa])
      dsimp only; rw [heq, ← hwa]; exact (himg _ a).mpr (hσA ⟨a, ha⟩)
  rw [kinserMatroid, mapEquiv_truncation, htr]

/-- For `4 ≤ r` and `i.1 ≠ 1`, `kinserPart r 1 ∪ kinserPart r i` is a circuit–hyperplane of
`kinserMatroid r`. -/
theorem kinserMatroid_isCircuitHyperplane_pair {r : ℕ} (hr : 4 ≤ r) {i : Fin r} (hi : i.val ≠ 1) :
    (kinserMatroid r).IsCircuitHyperplane (kinserPart r ⟨1, by omega⟩ ∪ kinserPart r i) := by
  let v1 : Fin r := ⟨1, by omega⟩; let H := kinserPart r v1 ∪ kinserPart r i
  have hv1i : v1 ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
  have hH_card : H.ncard = r := by rw [ncard_union_eq (kinserPart_disjoint r hv1i)
    (toFinite _) (toFinite _), kinserPart_ncard_one hr, kinserPart_ncard_ne hr hi]; omega
  have hC : (kinserMatroid r).IsCircuit H := by
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep, dep_iff, kinserMatroid_ground]
    refine ⟨⟨fun hI ↦ ((kinserMatroid_indep_iff hr H).mp hI).2 hH_card |>.2 i hi rfl,
      Set.subset_univ _⟩, fun e he ↦ ?_⟩
    rw [kinserMatroid_indep_iff hr, ncard_sdiff_singleton_of_mem he, hH_card]
    exact ⟨by omega, fun h ↦ by omega⟩
  have hrkH : (kinserMatroid r).rk H = r - 1 := by
    obtain ⟨e, he⟩ : H.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    have hge : H.ncard - 1 ≤ (kinserMatroid r).rk H := by
      rw [← ncard_sdiff_singleton_of_mem he, ← (hC.sdiff_singleton_indep he).rk_eq_ncard]
      exact (kinserMatroid r).rk_mono Set.sdiff_subset
    have hne : (kinserMatroid r).rk H ≠ r := fun heq ↦ by
      obtain ⟨B, hB⟩ := (kinserMatroid r).exists_isBasis' H
      exact hC.not_indep ((eq_of_subset_of_ncard_le hB.subset
        (by rw [← hB.rk_eq_ncard, heq, hH_card]) (toFinite _)) ▸ hB.indep)
    have hle := ((kinserMatroid r).rk_le_ncard (toFinite H)).trans_eq hH_card; omega
  refine ⟨hC, isHyperplane_iff_rk_add_one_eq_rank.mpr
    ⟨?_, by rw [hrkH, kinserMatroid_rank hr]; omega⟩⟩
  rw [isFlat_iff_closure_eq]; refine Subset.antisymm (fun x hx ↦ by_contra fun hxH ↦ ?_)
    ((kinserMatroid r).subset_closure H (by simp))
  have hrk_ins : (kinserMatroid r).rk (insert x H) = r - 1 := by
    rw [← hrkH]; exact ((kinserMatroid r).mem_closure_iff_rk_insert_eq
      ((kinserMatroid r).isRkFinite_set H) (by simp)).mp hx
  let y : kinserElem r := ⟨i, ⟨0, by split_ifs <;> omega⟩⟩
  let z : kinserElem r := ⟨i, ⟨1, by split_ifs <;> omega⟩⟩; let I := insert x (H \ {y})
  have hI_card : I.ncard = r := by
    rw [ncard_insert_of_notMem (fun h : x ∈ H \ {y} ↦ hxH h.1) (toFinite _),
      ncard_sdiff_singleton_of_mem (Or.inr rfl : y ∈ H), hH_card]; omega
  let v₁e : kinserElem r := ⟨v1, ⟨0, by simp [v1]⟩⟩
  have hI_ind : (kinserMatroid r).Indep I := kinserMatroid_indep_of_three_blocks hr hI_card.le
    (x₂ := v₁e) (x₃ := z) (Set.mem_insert x _)
    (Set.mem_insert_of_mem x ⟨Or.inl rfl, fun h ↦ hv1i (congrArg Sigma.fst h)⟩)
    (Set.mem_insert_of_mem x ⟨Or.inr rfl, fun h ↦ by
      have := congrArg (fun w : kinserElem r ↦ (w.2 : ℕ)) h; simp [y, z] at this⟩)
    (fun h : x.1 = v1 ↦ hxH (Or.inl h)) (fun h : x.1 = z.1 ↦ hxH (Or.inr h)) hv1i
  have := hI_card.symm.trans_le (hI_ind.rk_eq_ncard.symm.trans_le
    (((kinserMatroid r).rk_mono (insert_subset_insert Set.sdiff_subset)).trans_eq hrk_ins)); omega

private lemma kinserMatroid_isCHP_01 {r : ℕ} (hr : 4 ≤ r) : (kinserMatroid r).IsCircuitHyperplane
      (kinserPart r ⟨0, by omega⟩ ∪ kinserPart r ⟨1, by omega⟩) :=
  Set.union_comm _ _ ▸ kinserMatroid_isCircuitHyperplane_pair hr (i := ⟨0, by omega⟩) (by simp)

/-- For `4 ≤ r` and `i.1 ≠ 0`, `i.1 ≠ 1`, `kinserPart r 1 ∪ kinserPart r i` remains a
circuit–hyperplane of `kinserMatroidRelax r`. -/
theorem kinserMatroidRelax_isCircuitHyperplane_pair {r : ℕ} (hr : 4 ≤ r) {i : Fin r}
    (hi0 : i.val ≠ 0) (hi1 : i.val ≠ 1) :
    (kinserMatroidRelax r).IsCircuitHyperplane (kinserPart r ⟨1, by omega⟩ ∪ kinserPart r i) := by
  rw [kinserMatroidRelax]; split_ifs with h; swap; · omega
  have hH1 := kinserMatroid_isCHP_01 hr; have hH2 := kinserMatroid_isCircuitHyperplane_pair hr hi1
  have hne : kinserPart r ⟨1, by omega⟩ ∪ kinserPart r i ≠
      kinserPart r ⟨0, by omega⟩ ∪ kinserPart r ⟨1, by omega⟩ := fun heq ↦ by
    have hx : (⟨i, ⟨0, by split_ifs <;> omega⟩⟩ : kinserElem r) ∈
        kinserPart r ⟨0, by omega⟩ ∪ kinserPart r ⟨1, by omega⟩ := heq ▸ Or.inr rfl
    rcases hx with h0 | h1 <;> [exact hi0 (congrArg Fin.val h0); exact hi1 (congrArg Fin.val h1)]
  refine ⟨hH1.relax_isCircuit_of_ne hH2.isCircuit hne, ?_⟩
  rw [isHyperplane_iff_compl_isCocircuit, relax_ground, isCocircuit_def, hH1.relax_dual]
  refine ⟨hH1.compl_dual.relax_isCircuit_of_ne (isHyperplane_iff_compl_isCocircuit.mp
    hH2.isHyperplane).1 fun heq ↦ hne ?_, hH2.subset_ground⟩
  rw [← sdiff_sdiff_cancel_left hH2.subset_ground, heq, sdiff_sdiff_cancel_left hH1.subset_ground]

/-- **Kinser's counterexample**: for `4 ≤ r`, the single relaxation `kinserMatroidRelax r`
violates the `r`-th Kinser inequality on the block partition `kinserPart r`. -/
theorem kinserMatroidRelax_not_isInKinserClass {r : ℕ} (hr : 4 ≤ r) :
    ¬ (kinserMatroidRelax r).IsInKinserClass r := by
  set M := kinserMatroid r; set MR := kinserMatroidRelax r
  let H₀ : Set (kinserElem r) := kinserPart r ⟨0, by omega⟩ ∪ kinserPart r ⟨1, by omega⟩
  have hH₀ : M.IsCircuitHyperplane H₀ := kinserMatroid_isCHP_01 hr
  have hMR_eq : MR = M.relax H₀ := by dsimp [MR, M, kinserMatroidRelax]; split_ifs <;> [rfl; omega]
  have hMR_rank : MR.rank = r := hMR_eq ▸ hH₀.relax_rank ▸ kinserMatroid_rank hr
  let _ : MR.RankFinite := hMR_eq ▸ hH₀.relax_rankFinite
  intro hK; let X : Fin r → Set (kinserElem r) := fun j ↦ kinserPart r j
  have hspec := ((isInKinserClass_iff MR r).mp hK).2 X
  have hrk_eq_r : ∀ {I S : Set (kinserElem r)}, I ⊆ S → MR.Indep I → I.ncard = r →
      MR.rk S = r := fun {I S} hIS hI hIc ↦ by
    have := hIc.symm.trans_le (hI.rk_eq_ncard.symm.trans_le (MR.rk_mono hIS))
    have := (MR.rk_le_rank S).trans_eq hMR_rank; omega
  have hrk_lt : ∀ S : Set (kinserElem r), S.ncard < r → MR.rk S = S.ncard := fun S hlt ↦
    (hMR_eq ▸ hH₀.relax_indep_iff.mpr
      (Or.inl ((kinserMatroid_indep_iff hr S).mpr ⟨hlt.le, fun h ↦ by omega⟩))).rk_eq_ncard
  have hrk_01 : MR.rk (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩) = r := hMR_eq ▸
    hH₀.relax_isBase.indep.rk_eq_ncard.trans (hH₀.ncard_eq_rank.trans (kinserMatroid_rank hr))
  have hrk_add2 : ∀ a b c : Fin r, a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val → c.val ≠ 1 →
      MR.rk (X a ∪ X b ∪ X c) = r := fun a b c hab' hac' hbc' hc1 ↦ by
    have ⟨hab, hac, hbc⟩ : a ≠ b ∧ a ≠ c ∧ b ≠ c := ⟨fun h ↦ hab' (congrArg Fin.val h),
      fun h ↦ hac' (congrArg Fin.val h), fun h ↦ hbc' (congrArg Fin.val h)⟩
    let mk : Fin r → kinserElem r := fun j ↦ ⟨j, ⟨0, by split_ifs <;> omega⟩⟩
    have hI_card : (insert (mk a) (insert (mk b) (kinserPart r c))).ncard = r := by
      rw [ncard_insert_of_notMem (by rintro (h | h); exacts [hab (congrArg Sigma.fst h), hac h])
        (toFinite _), ncard_insert_of_notMem (fun h ↦ hbc h) (toFinite _),
        kinserPart_ncard_ne hr hc1]; omega
    refine hrk_eq_r (fun w hw ↦ by
        rcases hw with rfl | rfl | hw; exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr hw])
      (hMR_eq ▸ hH₀.relax_indep_iff.mpr (Or.inl <| kinserMatroid_indep_of_three_blocks hr
        hI_card.le (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (rfl : mk c ∈ _))) hab hac hbc)) hI_card
  have hrk_02r : MR.rk (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩ ∪ X ⟨r - 1, by omega⟩) = r :=
    (by ac_rfl : X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩ ∪ X ⟨r - 1, by omega⟩ = X ⟨2, by omega⟩ ∪
      X ⟨r - 1, by omega⟩ ∪ X ⟨0, by omega⟩) ▸ hrk_add2 ⟨2, by omega⟩ ⟨r - 1, by omega⟩
      ⟨0, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hrk_next : ∀ k : Fin r, k.val ≠ 1 → ∀ m, kinserCycleNext r k = m →
      MR.rk (X k ∪ X m) ≤ r - 1 := fun k hk m hm ↦ by
    subst hm; by_contra hlt
    have := (MR.rk_le_rank (X k ∪ X (kinserCycleNext r k))).trans_eq hMR_rank
    obtain ⟨B, hB⟩ := MR.exists_isBasis' (X k ∪ X (kinserCycleNext r k))
    have hB_card : B.ncard = r := by rw [← hB.rk_eq_ncard]; omega
    rcases hH₀.relax_indep_iff.mp (hMR_eq ▸ hB.indep) with hBM | hB_eq
    · exact ((kinserMatroid_indep_iff hr B).mp hBM).2 hB_card |>.1 k hk hB.subset
    · rcases (hB_eq ▸ hB.subset) (Or.inr rfl : (⟨⟨1, by omega⟩, ⟨0, by simp⟩⟩ : kinserElem r)
          ∈ H₀) with h1 | h2
      exacts [hk (congrArg Fin.val h1).symm, kinserCycleNext_mem hr hk (congrArg Fin.val h2).symm]
  have hrk_pair_le : ∀ j : Fin r, 2 ≤ j.val → MR.rk (X ⟨1, by omega⟩ ∪ X j) ≤ r - 1 := fun j hj ↦ by
    have hrk := (isHyperplane_iff_rk_add_one_eq_rank.mp (kinserMatroidRelax_isCircuitHyperplane_pair
      hr (by omega) (by omega) (i := j)).isHyperplane).2
    change MR.rk (X ⟨1, by omega⟩ ∪ X j) + 1 = MR.rank at hrk; omega
  have hcard_ge : ∀ m ≤ r, (Finset.univ.filter fun j : Fin r ↦ m ≤ j.val).card = r - m := by
    intro m hm; rw [show (Finset.univ.filter fun j : Fin r ↦ m ≤ j.val) = Finset.univ.image
        (fun k : Fin (r - m) ↦ ⟨k.val + m, by omega⟩) from by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨j.val - m, by omega⟩, Fin.ext (by simp; omega)⟩, fun ⟨k, h⟩ ↦ h ▸ by simp⟩,
      Finset.card_image_of_injective _ fun _ _ h ↦ Fin.ext (Nat.add_right_cancel
        (congrArg Fin.val h)), Finset.card_univ, Fintype.card_fin]
  have hsum2 : (∑ j : Fin r with 2 ≤ j.val, MR.rk (X j)) = (r - 2) * (r - 2) := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
        have hj2 : j.val ≠ 1 := by have := (Finset.mem_filter.mp hj).2; omega
        rw [hrk_lt (X j) (by rw [kinserPart_ncard_ne hr hj2]; omega), kinserPart_ncard_ne hr hj2],
      Finset.sum_const, smul_eq_mul, hcard_ge 2 (by omega)]
  have hsum_trip : (∑ j : Fin r with 3 ≤ j.val,
      MR.rk (X ⟨1, by omega⟩ ∪ X ⟨j.val - 1, by omega⟩ ∪ X j)) = (r - 3) * r := by
    rw [Finset.sum_congr rfl fun j hj ↦ by
        have := (Finset.mem_filter.mp hj).2
        exact (by ac_rfl : X ⟨1, by omega⟩ ∪ X ⟨j.val - 1, by omega⟩ ∪ X j = X ⟨1, by omega⟩ ∪
          X j ∪ X ⟨j.val - 1, by omega⟩) ▸ hrk_add2 ⟨1, by omega⟩ j ⟨j.val - 1, by omega⟩
          (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega),
      Finset.sum_const, smul_eq_mul, hcard_ge 3 (by omega)]
  have hsum_pair1 : (∑ j : Fin r with 2 ≤ j.val, MR.rk (X ⟨1, by omega⟩ ∪ X j)) ≤
      (r - 2) * (r - 1) :=
    (Finset.sum_le_sum fun j hj ↦ hrk_pair_le j (Finset.mem_filter.mp hj).2).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, hcard_ge 2 (by omega)])
  have hsum_pair2 : (∑ j : Fin r with 3 ≤ j.val, MR.rk (X ⟨j.val - 1, by omega⟩ ∪ X j)) ≤
      (r - 3) * (r - 1) := (Finset.sum_le_sum fun j hj ↦ hrk_next ⟨j.val - 1, by omega⟩
    (by have := (Finset.mem_filter.mp hj).2; simp; omega) j (by
      have := (Finset.mem_filter.mp hj).2; ext; dsimp [kinserCycleNext]
      split_ifs <;> simp_all <;> omega)).trans_eq
    (by rw [Finset.sum_const, smul_eq_mul, hcard_ge 3 (by omega)])
  have h02 : MR.rk (X ⟨0, by omega⟩ ∪ X ⟨2, by omega⟩) ≤ r - 1 := hrk_next ⟨0, by omega⟩ (by simp) _
    (by ext; dsimp [kinserCycleNext]; split_ifs; simp)
  have h0r : MR.rk (X ⟨0, by omega⟩ ∪ X ⟨r - 1, by omega⟩) ≤ r - 1 := Set.union_comm _ _ ▸
    hrk_next ⟨r - 1, by omega⟩ (by simp; omega) _
      (by ext; dsimp [kinserCycleNext]; split_ifs <;> simp_all <;> omega)
  rw [kinserLHS_def _ hr, kinserRHS_def _ hr, hsum2, hrk_01, hrk_02r, hsum_trip] at hspec
  zify [(by omega : 1 ≤ r), (by omega : 2 ≤ r), (by omega : 3 ≤ r)]
    at hspec hsum_pair1 hsum_pair2 h02 h0r; nlinarith

/-- For `4 ≤ r`, the single relaxation `kinserMatroidRelax r` is not linearly representable
over any division ring `K`. -/
theorem kinserMatroidRelax_not_isRepresentableOver {K : Type*} [DivisionRing K]
    {r : ℕ} (hr : 4 ≤ r) : ¬ (kinserMatroidRelax r).IsRepresentableOver K :=
  fun hrep ↦ kinserMatroidRelax_not_isInKinserClass hr (hrep.isInKinserClass hr)

/-- Every `kinserMatroid r` (`Kin(r)`) is linearly representable over every infinite field `K`. -/
theorem kinserMatroid_isRepresentableOver {K : Type*} [Field K] [Infinite K] (r : ℕ) :
    (kinserMatroid r).IsRepresentableOver K :=
  (transversalMatroid_isRepresentableOver (K := K) finite_univ
    (kinserTransversalFamily r)).truncation r

/-- For `4 ≤ r` and `i.1 ∉ {0, 1}`, the double-relaxed Kinser matroid
`kinserMatroidDoubleRelax r i` (`Kin(r)_i^=`) is linearly representable over every infinite field
`K`. -/
theorem kinserMatroidDoubleRelax_isRepresentableOver {K : Type*} [Field K] [Infinite K]
    {r : ℕ} (hr : 4 ≤ r) {i : Fin r} (hi0 : i.val ≠ 0) (hi1 : i.val ≠ 1) :
    (kinserMatroidDoubleRelax r i).IsRepresentableOver K := by
  classical
  let _ : NeZero (r - 1) := ⟨by omega⟩; let V := Option (Fin (r - 1)) → K
  let e : Option (Fin (r - 1)) → V := fun j ↦ Pi.single j (1 : K)
  let rk : Submodule K V → ℕ := fun W ↦ Module.finrank K W
  have he_not : ∀ {s} {S : Finset (Option (Fin (r - 1)))}, s ∉ S →
      e s ∉ span K (e '' (S : Set _)) := fun {s S} hs h ↦ (one_ne_zero : (1 : K) ≠ 0) <| by
    let K0 : Submodule K V :=
      { carrier := {v | v s = 0}, zero_mem' := rfl,
        add_mem' := fun {a b} (ha : a s = 0) (hb : b s = 0) ↦
          show (a + b) s = 0 by rw [Pi.add_apply, ha, hb, add_zero],
        smul_mem' := fun c {a} (ha : a s = 0) ↦
          show (c • a) s = 0 by rw [Pi.smul_apply, ha, smul_zero] }
    have hle : span K (e '' (S : Set _)) ≤ K0 := span_le.mpr fun _ ⟨t, ht, htw⟩ ↦ by
      rw [← htw]; change (e t) s = 0
      simp [e, show s ≠ t from fun h' ↦ hs (h'.symm ▸ mem_coe.mp ht)]
    simpa [e] using show (e s) s = 0 from hle h
  have hfin_V : rk ⊤ = r := by rw [show rk ⊤ = Module.finrank K V from finrank_top K V,
    Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_fin]; omega
  let cEquiv := kinserCycleEquiv hr; let k₀ : Fin (r - 1) := cEquiv.symm ⟨i, hi1⟩
  have hk₀_ne : k₀ ≠ 0 := fun h ↦
    hi0 (congrArg (fun x : {j : Fin r // j.val ≠ 1} ↦ x.val.val) (cEquiv.symm_apply_eq.mp h))
  have hk₀_pos : 1 ≤ k₀.val := Nat.pos_of_ne_zero fun h ↦ hk₀_ne (Fin.ext h)
  have hsucc_ne : ∀ b : Fin (r - 1), b ≠ b + 1 := fun b h ↦ by
    have h01 := congrArg Fin.val (add_left_cancel (a := b) ((add_zero b).trans h))
    have := fin_sub_one_val_one hr; rw [Fin.val_zero] at h01; omega
  let Hfin : Finset (kinserElem r) := Finset.univ.filter fun x ↦ x.1.val ≠ 1
  let cx : kinserElem r → Fin (r - 1) :=
      fun x ↦ if hx : x.1.val ≠ 1 then cEquiv.symm ⟨x.1, hx⟩ else 0
  have hcx_iff : ∀ {x : kinserElem r} (hx : x.1.val ≠ 1) {k}, cx x = k ↔ x.1 = (cEquiv k).val := by
    intro x hx k; simp [cx, hx, cEquiv.symm_apply_eq, Subtype.ext_iff]
  let Hk : Fin (r - 1) → Finset (kinserElem r) := fun k ↦ Hfin.filter fun x ↦ cx x = k
  have hHk_eq : ∀ k, (Hk k : Set _) = kinserPart r (cEquiv k).val := fun k ↦ by
    ext x; simp only [mem_coe, mem_filter, Finset.mem_univ, true_and, Hk, Hfin, kinserPart_def,
      mem_ofPred_eq]
    exact ⟨fun ⟨hx, hc⟩ ↦ (hcx_iff hx).mp hc,
      fun h ↦ ⟨h.symm ▸ (cEquiv k).property, (hcx_iff (h.symm ▸ (cEquiv k).property)).mpr h⟩⟩
  have hHk_card : ∀ k, (Hk k).card = r - 2 := fun k ↦ by
    rw [← ncard_coe_finset, hHk_eq, kinserPart_ncard_ne hr (cEquiv k).property]
  let A_H : Option (Fin (r - 1)) → Set (kinserElem r)
    | none => (Hfin : Set _) | some b => {x ∈ (Hfin : Set _) | b ≠ cx x ∧ b ≠ cx x + 1}
  obtain ⟨vH, hvH_W, hvH_li⟩ := transversal_inductive_vec (K := K) A_H Hfin
  let D : Finset (kinserElem r) → Submodule K V := fun Q ↦ span K (vH '' (Q : Set _))
  have hfin_span : ∀ S : Finset V, rk (span K (S : Set V)) ≤ S.card := finrank_span_finset_le_card
  have hfin_D : ∀ Q : Finset (kinserElem r), rk (D Q) ≤ Q.card := fun Q ↦ by
    dsimp [D]; rw [← coe_image]; exact (hfin_span (Q.image vH)).trans card_image_le
  have hfin_ins : ∀ (q : V) (S : Finset V), rk (span K (insert q (S : Set V))) ≤ S.card + 1 :=
    fun q S ↦ by rw [← coe_insert]; exact (hfin_span (insert q S)).trans (card_insert_le q S)
  have hQ_indep : ∀ Q ⊆ Hfin, (kinserMatroid r).Indep (Q : Set (kinserElem r)) →
      LinearIndepOn K vH (Q : Set (kinserElem r)) := by
    intro Q hQ hQi; rw [kinserMatroid, kinserTransversalMatroid, truncation_indep_iff,
      transversalMatroid_indep_iff] at hQi; obtain ⟨σ, hσ, hσA⟩ := hQi.1.2
    let φ : Option (Fin r) → Option (Fin (r - 1))
      | none => none | some j => if hj : j.val ≠ 1 then some (cEquiv.symm ⟨j, hj⟩) else none
    have hφ_some : ∀ {j : Fin r} (hj : j.val ≠ 1),
        φ (some j) = some (cEquiv.symm ⟨j, hj⟩) := fun hj ↦ by simp [φ, hj]
    have hq_ne1 : ∀ q (j : Fin r), σ q = some j → j.val ≠ 1 := fun q j hq h1 ↦ by
      have hm := hσA q; rw [hq] at hm; simp only [kinserTransversalFamily, h1, ↓reduceIte,
        kinserPart_def, mem_ofPred_eq] at hm; exact (mem_filter.mp (hQ q.property)).2 (hm ▸ h1)
    have hφσ_inj : Injective (φ ∘ σ) := fun a b hab ↦ hσ <| by
      rcases hσa : σ a with _ | ja <;> rcases hσb : σ b with _ | jb; · rfl
      · simp [comp_apply, hσa, hσb, hφ_some (hq_ne1 b jb hσb)] at hab
      · simp [comp_apply, hσa, hσb, hφ_some (hq_ne1 a ja hσa)] at hab
      · simp only [comp_apply, hσa, hσb, hφ_some (hq_ne1 a ja hσa),
          hφ_some (hq_ne1 b jb hσb)] at hab; exact congrArg some (congrArg Subtype.val
          (cEquiv.symm.injective (Option.some.inj hab)))
    have hφσ_A : ∀ q : Q, q.val ∈ A_H (φ (σ q)) := fun q ↦ by
      have hqm := (mem_filter.mp (hQ q.property)).2
      rcases hσq : σ q with _ | j; · simpa [φ, A_H] using hQ q.property
      have hj1 := hq_ne1 q j hσq; have hm := hσA q; rw [hσq] at hm
      simp only [kinserTransversalFamily, hj1, ↓reduceIte, mem_ofPred_eq] at hm; rw [hφ_some hj1]
      exact ⟨hQ q.property, fun h ↦ hm.2.1 (((hcx_iff hqm).mp rfl).trans
          (congrArg Subtype.val (cEquiv.symm_apply_eq.mp h)).symm), fun h ↦ hm.2.2
        ((((hcx_iff hqm).mp rfl).symm ▸ kinserCycleNext_eq_succ hr (cx q.val)).trans
          (congrArg Subtype.val (cEquiv.symm_apply_eq.mp h)).symm)⟩
    exact linearIndepOn_inl_of_sum <| by
      simpa using hvH_li Q hQ (fun q ↦ φ (σ q))
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hφσ_inj h))) hφσ_A ∅ (by simp)
  have h_enone_D : ∀ Q ⊆ Hfin, Q.card ≤ r - 2 → e none ∈ D Q → ∃ k, Q = Hk k := by
    intro Q hQ hQcard hmem; by_contra hno; push Not at hno; let B₀ : Q → Finset (Fin (r - 1)) :=
      fun q ↦ Finset.univ.filter fun b ↦ b ≠ cx q.val ∧ b ≠ cx q.val + 1
    suffices hhall : ∀ R : Finset Q, R.card ≤ (R.biUnion B₀).card by
      obtain ⟨f, hf_inj, hf_mem⟩ := (exists_injective_mem_iff_of_rado B₀).mpr hhall
      have hli := hvH_li Q hQ (fun q ↦ some (f q)) (fun _ _ h ↦ hf_inj (Option.some.inj h))
        (fun q ↦ ⟨hQ q.property, (mem_filter.mp (hf_mem q)).2⟩) {none} (by simp)
      rw [coe_singleton, Set.image_singleton, Set.union_singleton,
        linearIndepOn_insert (by simp)] at hli; exact hli.2 (by rwa [Set.image_image])
    intro R; by_contra hlt; push Not at hlt
    obtain ⟨q₀, hq₀R⟩ := card_pos.mp (by omega : 0 < R.card)
    have hB₀_card : ∀ q : Q, (B₀ q).card = r - 3 := fun q ↦ by
      have hc : Finset.univ \ B₀ q = {cx q.val, cx q.val + 1} := by ext b; simp [B₀]; tauto
      have hsum := card_sdiff_add_card_eq_card (Finset.subset_univ (B₀ q))
      rw [hc, card_pair (hsucc_ne (cx q.val)), card_univ, Fintype.card_fin] at hsum; omega
    have hR_le_Q : R.card ≤ Q.card := by simpa [Fintype.card_coe] using card_le_univ R
    have hbi_eq : R.biUnion B₀ = B₀ q₀ := (Finset.eq_of_subset_of_card_le
      (subset_biUnion_of_mem B₀ hq₀R) (by rw [hB₀_card q₀]; omega)).symm
    have hbi_card : (R.biUnion B₀).card = r - 3 := hbi_eq ▸ hB₀_card q₀
    have hR_eq_univ : R = Finset.univ := eq_univ_of_card R (by rw [Fintype.card_coe]; omega)
    have hQ_sub : Q ⊆ Hk (cx q₀.val) := fun q hq ↦ mem_filter.mpr ⟨hQ hq, by
      have hBeq : B₀ ⟨q, hq⟩ = B₀ q₀ := Finset.eq_of_subset_of_card_le (hbi_eq ▸
        subset_biUnion_of_mem B₀ (hR_eq_univ ▸ Finset.mem_univ _)) (by rw [hB₀_card, hB₀_card])
      refine fin_pair_succ_eq (by omega : 3 ≤ r - 1) ?_; ext b
      have := congrArg (fun S ↦ b ∉ S) hBeq; simp only [B₀, mem_filter, Finset.mem_univ, true_and,
        not_and, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto⟩
    exact hno (cx q₀.val) (Finset.eq_of_subset_of_card_le hQ_sub (by rw [hHk_card]; omega))
  let U : Finset (Fin (r - 1)) := Finset.univ.filter fun b ↦ 1 ≤ b.val ∧ b.val ≤ k₀.val
  let W := Finset.univ \ U
  let spE (T : Finset (Fin (r - 1))) := span K (e '' insert none (Option.some '' (T : Set _)))
  let EU := spE U; let EW := spE W; have hEUW : EU ⊔ EW = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    rw [show w = ∑ j, w j • e j from by ext (_ | b) <;> simp [V, e, Pi.single_apply]]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    rcases j with _ | b; · exact mem_sup_left (subset_span ⟨none, Set.mem_insert _ _, rfl⟩)
    · by_cases hb : b ∈ U
      exacts [mem_sup_left (subset_span ⟨_, Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩, rfl⟩),
        mem_sup_right (subset_span ⟨_, Set.mem_insert_of_mem _
          ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩, rfl⟩)]
  let Skf : Fin (r - 1) → Finset (Option (Fin (r - 1))) :=
    fun k ↦ (Finset.univ.erase (some k)).erase (some (k + 1))
  let Sk : Fin (r - 1) → Submodule K V := fun k ↦ span K (e '' (Skf k : Set _))
  have hD_Hk : ∀ k, D (Hk k) ≤ Sk k := fun k ↦ span_le.mpr <| by
    rintro _ ⟨x, hx, rfl⟩; have hcx := (mem_filter.mp hx).2
    refine span_mono ?_ (hvH_W x (mem_filter.mp hx).1); rintro _ ⟨ι, hι, rfl⟩
    refine ⟨ι, mem_coe.mpr (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩), rfl⟩
    exacts [by rcases ι with _ | b <;> [simp; exact fun h ↦ hι.2.2 (hcx ▸ Option.some.inj h)],
      by rcases ι with _ | b <;> [simp; exact fun h ↦ hι.2.1 (hcx ▸ Option.some.inj h)]]
  have h0W : (0 : Fin (r - 1)) ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [U]⟩
  have h1U : (1 : Fin (r - 1)) ∈ U := mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [fin_sub_one_val_one hr]; exact ⟨le_rfl, hk₀_pos⟩⟩
  have hk₀U : k₀ ∈ U := mem_filter.mpr ⟨Finset.mem_univ _, hk₀_pos, le_rfl⟩
  have hsucc_val : ∀ k : Fin (r - 1), (k + 1).val = if k.val + 1 < r - 1 then k.val + 1 else 0 :=
    fun k ↦ by rw [Fin.val_add, fin_sub_one_val_one hr]; split_ifs with hlt; exacts
      [Nat.mod_eq_of_lt hlt, by rw [show k.val + 1 = r - 1 by omega, Nat.mod_self]]
  have hk₀1W : k₀ + 1 ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
    have := (mem_filter.mp h).2; rw [hsucc_val] at this; split_ifs at this <;> omega⟩
  have h_arc : ∀ k : Fin (r - 1), k ≠ 0 → k ≠ k₀ →
      (k ∈ U ∧ k + 1 ∈ U) ∨ (k ∈ W ∧ k + 1 ∈ W) := fun k hk0 hkk₀ ↦ by
    have hk_pos : 1 ≤ k.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
    simp only [U, W, Finset.mem_sdiff, mem_filter, Finset.mem_univ, true_and, not_and, not_le,
      hsucc_val]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkk₀) with hlt | hgt
    · exact Or.inl ⟨⟨hk_pos, hlt.le⟩, by split_ifs <;> omega⟩
    · exact Or.inr ⟨fun _ ↦ hgt, by split_ifs <;> intro <;> omega⟩
  have hsub_Sk : ∀ T k, k ∉ T → k + 1 ∉ T → spE T ≤ Sk k := fun T k hk hk1 ↦ span_le.mpr <| by
    rintro _ ⟨j, hj, rfl⟩; refine subset_span ⟨j, mem_coe.mpr
      (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩), rfl⟩
    · rcases hj with rfl | ⟨b, hbT, rfl⟩ <;> [simp; exact fun h ↦ hk1 (Option.some.inj h ▸ hbT)]
    · rcases hj with rfl | ⟨b, hbT, rfl⟩ <;> [simp; exact fun h ↦ hk (Option.some.inj h ▸ hbT)]
  have hnot_T_D : ∀ T : Submodule K V, e none ∈ T → ¬ T ≤ Sk 0 → ¬ T ≤ Sk k₀ → ∀ Q ⊆ Hfin,
      Q.card ≤ r - 2 → (∀ k : Fin (r - 1), k ≠ 0 → k ≠ k₀ → Q ≠ Hk k) → ¬ T ≤ D Q :=
    fun T hne h0 hk0 Q hQ hQc hQne hle ↦ by
      obtain ⟨k, rfl⟩ := h_enone_D Q hQ hQc (hle hne); have hSk := hle.trans (hD_Hk k)
      rcases Classical.em (k = 0) with rfl | hk
      exacts [h0 hSk, hk0 ((by by_contra h'; exact hQne k hk h' rfl : k = k₀) ▸ hSk)]
  have hnot_Sk : ∀ s T k, s ∈ T → some s ∉ Skf k → ¬ spE T ≤ Sk k := fun s T k hs hns hle ↦
    he_not hns (hle (subset_span ⟨some s, Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩, rfl⟩))
  have hnot_EU := hnot_T_D EU (subset_span ⟨none, Set.mem_insert _ _, rfl⟩)
    (hnot_Sk 1 U 0 h1U (by simp [Skf])) (hnot_Sk k₀ U k₀ hk₀U (by simp [Skf]))
  have hnot_EW := hnot_T_D EW (subset_span ⟨none, Set.mem_insert _ _, rfl⟩)
    (hnot_Sk 0 W 0 h0W (by simp [Skf])) (hnot_Sk (k₀ + 1) W k₀ hk₀1W (by simp [Skf]))
  let P₁ : Finset (kinserElem r) × Option (Option (Fin (r - 1))) → Submodule K V :=
    fun q ↦ span K (vH '' (q.1 : Set _) ∪ Option.elim q.2 ∅ fun j ↦ {e j})
  obtain ⟨p, hpEU, hp_not⟩ := exists_notMem_biUnion_proper_subspaces EU
    ((Hfin.powerset ×ˢ Finset.univ).filter fun q ↦ ¬ EU ≤ P₁ q) P₁ fun _ hq ↦ (mem_filter.mp hq).2
  let P₂ : Finset (kinserElem r) × Bool → Submodule K V :=
    fun q ↦ if q.2 then span K (insert p (vH '' (q.1 : Set _))) else D q.1
  obtain ⟨p', hp'EW, hp'_not⟩ := exists_notMem_biUnion_proper_subspaces EW
    ((Hfin.powerset ×ˢ Finset.univ).filter fun q ↦ ¬ EW ≤ P₂ q) P₂ fun _ hq ↦ (mem_filter.mp hq).2
  have hp_D : ∀ {Q}, Q ⊆ Hfin → p ∈ D Q → EU ≤ D Q := fun {Q} hQ hpM ↦ by_contra fun hnot ↦
    hp_not (Q, none) (mem_filter.mpr ⟨mem_product.mpr ⟨Finset.mem_powerset.mpr hQ,
      Finset.mem_univ _⟩, by simpa [P₁, D] using hnot⟩) (by simpa [P₁, D] using hpM)
  have hnot_EW_ins : ∀ Q ⊆ Hfin, Q.card ≤ r - 2 →
      (∀ k : Fin (r - 1), k ≠ 0 → k ≠ k₀ → Q ≠ Hk k) → ¬ EW ≤ P₂ (Q, true) := by
    intro Q hQ hQc hne hle
    obtain ⟨j₀, hj₀, hj₀not⟩ : ∃ j₀ ∈ insert none (Option.some '' (W : Set (Fin (r - 1)))),
        e j₀ ∉ D Q := by_contra fun hall ↦ by
      push Not at hall; exact hnot_EW Q hQ hQc hne (span_le.mpr fun _ ⟨j, hj, h⟩ ↦ h ▸ hall j hj)
    have hp_mem : p ∈ span K (insert (e j₀) (vH '' (Q : Set _))) :=
      mem_span_insert_exchange (hle (subset_span ⟨j₀, hj₀, rfl⟩)) hj₀not
    have hEU_le : EU ≤ span K (insert (e j₀) (vH '' (Q : Set _))) := by_contra fun hnot ↦
      hp_not (Q, some j₀) (mem_filter.mpr ⟨mem_product.mpr ⟨Finset.mem_powerset.mpr hQ,
        Finset.mem_univ _⟩, by dsimp [P₁]; rwa [Set.union_singleton]⟩)
        (by dsimp [P₁]; rw [Set.union_singleton]; exact hp_mem)
    have hct : rk ⊤ ≤ Q.card + 1 := (Submodule.finrank_mono (hEUW ▸ sup_le hEU_le (hle.trans <|
      span_le.mpr <| Set.insert_subset hp_mem ((Set.subset_insert _ _).trans subset_span)) :
      ⊤ ≤ span K (insert (e j₀) (vH '' (Q : Set _))))).trans (by
      rw [← coe_image]; exact (hfin_ins (e j₀) _).trans (Nat.add_le_add_right card_image_le 1))
    omega
  let F₀ := Hfin.powerset.filter fun Q ↦ Q.card ≤ r - 1
  have hnot_pp_D : ∀ Q ∈ F₀, ¬ span K {p, p'} ≤ D Q := fun Q hQ hle ↦ by
    have hQsub := Finset.mem_powerset.mp (mem_filter.mp hQ).1; have hQc := (mem_filter.mp hQ).2
    have hEW_le : EW ≤ D Q := by_contra fun hn ↦ hp'_not (Q, false) (mem_filter.mpr
      ⟨mem_product.mpr ⟨Finset.mem_powerset.mpr hQsub, Finset.mem_univ _⟩, by simpa [P₂] using hn⟩)
      (by simpa [P₂] using hle (subset_span (Set.mem_insert_of_mem p rfl)))
    have hc := (Submodule.finrank_mono (hEUW ▸ sup_le (hp_D hQsub
      (hle (subset_span (Set.mem_insert p _)))) hEW_le : ⊤ ≤ D Q)).trans (hfin_D Q)
    change rk ⊤ ≤ _ at hc; omega
  obtain ⟨f₀, hf₀_mem, hf₀_not⟩ :=
    exists_notMem_biUnion_proper_subspaces (span K {p, p'}) F₀ D hnot_pp_D
  let P₄ : Finset (kinserElem r) × Bool → Submodule K V :=
    fun q ↦ if q.2 then span K (insert f₀ (vH '' (q.1 : Set _))) else D q.1
  let F₄ := (Hfin.powerset ×ˢ Finset.univ).filter fun q : Finset (kinserElem r) × Bool ↦
    if q.2 then q.1.card ≤ r - 2 ∧ ∀ k : Fin (r - 1), k ≠ 0 → k ≠ k₀ → q.1 ≠ Hk k
    else q.1.card ≤ r - 1
  obtain ⟨f₁, hf₁_mem, hf₁_not⟩ := exists_notMem_biUnion_proper_subspaces
    (span K {p, p'}) F₄ P₄ fun ⟨Q, b⟩ hq ↦ by
      have hqm := mem_filter.mp hq; have hQsub := Finset.mem_powerset.mp (mem_product.mp hqm.1).1
      cases b <;> dsimp only at hqm
      · exact hnot_pp_D Q (mem_filter.mpr ⟨Finset.mem_powerset.mpr hQsub, hqm.2⟩)
      · exact fun hle ↦ hp'_not (Q, true) (mem_filter.mpr ⟨mem_product.mpr
          ⟨Finset.mem_powerset.mpr hQsub, Finset.mem_univ _⟩, hnot_EW_ins Q hQsub hqm.2.1
          hqm.2.2⟩) (span_le.mpr (Set.insert_subset (mem_span_insert_exchange
          (hle (subset_span (Set.mem_insert p _))) fun hpD ↦ hnot_EU Q hQsub hqm.2.1 hqm.2.2
          (hp_D hQsub hpD)) ((Set.subset_insert _ _).trans subset_span))
          (hle (subset_span (Set.mem_insert_of_mem p rfl))))
  let y₀ : kinserElem r := ⟨⟨1, by omega⟩, ⟨0, by simp⟩⟩
  let y₁ : kinserElem r := ⟨⟨1, by omega⟩, ⟨1, by simp⟩⟩
  let v_rep : kinserElem r → V := fun x ↦ if x = y₀ then f₀ else if x = y₁ then f₁ else vH x
  have hy_ne : y₀ ≠ y₁ := fun h ↦ by simpa [y₀, y₁] using congrArg (fun x ↦ (x.2 : ℕ)) h
  have hy_notH : ∀ x : kinserElem r, x ∉ Hfin → x = y₀ ∨ x = y₁ := fun ⟨fst, snd⟩ hx ↦ by
    have hfst : fst = ⟨1, by omega⟩ :=
      Fin.ext (by_contra fun h ↦ hx (mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    subst hfst; fin_cases snd; exacts [Or.inl rfl, Or.inr rfl]
  have hv_H : ∀ x ∈ Hfin, v_rep x = vH x := fun x hx ↦ by
    dsimp [v_rep]; split_ifs with h0 h1
    exacts [((mem_filter.mp hx).2 (h0 ▸ rfl)).elim, ((mem_filter.mp hx).2 (h1 ▸ rfl)).elim, rfl]
  refine IsRepresentableOver.of_vectorMatroid (v := v_rep) (ext_indep
    (by rw [kinserMatroidDoubleRelax_ground, vectorMatroid_ground]) fun I hIE ↦ ?_)
  rw [vectorMatroid_indep_iff_linearIndepOn, and_iff_right hIE, kinserMatroidDoubleRelax]
  split_ifs with h; swap; · omega
  rw [(kinserMatroidRelax_isCircuitHyperplane_pair hr hi0 hi1).relax_indep_iff,
    show kinserMatroidRelax r = (kinserMatroid r).relax (kinserPart r ⟨0, by omega⟩ ∪
      kinserPart r ⟨1, by omega⟩) by rw [kinserMatroidRelax]; split_ifs; rfl,
    (kinserMatroid_isCHP_01 hr).relax_indep_iff, or_assoc]; constructor
  · intro hI; let Q : Finset (kinserElem r) := (toFinite (I ∩ (Hfin : Set _))).toFinset
    have hQ_coe : (Q : Set _) = I ∩ (Hfin : Set _) := (toFinite _).coe_toFinset
    have hQ_sub : Q ⊆ Hfin := fun _ hx ↦ (hQ_coe ▸ mem_coe.mpr hx).2
    have hQI : (Q : Set _) ⊆ I := fun _ hx ↦ (hQ_coe ▸ hx).1
    have hQv_eq : EqOn v_rep vH (Q : Set _) := fun _ hx ↦ hv_H _ (hQ_sub hx)
    have hy₀Q : y₀ ∉ (Q : Set _) := fun h ↦ (mem_filter.mp (hQ_sub h)).2 rfl
    have hy₁Q : y₁ ∉ (Q : Set _) := fun h ↦ (mem_filter.mp (hQ_sub h)).2 rfl
    have hI_card_le : I.ncard ≤ r := hI.elim (fun hM ↦ ((kinserMatroid_indep_iff hr I).mp hM).1)
      (·.elim (fun h ↦ h ▸ ((kinserMatroid_isCHP_01 hr).ncard_eq_rank.trans
        (kinserMatroid_rank hr)).le) fun h ↦ h ▸ ((kinserMatroid_isCircuitHyperplane_pair
        hr hi1).ncard_eq_rank.trans (kinserMatroid_rank hr)).le)
    have hQ_lt : (∃ y ∈ I, y ∉ (Q : Set _)) → Q.card ≤ r - 1 := fun ⟨y, hyI, hyQ⟩ ↦ by
      have := (ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
        ⟨hQI, fun h ↦ hyQ (h ▸ hyI)⟩) (toFinite I)).trans_le hI_card_le
      rw [ncard_coe_finset] at this; omega
    have hQ_M : (kinserMatroid r).Indep (Q : Set _) := hI.elim (fun hM ↦ hM.subset hQI) fun h ↦ by
      have := hQ_lt ⟨y₀, h.elim (· ▸ Or.inr rfl) (· ▸ Or.inl rfl), hy₀Q⟩
      rw [kinserMatroid_indep_iff hr, ncard_coe_finset]; exact ⟨by omega, fun _ ↦ by omega⟩
    have hli_Q : LinearIndepOn K v_rep (Q : Set _) :=
      (linearIndepOn_congr hQv_eq).mpr (hQ_indep Q hQ_sub hQ_M)
    by_cases hy0 : y₀ ∈ I <;> by_cases hy1 : y₁ ∈ I
    · have hIeq : I = insert y₁ (insert y₀ (Q : Set _)) := Subset.antisymm (fun x hx ↦
        if hxH : x ∈ Hfin then Or.inr (Or.inr (hQ_coe ▸ ⟨hx, hxH⟩)) else
          (hy_notH x hxH).elim (fun h ↦ Or.inr (Or.inl h)) Or.inl)
        (Set.insert_subset hy1 (Set.insert_subset hy0 hQI))
      have hQc_le : Q.card ≤ r - 2 := by
        have := congrArg Set.ncard hIeq; rw [ncard_insert_of_notMem (by simp [hy_ne.symm, hy₁Q])
          (toFinite _), ncard_insert_of_notMem hy₀Q (toFinite _), ncard_coe_finset] at this; omega
      have hQ_ne : ∀ k : Fin (r - 1), k ≠ 0 → k ≠ k₀ → Q ≠ Hk k := fun k hk0 hkk₀ heq ↦ by
        let z : kinserElem r := ⟨(cEquiv k).val, ⟨0, by simp [(cEquiv k).property]; omega⟩⟩
        have hzI : z ∈ I := hQI (heq ▸ (hHk_eq k).symm ▸ (rfl : z ∈ kinserPart r (cEquiv k).val))
        rcases hI with hM | rfl | rfl
        · have hI_part : I = kinserPart r ⟨1, by omega⟩ ∪ kinserPart r (cEquiv k).val :=
            Subset.antisymm (fun x hx ↦ (hIeq ▸ hx).elim (· ▸ Or.inl rfl) fun h ↦
              h.elim (· ▸ Or.inl rfl) fun hxQ ↦ Or.inr (hHk_eq k ▸ heq ▸ hxQ))
              (union_subset (fun x hx1 ↦ (hy_notH x fun h ↦ (mem_filter.mp h).2
                (congrArg Fin.val hx1)).elim (· ▸ hy0) (· ▸ hy1))
                fun _ hxc ↦ hQI (heq ▸ (hHk_eq k).symm ▸ hxc))
          exact (((kinserMatroid_indep_iff hr I).mp hM).2 (hI_part.symm ▸
            (kinserMatroid_isCircuitHyperplane_pair hr (cEquiv k).property).ncard_eq_rank.trans
            (kinserMatroid_rank hr))).2 _ (cEquiv k).property hI_part
        · exact hzI.elim (fun h ↦ hk0 (cEquiv.injective (Subtype.ext h)))
            fun h ↦ (cEquiv k).property (congrArg Fin.val h)
        · exact hzI.elim (fun h ↦ (cEquiv k).property (congrArg Fin.val h)) fun h ↦ hkk₀
            (cEquiv.injective
            (Subtype.ext (h.trans (kinserCycleEquiv_apply_symm hr hi1).symm)))
      rw [hIeq, linearIndepOn_insert (by simp [hy_ne.symm, hy₁Q]), Set.image_insert_eq,
        linearIndepOn_insert hy₀Q, hQv_eq.image_eq]; refine ⟨⟨hli_Q, ?_⟩, ?_⟩
      · simpa [v_rep] using hf₀_not Q (mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ_sub, by omega⟩)
      · simpa [v_rep, hy_ne.symm, P₄] using hf₁_not (Q, true) (mem_filter.mpr
          ⟨mem_product.mpr ⟨Finset.mem_powerset.mpr hQ_sub, Finset.mem_univ _⟩, hQc_le, hQ_ne⟩)
    · rw [Subset.antisymm (fun x hx ↦ if hxH : x ∈ Hfin then Or.inr (hQ_coe ▸ ⟨hx, hxH⟩)
          else Or.inl ((hy_notH x hxH).resolve_right fun h ↦ hy1 (h ▸ hx)))
        (Set.insert_subset hy0 hQI), linearIndepOn_insert hy₀Q, hQv_eq.image_eq]
      let m0 : Q ∈ F₀ := mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ_sub, hQ_lt ⟨y₀, hy0, hy₀Q⟩⟩
      exact ⟨hli_Q, by simpa [v_rep] using hf₀_not Q m0⟩
    · have hIeq : I = insert y₁ (Q : Set _) := Subset.antisymm (fun x hx ↦ if hxH : x ∈ Hfin then
        Or.inr (hQ_coe ▸ ⟨hx, hxH⟩) else Or.inl ((hy_notH x hxH).resolve_left fun h ↦ hy0
          (h ▸ hx))) (Set.insert_subset hy1 hQI)
      rw [hIeq, linearIndepOn_insert hy₁Q, hQv_eq.image_eq]; exact ⟨hli_Q, by
        simpa [v_rep, hy_ne.symm, P₄] using hf₁_not (Q, false) (mem_filter.mpr ⟨mem_product.mpr
          ⟨Finset.mem_powerset.mpr hQ_sub, Finset.mem_univ _⟩, hQ_lt ⟨y₁, hy1, hy₁Q⟩⟩)⟩
    · exact (Subset.antisymm (fun x hx ↦ by_contra fun hxQ ↦ (hy_notH x fun h ↦
        hxQ (hQ_coe ▸ ⟨hx, h⟩)).elim (fun h ↦ hy0 (h ▸ hx)) (fun h ↦ hy1 (h ▸ hx))) hQI) ▸ hli_Q
  · intro hli; let _ : Fintype I := (toFinite I).fintype
    have hI_card_eq := Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq (s := I))
    have hI_le : I.ncard ≤ r := hI_card_eq ▸
      (hli.fintype_card_le_finrank.trans_eq (finrank_top K V).symm).trans_eq hfin_V
    by_contra hnot; push Not at hnot; rw [kinserMatroid_indep_iff hr] at hnot
    have hI_eq_r : I.ncard = r := by_contra fun hne ↦ hnot.1 ⟨hI_le, fun h ↦ absurd h hne⟩
    have hI_rk : rk (span K (v_rep '' I)) = r := by
      dsimp [rk]; rw [show v_rep '' I = range (fun x : I ↦ v_rep x) by ext y; simp,
        finrank_span_eq_card (hli : LinearIndependent K fun x : I ↦ v_rep x), hI_card_eq, hI_eq_r]
    rcases not_and_or.mp (fun h ↦ hnot.1 ⟨hI_le, fun _ ↦ h⟩) with hc1 | hc2
    · obtain ⟨k, hk, hIsub⟩ : ∃ k ∈ kinserCycle r, I ⊆ kinserPart r k ∪
          kinserPart r (kinserCycleNext r k) := by_contra fun h ↦ hc1 fun k hk s ↦ h ⟨k, hk, s⟩
      let c := cEquiv.symm ⟨k, hk⟩; let Sc := Finset.univ.erase (some (c + 1))
      have hspan_le : span K (v_rep '' I) ≤ span K (e '' (Sc : Set _)) := span_le.mpr <| by
        rintro _ ⟨x, hx, rfl⟩; have hxk : x.1 = k ∨ x.1 = kinserCycleNext r k := hIsub hx
        have hx1 : x.1.val ≠ 1 := fun h1 ↦
          hxk.elim (fun h ↦ hk (h ▸ h1)) (fun h ↦ kinserCycleNext_mem hr hk (h ▸ h1))
        rw [hv_H x (mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩)]
        refine span_mono ?_ (hvH_W x (mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩))
        rintro _ ⟨ι, hι, rfl⟩; refine ⟨ι, mem_coe.mpr (mem_erase.mpr ⟨?_, Finset.mem_univ _⟩), rfl⟩
        rcases ι with _ | b; · simp
        intro heq; have hbc : b = c + 1 := Option.some.inj heq; rcases hxk with h | h
        · exact hι.2.2 (hbc.trans (congrArg (· + 1)
            ((hcx_iff hx1).mpr (h.trans (kinserCycleEquiv_apply_symm hr hk).symm)).symm))
        · exact hι.2.1 (hbc.trans ((hcx_iff hx1).mpr (h.trans
            (kinserCycleEquiv_apply_symm hr hk ▸ kinserCycleNext_eq_succ hr c))).symm)
      have hle : rk (span K (v_rep '' I)) ≤ Sc.card := (Submodule.finrank_mono hspan_le).trans
        (by rw [← coe_image]; exact (hfin_span (Sc.image e)).trans card_image_le)
      have hSc : Sc.card = r - 1 := (by simp [Sc]); omega
    · obtain ⟨k, hk, hIeq⟩ : ∃ k ∈ kinserCycle r, I = kinserPart r ⟨1, by omega⟩ ∪ kinserPart r k :=
        by_contra fun hall ↦ hc2 fun k hk h ↦ hall ⟨k, hk, h⟩; let c := cEquiv.symm ⟨k, hk⟩
      have hc0 : c ≠ 0 := fun h ↦ hnot.2.1 (by
        have hk0 : k = ⟨0, by omega⟩ := congrArg Subtype.val (cEquiv.symm_apply_eq.mp h)
        rw [hIeq, hk0, Set.union_comm])
      have hck₀ : c ≠ k₀ := fun h ↦ hnot.2.2 (by
        have hki : k = i := congrArg Subtype.val (cEquiv.symm.injective h); rw [hIeq, hki])
      have hSkf_card : (Skf c).card = r - 2 := by simp [Skf, (hsucc_ne c).symm]; omega
      have hgo : ∀ q : V, span K {p, p'} ≤ span K (insert q (e '' (Skf c : Set _))) → False :=
        fun q hqp ↦ by
          have hsp : span K (v_rep '' I) ≤ span K (insert q (e '' (Skf c : Set _))) := by
            refine span_le.mpr ?_; rintro _ ⟨x, hx, rfl⟩
            rcases (hIeq ▸ hx : x ∈ kinserPart r ⟨1, by omega⟩ ∪ kinserPart r k) with hx1 | hxk
            · exact (hy_notH x fun h ↦ (mem_filter.mp h).2 (congrArg Fin.val hx1)).elim
                (· ▸ hqp (by simpa [v_rep] using hf₀_mem))
                (· ▸ hqp (by simpa [v_rep, hy_ne.symm] using hf₁_mem))
            · have hxHk : x ∈ Hk c := mem_coe.mp ((hHk_eq c).symm ▸
                (kinserCycleEquiv_apply_symm hr hk).symm ▸ hxk)
              exact span_mono (Set.subset_insert _ _)
                (hD_Hk c (subset_span ⟨x, hxHk, (hv_H x (mem_filter.mp hxHk).1).symm⟩))
          have h1 : rk _ ≤ (Skf c).card + 1 := (Submodule.finrank_mono hsp).trans
            (by rw [← coe_image]; exact (hfin_ins q _).trans (Nat.succ_le_succ card_image_le))
          omega
      rcases h_arc c hc0 hck₀ with ⟨hcU, hc1U⟩ | ⟨hcW, hc1W⟩
      · exact hgo p <| span_le.mpr <| Set.pair_subset (subset_span (Set.mem_insert _ _))
          (span_mono (Set.subset_insert _ _) (hsub_Sk W c (fun h ↦ (Finset.mem_sdiff.mp h).2 hcU)
            (fun h ↦ (Finset.mem_sdiff.mp h).2 hc1U) hp'EW))
      · exact hgo p' <| span_le.mpr <| Set.pair_subset (span_mono (Set.subset_insert _ _)
          (hsub_Sk U c (Finset.mem_sdiff.mp hcW).2 (Finset.mem_sdiff.mp hc1W).2 hpEU))
          (subset_span (Set.mem_insert _ _))

end KinserPropertiesAndSeparation

end Matroid

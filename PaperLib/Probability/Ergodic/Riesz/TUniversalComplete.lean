/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Ergodic.Riesz.L1Space

import PaperLib.Probability.Ergodic.Riesz.OrthPartition
import Mathlib.Tactic.Positivity

/-!
# $T$-Universal Completeness of $L^1(T)$

Following Kuo, Labuschagne, and Watson (*Conditional expectations on Riesz spaces*, J. Math.
Anal. Appl. 303 (2005), 509–521, Theorem 3.7), a Dedekind complete real Riesz space `E` equipped
with a linear operator `T : E →ₗ[ℝ] E` is *$T$-universally complete* if every nonempty
upwards-directed family `(fᵢ)` in `E⁺` whose `T`-images `(T fᵢ)` are order bounded above in `E`
is itself order bounded above in `E`.

This module defines `PaperLib.VectorLattice.IsTUniversallyComplete` and proves unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that for every conditional Riesz
triple `(E, e, T)`, the extended space `(↥hT.l1Space, hT.extCondExp)` is
`hT.extCondExp`-universally complete
(`PaperLib.VectorLattice.ConditionalRieszTriple.isTUniversallyComplete_l1Space`).

## Main definitions

- `PaperLib.VectorLattice.IsTUniversallyComplete`: predicate expressing that a Dedekind complete
  ordered real vector lattice `(E, T)` satisfies the $T$-universal completeness condition.

## Main results

- `PaperLib.VectorLattice.isTUniversallyComplete_def`,
  `PaperLib.VectorLattice.isTUniversallyComplete_iff`: definitional and logical characterizations
  of `PaperLib.VectorLattice.IsTUniversallyComplete`.
- `PaperLib.VectorLattice.IsTUniversallyComplete.isOrderedAddMonoid`,
  `PaperLib.VectorLattice.IsTUniversallyComplete.posSMulMono`,
  `PaperLib.VectorLattice.IsTUniversallyComplete.isDedekindComplete`,
  `PaperLib.VectorLattice.IsTUniversallyComplete.bddAbove`: projection and accessor theorems for
  `PaperLib.VectorLattice.IsTUniversallyComplete`.
- `PaperLib.VectorLattice.ConditionalRieszTriple.isTUniversallyComplete_l1Space`: for every
  conditional Riesz triple `(E, e, T)`, `(↥hT.l1Space, hT.extCondExp)` is
  `hT.extCondExp`-universally complete (Kuo–Labuschagne–Watson 2005, Theorem 3.7).
- `PaperLib.VectorLattice.isTUniversallyComplete_id_real`,
  `PaperLib.VectorLattice.not_isTUniversallyComplete_zero_real`,
  `PaperLib.VectorLattice.not_isTUniversallyComplete_id_realLexProd`: positive non-vacuity and
  negative separation witnesses.

## References

- W.-C. Kuo, C. C. A. Labuschagne, and B. A. Watson, *Conditional expectations on Riesz spaces*,
  J. Math. Anal. Appl. **303** (2005), 509–521, `doi:10.1016/j.jmaa.2004.08.050`.
- J. J. Grobler, *Jensen's and martingale inequalities in Riesz spaces*, Indag. Math. **25** (2014),
  275–295, `doi:10.1016/j.indag.2013.02.003`.
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006,
  `doi:10.1007/978-1-4020-5008-4`.
- U. Krengel, *Ergodic Theorems*, Walter de Gruyter, 1985, `doi:10.1515/9783110844641`.
* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).

## Tags

vector lattice, Riesz space, conditional expectation, L1 space, universal completeness
-/

public section

open _root_.VectorLattice

namespace PaperLib.VectorLattice

section Definition

universe u

/-- A Dedekind complete real vector lattice `E` equipped with `T : E →ₗ[ℝ] E` is
*$T$-universally complete* if every nonempty upwards-directed family in `E⁺` whose `T`-images are
order bounded above in `E` is itself order bounded above in `E`. -/
@[expose]
def IsTUniversallyComplete (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) : Prop :=
  IsOrderedAddMonoid E ∧ PosSMulMono ℝ E ∧ IsDedekindComplete E ∧
    ∀ {ι : Type u} [Nonempty ι] (f : ι → E),
      (∀ i, 0 ≤ f i) → DirectedOn (· ≤ ·) (Set.range f) →
      BddAbove (Set.range fun i ↦ T (f i)) → BddAbove (Set.range f)

/-- Definitional unfolding of `PaperLib.VectorLattice.IsTUniversallyComplete`. -/
lemma isTUniversallyComplete_def (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) :
    IsTUniversallyComplete.{u, _} E T =
      (IsOrderedAddMonoid E ∧ PosSMulMono ℝ E ∧ IsDedekindComplete E ∧
        ∀ {ι : Type u} [Nonempty ι] (f : ι → E),
          (∀ i, 0 ≤ f i) → DirectedOn (· ≤ ·) (Set.range f) →
          BddAbove (Set.range fun i ↦ T (f i)) → BddAbove (Set.range f)) := rfl

/-- Unfolding characterization of `PaperLib.VectorLattice.IsTUniversallyComplete`. -/
@[grind =]
lemma isTUniversallyComplete_iff {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {T : E →ₗ[ℝ] E} :
    IsTUniversallyComplete.{u, _} E T ↔
      IsOrderedAddMonoid E ∧ PosSMulMono ℝ E ∧ IsDedekindComplete E ∧
        ∀ {ι : Type u} [Nonempty ι] (f : ι → E),
          (∀ i, 0 ≤ f i) → DirectedOn (· ≤ ·) (Set.range f) →
          BddAbove (Set.range fun i ↦ T (f i)) → BddAbove (Set.range f) := Iff.rfl

/-- Addition on a `T`-universally complete vector lattice respects order. -/
theorem IsTUniversallyComplete.isOrderedAddMonoid {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] {T : E →ₗ[ℝ] E} (h : IsTUniversallyComplete.{u, _} E T) :
    IsOrderedAddMonoid E :=
  h.1

/-- Nonnegative scalar multiplication on a `T`-universally complete vector lattice respects
order. -/
theorem IsTUniversallyComplete.posSMulMono {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] {T : E →ₗ[ℝ] E} (h : IsTUniversallyComplete.{u, _} E T) :
    PosSMulMono ℝ E :=
  h.2.1

/-- A `T`-universally complete vector lattice is Dedekind complete. -/
theorem IsTUniversallyComplete.isDedekindComplete {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] {T : E →ₗ[ℝ] E} (h : IsTUniversallyComplete.{u, _} E T) :
    IsDedekindComplete E :=
  h.2.2.1

/-- A nonempty upwards-directed family in `E⁺` whose `T`-images are bounded above is itself bounded
above in `E`. -/
theorem IsTUniversallyComplete.bddAbove {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] {T : E →ₗ[ℝ] E} (h : IsTUniversallyComplete.{u, _} E T) {ι : Type u}
    [Nonempty ι] (f : ι → E) (hf0 : ∀ i, 0 ≤ f i) (hdir : DirectedOn (· ≤ ·) (Set.range f))
    (hbdd : BddAbove (Set.range fun i ↦ T (f i))) : BddAbove (Set.range f) :=
  h.2.2.2 f hf0 hdir hbdd

end Definition

section Helpers

private lemma disjoint_of_le_of_nonneg {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {a b a' b' : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') (hd : Disjoint a' b') : Disjoint a b :=
  disjoint_of_abs_le_left (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans haa)])
    (disjoint_of_abs_le_right (by rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hbb)]) hd)

private lemma disjoint_of_mem_principalBand {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {a b y : X}
    (hy : y ∈ principalBand a) (hab : Disjoint a b) : Disjoint y b :=
  ((principalBand_le_iff (isBand_disjointComplementSubmodule {b})).mpr
    fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hab) hy b (Set.mem_singleton b)

private lemma principalBandProj_posPart_self {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X] (x : X) :
    principalBandProj (x⁺) x = x⁺ := by
  rw [principalBandProj_def]
  have hBx := IsDedekindComplete.hasProjectionProperty
    ‹IsDedekindComplete X› _ (isBand_principalBand (x⁺))
  have hpos : bandProj (principalBand (x⁺)) hBx (x⁺) = x⁺ :=
    (bandProj_eq_self_iff hBx).mpr (mem_principalBand_self (x⁺))
  have hneg : bandProj (principalBand (x⁺)) hBx (x⁻) = 0 :=
    (bandProj_eq_zero_iff hBx).mpr fun y hy ↦
      (disjoint_of_mem_principalBand hy (disjoint_posPart_negPart x)).symm
  conv_lhs => arg 2; rw [← posPart_sub_negPart x]
  rw [map_sub, hpos, hneg, sub_zero]

private lemma nsmul_compOf_posPart_sub_le {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e u : X} (hu : 0 ≤ u) (n : ℕ) :
    (n : ℝ) • compOf e ((u - (n : ℝ) • e)⁺) ≤ u := by
  set a := (u - (n : ℝ) • e)⁺
  have hproj_nonneg : 0 ≤ principalBandProj a (u - (n : ℝ) • e) := by
    rw [principalBandProj_posPart_self]
    exact posPart_nonneg _
  rw [map_sub, sub_nonneg] at hproj_nonneg
  have hleft : principalBandProj a ((n : ℝ) • e) = (n : ℝ) • compOf e a := by
    rw [map_smul, compOf_def]
  exact hleft ▸ hproj_nonneg.trans (bandProj_le (principalBand a) _ hu)

private lemma principalBandProj_le_of_disjoint_posPart_sub {X : Type*} [AddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e u p : X} (hp : IsFragment p e) (c : ℝ) (hdisj : Disjoint p ((u - c • e)⁺)) :
    principalBandProj p u ≤ c • p := by
  have hproj_pos_zero : principalBandProj p ((u - c • e)⁺) = 0 := by
    rw [principalBandProj_def]
    exact (bandProj_eq_zero_iff _).mpr fun y hy ↦
      (disjoint_of_mem_principalBand hy hdisj).symm
  have hproj_sub : principalBandProj p (u - c • e) ≤ 0 :=
    hproj_pos_zero ▸ bandProj_mono (principalBand p) _ le_sup_left
  rw [map_sub, map_smul, sub_nonpos] at hproj_sub
  have hpe : principalBandProj p e = p := by
    rw [← compOf_def, compOf_eq_self_of_isFragment hp]
  rwa [hpe] at hproj_sub

private lemma disjoint_compl_of_compOf_le {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e a q : X} (he : 0 ≤ e) (ha : 0 ≤ a) (hq : IsFragment q e) (hle : compOf e a ≤ q) :
    Disjoint (e - q) a := by
  have hqe : q ≤ e := (hq.nonneg_of_nonneg he).2
  have heq0 : 0 ≤ e - q := sub_nonneg.mpr hqe
  rw [disjoint_iff_of_nonneg heq0 ha]
  have hdisj_comp : Disjoint (e - q) (compOf e a) :=
    disjoint_of_le_of_nonneg heq0 (compOf_nonneg he a) le_rfl hle hq.symm
  have hinf_comp : (e - q) ⊓ compOf e a = 0 :=
    (disjoint_iff_of_nonneg heq0 (compOf_nonneg he a)).mp hdisj_comp
  have hlub_a := isLUB_inf_nsmul_compOf he ha
  have hle1 : (e - q) ⊓ a ≤ (e - q) ⊓ (e ⊓ (1 • a)) := by
    rw [one_nsmul]
    exact le_inf inf_le_left
      (le_inf (inf_le_left.trans (sub_le_self e (hq.nonneg_of_nonneg he).1)) inf_le_right)
  have hle2 : (e - q) ⊓ (e ⊓ (1 • a)) ≤ (e - q) ⊓ compOf e a :=
    inf_le_inf_left _ (hlub_a.1 ⟨1, rfl⟩)
  exact le_antisymm (hle1.trans (hle2.trans_eq hinf_comp)) (le_inf heq0 ha)

private lemma isLUB_telescoping_of_inf_eq_zero {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {e : X} (he : 0 ≤ e)
    {q : ℕ → X} (hq_frag : ∀ n, IsFragment (q n) e) (hq_anti : Antitone q)
    (hqInf_glb : IsGLB (Set.range q) 0) :
    IsLUB (Set.range fun n : ℕ ↦ Nat.casesOn n (e - q 0) (fun k ↦ q k - q (k + 1))) e := by
  let p : ℕ → X := fun n ↦ Nat.casesOn n (e - q 0) (fun k ↦ q k - q (k + 1))
  have hp_frag : ∀ n, IsFragment (p n) e := fun n ↦ by
    rcases n with _ | k
    · exact (isFragment_self e).sdiff_mem he (hq_frag 0) ((hq_frag 0).nonneg_of_nonneg he).2
    · exact (hq_frag k).sdiff_mem he (hq_frag (k + 1)) (hq_anti (Nat.le_succ k))
  refine ⟨by rintro _ ⟨n, rfl⟩; exact ((hp_frag n).nonneg_of_nonneg he).2, fun w hw ↦ ?_⟩
  have hpartial : ∀ n : ℕ, e - q n ≤ w := fun n ↦ by
    induction n with
    | zero => exact hw ⟨0, rfl⟩
    | succ k ih =>
      have hqk0 : 0 ≤ e - q k := sub_nonneg.mpr ((hq_frag k).nonneg_of_nonneg he).2
      have hpk10 : 0 ≤ p (k + 1) := ((hp_frag (k + 1)).nonneg_of_nonneg he).1
      have hdisj : Disjoint (e - q k) (p (k + 1)) :=
        disjoint_of_le_of_nonneg hqk0 hpk10 le_rfl
          (sub_le_self _ ((hq_frag (k + 1)).nonneg_of_nonneg he).1) (hq_frag k).symm
      have hsum : e - q (k + 1) = (e - q k) ⊔ p (k + 1) := by
        have h1 : e - q (k + 1) = (e - q k) + p (k + 1) := by dsimp only [p]; abel
        rw [h1, add_eq_sup_of_disjoint_of_nonneg hqk0 hpk10 hdisj]
      rw [hsum]
      exact sup_le ih (hw ⟨k + 1, rfl⟩)
  have hlb_q : e - w ∈ lowerBounds (Set.range q) := by
    rintro _ ⟨n, rfl⟩
    exact sub_le_comm.mp (hpartial n)
  exact sub_nonpos.mp (hqInf_glb.2 hlb_q)

private lemma telescoping_orthPartition_of_inf_eq_zero {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {e : X} (he : 0 ≤ e)
    {q : ℕ → X} (hq_frag : ∀ n, IsFragment (q n) e) (hq_anti : Antitone q)
    (hqInf_glb : IsGLB (Set.range q) 0) :
    ∃ P : CountableOrthPartition e,
      P.seq = (fun n ↦ Nat.casesOn n (e - q 0) (fun k ↦ q k - q (k + 1))) := by
  let p : ℕ → X := fun n ↦ Nat.casesOn n (e - q 0) (fun k ↦ q k - q (k + 1))
  have hp_frag : ∀ n, IsFragment (p n) e := fun n ↦ by
    rcases n with _ | k
    · exact (isFragment_self e).sdiff_mem he (hq_frag 0) ((hq_frag 0).nonneg_of_nonneg he).2
    · exact (hq_frag k).sdiff_mem he (hq_frag (k + 1)) (hq_anti (Nat.le_succ k))
  have hp_disj : ∀ m n, m ≠ n → Disjoint (p m) (p n) := by
    suffices hlt : ∀ m n, m < n → Disjoint (p m) (p n) by
      intro m n hmn
      rcases lt_trichotomy m n with h | rfl | h
      · exact hlt m n h
      · exact absurd rfl hmn
      · exact (hlt n m h).symm
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have hpm_le : p m ≤ e - q m := by
      rcases m with _ | m'
      · exact le_rfl
      · exact sub_le_sub_right ((hq_frag m').nonneg_of_nonneg he).2 _
    have hpn_le : p (m + k + 1) ≤ q m :=
      (sub_le_self _ ((hq_frag (m + k + 1)).nonneg_of_nonneg he).1).trans
        (hq_anti (Nat.le_add_right m k))
    exact disjoint_of_le_of_nonneg ((hp_frag m).nonneg_of_nonneg he).1
      ((hp_frag (m + k + 1)).nonneg_of_nonneg he).1 hpm_le hpn_le (hq_frag m).symm
  exact ⟨{ seq := p, isFragment := hp_frag, pairwiseDisjoint := hp_disj
           isLUB_range := isLUB_telescoping_of_inf_eq_zero he hq_frag hq_anti hqInf_glb }, rfl⟩

end Helpers

section TUniversalTheorem

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

private lemma exceedance_inf_eq_zero {ι : Type*} [Nonempty ι]
    (hT : ConditionalRieszTriple E e T) {u : ι → UniversalCompletion e hT.nonneg_unit}
    (hu0 : ∀ i, 0 ≤ u i) (hu_mem : ∀ i, u i ∈ hT.l1Cone)
    (hu_dir : DirectedOn (· ≤ ·) (Set.range u))
    {y : UniversalCompletion e hT.nonneg_unit} (hy0 : 0 ≤ y)
    (hTy_bound : ∀ i, hT.extCondExpPos (u i) ≤ y) :
    let exc : ℕ → ι → UniversalCompletion e hT.nonneg_unit := fun n i ↦
      compOf 1 ((u i - ((n + 1 : ℕ) : ℝ) • (1 : UniversalCompletion e hT.nonneg_unit))⁺)
    let q : ℕ → UniversalCompletion e hT.nonneg_unit := fun n ↦ latticeSup (Set.range (exc n))
    (∀ n, IsLUB (Set.range (exc n)) (q n)) ∧ (∀ n, IsFragment (q n) 1) ∧ Antitone q ∧
      IsGLB (Set.range q) 0 := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e hT.nonneg_unit) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have hunit0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1 := by
    rw [← univEmbed_unit e]; exact (isLatticeHom_univEmbed e).nonneg_of_nonneg hT.nonneg_unit
  have h1_mem : (1 : UniversalCompletion e hT.nonneg_unit) ∈ hT.l1Cone := by
    rw [← univEmbed_unit e]; exact hT.univEmbed_mem_l1Cone hT.nonneg_unit
  intro exc q
  have hexc_frag : ∀ n i, IsFragment (exc n i) 1 := fun _ _ ↦ isFragment_compOf 1 _
  have hq_lub : ∀ n, IsLUB (Set.range (exc n)) (q n) := fun n ↦
    isLUB_latticeSup (IsDedekindComplete.exists_isLUB (Set.range_nonempty _)
      ⟨1, by rintro _ ⟨i, rfl⟩; exact compOf_le hunit0 _⟩)
  have hq_frag : ∀ n, IsFragment (q n) 1 := fun n ↦
    IsFragment.of_isLUB hunit0 (Set.range_nonempty _) (by rintro _ ⟨i, rfl⟩; exact hexc_frag n i)
      (hq_lub n)
  have hq_anti : Antitone q := by
    refine antitone_nat_of_succ_le fun n ↦ (hq_lub (n + 1)).2 ?_
    rintro _ ⟨i, rfl⟩
    refine (compOf_mono hunit0 (posPart_nonneg _) ?_).trans ((hq_lub n).1 ⟨i, rfl⟩)
    refine sup_le_sup_right (sub_le_sub_left ?_ _) 0
    exact smul_le_smul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) hunit0
  have hq_mem : ∀ n, q n ∈ hT.l1Cone := fun n ↦
    hT.mem_l1Cone_of_nonneg_of_le
      ((hq_frag n).nonneg_of_nonneg hunit0).1 ((hq_frag n).nonneg_of_nonneg hunit0).2 h1_mem
  have hq_markov : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) • hT.extCondExpPos (q n) ≤ y := fun n ↦ by
    have hexc_dir : DirectedOn (· ≤ ·) (Set.range (exc n)) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      obtain ⟨_, ⟨k, rfl⟩, hik, hjk⟩ := hu_dir (u i) ⟨i, rfl⟩ (u j) ⟨j, rfl⟩
      exact ⟨exc n k, ⟨k, rfl⟩,
        compOf_mono hunit0 (posPart_nonneg _) (sup_le_sup_right (sub_le_sub_right hik _) 0),
        compOf_mono hunit0 (posPart_nonneg _) (sup_le_sup_right (sub_le_sub_right hjk _) 0)⟩
    have hexc_mem : ∀ i, exc n i ∈ hT.l1Cone := fun i ↦
      hT.mem_l1Cone_of_nonneg_of_le
        ((hexc_frag n i).nonneg_of_nonneg hunit0).1
        ((hexc_frag n i).nonneg_of_nonneg hunit0).2 h1_mem
    have hconv := (hT.extCondExpPos_orderContinuous_below hexc_dir hexc_mem (hq_lub n)
      ⟨hT.extCondExpPos 1, by
        rintro _ ⟨i, rfl⟩
        exact hT.extCondExpPos_mono ((hexc_frag n i).nonneg_of_nonneg hunit0).1
          ((hexc_frag n i).nonneg_of_nonneg hunit0).2 h1_mem⟩).2
    refine (isLUB_image_smul_of_nonneg
      (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity) (Set.range_nonempty _) hconv).2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hT_mark := hT.extCondExpPos_mono
      (smul_nonneg (by positivity) ((hexc_frag n i).nonneg_of_nonneg hunit0).1)
      (nsmul_compOf_posPart_sub_le (e := 1) (hu0 i) (n + 1)) (hu_mem i)
    have hsmul := (hT.extCondExpPos_smul
      (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity) (hexc_mem i)).2
    exact (hsmul ▸ hT_mark).trans (hTy_bound i)
  set qInf := latticeInf (Set.range q)
  have hqInf_glb : IsGLB (Set.range q) qInf :=
    isGLB_latticeInf (IsDedekindComplete.exists_isGLB (Set.range_nonempty q)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact ((hq_frag n).nonneg_of_nonneg hunit0).1⟩)
  have hqInf0 : 0 ≤ qInf :=
    hqInf_glb.2 (by rintro _ ⟨n, rfl⟩; exact ((hq_frag n).nonneg_of_nonneg hunit0).1)
  have hqInf_mem : qInf ∈ hT.l1Cone :=
    hT.mem_l1Cone_of_nonneg_of_le hqInf0 (hqInf_glb.1 ⟨0, rfl⟩) (hq_mem 0)
  have hTqInf_zero : hT.extCondExpPos qInf = 0 := by
    refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      (hT.extCondExpPos_nonneg hqInf_mem) hy0 fun n ↦ ?_
    have h1 := hT.extCondExpPos_mono hqInf0 (hqInf_glb.1 ⟨n, rfl⟩) (hq_mem n)
    have h2 : (n : ℝ) • hT.extCondExpPos qInf ≤ ((n + 1 : ℕ) : ℝ) • hT.extCondExpPos (q n) :=
      calc (n : ℝ) • hT.extCondExpPos qInf
          ≤ ((n + 1 : ℕ) : ℝ) • hT.extCondExpPos qInf :=
            smul_le_smul_of_nonneg_right (by exact_mod_cast Nat.le_succ n)
              (hT.extCondExpPos_nonneg hqInf_mem)
        _ ≤ ((n + 1 : ℕ) : ℝ) • hT.extCondExpPos (q n) :=
            smul_le_smul_of_nonneg_left h1 (by positivity)
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact h2.trans (hq_markov n)
  have hqInf_eq_zero : qInf = 0 := (hT.extCondExpPos_eq_zero_iff hqInf_mem).mp hTqInf_zero
  exact ⟨hq_lub, hq_frag, hq_anti, hqInf_eq_zero ▸ hqInf_glb⟩

/-- For every conditional Riesz triple `(E, e, T)`, the extended space
`(↥hT.l1Space, hT.extCondExp)` is `hT.extCondExp`-universally complete
(Kuo–Labuschagne–Watson 2005, Theorem 3.7). -/
theorem ConditionalRieszTriple.isTUniversallyComplete_l1Space
    (hT : ConditionalRieszTriple E e T) :
    IsTUniversallyComplete ↥hT.l1Space hT.extCondExp := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  have hunit0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1 := by
    rw [← univEmbed_unit e]; exact (isLatticeHom_univEmbed e).nonneg_of_nonneg hT.nonneg_unit
  have hwunit1 : IsWeakOrderUnit (1 : UniversalCompletion e hT.nonneg_unit) :=
    instIsWeakOrderUnitOneUniversalCompletion
  refine ⟨inferInstance, inferInstance,
    ConditionalRieszTriple.instIsDedekindCompleteL1Space hT, ?_⟩
  intro ι _ f hf0 hdir hbdd
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨b₀, hb₀⟩ := hbdd
  let u : ι → UniversalCompletion e hT.nonneg_unit := fun i ↦ (f i).val
  have hu0 : ∀ i, 0 ≤ u i := fun i ↦ hf0 i
  have hu_mem : ∀ i, u i ∈ hT.l1Cone := fun i ↦ by
    have h2 := (f i).property
    rw [ConditionalRieszTriple.mem_l1Space_iff, abs_of_nonneg (hu0 i)] at h2
    exact h2
  have hu_dir : DirectedOn (· ≤ ·) (Set.range u) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨_, ⟨k, rfl⟩, hik, hjk⟩ := hdir (f i) ⟨i, rfl⟩ (f j) ⟨j, rfl⟩
    exact ⟨u k, ⟨k, rfl⟩, hik, hjk⟩
  -- Step 1: Uniform upper bound `y ∈ (E^u)⁺` on `hT.extCondExpPos (u i)`.
  set y := hT.extCondExpPos |b₀.val|
  have hy0 : 0 ≤ y := hT.extCondExpPos_nonneg b₀.property
  have hTy_bound : ∀ i : ι, hT.extCondExpPos (u i) ≤ y := fun i ↦ by
    have h1 : (hT.extCondExp (f i)).val ≤ b₀.val := hb₀ ⟨i, rfl⟩
    rw [hT.extCondExp_of_nonneg (hf0 i)] at h1
    have hmono := hT.extCondExpPos_mono (hT.extCondExpPos_nonneg (hu_mem i))
      (h1.trans (le_abs_self b₀.val)) b₀.property
    rwa [hT.extCondExpPos_idem (hu_mem i)] at hmono
  -- Step 2: Exceedance fragments `q n` decrease to `0`, giving a countable orthogonal partition.
  let exc : ℕ → ι → UniversalCompletion e hT.nonneg_unit := fun n i ↦
    compOf 1 ((u i - ((n + 1 : ℕ) : ℝ) • (1 : UniversalCompletion e hT.nonneg_unit))⁺)
  let q : ℕ → UniversalCompletion e hT.nonneg_unit := fun n ↦ latticeSup (Set.range (exc n))
  obtain ⟨hq_lub, hq_frag, hq_anti, hqInf_glb⟩ :=
    exceedance_inf_eq_zero hT hu0 hu_mem hu_dir hy0 hTy_bound
  obtain ⟨P, hP_seq⟩ :=
    telescoping_orthPartition_of_inf_eq_zero hunit0 hq_frag hq_anti hqInf_glb
  -- Step 3: On each `P.seq n`, `principalBandProj (P.seq n) (u i) ≤ (n+1) • P.seq n`, so lateral
  -- completeness bounds `u` in `UniversalCompletion`, and order continuity places `sup u` in
  -- `L¹(T)`.
  have hproj_bound : ∀ (n : ℕ) (i : ι),
      principalBandProj (P.seq n) (u i) ≤ ((n + 1 : ℕ) : ℝ) • P.seq n := fun n i ↦ by
    refine principalBandProj_le_of_disjoint_posPart_sub (P.isFragment n) ((n + 1 : ℕ) : ℝ) ?_
    have hle_compl : P.seq n ≤ 1 - q n := by
      rw [hP_seq]
      rcases n with _ | k
      · exact le_rfl
      · exact sub_le_sub_right ((hq_frag k).nonneg_of_nonneg hunit0).2 _
    exact disjoint_of_le_of_nonneg (P.nonneg hunit0 n) (posPart_nonneg _) hle_compl le_rfl
      (disjoint_compl_of_compOf_le hunit0 (posPart_nonneg _) (hq_frag n) ((hq_lub n).1 ⟨i, rfl⟩))
  let sec : ℕ → UniversalCompletion e hT.nonneg_unit :=
    fun n ↦ ((n + 1 : ℕ) : ℝ) • P.seq n
  have hsec0 : ∀ n, 0 ≤ sec n := fun n ↦ smul_nonneg (by positivity) (P.nonneg hunit0 n)
  have hsec_disj : (Set.range sec).Pairwise Disjoint := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    exact disjoint_smul_left ((m + 1 : ℕ) : ℝ)
      (disjoint_smul_right ((n + 1 : ℕ) : ℝ)
        (P.pairwiseDisjoint m n fun h ↦ hne (congrArg sec h)))
  obtain ⟨u_lat, hu_lat⟩ := isLaterallyComplete_universalCompletion
    (Set.range sec) (Set.range_nonempty sec) (by rintro _ ⟨n, rfl⟩; exact hsec0 n) hsec_disj
  have hu_bdd_eu : BddAbove (Set.range u) := by
    refine ⟨u_lat, by
      rintro _ ⟨i, rfl⟩
      rw [← hwunit1.principalBandProj_self (u i)]
      exact (isLUB_principalBandProj_of_nonneg hunit0 P (hu0 i)).2
        (by rintro _ ⟨n, rfl⟩; exact (hproj_bound n i).trans (hu_lat.1 ⟨n, rfl⟩))⟩
  set u_sup := latticeSup (Set.range u)
  have hu_sup_lub : IsLUB (Set.range u) u_sup :=
    isLUB_latticeSup (IsDedekindComplete.exists_isLUB (Set.range_nonempty u) hu_bdd_eu)
  have hu_sup0 : 0 ≤ u_sup := (hu0 i₀).trans (hu_sup_lub.1 ⟨i₀, rfl⟩)
  have hf_sup_mem : u_sup ∈ hT.l1Space := by
    rw [ConditionalRieszTriple.mem_l1Space_iff, abs_of_nonneg hu_sup0]
    exact (hT.extCondExpPos_orderContinuous_below hu_dir hu_mem hu_sup_lub
      ⟨y, by rintro _ ⟨i, rfl⟩; exact hTy_bound i⟩).1
  exact ⟨⟨u_sup, hf_sup_mem⟩, fun _ ⟨i, hi⟩ ↦ hi ▸ hu_sup_lub.1 ⟨i, rfl⟩⟩

/-- Positive witness: `(ℝ, id)` is `id`-universally complete. -/
theorem isTUniversallyComplete_id_real.{u} :
    IsTUniversallyComplete.{u} ℝ (LinearMap.id : ℝ →ₗ[ℝ] ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ _ _ h ↦ h⟩

/-- Negative separation witness: `(ℝ, 0)` is not `0`-universally complete (since the unbounded
nonnegative sequence `n ↦ (n : ℝ)` lifted to any universe has bounded `0`-image `{0}`). -/
theorem not_isTUniversallyComplete_zero_real.{u} :
    ¬ IsTUniversallyComplete.{u} ℝ (0 : ℝ →ₗ[ℝ] ℝ) := fun h ↦ by
  obtain ⟨M, hM⟩ := h.bddAbove (fun n : ULift.{u} ℕ ↦ (n.down : ℝ))
    (fun n ↦ Nat.cast_nonneg n.down)
    (by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨((max m.down n.down : ℕ) : ℝ), ⟨ULift.up (max m.down n.down), rfl⟩,
        Nat.cast_le.mpr (le_max_left m.down n.down),
        Nat.cast_le.mpr (le_max_right m.down n.down)⟩)
    ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  exact not_lt_of_ge (hM ⟨ULift.up k, rfl⟩) hk

/-- Negative separation witness: the lexicographic product `ℝ ×ₗ ℝ` with the identity operator is
not `id`-universally complete because `ℝ ×ₗ ℝ` is not Dedekind complete. -/
theorem not_isTUniversallyComplete_id_realLexProd.{u} :
    ¬ IsTUniversallyComplete.{u} (ℝ ×ₗ ℝ) (LinearMap.id : (ℝ ×ₗ ℝ) →ₗ[ℝ] (ℝ ×ₗ ℝ)) := fun h ↦
  not_isDedekindComplete_realLexProd h.isDedekindComplete

end TUniversalTheorem

end PaperLib.VectorLattice

end

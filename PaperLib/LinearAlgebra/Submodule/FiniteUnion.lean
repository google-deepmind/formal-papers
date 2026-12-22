module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite Unions of Proper Submodules Over Infinite Division Rings

A vector space (or left module) over an infinite division ring—in particular, over any infinite
field—cannot be written as the union of finitely many proper submodules. Consequently, if a finite
union of submodules equals the ambient module, at least one summand must be the top submodule `⊤`.

The proof proceeds by induction on the finite family: given a vector `v` avoiding the remaining
submodules and a vector `w` outside the leading submodule `U`, each affine shift `v + c • w`
(`c ≠ 0`) avoids `U`, while every other submodule `U_i` contains `v + c • w` for at most one
scalar `c`; since the scalar division ring is infinite, an avoiding scalar `c ≠ 0` exists. No
finite-dimensionality hypothesis is required.

## Main declarations

* `Submodule.exists_notMem_of_finset_ne_top`, `Submodule.exists_notMem_of_ne_top`,
  `Submodule.exists_notMem_of_finite_ne_top`: existence of a vector outside every submodule in a
  finite family (or finite set) of proper submodules over an infinite division ring.
* `Submodule.eq_top_of_biUnion_eq_univ`, `Submodule.eq_top_of_iUnion_eq_univ`,
  `Submodule.eq_top_mem_of_sUnion_eq_univ`: if a finite union of submodules covers the ambient
  module over an infinite division ring, one of the submodules equals `⊤`.
* `Submodule.exists_notMem_lines_rat`: non-vacuity witness on `ℚ × ℚ` for two proper coordinate
  hyperplanes.
* `Submodule.iUnion_proper_eq_univ_zmod_two`: sharpness witness over the finite field `ZMod 2`,
  showing that `ZMod 2 × ZMod 2` is the union of three proper one-dimensional subspaces.

## References

* Martin Brandenburg, *A simple proof of the fundamental theorem of Galois theory*,
  arXiv:2211.07508 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Submodule

section FiniteUnion

variable {K V : Type*} [DivisionRing K] [Infinite K] [AddCommGroup V] [Module K V]

omit [Infinite K] in
private lemma subsingleton_add_smul_mem {U : Submodule K V} {v w : V} (hv : v ∉ U) :
    Set.Subsingleton {c : K | v + c • w ∈ U} := by
  intro c₁ hc₁ c₂ hc₂
  by_contra hne
  have hsub : (c₁ - c₂) • w ∈ U := by
    rw [sub_smul]
    simpa [add_sub_add_left_eq_sub] using U.sub_mem hc₁ hc₂
  have hw : w ∈ U := by
    have hinv : (c₁ - c₂)⁻¹ • ((c₁ - c₂) • w) ∈ U := U.smul_mem (c₁ - c₂)⁻¹ hsub
    rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hinv
  exact hv (by simpa [add_sub_cancel_right] using U.sub_mem hc₁ (U.smul_mem c₁ hw))

/-- A finite `Finset`-indexed family of proper submodules of a left module over an infinite
division ring cannot cover the ambient module: there exists a vector avoiding every submodule in the
family. -/
theorem exists_notMem_of_finset_ne_top {ι : Type*} (s : Finset ι) {U : ι → Submodule K V}
    (hU : ∀ i ∈ s, U i ≠ ⊤) : ∃ v : V, ∀ i ∈ s, v ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨v, hv⟩ := ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    by_cases hva : v ∈ U a
    · obtain ⟨w, -, hw⟩ :=
        exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr (hU a (Finset.mem_insert_self a s)))
      let bad : Set K := insert 0 (⋃ i ∈ s, {c : K | v + c • w ∈ U i})
      have hbad_fin : bad.Finite :=
        (s.finite_toSet.biUnion fun i hi ↦
          (subsingleton_add_smul_mem (hv i hi)).finite).insert 0
      obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
      have hc0 : c ≠ 0 := fun h0 ↦ hc.2 (by simp [bad, h0])
      refine ⟨v + c • w, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · intro hmem
        have hcw : c • w ∈ U i := by
          simpa [add_sub_cancel_left] using (U i).sub_mem hmem hva
        have hw' : w ∈ U i := by
          have hinv := (U i).smul_mem c⁻¹ hcw
          rwa [inv_smul_smul₀ hc0] at hinv
        exact hw hw'
      · intro hmem
        exact hc.2 (Set.mem_insert_of_mem 0 (Set.mem_biUnion his hmem))
    · exact ⟨v, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hva
        · exact hv i his⟩

/-- A finite family of proper submodules of a left module over an infinite division ring cannot
cover the ambient module. -/
theorem exists_notMem_of_ne_top {ι : Type*} [Finite ι] {U : ι → Submodule K V}
    (hU : ∀ i, U i ≠ ⊤) : ∃ v : V, ∀ i, v ∉ U i := by
  classical
  cases nonempty_fintype ι
  obtain ⟨v, hv⟩ := exists_notMem_of_finset_ne_top Finset.univ fun i _ ↦ hU i
  exact ⟨v, fun i ↦ hv i (Finset.mem_univ i)⟩

/-- A finite set of proper submodules of a left module over an infinite division ring cannot cover
the ambient module. -/
theorem exists_notMem_of_finite_ne_top {S : Set (Submodule K V)} (hfin : S.Finite)
    (hproper : ∀ U ∈ S, U ≠ ⊤) : ∃ v : V, ∀ U ∈ S, v ∉ U := by
  obtain ⟨v, hv⟩ := exists_notMem_of_finset_ne_top hfin.toFinset fun U hU ↦
    hproper U (hfin.mem_toFinset.mp hU)
  exact ⟨v, fun U hU ↦ hv U (hfin.mem_toFinset.mpr hU)⟩

/-- If a `Finset`-indexed union of submodules of a left module over an infinite division ring equals
the whole module, then at least one of the submodules equals `⊤`. -/
theorem eq_top_of_biUnion_eq_univ {ι : Type*} (s : Finset ι) {U : ι → Submodule K V}
    (hcov : (⋃ i ∈ s, (U i : Set V)) = Set.univ) : ∃ i ∈ s, U i = ⊤ := by
  by_contra! hne
  obtain ⟨v, hv⟩ := exists_notMem_of_finset_ne_top s hne
  have hmem : v ∈ ⋃ i ∈ s, (U i : Set V) := hcov ▸ Set.mem_univ v
  rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, hvi⟩
  exact hv i hi hvi

/-- If a finite union of submodules of a left module over an infinite division ring equals the
whole module, then at least one of the submodules equals `⊤`. -/
theorem eq_top_of_iUnion_eq_univ {ι : Type*} [Finite ι] {U : ι → Submodule K V}
    (hcov : (⋃ i, (U i : Set V)) = Set.univ) : ∃ i, U i = ⊤ := by
  by_contra! hne
  obtain ⟨v, hv⟩ := exists_notMem_of_ne_top hne
  have hmem : v ∈ ⋃ i, (U i : Set V) := hcov ▸ Set.mem_univ v
  rcases Set.mem_iUnion.mp hmem with ⟨i, hvi⟩
  exact hv i hvi

/-- If a finite collection `S` of submodules of a left module over an infinite division ring has
set-theoretic union equal to `Set.univ`, then `⊤ ∈ S`. -/
theorem eq_top_mem_of_sUnion_eq_univ {S : Set (Submodule K V)} (hfin : S.Finite)
    (hcov : (⋃ U ∈ S, (U : Set V)) = Set.univ) : ⊤ ∈ S := by
  by_contra htop
  obtain ⟨v, hv⟩ := exists_notMem_of_finite_ne_top hfin fun U hU hUtop ↦ htop (hUtop ▸ hU)
  have hmem : v ∈ ⋃ U ∈ S, (U : Set V) := hcov ▸ Set.mem_univ v
  rcases Set.mem_iUnion₂.mp hmem with ⟨U, hU, hvU⟩
  exact hv U hU hvU

end FiniteUnion

section Witnesses

/-- Non-vacuity witness on `ℚ × ℚ`: the coordinate hyperplanes `ker fst` and `ker snd` are proper
submodules whose union avoids `(1, 1)`. -/
theorem exists_notMem_lines_rat :
    let U : Bool → Submodule ℚ (ℚ × ℚ) :=
      fun b ↦ cond b (LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)) (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ))
    (∀ b, U b ≠ ⊤) ∧ (⋃ b, (U b : Set (ℚ × ℚ))) ≠ Set.univ ∧
      ∃ v : ℚ × ℚ, ∀ b, v ∉ U b := by
  let U : Bool → Submodule ℚ (ℚ × ℚ) :=
    fun b ↦ cond b (LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)) (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ))
  have hproper : ∀ b, U b ≠ ⊤ := by
    intro b htop
    cases b
    · have hmem : ((0, 1) : ℚ × ℚ) ∈ U false := htop ▸ Submodule.mem_top
      have hzero : (1 : ℚ) = 0 := hmem
      norm_num at hzero
    · have hmem : ((1, 0) : ℚ × ℚ) ∈ U true := htop ▸ Submodule.mem_top
      have hzero : (1 : ℚ) = 0 := hmem
      norm_num at hzero
  obtain ⟨v, hv⟩ := exists_notMem_of_ne_top hproper
  refine ⟨hproper, fun hcov ↦ ?_, v, hv⟩
  obtain ⟨b, hb⟩ := eq_top_of_iUnion_eq_univ hcov
  exact hproper b hb

/-- Sharpness witness against dropping `[Infinite K]`: over the finite field `ZMod 2`, the
vector space `ZMod 2 × ZMod 2` is the union of its three proper one-dimensional subspaces. -/
theorem iUnion_proper_eq_univ_zmod_two :
    let U : Fin 3 → Submodule (ZMod 2) (ZMod 2 × ZMod 2) := fun i ↦
      if i = 0 then LinearMap.ker (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
      else if i = 1 then LinearMap.ker (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
      else LinearMap.ker
        (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) - LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
    (∀ i, U i ≠ ⊤) ∧ (⋃ i, (U i : Set (ZMod 2 × ZMod 2))) = Set.univ := by
  let U : Fin 3 → Submodule (ZMod 2) (ZMod 2 × ZMod 2) := fun i ↦
    if i = 0 then LinearMap.ker (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
    else if i = 1 then LinearMap.ker (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
    else LinearMap.ker
      (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2) - LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
  refine ⟨fun i htop ↦ ?_, Set.eq_univ_iff_forall.mpr fun p ↦ Set.mem_iUnion.mpr ?_⟩
  · fin_cases i
    · change U 0 = ⊤ at htop
      have hmem : ((1, 0) : ZMod 2 × ZMod 2) ∈ U 0 := htop ▸ Submodule.mem_top
      simp [U] at hmem
    · change U 1 = ⊤ at htop
      have hmem : ((0, 1) : ZMod 2 × ZMod 2) ∈ U 1 := htop ▸ Submodule.mem_top
      simp [U] at hmem
    · change U 2 = ⊤ at htop
      have hmem : ((1, 0) : ZMod 2 × ZMod 2) ∈ U 2 := htop ▸ Submodule.mem_top
      simp [U] at hmem
  · rcases p with ⟨x, y⟩
    fin_cases x <;> fin_cases y
    · exact ⟨0, show (0 : ZMod 2) = 0 from rfl⟩
    · exact ⟨0, show (0 : ZMod 2) = 0 from rfl⟩
    · exact ⟨1, show (0 : ZMod 2) = 0 from rfl⟩
    · exact ⟨2, show (1 : ZMod 2) - 1 = 0 from sub_self 1⟩

end Witnesses

end Submodule

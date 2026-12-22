module

public import PaperLib.InformationTheory.GeneralizedHammingWeight.Hierarchy
public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases

/-!
# Projective Subspace and Generator-Matrix Column Characterization of Generalized Hamming Weights

This module proves the projective-geometry and generator-matrix column characterizations of
generalized Hamming weights due to Hirschfeld, Tsfasman, and Vlăduţ (1994). For an $[n, k]$-linear
code $C \le (\iota \to F)$ with full-rank generator matrix $G : \rho \to \iota \to F$, $d_r(C)$
equals $n$ minus the maximum number of columns of $G$ contained in a $(k - r)$-dimensional
subspace $S \le (\rho \to F)$. When every column of $G$ is nonzero (for instance when $C$ has full
support), this lifts directly to subspaces of projective space $\mathbb{P}(\rho \to F)$ and to
evaluations `(TauCeti.multisetOfCols G).evalSubspace S`.

## Main declarations

* `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_commonZeros`: dual expression for
  $d_r(C)$ as $n$ minus the maximum number of common zeros of an $r$-dimensional subcode $D \le C$.
* `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_colMem`: generator-matrix subspace
  characterization via subspaces $S \le (\rho \to F)$ of codimension $r$.
* `CodingTheory.subcodeSupport_eq_univ_iff_forall_col_ne_zero`,
  `CodingTheory.col_ne_zero_of_subcodeSupport_eq_univ`: nondegeneracy equivalence between
  $\mathrm{Supp}(C) = \iota$ and nonvanishing columns of a generator matrix.
* `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_projectivization`,
  `CodingTheory.evalSubspace_multisetOfCols`, `CodingTheory.card_multisetOfCols`,
  `CodingTheory.generalizedHammingWeight_eq_card_sub_sSup_evalSubspace_multisetOfCols`:
  projective-space $\mathbb{P}^{k-1}$ and `TauCeti.multisetOfCols` characterizations.
* `CodingTheory.sSup_evalSubspace_multisetOfCols_zero_eq_card`,
  `CodingTheory.sSup_evalSubspace_multisetOfCols_finrank_eq_zero`,
  `CodingTheory.generalizedHammingWeight_finrank_eq_card_of_col_ne_zero`,
  `CodingTheory.singleParityCheckCode_zmod_two_fin_three_witness`: boundary checks at $r = 0$ and
  $r = k$ and a concrete witness on `TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)`.

## References

* Mrinmoy Datta, Trygve Johnsen, *Codes from symmetric polynomials*, arXiv:2201.01930 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace CodingTheory

open Matrix

section CommonZeros

private lemma commonZeros_eq_compl_subcodeSupport {F ι : Type*} [Field F]
    (D : TauCeti.LinearCode F ι) :
    {j : ι | ∀ c ∈ D, c j = 0} = (TauCeti.subcodeSupport D)ᶜ := by
  ext j
  simp [TauCeti.mem_subcodeSupport]

private lemma ncard_commonZeros_add_ncard_subcodeSupport {F ι : Type*} [Field F] [Fintype ι]
    (D : TauCeti.LinearCode F ι) :
    ({j : ι | ∀ c ∈ D, c j = 0} : Set ι).ncard + (TauCeti.subcodeSupport D).ncard =
      Fintype.card ι := by
  rw [commonZeros_eq_compl_subcodeSupport D, Set.ncard_compl_add_ncard, Nat.card_eq_fintype_card]

/-- Dual characterization of the $r$-th generalized Hamming weight $d_r(C)$ as `Fintype.card ι`
minus the maximum number of common zero coordinates of an $r$-dimensional subcode $D \le C$. -/
theorem generalizedHammingWeight_eq_card_sub_sSup_commonZeros
    {F ι : Type*} [Field F] [Fintype ι] (C : TauCeti.LinearCode F ι)
    {r : ℕ} (hr : r ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight C r = Fintype.card ι -
      sSup {m : ℕ | ∃ D : TauCeti.LinearCode F ι, D ≤ C ∧
        Module.finrank F D = r ∧ ({j : ι | ∀ c ∈ D, c j = 0} : Set ι).ncard = m} := by
  set S : Set ℕ := {m : ℕ | ∃ D : TauCeti.LinearCode F ι, D ≤ C ∧
    Module.finrank F D = r ∧ ({j : ι | ∀ c ∈ D, c j = 0} : Set ι).ncard = m}
  have hne : S.Nonempty := by
    obtain ⟨D₀, hD₀C, hdim₀⟩ := TauCeti.exists_subcode_finrank_eq C hr
    exact ⟨_, D₀, hD₀C, hdim₀, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card ι, ?_⟩
    rintro m ⟨D, _, _, rfl⟩
    have hsum := ncard_commonZeros_add_ncard_subcodeSupport D
    omega
  have hsSup_mem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨D₂, hD₂C, hdim₂, hm₂⟩ := hsSup_mem
  have hsum₂ := ncard_commonZeros_add_ncard_subcodeSupport D₂
  have hle_top : TauCeti.generalizedHammingWeight C r ≤ Fintype.card ι - sSup S := by
    have hle := TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hD₂C hdim₂
    omega
  obtain ⟨D₁, hD₁C, hdim₁, hsupp₁⟩ := TauCeti.exists_subcode_ncard_subcodeSupport_eq C hr
  have hsum₁ := ncard_commonZeros_add_ncard_subcodeSupport D₁
  rw [hsupp₁] at hsum₁
  have hm₁_mem : ({j : ι | ∀ c ∈ D₁, c j = 0} : Set ι).ncard ∈ S :=
    ⟨D₁, hD₁C, hdim₁, rfl⟩
  have hm₁_le : ({j : ι | ∀ c ∈ D₁, c j = 0} : Set ι).ncard ≤ sSup S :=
    le_csSup hbdd hm₁_mem
  have hghw_le : TauCeti.generalizedHammingWeight C r ≤ Fintype.card ι :=
    TauCeti.generalizedHammingWeight_le_card C hr
  omega

end CommonZeros

section GeneratorSubspace

private lemma vecMul_apply_eq_dotProduct {F ρ ι : Type*} [Field F] [Fintype ρ]
    (a : ρ → F) (G : Matrix ρ ι F) (j : ι) :
    (a ᵥ* G) j = a ⬝ᵥ G.col j := rfl

private lemma commonZeros_map_encodingEquiv {F ρ ι : Type*} [Field F] [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (U : Submodule F (ρ → F)) :
    {j : ι | ∀ c ∈ (U.map (hG.encodingEquiv hli : (ρ → F) →ₗ[F] C)).map C.subtype, c j = 0} =
      {j : ι | G.col j ∈ Submodule.euclideanDual U} := by
  ext j
  simp only [Set.mem_ofPred_eq, Submodule.mem_euclideanDual, Submodule.mem_map,
    Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
  constructor
  · intro h u hu
    have hmem : ((hG.encodingEquiv hli u : C) : ι → F) ∈
        (U.map (hG.encodingEquiv hli : (ρ → F) →ₗ[F] C)).map C.subtype :=
      ⟨hG.encodingEquiv hli u, ⟨u, hu, rfl⟩, rfl⟩
    have hz := h _ hmem
    rw [hG.coe_encodingEquiv_apply hli u, vecMul_apply_eq_dotProduct] at hz
    exact hz
  · rintro h c ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    rw [hG.coe_encodingEquiv_apply hli u, vecMul_apply_eq_dotProduct]
    exact h u hu

/-- Hirschfeld–Tsfasman–Vlăduţ generator-matrix column characterization of generalized Hamming
weights: for any full-row-rank generator matrix $G : \rho \to \iota \to F$ of $C$ and any
$r \le \mathrm{finrank}_F(C)$, $d_r(C)$ equals `Fintype.card ι` minus the maximum number of columns
of $G$ contained in a subspace $S \le (\rho \to F)$ of codimension $r$. -/
theorem generalizedHammingWeight_eq_card_sub_sSup_colMem
    {F ρ ι : Type*} [Field F] [Fintype ρ] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    {r : ℕ} (hr : r ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight C r = Fintype.card ι -
      sSup {m : ℕ | ∃ S : Submodule F (ρ → F),
        Module.finrank F S + r = Fintype.card ρ ∧
        (@Finset.filter ι (fun j : ι ↦ G.col j ∈ S)
          (Classical.decPred _) Finset.univ).card = m} := by
  classical
  rw [generalizedHammingWeight_eq_card_sub_sSup_commonZeros C hr]
  have hset_eq :
      {m : ℕ | ∃ D : TauCeti.LinearCode F ι, D ≤ C ∧
        Module.finrank F D = r ∧ ({j : ι | ∀ c ∈ D, c j = 0} : Set ι).ncard = m} =
      {m : ℕ | ∃ S : Submodule F (ρ → F),
        Module.finrank F S + r = Fintype.card ρ ∧
        (Finset.univ.filter fun j : ι ↦ G.col j ∈ S).card = m} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    let e := hG.encodingEquiv hli
    constructor
    · rintro ⟨D, hDC, hdimD, rfl⟩
      let D₀ : Submodule F C := D.comap C.subtype
      let U : Submodule F (ρ → F) := D₀.map (e.symm : C →ₗ[F] (ρ → F))
      have hD₀_map : D₀.map C.subtype = D := by
        rw [Submodule.map_comap_subtype, inf_of_le_right hDC]
      have hU_map : U.map (e : (ρ → F) →ₗ[F] C) = D₀ := by
        ext x
        simp only [U, Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        exact ⟨fun ⟨y, ⟨u, hu, hu_eq⟩, hy_eq⟩ ↦ by subst hy_eq; simpa [← hu_eq] using hu,
          fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
      have hD_eq : (U.map (e : (ρ → F) →ₗ[F] C)).map C.subtype = D := by
        rw [hU_map, hD₀_map]
      have hdimU : Module.finrank F U = r := by
        have h1 : Module.finrank F (U.map (e : (ρ → F) →ₗ[F] C)) = Module.finrank F U :=
          LinearEquiv.finrank_map_eq e U
        have h2 : Module.finrank F D₀ = Module.finrank F D := by
          rw [← Submodule.finrank_map_subtype_eq C D₀, hD₀_map]
        rw [hU_map, h2, hdimD] at h1
        exact h1.symm
      refine ⟨Submodule.euclideanDual U, ?_, ?_⟩
      · have hdual := Submodule.finrank_add_finrank_euclideanDual U
        omega
      · have hset :
            {j : ι | ∀ c ∈ D, c j = 0} = {j : ι | G.col j ∈ Submodule.euclideanDual U} := by
          rw [← hD_eq]
          exact commonZeros_map_encodingEquiv hG hli U
        rw [hset, ← Set.ncard_coe_finset]
        congr 1
        ext j
        simp
    · rintro ⟨S, hdimS, rfl⟩
      let U : Submodule F (ρ → F) := Submodule.euclideanDual S
      let D : TauCeti.LinearCode F ι := (U.map (e : (ρ → F) →ₗ[F] C)).map C.subtype
      have hdual_S := Submodule.finrank_add_finrank_euclideanDual S
      have hdimU : Module.finrank F U = r := by
        change Module.finrank F (Submodule.euclideanDual S) = r
        omega
      have hDC : D ≤ C := Submodule.map_subtype_le C _
      have hdimD : Module.finrank F D = r := by
        rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq, hdimU]
      refine ⟨D, hDC, hdimD, ?_⟩
      have hset : {j : ι | ∀ c ∈ D, c j = 0} = {j : ι | G.col j ∈ S} := by
        have h := commonZeros_map_encodingEquiv hG hli U
        rwa [Submodule.euclideanDual_euclideanDual] at h
      rw [hset, ← Set.ncard_coe_finset]
      congr 1
      ext j
      simp
  exact congrArg (Fintype.card ι - sSup ·) hset_eq

/-- A linear code with generator matrix `G` has full support `Set.univ` iff every column of `G`
is nonzero. -/
theorem subcodeSupport_eq_univ_iff_forall_col_ne_zero
    {F ρ ι : Type*} [Field F] [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) :
    TauCeti.subcodeSupport C = Set.univ ↔ ∀ j : ι, G.col j ≠ 0 := by
  have hgen : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  constructor
  · intro hsupp j hj0
    have hj : j ∈ TauCeti.subcodeSupport C := by simp [hsupp]
    obtain ⟨c, hcC, hcj⟩ := TauCeti.mem_subcodeSupport.mp hj
    obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hgen.symm ▸ hcC)
    apply hcj
    rw [vecMul_apply_eq_dotProduct, hj0, dotProduct_zero]
  · intro hcol
    rw [Set.eq_univ_iff_forall]
    intro j
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hcol j)
    refine TauCeti.mem_subcodeSupport.mpr ⟨G.row i, ?_, hi⟩
    rw [← hgen]
    exact G.row_mem_generatedBy i

/-- If `C` has full support `Set.univ` and generator matrix `G`, then every column of `G` is
nonzero. -/
theorem col_ne_zero_of_subcodeSupport_eq_univ
    {F ρ ι : Type*} [Field F] [Fintype ρ]
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hsupp : TauCeti.subcodeSupport C = Set.univ) (j : ι) :
    G.col j ≠ 0 :=
  (subcodeSupport_eq_univ_iff_forall_col_ne_zero hG).mp hsupp j

/-- Projective-subspace characterization of generalized Hamming weights for a code with full-rank
generator matrix $G$ having nonzero columns: $d_r(C)$ equals `Fintype.card ι` minus the maximum
number of projective column points `[G.col j]` lying inside a subspace $S \le (\rho \to F)$ of
codimension $r$. -/
theorem generalizedHammingWeight_eq_card_sub_sSup_projectivization
    {F ρ ι : Type*} [Field F] [Fintype ρ] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hcol : ∀ j : ι, G.col j ≠ 0)
    {r : ℕ} (hr : r ≤ Module.finrank F C) :
    TauCeti.generalizedHammingWeight C r = Fintype.card ι -
      sSup {m : ℕ | ∃ S : Submodule F (ρ → F),
        Module.finrank F S + r = Fintype.card ρ ∧
        (@Finset.filter ι
          (fun j : ι ↦ (Projectivization.mk F (G.col j) (hcol j)).submodule ≤ S)
          (Classical.decPred _) Finset.univ).card = m} := by
  classical
  rw [generalizedHammingWeight_eq_card_sub_sSup_colMem hG hli hr]
  have hset_eq :
      {m : ℕ | ∃ S : Submodule F (ρ → F),
        Module.finrank F S + r = Fintype.card ρ ∧
        (Finset.univ.filter fun j : ι ↦ G.col j ∈ S).card = m} =
      {m : ℕ | ∃ S : Submodule F (ρ → F),
        Module.finrank F S + r = Fintype.card ρ ∧
        (Finset.univ.filter fun j : ι ↦
          (Projectivization.mk F (G.col j) (hcol j)).submodule ≤ S).card = m} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
    have hfilt : (Finset.univ.filter fun j : ι ↦ G.col j ∈ S) =
        Finset.univ.filter fun j : ι ↦
          (Projectivization.mk F (G.col j) (hcol j)).submodule ≤ S := by
      ext j
      simp [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    rw [hfilt]
  exact congrArg (Fintype.card ι - sSup ·) hset_eq

/-- For a matrix `G : Matrix (Fin k) ι F` with all columns nonzero, evaluating `multisetOfCols G`
on a subspace `S` counts the columns of `G` whose projective points lie in `S`. -/
theorem evalSubspace_multisetOfCols
    {F ι : Type*} [Field F] [Fintype ι] {k : ℕ}
    {inst : Fintype (Projectivization F (Fin k → F))}
    (G : Matrix (Fin k) ι F) (hcol : ∀ j : ι, G.col j ≠ 0)
    (S : Submodule F (Fin k → F))
    [DecidablePred fun j : ι ↦ (Projectivization.mk F (G.col j) (hcol j)).submodule ≤ S] :
    @TauCeti.PointMultiset.evalSubspace F (Fin k → F) _ _ _ inst
        (TauCeti.multisetOfCols G) S =
      (Finset.univ.filter fun j : ι ↦
        (Projectivization.mk F (G.col j) (hcol j)).submodule ≤ S).card := by
  classical
  let _ := inst
  rw [TauCeti.PointMultiset.evalSubspace_def]
  let f : ι → Projectivization F (Fin k → F) := fun j ↦ Projectivization.mk F (G.col j) (hcol j)
  have hterm : ∀ P : Projectivization F (Fin k → F),
      (if P.submodule ≤ S then TauCeti.multisetOfCols G P else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ f j = P),
          if (f j).submodule ≤ S then 1 else 0 := fun P ↦ by
    have hM : TauCeti.multisetOfCols G P = (Finset.univ.filter fun j : ι ↦ f j = P).card := by
      rw [TauCeti.multisetOfCols_def]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      exact ⟨fun ⟨_, hmk⟩ ↦ hmk, fun hmk ↦ ⟨hcol j, hmk⟩⟩
    have hsum : (∑ j ∈ Finset.univ.filter (fun j : ι ↦ f j = P),
          if (f j).submodule ≤ S then 1 else 0) =
        ∑ _j ∈ Finset.univ.filter (fun j : ι ↦ f j = P),
          if P.submodule ≤ S then 1 else 0 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfj : f j = P := (Finset.mem_filter.mp hj).2
      split_ifs with h1 h2 <;> simp_all
    rw [hsum, Finset.sum_const, smul_eq_mul, hM]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun P _ ↦ hterm P]
  have hfib :
      (∑ P : Projectivization F (Fin k → F),
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ f j = P),
          if (f j).submodule ≤ S then 1 else 0) =
      ∑ j : ι, if (f j).submodule ≤ S then 1 else 0 := by
    convert Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
      (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ if (f j).submodule ≤ S then 1 else 0)
  rw [hfib]
  convert (Finset.card_filter
    (fun j : ι ↦ (Projectivization.mk F (G.col j) (hcol j)).submodule ≤ S) Finset.univ).symm

/-- When every column of `G` is nonzero, `(TauCeti.multisetOfCols G).card` equals `Fintype.card ι`.
-/
theorem card_multisetOfCols
    {F ι : Type*} [Field F] [Fintype ι] {k : ℕ}
    {inst : Fintype (Projectivization F (Fin k → F))}
    (G : Matrix (Fin k) ι F) (hcol : ∀ j : ι, G.col j ≠ 0) :
    @TauCeti.PointMultiset.card F (Fin k → F) _ _ _ inst
      (TauCeti.multisetOfCols G) = Fintype.card ι := by
  classical
  let _ := inst
  rw [TauCeti.PointMultiset.card_def, evalSubspace_multisetOfCols G hcol ⊤]
  simp

/-- Projective multiset characterization of generalized Hamming weights: for a full-rank generator
matrix `G : Matrix (Fin k) ι F` with nonzero columns, `d_r(C)` equals `Fintype.card ι` minus the
maximum of `(TauCeti.multisetOfCols G).evalSubspace S` over `(k - r)`-dimensional subspaces
`S ≤ (Fin k → F)`. -/
theorem generalizedHammingWeight_eq_card_sub_sSup_evalSubspace_multisetOfCols
    {F ι : Type*} [Field F] [Fintype ι] {k : ℕ}
    {C : TauCeti.LinearCode F ι} {G : Matrix (Fin k) ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hcol : ∀ j : ι, G.col j ≠ 0)
    {r : ℕ} (hr : r ≤ Module.finrank F C)
    (inst : Fintype (Projectivization F (Fin k → F))) :
    TauCeti.generalizedHammingWeight C r = Fintype.card ι -
      sSup {m : ℕ | ∃ S : Submodule F (Fin k → F),
        Module.finrank F S + r = k ∧
          @TauCeti.PointMultiset.evalSubspace F (Fin k → F) _ _ _ inst
            (TauCeti.multisetOfCols G) S = m} := by
  classical
  let _ := inst
  rw [generalizedHammingWeight_eq_card_sub_sSup_projectivization hG hli hcol hr]
  have hset_eq :
      {m : ℕ | ∃ S : Submodule F (Fin k → F),
        Module.finrank F S + r = Fintype.card (Fin k) ∧
        (Finset.univ.filter fun j : ι ↦
          (Projectivization.mk F (G.col j) (hcol j)).submodule ≤ S).card = m} =
      {m : ℕ | ∃ S : Submodule F (Fin k → F),
        Module.finrank F S + r = k ∧
          @TauCeti.PointMultiset.evalSubspace F (Fin k → F) _ _ _ inst
            (TauCeti.multisetOfCols G) S = m} := by
    ext m
    simp only [Set.mem_ofPred_eq, Fintype.card_fin]
    refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
    rw [evalSubspace_multisetOfCols G hcol S]
  rw [hset_eq]

end GeneratorSubspace

section BoundaryAndWitness

/-- At $r = 0$, the projective multiset supremum over full-dimensional subspaces (`S = ⊤`) equals
`Fintype.card ι`, matching `d_0(C) = 0`. -/
theorem sSup_evalSubspace_multisetOfCols_zero_eq_card
    {F ι : Type*} [Field F] [Fintype ι] {k : ℕ}
    {inst : Fintype (Projectivization F (Fin k → F))}
    {G : Matrix (Fin k) ι F} (hcol : ∀ j : ι, G.col j ≠ 0) :
    sSup {m : ℕ | ∃ S : Submodule F (Fin k → F),
      Module.finrank F S + 0 = k ∧
        @TauCeti.PointMultiset.evalSubspace F (Fin k → F) _ _ _ inst
          (TauCeti.multisetOfCols G) S = m} =
      Fintype.card ι := by
  let _ := inst
  have htop_dim : Module.finrank F (⊤ : Submodule F (Fin k → F)) + 0 = k := by
    simp
  have hset : {m : ℕ | ∃ S : Submodule F (Fin k → F),
      Module.finrank F S + 0 = k ∧ (TauCeti.multisetOfCols G).evalSubspace S = m} =
      {Fintype.card ι} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hdim, rfl⟩
      have hS_top : S = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_fin_fun]
        omega)
      rw [hS_top, ← TauCeti.PointMultiset.card_def, card_multisetOfCols G hcol]
    · rintro rfl
      exact ⟨⊤, htop_dim, by rw [← TauCeti.PointMultiset.card_def, card_multisetOfCols G hcol]⟩
  rw [hset, csSup_singleton]

/-- At $r = k$, the projective multiset supremum over $0$-dimensional subspaces (`S = ⊥`) vanishes,
giving $d_k(C) = \lvert \iota \rvert$ in the projective multiset formula. -/
theorem sSup_evalSubspace_multisetOfCols_finrank_eq_zero
    {F ι : Type*} [Field F] [Fintype ι] {k : ℕ}
    {inst : Fintype (Projectivization F (Fin k → F))}
    (G : Matrix (Fin k) ι F) :
    sSup {m : ℕ | ∃ S : Submodule F (Fin k → F),
      Module.finrank F S + k = k ∧
        @TauCeti.PointMultiset.evalSubspace F (Fin k → F) _ _ _ inst
          (TauCeti.multisetOfCols G) S = m} = 0 := by
  let _ := inst
  have hset : {m : ℕ | ∃ S : Submodule F (Fin k → F),
      Module.finrank F S + k = k ∧ (TauCeti.multisetOfCols G).evalSubspace S = m} = {0} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hdim, rfl⟩
      have hS_bot : S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      rw [hS_bot, TauCeti.PointMultiset.evalSubspace_bot]
    · rintro rfl
      exact ⟨⊥, by simp, TauCeti.PointMultiset.evalSubspace_bot _⟩
  rw [hset, csSup_singleton]

/-- At $r = \mathrm{finrank}_F(C)$, the generator-matrix column formula (`S = ⊥`) recovers
`d_k(C) = Fintype.card ι` whenever every column of a full-rank generator matrix is nonzero. -/
theorem generalizedHammingWeight_finrank_eq_card_of_col_ne_zero
    {F ρ ι : Type*} [Field F] [Fintype ρ] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {G : Matrix ρ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hcol : ∀ j : ι, G.col j ≠ 0) :
    TauCeti.generalizedHammingWeight C (Module.finrank F C) = Fintype.card ι := by
  classical
  have hk : Fintype.card ρ = Module.finrank F C :=
    TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli
  rw [generalizedHammingWeight_eq_card_sub_sSup_colMem hG hli le_rfl]
  have hset : {m : ℕ | ∃ S : Submodule F (ρ → F),
      Module.finrank F S + Module.finrank F C = Fintype.card ρ ∧
        (Finset.univ.filter fun j : ι ↦ G.col j ∈ S).card = m} = {0} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨S, hdim, rfl⟩
      have hS_bot : S = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      simp [hS_bot, hcol]
    · rintro rfl
      refine ⟨⊥, by simp [hk], ?_⟩
      simp [hcol]
  rw [hset, csSup_singleton, Nat.sub_zero]

/-- Concrete non-degenerate witness on `TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)`:
the `[3, 2, 2]` binary parity-check code admits a `2 × 3` full-rank generator matrix with
nonvanishing columns whose projective column multiset evaluates to `1` on every `1`-dimensional
subspace, giving $d_0(C) = 0$, $d_1(C) = 2$, and $d_2(C) = 3$. -/
theorem singleParityCheckCode_zmod_two_fin_three_witness :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
    let G : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
      Matrix.of fun i j ↦ if i.val = j.val ∨ j.val = 2 then 1 else 0
    C.IsGeneratorMatrix G ∧ LinearIndependent (ZMod 2) G.row ∧
      (∀ j : Fin 3, G.col j ≠ 0) ∧
      TauCeti.generalizedHammingWeight C 0 = 0 ∧
      TauCeti.generalizedHammingWeight C 1 = 2 ∧
      TauCeti.generalizedHammingWeight C 2 = 3 ∧
      ∃ _ : Fintype (Projectivization (ZMod 2) (Fin 2 → ZMod 2)),
        ∀ S : Submodule (ZMod 2) (Fin 2 → ZMod 2),
          Module.finrank (ZMod 2) S + 1 = 2 →
            (TauCeti.multisetOfCols G).evalSubspace S = 1 := by
  classical
  let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)
  let G : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.val = j.val ∨ j.val = 2 then 1 else 0
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
    constructor
    · intro x hx
      rw [TauCeti.mem_singleParityCheckCode] at hx
      refine ⟨fun i ↦ x i.castSucc, funext fun j ↦ ?_⟩
      have hsum : x 0 + x 1 + x 2 = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hx
      fin_cases j
      · simp [G, Matrix.vecMul, dotProduct]
      · simp [G, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      · suffices x 0 + x 1 = x 2 by simpa [G, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        have h : x 0 + x 1 + x 2 + x 2 = 0 + x 2 := congrArg (· + x 2) hsum
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at h
        exact h
    · intro a
      rw [TauCeti.mem_singleParityCheckCode]
      suffices a 0 + a 1 + (a 0 + a 1) = 0 by
        simpa [G, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
      exact CharTwo.add_self_eq_zero (a 0 + a 1)
  have hli : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0 := congrFun ha 0
    have h1 := congrFun ha 1
    fin_cases i
    · simpa [G, Fin.sum_univ_two] using h0
    · simpa [G, Fin.sum_univ_two] using h1
  have hcol : ∀ j : Fin 3, G.col j ≠ 0 := by
    intro j hj
    fin_cases j
    · have := congrFun hj 0; simp [G] at this
    · have := congrFun hj 1; simp [G] at this
    · have := congrFun hj 0; simp [G] at this
  let _ : Fintype (Projectivization (ZMod 2) (Fin 2 → ZMod 2)) := Fintype.ofFinite _
  have heval1 : ∀ S : Submodule (ZMod 2) (Fin 2 → ZMod 2),
      Module.finrank (ZMod 2) S + 1 = 2 →
        (TauCeti.multisetOfCols G).evalSubspace S = 1 := by
    intro S hS
    rw [evalSubspace_multisetOfCols G hcol S]
    have hdimS : Module.finrank (ZMod 2) S = 1 := by omega
    obtain ⟨v, hv0⟩ :=
      Module.finrank_pos_iff_exists_ne_zero.mp (by rw [hdimS]; exact Nat.zero_lt_one)
    let w : Fin 2 → ZMod 2 := v.val
    have hw_val : w ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have hS_span : S = Submodule.span (ZMod 2) {w} :=
      (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.property))
        (by rw [finrank_span_singleton hw_val, hdimS])).symm
    have hcol_iff : ∀ j : Fin 3,
        (Projectivization.mk (ZMod 2) (G.col j) (hcol j)).submodule ≤ S ↔ G.col j = w := by
      intro j
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem, hS_span,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp at ha
          exact hcol j ha.symm
        have ha1 : a = 1 := by fin_cases a <;> first | exact absurd rfl ha0 | rfl
        simpa [ha1] using ha.symm
      · intro hjw
        exact ⟨1, by simp [hjw]⟩
    have hfilt_eq :
        (Finset.univ.filter fun j : Fin 3 ↦
          (Projectivization.mk (ZMod 2) (G.col j) (hcol j)).submodule ≤ S) =
          Finset.univ.filter fun j : Fin 3 ↦ G.col j = w :=
      Finset.filter_congr fun j _ ↦ hcol_iff j
    rw [hfilt_eq]
    have hw0_or : w 0 = 0 ∨ w 0 = 1 := by
      generalize h0 : w 0 = x; fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hw1_or : w 1 = 0 ∨ w 1 = 1 := by
      generalize h1 : w 1 = y; fin_cases y <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hcol_cases : G.col 0 = w ∨ G.col 1 = w ∨ G.col 2 = w := by
      rcases hw0_or with h0 | h0 <;> rcases hw1_or with h1 | h1
      · exfalso; apply hw_val; ext i; fin_cases i <;> simp [h0, h1]
      · refine Or.inr (Or.inl ?_); ext i; fin_cases i <;> simp [G, h0, h1]
      · refine Or.inl ?_; ext i; fin_cases i <;> simp [G, h0, h1]
      · refine Or.inr (Or.inr ?_); ext i; fin_cases i <;> simp [G, h0, h1]
    have h01 : G.col 0 ≠ G.col 1 := fun h ↦ by have := congrFun h 0; simp [G] at this
    have h02 : G.col 0 ≠ G.col 2 := fun h ↦ by have := congrFun h 1; simp [G] at this
    have h12 : G.col 1 ≠ G.col 2 := fun h ↦ by have := congrFun h 0; simp [G] at this
    rcases hcol_cases with h | h | h
    · have hf : (Finset.univ.filter fun j : Fin 3 ↦ G.col j = w) = {0} := by
        ext j; fin_cases j <;> simp [← h, h01.symm, h02.symm]
      simp [hf]
    · have hf : (Finset.univ.filter fun j : Fin 3 ↦ G.col j = w) = {1} := by
        ext j; fin_cases j <;> simp [← h, h01, h12.symm]
      simp [hf]
    · have hf : (Finset.univ.filter fun j : Fin 3 ↦ G.col j = w) = {2} := by
        ext j; fin_cases j <;> simp [← h, h02, h12]
      simp [hf]
  have hfinC : Module.finrank (ZMod 2) C = 2 := by
    simpa [Fintype.card_fin] using
      (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
  have hd0 : TauCeti.generalizedHammingWeight C 0 = 0 := TauCeti.generalizedHammingWeight_zero C
  have hd1 : TauCeti.generalizedHammingWeight C 1 = 2 := by
    rw [generalizedHammingWeight_eq_card_sub_sSup_evalSubspace_multisetOfCols hG hli hcol
      (by omega : 1 ≤ Module.finrank (ZMod 2) C) inferInstance]
    have hset : {m : ℕ | ∃ S : Submodule (ZMod 2) (Fin 2 → ZMod 2),
        Module.finrank (ZMod 2) S + 1 = 2 ∧ (TauCeti.multisetOfCols G).evalSubspace S = m} =
        {1} := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨S, hS, rfl⟩
        exact heval1 S hS
      · rintro rfl
        let S₀ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {G.col 0}
        exact ⟨S₀, by rw [finrank_span_singleton (hcol 0)], heval1 S₀ (by
          rw [finrank_span_singleton (hcol 0)])⟩
    rw [hset, csSup_singleton, Fintype.card_fin]
  have hd2 : TauCeti.generalizedHammingWeight C 2 = 3 := by
    simpa [hfinC, Fintype.card_fin] using
      generalizedHammingWeight_finrank_eq_card_of_col_ne_zero hG hli hcol
  exact ⟨hG, hli, hcol, hd0, hd1, hd2, inferInstance, heval1⟩

end BoundaryAndWitness

end CodingTheory

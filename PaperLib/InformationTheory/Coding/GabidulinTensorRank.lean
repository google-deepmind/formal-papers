module

public import PaperLib.InformationTheory.Coding.GeneralizedGabidulin
public import Mathlib.Algebra.Ring.CompTypeclasses

import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.PowerBasis
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Tensor Rank of Generalized Gabidulin Codes

This module establishes tensor-rank bounds, scalar-field isomorphism invariance, and exact code
tensor rank formulas for generalized Gabidulin codes $\mathcal{G}_{s, k}(b)$ over a finite field
extension $E / F$ of degree $n = [E : F]$ and $q = |F|$ (Byrne--Neri--Ravagnani--Sheekey 2019;
Byrne--Cotardo 2024):

1. **Trace-rank-one spanning bridge**: characterization of `codeTensorRank` for matrix images of
   endomorphism submodules `S ≤ E →ₗ[F] E` and for `genGabidulinCode F E b s k` in terms of spans of
   rank-one trace endomorphisms `traceRankOneEnd F E (α r) (β r)`.
2. **Ring-isomorphism and index-equivalence invariance**: semilinear matrix-entry transport
   `LinearMap.mapMatrix (φ : F →+* F').toSemilinearMap` along `φ : F ≃+* F'` and matrix reindexing
   along `e : m ≃ m'`, preserving `codeTensorRank`, `minRankDist`, `Module.finrank`, and `IsMTR`,
   together with invariance of `codeTensorRank` and `IsMTR` across generalized Gabidulin codes over
   finite fields of equal cardinality and extensions of equal degree.
3. **Byrne--Neri--Ravagnani--Sheekey upper and exact bounds (`G_{1,s}` and `G_{k,s}`)**: when
   $2 n - 2 \le q$, `codeTensorRank (genGabidulinCode F E b s 1) = 2 * n - 1` and
   `codeTensorRank (genGabidulinCode F E b s k) ≤ min (n ^ 2) (k * (2 * n - 1))`.
4. **Byrne--Cotardo theorem (`G_{n-1,s}`)**: for all finite fields $F$, $n \ge 2$, and
   $\gcd(s, n) = 1$, `codeTensorRank (genGabidulinCode F E b s (n - 1)) = n ^ 2 - n + 1`, so
   `genGabidulinCode F E b s (n - 1)` is minimal tensor rank (`IsMTR`).
5. **Concrete witnesses**: exact tensor-rank and `IsMTR` equalities over
   `GaloisField 2 2 / ZMod 2` ($k = 1$, $\mathrm{trk} = 3$) and `GaloisField 2 3 / ZMod 2`
   ($k = 2$, $\mathrm{trk} = 7$).

## Main declarations

* `RankMetric.codeTensorRank_map_toMatrix_le_iff_exists_traceRankOneEnd_span`,
  `RankMetric.codeTensorRank_map_toMatrix_le_of_span_traceRankOneEnd`,
  `RankMetric.codeTensorRank_genGabidulinCode_le_iff`,
  `RankMetric.codeTensorRank_genGabidulinCode_eq_iff`
* `RankMetric.codeTensorRank_map_ringEquiv`, `RankMetric.minRankDist_coe_map_ringEquiv`,
  `RankMetric.finrank_map_ringEquiv`, `RankMetric.isMTR_map_ringEquiv_iff`,
  `RankMetric.codeTensorRank_map_reindex`, `RankMetric.codeTensorRank_genGabidulinCode_card_eq`,
  `RankMetric.codeTensorRank_genGabidulinCode_ringEquiv`,
  `RankMetric.isMTR_genGabidulinCode_ringEquiv_iff`
* `RankMetric.genGabidulinEval_one_apply`, `RankMetric.genGabidulinCode_one_indep_s`,
  `RankMetric.codeTensorRank_genGabidulinCode_one_le`,
  `RankMetric.codeTensorRank_genGabidulinCode_one`,
  `RankMetric.isMTR_genGabidulinCode_one`, `RankMetric.codeTensorRank_genGabidulinCode_le`
* `RankMetric.codeTensorRank_genGabidulinCode_sub_one`, `RankMetric.isMTR_genGabidulinCode_sub_one`
* `RankMetric.codeTensorRank_genGabidulinCode_galoisField_two_two_one`,
  `RankMetric.codeTensorRank_genGabidulinCode_galoisField_two_three_two`

## References

* Daniele Bartoli, Giovanni Zini, Ferdinando Zullo, *Non-minimum tensor rank Gabidulin codes*,
  arXiv:2201.08242 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace RankMetric

open scoped Matrix Polynomial

universe u u' v v' w w'

/-! ### 1. Trace-Rank-One Spanning Bridge -/

section TraceRankOneSpan

/-- Rank-one trace-endomorphism spanning characterization of `codeTensorRank` for matrix codes
arising from $F$-linear endomorphism submodules `S ≤ E →ₗ[F] E`. -/
theorem codeTensorRank_map_toMatrix_le_iff_exists_traceRankOneEnd_span
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Finite F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {S : Submodule F (E →ₗ[F] E)}
    {R : ℕ} :
    codeTensorRank (S.map (LinearMap.toMatrix b b).toLinearMap) ≤ R ↔
      ∃ α β : Fin R → E, (∀ r, α r ≠ 0 ∧ β r ≠ 0) ∧
        S ≤ Submodule.span F (Set.range fun r ↦ traceRankOneEnd F E (α r) (β r)) := by
  have : Nonempty ι := b.index_nonempty
  have : FiniteDimensional F E := Module.Finite.of_basis b
  let e : (E →ₗ[F] E) ≃ₗ[F] Matrix ι ι F := LinearMap.toMatrix b b
  rw [codeTensorRank_le_iff_exists_rank_one_span]
  constructor
  · rintro ⟨A, hArank, hSA⟩
    have hex : ∀ r : Fin R, ∃ α β : E, α ≠ 0 ∧ β ≠ 0 ∧
        e.symm (A r) = traceRankOneEnd F E α β := fun r ↦ by
      apply exists_traceRankOneEnd_of_rank_toMatrix_eq_one b
      change (e (e.symm (A r))).rank = 1
      rw [e.apply_symm_apply]; exact hArank r
    choose α β hα hβ hfab using hex
    refine ⟨α, β, fun r ↦ ⟨hα r, hβ r⟩, fun f hf ↦ ?_⟩
    have hmem : e f ∈ Submodule.span F (Set.range A) := hSA ⟨f, hf, rfl⟩
    have hrange : (fun r ↦ e (traceRankOneEnd F E (α r) (β r))) = A :=
      funext fun r ↦ by rw [← hfab r, e.apply_symm_apply]
    have hspan : Submodule.span F (Set.range A) =
        (Submodule.span F (Set.range fun r ↦ traceRankOneEnd F E (α r) (β r))).map
          e.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      exact congrArg (Submodule.span F) (congrArg Set.range hrange.symm)
    rw [hspan, Submodule.mem_map] at hmem
    rcases hmem with ⟨g, hg, hge⟩
    exact (e.injective hge) ▸ hg
  · rintro ⟨α, β, hαβ, hspan⟩
    refine ⟨fun r ↦ e (traceRankOneEnd F E (α r) (β r)),
      fun r ↦ (rank_toMatrix_traceRankOneEnd_eq_one b (α r) (β r)).mpr (hαβ r), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hmap := Submodule.mem_map_of_mem (f := e.toLinearMap) (hspan hf)
    rwa [Submodule.map_span, ← Set.range_comp] at hmap

/-- Any finite family of `traceRankOneEnd` maps (possibly containing zero entries) whose $F$-span
contains `S ≤ E →ₗ[F] E` bounds `codeTensorRank (S.map (LinearMap.toMatrix b b).toLinearMap)` by
the family length `R`. -/
theorem codeTensorRank_map_toMatrix_le_of_span_traceRankOneEnd
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Finite F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {S : Submodule F (E →ₗ[F] E)}
    {R : ℕ} {α β : Fin R → E}
    (hspan : S ≤ Submodule.span F (Set.range fun r ↦ traceRankOneEnd F E (α r) (β r))) :
    codeTensorRank (S.map (LinearMap.toMatrix b b).toLinearMap) ≤ R := by
  classical
  let s : Finset (Fin R) := Finset.univ.filter fun r ↦ α r ≠ 0 ∧ β r ≠ 0
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let α' : Fin s.card → E := fun i ↦ α (e i).val
  let β' : Fin s.card → E := fun i ↦ β (e i).val
  have hle : S ≤ Submodule.span F (Set.range fun i ↦ traceRankOneEnd F E (α' i) (β' i)) := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨r, rfl⟩
    by_cases hr : α r ≠ 0 ∧ β r ≠ 0
    · exact Submodule.subset_span ⟨e.symm ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩,
        by simp [α', β']⟩
    · have hz : traceRankOneEnd F E (α r) (β r) = 0 := by
        rw [not_and_or, not_ne_iff, not_ne_iff] at hr; rcases hr with h0 | h0 <;> simp [h0]
      dsimp only; rw [hz]; exact Submodule.zero_mem _
  have hcard : s.card ≤ R := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin R)
  refine ((codeTensorRank_map_toMatrix_le_iff_exists_traceRankOneEnd_span b).mpr
    ⟨α', β', fun i ↦ (Finset.mem_filter.mp (e i).property).2, hle⟩).trans hcard

/-- Spanning characterization of `codeTensorRank (genGabidulinCode F E b s k) ≤ R` in terms of
nonzero `traceRankOneEnd` maps. -/
theorem codeTensorRank_genGabidulinCode_le_iff
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s k R : ℕ} :
    codeTensorRank (genGabidulinCode F E b s k) ≤ R ↔
      ∃ α β : Fin R → E, (∀ r, α r ≠ 0 ∧ β r ≠ 0) ∧
        genGabidulinEndSubmodule F E s k ≤
          Submodule.span F (Set.range fun r ↦ traceRankOneEnd F E (α r) (β r)) := by
  have : Finite F := Finite.of_fintype F
  rw [genGabidulinCode_def]; exact codeTensorRank_map_toMatrix_le_iff_exists_traceRankOneEnd_span b

/-- Exact `IsLeast` characterization of `codeTensorRank (genGabidulinCode F E b s k)` via spans of
nonzero `traceRankOneEnd` maps. -/
theorem codeTensorRank_genGabidulinCode_eq_iff
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s k R : ℕ} :
    codeTensorRank (genGabidulinCode F E b s k) = R ↔
      IsLeast {R' : ℕ | ∃ α β : Fin R' → E, (∀ r, α r ≠ 0 ∧ β r ≠ 0) ∧
        genGabidulinEndSubmodule F E s k ≤
          Submodule.span F (Set.range fun r ↦ traceRankOneEnd F E (α r) (β r))} R :=
  ⟨fun h ↦ ⟨(codeTensorRank_genGabidulinCode_le_iff b).mp h.le,
      fun _ hR' ↦ h ▸ (codeTensorRank_genGabidulinCode_le_iff b).mpr hR'⟩,
    fun ⟨hm, hmin⟩ ↦ le_antisymm ((codeTensorRank_genGabidulinCode_le_iff b).mpr hm)
      (hmin ((codeTensorRank_genGabidulinCode_le_iff b).mp le_rfl))⟩

end TraceRankOneSpan

/-! ### 2. Ring-Equivalence, Reindexing, and Equal-Cardinality Gabidulin Invariance -/

section RingEquivInvariance

private lemma map_mapMatrix_symm {F : Type v} {F' : Type v'} [Semiring F] [Semiring F']
    {m n : Type*} (φ : F ≃+* F') (C : Submodule F (Matrix m n F)) :
    (C.map (φ : F →+* F').toSemilinearMap.mapMatrix).map
      (φ.symm : F' →+* F).toSemilinearMap.mapMatrix = C := by
  ext A
  simp only [Submodule.mem_map, LinearMap.mapMatrix_apply, RingHom.coe_toSemilinearMap]
  refine ⟨?_, fun hA ↦ ⟨A.map (φ : F →+* F'), ⟨A, hA, rfl⟩, by ext i j; simp⟩⟩
  rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  have hBB : (B.map (φ : F →+* F')).map (φ.symm : F' →+* F) = B := by ext i j; simp
  rwa [hBB]

private lemma codeTensorRank_map_ringEquiv_le {F : Type v} {F' : Type v'} [Field F] [Field F']
    {m n : Type u} [Fintype m] [Fintype n] (φ : F ≃+* F') (C : Submodule F (Matrix m n F)) :
    codeTensorRank (C.map (φ : F →+* F').toSemilinearMap.mapMatrix) ≤ codeTensorRank C := by
  by_cases hbot : C = ⊥
  · simp [hbot]
  · obtain ⟨M₀, _, hne₀⟩ := C.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i₀, j₀, _⟩ : ∃ i j, M₀ i j ≠ 0 := by by_contra! hall; exact hne₀ (Matrix.ext hall)
    have : Nonempty m := ⟨i₀⟩; have : Nonempty n := ⟨j₀⟩
    obtain ⟨A, hArank, hCA⟩ :=
      codeTensorRank_le_iff_exists_rank_one_span.mp (le_refl (codeTensorRank C))
    refine codeTensorRank_le_iff_exists_rank_one_span.mpr
      ⟨fun r ↦ (A r).map (φ : F →+* F'), fun r ↦ by rw [Matrix.rank_map, hArank r], ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    have hmap := Submodule.mem_map_of_mem (f := (φ : F →+* F').toSemilinearMap.mapMatrix) (hCA hM)
    rwa [Submodule.map_span, ← Set.range_comp] at hmap

/-- Entrywise scalar-field isomorphism preserves `RankMetric.codeTensorRank`. -/
theorem codeTensorRank_map_ringEquiv {F : Type v} {F' : Type v'} [Field F] [Field F']
    {m n : Type u} [Fintype m] [Fintype n] (φ : F ≃+* F') (C : Submodule F (Matrix m n F)) :
    codeTensorRank (C.map (φ : F →+* F').toSemilinearMap.mapMatrix) = codeTensorRank C := by
  refine le_antisymm (codeTensorRank_map_ringEquiv_le φ C) ?_
  have hsymm :=
    codeTensorRank_map_ringEquiv_le φ.symm (C.map (φ : F →+* F').toSemilinearMap.mapMatrix)
  rwa [map_mapMatrix_symm] at hsymm

/-- Entrywise scalar-field isomorphism preserves `RankMetric.minRankDist`. -/
theorem minRankDist_coe_map_ringEquiv {F : Type v} {F' : Type v'} [Field F] [Field F']
    {m : Type u} {n : Type u'} [Finite m] [Finite n] (φ : F ≃+* F')
    (C : Submodule F (Matrix m n F)) :
    minRankDist ((C.map (φ : F →+* F').toSemilinearMap.mapMatrix :
      Submodule F' (Matrix m n F')) : Set (Matrix m n F')) =
      minRankDist (C : Set (Matrix m n F)) := by
  rw [minRankDist_coe_submodule, minRankDist_coe_submodule]
  congr 1; ext r; constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hne, rfl⟩
    refine ⟨A, hA, fun h0 ↦ hne ?_, (Matrix.rank_map A (φ : F →+* F')).symm⟩
    simp [h0]
  · rintro ⟨A, hA, hne, rfl⟩
    refine ⟨(φ : F →+* F').toSemilinearMap.mapMatrix A, ⟨A, hA, rfl⟩, fun h0 ↦ hne ?_,
      Matrix.rank_map A (φ : F →+* F')⟩
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simp only [LinearMap.mapMatrix_apply, Matrix.map_apply, RingHom.coe_toSemilinearMap,
      Matrix.zero_apply] at hij
    exact φ.map_eq_zero_iff.mp hij

/-- Entrywise scalar-field isomorphism preserves `Module.finrank`. -/
theorem finrank_map_ringEquiv {F : Type v} {F' : Type v'} [Field F] [Field F']
    {m : Type u} {n : Type u'} (φ : F ≃+* F') (C : Submodule F (Matrix m n F)) :
    Module.finrank F' (C.map (φ : F →+* F').toSemilinearMap.mapMatrix) = Module.finrank F C := by
  let _ : RingHomInvPair (φ : F →+* F') (φ.symm : F' →+* F) := RingHomInvPair.of_ringEquiv φ
  let _ : RingHomInvPair (φ.symm : F' →+* F) (φ : F →+* F') := RingHomInvPair.of_ringEquiv_symm φ
  exact (LinearEquiv.finrank_eqₛₗ (φ.toSemilinearEquiv.mapMatrix.submoduleMap C)).symm

/-- Entrywise scalar-field isomorphism preserves `RankMetric.IsMTR`. -/
theorem isMTR_map_ringEquiv_iff {F : Type v} {F' : Type v'} [Field F] [Field F']
    {m n : Type u} [Fintype m] [Fintype n] (φ : F ≃+* F') (C : Submodule F (Matrix m n F)) :
    IsMTR (C.map (φ : F →+* F').toSemilinearMap.mapMatrix) ↔ IsMTR C := by
  have hbot : C.map (φ : F →+* F').toSemilinearMap.mapMatrix ≠ ⊥ ↔ C ≠ ⊥ := by
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    rw [← map_mapMatrix_symm φ C, h, Submodule.map_bot]
  rw [isMTR_iff, isMTR_iff, hbot, codeTensorRank_map_ringEquiv, finrank_map_ringEquiv,
    minRankDist_coe_map_ringEquiv]

private lemma codeTensorRank_map_reindex_le {F : Type v} [Field F]
    {m n : Type u} {m' n' : Type u'} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (C : Submodule F (Matrix m n F)) :
    codeTensorRank (C.map (Matrix.reindexLinearEquiv F F em en).toLinearMap) ≤
      codeTensorRank C := by
  by_cases hbot : C = ⊥
  · simp [hbot]
  · obtain ⟨M₀, _, hne₀⟩ := C.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i₀, j₀, _⟩ : ∃ i j, M₀ i j ≠ 0 := by by_contra! hall; exact hne₀ (Matrix.ext hall)
    have : Nonempty m := ⟨i₀⟩; have : Nonempty n := ⟨j₀⟩
    have : Nonempty m' := ⟨em i₀⟩; have : Nonempty n' := ⟨en j₀⟩
    obtain ⟨A, hArank, hCA⟩ :=
      codeTensorRank_le_iff_exists_rank_one_span.mp (le_refl (codeTensorRank C))
    refine codeTensorRank_le_iff_exists_rank_one_span.mpr
      ⟨fun r ↦ (A r).reindex em en, fun r ↦ ?_, ?_⟩
    · rw [Matrix.rank_reindex, hArank r]
    · have hmap := Submodule.map_mono (f := (Matrix.reindexLinearEquiv F F em en).toLinearMap) hCA
      rwa [Submodule.map_span, ← Set.range_comp] at hmap

/-- Matrix row/column reindexing preserves `RankMetric.codeTensorRank` across universes. -/
theorem codeTensorRank_map_reindex {F : Type v} [Field F]
    {m n : Type u} {m' n' : Type u'} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (C : Submodule F (Matrix m n F)) :
    codeTensorRank (C.map (Matrix.reindexLinearEquiv F F em en).toLinearMap) =
      codeTensorRank C := by
  refine le_antisymm (codeTensorRank_map_reindex_le em en C) ?_
  have hsymm := codeTensorRank_map_reindex_le em.symm en.symm
    (C.map (Matrix.reindexLinearEquiv F F em en).toLinearMap)
  have hid : (C.map (Matrix.reindexLinearEquiv F F em en).toLinearMap).map
      (Matrix.reindexLinearEquiv F F em.symm en.symm).toLinearMap = C := by
    rw [← Submodule.map_comp]
    have hcomp : (Matrix.reindexLinearEquiv F F em.symm en.symm).toLinearMap.comp
        (Matrix.reindexLinearEquiv F F em en).toLinearMap = LinearMap.id := by
      ext A i j; simp
    rw [hcomp, Submodule.map_id]
  rwa [hid] at hsymm

/-- Matrix row/column reindexing preserves `RankMetric.minRankDist`. -/
theorem minRankDist_coe_map_reindex {F : Type v} [Field F]
    {m n : Type u} {m' n' : Type u'}
    (em : m ≃ m') (en : n ≃ n') (C : Submodule F (Matrix m n F)) :
    minRankDist ((C.map (Matrix.reindexLinearEquiv F F em en).toLinearMap :
      Submodule F (Matrix m' n' F)) : Set (Matrix m' n' F)) =
      minRankDist (C : Set (Matrix m n F)) := by
  rw [minRankDist_coe_submodule, minRankDist_coe_submodule]
  congr 1; ext r; constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hne, rfl⟩
    refine ⟨A, hA, fun h0 ↦ hne (by simp [h0]), ?_⟩
    simp [Matrix.coe_reindexLinearEquiv]
  · rintro ⟨A, hA, hne, rfl⟩
    refine ⟨Matrix.reindexLinearEquiv F F em en A, ⟨A, hA, rfl⟩,
      (LinearEquiv.map_ne_zero_iff (Matrix.reindexLinearEquiv F F em en)).mpr hne, ?_⟩
    simp [Matrix.coe_reindexLinearEquiv]

/-- Matrix row/column reindexing preserves `RankMetric.IsMTR` across universes. -/
theorem isMTR_map_reindex_iff {F : Type v} [Field F]
    {m n : Type u} {m' n' : Type u'} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (C : Submodule F (Matrix m n F)) :
    IsMTR (C.map (Matrix.reindexLinearEquiv F F em en).toLinearMap) ↔ IsMTR C := by
  rw [isMTR_iff, isMTR_iff]
  have hbot : C.map (Matrix.reindexLinearEquiv F F em en).toLinearMap ≠ ⊥ ↔ C ≠ ⊥ := by
    simp [Submodule.map_eq_bot_iff]
  have hfin : Module.finrank F (C.map (Matrix.reindexLinearEquiv F F em en).toLinearMap) =
      Module.finrank F C :=
    (Matrix.reindexLinearEquiv F F em en).finrank_map_eq C
  rw [hbot, codeTensorRank_map_reindex, hfin, minRankDist_coe_map_reindex]

private structure RingLiftExt {F F' : Type*} [Field F] [Field F'] (φ : F ≃+* F')
    (E' : Type*) where
  val : E'

private def ringLiftExtEquiv {F F' : Type*} [Field F] [Field F'] (φ : F ≃+* F') (E' : Type*) :
    RingLiftExt φ E' ≃ E' where
  toFun := RingLiftExt.val
  invFun := RingLiftExt.mk
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instFieldRingLiftExt {F F' : Type*} [Field F] [Field F']
    (φ : F ≃+* F') (E' : Type*) [Field E'] : Field (RingLiftExt φ E') :=
  (ringLiftExtEquiv φ E').field

private local instance instAlgebraRingLiftExt {F F' : Type*} [Field F] [Field F']
    (φ : F ≃+* F') (E' : Type*) [Field E'] [Algebra F' E'] :
    Algebra F (RingLiftExt φ E') :=
  RingHom.toAlgebra (((ringLiftExtEquiv φ E').ringEquiv.symm.toRingHom.comp
    (algebraMap F' E')).comp (φ : F →+* F'))

private lemma exists_ringEquiv_intertwining
    {F : Type v} {F' : Type v'} [Field F] [Finite F] [Field F']
    {E : Type w} {E' : Type w'} [Field E] [Algebra F E] [Field E'] [Algebra F' E']
    [FiniteDimensional F E] [FiniteDimensional F' E']
    (φ : F ≃+* F') (hdim : Module.finrank F E = Module.finrank F' E') :
    ∃ ψ : E ≃+* E', ∀ (c : F) (x : E), ψ (c • x) = φ c • ψ x := by
  let _ : RingHomInvPair (φ : F →+* F') (φ.symm : F' →+* F) := RingHomInvPair.of_ringEquiv φ
  let _ : RingHomInvPair (φ.symm : F' →+* F) (φ : F →+* F') := RingHomInvPair.of_ringEquiv_symm φ
  let L := RingLiftExt φ E'
  let σRing : L ≃+* E' := (ringLiftExtEquiv φ E').ringEquiv
  let σSemi : L ≃ₛₗ[(φ : F →+* F')] E' :=
    { toFun := σRing
      map_add' := σRing.map_add
      map_smul' := fun c x ↦ by
        change σRing ((algebraMap F L c) * x) = φ c • σRing x
        rw [map_mul, Algebra.smul_def]
        congr 1
      invFun := σRing.symm
      left_inv := σRing.left_inv
      right_inv := σRing.right_inv }
  have hdimL : Module.finrank F L = Module.finrank F' E' := LinearEquiv.finrank_eqₛₗ σSemi
  have : FiniteDimensional F L := Module.finite_of_finrank_pos (by
    rw [hdimL]; exact Module.finrank_pos)
  obtain ⟨e⟩ := exists_algEquiv_of_finrank_eq (F := F) (E₁ := E) (E₂ := L) (hdim.trans hdimL.symm)
  refine ⟨e.toRingEquiv.trans σRing, fun c x ↦ ?_⟩
  change σRing (e (c • x)) = φ c • σRing (e x)
  rw [map_smul]
  exact σSemi.map_smulₛₗ c (e x)

private lemma genGabidulinCode_map_ringEquiv_basis
    {F : Type v} {F' : Type v'} [Field F] [Fintype F] [Field F'] [Fintype F']
    {E : Type w} {E' : Type w'} [Field E] [Algebra F E] [Field E'] [Algebra F' E']
    {ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (hcardF : Fintype.card F = Fintype.card F') (hdim : Module.finrank F E = Module.finrank F' E')
    (s k : ℕ) :
    ∃ (φ : F ≃+* F') (b'' : Module.Basis ι F' E'),
      genGabidulinCode F' E' b'' s k =
        (genGabidulinCode F E b s k).map (φ : F →+* F').toSemilinearMap.mapMatrix := by
  have : Finite F := Finite.of_fintype F
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have : Finite F' := Finite.of_fintype F'
  have : FiniteDimensional F' E' := Module.finite_of_finrank_pos (by
    rw [← hdim]; exact Module.finrank_pos)
  let φ : F ≃+* F' := FiniteField.ringEquivOfCardEq hcardF
  let _ : RingHomInvPair (φ : F →+* F') (φ.symm : F' →+* F) := RingHomInvPair.of_ringEquiv φ
  let _ : RingHomInvPair (φ.symm : F' →+* F) (φ : F →+* F') := RingHomInvPair.of_ringEquiv_symm φ
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_intertwining φ hdim
  let ψSemi : E ≃ₛₗ[(φ : F →+* F')] E' :=
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul' := hψ
      invFun := ψ.symm
      left_inv := ψ.left_inv
      right_inv := ψ.right_inv }
  let b'' : Module.Basis ι F' E' := b.mapₛₗ ψSemi
  have hrepr : ∀ (y : E) (i : ι), b''.repr (ψ y) i = φ (b.repr y i) := fun y i ↦ by
    have hsem : b.semilinearMap (φ : F →+* F') b'' = ψSemi.toLinearMap :=
      b.ext fun j ↦ by
        simp only [Module.Basis.semilinearMap_apply_self, LinearEquiv.coe_toLinearMap, b'',
          Module.Basis.mapₛₗ_apply]
    have := Module.Basis.repr_semilinearMap_apply (φ : F →+* F') b b'' y i
    rwa [hsem] at this
  have hinter : ∀ a : Fin k → E,
      LinearMap.toMatrix b'' b'' (genGabidulinEval F' E' s k (ψ ∘ a)) =
        (φ : F →+* F').toSemilinearMap.mapMatrix
          (LinearMap.toMatrix b b (genGabidulinEval F E s k a)) := by
    intro a; ext i j
    simp only [LinearMap.toMatrix_apply, LinearMap.mapMatrix_apply, Matrix.map_apply,
      RingHom.coe_toSemilinearMap]
    have hb'' : b'' j = ψ (b j) := Module.Basis.mapₛₗ_apply b ψSemi j
    have heval : genGabidulinEval F' E' s k (ψ ∘ a) (b'' j) =
        ψ (genGabidulinEval F E s k a (b j)) := by
      rw [hb'', genGabidulinEval_apply, genGabidulinEval_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, map_pow, hcardF, hdim]; rfl
    rw [heval, hrepr]; rfl
  refine ⟨φ, b'', le_antisymm ?_ ?_⟩
  · intro A hA
    rw [mem_genGabidulinCode_iff] at hA
    rcases hA with ⟨f, hf, rfl⟩
    rw [mem_genGabidulinEndSubmodule_iff] at hf
    rcases hf with ⟨a', rfl⟩
    let a : Fin k → E := ψ.symm ∘ a'
    have hcomp : ψ ∘ a = a' := funext fun l ↦ ψ.apply_symm_apply (a' l)
    refine ⟨LinearMap.toMatrix b b (genGabidulinEval F E s k a),
      mem_genGabidulinCode_iff.mpr ⟨_, mem_genGabidulinEndSubmodule_iff.mpr ⟨a, rfl⟩, rfl⟩, ?_⟩
    rw [← hinter a, hcomp]
  · rintro _ ⟨_, hmem, rfl⟩
    change _ ∈ genGabidulinCode F E b s k at hmem
    rw [mem_genGabidulinCode_iff] at hmem
    rcases hmem with ⟨f, hf, rfl⟩
    rw [mem_genGabidulinEndSubmodule_iff] at hf
    rcases hf with ⟨a, rfl⟩
    exact mem_genGabidulinCode_iff.mpr
      ⟨_, mem_genGabidulinEndSubmodule_iff.mpr ⟨ψ ∘ a, rfl⟩, hinter a⟩

/-- Generalized Gabidulin codes over finite fields of equal cardinality and extensions of equal
degree (with bases indexed by the same finite type `ι`) have equal code tensor rank. -/
theorem codeTensorRank_genGabidulinCode_card_eq
    {F : Type v} {F' : Type v'} [Field F] [Fintype F] [Field F'] [Fintype F']
    {E : Type w} {E' : Type w'} [Field E] [Algebra F E] [Field E'] [Algebra F' E']
    {ι : Type u} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (b' : Module.Basis ι F' E')
    (hcardF : Fintype.card F = Fintype.card F') (hdim : Module.finrank F E = Module.finrank F' E')
    (s k : ℕ) :
    codeTensorRank (genGabidulinCode F E b s k) =
      codeTensorRank (genGabidulinCode F' E' b' s k) := by
  obtain ⟨φ, b'', hcode⟩ := genGabidulinCode_map_ringEquiv_basis b hcardF hdim s k
  rw [codeTensorRank_eq_of_areRectLinearEquiv
      (areRectLinearEquiv_genGabidulinCode_basis b' b'' s k),
    hcode, codeTensorRank_map_ringEquiv]

private lemma genGabidulinCode_reindex_basis
    {F : Type v} [Field F] [Fintype F] {E : Type w} [Field E] [Algebra F E]
    {ι : Type u} {ι' : Type u'} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (b' : Module.Basis ι' F E) (e : ι ≃ ι') (s k : ℕ) :
    genGabidulinCode F E b' s k =
      (genGabidulinCode F E (b'.reindex e.symm) s k).map
        (Matrix.reindexLinearEquiv F F e e).toLinearMap := by
  ext A
  simp only [mem_genGabidulinCode_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    Matrix.coe_reindexLinearEquiv]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨LinearMap.toMatrix (b'.reindex e.symm) (b'.reindex e.symm) f, ⟨f, hf, rfl⟩, ?_⟩
    ext i' j'; simp [LinearMap.toMatrix_apply]
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    refine ⟨f, hf, ?_⟩
    ext i' j'; simp [LinearMap.toMatrix_apply]

/-- Generalized Gabidulin codes over finite fields of equal cardinality and extensions of equal
degree (with arbitrary bases `b : Module.Basis ι F E` and `b' : Module.Basis ι' F' E'` across
arbitrary universes) have equal `RankMetric.codeTensorRank`. -/
theorem codeTensorRank_genGabidulinCode_ringEquiv
    {F : Type v} {F' : Type v'} [Field F] [Fintype F] [Field F'] [Fintype F']
    {E : Type w} {E' : Type w'} [Field E] [Algebra F E] [Field E'] [Algebra F' E']
    {ι : Type u} {ι' : Type u'} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (b : Module.Basis ι F E) (b' : Module.Basis ι' F' E')
    (hcardF : Fintype.card F = Fintype.card F') (hdim : Module.finrank F E = Module.finrank F' E')
    (s k : ℕ) :
    codeTensorRank (genGabidulinCode F E b s k) =
      codeTensorRank (genGabidulinCode F' E' b' s k) := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have : FiniteDimensional F' E' := Module.Finite.of_basis b'
  have hcardι : Fintype.card ι = Fintype.card ι' := by
    rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis b', hdim]
  let e : ι ≃ ι' := Fintype.equivOfCardEq hcardι
  rw [genGabidulinCode_reindex_basis b' e s k, codeTensorRank_map_reindex]
  exact codeTensorRank_genGabidulinCode_card_eq b (b'.reindex e.symm) hcardF hdim s k

/-- Equal scalar-field cardinalities and equal extension degrees preserve `RankMetric.IsMTR`
across generalized Gabidulin codes with arbitrary bases. -/
theorem isMTR_genGabidulinCode_ringEquiv_iff
    {F : Type v} {F' : Type v'} [Field F] [Fintype F] [Field F'] [Fintype F']
    {E : Type w} {E' : Type w'} [Field E] [Algebra F E] [Field E'] [Algebra F' E']
    {ι : Type u} {ι' : Type u'} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (b : Module.Basis ι F E) (b' : Module.Basis ι' F' E')
    (hcardF : Fintype.card F = Fintype.card F') (hdim : Module.finrank F E = Module.finrank F' E')
    (s k : ℕ) :
    IsMTR (genGabidulinCode F E b s k) ↔ IsMTR (genGabidulinCode F' E' b' s k) := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have : FiniteDimensional F' E' := Module.Finite.of_basis b'
  have hcardι : Fintype.card ι = Fintype.card ι' := by
    rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis b', hdim]
  let e : ι ≃ ι' := Fintype.equivOfCardEq hcardι
  rw [genGabidulinCode_reindex_basis b' e s k, isMTR_map_reindex_iff]
  obtain ⟨φ, b'', hcode⟩ := genGabidulinCode_map_ringEquiv_basis b hcardF hdim s k
  rw [(areRectLinearEquiv_genGabidulinCode_basis (b'.reindex e.symm) b'' s k).isMTR_iff, hcode,
    isMTR_map_ringEquiv_iff]

end RingEquivInvariance

/-! ### 3. Byrne--Neri--Ravagnani--Sheekey Tensor-Rank Bounds for `G_{1,s}` and `G_{k,s}` -/

section ByrneNeriBound

/-- For $k = 1$, `genGabidulinEval F E s 1 a` acts by left multiplication by `a 0`, independently of
`s`. -/
theorem genGabidulinEval_one_apply {F : Type v} {E : Type w} [Field F] [Fintype F] [Field E]
    [Algebra F E] (s : ℕ) (a : Fin 1 → E) (x : E) :
    genGabidulinEval F E s 1 a x = a 0 * x := by
  simp [genGabidulinEval_apply]

/-- For $k = 1$, the generalized Gabidulin matrix code `genGabidulinCode F E b s 1` is independent
of the twist parameter `s`. -/
theorem genGabidulinCode_one_indep_s {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s s' : ℕ) :
    genGabidulinCode F E b s 1 = genGabidulinCode F E b s' 1 := by
  have heval : genGabidulinEval F E s 1 = genGabidulinEval F E s' 1 := by
    ext a x; simp
  rw [genGabidulinCode_def, genGabidulinCode_def, genGabidulinEndSubmodule_def,
    genGabidulinEndSubmodule_def,
    heval]

private lemma frobPow_apply_gtr {F : Type*} {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] (m : ℕ) (x : E) :
    ((FiniteField.frobeniusAlgHom F E) ^ m) x = x ^ (Fintype.card F ^ m) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]

private lemma trace_frobPow_gtr {F : Type*} {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (m : ℕ) (z : E) :
    Algebra.trace F E (((FiniteField.frobeniusAlgHom F E) ^ m) z) = Algebra.trace F E z := by
  have : Finite F := Finite.of_fintype F
  have : Finite E := Module.finite_of_finite F
  apply (algebraMap F E).injective
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih, pow_succ', AlgHom.mul_apply, FiniteField.coe_frobeniusAlgHom]
    set w := ((FiniteField.frobeniusAlgHom F E) ^ m) z
    have hfix : (algebraMap F E (Algebra.trace F E w)) ^ Fintype.card F =
        algebraMap F E (Algebra.trace F E w) := by rw [← map_pow, FiniteField.pow_card]
    rw [← hfix, FiniteField.algebraMap_trace_eq_sum_pow F E w,
      FiniteField.algebraMap_trace_eq_sum_pow F E (w ^ Fintype.card F), Nat.card_eq_fintype_card]
    have h1 : ∀ y : E, y ^ Fintype.card F = FiniteField.frobeniusAlgHom F E y := fun y ↦ by
      rw [FiniteField.coe_frobeniusAlgHom]
    symm; rw [h1, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← h1, ← pow_mul, ← pow_mul, mul_comm]

private lemma frobPow_finrank_eq_one_gtr {F : Type*} {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] :
    (FiniteField.frobeniusAlgHom F E) ^ Module.finrank F E = 1 := by
  have : Finite F := Finite.of_fintype F
  have : Finite E := Module.finite_of_finite F
  rw [← FiniteField.orderOf_frobeniusAlgHom (K := F) (L := E), pow_orderOf_eq_one]

private lemma traceRankOneEnd_comp_frobPow {F : Type*} {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (α β : E) {m : ℕ} (hm : m ≤ Module.finrank F E) :
    (traceRankOneEnd F E α β).comp ((FiniteField.frobeniusAlgHom F E) ^ m).toLinearMap =
      traceRankOneEnd F E α
        (((FiniteField.frobeniusAlgHom F E) ^ (Module.finrank F E - m)) β) := by
  ext x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, traceRankOneEnd_apply]
  congr 2
  set σ := FiniteField.frobeniusAlgHom F E
  have hcomp : (σ ^ m) (((σ ^ (Module.finrank F E - m)) β) * x) = β * (σ ^ m) x := by
    rw [map_mul, ← AlgHom.mul_apply, ← pow_add, add_comm m (Module.finrank F E - m),
      Nat.sub_add_cancel hm, frobPow_finrank_eq_one_gtr, AlgHom.one_apply]
  rw [← hcomp]
  exact trace_frobPow_gtr (F := F) (E := E) m _

/-- **Byrne--Neri--Ravagnani--Sheekey Proposition 5.15 (degree-1 case)**: when
$2 [E : F] - 2 \le |F|$,
`codeTensorRank (genGabidulinCode F E b s 1) ≤ 2 * Module.finrank F E - 1`. -/
theorem codeTensorRank_genGabidulinCode_one_le
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s : ℕ)
    (hq : 2 * Module.finrank F E - 2 ≤ Fintype.card F) :
    codeTensorRank (genGabidulinCode F E b s 1) ≤ 2 * Module.finrank F E - 1 := by
  classical
  have : Finite F := Finite.of_fintype F
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have : Finite E := Module.finite_of_finite F
  set n := Module.finrank F E
  have hn : 1 ≤ n := Module.finrank_pos
  by_cases hn1 : n = 1
  · have hle := codeTensorRank_le_card_mul_card (genGabidulinCode F E b s 1)
    have hcard : Fintype.card ι = 1 := by rw [← Module.finrank_eq_card_basis b]; exact hn1
    rw [hcard, mul_one] at hle; omega
  · have hn2 : 2 ≤ n := by omega
    let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
    let θ : E := u
    have htop : IntermediateField.adjoin F {θ} = ⊤ := by
      rw [eq_top_iff]; intro x _
      by_cases hx : x = 0
      · rw [hx]; exact zero_mem _
      · obtain ⟨k, hk⟩ := hu (Units.mk0 x hx)
        have hpow : θ ^ k = x := by simpa [θ] using congrArg Units.val hk
        rw [← hpow]
        exact zpow_mem (IntermediateField.mem_adjoin_simple_self F θ) k
    let pb : PowerBasis F E :=
      PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral θ) htop
    have hdim : pb.dim = n := pb.finrank.symm
    let m : ℕ := 2 * n - 2
    have hm1 : m + 1 = 2 * n - 1 := by omega
    let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
    let t : Fin m → F := fun r ↦ eF.symm (Fin.castLE hq r)
    have ht_inj : Function.Injective t := eF.symm.injective.comp (Fin.castLE_injective hq)
    let P : E →ₗ[F] F[X] :=
      { toFun := fun y ↦ ∑ i : Fin pb.dim, Polynomial.C (pb.basis.repr y i) * Polynomial.X ^ i.val
        map_add' := fun y₁ y₂ ↦ by
          simp only [map_add, FunLike.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r y ↦ by
          simp only [RingHom.id_apply, Finset.smul_sum, Polynomial.smul_eq_C_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul,
            mul_assoc] }
    have haeval_P : ∀ y : E, Polynomial.aeval pb.gen (P y) = y := fun y ↦ by
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_pow]
      conv_rhs => rw [← pb.basis.sum_repr y]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.aeval_C, Polynomial.aeval_X, pb.basis_eq_pow, Algebra.smul_def]
    have hcoeff_P_lt : ∀ (y : E) (i : Fin pb.dim), (P y).coeff i.val = pb.basis.repr y i := by
      intro y i
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i (fun j _ hne ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne)
        (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hcoeff_P_ge : ∀ (y : E) {d : ℕ}, pb.dim ≤ d → (P y).coeff d = 0 := by
      intro y d hd
      simp only [P, LinearMap.coe_mk, AddHom.coe_mk, ← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ by have := i.isLt; omega
    let lastIdx : Fin pb.dim := ⟨n - 1, by omega⟩
    let topCoeff : E →ₗ[F] F := pb.basis.coord lastIdx
    have htopCoeff_eq : ∀ y : E, topCoeff y = (P y).coeff (n - 1) := fun y ↦
      (hcoeff_P_lt y lastIdx).symm
    have hlag : ∀ a x : E, P a * P x =
        Polynomial.C (topCoeff a * topCoeff x) * Lagrange.nodal Finset.univ t +
          ∑ r : Fin m, Polynomial.C ((P a).eval (t r) * (P x).eval (t r)) *
            Lagrange.basis Finset.univ t r := by
      intro a x
      let Q : F[X] :=
        P a * P x - Polynomial.C (topCoeff a * topCoeff x) * Lagrange.nodal Finset.univ t
      have hQ_coeff : ∀ d : ℕ, m ≤ d → Q.coeff d = 0 := fun d hd ↦ by
        simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        have hmul_zero : ∀ p : ℕ × ℕ, m ≤ d → p ∈ Finset.antidiagonal d →
            (d = m → p ≠ (n - 1, n - 1)) → (P a).coeff p.1 * (P x).coeff p.2 = 0 := by
          intro p hd hp hne
          rw [Finset.mem_antidiagonal] at hp
          have hge : n ≤ p.1 ∨ n ≤ p.2 := by
            by_contra! hlt
            by_cases hdm : d = m
            · exact hne hdm (Prod.ext (by omega) (by omega))
            · omega
          rcases hge with h1 | h2
          · rw [hcoeff_P_ge a (hdim ▸ h1), zero_mul]
          · rw [hcoeff_P_ge x (hdim ▸ h2), mul_zero]
        by_cases hdm : d = m
        · subst hdm
          have hnodal : (Lagrange.nodal Finset.univ t).coeff m = 1 := by
            have hdeg : (Lagrange.nodal Finset.univ t).natDegree = m := by
              rw [Lagrange.natDegree_nodal, Finset.card_fin]
            simpa [hdeg] using (Lagrange.nodal_monic (s := Finset.univ) (v := t)).coeff_natDegree
          have hmul : (P a * P x).coeff m = topCoeff a * topCoeff x := by
            rw [Polynomial.coeff_mul, Finset.sum_eq_single (n - 1, n - 1)
              (fun p hp hne ↦ hmul_zero p hd hp fun _ ↦ hne)
              (fun h ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) h)]
            rw [htopCoeff_eq a, htopCoeff_eq x]
          rw [hmul, hnodal, mul_one, sub_self]
        · have hlt : (Lagrange.nodal Finset.univ t).natDegree < d := by
            rw [Lagrange.natDegree_nodal, Finset.card_fin]; omega
          have hmul0 : (P a * P x).coeff d = 0 := by
            rw [Polynomial.coeff_mul]
            exact Finset.sum_eq_zero fun p hp ↦ hmul_zero p hd hp (fun h ↦ absurd h hdm)
          rw [hmul0, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero]
      have hQ_deg : Q.degree < (Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_fin, Polynomial.degree_lt_iff_coeff_zero]; exact hQ_coeff
      have hQ_int := Lagrange.eq_interpolate (s := Finset.univ) (v := t) ht_inj.injOn hQ_deg
      rw [Lagrange.interpolate_apply] at hQ_int
      have hQ_sum : Q = ∑ r : Fin m, Polynomial.C ((P a).eval (t r) * (P x).eval (t r)) *
          Lagrange.basis Finset.univ t r := by
        rw [hQ_int]
        exact Finset.sum_congr rfl fun r _ ↦ by
          simp [Q, Lagrange.eval_nodal_at_node (Finset.mem_univ r)]
      rw [← hQ_sum]; simp [Q]
    let wNodal : E := Polynomial.aeval pb.gen (Lagrange.nodal Finset.univ t)
    let wBasis : Fin m → E := fun r ↦ Polynomial.aeval pb.gen (Lagrange.basis Finset.univ t r)
    obtain ⟨βNodal, hβNodal⟩ := (traceFormEquiv F E).surjective topCoeff
    have hexβ : ∀ r : Fin m, ∃ β : E, ∀ x : E, (P x).eval (t r) = Algebra.trace F E (β * x) :=
      fun r ↦ by
      let φr : E →ₗ[F] F :=
        { toFun := fun x ↦ (P x).eval (t r)
          map_add' := fun x y ↦ by simp
          map_smul' := fun c x ↦ by simp }
      obtain ⟨β, hβ⟩ := (traceFormEquiv F E).surjective φr
      exact ⟨β, fun x ↦ by rw [← traceFormEquiv_apply, hβ]; rfl⟩
    choose βBasis hβBasis using hexβ
    let αFam : Fin (m + 1) → E := Fin.cases wNodal wBasis
    let βFam : Fin (m + 1) → E := Fin.cases βNodal βBasis
    have hspan : genGabidulinEndSubmodule F E s 1 ≤
        Submodule.span F (Set.range fun i ↦ traceRankOneEnd F E (αFam i) (βFam i)) := by
      intro f hf
      rw [mem_genGabidulinEndSubmodule_iff] at hf
      rcases hf with ⟨a, rfl⟩
      have heq : genGabidulinEval F E s 1 a =
          topCoeff (a 0) • traceRankOneEnd F E wNodal βNodal +
            ∑ r : Fin m, (P (a 0)).eval (t r) • traceRankOneEnd F E (wBasis r) (βBasis r) := by
        ext x
        rw [genGabidulinEval_one_apply]
        have hmul_eval := congrArg (Polynomial.aeval pb.gen) (hlag (a 0) x)
        rw [map_mul, haeval_P, haeval_P, map_add, map_mul, Polynomial.aeval_C, map_sum]
          at hmul_eval
        rw [hmul_eval]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          traceRankOneEnd_apply]
        congr 1
        · have htx : topCoeff x = Algebra.trace F E (βNodal * x) := by
            rw [← traceFormEquiv_apply, hβNodal]
          rw [← htx, map_mul, Algebra.smul_def]
          change algebraMap F E _ * algebraMap F E _ * wNodal = _
          ring
        · refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_mul, Polynomial.aeval_C, ← hβBasis r x, map_mul, Algebra.smul_def]
          change algebraMap F E _ * algebraMap F E _ * wBasis r = _
          ring
      rw [heq]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
      refine Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r.succ, rfl⟩)
    have hle := codeTensorRank_map_toMatrix_le_of_span_traceRankOneEnd b hspan
    rw [genGabidulinCode_def]
    exact hm1 ▸ hle

/-- **Byrne--Neri--Ravagnani--Sheekey Proposition 5.15 (exact formula for $k = 1$)**: when
$2 [E : F] - 2 \le |F|$, `codeTensorRank (genGabidulinCode F E b s 1) = 2 * Module.finrank F E - 1`
for every `s : ℕ`. -/
theorem codeTensorRank_genGabidulinCode_one
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s : ℕ)
    (hq : 2 * Module.finrank F E - 2 ≤ Fintype.card F) :
    codeTensorRank (genGabidulinCode F E b s 1) = 2 * Module.finrank F E - 1 := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have hn : 1 ≤ Module.finrank F E := Module.finrank_pos
  have hle := codeTensorRank_genGabidulinCode_one_le b s hq
  have hge := kruskal_codeTensorRank_genGabidulinCode b (s := 1) (k := 1) le_rfl hn
    (Nat.coprime_one_left _)
  rw [genGabidulinCode_one_indep_s b s 1]
  rw [genGabidulinCode_one_indep_s b s 1] at hle
  omega

/-- **Byrne--Neri--Ravagnani--Sheekey Proposition 5.15 (MTR corollary for $k = 1$)**: when
$2 [E : F] - 2 \le |F|$, `genGabidulinCode F E b s 1` is a minimal tensor-rank (`IsMTR`) code. -/
theorem isMTR_genGabidulinCode_one
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s : ℕ)
    (hq : 2 * Module.finrank F E - 2 ≤ Fintype.card F) :
    IsMTR (genGabidulinCode F E b s 1) := by
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have hn : 1 ≤ Module.finrank F E := Module.finrank_pos
  have hs : Nat.Coprime 1 (Module.finrank F E) := Nat.coprime_one_left _
  rw [genGabidulinCode_one_indep_s b s 1, isMTR_iff]
  refine ⟨genGabidulinCode_ne_bot le_rfl hn hs, ?_⟩
  have hfin := finrank_genGabidulinCode (F := F) (E := E) (b := b) (s := 1) (k := 1) hn hs
  have hdist := minRankDist_genGabidulinCode b (s := 1) (k := 1) le_rfl hn hs
  rw [codeTensorRank_genGabidulinCode_one b 1 hq, hfin, hdist, one_mul]; omega

/-- **Byrne--Neri--Ravagnani--Sheekey Proposition 5.15 (general $k$)**: when
$2 [E : F] - 2 \le |F|$, `codeTensorRank (genGabidulinCode F E b s k) ≤
min (Module.finrank F E ^ 2) (k * (2 * Module.finrank F E - 1))`. -/
theorem codeTensorRank_genGabidulinCode_le
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s k : ℕ)
    (hq : 2 * Module.finrank F E - 2 ≤ Fintype.card F) :
    codeTensorRank (genGabidulinCode F E b s k) ≤
      min (Module.finrank F E ^ 2) (k * (2 * Module.finrank F E - 1)) := by
  refine le_min ?_ ?_
  · have hcard : Fintype.card ι = Module.finrank F E := (Module.finrank_eq_card_basis b).symm
    simpa [hcard, sq] using codeTensorRank_le_card_mul_card (genGabidulinCode F E b s k)
  · have : FiniteDimensional F E := Module.Finite.of_basis b
    have hn : 0 < Module.finrank F E := Module.finrank_pos
    obtain ⟨α, β, _, hspan1⟩ := (codeTensorRank_genGabidulinCode_le_iff b).mp
      (codeTensorRank_genGabidulinCode_one_le b 1 hq)
    let R := 2 * Module.finrank F E - 1
    let σ := FiniteField.frobeniusAlgHom F E
    let α' : Fin k × Fin R → E := fun p ↦ α p.2
    let β' : Fin k × Fin R → E :=
      fun p ↦ (σ ^ (Module.finrank F E - (s * p.1.val) % Module.finrank F E)) (β p.2)
    have hspan_k : genGabidulinEndSubmodule F E s k ≤
        Submodule.span F (Set.range fun i : Fin (k * R) ↦
          traceRankOneEnd F E (α' (finProdFinEquiv.symm i)) (β' (finProdFinEquiv.symm i))) := by
      intro f hf
      rw [mem_genGabidulinEndSubmodule_iff] at hf
      rcases hf with ⟨a, rfl⟩
      have heval_sum : genGabidulinEval F E s k a = ∑ j : Fin k,
          (genGabidulinEval F E 1 1 (fun _ ↦ a j)).comp
            (σ ^ ((s * j.val) % Module.finrank F E)).toLinearMap := by
        ext x
        rw [genGabidulinEval_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, genGabidulinEval_one_apply,
          frobPow_apply_gtr]
      rw [heval_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hj1 : genGabidulinEval F E 1 1 (fun _ ↦ a j) ∈ genGabidulinEndSubmodule F E 1 1 :=
        mem_genGabidulinEndSubmodule_iff.mpr ⟨fun _ ↦ a j, rfl⟩
      have hj_span := hspan1 hj1
      let compMap : (E →ₗ[F] E) →ₗ[F] (E →ₗ[F] E) :=
        { toFun := fun g ↦ g.comp (σ ^ ((s * j.val) % Module.finrank F E)).toLinearMap
          map_add' := fun g₁ g₂ ↦ LinearMap.add_comp _ _ _
          map_smul' := fun c g ↦ LinearMap.smul_comp _ _ _ }
      have hmem_map := Submodule.mem_map_of_mem (f := compMap) hj_span
      rw [Submodule.map_span, ← Set.range_comp] at hmem_map
      refine Submodule.span_mono ?_ hmem_map
      rintro _ ⟨r, rfl⟩
      have hlt : (s * j.val) % Module.finrank F E ≤ Module.finrank F E :=
        (Nat.mod_lt _ hn).le
      refine ⟨finProdFinEquiv (j, r), ?_⟩
      simp only [Equiv.symm_apply_apply, Function.comp_apply, compMap, LinearMap.coe_mk,
        AddHom.coe_mk, α', β']
      exact (traceRankOneEnd_comp_frobPow (α r) (β r) hlt).symm
    rw [genGabidulinCode_def]
    exact codeTensorRank_map_toMatrix_le_of_span_traceRankOneEnd b hspan_k

end ByrneNeriBound

/-! ### 4. Byrne--Cotardo Theorem 5.15 (`G_{n-1, s}`) -/

section ByrneCotardo

private lemma pow_add_pow_eq_iff {q x₁ y₁ x₂ y₂ : ℕ} (hq : 2 ≤ q)
    (h : q ^ x₁ + q ^ y₁ = q ^ x₂ + q ^ y₂) :
    (x₁ = x₂ ∧ y₁ = y₂) ∨ (x₁ = y₂ ∧ y₁ = x₂) := by
  have hord : ∀ {a₁ b₁ a₂ b₂ : ℕ}, a₁ ≤ b₁ → a₂ ≤ b₂ → q ^ a₁ + q ^ b₁ = q ^ a₂ + q ^ b₂ →
      a₁ = a₂ ∧ b₁ = b₂ := by
    have hdvd : ∀ {u₁ v₁ u₂ v₂ : ℕ}, u₁ ≤ v₁ → u₂ ≤ v₂ → q ^ u₁ + q ^ v₁ = q ^ u₂ + q ^ v₂ →
        u₁ ≤ u₂ := by
      intro u₁ v₁ u₂ v₂ hu₁ hu₂ he
      by_contra! hlt
      have hdiv : q ^ (u₂ + 1) ∣ q ^ u₂ + q ^ v₂ := by
        rw [← he]
        exact dvd_add (pow_dvd_pow q hlt) (pow_dvd_pow q (by omega))
      by_cases huv : u₂ = v₂
      · subst huv
        have hq2_dvd : q ^ u₂ * q ∣ q ^ u₂ * 2 := by rw [← pow_succ, mul_two]; exact hdiv
        have hq_dvd_2 : q ∣ 2 := (mul_dvd_mul_iff_left (Nat.pow_pos (by omega)).ne').mp hq2_dvd
        have hq2 : q = 2 := by have := Nat.le_of_dvd (by omega) hq_dvd_2; omega
        subst hq2
        have h1 : 2 ^ (u₂ + 1) ≤ 2 ^ u₁ := Nat.pow_le_pow_right (by omega) hlt
        have h2 : 1 ≤ 2 ^ v₁ := Nat.one_le_two_pow
        rw [← two_mul, ← pow_succ'] at he; omega
      · have hlt2 : u₂ + 1 ≤ v₂ := by omega
        have hdiv_u2 : q ^ (u₂ + 1) ∣ q ^ u₂ :=
          (Nat.dvd_add_left (pow_dvd_pow q hlt2)).mp hdiv
        have hle := Nat.le_of_dvd (Nat.pow_pos (by omega)) hdiv_u2
        have hlt_pow : q ^ u₂ < q ^ (u₂ + 1) := by
          rw [pow_succ]; exact lt_mul_of_one_lt_right (Nat.pow_pos (by omega)) (by omega)
        omega
    intro a₁ b₁ a₂ b₂ h₁ h₂ heq
    have ha : a₁ = a₂ := le_antisymm (hdvd h₁ h₂ heq) (hdvd h₂ h₁ heq.symm)
    subst ha
    exact ⟨rfl, Nat.pow_right_injective hq (Nat.add_left_cancel heq)⟩
  rcases le_total x₁ y₁ with h₁ | h₁ <;> rcases le_total x₂ y₂ with h₂ | h₂
  · left; exact hord h₁ h₂ h
  · right; exact hord h₁ h₂ (by rw [h, add_comm])
  · right; exact (hord h₁ h₂ (by rw [add_comm, h])).symm
  · left; exact (hord h₁ h₂ (by rw [add_comm, h, add_comm])).symm

private lemma pow_lt_pow_sub_one {q n k : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (hk : k < n) :
    q ^ k < q ^ n - 1 := by
  have hk1 : q ^ k ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqn : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hmul : 2 * q ^ (n - 1) ≤ q ^ n := by rw [hqn]; exact Nat.mul_le_mul_right _ hq
  have hpos : 2 ≤ q ^ (n - 1) :=
    (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n - 1)).trans
      (Nat.pow_le_pow_left hq (n - 1))
  omega

private lemma pow_add_pow_mod_eq {q n a₁ b₁ a₂ b₂ : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n)
    (ha₁ : a₁ < n) (hb₁ : b₁ < n) (ha₂ : a₂ < n) (hb₂ : b₂ < n)
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂)
    (hmod : (q ^ a₁ + q ^ b₂) % (q ^ n - 1) = (q ^ a₂ + q ^ b₁) % (q ^ n - 1)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hMpos : 0 < q ^ n - 1 :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (pow_lt_pow_sub_one (k := 0) hq hn (by omega))
  by_cases hq3 : 3 ≤ q
  · have hlt : ∀ u v : ℕ, u < n → v < n → q ^ u + q ^ v < q ^ n - 1 := fun u v hu hv ↦ by
      have hu1 : q ^ u ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hv1 : q ^ v ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hqn : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hmul : 3 * q ^ (n - 1) ≤ q ^ n := by rw [hqn]; exact Nat.mul_le_mul_right _ hq3
      have hpos : 2 ≤ q ^ (n - 1) :=
        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n - 1)).trans
          (Nat.pow_le_pow_left (by omega : 2 ≤ q) (n - 1))
      omega
    rw [Nat.mod_eq_of_lt (hlt a₁ b₂ ha₁ hb₂), Nat.mod_eq_of_lt (hlt a₂ b₁ ha₂ hb₁)] at hmod
    rcases pow_add_pow_eq_iff hq hmod with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨ha, hb.symm⟩
    · exact absurd ha h₁
  · have hq2 : q = 2 := by omega
    subst hq2
    by_cases hn2 : n = 2
    · subst hn2
      interval_cases a₁ <;> interval_cases b₁ <;> interval_cases a₂ <;> interval_cases b₂ <;>
        simp_all
    · have hn3 : 3 ≤ n := by omega
      have hqn : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hqn1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
      have h8 : 2 ^ 3 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn3
      have h0k : ∀ k, k < n → 1 + 2 ^ k ≠ 2 ^ n - 1 := fun k hk ↦ by
        have hk1 : 2 ^ k ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hpos : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hne_M : ∀ u v : ℕ, u < n → v < n → 2 ^ u + 2 ^ v ≠ 2 ^ n - 1 := fun u v hu hv heq ↦ by
        rcases Nat.eq_zero_or_pos u with rfl | hu0 <;>
          rcases Nat.eq_zero_or_pos v with rfl | hv0
        · omega
        · exact h0k v hv (by simpa using heq)
        · exact h0k u hu (by simpa [add_comm] using heq)
        · have heven1 : 2 ∣ 2 ^ u + 2 ^ v :=
            dvd_add (dvd_pow_self 2 hu0.ne') (dvd_pow_self 2 hv0.ne')
          have heven2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
          rw [heq] at heven1
          have h1 := Nat.dvd_sub heven2 heven1
          rw [Nat.sub_sub_self (by omega)] at h1; omega
      have hle_2n : ∀ u v : ℕ, u < n → v < n → 2 ^ u + 2 ^ v ≤ 2 ^ n := fun u v hu hv ↦ by
        have hu1 : 2 ^ u ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hv1 : 2 ^ v ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h_eq_2n : ∀ u v : ℕ, u < n → v < n → 2 ^ u + 2 ^ v = 2 ^ n →
          u = n - 1 ∧ v = n - 1 := fun u v hu hv heq ↦ by
        by_contra! hne
        have hpow : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
        by_cases hu_lt : u < n - 1
        · have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : u ≤ n - 2)
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : v ≤ n - 1); omega
        · have hu_eq : u = n - 1 := by omega
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : v ≤ n - 2)
          rw [hu_eq] at heq; omega
      have hmod_2n : 2 ^ n % (2 ^ n - 1) = 1 := by
        have heq : 2 ^ n = (2 ^ n - 1) + 1 := by omega
        conv_lhs => arg 1; rw [heq]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hlt_pair : ∀ {u₁ v₁ u₂ v₂ : ℕ}, u₁ < n → v₁ < n → u₂ < n → v₂ < n →
          u₁ ≠ v₂ → (2 ^ u₁ + 2 ^ v₁) % (2 ^ n - 1) = (2 ^ u₂ + 2 ^ v₂) % (2 ^ n - 1) →
          2 ^ u₁ + 2 ^ v₁ < 2 ^ n - 1 := by
        intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hne_diag hm
        have hle := hle_2n u₁ v₁ hu₁ hv₁; have hne := hne_M u₁ v₁ hu₁ hv₁
        by_contra! hge
        have heq2n : 2 ^ u₁ + 2 ^ v₁ = 2 ^ n := by omega
        have ⟨hu1_eq, _⟩ := h_eq_2n u₁ v₁ hu₁ hv₁ heq2n
        rw [heq2n, hmod_2n] at hm
        have hle2 := hle_2n u₂ v₂ hu₂ hv₂; have hne2 := hne_M u₂ v₂ hu₂ hv₂
        by_cases hlt2 : 2 ^ u₂ + 2 ^ v₂ < 2 ^ n - 1
        · rw [Nat.mod_eq_of_lt hlt2] at hm
          have hp1 : 1 ≤ 2 ^ u₂ := Nat.one_le_two_pow
          have hp2 : 1 ≤ 2 ^ v₂ := Nat.one_le_two_pow; omega
        · have heq2n' : 2 ^ u₂ + 2 ^ v₂ = 2 ^ n := by omega
          exact hne_diag (hu1_eq.trans (h_eq_2n u₂ v₂ hu₂ hv₂ heq2n').2.symm)
      have hlt1 := hlt_pair ha₁ hb₂ ha₂ hb₁ h₁ hmod
      have hlt2 := hlt_pair ha₂ hb₁ ha₁ hb₂ h₂ hmod.symm
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      rcases pow_add_pow_eq_iff (by omega) hmod with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨ha, hb.symm⟩
      · exact absurd ha h₁

private lemma exp_pairwise_distinct {q n : ℕ} (hq : 2 ≤ q) (hn : 2 ≤ n) (iStar : Fin n) :
    let M := q ^ n - 1
    let d : Fin n → Fin n → ℕ := fun i j ↦ (q ^ j.val * (M - q ^ iStar.val + q ^ i.val)) % M
    (∀ i ∈ Finset.univ.erase iStar, ∀ j : Fin n, d i j ≠ 0) ∧
      (∀ i₁ ∈ Finset.univ.erase iStar, ∀ i₂ ∈ Finset.univ.erase iStar,
        ∀ j₁ j₂ : Fin n, d i₁ j₁ = d i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) := by
  intro M d
  have hMpos : 0 < M :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (pow_lt_pow_sub_one (k := 0) hq hn (by omega))
  have : NeZero M := ⟨hMpos.ne'⟩
  have hqpow_lt : ∀ k : Fin n, q ^ k.val < M := fun k ↦ pow_lt_pow_sub_one hq hn k.isLt
  have hqn_zmod : (q : ZMod M) ^ n = 1 := by
    have h1 : ((q ^ n : ℕ) : ZMod M) = ((M + 1 : ℕ) : ZMod M) := by
      congr 1; dsimp only [M]; omega
    simpa [ZMod.natCast_self] using h1
  have hqpow_mod : ∀ x : ℕ, (q : ZMod M) ^ x = (q : ZMod M) ^ (x % n) := fun x ↦ by
    conv_lhs => rw [← Nat.div_add_mod x n, pow_add, pow_mul, hqn_zmod, one_pow, one_mul]
  have hd_cast : ∀ i j : Fin n,
      (d i j : ZMod M) =
        (q : ZMod M) ^ j.val * ((q : ZMod M) ^ i.val - (q : ZMod M) ^ iStar.val) := fun i j ↦ by
    dsimp only [d]; rw [ZMod.natCast_mod]; push_cast
    rw [Nat.cast_sub (hqpow_lt iStar).le, ZMod.natCast_self, zero_sub]
    push_cast; ring
  constructor
  · intro i hi j hd0
    have hne : i ≠ iStar := (Finset.mem_erase.mp hi).1
    have hzc : (d i j : ZMod M) = 0 := by rw [hd0, Nat.cast_zero]
    rw [hd_cast] at hzc
    have hmul := congrArg (fun z : ZMod M ↦ (q : ZMod M) ^ (n - j.val) * z) hzc
    simp only [mul_zero] at hmul
    have hj_add : (q : ZMod M) ^ (n - j.val) * (q : ZMod M) ^ j.val = 1 := by
      rw [← pow_add, Nat.sub_add_cancel j.isLt.le, hqn_zmod]
    rw [← mul_assoc, hj_add, one_mul, sub_eq_zero] at hmul
    have hval := congrArg ZMod.val hmul
    have hv (x : Fin n) : ((q : ZMod M) ^ x.val).val = q ^ x.val := by
      rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (hqpow_lt x)]
    rw [hv i, hv iStar] at hval
    exact hne (Fin.ext (Nat.pow_right_injective hq hval))
  · intro i₁ hi₁ i₂ hi₂ j₁ j₂ heq
    have hne₁ : i₁ ≠ iStar := (Finset.mem_erase.mp hi₁).1
    have hne₂ : i₂ ≠ iStar := (Finset.mem_erase.mp hi₂).1
    have hzc : (d i₁ j₁ : ZMod M) = (d i₂ j₂ : ZMod M) := congrArg (Nat.cast (R := ZMod M)) heq
    rw [hd_cast, hd_cast] at hzc
    simp only [mul_sub, ← pow_add] at hzc
    rw [hqpow_mod (j₁.val + i₁.val), hqpow_mod (j₁.val + iStar.val),
      hqpow_mod (j₂.val + i₂.val), hqpow_mod (j₂.val + iStar.val)] at hzc
    have hswap : ((q ^ ((j₁.val + i₁.val) % n) + q ^ ((j₂.val + iStar.val) % n) : ℕ) : ZMod M) =
        ((q ^ ((j₂.val + i₂.val) % n) + q ^ ((j₁.val + iStar.val) % n) : ℕ) : ZMod M) := by
      push_cast; linear_combination hzc
    have hmod_nat : (q ^ ((j₁.val + i₁.val) % n) + q ^ ((j₂.val + iStar.val) % n)) % M =
        (q ^ ((j₂.val + i₂.val) % n) + q ^ ((j₁.val + iStar.val) % n)) % M := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val hswap
    have hdiff (a b : Fin n) (hab : a ≠ iStar) : (b.val + a.val) % n ≠ (b.val + iStar.val) % n :=
      fun h ↦ by
        have h1 : a.val % n = iStar.val % n := Nat.ModEq.add_left_cancel' b.val h
        rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt iStar.isLt] at h1
        exact hab (Fin.ext h1)
    have ⟨ha, hb⟩ := pow_add_pow_mod_eq hq hn (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (hdiff i₁ j₁ hne₁) (hdiff i₂ j₂ hne₂)
      hmod_nat
    have hj : j₁ = j₂ := by
      have h1 : j₁.val % n = j₂.val % n := Nat.ModEq.add_right_cancel' iStar.val hb
      rw [Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at h1; exact Fin.ext h1
    subst hj
    have hi : i₁ = i₂ := by
      have h1 : i₁.val % n = i₂.val % n := Nat.ModEq.add_left_cancel' j₁.val ha
      rw [Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at h1; exact Fin.ext h1
    exact ⟨hi, rfl⟩

private lemma lineSubmodule_eq_span_traceRankOneEnd
    {F : Type v} {E : Type w} [Field F] [Fintype F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (hn2 : 2 ≤ Module.finrank F E)
    (iStar : Fin (Module.finrank F E)) :
    let Φ : (E →ₗ[F] E) →ₗ[F] E :=
      (LinearMap.proj iStar).comp (frobCoeffEquiv F E).symm.toLinearMap
    let W : Submodule F (E →ₗ[F] E) := (F ∙ (1 : E)).comap Φ
    let T : Set (E →ₗ[F] E) :=
      {f | ∃ β : E, β ≠ 0 ∧
        f = traceRankOneEnd F E ((β ^ (Fintype.card F ^ iStar.val))⁻¹) β}
    W = Submodule.span F T := by
  classical
  intro Φ W T
  have : Finite F := Finite.of_fintype F
  have : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  let n := Module.finrank F E
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let S : Submodule F (E →ₗ[F] E) := Submodule.span F T
  have hS_le_W : S ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    dsimp only [W]
    rw [SetLike.mem_coe, Submodule.mem_comap]
    dsimp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.proj_apply]
    rw [frobCoeffEquiv_symm_traceRankOneEnd, inv_mul_cancel₀ (pow_ne_zero _ hβ)]
    exact Submodule.subset_span (Set.mem_singleton 1)
  refine le_antisymm ?_ hS_le_W
  by_contra hnot
  rw [not_le_iff_exists_mem_notMem] at hnot
  rcases hnot with ⟨w₀, hw₀W, hw₀S⟩
  have : Module.Projective F ((E →ₗ[F] E) ⧸ S) := Module.Projective.of_free
  obtain ⟨ℓ, hℓw₀, hℓS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw₀S this
  let ℓV : (Fin n → E) →ₗ[F] F := ℓ.comp (frobCoeffEquiv F E).toLinearMap
  have hex_u : ∀ i : Fin n, ∃ u : E, ∀ y : E,
      ℓV (Pi.single i y) = Algebra.trace F E (u * y) := fun i ↦ by
    let ψi : E →ₗ[F] F := ℓV.comp (LinearMap.single F (fun _ : Fin n ↦ E) i)
    obtain ⟨u, hu⟩ := (traceFormEquiv F E).surjective ψi
    exact ⟨u, fun y ↦ by rw [← traceFormEquiv_apply, hu]; rfl⟩
  choose u hu using hex_u
  have hℓV_eq : ∀ c : Fin n → E, ℓV c = ∑ i : Fin n, Algebra.trace F E (u i * c i) := fun c ↦ by
    have hdecomp : c = ∑ i : Fin n, Pi.single i (c i) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hu i (c i)
  have hMpos : 0 < q ^ n - 1 :=
    Nat.lt_of_le_of_lt (Nat.zero_le _) (pow_lt_pow_sub_one (k := 0) hq2 hn2 (by omega))
  let M : ℕ := q ^ n - 1
  let d : Fin n → Fin n → ℕ := fun i j ↦ (q ^ j.val * (M - q ^ iStar.val + q ^ i.val)) % M
  have hcardE : Fintype.card E = q ^ n := Module.card_eq_pow_finrank
  have hqpow_lt : q ^ iStar.val ≤ M := (pow_lt_pow_sub_one hq2 hn2 iStar.isLt).le
  let lam : E := algebraMap F E (Algebra.trace F E (u iStar))
  let P : E[X] := Polynomial.C lam +
    ∑ i ∈ Finset.univ.erase iStar, ∑ j : Fin n,
      Polynomial.C ((u i) ^ (q ^ j.val)) * Polynomial.X ^ (d i j)
  have hP_eval : ∀ β : E, β ≠ 0 → P.eval β = 0 := fun β hβ ↦ by
    let fβ := traceRankOneEnd F E ((β ^ (q ^ iStar.val))⁻¹) β
    have hfβ_mem : fβ ∈ S := Submodule.subset_span ⟨β, hβ, rfl⟩
    have hℓfβ : ℓ fβ = 0 := by
      have hm : ℓ fβ ∈ Submodule.map ℓ S := ⟨fβ, hfβ_mem, rfl⟩
      rwa [hℓS, Submodule.mem_bot] at hm
    have hℓV_fβ : ℓV ((frobCoeffEquiv F E).symm fβ) = 0 := by
      dsimp only [ℓV]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      exact hℓfβ
    rw [hℓV_eq] at hℓV_fβ
    have halg0 := congrArg (algebraMap F E) hℓV_fβ
    rw [map_zero, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)] at halg0
    have hiStar_term : algebraMap F E
        (Algebra.trace F E (u iStar * (frobCoeffEquiv F E).symm fβ iStar)) = lam := by
      rw [frobCoeffEquiv_symm_traceRankOneEnd, inv_mul_cancel₀ (pow_ne_zero _ hβ), mul_one]
    have hβM : β ^ M = 1 := by
      rw [show M = Fintype.card E - 1 by rw [hcardE]]
      exact FiniteField.pow_card_sub_one_eq_one β hβ
    have hβinv : (β ^ (q ^ iStar.val))⁻¹ = β ^ (M - q ^ iStar.val) := by
      rw [inv_eq_iff_eq_inv]; apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, add_comm, Nat.sub_add_cancel hqpow_lt, hβM]
    have hrest : ∀ i ∈ Finset.univ.erase iStar,
        algebraMap F E (Algebra.trace F E (u i * (frobCoeffEquiv F E).symm fβ i)) =
        ∑ j : Fin n, (u i) ^ (q ^ j.val) * β ^ (d i j) := fun i _ ↦ by
      rw [frobCoeffEquiv_symm_traceRankOneEnd, hβinv, ← pow_add,
        FiniteField.algebraMap_trace_eq_sum_pow F E, Nat.card_eq_fintype_card,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← pow_mul, mul_comm (M - q ^ iStar.val + q ^ i.val) (q ^ j.val)]
      congr 1
      conv_lhs => rw [← Nat.div_add_mod (q ^ j.val * (M - q ^ iStar.val + q ^ i.val)) M,
        pow_add, pow_mul, hβM, one_pow, one_mul]
    rw [hiStar_term, Finset.sum_congr rfl hrest] at halg0
    rw [← Polynomial.coe_evalRingHom]
    dsimp only [P]
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    exact halg0
  have hP_deg : P.natDegree < M := by
    have hC_deg : (Polynomial.C lam).natDegree < M := by rw [Polynomial.natDegree_C]; exact hMpos
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hC_deg ?_)
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ((Finset.sup_lt_iff hMpos).mpr ?_)
    intro i _
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ((Finset.sup_lt_iff hMpos).mpr ?_)
    intro j _
    change (Polynomial.C ((u i) ^ (q ^ j.val)) * Polynomial.X ^ (d i j)).natDegree < M
    by_cases hu0 : (u i) ^ (q ^ j.val) = 0
    · simp only [hu0, map_zero, zero_mul, Polynomial.natDegree_zero]; exact hMpos
    · rw [Polynomial.natDegree_C_mul hu0, Polynomial.natDegree_X_pow]; exact Nat.mod_lt _ hMpos
  have hP0 : P = 0 := by
    by_contra hPne
    let S₀ : Finset E := Finset.univ.filter (· ≠ 0)
    have hS₀_sub : S₀.val ⊆ P.roots := fun β hβ ↦
      (Polynomial.mem_roots hPne).mpr (hP_eval β (Finset.mem_filter.mp hβ).2)
    have hle_roots : S₀.card ≤ Multiset.card P.roots :=
      Multiset.card_le_card ((Multiset.le_iff_subset S₀.nodup).mpr hS₀_sub)
    have hS₀_card : S₀.card = M := by
      have hcompl : S₀ = (Finset.univ : Finset E).erase 0 := by ext x; simp [S₀, and_comm]
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardE]
    have hdeg := Polynomial.card_roots' P
    omega
  obtain ⟨hd0, hd_inj⟩ := exp_pairwise_distinct hq2 hn2 iStar
  let i0 : Fin n := ⟨0, by omega⟩
  have hu_zero : ∀ i ∈ Finset.univ.erase iStar, u i = 0 := fun i hi ↦ by
    have hcoeff := congrArg (fun p : E[X] ↦ p.coeff (d i i0)) hP0
    dsimp only [P] at hcoeff
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
      ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    have hC0 : (if d i i0 = 0 then lam else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (hd0 i hi i0)
    rw [hC0, zero_add, Finset.sum_eq_single i (fun i' hi' hne ↦ ?_) (fun h ↦ absurd hi h)]
      at hcoeff
    · rw [Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
      rw [Finset.sum_eq_single i0 (fun j _ hne ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hcoeff
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff
        simpa only [i0, Fin.val_zero, pow_zero, pow_one] using hcoeff
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ by
          dsimp only [d, M, n] at h
          exact absurd (hd_inj i hi i hi i0 j h).2.symm hne
    · rw [Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun h ↦ by
          dsimp only [d, M, n] at h
          exact absurd (hd_inj i hi i' hi' i0 j h).1.symm hne
  have hlam0 : lam = 0 := by
    have hcoeff := congrArg (fun p : E[X] ↦ p.coeff 0) hP0
    dsimp only [P] at hcoeff
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    have hsum0 : ∑ i ∈ Finset.univ.erase iStar, (Polynomial.lcoeff E 0)
        (∑ j : Fin n, Polynomial.C ((u i) ^ (q ^ j.val)) * Polynomial.X ^ (d i j)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hd0 i hi j)
    rwa [hsum0, add_zero] at hcoeff
  have htr0 : Algebra.trace F E (u iStar) = 0 :=
    (algebraMap F E).injective (by simpa [lam] using hlam0)
  have hw₀_eval : ℓ w₀ = 0 := by
    have hℓw₀_eq : ℓ w₀ = ℓV ((frobCoeffEquiv F E).symm w₀) := by
      dsimp only [ℓV]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [hℓw₀_eq, hℓV_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hw₀W
    have ht1 : Algebra.trace F E (u iStar * (frobCoeffEquiv F E).symm w₀ iStar) = 0 := by
      have hphi : (frobCoeffEquiv F E).symm w₀ iStar = Φ w₀ := rfl
      rw [hphi, ← hr, Algebra.mul_smul_comm, mul_one, map_smul, htr0, smul_zero]
    have ht2 : ∑ i ∈ Finset.univ.erase iStar,
        Algebra.trace F E (u i * (frobCoeffEquiv F E).symm w₀ i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hu_zero i hi, zero_mul, map_zero]
    rw [ht1, ht2, add_zero]
  exact hℓw₀ hw₀_eval

private lemma finrank_lineSubmodule
    {F : Type v} {E : Type w} [Field F] [Fintype F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (iStar : Fin (Module.finrank F E)) :
    let Φ : (E →ₗ[F] E) →ₗ[F] E :=
      (LinearMap.proj iStar).comp (frobCoeffEquiv F E).symm.toLinearMap
    let W : Submodule F (E →ₗ[F] E) := (F ∙ (1 : E)).comap Φ
    Module.finrank F W = Module.finrank F E ^ 2 - Module.finrank F E + 1 := by
  classical
  intro Φ W
  have hΦ_surj : Function.Surjective Φ := fun y ↦
    ⟨frobCoeffEquiv F E (Pi.single iStar y), by
      dsimp only [Φ]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.proj_apply, Pi.single_eq_same]⟩
  have hrngΦ : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr hΦ_surj
  have hnullΦ := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrngΦ, finrank_top, Module.finrank_linearMap, ← sq] at hnullΦ
  let ψ : W →ₗ[F] (F ∙ (1 : E)) :=
    { toFun := fun w ↦ ⟨Φ w.val, w.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ ↦
    ⟨⟨frobCoeffEquiv F E (Pi.single iStar y), by
      change Φ (frobCoeffEquiv F E (Pi.single iStar y)) ∈ F ∙ (1 : E)
      dsimp only [Φ]
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
        LinearMap.proj_apply, Pi.single_eq_same]
      exact hy⟩, Subtype.ext <| by
        dsimp only [ψ, Φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
          LinearMap.proj_apply, Pi.single_eq_same]⟩
  let eKer : LinearMap.ker ψ ≃ₗ[F] LinearMap.ker Φ :=
    { toFun := fun ⟨⟨f, _⟩, hf⟩ ↦ ⟨f, by
        rw [LinearMap.mem_ker]; exact congrArg Subtype.val (LinearMap.mem_ker.mp hf)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨f, hf⟩ ↦ ⟨⟨f, by
        change Φ f ∈ F ∙ (1 : E)
        rw [LinearMap.mem_ker.mp hf]; exact Submodule.zero_mem _⟩, by
          rw [LinearMap.mem_ker]; exact Subtype.ext (LinearMap.mem_ker.mp hf)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hnullψ := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, finrank_span_singleton one_ne_zero,
    eKer.finrank_eq] at hnullψ
  have hle : Module.finrank F E ≤ Module.finrank F E ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  omega

private lemma exists_fin_span_of_span_eq {F : Type*} {V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {W : Submodule F V} {T : Set V} {m : ℕ}
    (hWS : W = Submodule.span F T) (hfin : Module.finrank F W = m) :
    ∃ f : Fin m → V, (∀ r, f r ∈ T) ∧ W ≤ Submodule.span F (Set.range f) := by
  have hrec : ∀ k : ℕ, ∀ S : Submodule F V, S ≤ W → Module.finrank F S + k = m →
      ∃ f : Fin k → V, (∀ r, f r ∈ T) ∧ W ≤ S ⊔ Submodule.span F (Set.range f) := by
    intro k
    induction k with
    | zero =>
      intro S hSW hdim
      have hW : S = W := Submodule.eq_of_le_of_finrank_eq hSW (by omega)
      exact ⟨Fin.elim0, fun r ↦ r.elim0, by rw [hW]; exact le_sup_left⟩
    | succ k ih =>
      intro S hSW hdim
      have hnot : ¬ W ≤ S := fun hle ↦ by
        have hSW_eq : S = W := Submodule.eq_of_le_of_finrank_eq hSW
          (le_antisymm (Submodule.finrank_mono hSW) (Submodule.finrank_mono hle))
        have hfin_eq : Module.finrank F S = Module.finrank F W :=
          congrArg (fun M : Submodule F V ↦ Module.finrank F M) hSW_eq
        omega
      have hex : ∃ v ∈ T, v ∉ S := by
        by_contra! hsub; exact hnot (hWS ▸ Submodule.span_le.mpr hsub)
      rcases hex with ⟨v, hvT, hvS⟩
      have hv0 : v ≠ 0 := fun h0 ↦ hvS (h0 ▸ S.zero_mem)
      have hvW : v ∈ W := hWS ▸ Submodule.subset_span hvT
      have hdisj : Disjoint S (F ∙ v) := Submodule.disjoint_span_singleton.mpr (absurd · hvS)
      have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq S (F ∙ v)
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hsum_dim
      obtain ⟨f, hfT, hfW⟩ := ih (S ⊔ F ∙ v)
        (sup_le hSW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))) (by omega)
      refine ⟨Fin.cons v f, Fin.cases hvT hfT, hfW.trans ?_⟩
      have hrange : Set.range (Fin.cons v f) = insert v (Set.range f) := by
        ext x; simp only [Set.mem_range, Set.mem_insert_iff]
        refine ⟨fun ⟨r, hr⟩ ↦ hr ▸ Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) r, ?_⟩
        rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
      rw [hrange, Submodule.span_insert, sup_assoc]
  obtain ⟨f, hfT, hfW⟩ := hrec m ⊥ bot_le (by simp)
  exact ⟨f, hfT, by simpa using hfW⟩

/-- **Byrne--Cotardo Theorem 5.15**: for any finite field $F$, extension $E / F$ of degree
$n = [E : F] \ge 2$, and twist parameter $s$ coprime to $n$,
`codeTensorRank (genGabidulinCode F E b s (n - 1)) = n ^ 2 - n + 1`. -/
theorem codeTensorRank_genGabidulinCode_sub_one
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ}
    (hn2 : 2 ≤ Module.finrank F E) (hs : Nat.Coprime s (Module.finrank F E)) :
    codeTensorRank (genGabidulinCode F E b s (Module.finrank F E - 1)) =
      Module.finrank F E ^ 2 - Module.finrank F E + 1 := by
  classical
  have : Finite F := Finite.of_fintype F
  have : FiniteDimensional F E := Module.Finite.of_basis b
  let n := Module.finrank F E
  let q := Fintype.card F
  have hlower : n ^ 2 - n + 1 ≤ codeTensorRank (genGabidulinCode F E b s (n - 1)) := by
    have hk := kruskal_codeTensorRank_genGabidulinCode b (s := s) (k := n - 1) (by omega)
      (by omega) hs
    have hsub1 : n - (n - 1) = 1 := by omega
    have hsq : (n - 1) * n = n ^ 2 - n := by rw [Nat.mul_sub_right_distrib, one_mul, sq]
    rwa [hsub1, hsq] at hk
  let iStar : Fin (Module.finrank F E) := ⟨(s * (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  let Φ : (E →ₗ[F] E) →ₗ[F] E :=
    (LinearMap.proj iStar).comp (frobCoeffEquiv F E).symm.toLinearMap
  let W : Submodule F (E →ₗ[F] E) := (F ∙ (1 : E)).comap Φ
  have hC_le_W : genGabidulinEndSubmodule F E s (n - 1) ≤ W := fun f hf ↦ by
    rw [Submodule.mem_comap]
    have hzero :=
        (mem_genGabidulinEndSubmodule_iff_frobCoeff (by omega) hs).mp hf iStar fun j hj ↦ by
      have hdvd : n ∣ s * ((n - 1) - j.val) := by
        rw [Nat.mul_sub]; exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left s (by omega))).mp hj
      have hsub := Nat.eq_zero_of_dvd_of_lt (hs.symm.dvd_of_dvd_mul_left hdvd) (by omega)
      have hjlt := j.isLt; omega
    change (frobCoeffEquiv F E).symm f iStar ∈ F ∙ (1 : E)
    rw [hzero]; exact Submodule.zero_mem _
  let T : Set (E →ₗ[F] E) :=
    {f : E →ₗ[F] E | ∃ β : E, β ≠ 0 ∧ f = traceRankOneEnd F E ((β ^ (q ^ iStar.val))⁻¹) β}
  have hWS : W = Submodule.span F T := lineSubmodule_eq_span_traceRankOneEnd hn2 iStar
  have hfinW : Module.finrank F W = n ^ 2 - n + 1 := finrank_lineSubmodule iStar
  obtain ⟨f, hfT, hfW⟩ := exists_fin_span_of_span_eq hWS hfinW
  choose βr _ hβr using hfT
  let αr : Fin (n ^ 2 - n + 1) → E := fun r ↦ (βr r ^ (q ^ iStar.val))⁻¹
  have hspan_C : genGabidulinEndSubmodule F E s (n - 1) ≤
      Submodule.span F (Set.range fun r ↦ traceRankOneEnd F E (αr r) (βr r)) := by
    refine hC_le_W.trans (hfW.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨r, (hβr r).symm⟩
  have hupper : codeTensorRank (genGabidulinCode F E b s (n - 1)) ≤ n ^ 2 - n + 1 := by
    rw [genGabidulinCode_def]
    exact codeTensorRank_map_toMatrix_le_of_span_traceRankOneEnd b hspan_C
  exact le_antisymm hupper hlower

/-- **Byrne--Cotardo Theorem 5.15 (MTR corollary)**: for any finite field $F$, extension $E / F$
of degree $n = [E : F] \ge 2$, and twist parameter $s$ coprime to $n$,
`genGabidulinCode F E b s (n - 1)` is a minimal tensor-rank (`IsMTR`) code. -/
theorem isMTR_genGabidulinCode_sub_one
    {F : Type v} {E : Type w} {ι : Type u} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ}
    (hn2 : 2 ≤ Module.finrank F E) (hs : Nat.Coprime s (Module.finrank F E)) :
    IsMTR (genGabidulinCode F E b s (Module.finrank F E - 1)) := by
  let n := Module.finrank F E
  have hne : genGabidulinCode F E b s (n - 1) ≠ ⊥ :=
    genGabidulinCode_ne_bot (by omega) (by omega) hs
  have hfin := finrank_genGabidulinCode (F := F) (E := E) (b := b) (s := s) (k := n - 1)
    (by omega) hs
  have hdist := minRankDist_genGabidulinCode b (s := s) (k := n - 1) (by omega) (by omega) hs
  have htrk := codeTensorRank_genGabidulinCode_sub_one b hn2 hs
  rw [isMTR_iff, hfin, hdist, htrk]
  refine ⟨hne, ?_⟩
  have hsub1 : Module.finrank F E - (n - 1) = 1 := by omega
  have hsq : (n - 1) * Module.finrank F E = Module.finrank F E ^ 2 - Module.finrank F E := by
    rw [Nat.mul_sub_right_distrib, one_mul, sq]
  have hle : Module.finrank F E ≤ Module.finrank F E ^ 2 := by rw [sq]; exact Nat.le_mul_self _
  rw [hsub1, hsq]; omega

end ByrneCotardo

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete witness over `GaloisField 2 2 / ZMod 2` ($n = 2$, $k = 1$):
`codeTensorRank (genGabidulinCode (ZMod 2) (GaloisField 2 2) (Module.finBasis _ _) 1 1) = 3` and
`IsMTR`. -/
theorem codeTensorRank_genGabidulinCode_galoisField_two_two_one :
    let F := ZMod 2
    let E := GaloisField 2 2
    let b := Module.finBasis F E
    let C := genGabidulinCode F E b 1 1
    codeTensorRank C = 3 ∧ IsMTR C := by
  let F := ZMod 2; let E := GaloisField 2 2; let b := Module.finBasis F E
  let C := genGabidulinCode F E b 1 1
  have hdim : Module.finrank F E = 2 := GaloisField.finrank 2 two_ne_zero
  have hq : 2 * Module.finrank F E - 2 ≤ Fintype.card F := by rw [hdim, ZMod.card]
  exact ⟨by rw [codeTensorRank_genGabidulinCode_one b 1 hq, hdim],
    isMTR_genGabidulinCode_one b 1 hq⟩

/-- Concrete witness over `GaloisField 2 3 / ZMod 2` ($n = 3$, $k = 2$):
`codeTensorRank (genGabidulinCode (ZMod 2) (GaloisField 2 3) (Module.finBasis _ _) 1 2) = 7` and
`IsMTR`. -/
theorem codeTensorRank_genGabidulinCode_galoisField_two_three_two :
    let F := ZMod 2
    let E := GaloisField 2 3
    let b := Module.finBasis F E
    let C := genGabidulinCode F E b 1 2
    codeTensorRank C = 7 ∧ IsMTR C := by
  let F := ZMod 2; let E := GaloisField 2 3; let b := Module.finBasis F E
  let C := genGabidulinCode F E b 1 2
  have hdim : Module.finrank F E = 3 := GaloisField.finrank 2 (by norm_num)
  have hsub : Module.finrank F E - 1 = 2 := by rw [hdim]
  have htrk : codeTensorRank C = 7 := by
    have h := codeTensorRank_genGabidulinCode_sub_one b (s := 1) (by omega) (Nat.coprime_one_left _)
    rw [hsub] at h; rw [h, hdim]; norm_num
  have hmtr : IsMTR C := by
    have h := isMTR_genGabidulinCode_sub_one b (s := 1) (by omega) (Nat.coprime_one_left _)
    rwa [hsub] at h
  exact ⟨htrk, hmtr⟩

end ConcreteWitnesses

end RankMetric

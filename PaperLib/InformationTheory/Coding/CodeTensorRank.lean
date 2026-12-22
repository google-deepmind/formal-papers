module

public import PaperLib.InformationTheory.Coding.RankDistance
public import PaperLib.LinearAlgebra.PiTensorProduct.SliceSpace
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Generator Tensors, Code Tensor Rank, Lower Bounds, and MTR Codes

This module develops the bilinear-complexity (tensor-rank) theory of linear matrix rank-metric
codes over arbitrary and finite fields (Byrne--Neri--Ravagnani--Sheekey 2019), proved under
standard Lean axioms:

1. **Generator tensors and code tensor rank**: `RankMetric.IsGeneratorTensor`, invariance of
   `PiTensorProduct.sliceTensorRank` across generator tensors, `RankMetric.codeTensorRank`,
   monotonicity, and the ambient upper bound `Fintype.card m * Fintype.card n`.
2. **Rank-one span characterization and equivalence invariance**:
   `RankMetric.codeTensorRank_le_iff_exists_rank_one_span`,
   `RankMetric.codeTensorRank_eq_iff_isLeast_rank_one_span`,
   `RankMetric.codeTensorRank_eq_of_areRectLinearEquiv`, and
   `RankMetric.codeTensorRank_eq_of_areSquareLinearEquiv`.
3. **Lower bounds and MTR codes**: Kruskal's bound (`RankMetric.kruskal_codeTensorRank_bound`),
   the projective coset bound for `3 ≤ minRankDist`
   (`RankMetric.projective_coset_codeTensorRank_bound` and
   `RankMetric.codeTensorRank_le_projective_coset_div`), `RankMetric.IsMTR`, linear-equivalence
   invariance of `IsMTR`, and concrete `2 × 2` and `3 × 3` witnesses over `ZMod 2` and `ℚ`.

## Main declarations

* `RankMetric.IsGeneratorTensor`, `RankMetric.codeTensorRank`,
  `RankMetric.sliceTensorRank_eq_of_isGeneratorTensor`,
  `RankMetric.sliceTensorRank_eq_codeTensorRank`.
* `RankMetric.codeTensorRank_le_iff_exists_rank_one_span`,
  `RankMetric.codeTensorRank_eq_of_areRectLinearEquiv`,
  `RankMetric.codeTensorRank_eq_of_areSquareLinearEquiv`.
* `RankMetric.kruskal_codeTensorRank_bound`, `RankMetric.projective_coset_codeTensorRank_bound`,
  `RankMetric.codeTensorRank_le_projective_coset_div`, `RankMetric.IsMTR`.
* `RankMetric.exists_fin_two_zmod_two_isMRD_and_isMTR`,
  `RankMetric.exists_fin_two_rat_isMRD_and_isMTR`,
  `RankMetric.exists_fin_three_zmod_two_isMRD_and_not_isMTR`.

## References

* Daniele Bartoli, Giovanni Zini, Ferdinando Zullo, *Non-minimum tensor rank Gabidulin codes*,
  arXiv:2201.08242 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace RankMetric

universe u v

/-! ### Generator tensors, code tensor rank, lower bounds, and MTR codes -/

section CodeTensorRank

/-- A three-way slice family `X : ι₀ → Matrix m n F` is a *generator tensor* of a linear code `C`
if `X` is mode-one nondegenerate and its first slice space equals `C`. -/
def IsGeneratorTensor {F ι₀ m n : Type*} [Field F] [Fintype ι₀]
    (C : Submodule F (Matrix m n F)) (X : ι₀ → Matrix m n F) : Prop :=
  PiTensorProduct.IsModeOneNondegenerate F X ∧ PiTensorProduct.firstSliceSpace F X = C

/-- Logical characterization of `RankMetric.IsGeneratorTensor`. -/
@[simp, grind =] theorem isGeneratorTensor_iff {F ι₀ m n : Type*} [Field F] [Fintype ι₀]
    {C : Submodule F (Matrix m n F)} {X : ι₀ → Matrix m n F} :
    IsGeneratorTensor C X ↔
      PiTensorProduct.IsModeOneNondegenerate F X ∧ PiTensorProduct.firstSliceSpace F X = C := by
  rfl

/-- `IsGeneratorTensor C X` holds iff the slices of `X` are `F`-linearly independent and span `C`.
-/
theorem isGeneratorTensor_iff_linearIndependent_and_span {F ι₀ m n : Type*} [Field F]
    [Fintype ι₀] {C : Submodule F (Matrix m n F)} {X : ι₀ → Matrix m n F} :
    IsGeneratorTensor C X ↔ LinearIndependent F X ∧ Submodule.span F (Set.range X) = C := by
  rw [isGeneratorTensor_iff, PiTensorProduct.isModeOneNondegenerate_iff_linearIndependent,
    PiTensorProduct.firstSliceSpace_def]

/-- The first-mode index cardinality of any generator tensor of `C` equals
`Module.finrank F C`. -/
theorem IsGeneratorTensor.card_eq_finrank {F ι₀ m n : Type*} [Field F] [Fintype ι₀]
    {C : Submodule F (Matrix m n F)} {X : ι₀ → Matrix m n F} (hX : IsGeneratorTensor C X) :
    Fintype.card ι₀ = Module.finrank F C := by
  have h1 := PiTensorProduct.isModeOneNondegenerate_iff.mp hX.1
  rw [hX.2] at h1; exact h1.symm

/-- Every `F`-basis `b : Module.Basis ι₀ F C` yields a generator tensor of `C`. -/
theorem isGeneratorTensor_basis {F ι₀ m n : Type*} [Field F] [Fintype ι₀]
    (C : Submodule F (Matrix m n F)) (b : Module.Basis ι₀ F C) :
    IsGeneratorTensor C (fun l ↦ (b l : Matrix m n F)) := by
  rw [isGeneratorTensor_iff_linearIndependent_and_span]
  refine ⟨b.linearIndependent.map' C.subtype C.ker_subtype, ?_⟩
  have hrange : Set.range (fun l ↦ (b l : Matrix m n F)) = C.subtype '' Set.range b := by
    ext M; simp [Set.mem_range]
  rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

/-- Every linear code `C` on finite index types admits a generator tensor in `Type u`. -/
theorem exists_isGeneratorTensor {F : Type v} [Field F] {m n : Type u} [Finite m] [Finite n]
    (C : Submodule F (Matrix m n F)) :
    ∃ X : ULift.{u} (Fin (Module.finrank F C)) → Matrix m n F, IsGeneratorTensor C X := by
  cases nonempty_fintype m; cases nonempty_fintype n
  have hgen := isGeneratorTensor_basis C ((Module.finBasis F C).reindex Equiv.ulift.symm)
  have hfun : (fun l : ULift.{u} (Fin (Module.finrank F C)) ↦
      ((Module.finBasis F C).reindex Equiv.ulift.symm l : Matrix m n F)) =
      fun l ↦ (Module.finBasis F C l.down : Matrix m n F) := funext fun l ↦ by simp
  rw [hfun] at hgen
  exact ⟨_, hgen⟩

private lemma sliceTensorRank_le_of_firstSliceSpace_le {F : Type v} [Field F]
    {ι₀ ι₁ m n : Type u} [Fintype ι₀] [Fintype ι₁] [Fintype m] [Fintype n]
    {X : ι₀ → Matrix m n F} {Y : ι₁ → Matrix m n F}
    (h : PiTensorProduct.firstSliceSpace F X ≤ PiTensorProduct.firstSliceSpace F Y) :
    PiTensorProduct.sliceTensorRank F X ≤ PiTensorProduct.sliceTensorRank F Y := by
  have hex : ∀ s : ι₀, ∃ u : ι₁ → F, ∑ l : ι₁, u l • Y l = X s := fun s ↦
    PiTensorProduct.mem_firstSliceSpace_iff_exists_sum.mp
      (h (PiTensorProduct.slice_mem_firstSliceSpace X s))
  choose u hu using hex
  let M : Matrix ι₀ ι₁ F := Matrix.of fun s l ↦ u s l
  have hXY : X = PiTensorProduct.modeOneMatrixMap F M Y := funext fun s ↦ by
    rw [PiTensorProduct.modeOneMatrixMap_apply]; exact (hu s).symm
  rw [hXY]; exact PiTensorProduct.sliceTensorRank_modeOneMatrixMap_le M Y

/-- Any two generator tensors of the same linear code `C` have equal `sliceTensorRank`
(Byrne--Neri--Ravagnani--Sheekey 2019, Proposition 4.2). -/
theorem sliceTensorRank_eq_of_isGeneratorTensor {F : Type v} [Field F] {ι₀ ι₁ m n : Type u}
    [Fintype ι₀] [Fintype ι₁] [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)}
    {X : ι₀ → Matrix m n F} {Y : ι₁ → Matrix m n F}
    (hX : IsGeneratorTensor C X) (hY : IsGeneratorTensor C Y) :
    PiTensorProduct.sliceTensorRank F X = PiTensorProduct.sliceTensorRank F Y := by
  have heq : PiTensorProduct.firstSliceSpace F X = PiTensorProduct.firstSliceSpace F Y :=
    hX.2.trans hY.2.symm
  exact le_antisymm (sliceTensorRank_le_of_firstSliceSpace_le heq.le)
    (sliceTensorRank_le_of_firstSliceSpace_le heq.ge)

/-- The *code tensor rank* $\mathrm{trk}(C)$ of an $F$-linear matrix code
$C \le M_{m \times n}(F)$, defined via the canonical `Module.finBasis` generator tensor. -/
noncomputable def codeTensorRank {F : Type v} [Field F] {m n : Type u} [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) : ℕ :=
  PiTensorProduct.sliceTensorRank F
    (fun l : ULift.{u} (Fin (Module.finrank F C)) ↦ (Module.finBasis F C l.down : Matrix m n F))

/-- Unfolding definition of `RankMetric.codeTensorRank`. -/
theorem codeTensorRank_def {F : Type v} [Field F] {m n : Type u} [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) :
    codeTensorRank C = PiTensorProduct.sliceTensorRank F
      (fun l : ULift.{u} (Fin (Module.finrank F C)) ↦
        (Module.finBasis F C l.down : Matrix m n F)) := by rfl

private lemma isGeneratorTensor_canonical {F : Type v} [Field F] {m n : Type u}
    [Module.Finite F (Matrix m n F)] (C : Submodule F (Matrix m n F)) :
    IsGeneratorTensor C
      (fun l : ULift.{u} (Fin (Module.finrank F C)) ↦
        (Module.finBasis F C l.down : Matrix m n F)) := by
  have hgen := isGeneratorTensor_basis C ((Module.finBasis F C).reindex Equiv.ulift.symm)
  have hfun : (fun l : ULift.{u} (Fin (Module.finrank F C)) ↦
      ((Module.finBasis F C).reindex Equiv.ulift.symm l : Matrix m n F)) =
      fun l ↦ (Module.finBasis F C l.down : Matrix m n F) := funext fun l ↦ by simp
  rwa [hfun] at hgen

/-- For every generator tensor `X` of `C`, `sliceTensorRank F X = codeTensorRank C`. -/
theorem sliceTensorRank_eq_codeTensorRank {F : Type v} [Field F] {ι₀ m n : Type u}
    [Fintype ι₀] [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)}
    {X : ι₀ → Matrix m n F} (hX : IsGeneratorTensor C X) :
    PiTensorProduct.sliceTensorRank F X = codeTensorRank C :=
  sliceTensorRank_eq_of_isGeneratorTensor hX (isGeneratorTensor_canonical C)

/-- The zero code `⊥` has code tensor rank `0`. -/
@[simp, grind =] theorem codeTensorRank_bot {F : Type v} [Field F] {m n : Type u}
    [Fintype m] [Fintype n] :
    codeTensorRank (⊥ : Submodule F (Matrix m n F)) = 0 := by
  rw [codeTensorRank_def, PiTensorProduct.sliceTensorRank_eq_zero_iff]
  funext l
  exact Fin.elim0 (finCongr (finrank_bot F (Matrix m n F)) l.down)

/-- `codeTensorRank C = 0` holds if and only if `C = ⊥`. -/
@[simp] theorem codeTensorRank_eq_zero_iff {F : Type v} [Field F] {m n : Type u}
    [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)} :
    codeTensorRank C = 0 ↔ C = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun hbot ↦ hbot ▸ codeTensorRank_bot⟩
  rw [codeTensorRank_def, PiTensorProduct.sliceTensorRank_eq_zero_iff] at h0
  have hgen := (isGeneratorTensor_canonical C).2
  rw [h0, PiTensorProduct.firstSliceSpace_zero] at hgen
  exact hgen.symm

/-- Monotonicity of `RankMetric.codeTensorRank` with respect to code inclusion `C₁ ≤ C₂`. -/
theorem codeTensorRank_mono {F : Type v} [Field F] {m n : Type u} [Fintype m] [Fintype n]
    {C₁ C₂ : Submodule F (Matrix m n F)} (h : C₁ ≤ C₂) :
    codeTensorRank C₁ ≤ codeTensorRank C₂ := by
  apply sliceTensorRank_le_of_firstSliceSpace_le
  rw [(isGeneratorTensor_canonical C₁).2, (isGeneratorTensor_canonical C₂).2]; exact h

/-- Upper bound `codeTensorRank C ≤ Fintype.card m * Fintype.card n` for every linear code `C`. -/
theorem codeTensorRank_le_card_mul_card {F : Type v} [Field F] {m n : Type u}
    [Fintype m] [Fintype n] (C : Submodule F (Matrix m n F)) :
    codeTensorRank C ≤ Fintype.card m * Fintype.card n := by
  classical
  let U : m × n → Matrix m n F := fun p ↦ Matrix.vecMulVec (Pi.single p.1 1) (Pi.single p.2 1)
  have htop : C ≤ PiTensorProduct.firstSliceSpace F U := fun M _ ↦ by
    rw [PiTensorProduct.mem_firstSliceSpace_iff_exists_sum]
    refine ⟨fun p ↦ M p.1 p.2, ?_⟩
    ext i j
    simp [U, Matrix.sum_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type, Pi.single_apply]
  have hCU : codeTensorRank C ≤ PiTensorProduct.sliceTensorRank F U :=
    sliceTensorRank_le_of_firstSliceSpace_le ((isGeneratorTensor_canonical C).2.symm ▸ htop)
  let e : m × n ≃ Fin (Fintype.card m * Fintype.card n) :=
    (Fintype.equivFin (m × n)).trans (finCongr (Fintype.card_prod m n))
  have hU_le : PiTensorProduct.sliceTensorRank F U ≤ Fintype.card m * Fintype.card n := by
    refine PiTensorProduct.sliceTensorRank_le_iff.mpr
      ⟨fun a p ↦ if e p = a then 1 else 0,
       fun a ↦ Pi.single (e.symm a).1 1,
       fun a ↦ Pi.single (e.symm a).2 1, fun p ↦ ?_⟩
    rw [Fintype.sum_eq_single (e p) (fun a ha ↦ by simp [ha.symm])]
    simp [U]
  exact hCU.trans hU_le

/-- Rank-one spanning-family characterization of `codeTensorRank` on nonempty `m, n`. -/
theorem codeTensorRank_le_iff_exists_rank_one_span {F : Type v} [Field F] {m n : Type u}
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {C : Submodule F (Matrix m n F)} {R : ℕ} :
    codeTensorRank C ≤ R ↔
      ∃ A : Fin R → Matrix m n F,
        (∀ r, (A r).rank = 1) ∧ C ≤ Submodule.span F (Set.range A) := by
  rw [codeTensorRank_def, PiTensorProduct.sliceTensorRank_le_iff_exists_rank_one_span,
    (isGeneratorTensor_canonical C).2]

/-- Exact characterization of `codeTensorRank` as the minimum rank-one span cardinality. -/
theorem codeTensorRank_eq_iff_isLeast_rank_one_span {F : Type v} [Field F] {m n : Type u}
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n]
    {C : Submodule F (Matrix m n F)} {R : ℕ} :
    codeTensorRank C = R ↔
      IsLeast {R' : ℕ | ∃ A : Fin R' → Matrix m n F,
        (∀ r, (A r).rank = 1) ∧ C ≤ Submodule.span F (Set.range A)} R := by
  rw [codeTensorRank_def, PiTensorProduct.sliceTensorRank_eq_iff_isLeast_rank_one_span,
    (isGeneratorTensor_canonical C).2]

private lemma codeTensorRank_map_le_of_rank_preserving {F : Type v} [Field F]
    {m₁ n₁ m₂ n₂ : Type u} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (e : Matrix m₁ n₁ F ≃ₗ[F] Matrix m₂ n₂ F) (hrank : ∀ M, (e M).rank = M.rank)
    (C : Submodule F (Matrix m₁ n₁ F)) :
    codeTensorRank (C.map e.toLinearMap) ≤ codeTensorRank C := by
  by_cases hbot : C = ⊥
  · simp [hbot]
  · obtain ⟨M₀, _, hne₀⟩ := C.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i₁, j₁, _⟩ : ∃ i j, M₀ i j ≠ 0 := by by_contra! hall; exact hne₀ (Matrix.ext hall)
    have : Nonempty m₁ := ⟨i₁⟩; have : Nonempty n₁ := ⟨j₁⟩
    have heM₀ : e M₀ ≠ 0 := (LinearEquiv.map_ne_zero_iff e).mpr hne₀
    obtain ⟨i₂, j₂, _⟩ : ∃ i j, e M₀ i j ≠ 0 := by by_contra! hall; exact heM₀ (Matrix.ext hall)
    have : Nonempty m₂ := ⟨i₂⟩; have : Nonempty n₂ := ⟨j₂⟩
    obtain ⟨A, hA_rank, hCA⟩ :=
      codeTensorRank_le_iff_exists_rank_one_span.mp (le_refl (codeTensorRank C))
    refine codeTensorRank_le_iff_exists_rank_one_span.mpr
      ⟨fun r ↦ e (A r), fun r ↦ by rw [hrank, hA_rank r], ?_⟩
    have hrange : Set.range (fun r ↦ e (A r)) = e.toLinearMap '' Set.range A := by
      ext N; simp [Set.mem_range]
    rw [hrange, ← Submodule.map_span]
    exact Submodule.map_mono hCA

private lemma codeTensorRank_map_eq_of_rank_preserving {F : Type v} [Field F]
    {m₁ n₁ m₂ n₂ : Type u} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (e : Matrix m₁ n₁ F ≃ₗ[F] Matrix m₂ n₂ F) (hrank : ∀ M, (e M).rank = M.rank)
    (C : Submodule F (Matrix m₁ n₁ F)) :
    codeTensorRank (C.map e.toLinearMap) = codeTensorRank C := by
  apply le_antisymm (codeTensorRank_map_le_of_rank_preserving e hrank C)
  have hsymm_rank : ∀ N, (e.symm N).rank = N.rank := fun N ↦ by
    simpa using (hrank (e.symm N)).symm
  have hmap_symm : (C.map e.toLinearMap).map e.symm.toLinearMap = C := by
    rw [← Submodule.map_comp]
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext M i j; exact congrFun (congrFun (e.symm_apply_apply M) i) j
    rw [hid, Submodule.map_id]
  simpa [hmap_symm] using
    codeTensorRank_map_le_of_rank_preserving e.symm hsymm_rank (C.map e.toLinearMap)

/-- Rectangular linear equivalence preserves `RankMetric.codeTensorRank`
(Byrne--Neri--Ravagnani--Sheekey 2019, Proposition 4.5). -/
theorem codeTensorRank_eq_of_areRectLinearEquiv {F : Type v} [Field F] {m n : Type u}
    [Fintype m] [Fintype n] {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    codeTensorRank C = codeTensorRank C' := by
  obtain ⟨e, hrank, rfl⟩ := h.exists_linearEquiv
  exact (codeTensorRank_map_eq_of_rank_preserving e hrank C).symm

/-- Square linear equivalence preserves `RankMetric.codeTensorRank`
(Byrne--Neri--Ravagnani--Sheekey 2019, Proposition 4.5). -/
theorem codeTensorRank_eq_of_areSquareLinearEquiv {F : Type v} [Field F] {n : Type u} [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    codeTensorRank C = codeTensorRank C' := by
  obtain ⟨e, hrank, rfl⟩ := h.exists_linearEquiv
  exact (codeTensorRank_map_eq_of_rank_preserving e hrank C).symm

/-- **Kruskal's code tensor rank lower bound** (Byrne--Neri--Ravagnani--Sheekey 2019, Theorem
4.7): for every nonzero linear code $C \le M_{m \times n}(F)$,
$\dim_F C + d(C) - 1 \le \mathrm{trk}(C)$. -/
theorem kruskal_codeTensorRank_bound {F : Type v} [Field F] {m n : Type u} [Fintype m] [Fintype n]
    {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥) :
    Module.finrank F C + minRankDist (C : Set (Matrix m n F)) - 1 ≤ codeTensorRank C := by
  classical
  let ι₀ := ULift.{u} (Fin (Module.finrank F C))
  let X : ι₀ → Matrix m n F := fun l ↦ (Module.finBasis F C l.down : Matrix m n F)
  have hgen : IsGeneratorTensor C X := isGeneratorTensor_canonical C
  have hli : LinearIndependent F X :=
    (isGeneratorTensor_iff_linearIndependent_and_span.mp hgen).1
  obtain ⟨M₀, hM₀, hne₀⟩ := C.exists_mem_ne_zero_of_ne_bot hC
  have hpos : 0 < Module.finrank F C :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨M₀, hM₀⟩, Subtype.coe_ne_coe.mp hne₀⟩
  have : Nonempty ι₀ := ⟨ULift.up ⟨0, hpos⟩⟩
  have hkruskal := PiTensorProduct.kruskal_modeOne_matrix_rank_bound hgen.1
  have hset_eq :
      {r : ℕ | ∃ u : ι₀ → F, u ≠ 0 ∧ (∑ l : ι₀, u l • X l).rank = r} =
        {r : ℕ | ∃ A ∈ C, A ≠ 0 ∧ A.rank = r} := by
    ext r; constructor
    · rintro ⟨u, hu, rfl⟩
      have hmem : ∑ l : ι₀, u l • X l ∈ PiTensorProduct.firstSliceSpace F X :=
        PiTensorProduct.mem_firstSliceSpace_iff_exists_sum.mpr ⟨u, rfl⟩
      rw [hgen.2] at hmem
      refine ⟨∑ l : ι₀, u l • X l, hmem, fun h0 ↦ ?_, rfl⟩
      exact hu (funext (Fintype.linearIndependent_iff.mp hli u h0))
    · rintro ⟨A, hA, hne, rfl⟩
      have hmem : A ∈ PiTensorProduct.firstSliceSpace F X := hgen.2.symm ▸ hA
      rcases PiTensorProduct.mem_firstSliceSpace_iff_exists_sum.mp hmem with ⟨u, rfl⟩
      exact ⟨u, fun hu ↦ hne (by simp [hu]), rfl⟩
  rw [hgen.card_eq_finrank, hset_eq, ← minRankDist_coe_submodule C] at hkruskal
  exact hkruskal

/-- For every linear code `C`, `Module.finrank F C ≤ codeTensorRank C`. -/
theorem finrank_le_codeTensorRank {F : Type v} [Field F] {m n : Type u} [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) :
    Module.finrank F C ≤ codeTensorRank C := by
  by_cases hC : C = ⊥
  · simp [hC]
  · have hd : 1 ≤ minRankDist (C : Set (Matrix m n F)) := one_le_minRankDist_coe hC
    have hk := kruskal_codeTensorRank_bound hC
    omega

/-- **Projective coset lower bound on code tensor rank**: over a finite field $F$, every nonzero
linear code $C$ with $d(C) \ge 3$ satisfies
$\mathrm{trk}(C) (|F| - 1) + 1 \le |F|^{\mathrm{trk}(C) - \dim_F C}$. -/
theorem projective_coset_codeTensorRank_bound {F : Type v} [Field F] [Fintype F]
    {m n : Type u} [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥)
    (hd : 3 ≤ minRankDist (C : Set (Matrix m n F))) :
    codeTensorRank C * (Fintype.card F - 1) + 1 ≤
      Fintype.card F ^ (codeTensorRank C - Module.finrank F C) := by
  classical
  obtain ⟨M₀, _, hne₀⟩ := C.exists_mem_ne_zero_of_ne_bot hC
  obtain ⟨i₀, j₀, _⟩ : ∃ i j, M₀ i j ≠ 0 := by by_contra! hall; exact hne₀ (Matrix.ext hall)
  have : Nonempty m := ⟨i₀⟩; have : Nonempty n := ⟨j₀⟩
  set R := codeTensorRank C
  obtain ⟨⟨A, hA_rank, hCA⟩, hmin⟩ :=
    codeTensorRank_eq_iff_isLeast_rank_one_span.mp (rfl : codeTensorRank C = R)
  let W : Submodule F (Matrix m n F) := Submodule.span F (Set.range A)
  let C' : Submodule F W := C.comap W.subtype
  have hC'_map : C'.map W.subtype = C := by
    rw [Submodule.map_comap_eq, W.range_subtype, inf_of_le_right hCA]
  have hfinrank_C' : Module.finrank F C' = Module.finrank F C := by
    have h := LinearMap.finrank_range_of_inj (f := W.subtype.comp C'.subtype)
      (W.injective_subtype.comp C'.injective_subtype)
    have hrng : LinearMap.range (W.subtype.comp C'.subtype) = C := by
      rw [LinearMap.range_comp, Submodule.range_subtype, hC'_map]
    exact h.symm.trans (by rw [hrng])
  have hfin_W : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range A)
  have hfinrank_W : Module.finrank F W ≤ R :=
    (finrank_range_le_card A).trans_eq (Fintype.card_fin R)
  have hfinrank_Q : Module.finrank F (W ⧸ C') ≤ R - Module.finrank F C := by
    have hadd := Submodule.finrank_quotient_add_finrank C'
    omega
  let a : Fin R → W ⧸ C' := fun r ↦ C'.mkQ ⟨A r, Submodule.subset_span ⟨r, rfl⟩⟩
  have ha_ne_zero : ∀ r : Fin R, a r ≠ 0 := fun r hr ↦ by
    have hAC : A r ∈ C := (Submodule.Quotient.mk_eq_zero C').mp hr
    have hAne : A r ≠ 0 := fun h0 ↦ by
      have h1 := hA_rank r; rw [h0, Matrix.rank_zero] at h1; omega
    have hle := minRankDist_le_rank_of_mem hAC hAne
    rw [hA_rank r] at hle; omega
  have ha_proj_inj : ∀ (r₁ r₂ : Fin R) (u : Fˣ), a r₁ = (u : F) • a r₂ → r₁ = r₂ := by
    intro r₁ r₂ u heq
    by_contra hne
    have hdiff_zero : C'.mkQ (⟨A r₁, Submodule.subset_span ⟨r₁, rfl⟩⟩ -
        (u : F) • ⟨A r₂, Submodule.subset_span ⟨r₂, rfl⟩⟩) = 0 := by
      rw [map_sub, map_smul]; exact sub_eq_zero.mpr heq
    have hdiff_mem : A r₁ - (u : F) • A r₂ ∈ C :=
      (Submodule.Quotient.mk_eq_zero C').mp hdiff_zero
    have hdiff_rank : (A r₁ - (u : F) • A r₂).rank ≤ 2 := by
      rw [sub_eq_add_neg, ← neg_smul]
      have h1 : (-(u : F) • A r₂).rank = (A r₂).rank := by
        simpa using Matrix.rank_smul_of_mem_nonZeroDivisors (A r₂)
          (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr u.ne_zero))
      exact (Matrix.rank_add_le _ _).trans (by rw [hA_rank r₁, h1, hA_rank r₂])
    have hprop : A r₁ = (u : F) • A r₂ := sub_eq_zero.mp <| by
      by_contra hnz; have hge := minRankDist_le_rank_of_mem hdiff_mem hnz; omega
    let eR : Fin (R - 1 + 1) ≃ Fin R := finCongr (Nat.sub_add_cancel (Fin.pos r₁))
    let p : Fin (R - 1 + 1) := eR.symm r₁
    let A' : Fin (R - 1) → Matrix m n F := fun i ↦ A (eR (p.succAbove i))
    have hspan_le : W ≤ Submodule.span F (Set.range A') := by
      rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      by_cases hrr₁ : r = r₁
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (show eR.symm r₂ ≠ p from
          fun h ↦ hne (eR.symm.injective h.symm))
        rw [hrr₁, hprop]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp [A', hi]⟩)
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (show eR.symm r ≠ p from
          fun h ↦ hrr₁ (eR.symm.injective h))
        exact Submodule.subset_span ⟨i, by simp [A', hi]⟩
    have hle_sub : R ≤ R - 1 := hmin ⟨A', fun i ↦ hA_rank _, hCA.trans hspan_le⟩
    have hRpos : 0 < R := Fin.pos r₁
    omega
  let f : Option (Fin R × Fˣ) → W ⧸ C'
    | none => 0
    | some (r, u) => (u : F) • a r
  have hf_inj : Function.Injective f := by
    rintro (_ | ⟨r₁, u₁⟩) (_ | ⟨r₂, u₂⟩) hxy
    · rfl
    · exact (ha_ne_zero r₂ ((smul_eq_zero.mp hxy.symm).resolve_left u₂.ne_zero)).elim
    · exact (ha_ne_zero r₁ ((smul_eq_zero.mp hxy).resolve_left u₁.ne_zero)).elim
    · simp only [f] at hxy
      have hrel : a r₁ = ((u₁⁻¹ * u₂ : Fˣ) : F) • a r₂ := by
        calc a r₁ = (u₁ : F)⁻¹ • ((u₁ : F) • a r₁) := (inv_smul_smul₀ u₁.ne_zero (a r₁)).symm
          _ = (u₁ : F)⁻¹ • ((u₂ : F) • a r₂) := by rw [hxy]
          _ = ((u₁⁻¹ * u₂ : Fˣ) : F) • a r₂ := by
              rw [smul_smul, Units.val_mul, Units.val_inv_eq_inv_val]
      have hr_eq : r₁ = r₂ := ha_proj_inj r₁ r₂ (u₁⁻¹ * u₂) hrel
      subst hr_eq
      have hsub : ((u₁ : F) - (u₂ : F)) • a r₁ = 0 := by rw [sub_smul, sub_eq_zero]; exact hxy
      rw [Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (ha_ne_zero r₁)))]
  have : Fintype (W ⧸ C') := Fintype.ofFinite (W ⧸ C')
  calc R * (Fintype.card F - 1) + 1
      = Fintype.card (Option (Fin R × Fˣ)) := by
          simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_units]
    _ ≤ Fintype.card (W ⧸ C') := Fintype.card_le_of_injective f hf_inj
    _ = Fintype.card F ^ Module.finrank F (W ⧸ C') := Module.card_eq_pow_finrank
    _ ≤ Fintype.card F ^ (R - Module.finrank F C) :=
        Nat.pow_le_pow_right Fintype.card_pos hfinrank_Q

/-- Division form of `RankMetric.projective_coset_codeTensorRank_bound`: over a finite field $F$,
every nonzero linear code $C$ with $d(C) \ge 3$ satisfies
$\mathrm{trk}(C) \le (|F|^{\mathrm{trk}(C) - \dim_F C} - 1) / (|F| - 1)$. -/
theorem codeTensorRank_le_projective_coset_div {F : Type v} [Field F] [Fintype F]
    {m n : Type u} [Fintype m] [Fintype n] {C : Submodule F (Matrix m n F)} (hC : C ≠ ⊥)
    (hd : 3 ≤ minRankDist (C : Set (Matrix m n F))) :
    codeTensorRank C ≤
      (Fintype.card F ^ (codeTensorRank C - Module.finrank F C) - 1) / (Fintype.card F - 1) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hmul := projective_coset_codeTensorRank_bound hC hd
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)

/-- An $F$-linear code $C \le M_{m \times n}(F)$ is *minimal tensor rank* (*MTR*) if $C \ne \bot$
and $\mathrm{trk}(C) = \dim_F C + d(C) - 1$ (Byrne--Neri--Ravagnani--Sheekey 2019). -/
def IsMTR {F : Type v} [Field F] {m n : Type u} [Fintype m] [Fintype n]
    (C : Submodule F (Matrix m n F)) : Prop :=
  C ≠ ⊥ ∧ codeTensorRank C = Module.finrank F C + minRankDist (C : Set (Matrix m n F)) - 1

/-- Logical characterization of `RankMetric.IsMTR`. -/
@[simp, grind =] theorem isMTR_iff {F : Type v} [Field F] {m n : Type u} [Fintype m] [Fintype n]
    {C : Submodule F (Matrix m n F)} :
    IsMTR C ↔
      C ≠ ⊥ ∧ codeTensorRank C = Module.finrank F C + minRankDist (C : Set (Matrix m n F)) - 1 :=
  by rfl

/-- Rectangular linear equivalence preserves `RankMetric.IsMTR`. -/
theorem AreRectLinearEquiv.isMTR_iff {F : Type v} [Field F] {m n : Type u}
    [Fintype m] [Fintype n] {C C' : Submodule F (Matrix m n F)} (h : AreRectLinearEquiv C C') :
    IsMTR C ↔ IsMTR C' := by
  rw [RankMetric.isMTR_iff, RankMetric.isMTR_iff, h.ne_bot_iff, h.finrank_eq, h.minRankDist_eq,
    codeTensorRank_eq_of_areRectLinearEquiv h]

/-- Square linear equivalence preserves `RankMetric.IsMTR`. -/
theorem AreSquareLinearEquiv.isMTR_iff {F : Type v} [Field F] {n : Type u} [Fintype n]
    {C C' : Submodule F (Matrix n n F)} (h : AreSquareLinearEquiv C C') :
    IsMTR C ↔ IsMTR C' := by
  rw [RankMetric.isMTR_iff, RankMetric.isMTR_iff, h.ne_bot_iff, h.finrank_eq, h.minRankDist_eq,
    codeTensorRank_eq_of_areSquareLinearEquiv h]

end CodeTensorRank

/-! ### Concrete witnesses on `2 × 2` and `3 × 3` matrix codes over `ZMod 2` and `ℚ` -/

section ConcreteWitnesses

private lemma rank_pos_of_ne_zero {F m n : Type*} [Field F] [Finite n]
    {M : Matrix m n F} (hM : M ≠ 0) : 0 < M.rank :=
  Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hM)

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [left; right] <;> rfl

private lemma det_fin_two_zmod_two (u : Fin 2 → ZMod 2) (hu : ¬(u 0 = 0 ∧ u 1 = 0)) :
    (u 0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) +
      u 1 • Matrix.of ![![0, 1], ![1, 1]]).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  rcases zmod_two_cases (u 0) with h0 | h0 <;> rcases zmod_two_cases (u 1) with h1 | h1
  · exact absurd ⟨h0, h1⟩ hu
  all_goals simp [h0, h1]

private lemma det_fin_three_zmod_two (u : Fin 3 → ZMod 2)
    (hu : ¬(u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0)) :
    (u 0 • (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) +
      u 1 • Matrix.of ![![0, 0, 1], ![1, 0, 1], ![0, 1, 0]] +
      u 2 • Matrix.of ![![0, 1, 0], ![0, 1, 1], ![1, 0, 1]]).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  rcases zmod_two_cases (u 0) with h0 | h0 <;>
    rcases zmod_two_cases (u 1) with h1 | h1 <;>
      rcases zmod_two_cases (u 2) with h2 | h2
  · exact absurd ⟨h0, h1, h2⟩ hu
  all_goals
    simp only [h0, h1, h2, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      smul_eq_mul, zero_mul, one_mul, zero_add, add_zero, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]
    decide

/-- Concrete `2 × 2` binary witness achieving simultaneous equality in
`finrank_le_singleton_bound` (`IsMRD`, `IsSetMRD`) and `kruskal_codeTensorRank_bound`
(`IsMTR`). -/
theorem exists_fin_two_zmod_two_isMRD_and_isMTR :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      IsMRD C ∧ IsSetMRD (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) ∧
        minRankDist (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 2 ∧
        codeTensorRank C = 3 ∧ IsMTR C := by
  let G : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    ![1, Matrix.of ![![0, 1], ![1, 1]]]
  let C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range G)
  have hli : LinearIndependent (ZMod 2) G := by
    rw [Fintype.linearIndependent_iff]; intro u hu i
    have h00 := congrFun (congrFun hu 0) 0; have h01 := congrFun (congrFun hu 0) 1
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, G] at h00 h01
    fin_cases i
    · simpa using h00
    · simpa using h01
  have hfinrank : Module.finrank (ZMod 2) C = 2 := by simpa [C] using finrank_span_eq_card hli
  have hne_bot : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinrank; omega
  have hrank_two : ∀ M ∈ C, M ≠ 0 → M.rank = 2 := by
    intro M hM hMne
    rcases (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hM with ⟨u, rfl⟩
    have hu_ne : ¬(u 0 = 0 ∧ u 1 = 0) := fun ⟨h0, h1⟩ ↦ hMne <| by
      have hu0 : u = 0 := by ext i; fin_cases i <;> simp [h0, h1]
      simp [hu0]
    have hdet : (∑ i : Fin 2, u i • G i).det ≠ 0 := by
      rw [Fin.sum_univ_two]; exact det_fin_two_zmod_two u hu_ne
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hd : minRankDist (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 2 := by
    obtain ⟨M, hM, hMne, hMr⟩ := exists_mem_ne_zero_rank_eq_minRankDist hne_bot
    exact hMr.symm.trans (hrank_two M hM hMne)
  have hmrd : IsMRD C := isMRD_iff.mpr ⟨hne_bot, by simp [hfinrank, hd]⟩
  have hle3 : codeTensorRank C ≤ 3 := by
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      ![Matrix.vecMulVec ![1, 0] ![1, 0], Matrix.vecMulVec ![0, 1] ![0, 1],
        Matrix.vecMulVec ![1, 1] ![1, 1]]
    refine codeTensorRank_le_iff_exists_rank_one_span.mpr ⟨A, fun r ↦ ?_, ?_⟩
    · have hle : (A r).rank ≤ 1 := by fin_cases r <;> exact Matrix.rank_vecMulVec_le _ _
      have hne : A r ≠ 0 := by
        fin_cases r <;> intro h0
        · have h := congrFun (congrFun h0 0) 0; simp [A] at h
        · have h := congrFun (congrFun h0 1) 1; simp [A] at h
        · have h := congrFun (congrFun h0 0) 0; simp [A] at h
      have hpos := rank_pos_of_ne_zero hne; omega
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · change G 0 ∈ _
        have hG0 : G 0 = A 0 + A 1 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp [G, A]
        rw [hG0]; exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
      · change G 1 ∈ _
        have hG1 : G 1 = A 0 + A 2 := by
          ext r c; fin_cases r <;> fin_cases c
          · simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.of_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, G, A]
            decide
          · simp [G, A]
          · simp [G, A]
          · simp [G, A]
        rw [hG1]; exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨2, rfl⟩)
  have htrk : codeTensorRank C = 3 :=
    le_antisymm hle3 (by have hk := kruskal_codeTensorRank_bound hne_bot; omega)
  exact ⟨C, hmrd, (isMRD_iff_isSetMRD C).mp hmrd, hd, htrk, isMTR_iff.mpr ⟨hne_bot, by omega⟩⟩

/-- Concrete `2 × 2` rational witness satisfying `IsMRD`, `minRankDist = 2`,
`codeTensorRank = 3`, and `IsMTR` over the infinite field `ℚ`. -/
theorem exists_fin_two_rat_isMRD_and_isMTR :
    ∃ C : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      IsMRD C ∧ minRankDist (C : Set (Matrix (Fin 2) (Fin 2) ℚ)) = 2 ∧
        codeTensorRank C = 3 ∧ IsMTR C := by
  let G : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ :=
    ![1, Matrix.of ![![0, -1], ![1, 0]]]
  let C : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) := Submodule.span ℚ (Set.range G)
  have hli : LinearIndependent ℚ G := by
    rw [Fintype.linearIndependent_iff]; intro u hu i
    have h00 := congrFun (congrFun hu 0) 0; have h10 := congrFun (congrFun hu 1) 0
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, G] at h00 h10
    fin_cases i
    · simpa using h00
    · simpa using h10
  have hfinrank : Module.finrank ℚ C = 2 := by simpa [C] using finrank_span_eq_card hli
  have hne_bot : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinrank; omega
  have hrank_two : ∀ M ∈ C, M ≠ 0 → M.rank = 2 := by
    intro M hM hMne
    rcases (Submodule.mem_span_range_iff_exists_fun ℚ).mp hM with ⟨u, rfl⟩
    have hu_ne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra! hall; apply hMne
      have hu0 : u = 0 := by ext i; fin_cases i <;> simp [hall]
      simp [hu0]
    have hdet_eq : (∑ i : Fin 2, u i • G i).det = u 0 ^ 2 + u 1 ^ 2 := by
      simp [G, Fin.sum_univ_two, Matrix.det_fin_two]; ring
    have hdet_ne : (∑ i : Fin 2, u i • G i).det ≠ 0 := by
      rw [hdet_eq]; rcases hu_ne with h0 | h1
      · have hp := sq_pos_of_ne_zero h0; have hnn := sq_nonneg (u 1); linarith
      · have hp := sq_pos_of_ne_zero h1; have hnn := sq_nonneg (u 0); linarith
    simpa using Matrix.rank_of_det_ne_zero hdet_ne
  have hd : minRankDist (C : Set (Matrix (Fin 2) (Fin 2) ℚ)) = 2 := by
    obtain ⟨M, hM, hMne, hMr⟩ := exists_mem_ne_zero_rank_eq_minRankDist hne_bot
    exact hMr.symm.trans (hrank_two M hM hMne)
  have hmrd : IsMRD C := isMRD_iff.mpr ⟨hne_bot, by simp [hfinrank, hd]⟩
  have hle3 : codeTensorRank C ≤ 3 := by
    let A : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ :=
      ![Matrix.vecMulVec ![1, 0] ![1, 0], Matrix.vecMulVec ![0, 1] ![0, 1],
        Matrix.vecMulVec ![1, 1] ![1, -1]]
    refine codeTensorRank_le_iff_exists_rank_one_span.mpr ⟨A, fun r ↦ ?_, ?_⟩
    · have hle : (A r).rank ≤ 1 := by fin_cases r <;> exact Matrix.rank_vecMulVec_le _ _
      have hne : A r ≠ 0 := by
        fin_cases r <;> intro h0
        · have h := congrFun (congrFun h0 0) 0; simp [A] at h
        · have h := congrFun (congrFun h0 1) 1; simp [A] at h
        · have h := congrFun (congrFun h0 0) 0; simp [A] at h
      have hpos := rank_pos_of_ne_zero hne; omega
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      · change G 0 ∈ _
        have hG0 : G 0 = A 0 + A 1 := by ext r c; fin_cases r <;> fin_cases c <;> simp [G, A]
        rw [hG0]; exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
      · change G 1 ∈ _
        have hG1 : G 1 = A 2 - A 0 + A 1 := by
          ext r c; fin_cases r <;> fin_cases c <;> simp [G, A]
        rw [hG1]; exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.subset_span ⟨2, rfl⟩)
          (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.subset_span ⟨1, rfl⟩)
  have htrk : codeTensorRank C = 3 :=
    le_antisymm hle3 (by have hk := kruskal_codeTensorRank_bound hne_bot; omega)
  exact ⟨C, hmrd, hd, htrk, isMTR_iff.mpr ⟨hne_bot, by omega⟩⟩

/-- Concrete `3 × 3` binary witness: a `3`-dimensional `IsMRD` code of `minRankDist = 3`
satisfying `6 ≤ codeTensorRank C` and `¬ IsMTR C` via `projective_coset_codeTensorRank_bound`. -/
theorem exists_fin_three_zmod_two_isMRD_and_not_isMTR :
    ∃ C : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)),
      IsMRD C ∧ minRankDist (C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 3 ∧
        6 ≤ codeTensorRank C ∧ ¬ IsMTR C := by
  let G : Fin 3 → Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    ![1,
      Matrix.of ![![0, 0, 1], ![1, 0, 1], ![0, 1, 0]],
      Matrix.of ![![0, 1, 0], ![0, 1, 1], ![1, 0, 1]]]
  let C : Submodule (ZMod 2) (Matrix (Fin 3) (Fin 3) (ZMod 2)) :=
    Submodule.span (ZMod 2) (Set.range G)
  have hli : LinearIndependent (ZMod 2) G := by
    rw [Fintype.linearIndependent_iff]; intro u hu i
    have h00 := congrFun (congrFun hu 0) 0; have h01 := congrFun (congrFun hu 0) 1
    have h02 := congrFun (congrFun hu 0) 2
    simp only [Fin.sum_univ_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, G] at h00 h01 h02
    fin_cases i
    · simpa using h00
    · simpa using h02
    · simpa using h01
  have hfinrank : Module.finrank (ZMod 2) C = 3 := by simpa [C] using finrank_span_eq_card hli
  have hne_bot : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfinrank; omega
  have hrank_three : ∀ M ∈ C, M ≠ 0 → M.rank = 3 := by
    intro M hM hMne
    rcases (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hM with ⟨u, rfl⟩
    have hu_ne : ¬(u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0) := fun ⟨h0, h1, h2⟩ ↦ hMne <| by
      have hu0 : u = 0 := by ext i; fin_cases i <;> simp [h0, h1, h2]
      simp [hu0]
    have hdet : (∑ i : Fin 3, u i • G i).det ≠ 0 := by
      rw [Fin.sum_univ_three]; exact det_fin_three_zmod_two u hu_ne
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hd : minRankDist (C : Set (Matrix (Fin 3) (Fin 3) (ZMod 2))) = 3 := by
    obtain ⟨M, hM, hMne, hMr⟩ := exists_mem_ne_zero_rank_eq_minRankDist hne_bot
    exact hMr.symm.trans (hrank_three M hM hMne)
  have hmrd : IsMRD C := isMRD_iff.mpr ⟨hne_bot, by simp [hfinrank, hd]⟩
  have hkruskal : 5 ≤ codeTensorRank C := by
    have hk := kruskal_codeTensorRank_bound hne_bot; omega
  have hproj := projective_coset_codeTensorRank_bound hne_bot (by omega)
  have hcardF : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcardF, hfinrank] at hproj
  have hge6 : 6 ≤ codeTensorRank C := by
    by_contra! hlt
    have hR5 : codeTensorRank C = 5 := by omega
    rw [hR5] at hproj; norm_num at hproj
  exact ⟨C, hmrd, hd, hge6, fun hmtr ↦ by have h := (isMTR_iff.mp hmtr).2; omega⟩

end ConcreteWitnesses

end RankMetric

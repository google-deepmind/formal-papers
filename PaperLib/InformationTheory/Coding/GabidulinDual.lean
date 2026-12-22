module

public import PaperLib.FieldTheory.Finite.MooreMatrix
public import PaperLib.InformationTheory.Coding.LinearizedGabidulin
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import PaperLib.FieldTheory.Finite.NormalBasis
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Moore Normal Form, Singleton MRD Decoding, and Euclidean Duality of Gabidulin Codes

This module develops vector rank-metric invariance, the Moore generator-matrix bridge and right
$\mathrm{GL}_n(F)$ zero-padding normal form, the vector rank-metric Singleton bound and MRD unique
bounded-distance decoding, full rank weight of codimension-one Moore matrix kernel vectors, and
closure of Gabidulin codes under Euclidean duality over finite field extensions $E / F$.

## Main declarations

* `RankMetric.colSupport_comp_equiv`, `RankMetric.rankWeight_comp_equiv`,
  `RankMetric.rankWeight_vecMul_map_of_isUnit`,
  `RankMetric.rankWeight_eq_card_iff_linearIndependent`,
  `RankMetric.finrank_add_rankMinDist_le`: invariance and vector rank-metric Singleton bound.
* `RankMetric.generatedBy_mooreMatrix`, `RankMetric.isGeneratorMatrix_mooreMatrix`,
  `RankMetric.IsMooreMatrix`, `RankMetric.padRightZero`, `RankMetric.padColsRightZero`,
  `RankMetric.exists_mooreMatrix_padColsRightZero_mul_unit`,
  `RankMetric.mooreMatrix_eq_mul_of_colSupport_eq_top`,
  `RankMetric.existsUnique_mooreMatrix_eq_mul_of_linearIndependent`: Moore generator matrices, right
  $\mathrm{GL}_n(F)$ normal form, and base-field Moore matrix decomposition.
* `RankMetric.IsGabidulinCode`, `RankMetric.IsGabidulinCode.finrank_eq`,
  `RankMetric.IsGabidulinCode.rankMinDist_eq`, `RankMetric.eq_of_vectorRankDist_le_gabidulinCode`:
  MRD optimality and unique bounded-distance decoding of Gabidulin codes.
* `RankMetric.checkedBy_mooreMatrix_eq_bot`,
  `RankMetric.rankWeight_eq_card_of_mem_checkedBy_mooreMatrix`,
  `RankMetric.exists_euclideanDual_gabidulinCode_eq`,
  `RankMetric.IsGabidulinCode.euclideanDual`,
  `RankMetric.IsGabidulinCode.exists_mooreMatrix_isParityCheckMatrix`,
  `RankMetric.rankMinDist_euclideanDual_gabidulinCode`: Moore kernel full-rank theorem and
  closure of Gabidulin codes under Euclidean duality.
* `RankMetric.exists_gabidulinCode_euclideanDual_witness_zmod_two`: concrete $[3, 1]$ Gabidulin
  code and $[3, 2]$ Euclidean dual witness over $\mathbb{F}_8 / \mathbb{F}_2$.

## References

* Wenshuo Guo, Fang-Wei Fu, *Polynomial-Time Key Recovery Attack on the Lau-Tan Cryptosystem
  Based on Gabidulin Codes*, arXiv:2112.15466 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace RankMetric

/-! ### 1. Rank-Weight Invariance, Linear Independence, and Vector Singleton Bound -/

section RankWeightAndSingleton

variable (F : Type*) {E ι κ : Type*} [Field F] [Field E] [Algebra F E]

/-- Reindexing coordinates along an equivalence preserves column support over `F`. -/
theorem colSupport_comp_equiv (v : ι → E) (e : κ ≃ ι) :
    colSupport F E (v ∘ e) = colSupport F E v := by
  apply le_antisymm
  · rw [colSupport_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨e k, rfl⟩
  · rw [colSupport_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : (v ∘ e) (e.symm i) ∈ Submodule.span F (Set.range (v ∘ e)) :=
      Submodule.subset_span ⟨e.symm i, rfl⟩
    simpa [colSupport_def] using hmem

/-- Reindexing coordinates along an equivalence preserves vector rank weight over `F`. -/
@[simp]
theorem rankWeight_comp_equiv (v : ι → E) (e : κ ≃ ι) :
    rankWeight F E (v ∘ e) = rankWeight F E v := by
  rw [rankWeight_def, rankWeight_def, colSupport_comp_equiv]

/-- Right multiplication by a base-field matrix `Q` cannot enlarge the column support over `F`. -/
theorem colSupport_vecMul_map_le [Fintype ι] (v : ι → E) (Q : Matrix ι κ F) :
    colSupport F E (v ᵥ* Q.map (algebraMap F E)) ≤ colSupport F E v := by
  rw [colSupport_def, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hterm : (v i • Q.map (algebraMap F E) i) k = Q i k • v i := by
    simp [smul_eq_mul, mul_comm, Algebra.smul_def]
  rw [hterm]
  exact Submodule.smul_mem _ (Q i k) (Submodule.subset_span ⟨i, rfl⟩)

/-- Right multiplication by a base-field matrix `Q` cannot increase vector rank weight over `F`. -/
theorem rankWeight_vecMul_map_le [Fintype ι] (v : ι → E) (Q : Matrix ι κ F) :
    rankWeight F E (v ᵥ* Q.map (algebraMap F E)) ≤ rankWeight F E v := by
  rw [rankWeight_def, rankWeight_def]
  have _ : Module.Finite F (colSupport F E v) :=
    Module.Finite.span_of_finite F (Set.finite_range v)
  exact Submodule.finrank_mono (colSupport_vecMul_map_le F v Q)

/-- Right multiplication by an invertible base-field matrix preserves rank weight over `F`. -/
theorem rankWeight_vecMul_map_of_isUnit [Fintype ι] [DecidableEq ι] (v : ι → E)
    {Q : Matrix ι ι F} (hQ : IsUnit Q) :
    rankWeight F E (v ᵥ* Q.map (algebraMap F E)) = rankWeight F E v := by
  obtain ⟨u, rfl⟩ := hQ
  apply le_antisymm (rankWeight_vecMul_map_le F v (u : Matrix ι ι F))
  have hmul : (u : Matrix ι ι F).map (algebraMap F E) *
      (↑u⁻¹ : Matrix ι ι F).map (algebraMap F E) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv]
    ext i j
    simp [Matrix.one_apply]
  have hback : (v ᵥ* (u : Matrix ι ι F).map (algebraMap F E)) ᵥ*
      (↑u⁻¹ : Matrix ι ι F).map (algebraMap F E) = v := by
    rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]
  calc rankWeight F E v
      = rankWeight F E ((v ᵥ* (u : Matrix ι ι F).map (algebraMap F E)) ᵥ*
          (↑u⁻¹ : Matrix ι ι F).map (algebraMap F E)) := by rw [hback]
    _ ≤ rankWeight F E (v ᵥ* (u : Matrix ι ι F).map (algebraMap F E)) :=
        rankWeight_vecMul_map_le F _ _

/-- Rank weight of a finite-length vector never exceeds its Hamming support cardinality. -/
theorem rankWeight_le_card_support [Finite ι] (v : ι → E) :
    rankWeight F E v ≤ (Function.support v).ncard := by
  classical
  let _ := Fintype.ofFinite ι
  let S : Finset ι := Finset.univ.filter fun i ↦ v i ≠ 0
  have hsub : colSupport F E v ≤ Submodule.span F (Set.range fun i : S ↦ v i.val) := by
    rw [colSupport_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : v i = 0
    · rw [hi]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩, rfl⟩
  have _ : Module.Finite F (Submodule.span F (Set.range fun i : S ↦ v i.val)) :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have hS : S.card = (Function.support v).ncard := by
    have hcoe : (S : Set ι) = Function.support v := by ext i; simp [S]
    rw [← hcoe, Set.ncard_coe_finset]
  calc rankWeight F E v
      ≤ Module.finrank F (Submodule.span F (Set.range fun i : S ↦ v i.val)) :=
        Submodule.finrank_mono hsub
    _ ≤ Fintype.card S := finrank_range_le_card (R := F) _
    _ = S.card := Fintype.card_coe S
    _ = (Function.support v).ncard := hS

/-- For a finite coordinate type `ι`, `0 < rankWeight F E v` if and only if `v ≠ 0`. -/
@[simp]
theorem rankWeight_pos_iff [Finite ι] {v : ι → E} : 0 < rankWeight F E v ↔ v ≠ 0 := by
  simp [Nat.pos_iff_ne_zero]

/-- A vector `v : ι → E` has full rank weight `|ι|` iff its entries are `F`-linearly
independent. -/
theorem rankWeight_eq_card_iff_linearIndependent [Fintype ι] (v : ι → E) :
    rankWeight F E v = Fintype.card ι ↔ LinearIndependent F v := by
  rw [rankWeight_def, colSupport_def, eq_comm]
  exact linearIndependent_iff_card_eq_finrank_span.symm

/-- Every coordinate of a full-rank-weight vector is nonzero. -/
theorem apply_ne_zero_of_rankWeight_eq [Fintype ι] {v : ι → E}
    (hv : rankWeight F E v = Fintype.card ι) (i : ι) : v i ≠ 0 :=
  ((rankWeight_eq_card_iff_linearIndependent F v).mp hv).ne_zero i

/-- Restricting a full-rank-weight vector along an embedding `e : κ ↪ ι` preserves full rank
weight `|κ|`. -/
theorem rankWeight_comp_embedding_of_rankWeight_eq [Fintype ι] [Fintype κ]
    {v : ι → E} (hv : rankWeight F E v = Fintype.card ι) (e : κ ↪ ι) :
    rankWeight F E (v ∘ e) = Fintype.card κ := by
  rw [rankWeight_eq_card_iff_linearIndependent] at hv ⊢
  exact hv.comp e e.injective

/-- If `rankWeight F E a = Module.finrank F E` in a finite-dimensional extension `E / F`, then
`colSupport F E a = ⊤`. -/
theorem colSupport_eq_top_of_rankWeight_eq_finrank [FiniteDimensional F E] {ρ : Type*}
    {a : ρ → E} (ha : rankWeight F E a = Module.finrank F E) :
    colSupport F E a = ⊤ :=
  Submodule.eq_top_of_finrank_eq ha

/-- Triangle inequality for rank weight of differences `u - v`. -/
theorem rankWeight_sub_le [Finite ι] (u v : ι → E) :
    rankWeight F E (u - v) ≤ rankWeight F E u + rankWeight F E v := by
  rw [sub_eq_add_neg, ← rankWeight_neg F E v]
  exact rankWeight_add_le F E u (-v)

/-- Every nonzero linear code `C ≤ E^ι` over a finite index type has `1 ≤ rankMinDist F E C`. -/
theorem rankMinDist_pos_of_ne_bot [Finite ι] {C : TauCeti.LinearCode E ι} (hC : C ≠ ⊥) :
    1 ≤ rankMinDist F E C := by
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact le_rankMinDist F E ⟨c₀, hc₀, hc₀_ne⟩ fun _ _ hc_ne ↦ (rankWeight_pos_iff F).mpr hc_ne

/-- **Vector rank-metric Singleton bound**: every nonzero `E`-linear code `C ≤ E^ι` satisfies
`dim_E C + rankMinDist F E C ≤ |ι| + 1`. -/
theorem finrank_add_rankMinDist_le [Fintype ι] {C : TauCeti.LinearCode E ι} (hC : C ≠ ⊥) :
    Module.finrank E C + rankMinDist F E C ≤ Fintype.card ι + 1 := by
  classical
  let d := rankMinDist F E C
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hd_pos : 1 ≤ d := rankMinDist_pos_of_ne_bot F hC
  have hd_le_card : d ≤ Fintype.card ι :=
    (rankMinDist_le_rankWeight F E hc₀ hc₀_ne).trans (rankWeight_le_card F E c₀)
  have hsub_le : Fintype.card ι - (d - 1) ≤ (Finset.univ : Finset ι).card := by
    rw [Finset.card_univ]
    exact Nat.sub_le _ _
  obtain ⟨s, -, hs_card⟩ := Finset.exists_subset_card_eq hsub_le
  let res : C →ₗ[E] (s → E) :=
    { toFun := fun c i ↦ c.val i.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro c hc_res
    by_contra hc_ne
    have hc1_ne : c.val ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
    have hsupp_sub : Function.support c.val ⊆ (s : Set ι)ᶜ := by
      intro i hi hmem
      have hi0 : res c ⟨i, hmem⟩ = 0 := congrFun hc_res ⟨i, hmem⟩
      exact hi hi0
    have hcompl_card : ((s : Set ι)ᶜ).ncard = d - 1 := by
      rw [Set.ncard_compl, Nat.card_eq_fintype_card, Set.ncard_coe_finset, hs_card]
      omega
    have hwt_lt : rankWeight F E c.val < d := by
      calc rankWeight F E c.val
          ≤ (Function.support c.val).ncard := rankWeight_le_card_support F c.val
        _ ≤ ((s : Set ι)ᶜ).ncard := Set.ncard_le_ncard hsupp_sub
        _ = d - 1 := hcompl_card
        _ < d := Nat.sub_lt hd_pos zero_lt_one
    exact hwt_lt.not_ge (rankMinDist_le_rankWeight F E c.property hc1_ne)
  have hfin_le : Module.finrank E C ≤ Fintype.card ι - (d - 1) := by
    calc Module.finrank E C
        ≤ Module.finrank E (s → E) := LinearMap.finrank_le_finrank_of_injective hres_inj
      _ = Fintype.card s := Module.finrank_fintype_fun_eq_card E
      _ = s.card := Fintype.card_coe s
      _ = Fintype.card ι - (d - 1) := hs_card
  omega

end RankWeightAndSingleton

/-! ### 2. Moore Matrix Bridge, Decomposition, and Right Normal Form -/

section MooreBridgeAndNormalForm

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]

/-- The row space `(FiniteField.mooreMatrix F E k a).generatedBy` coincides with
`RankMetric.gabidulinCode F a k`. -/
theorem generatedBy_mooreMatrix {n : ℕ} (k : ℕ) (a : Fin n → E) :
    (FiniteField.mooreMatrix F E k a).generatedBy = gabidulinCode F a k := by
  ext v
  rw [Matrix.mem_generatedBy_iff, mem_gabidulinCode_iff]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c, fun j ↦ ?_⟩
    rw [Matrix.vecMul_eq_sum, Finset.sum_apply, qPolyEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [FiniteField.mooreMatrix_apply, smul_eq_mul]
  · rintro ⟨c, hc⟩
    refine ⟨c, funext fun j ↦ ?_⟩
    rw [← hc j, Matrix.vecMul_eq_sum, Finset.sum_apply, qPolyEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [FiniteField.mooreMatrix_apply, smul_eq_mul]

/-- `FiniteField.mooreMatrix F E k a` is a generator matrix of `gabidulinCode F a k`. -/
theorem isGeneratorMatrix_mooreMatrix {n : ℕ} (k : ℕ) (a : Fin n → E) :
    TauCeti.LinearCode.IsGeneratorMatrix (gabidulinCode F a k)
      (FiniteField.mooreMatrix F E k a) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_mooreMatrix]

/-- Membership in `gabidulinCode F a k` characterized by left multiplication of
`FiniteField.mooreMatrix F E k a`. -/
theorem mem_gabidulinCode_iff_vecMul_mooreMatrix {n : ℕ} (k : ℕ) (a : Fin n → E)
    (v : Fin n → E) :
    v ∈ gabidulinCode F a k ↔ ∃ c : Fin k → E, c ᵥ* FiniteField.mooreMatrix F E k a = v := by
  rw [← generatedBy_mooreMatrix F k a, Matrix.mem_generatedBy_iff]

/-- `gabidulinCode F a k ≤ C` iff every row of `FiniteField.mooreMatrix F E k a` lies in `C`. -/
theorem gabidulinCode_le_iff_mooreMatrix {n : ℕ} (k : ℕ) (a : Fin n → E)
    (C : TauCeti.LinearCode E (Fin n)) :
    gabidulinCode F a k ≤ C ↔ ∀ i : Fin k, (FiniteField.mooreMatrix F E k a).row i ∈ C := by
  rw [← generatedBy_mooreMatrix F k a, Matrix.generatedBy_le_iff]

/-- Every row of `FiniteField.mooreMatrix F E k a` belongs to `gabidulinCode F a k`. -/
theorem mooreMatrix_row_mem_gabidulinCode {n : ℕ} (k : ℕ) (a : Fin n → E) (i : Fin k) :
    (FiniteField.mooreMatrix F E k a).row i ∈ gabidulinCode F a k := by
  rw [← generatedBy_mooreMatrix F k a]
  exact Matrix.row_mem_generatedBy _ i

/-- For `1 ≤ k`, the generating vector `a : ι → E` belongs to `gabidulinCode F a k`. -/
theorem mem_gabidulinCode_self {ι : Type*} {k : ℕ} (hk : 1 ≤ k) (a : ι → E) :
    a ∈ gabidulinCode F a k := by
  rw [mem_gabidulinCode_iff]
  refine ⟨Pi.single ⟨0, hk⟩ 1, fun j ↦ ?_⟩
  rw [qPolyEval_apply, Finset.sum_eq_single ⟨0, hk⟩]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Right multiplication of `FiniteField.mooreMatrix F E k a` by a base-field matrix `Q` equals the
Moore matrix of `a ᵥ* Q.map (algebraMap F E)`. -/
theorem mooreMatrix_mul_map_algebraMap {n l : ℕ} (k : ℕ) (a : Fin n → E)
    (Q : Matrix (Fin n) (Fin l) F) :
    FiniteField.mooreMatrix F E k a * Q.map (algebraMap F E) =
      FiniteField.mooreMatrix F E k (a ᵥ* Q.map (algebraMap F E)) := by
  rw [FiniteField.mooreMatrix_mul_map]
  congr 1
  ext s
  simp [Matrix.vecMul_eq_sum, Algebra.smul_def, mul_comm]

/-- Left multiplication of `FiniteField.mooreMatrix F E k a` by the diagonal matrix of Frobenius
powers of `γ : E` scales the generating tuple `a` by `γ`. -/
theorem diagonal_frobPow_mul_mooreMatrix {n : ℕ} (k : ℕ) (γ : E) (a : Fin n → E) :
    Matrix.diagonal (fun i : Fin k ↦ ((FiniteField.frobeniusAlgHom F E) ^ (i : ℕ)) γ) *
        FiniteField.mooreMatrix F E k a =
      FiniteField.mooreMatrix F E k (γ • a) := by
  ext i j
  simp [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card, mul_pow]

/-- Scaling the generating vector `a` by a nonzero scalar `γ : E` preserves `gabidulinCode`. -/
theorem gabidulinCode_smul {ι : Type*} {k : ℕ} {γ : E} (hγ : γ ≠ 0) (a : ι → E) :
    gabidulinCode F (γ • a) k = gabidulinCode F a k := by
  ext x
  rw [mem_gabidulinCode_iff, mem_gabidulinCode_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i ↦ f i * γ ^ (Fintype.card F ^ (i : ℕ)), fun j ↦ ?_⟩
    rw [← hf j, qPolyEval_apply, qPolyEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_pow, mul_assoc]
  · rintro ⟨f, hf⟩
    refine ⟨fun i ↦ f i * (γ ^ (Fintype.card F ^ (i : ℕ)))⁻¹, fun j ↦ ?_⟩
    rw [← hf j, qPolyEval_apply, qPolyEval_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpow : γ ^ (Fintype.card F ^ (i : ℕ)) ≠ 0 := pow_ne_zero _ hγ
    simp [mul_pow, mul_assoc, inv_mul_cancel_left₀ hpow]

end MooreBridgeAndNormalForm

section MoorePredicate

variable (F : Type*) [Fintype F] {E : Type*} [Field E]

/-- For `1 ≤ k`, `a ↦ FiniteField.mooreMatrix F E k a` is injective. -/
theorem mooreMatrix_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (FiniteField.mooreMatrix F E k (k := n)) := by
  intro a b hab
  ext j
  have h0 := congrFun (congrFun hab ⟨0, hk⟩) j
  simpa using h0

/-- Predicate asserting that a `k × n` matrix over `E` is a Moore matrix
`FiniteField.mooreMatrix F E k a`. -/
@[expose] def IsMooreMatrix {k n : ℕ} (M : Matrix (Fin k) (Fin n) E) : Prop :=
  ∃ a : Fin n → E, M = FiniteField.mooreMatrix F E k a

/-- Definitional unfolding of `RankMetric.IsMooreMatrix`. -/
theorem isMooreMatrix_def {k n : ℕ} (M : Matrix (Fin k) (Fin n) E) :
    IsMooreMatrix F M ↔ ∃ a : Fin n → E, M = FiniteField.mooreMatrix F E k a :=
  Iff.rfl

/-- Characterization of `RankMetric.IsMooreMatrix`. -/
@[simp, grind =]
theorem isMooreMatrix_iff {k n : ℕ} {M : Matrix (Fin k) (Fin n) E} :
    IsMooreMatrix F M ↔ ∃ a : Fin n → E, M = FiniteField.mooreMatrix F E k a :=
  Iff.rfl

/-- Every `FiniteField.mooreMatrix F E k a` satisfies `IsMooreMatrix`. -/
theorem isMooreMatrix_mooreMatrix {k n : ℕ} (a : Fin n → E) :
    IsMooreMatrix F (FiniteField.mooreMatrix F E k a) :=
  ⟨a, rfl⟩

end MoorePredicate

section MooreOperations

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]

/-- The sum of two `k × n` Moore matrices is a Moore matrix. -/
theorem IsMooreMatrix.add {k n : ℕ} {A B : Matrix (Fin k) (Fin n) E}
    (hA : IsMooreMatrix F A) (hB : IsMooreMatrix F B) : IsMooreMatrix F (A + B) := by
  rcases (isMooreMatrix_iff F).mp hA with ⟨a, rfl⟩
  rcases (isMooreMatrix_iff F).mp hB with ⟨b, rfl⟩
  exact ⟨a + b, (FiniteField.mooreMatrix_add F E k a b).symm⟩

/-- The negation of a Moore matrix is a Moore matrix. -/
theorem IsMooreMatrix.neg {k n : ℕ} {A : Matrix (Fin k) (Fin n) E}
    (hA : IsMooreMatrix F A) : IsMooreMatrix F (-A) := by
  rcases (isMooreMatrix_iff F).mp hA with ⟨a, rfl⟩
  exact ⟨-a, (FiniteField.mooreMatrix_neg F E k a).symm⟩

/-- The difference of two `k × n` Moore matrices is a Moore matrix. -/
theorem IsMooreMatrix.sub {k n : ℕ} {A B : Matrix (Fin k) (Fin n) E}
    (hA : IsMooreMatrix F A) (hB : IsMooreMatrix F B) : IsMooreMatrix F (A - B) := by
  rcases (isMooreMatrix_iff F).mp hA with ⟨a, rfl⟩
  rcases (isMooreMatrix_iff F).mp hB with ⟨b, rfl⟩
  exact ⟨a - b, (FiniteField.mooreMatrix_sub F E k a b).symm⟩

/-- Right multiplication of a Moore matrix by a base-field matrix `Q` yields a Moore matrix. -/
theorem IsMooreMatrix.mul_map_algebraMap {k n l : ℕ} {M : Matrix (Fin k) (Fin n) E}
    (hM : IsMooreMatrix F M) (Q : Matrix (Fin n) (Fin l) F) :
    IsMooreMatrix F (M * Q.map (algebraMap F E)) := by
  rcases (isMooreMatrix_iff F).mp hM with ⟨a, rfl⟩
  exact ⟨a ᵥ* Q.map (algebraMap F E), mooreMatrix_mul_map_algebraMap F k a Q⟩

/-- If `a : Fin m → E` has `colSupport F E a = ⊤`, then every `a' : Fin n → E` decomposes as
`a' = a ᵥ* Q.map (algebraMap F E)` and `mooreMatrix F E k a' = mooreMatrix F E k a * Q` for all
`k : ℕ`. -/
theorem mooreMatrix_eq_mul_of_colSupport_eq_top {m n : ℕ} {a : Fin m → E}
    (ha : colSupport F E a = ⊤) (a' : Fin n → E) :
    ∃ Q : Matrix (Fin m) (Fin n) F,
      a' = a ᵥ* Q.map (algebraMap F E) ∧
        ∀ k : ℕ, FiniteField.mooreMatrix F E k a' =
          FiniteField.mooreMatrix F E k a * Q.map (algebraMap F E) := by
  have hmem : ∀ i : Fin n, a' i ∈ Submodule.span F (Set.range a) := fun i ↦ by
    rw [← colSupport_def, ha]
    trivial
  choose Q hQ using fun i : Fin n ↦ (Submodule.mem_span_range_iff_exists_fun F).mp (hmem i)
  let Qmat : Matrix (Fin m) (Fin n) F := Matrix.of fun j i ↦ Q i j
  have ha'_eq : a' = a ᵥ* Qmat.map (algebraMap F E) := by
    ext i
    rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
    change a' i = ∑ j : Fin m, a j * algebraMap F E (Q i j)
    simpa [smul_eq_mul, mul_comm, Algebra.smul_def] using (hQ i).symm
  refine ⟨Qmat, ha'_eq, fun k ↦ ?_⟩
  rw [mooreMatrix_mul_map_algebraMap, ← ha'_eq]

/-- When `1 ≤ k` and `a : Fin m → E` is an `F`-basis vector of `E`, the base-field matrix `Q` in
`FiniteField.mooreMatrix F E k a' = FiniteField.mooreMatrix F E k a * Q` is unique. -/
theorem existsUnique_mooreMatrix_eq_mul_of_linearIndependent {m n k : ℕ} (hk : 1 ≤ k)
    {a : Fin m → E} (hli : LinearIndependent F a) (ha : colSupport F E a = ⊤) (a' : Fin n → E) :
    ∃! Q : Matrix (Fin m) (Fin n) F,
      FiniteField.mooreMatrix F E k a' =
        FiniteField.mooreMatrix F E k a * Q.map (algebraMap F E) := by
  obtain ⟨Q, _, hQ⟩ := mooreMatrix_eq_mul_of_colSupport_eq_top F ha a'
  refine ⟨Q, hQ k, fun Q' hQ' ↦ ?_⟩
  have h0 := congrArg (fun M : Matrix (Fin k) (Fin n) E ↦ M ⟨0, hk⟩) (hQ'.symm.trans (hQ k))
  ext j i
  have hdiff : ∑ r : Fin m, (Q' r i - Q r i) • a r = 0 := by
    have h0i := congrFun h0 i
    simp only [Matrix.mul_apply, FiniteField.mooreMatrix_apply, pow_zero, pow_one,
      Matrix.map_apply] at h0i
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h0i
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans h0i
    rw [sub_smul, Algebra.smul_def, Algebra.smul_def, mul_comm (a r), mul_comm (a r)]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun r ↦ Q' r i - Q r i) hdiff j)

end MooreOperations

section ZeroPaddingNormalForm

/-- Pads a length-`l` vector `v : Fin l → E` with zeros on the right to length `n`. -/
@[expose] def padRightZero {E : Type*} [Zero E] (n : ℕ) {l : ℕ} (v : Fin l → E) : Fin n → E :=
  fun j : Fin n ↦ if h : (j : ℕ) < l then v ⟨j, h⟩ else 0

/-- Definitional unfolding of `RankMetric.padRightZero`. -/
theorem padRightZero_def {E : Type*} [Zero E] (n : ℕ) {l : ℕ} (v : Fin l → E) :
    padRightZero n v = fun j : Fin n ↦ if h : (j : ℕ) < l then v ⟨j, h⟩ else 0 :=
  rfl

/-- Evaluation of `padRightZero` at indices below `l`. -/
@[simp]
theorem padRightZero_apply_lt {E : Type*} [Zero E] (n : ℕ) {l : ℕ} (v : Fin l → E)
    {j : Fin n} (hj : (j : ℕ) < l) :
    padRightZero n v j = v ⟨j, hj⟩ :=
  dite_eq_left hj

/-- Evaluation of `padRightZero` at indices at least `l`. -/
@[simp]
theorem padRightZero_apply_ge {E : Type*} [Zero E] (n : ℕ) {l : ℕ} (v : Fin l → E)
    {j : Fin n} (hj : l ≤ (j : ℕ)) :
    padRightZero n v j = 0 :=
  dite_eq_right (Nat.not_lt.mpr hj)

/-- Zero-padding the zero vector yields the zero vector. -/
@[simp]
theorem padRightZero_zero {E : Type*} [Zero E] (n l : ℕ) :
    padRightZero n (0 : Fin l → E) = 0 := by
  ext j
  by_cases hj : (j : ℕ) < l
  · simp [hj]
  · simp [Nat.le_of_not_lt hj]

/-- Pads the columns of a `ρ × l` matrix with zero columns on the right to `ρ × n`. -/
@[expose] def padColsRightZero {E : Type*} [Zero E] (n : ℕ) {ρ : Type*} {l : ℕ}
    (M : Matrix ρ (Fin l) E) : Matrix ρ (Fin n) E :=
  Matrix.of fun i (j : Fin n) ↦ if h : (j : ℕ) < l then M i ⟨j, h⟩ else 0

/-- Definitional unfolding of `RankMetric.padColsRightZero`. -/
theorem padColsRightZero_def {E : Type*} [Zero E] (n : ℕ) {ρ : Type*} {l : ℕ}
    (M : Matrix ρ (Fin l) E) :
    padColsRightZero n M =
      Matrix.of fun i (j : Fin n) ↦ if h : (j : ℕ) < l then M i ⟨j, h⟩ else 0 :=
  rfl

/-- Entrywise evaluation of `padColsRightZero` at column indices below `l`. -/
@[simp]
theorem padColsRightZero_apply_lt {E : Type*} [Zero E] (n : ℕ) {ρ : Type*} {l : ℕ}
    (M : Matrix ρ (Fin l) E) (i : ρ) {j : Fin n} (hj : (j : ℕ) < l) :
    padColsRightZero n M i j = M i ⟨j, hj⟩ :=
  dite_eq_left hj

/-- Entrywise evaluation of `padColsRightZero` at column indices at least `l`. -/
@[simp]
theorem padColsRightZero_apply_ge {E : Type*} [Zero E] (n : ℕ) {ρ : Type*} {l : ℕ}
    (M : Matrix ρ (Fin l) E) (i : ρ) {j : Fin n} (hj : l ≤ (j : ℕ)) :
    padColsRightZero n M i j = 0 :=
  dite_eq_right (Nat.not_lt.mpr hj)

/-- Vector-matrix multiplication commutes with right zero-padding of columns. -/
theorem vecMul_padColsRightZero {E : Type*} [NonUnitalNonAssocSemiring E]
    (n : ℕ) {ρ : Type*} [Fintype ρ] {l : ℕ} (v : ρ → E) (M : Matrix ρ (Fin l) E) :
    v ᵥ* padColsRightZero n M = padRightZero n (v ᵥ* M) := by
  ext j
  rw [Matrix.vecMul_eq_sum]
  by_cases hj : (j : ℕ) < l
  · simp [hj, Matrix.vecMul_eq_sum, smul_eq_mul]
  · have hge : l ≤ (j : ℕ) := Nat.le_of_not_lt hj
    simp [hge]

/-- The dot product of `w : Fin n → E` with a right-zero-padded vector `padRightZero n v`
(`l ≤ n`) equals the dot product of `w ∘ Fin.castLE hl` with `v`. -/
theorem dotProduct_padRightZero {E : Type*} [NonUnitalNonAssocSemiring E] {n l : ℕ}
    (hl : l ≤ n) (w : Fin n → E) (v : Fin l → E) :
    w ⬝ᵥ padRightZero n v = (w ∘ Fin.castLE hl) ⬝ᵥ v := by
  let e : Fin (l + (n - l)) ≃ Fin n := finCongr (Nat.add_sub_of_le hl)
  change ∑ j : Fin n, w j * padRightZero n v j = ∑ s : Fin l, w (Fin.castLE hl s) * v s
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  have hfst : (∑ s : Fin l, w (e (Fin.castAdd (n - l) s)) *
      padRightZero n v (e (Fin.castAdd (n - l) s))) =
        ∑ s : Fin l, w (Fin.castLE hl s) * v s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : ((e (Fin.castAdd (n - l) s) : Fin n) : ℕ) < l := by simp [e]
    rw [padRightZero_apply_lt n v hs]
    rfl
  have hsnd : (∑ t : Fin (n - l), w (e (Fin.natAdd l t)) *
      padRightZero n v (e (Fin.natAdd l t))) = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have ht : l ≤ ((e (Fin.natAdd l t) : Fin n) : ℕ) := by simp [e]
    rw [padRightZero_apply_ge n v ht, mul_zero]
  rw [hfst, hsnd, add_zero]

/-- Right multiplication of `FiniteField.mooreMatrix F E k a` by `padRightZero n v` restricts `a`
to its first `l` coordinates. -/
theorem mooreMatrix_mulVec_padRightZero (F : Type*) [Fintype F] {E : Type*} [Field E]
    {n l : ℕ} (hl : l ≤ n) (k : ℕ) (a : Fin n → E) (v : Fin l → E) :
    FiniteField.mooreMatrix F E k a *ᵥ padRightZero n v =
      FiniteField.mooreMatrix F E k (a ∘ Fin.castLE hl) *ᵥ v := by
  ext i
  exact dotProduct_padRightZero hl (FiniteField.mooreMatrix F E k a i) v

/-- Moore matrix commutes with right zero-padding. -/
theorem mooreMatrix_padRightZero (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    (k n : ℕ) {l : ℕ} (v : Fin l → E) :
    FiniteField.mooreMatrix F E k (padRightZero n v) =
      padColsRightZero n (FiniteField.mooreMatrix F E k v) := by
  ext i j
  by_cases hj : (j : ℕ) < l
  · simp [FiniteField.mooreMatrix_apply, hj]
  · have hge : l ≤ (j : ℕ) := Nat.le_of_not_lt hj
    simp [FiniteField.mooreMatrix_apply, hge]

/-- **Normal form under $\mathrm{GL}_n(F)$**: every vector `a : Fin n → E` of rank weight
`l = rankWeight F E a` reduces under an invertible `Q ∈ GL_n(F)` to `padRightZero n a'` for a
full-rank-weight vector `a' : Fin l → E`. -/
theorem exists_padRightZero_mul_unit_of_rankWeight_eq (F : Type*) [Field F] {E : Type*} [Field E]
    [Algebra F E] {n : ℕ} (a : Fin n → E) :
    ∃ (a' : Fin (rankWeight F E a) → E) (Q : Matrix (Fin n) (Fin n) F),
      IsUnit Q ∧ rankWeight F E a' = rankWeight F E a ∧
        a = padRightZero n a' ᵥ* Q.map (algebraMap F E) := by
  classical
  let l : ℕ := rankWeight F E a
  have hl : l ≤ n := by simpa [l] using rankWeight_le_card F E a
  have _ : Module.Finite F (colSupport F E a) :=
    Module.Finite.span_of_finite F (Set.finite_range a)
  let b : Module.Basis (Fin l) F (colSupport F E a) :=
    Module.finBasisOfFinrankEq F (colSupport F E a) rfl
  let a' : Fin l → E := fun s ↦ (b s : E)
  have ha'_li : LinearIndependent F a' :=
    (LinearMap.linearIndependent_iff (colSupport F E a).subtype
      (Submodule.ker_subtype (colSupport F E a))).mpr b.linearIndependent
  have ha'_wt : rankWeight F E a' = l :=
    ((rankWeight_eq_card_iff_linearIndependent F a').mpr ha'_li).trans (Fintype.card_fin l)
  let φ₀ : (Fin n → F) →ₗ[F] colSupport F E a :=
    { toFun := fun c ↦ ∑ j : Fin n, c j • ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩
      map_add' := fun c d ↦ by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_add, Submodule.coe_smul,
          Pi.add_apply, add_smul]
        exact Finset.sum_add_distrib
      map_smul' := fun r c ↦ by
        apply Subtype.ext
        simp [Finset.smul_sum, smul_smul] }
  have hφ₀_surj : Function.Surjective φ₀ := by
    rintro ⟨y, hy⟩
    rw [colSupport_def, Submodule.mem_span_range_iff_exists_fun F] at hy
    obtain ⟨c, rfl⟩ := hy
    refine ⟨c, Subtype.ext ?_⟩
    simp [φ₀]
  let ψ : (Fin n → F) →ₗ[F] (Fin l → F) := b.equivFun.toLinearMap.comp φ₀
  have hψ_surj : Function.Surjective ψ := b.equivFun.surjective.comp hφ₀_surj
  choose u hu using fun s : Fin l ↦ hψ_surj (Pi.single s 1)
  let r : (Fin l → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun w ↦ ∑ s : Fin l, w s • u s
      map_add' := fun w₁ w₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [Finset.smul_sum, smul_smul] }
  have hr_inv : ∀ w : Fin l → F, ψ (r w) = w := fun w ↦ by
    have hsum : ψ (r w) = ∑ s : Fin l, w s • ψ (u s) := by simp [r]
    rw [hsum]
    simp only [hu]
    ext t
    simp [Pi.single_apply]
  have hdim_ker : Module.finrank F (LinearMap.ker ψ) = n - l := by
    have hrk := ψ.finrank_range_add_finrank_ker
    have hrg : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hψ_surj
    rw [hrg, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin] at hrk
    omega
  let bK : Module.Basis (Fin (n - l)) F (LinearMap.ker ψ) :=
    Module.finBasisOfFinrankEq F (LinearMap.ker ψ) hdim_ker
  have hsub_ker : ∀ v : Fin n → F, v - r (ψ v) ∈ LinearMap.ker ψ := fun v ↦ by
    rw [LinearMap.mem_ker, map_sub, hr_inv, sub_self]
  let E₁ : ((Fin l → F) × (Fin (n - l) → F)) ≃ₗ[F] (Fin n → F) :=
    { toFun := fun p ↦ r p.1 + ∑ t : Fin (n - l), p.2 t • (bK t : Fin n → F)
      invFun := fun v ↦ (ψ v, bK.equivFun ⟨v - r (ψ v), hsub_ker v⟩)
      left_inv := fun ⟨w, z⟩ ↦ by
        have hψ_ker : ψ (r w + ∑ t : Fin (n - l), z t • (bK t : Fin n → F)) = w := by
          rw [map_add, hr_inv, map_sum, Finset.sum_eq_zero]
          · exact add_zero w
          · intro t _
            rw [map_smul, LinearMap.mem_ker.mp (bK t).property, smul_zero]
        apply Prod.ext
        · exact hψ_ker
        · have heq : (⟨(r w + ∑ t : Fin (n - l), z t • (bK t : Fin n → F)) -
              r (ψ (r w + ∑ t : Fin (n - l), z t • (bK t : Fin n → F))),
              hsub_ker _⟩ : LinearMap.ker ψ) = ∑ t : Fin (n - l), z t • bK t := by
            apply Subtype.ext
            simp [hψ_ker]
          have hsymm : (∑ t : Fin (n - l), z t • bK t) = bK.equivFun.symm z :=
            (Module.Basis.equivFun_symm_apply bK z).symm
          change bK.equivFun ⟨(r w + ∑ t : Fin (n - l), z t • (bK t : Fin n → F)) -
              r (ψ (r w + ∑ t : Fin (n - l), z t • (bK t : Fin n → F))),
              hsub_ker _⟩ = z
          rw [heq, hsymm]
          exact bK.equivFun.apply_symm_apply z
      right_inv := fun v ↦ by
        have hsum := congrArg Subtype.val (bK.sum_repr ⟨v - r (ψ v), hsub_ker v⟩)
        rw [Submodule.coe_sum] at hsum
        simp only [Submodule.coe_smul, Module.Basis.equivFun_apply] at hsum ⊢
        rw [hsum, add_sub_cancel]
      map_add' := fun ⟨w₁, z₁⟩ ⟨w₂, z₂⟩ ↦ by
        simp [map_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c ⟨w, z⟩ ↦ by
        simp [map_smul, Finset.smul_sum, smul_smul] }
  let splitEquiv : ((Fin l → F) × (Fin (n - l) → F)) ≃ₗ[F] (Fin n → F) :=
    { toFun := fun p (i : Fin n) ↦
        if hi : (i : ℕ) < l then p.1 ⟨i, hi⟩ else p.2 ⟨(i : ℕ) - l, by omega⟩
      invFun := fun v ↦
        (fun s ↦ v ⟨s, s.isLt.trans_le hl⟩, fun t ↦ v ⟨l + t, by omega⟩)
      left_inv := fun ⟨w, z⟩ ↦ by
        ext s
        · simp [s.isLt]
        · have hge : ¬ l + (s : ℕ) < l := by omega
          simp [hge]
      right_inv := fun v ↦ by
        ext i
        by_cases hi : (i : ℕ) < l
        · simp [hi]
        · have hadd : l + ((i : ℕ) - l) = i := by omega
          simp [hi, hadd]
      map_add' := fun p q ↦ by
        ext i
        by_cases hi : (i : ℕ) < l <;> simp [hi]
      map_smul' := fun c p ↦ by
        ext i
        by_cases hi : (i : ℕ) < l <;> simp [hi] }
  let L : (Fin n → F) ≃ₗ[F] (Fin n → F) := E₁.symm.trans splitEquiv
  let Q : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' L.toLinearMap
  let Qinv : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' L.symm.toLinearMap
  have hQ_unit : IsUnit Q := by
    refine ⟨⟨Q, Qinv, ?_, ?_⟩, rfl⟩
    · rw [← LinearMap.toMatrix'_comp]
      change LinearMap.toMatrix' (L.toLinearMap.comp L.symm.toLinearMap) = 1
      have hid : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hid, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp]
      change LinearMap.toMatrix' (L.symm.toLinearMap.comp L.toLinearMap) = 1
      have hid : L.symm.toLinearMap.comp L.toLinearMap = LinearMap.id := by
        ext v; simp
      rw [hid, LinearMap.toMatrix'_id]
  have ha_eq : a = padRightZero n a' ᵥ* Q.map (algebraMap F E) := by
    ext j
    rw [Matrix.vecMul_eq_sum, Finset.sum_apply]
    let e : Fin (l + (n - l)) ≃ Fin n := finCongr (Nat.add_sub_of_le hl)
    let g : Fin n → E := fun i ↦ if h : (i : ℕ) < l then Q i j • a' ⟨i, h⟩ else 0
    have hj_split :
        (∑ i : Fin n, (padRightZero n a' i • Q.map (algebraMap F E) i) j) =
          ∑ i : Fin n, g i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change padRightZero n a' i * algebraMap F E (Q i j) = g i
      by_cases hi : (i : ℕ) < l
      · simp [g, hi, Algebra.smul_def, mul_comm]
      · simp [g, hi, Nat.le_of_not_lt hi]
    have hsum_fin : (∑ i : Fin n, g i) = ∑ s : Fin l, Q ⟨s, s.isLt.trans_le hl⟩ j • a' s := by
      rw [← Equiv.sum_comp e g, Fin.sum_univ_add]
      have hfst : (∑ s : Fin l, g (e (Fin.castAdd (n - l) s))) =
          ∑ s : Fin l, Q ⟨s, s.isLt.trans_le hl⟩ j • a' s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hs : ((e (Fin.castAdd (n - l) s) : Fin n) : ℕ) < l := by
          simp [e]
        simp only [g, dite_eq_left hs]
        rfl
      have hsnd : (∑ t : Fin (n - l), g (e (Fin.natAdd l t))) = 0 := by
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have ht : ¬ ((e (Fin.natAdd l t) : Fin n) : ℕ) < l := by
          simp [e]
        exact dite_eq_right ht
      rw [hfst, hsnd, add_zero]
    have hQ_col : ∀ s : Fin l,
        Q ⟨s, s.isLt.trans_le hl⟩ j = b.equivFun ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩ s := by
      intro s
      have hL_eval : L (Pi.single j 1) ⟨s, s.isLt.trans_le hl⟩ =
          (E₁.symm (Pi.single j 1)).1 s := by
        change splitEquiv (E₁.symm (Pi.single j 1)) ⟨s, s.isLt.trans_le hl⟩ = _
        change (if h : (s : ℕ) < l then (E₁.symm (Pi.single j 1)).1 ⟨s, h⟩ else _) = _
        rw [dite_eq_left s.isLt]
      have hE₁ : (E₁.symm (Pi.single j 1)).1 = ψ (Pi.single j 1) := rfl
      have hφ_eval : φ₀ (Pi.single j 1) = ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩ := by
        apply Subtype.ext
        simp [φ₀, Pi.single_apply]
      have hQ_apply : Q ⟨s, s.isLt.trans_le hl⟩ j = L (Pi.single j 1) ⟨s, s.isLt.trans_le hl⟩ := rfl
      rw [hQ_apply, hL_eval, hE₁]
      simp [ψ, hφ_eval]
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩)
    rw [Submodule.coe_sum] at hrepr
    simp only [Submodule.coe_smul] at hrepr
    calc a j
        = ∑ s : Fin l, (b.equivFun ⟨a j, Submodule.subset_span ⟨j, rfl⟩⟩ s) • (b s : E) :=
            hrepr.symm
      _ = ∑ s : Fin l, Q ⟨s, s.isLt.trans_le hl⟩ j • a' s := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hQ_col s]
      _ = ∑ i : Fin n, g i := hsum_fin.symm
      _ = ∑ i : Fin n, (padRightZero n a' i • Q.map (algebraMap F E) i) j := hj_split.symm
  exact ⟨a', Q, hQ_unit, ha'_wt, ha_eq⟩

/-- **Moore matrix normal form under $\mathrm{GL}_n(F)$**: combined vector and Moore-matrix
decomposition `a = (a', 0) Q` and `mooreMatrix F E k a = [mooreMatrix F E k a' | 0] Q`. -/
theorem exists_mooreMatrix_padColsRightZero_mul_unit (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {n : ℕ} (k : ℕ) (a : Fin n → E) :
    ∃ (a' : Fin (rankWeight F E a) → E) (Q : Matrix (Fin n) (Fin n) F),
      IsUnit Q ∧ rankWeight F E a' = rankWeight F E a ∧
        a = padRightZero n a' ᵥ* Q.map (algebraMap F E) ∧
        FiniteField.mooreMatrix F E k a =
          padColsRightZero n (FiniteField.mooreMatrix F E k a') * Q.map (algebraMap F E) := by
  obtain ⟨a', Q, hQ, ha'_wt, ha_eq⟩ := exists_padRightZero_mul_unit_of_rankWeight_eq F a
  refine ⟨a', Q, hQ, ha'_wt, ha_eq, ?_⟩
  rw [← mooreMatrix_padRightZero F k n a', mooreMatrix_mul_map_algebraMap, ← ha_eq]

end ZeroPaddingNormalForm

/-! ### 3. `IsGabidulinCode`, Singleton MRD Property, and Unique Decoding -/

section MRDAndUniqueDecoding

variable (F : Type*) [Field F] [Fintype F] {E ι : Type*} [Field E] [Algebra F E]

private theorem gabidulinCode_comp_equiv {κ : Type*} (g : ι → E) (e : κ ≃ ι) (k : ℕ) :
    gabidulinCode F (g ∘ e) k =
      (gabidulinCode F g k).map (LinearEquiv.funCongrLeft E E e).toLinearMap := by
  ext x
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
    mem_gabidulinCode_iff]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨x ∘ e.symm, ⟨f, fun i ↦ ?_⟩, ?_⟩
    · simpa using hf (e.symm i)
    · ext j; simp
  · rintro ⟨y, ⟨f, hy⟩, rfl⟩
    exact ⟨f, fun j ↦ hy (e j)⟩

/-- Predicate expressing that `C : TauCeti.LinearCode E ι` is an `[n, k]` Gabidulin code over
`E / F`, i.e., `1 ≤ k ≤ |ι|` and `C = gabidulinCode F a k` for some `a : ι → E` of full rank
weight `|ι|`. -/
@[expose] def IsGabidulinCode [Fintype ι] (k : ℕ) (C : TauCeti.LinearCode E ι) : Prop :=
  1 ≤ k ∧ k ≤ Fintype.card ι ∧
    ∃ a : ι → E, rankWeight F E a = Fintype.card ι ∧ C = gabidulinCode F a k

/-- Definitional unfolding of `RankMetric.IsGabidulinCode`. -/
theorem isGabidulinCode_def [Fintype ι] (k : ℕ) (C : TauCeti.LinearCode E ι) :
    IsGabidulinCode F k C ↔
      1 ≤ k ∧ k ≤ Fintype.card ι ∧
        ∃ a : ι → E, rankWeight F E a = Fintype.card ι ∧ C = gabidulinCode F a k :=
  Iff.rfl

/-- Characterization of `RankMetric.IsGabidulinCode`. -/
@[simp, grind =]
theorem isGabidulinCode_iff [Fintype ι] {k : ℕ} {C : TauCeti.LinearCode E ι} :
    IsGabidulinCode F k C ↔
      1 ≤ k ∧ k ≤ Fintype.card ι ∧
        ∃ a : ι → E, rankWeight F E a = Fintype.card ι ∧ C = gabidulinCode F a k :=
  Iff.rfl

/-- Dimension of `gabidulinCode F a k` over `E` without `[FiniteDimensional F E]` whenever
`rankWeight F E a = |ι|` and `k ≤ |ι|`. -/
theorem finrank_gabidulinCode_of_rankWeight [Fintype ι] {k : ℕ} {a : ι → E}
    (ha : rankWeight F E a = Fintype.card ι) (hk : k ≤ Fintype.card ι) :
    Module.finrank E (gabidulinCode F a k) = k := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hcode : gabidulinCode F (a ∘ e) k =
      (gabidulinCode F a k).map (LinearEquiv.funCongrLeft E E e).toLinearMap :=
    gabidulinCode_comp_equiv F a e k
  have hae_li : LinearIndependent F (a ∘ e) := by
    rw [← rankWeight_eq_card_iff_linearIndependent, Fintype.card_fin, rankWeight_comp_equiv]
    exact ha
  have hdim_e : Module.finrank E (gabidulinCode F (a ∘ e) k) = k := by
    rw [← generatedBy_mooreMatrix F k (a ∘ e), Matrix.finrank_generatedBy]
    exact FiniteField.rank_mooreMatrix_of_le hk hae_li
  rw [hcode, LinearEquiv.finrank_map_eq] at hdim_e
  exact hdim_e

/-- Every `[n, k]` Gabidulin code has `E`-dimension `k`. -/
theorem IsGabidulinCode.finrank_eq [Fintype ι] {k : ℕ} {C : TauCeti.LinearCode E ι}
    (hC : IsGabidulinCode F k C) : Module.finrank E C = k := by
  rw [isGabidulinCode_iff] at hC
  rcases hC with ⟨_, hkn, a, ha, rfl⟩
  exact finrank_gabidulinCode_of_rankWeight F ha hkn

/-- Every nonzero codeword of `gabidulinCode F a k` (`k ≤ |ι|`, `rankWeight F E a = |ι|`) has rank
weight at least `|ι| - k + 1`. -/
theorem le_rankWeight_of_mem_gabidulinCode [Fintype ι] {k : ℕ} {a : ι → E}
    (hkn : k ≤ Fintype.card ι) (ha : rankWeight F E a = Fintype.card ι)
    {c : ι → E} (hc_mem : c ∈ gabidulinCode F a k) (hc_ne : c ≠ 0) :
    Fintype.card ι - k + 1 ≤ rankWeight F E c := by
  classical
  by_contra hlt
  push Not at hlt
  let n := Fintype.card ι
  let l := rankWeight F E c
  have hl_le : l ≤ n - k := by omega
  let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
  let ce : Fin n → E := c ∘ e
  let ae : Fin n → E := a ∘ e
  have hce_mem : ce ∈ gabidulinCode F ae k := by
    rw [gabidulinCode_comp_equiv]
    refine ⟨c, hc_mem, ?_⟩
    ext j; rfl
  obtain ⟨lam, hlam⟩ := (mem_gabidulinCode_iff_vecMul_mooreMatrix F k ae ce).mp hce_mem
  have hce_ne : ce ≠ 0 := fun h0 ↦ hc_ne (funext fun i ↦ by simpa [ce] using congrFun h0 (e.symm i))
  have hlam_ne : lam ≠ 0 := by
    intro h0
    apply hce_ne
    rw [← hlam, h0, Matrix.zero_vecMul]
  have hce_wt : rankWeight F E ce = l := rankWeight_comp_equiv F c e
  have hae_wt : rankWeight F E ae = n := (rankWeight_comp_equiv F a e).trans ha
  obtain ⟨c', Q, hQ_unit, _, hce_eq⟩ := exists_padRightZero_mul_unit_of_rankWeight_eq F ce
  obtain ⟨u, rfl⟩ := hQ_unit
  let Qinv : Matrix (Fin n) (Fin n) F := ↑u⁻¹
  have hQinv_unit : IsUnit Qinv := Units.isUnit u⁻¹
  have hQmul : (u : Matrix (Fin n) (Fin n) F).map (algebraMap F E) *
      Qinv.map (algebraMap F E) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv]
    ext i j
    simp [Matrix.one_apply]
  let b : Fin n → E := ae ᵥ* Qinv.map (algebraMap F E)
  have hb_wt : rankWeight F E b = n :=
    (rankWeight_vecMul_map_of_isUnit F ae hQinv_unit).trans hae_wt
  have hlam_b : lam ᵥ* FiniteField.mooreMatrix F E k b = padRightZero n c' := by
    calc lam ᵥ* FiniteField.mooreMatrix F E k b
        = lam ᵥ* (FiniteField.mooreMatrix F E k ae * Qinv.map (algebraMap F E)) := by
            rw [mooreMatrix_mul_map_algebraMap]
      _ = (lam ᵥ* FiniteField.mooreMatrix F E k ae) ᵥ* Qinv.map (algebraMap F E) :=
            (Matrix.vecMul_vecMul lam _ _).symm
      _ = (padRightZero n c' ᵥ* (u : Matrix (Fin n) (Fin n) F).map (algebraMap F E)) ᵥ*
            Qinv.map (algebraMap F E) := by conv_lhs => rw [hlam, hce_eq]
      _ = padRightZero n c' ᵥ* ((u : Matrix (Fin n) (Fin n) F).map (algebraMap F E) *
            Qinv.map (algebraMap F E)) := Matrix.vecMul_vecMul _ _ _
      _ = padRightZero n c' := by rw [hQmul, Matrix.vecMul_one]
  let emb : Fin k ↪ Fin n :=
    ⟨fun t ↦ ⟨l + (t : ℕ), by omega⟩, fun t₁ t₂ h ↦ Fin.ext (by
      have hv := congrArg Fin.val h
      dsimp at hv
      omega)⟩
  have hb0_li : LinearIndependent F (b ∘ emb) := by
    rw [← rankWeight_eq_card_iff_linearIndependent]
    exact rankWeight_comp_embedding_of_rankWeight_eq F (by simpa using hb_wt) emb
  have hzero : lam ᵥ* FiniteField.mooreMatrix F E k (b ∘ emb) = 0 := by
    ext t
    have hbt := congrFun hlam_b (emb t)
    have hge : rankWeight F E ce ≤ ((emb t : Fin n) : ℕ) := by
      have : l ≤ ((emb t : Fin n) : ℕ) := Nat.le_add_right l t.val
      omega
    rw [padRightZero_apply_ge n c' hge] at hbt
    simpa [Matrix.vecMul_eq_sum, FiniteField.mooreMatrix_apply, emb] using hbt
  have hli := FiniteField.linearIndependent_row_mooreMatrix le_rfl hb0_li
  have hinj : Function.Injective (FiniteField.mooreMatrix F E k (b ∘ emb)).vecMul :=
    Matrix.vecMul_injective_iff.mpr hli
  exact hlam_ne (hinj (hzero.trans
    (Matrix.zero_vecMul (FiniteField.mooreMatrix F E k (b ∘ emb))).symm))

/-- **MRD property**: an `[n, k]` Gabidulin code `gabidulinCode F a k` attains minimum rank
distance `|ι| - k + 1` (without assuming `[FiniteDimensional F E]`). -/
theorem rankMinDist_gabidulinCode_of_rankWeight [Fintype ι] {k : ℕ} {a : ι → E}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (ha : rankWeight F E a = Fintype.card ι) :
    rankMinDist F E (gabidulinCode F a k) = Fintype.card ι - k + 1 := by
  have hfin : Module.finrank E (gabidulinCode F a k) = k :=
    finrank_gabidulinCode_of_rankWeight F ha hkn
  have hne : gabidulinCode F a k ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    omega
  obtain ⟨c₀, hc₀, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : Fintype.card ι - k + 1 ≤ rankMinDist F E (gabidulinCode F a k) :=
    le_rankMinDist F E ⟨c₀, hc₀, hc₀_ne⟩
      fun _ hc_mem hc_ne ↦ le_rankWeight_of_mem_gabidulinCode F hkn ha hc_mem hc_ne
  have hge := finrank_add_rankMinDist_le F hne
  rw [hfin] at hge
  omega

/-- Every `[n, k]` Gabidulin code attains the rank-metric Singleton bound `|ι| - k + 1`. -/
theorem IsGabidulinCode.rankMinDist_eq [Fintype ι] {k : ℕ} {C : TauCeti.LinearCode E ι}
    (hC : IsGabidulinCode F k C) :
    rankMinDist F E C = Fintype.card ι - k + 1 := by
  rw [isGabidulinCode_iff] at hC
  rcases hC with ⟨hk1, hkn, a, ha, rfl⟩
  exact rankMinDist_gabidulinCode_of_rankWeight F hk1 hkn ha

/-- **Unique bounded-distance rank decoding**: if `2 * r ≤ |ι| - k`, then for any `y : ι → E`
there is at most one codeword `c ∈ gabidulinCode F a k` with `vectorRankDist F E y c ≤ r`. -/
theorem eq_of_vectorRankDist_le_gabidulinCode [Fintype ι] {k r : ℕ} {a y c₁ c₂ : ι → E}
    (hkn : k ≤ Fintype.card ι) (ha : rankWeight F E a = Fintype.card ι)
    (hr : 2 * r ≤ Fintype.card ι - k)
    (hc₁ : c₁ ∈ gabidulinCode F a k) (hc₂ : c₂ ∈ gabidulinCode F a k)
    (hd₁ : vectorRankDist F E y c₁ ≤ r) (hd₂ : vectorRankDist F E y c₂ ≤ r) :
    c₁ = c₂ := by
  by_contra hne
  have hsub_mem : c₁ - c₂ ∈ gabidulinCode F a k := (gabidulinCode F a k).sub_mem hc₁ hc₂
  have hsub_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hge := le_rankWeight_of_mem_gabidulinCode F hkn ha hsub_mem hsub_ne
  have htri : rankWeight F E (c₁ - c₂) ≤ 2 * r := by
    calc rankWeight F E (c₁ - c₂)
        = vectorRankDist F E c₁ c₂ := rfl
      _ ≤ vectorRankDist F E c₁ y + vectorRankDist F E y c₂ :=
          vectorRankDist_triangle F E c₁ y c₂
      _ = vectorRankDist F E y c₁ + vectorRankDist F E y c₂ := by
          rw [vectorRankDist_comm F E c₁ y]
      _ ≤ r + r := Nat.add_le_add hd₁ hd₂
      _ = 2 * r := (two_mul r).symm
  omega

/-- Unique bounded-distance rank decoding for any `[n, k]` Gabidulin code `C`. -/
theorem IsGabidulinCode.eq_of_vectorRankDist_le [Fintype ι] {k r : ℕ}
    {C : TauCeti.LinearCode E ι} (hC : IsGabidulinCode F k C) {y c₁ c₂ : ι → E}
    (hr : 2 * r ≤ Fintype.card ι - k) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hd₁ : vectorRankDist F E y c₁ ≤ r) (hd₂ : vectorRankDist F E y c₂ ≤ r) :
    c₁ = c₂ := by
  rw [isGabidulinCode_iff] at hC
  rcases hC with ⟨_, hkn, a, ha, rfl⟩
  exact eq_of_vectorRankDist_le_gabidulinCode F hkn ha hr hc₁ hc₂ hd₁ hd₂

end MRDAndUniqueDecoding

/-! ### 4. Kernel Vectors of Codimension-One Moore Matrices and Euclidean Duality -/

section MooreKernelAndEuclideanDual

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]

/-- When `a : Fin n → E` has full rank weight `n`, the square `n × n` Moore matrix
`FiniteField.mooreMatrix F E n a` has trivial right kernel. -/
theorem checkedBy_mooreMatrix_eq_bot {n : ℕ} {a : Fin n → E} (ha : rankWeight F E a = n) :
    (FiniteField.mooreMatrix F E n a).checkedBy = ⊥ := by
  have ha_li : LinearIndependent F a := by
    rw [← rankWeight_eq_card_iff_linearIndependent, Fintype.card_fin]
    exact ha
  rw [← Submodule.finrank_eq_zero, Matrix.finrank_checkedBy, Fintype.card_fin,
    FiniteField.rank_mooreMatrix_square ha_li, Nat.sub_self]

/-- **Full rank weight of kernel vectors of `(n - 1) × n` Moore matrices**: if `a : Fin n → E`
has full rank weight `n`, then every nonzero vector
`h ∈ (FiniteField.mooreMatrix F E (n - 1) a).checkedBy` also has full rank weight `n`. -/
theorem rankWeight_eq_card_of_mem_checkedBy_mooreMatrix {n : ℕ} {a h : Fin n → E}
    (ha : rankWeight F E a = n) (hh_ne : h ≠ 0)
    (hh_chk : h ∈ (FiniteField.mooreMatrix F E (n - 1) a).checkedBy) :
    rankWeight F E h = n := by
  classical
  by_contra hlt_ne
  have hle_n : rankWeight F E h ≤ n := by simpa [Fintype.card_fin] using rankWeight_le_card F E h
  have hlt : rankWeight F E h < n := lt_of_le_of_ne hle_n hlt_ne
  let l := rankWeight F E h
  have hl_pos : 0 < l := (rankWeight_pos_iff F).mpr hh_ne
  have hl_le_sub : l ≤ n - 1 := by omega
  have hl_le : l ≤ n := by omega
  obtain ⟨h', Q, hQ_unit, hh'_wt, hh_eq⟩ := exists_padRightZero_mul_unit_of_rankWeight_eq F h
  have hh'_ne : h' ≠ 0 := (rankWeight_pos_iff F).mp (hh'_wt.symm ▸ hl_pos)
  obtain ⟨u, rfl⟩ := hQ_unit
  let Qt : Matrix (Fin n) (Fin n) F := (u : Matrix (Fin n) (Fin n) F)ᵀ
  have hQt_unit : IsUnit Qt := by
    refine ⟨⟨Qt, (↑u⁻¹ : Matrix (Fin n) (Fin n) F)ᵀ, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    · rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  let b : Fin n → E := a ᵥ* Qt.map (algebraMap F E)
  have hb_wt : rankWeight F E b = n :=
    (rankWeight_vecMul_map_of_isUnit F a hQt_unit).trans ha
  have hchk_zero : FiniteField.mooreMatrix F E (n - 1) a *ᵥ h = 0 :=
    Matrix.mem_checkedBy_iff.mp hh_chk
  have hmoore_h : FiniteField.mooreMatrix F E l a *ᵥ h = 0 := by
    ext i
    have hi' : (i : ℕ) < n - 1 := by omega
    exact congrFun hchk_zero ⟨i, hi'⟩
  have hh_mulVec : h = Qt.map (algebraMap F E) *ᵥ padRightZero n h' :=
    hh_eq.trans (by rw [← Matrix.mulVec_transpose, Matrix.transpose_map])
  have hmoore_pad : FiniteField.mooreMatrix F E l b *ᵥ padRightZero n h' = 0 := by
    calc FiniteField.mooreMatrix F E l b *ᵥ padRightZero n h'
        = (FiniteField.mooreMatrix F E l a * Qt.map (algebraMap F E)) *ᵥ padRightZero n h' := by
            rw [mooreMatrix_mul_map_algebraMap]
      _ = FiniteField.mooreMatrix F E l a *ᵥ (Qt.map (algebraMap F E) *ᵥ padRightZero n h') :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = FiniteField.mooreMatrix F E l a *ᵥ h := by rw [← hh_mulVec]
      _ = 0 := hmoore_h
  let emb : Fin l ↪ Fin n := ⟨Fin.castLE hl_le, Fin.castLE_injective hl_le⟩
  have hb0_wt : rankWeight F E (b ∘ Fin.castLE hl_le) = l := by
    simpa [Fintype.card_fin, emb] using
      rankWeight_comp_embedding_of_rankWeight_eq F (by simpa [Fintype.card_fin] using hb_wt) emb
  have hh'_chk : h' ∈ (FiniteField.mooreMatrix F E l (b ∘ Fin.castLE hl_le)).checkedBy := by
    rw [Matrix.mem_checkedBy_iff, ← mooreMatrix_mulVec_padRightZero F hl_le]
    exact hmoore_pad
  have hbot : (FiniteField.mooreMatrix F E l (b ∘ Fin.castLE hl_le)).checkedBy = ⊥ :=
    checkedBy_mooreMatrix_eq_bot F hb0_wt
  exact hh'_ne ((Submodule.mem_bot E).mp (hbot ▸ hh'_chk))

/-- When `1 ≤ n` and `a : Fin n → E` has full rank weight `n`, the kernel of
`FiniteField.mooreMatrix F E (n - 1) a` has `E`-dimension `1`. -/
theorem finrank_checkedBy_mooreMatrix_sub_one {n : ℕ} {a : Fin n → E}
    (hn : 1 ≤ n) (ha : rankWeight F E a = n) :
    Module.finrank E (FiniteField.mooreMatrix F E (n - 1) a).checkedBy = 1 := by
  have ha_li : LinearIndependent F a := by
    rw [← rankWeight_eq_card_iff_linearIndependent, Fintype.card_fin]
    exact ha
  rw [Matrix.finrank_checkedBy, Fintype.card_fin,
    FiniteField.rank_mooreMatrix_of_le (Nat.sub_le n 1) ha_li]
  omega

/-- When `1 ≤ n` and `a : Fin n → E` has full rank weight `n`, there exists a nonzero vector
`h ∈ (FiniteField.mooreMatrix F E (n - 1) a).checkedBy` of full rank weight `n`. -/
theorem exists_mem_checkedBy_mooreMatrix_sub_one {n : ℕ} {a : Fin n → E}
    (hn : 1 ≤ n) (ha : rankWeight F E a = n) :
    ∃ h ∈ (FiniteField.mooreMatrix F E (n - 1) a).checkedBy,
      h ≠ 0 ∧ rankWeight F E h = n := by
  have hne_bot : (FiniteField.mooreMatrix F E (n - 1) a).checkedBy ≠ ⊥ := by
    intro hbot
    have hfin := finrank_checkedBy_mooreMatrix_sub_one F hn ha
    rw [hbot, finrank_bot] at hfin
    exact zero_ne_one hfin
  obtain ⟨h, hh_mem, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨h, hh_mem, hh_ne, rankWeight_eq_card_of_mem_checkedBy_mooreMatrix F ha hh_ne hh_mem⟩

private lemma frobeniusAlgHom_pow_rankWeight_eq {ι : Type*} [Finite E] (l : ℕ) (v : ι → E) :
    rankWeight F E (fun j ↦ ((FiniteField.frobeniusAlgHom F E) ^ l) (v j)) = rankWeight F E v := by
  let φ : E →ₐ[F] E := (FiniteField.frobeniusAlgHom F E) ^ l
  have hbij : Function.Bijective φ :=
    ⟨RingHom.injective φ.toRingHom, Finite.surjective_of_injective (RingHom.injective φ.toRingHom)⟩
  let e : E ≃ₐ[F] E := AlgEquiv.ofBijective φ hbij
  have hmap : colSupport F E (fun j ↦ φ (v j)) = (colSupport F E v).map e.toLinearMap := by
    apply le_antisymm
    · rw [colSupport_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨v i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, colSupport_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
  rw [rankWeight_def, hmap, LinearEquiv.finrank_map_eq, ← rankWeight_def]

/-- If `k < n` and `(fun j ↦ ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)) (b j))` lies in
`(FiniteField.mooreMatrix F E (n - 1) a).checkedBy`, then
`FiniteField.mooreMatrix F E (n - k) b * (FiniteField.mooreMatrix F E k a)ᵀ = 0`. -/
theorem mooreMatrix_mul_transpose_mooreMatrix_eq_zero {n k : ℕ} {a b : Fin n → E}
    (hkn : k < n)
    (hb_chk : (fun j ↦ ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)) (b j)) ∈
      (FiniteField.mooreMatrix F E (n - 1) a).checkedBy) :
    FiniteField.mooreMatrix F E (n - k) b * (FiniteField.mooreMatrix F E k a)ᵀ = 0 := by
  ext s r
  let d := n - k - 1 - (s : ℕ)
  let φd : E →ₐ[F] E := (FiniteField.frobeniusAlgHom F E) ^ d
  rw [Matrix.zero_apply]
  apply (RingHom.injective φd.toRingHom)
  rw [map_zero, Matrix.mul_apply, map_sum]
  have hsd : (s : ℕ) + d = n - k - 1 := by omega
  have hrd : (r : ℕ) + d < n - 1 := by omega
  have hchk := congrFun (Matrix.mem_checkedBy_iff.mp hb_chk) ⟨(r : ℕ) + d, hrd⟩
  simp only [Matrix.mulVec, dotProduct, FiniteField.mooreMatrix_apply, Pi.zero_apply] at hchk
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hchk
  rw [Matrix.transpose_apply, FiniteField.mooreMatrix_apply, FiniteField.mooreMatrix_apply]
  have hmul_hom : ∀ x y : E, φd.toRingHom (x * y) = φd x * φd y := fun x y ↦ map_mul φd x y
  rw [hmul_hom]
  have hpow : ∀ (x : E) (m : ℕ),
      φd (x ^ Fintype.card F ^ m) = x ^ Fintype.card F ^ (m + d) := fun x m ↦ by
    dsimp only [φd]
    rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card, ← pow_mul,
      ← pow_add, add_comm]
  have hfb : b j ^ Fintype.card F ^ (n - k - 1) =
      ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)) (b j) := by
    rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
  rw [hpow (b j) (s : ℕ), hpow (a j) (r : ℕ), hsd, hfb, mul_comm]

/-- If `(gabidulinCode F a k).euclideanDual = gabidulinCode F b m`, then
`FiniteField.mooreMatrix F E m b` is a parity-check matrix of `gabidulinCode F a k`. -/
theorem isParityCheckMatrix_mooreMatrix_of_euclideanDual_eq {n k m : ℕ} {a b : Fin n → E}
    (hdual : (gabidulinCode F a k).euclideanDual = gabidulinCode F b m) :
    TauCeti.LinearCode.IsParityCheckMatrix (gabidulinCode F a k)
      (FiniteField.mooreMatrix F E m b) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual, hdual]
  exact isGeneratorMatrix_mooreMatrix F m b

/-- Explicit characterization of the Euclidean dual of `gabidulinCode F a k` (`k < n`,
`rankWeight F E a = n`) from any nonzero vector `b : Fin n → E` whose `(n - k - 1)`-st Frobenius
power lies in `(FiniteField.mooreMatrix F E (n - 1) a).checkedBy`. -/
theorem euclideanDual_gabidulinCode_eq_of_frobenius_mem_checkedBy [Finite E] {n k : ℕ}
    {a b : Fin n → E} (hkn : k < n) (ha : rankWeight F E a = n) (hb_ne : b ≠ 0)
    (hb_chk : (fun j ↦ ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)) (b j)) ∈
      (FiniteField.mooreMatrix F E (n - 1) a).checkedBy) :
    rankWeight F E b = n ∧
      (gabidulinCode F a k).euclideanDual = gabidulinCode F b (n - k) ∧
      TauCeti.LinearCode.IsParityCheckMatrix (gabidulinCode F a k)
        (FiniteField.mooreMatrix F E (n - k) b) := by
  let h : Fin n → E := fun j ↦ ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)) (b j)
  have hh_ne : h ≠ 0 := by
    intro h0
    apply hb_ne
    ext j
    exact (RingHom.injective ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)).toRingHom)
      ((congrFun h0 j).trans (map_zero _).symm)
  have hb_wt : rankWeight F E b = n := by
    rw [← frobeniusAlgHom_pow_rankWeight_eq F (n - k - 1) b]
    exact rankWeight_eq_card_of_mem_checkedBy_mooreMatrix F ha hh_ne hb_chk
  have hmul : FiniteField.mooreMatrix F E (n - k) b * (FiniteField.mooreMatrix F E k a)ᵀ = 0 :=
    mooreMatrix_mul_transpose_mooreMatrix_eq_zero F hkn hb_chk
  have hle : gabidulinCode F b (n - k) ≤ (gabidulinCode F a k).euclideanDual := by
    rw [← generatedBy_mooreMatrix F (n - k) b, ← generatedBy_mooreMatrix F k a,
      ← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.generatedBy_le_checkedBy_iff]
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hmul
  have hdim_dual : Module.finrank E (gabidulinCode F a k).euclideanDual = n - k := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual (gabidulinCode F a k)
    have hdim_a := finrank_gabidulinCode_of_rankWeight F (ι := Fin n)
      (by simpa [Fintype.card_fin] using ha) (by simpa [Fintype.card_fin] using hkn.le)
    rw [Fintype.card_fin] at hsum
    omega
  have hdim_b : Module.finrank E (gabidulinCode F b (n - k)) = n - k :=
    finrank_gabidulinCode_of_rankWeight F (ι := Fin n)
      (by simpa [Fintype.card_fin] using hb_wt) (by simp)
  have hdual : (gabidulinCode F a k).euclideanDual = gabidulinCode F b (n - k) :=
    (Submodule.eq_of_le_of_finrank_eq hle (hdim_b.trans hdim_dual.symm)).symm
  exact ⟨hb_wt, hdual, isParityCheckMatrix_mooreMatrix_of_euclideanDual_eq F hdual⟩

/-- **Euclidean dual of a Gabidulin code (`Fin n`)**: for `1 ≤ k < n` and `a : Fin n → E` with
`rankWeight F E a = n`, there exists `b : Fin n → E` with `rankWeight F E b = n` such that
`(gabidulinCode F a k).euclideanDual = gabidulinCode F b (n - k)`. -/
theorem exists_euclideanDual_gabidulinCode_eq_fin [Finite E] {n k : ℕ} {a : Fin n → E}
    (hk1 : 1 ≤ k) (hkn : k < n) (ha : rankWeight F E a = n) :
    ∃ b : Fin n → E,
      rankWeight F E b = n ∧
        (gabidulinCode F a k).euclideanDual = gabidulinCode F b (n - k) := by
  have hn : 1 ≤ n := hk1.trans hkn.le
  obtain ⟨h, hh_chk, hh_ne, _⟩ := exists_mem_checkedBy_mooreMatrix_sub_one F hn ha
  have hsurj : Function.Surjective ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)) :=
    Finite.surjective_of_injective
      (RingHom.injective ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)).toRingHom)
  choose b hb using fun j : Fin n ↦ hsurj (h j)
  have hb_ne : b ≠ 0 := by
    rintro rfl
    apply hh_ne
    ext j
    simpa using (hb j).symm
  have hb_chk : (fun j ↦ ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)) (b j)) ∈
      (FiniteField.mooreMatrix F E (n - 1) a).checkedBy := by
    have heq : (fun j ↦ ((FiniteField.frobeniusAlgHom F E) ^ (n - k - 1)) (b j)) = h :=
      funext hb
    rwa [heq]
  obtain ⟨hb_wt, hdual, _⟩ :=
    euclideanDual_gabidulinCode_eq_of_frobenius_mem_checkedBy F hkn ha hb_ne hb_chk
  exact ⟨b, hb_wt, hdual⟩

private theorem euclideanDual_map_funCongrLeft {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Submodule E (ι → E)) (e : κ ≃ ι) :
    (C.map (LinearEquiv.funCongrLeft E E e).toLinearMap).euclideanDual =
      C.euclideanDual.map (LinearEquiv.funCongrLeft E E e).toLinearMap := by
  ext y
  simp only [Submodule.mem_euclideanDual, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    LinearEquiv.funCongrLeft_apply]
  constructor
  · intro hy
    refine ⟨y ∘ e.symm, fun x hx ↦ ?_, by ext j; simp⟩
    have hx' := hy (x ∘ e) ⟨x, hx, rfl⟩
    have hsum : (x ∘ e) ⬝ᵥ y = x ⬝ᵥ (y ∘ e.symm) := by
      simp only [dotProduct, Function.comp_apply]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    exact hsum.symm.trans hx'
  · rintro ⟨w, hw, rfl⟩ _ ⟨x, hx, rfl⟩
    have hsum : (x ∘ e) ⬝ᵥ (w ∘ e) = x ⬝ᵥ w := by
      simp only [dotProduct, Function.comp_apply]
      exact Equiv.sum_comp e fun i ↦ x i * w i
    exact hsum.trans (hw x hx)

/-- **Euclidean dual of a Gabidulin code**: for `1 ≤ k < |ι|` and `a : ι → E` of full rank weight
`|ι|`, there exists `b : ι → E` of full rank weight `|ι|` such that
`(gabidulinCode F a k).euclideanDual = gabidulinCode F b (|ι| - k)`. -/
theorem exists_euclideanDual_gabidulinCode_eq [Finite E] {ι : Type*} [Fintype ι]
    {k : ℕ} {a : ι → E} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι)
    (ha : rankWeight F E a = Fintype.card ι) :
    ∃ b : ι → E,
      rankWeight F E b = Fintype.card ι ∧
        (gabidulinCode F a k).euclideanDual = gabidulinCode F b (Fintype.card ι - k) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ae : Fin (Fintype.card ι) → E := a ∘ e
  have hae : rankWeight F E ae = Fintype.card ι := (rankWeight_comp_equiv F a e).trans ha
  obtain ⟨be, hbe_wt, hdual⟩ := exists_euclideanDual_gabidulinCode_eq_fin F hk1 hkn hae
  let b : ι → E := be ∘ e.symm
  have hb_wt : rankWeight F E b = Fintype.card ι := (rankWeight_comp_equiv F be e.symm).trans hbe_wt
  let φ := LinearEquiv.funCongrLeft E E e
  have hmap : ((gabidulinCode F a k).euclideanDual).map φ.toLinearMap =
      (gabidulinCode F b (Fintype.card ι - k)).map φ.toLinearMap := by
    rw [← euclideanDual_map_funCongrLeft, ← gabidulinCode_comp_equiv F a e k, hdual,
      ← gabidulinCode_comp_equiv F b e (Fintype.card ι - k)]
    have hbe_eq : b ∘ e = be := by ext j; simp [b]
    rw [hbe_eq]
  exact ⟨b, hb_wt, Submodule.map_injective_of_injective φ.injective hmap⟩

/-- The Euclidean dual of an `[n, k]` Gabidulin code (`k < n`) is an `[n, n - k]` Gabidulin
code. -/
theorem IsGabidulinCode.euclideanDual [Finite E] {ι : Type*} [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} (hC : IsGabidulinCode F k C) (hkn : k < Fintype.card ι) :
    IsGabidulinCode F (Fintype.card ι - k) C.euclideanDual := by
  rw [isGabidulinCode_iff] at hC ⊢
  rcases hC with ⟨hk1, _, a, ha, rfl⟩
  obtain ⟨b, hb_wt, hdual⟩ := exists_euclideanDual_gabidulinCode_eq F hk1 hkn ha
  exact ⟨by omega, Nat.sub_le _ _, b, hb_wt, hdual⟩

/-- Every `[n, k]` Gabidulin code `C ≤ E^n` (`k < n`) admits a Moore parity-check matrix
`FiniteField.mooreMatrix F E (n - k) b` with `rankWeight F E b = n` generating
`C.euclideanDual`. -/
theorem IsGabidulinCode.exists_mooreMatrix_isParityCheckMatrix [Finite E] {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} (hC : IsGabidulinCode F k C) (hkn : k < n) :
    ∃ b : Fin n → E,
      rankWeight F E b = n ∧
        C.IsParityCheckMatrix (FiniteField.mooreMatrix F E (n - k) b) ∧
        C.euclideanDual = gabidulinCode F b (n - k) := by
  rw [isGabidulinCode_iff] at hC
  rcases hC with ⟨hk1, _, a, ha, rfl⟩
  rw [Fintype.card_fin] at ha
  obtain ⟨b, hb_wt, hdual⟩ := exists_euclideanDual_gabidulinCode_eq_fin F hk1 hkn ha
  exact ⟨b, hb_wt, isParityCheckMatrix_mooreMatrix_of_euclideanDual_eq F hdual, hdual⟩

/-- The Euclidean dual of `gabidulinCode F a k` (`1 ≤ k < |ι|`, `rankWeight F E a = |ι|`) has
minimum rank distance `k + 1`. -/
theorem rankMinDist_euclideanDual_gabidulinCode [Finite E] {ι : Type*} [Fintype ι]
    {k : ℕ} {a : ι → E} (hk1 : 1 ≤ k) (hkn : k < Fintype.card ι)
    (ha : rankWeight F E a = Fintype.card ι) :
    rankMinDist F E (gabidulinCode F a k).euclideanDual = k + 1 := by
  obtain ⟨b, hb_wt, hdual⟩ := exists_euclideanDual_gabidulinCode_eq F hk1 hkn ha
  rw [hdual, rankMinDist_gabidulinCode_of_rankWeight F (by omega) (Nat.sub_le _ _) hb_wt]
  omega

/-- The Euclidean dual of an `[n, k]` Gabidulin code (`k < n`) has minimum rank distance `k + 1`.
-/
theorem IsGabidulinCode.rankMinDist_euclideanDual_eq [Finite E] {ι : Type*} [Fintype ι]
    {k : ℕ} {C : TauCeti.LinearCode E ι} (hC : IsGabidulinCode F k C) (hkn : k < Fintype.card ι) :
    rankMinDist F E C.euclideanDual = k + 1 := by
  rw [isGabidulinCode_iff] at hC
  rcases hC with ⟨hk1, _, a, ha, rfl⟩
  exact rankMinDist_euclideanDual_gabidulinCode F hk1 hkn ha

end MooreKernelAndEuclideanDual

/-! ### 5. Non-Vacuity Witness -/

section Witness

/-- Concrete witness of a `[3, 1]` Gabidulin code over a cubic extension `E / ZMod 2` whose
Euclidean dual is a `[3, 2]` Gabidulin code with Moore parity-check matrix and minimum rank
distance `2`. -/
theorem exists_gabidulinCode_euclideanDual_witness_zmod_two :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (a b : Fin 3 → E) (C : TauCeti.LinearCode E (Fin 3)),
      Module.finrank (ZMod 2) E = 3 ∧
      rankWeight (ZMod 2) E a = 3 ∧
      C = gabidulinCode (ZMod 2) a 1 ∧
      IsGabidulinCode (ZMod 2) 1 C ∧
      rankMinDist (ZMod 2) E C = 3 ∧
      rankWeight (ZMod 2) E b = 3 ∧
      IsGabidulinCode (ZMod 2) 2 C.euclideanDual ∧
      C.IsParityCheckMatrix (FiniteField.mooreMatrix (ZMod 2) E 2 b) ∧
      C.euclideanDual = gabidulinCode (ZMod 2) b 2 ∧
      rankMinDist (ZMod 2) E C.euclideanDual = 2 := by
  classical
  obtain ⟨E, hField, hFin, hAlg, hfin⟩ :=
    FiniteField.exists_finiteField_extension (ZMod 2) (n := 3) (by omega)
  let _ : Field E := hField
  let _ : Fintype E := hFin
  let _ : Algebra (ZMod 2) E := hAlg
  obtain ⟨α, hα⟩ := FiniteField.exists_isNormalElement (ZMod 2) E
  have hli0 : LinearIndependent (ZMod 2)
      (FiniteField.frobeniusOrbitTuple (ZMod 2) E (Module.finrank (ZMod 2) E) α) := by
    rwa [← FiniteField.isNormalElement_def]
  let a : Fin 3 → E :=
    FiniteField.frobeniusOrbitTuple (ZMod 2) E (Module.finrank (ZMod 2) E) α ∘ finCongr hfin.symm
  have ha_li : LinearIndependent (ZMod 2) a := hli0.comp _ (finCongr hfin.symm).injective
  have ha_wt : rankWeight (ZMod 2) E a = 3 := by
    simpa [Fintype.card_fin] using (rankWeight_eq_card_iff_linearIndependent (ZMod 2) a).mpr ha_li
  let C : TauCeti.LinearCode E (Fin 3) := gabidulinCode (ZMod 2) a 1
  have hC : IsGabidulinCode (ZMod 2) 1 C :=
    (isGabidulinCode_iff (ZMod 2)).mpr
      ⟨le_rfl, by simp [Fintype.card_fin], a, by simpa [Fintype.card_fin] using ha_wt, rfl⟩
  obtain ⟨b, hb_wt, hpc, hdual_eq⟩ :=
    hC.exists_mooreMatrix_isParityCheckMatrix (ZMod 2) (by omega)
  refine ⟨E, hField, hFin, hAlg, a, b, C, hfin, ha_wt, rfl, hC, hC.rankMinDist_eq (ZMod 2),
    hb_wt, ?_, hpc, hdual_eq, hC.rankMinDist_euclideanDual_eq (ZMod 2) (by simp [Fintype.card_fin])⟩
  simpa [Fintype.card_fin] using hC.euclideanDual (ZMod 2) (by simp [Fintype.card_fin])

end Witness

end RankMetric

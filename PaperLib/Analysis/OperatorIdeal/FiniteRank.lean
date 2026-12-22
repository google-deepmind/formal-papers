module

public import PaperLib.RingTheory.SimpleRing.JordanPrime
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Rank Operator Ideals, Biorthogonal Separation, Idempotent Span, and Primality

This module develops the structural theory of the two-sided ideal of bounded finite-rank
endomorphisms on topological vector spaces and applies it to operator subalgebras, complementing
`PaperLib.Analysis.OperatorIdeal.Calkin` without creating an import dependency on Calkin
quotients.

1. **Finite-rank two-sided ideal**: `ContinuousLinearMap.finiteRankTwoSidedIdeal` packages the
   bounded finite-rank continuous endomorphisms on a topological vector space `E` over a field `𝕜`
   as a `TwoSidedIdeal (E →L[𝕜] E)` built directly on Mathlib's `LinearMap.HasFiniteRange`. Over
   locally compact nontrivially normed fields, every element is compact via
   `TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank`; under `SeparatingDual 𝕜 E` and
   `Nontrivial E`, rank-one operators `f.smulRight v` witness non-triviality; and the ideal equals
   `⊤` if and only if `FiniteDimensional 𝕜 E`.
2. **Rank-one sum decomposition and idempotent generation**: over a complete nontrivially normed
   field `𝕜`, every continuous linear map `T : E →L[𝕜] F` with finite-dimensional range into a
   Hausdorff target admits a finite rank-one expansion `T = ∑ i : Fin k, (f i).smulRight (v i)`
   with both `(v i)` and `(f i)` linearly independent. Every rank-one operator `f.smulRight v`, and
   hence every element of `finiteRankTwoSidedIdeal 𝕜 E`, lies in the `𝕜`-linear span of finite-rank
   idempotents in `E →L[𝕜] E`.
3. **Quotient linear independence and biorthogonal separation**: for any finite-dimensional
   subspace `U ≤ E` and infinite-dimensional subspace `K ≤ E`, one can inductively extract vectors
   `w : Fin k → E` in `K` whose images in `E ⧸ U` are linearly independent; under
   `SeparatingDual 𝕜 E`, any such family admits functionals `g : Fin k → StrongDual 𝕜 E`
   biorthogonal to `w` and vanishing on `U`.
4. **Primality, centrality, and preserver rigidity of operator subalgebras**: under
   `SeparatingDual 𝕜 E`, any unital subalgebra `S : Subalgebra 𝕜 (E →L[𝕜] E)` containing
   `finiteRankTwoSidedIdeal 𝕜 E` (and in particular `E →L[𝕜] E` itself when `[Nontrivial E]`) is a
   prime ring (`IsPrimeRing S`) and a central `𝕜`-algebra (`Algebra.IsCentral 𝕜 S`). Combining
   idempotent generation with `PaperLib.RingTheory.SimpleRing.JordanPrime` specializes the
   Herstein–Smiley and Brešar rigidity theorems to such operator subalgebras.
5. **Witnesses (under standard Lean axioms) on `ℓ²(ℕ, ℂ)`**:
   `lp.not_finiteDimensional_l2_nat_complex` proves infinite
   dimensionality of `lp (fun _ : ℕ ↦ ℂ) 2`, and witnesses establish primality, centrality,
   idempotent generation of the nonzero proper finite-rank ideal, a proper unital prime central
   subalgebra `ℂ·1 + finiteRankTwoSidedIdeal` strictly below `⊤`, biorthogonal functional
   extraction, and sharpness of `Nontrivial E` and infinite dimensionality.

## Main declarations

* `ContinuousLinearMap.finiteRankTwoSidedIdeal`,
  `ContinuousLinearMap.finiteRankTwoSidedIdeal_def`,
  `ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff`,
  `ContinuousLinearMap.coe_finiteRankTwoSidedIdeal`,
  `ContinuousLinearMap.one_mem_finiteRankTwoSidedIdeal_iff`,
  `ContinuousLinearMap.finiteRankTwoSidedIdeal_eq_top_iff`,
  `ContinuousLinearMap.hasFiniteRange_smulRight`,
  `ContinuousLinearMap.smulRight_mem_finiteRankTwoSidedIdeal`,
  `ContinuousLinearMap.isIdempotentElem_smulRight_of_apply_eq_one`,
  `ContinuousLinearMap.isIdempotentElem_smulRight_iff`,
  `ContinuousLinearMap.isCompactOperator_of_hasFiniteRange`,
  `ContinuousLinearMap.isCompactOperator_of_mem_finiteRankTwoSidedIdeal`,
  `ContinuousLinearMap.finiteRankTwoSidedIdeal_ne_bot`.
* `ContinuousLinearMap.exists_eq_sum_smulRight_of_hasFiniteRange`,
  `ContinuousLinearMap.mem_span_isIdempotentElem_finiteRank_smulRight`,
  `ContinuousLinearMap.mem_span_isIdempotentElem_smulRight`,
  `ContinuousLinearMap.mem_span_isIdempotentElem_of_hasFiniteRange`,
  `ContinuousLinearMap.finiteRankTwoSidedIdeal_subset_span_isIdempotentElem_finiteRank`,
  `ContinuousLinearMap.finiteRankTwoSidedIdeal_subset_span_isIdempotentElem`.
* `Submodule.exists_linearIndependent_mkQ_of_not_finiteDimensional`,
  `SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero`.
* `ContinuousLinearMap.isPrimeRing`, `ContinuousLinearMap.instIsPrimeRing`,
  `Subalgebra.isPrimeRing_of_finiteRankTwoSidedIdeal_le`,
  `Subalgebra.isCentral_of_finiteRankTwoSidedIdeal_le`,
  `Subalgebra.exists_twoSidedIdeal_idempotent_of_finiteRank_le`,
  `Subalgebra.algEquiv_or_mulOpposite_of_bijective_isJordanRingHom`,
  `Subalgebra.exists_smul_algEquiv_of_isZeroProductPreserving`.
* `lp.not_finiteDimensional_l2_nat_complex`,
  `ContinuousLinearMap.l2NatComplex_finiteRank_witness`,
  `ContinuousLinearMap.l2NatComplex_properSubalgebra_witness`,
  `ContinuousLinearMap.l2NatComplex_biorthogonal_witness`,
  `ContinuousLinearMap.not_isPrimeRing_punit_witness`,
  `ContinuousLinearMap.finiteRankTwoSidedIdeal_fin_one_eq_top`.

## References

* Hayden Julius, *Fixed product preserving mappings on Banach algebras*, arXiv:2201.12912 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped lp ENNReal

namespace ContinuousLinearMap

/-! ### 1. Two-sided ideal of finite-rank continuous endomorphisms -/

section FiniteRankIdeal

variable (𝕜 E : Type*) [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The two-sided ideal of bounded finite-rank continuous linear endomorphisms in `E →L[𝕜] E`. -/
def finiteRankTwoSidedIdeal : TwoSidedIdeal (E →L[𝕜] E) :=
  TwoSidedIdeal.mk'
    {T : E →L[𝕜] E | (T : E →ₗ[𝕜] E).HasFiniteRange}
    (by simp [toLinearMap_zero])
    (fun h₁ h₂ ↦ by simpa [toLinearMap_add] using h₁.add h₂)
    (fun h ↦ by simpa [toLinearMap_neg] using h.neg)
    (fun hT ↦ by simpa [mul_def, toLinearMap_comp] using hT.comp_left _)
    (fun hT ↦ by simpa [mul_def, toLinearMap_comp] using hT.comp_right _)

/-- Definitional unfolding of `ContinuousLinearMap.finiteRankTwoSidedIdeal`. -/
theorem finiteRankTwoSidedIdeal_def :
    finiteRankTwoSidedIdeal 𝕜 E =
      TwoSidedIdeal.mk'
        {T : E →L[𝕜] E | (T : E →ₗ[𝕜] E).HasFiniteRange}
        (by simp [toLinearMap_zero])
        (fun h₁ h₂ ↦ by simpa [toLinearMap_add] using h₁.add h₂)
        (fun h ↦ by simpa [toLinearMap_neg] using h.neg)
        (fun hT ↦ by simpa [mul_def, toLinearMap_comp] using hT.comp_left _)
        (fun hT ↦ by simpa [mul_def, toLinearMap_comp] using hT.comp_right _) :=
  rfl

variable {𝕜 E}

/-- Membership in `ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E` characterizes finite-rank
continuous endomorphisms. -/
@[simp, grind =]
theorem mem_finiteRankTwoSidedIdeal_iff {T : E →L[𝕜] E} :
    T ∈ finiteRankTwoSidedIdeal 𝕜 E ↔ (T : E →ₗ[𝕜] E).HasFiniteRange :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ T

/-- Carrier set of `ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E`. -/
theorem coe_finiteRankTwoSidedIdeal :
    (finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) =
      {T : E →L[𝕜] E | (T : E →ₗ[𝕜] E).HasFiniteRange} := by
  ext T
  exact mem_finiteRankTwoSidedIdeal_iff

/-- The identity operator lies in `finiteRankTwoSidedIdeal 𝕜 E` iff `E` is finite-dimensional. -/
theorem one_mem_finiteRankTwoSidedIdeal_iff :
    (1 : E →L[𝕜] E) ∈ finiteRankTwoSidedIdeal 𝕜 E ↔ FiniteDimensional 𝕜 E := by
  rw [mem_finiteRankTwoSidedIdeal_iff, toLinearMap_one, LinearMap.hasFiniteRange_iff_range]
  change (LinearMap.range (LinearMap.id : E →ₗ[𝕜] E)).FG ↔ FiniteDimensional 𝕜 E
  rw [LinearMap.range_eq_top.mpr Function.surjective_id, ← Module.finite_def]

/-- `finiteRankTwoSidedIdeal 𝕜 E` equals `⊤` if and only if `E` is finite-dimensional. -/
theorem finiteRankTwoSidedIdeal_eq_top_iff :
    finiteRankTwoSidedIdeal 𝕜 E = ⊤ ↔ FiniteDimensional 𝕜 E := by
  rw [← (finiteRankTwoSidedIdeal 𝕜 E).one_mem_iff, one_mem_finiteRankTwoSidedIdeal_iff]

end FiniteRankIdeal

section RankOneProperties

variable {𝕜 E F : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [ContinuousSMul 𝕜 F]

/-- Every continuous rank-one map `f.smulRight v` has finite-dimensional range. -/
theorem hasFiniteRange_smulRight (f : StrongDual 𝕜 E) (v : F) :
    ((f.smulRight v : E →L[𝕜] F) : E →ₗ[𝕜] F).HasFiniteRange := by
  have hle : LinearMap.range ((f.smulRight v : E →L[𝕜] F) : E →ₗ[𝕜] F) ≤ Submodule.span 𝕜 {v} := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem _ (f x) (Submodule.subset_span rfl)
  have hfin_span : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({v} : Set F)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_singleton v)
  have : FiniteDimensional 𝕜 (LinearMap.range ((f.smulRight v : E →L[𝕜] F) : E →ₗ[𝕜] F)) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

end RankOneProperties

section RankOneEndo

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E]

/-- A rank-one operator `f.smulRight v` with `f v = 1` is idempotent. -/
theorem isIdempotentElem_smulRight_of_apply_eq_one {f : StrongDual 𝕜 E} {v : E}
    (hfv : f v = 1) : IsIdempotentElem (f.smulRight v) := by
  change f.smulRight v * f.smulRight v = f.smulRight v
  rw [mul_def, smulRight_comp_smulRight, hfv, one_smul]

/-- A nonzero rank-one operator `f.smulRight v` is idempotent if and only if `f v = 1`. -/
theorem isIdempotentElem_smulRight_iff {f : StrongDual 𝕜 E} {v : E}
    (h : f.smulRight v ≠ 0) : IsIdempotentElem (f.smulRight v) ↔ f v = 1 := by
  refine ⟨fun hidem ↦ ?_, isIdempotentElem_smulRight_of_apply_eq_one⟩
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp h
  have hv : v ≠ 0 := by
    intro hv0
    exact hx (by simp [hv0])
  have hfx : f x ≠ 0 := by
    intro hfx0
    exact hx (by simp [hfx0])
  have heval := congrArg (fun T : E →L[𝕜] E ↦ T x) hidem.eq
  change (f.smulRight v) ((f.smulRight v) x) = (f.smulRight v) x at heval
  simp only [smulRight_apply, map_smul, smul_smul] at heval
  have hmul : f x * f v = f x := smul_left_injective 𝕜 hv heval
  exact mul_left_cancel₀ hfx (by simpa [mul_one] using hmul)

/-- Every rank-one operator `f.smulRight v` lies in `finiteRankTwoSidedIdeal 𝕜 E`. -/
theorem smulRight_mem_finiteRankTwoSidedIdeal [IsTopologicalAddGroup E]
    (f : StrongDual 𝕜 E) (v : E) :
    f.smulRight v ∈ finiteRankTwoSidedIdeal 𝕜 E :=
  mem_finiteRankTwoSidedIdeal_iff.mpr (hasFiniteRange_smulRight f v)

end RankOneEndo

section CompactBridge

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F]

/-- Over a locally compact nontrivially normed field, every continuous linear map of finite rank
is a compact operator. -/
theorem isCompactOperator_of_hasFiniteRange {T : E →L[𝕜] F}
    (hT : (T : E →ₗ[𝕜] F).HasFiniteRange) : IsCompactOperator T :=
  LinearMap.HasFiniteRange.isCompactOperator hT

/-- Over a locally compact nontrivially normed field, every operator in
`finiteRankTwoSidedIdeal 𝕜 E` is compact. -/
theorem isCompactOperator_of_mem_finiteRankTwoSidedIdeal {T : F →L[𝕜] F}
    (hT : T ∈ finiteRankTwoSidedIdeal 𝕜 F) : IsCompactOperator T :=
  isCompactOperator_of_hasFiniteRange (mem_finiteRankTwoSidedIdeal_iff.mp hT)

end CompactBridge

section NonTrivialIdeal

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [SeparatingDual 𝕜 E] [Nontrivial E]

/-- On a nontrivial topological vector space with separating dual, `finiteRankTwoSidedIdeal 𝕜 E`
is nonzero. -/
theorem finiteRankTwoSidedIdeal_ne_bot : finiteRankTwoSidedIdeal 𝕜 E ≠ ⊥ := by
  intro hbot
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hv
  have hmem : f.smulRight v ∈ finiteRankTwoSidedIdeal 𝕜 E :=
    smulRight_mem_finiteRankTwoSidedIdeal f v
  rw [hbot, TwoSidedIdeal.mem_bot] at hmem
  have heval := congrArg (fun T : E →L[𝕜] E ↦ T v) hmem
  simp only [smulRight_apply, hf, one_smul, zero_apply] at heval
  exact hv heval

end NonTrivialIdeal

/-! ### 2. Rank-one sum decomposition and idempotent generation -/

section RankOneDecomposition

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul 𝕜 F] [T2Space F]

/-- Over a complete nontrivially normed field, every continuous linear map `T : E →L[𝕜] F` of
finite rank into a Hausdorff space `F` expands as a finite sum `∑ i, (f i).smulRight (v i)` with
linearly independent `(v i)` and `(f i)`. -/
theorem exists_eq_sum_smulRight_of_hasFiniteRange {T : E →L[𝕜] F}
    (hT : (T : E →ₗ[𝕜] F).HasFiniteRange) :
    ∃ (k : ℕ) (v : Fin k → F) (f : Fin k → StrongDual 𝕜 E),
      LinearIndependent 𝕜 v ∧ LinearIndependent 𝕜 f ∧
      T = ∑ i : Fin k, (f i).smulRight (v i) := by
  let R : Submodule 𝕜 F := LinearMap.range (T : E →ₗ[𝕜] F)
  have hR_fin : FiniteDimensional 𝕜 R := .of_fg hT
  let k : ℕ := Module.finrank 𝕜 R
  let b : Module.Basis (Fin k) 𝕜 R := Module.finBasis 𝕜 R
  let v : Fin k → F := fun i ↦ (b i : F)
  have hv_ind : LinearIndependent 𝕜 v :=
    b.linearIndependent.map' R.subtype (LinearMap.ker_eq_bot.mpr R.injective_subtype)
  let T_rng : E →L[𝕜] R := T.codRestrict R fun x ↦ ⟨x, rfl⟩
  let f : Fin k → StrongDual 𝕜 E := fun i ↦
    (LinearMap.toContinuousLinearMap (b.coord i)).comp T_rng
  have hpre : ∀ j : Fin k, ∃ x : E, T x = v j := fun j ↦ (b j).property
  choose x_vec hx_vec using hpre
  have hbiorth : ∀ i j : Fin k, f i (x_vec j) = if i = j then 1 else 0 := by
    intro i j
    have hmem : T (x_vec j) = (b j : F) := hx_vec j
    have hsub : T_rng (x_vec j) = b j := Subtype.ext hmem
    simp only [f, comp_apply, LinearMap.coe_toContinuousLinearMap', hsub,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  have hf_ind : LinearIndependent 𝕜 f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have heval := congrArg (fun φ : StrongDual 𝕜 E ↦ φ (x_vec i)) hc
    simp only [sum_apply, smul_apply, smul_eq_mul, hbiorth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_apply] at heval
    exact heval
  have hsum : T = ∑ i : Fin k, (f i).smulRight (v i) := by
    ext x
    have hrepr := congrArg Subtype.val (b.sum_repr (T_rng x))
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, sum_apply, smulRight_apply,
      f, comp_apply, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
      at hrepr ⊢
    exact hrepr.symm
  exact ⟨k, v, f, hv_ind, hf_ind, hsum⟩

end RankOneDecomposition

section IdempotentSpanRankOne

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

/-- Every rank-one operator `f.smulRight v` lies in the `𝕜`-linear span of finite-rank idempotents
in `E →L[𝕜] E`. -/
theorem mem_span_isIdempotentElem_finiteRank_smulRight (f : StrongDual 𝕜 E) (v : E) :
    f.smulRight v ∈ Submodule.span 𝕜
      {P : E →L[𝕜] E | IsIdempotentElem P ∧ (P : E →ₗ[𝕜] E).HasFiniteRange} := by
  by_cases hf : f = 0
  · rw [hf, zero_smulRight]
    exact Submodule.zero_mem _
  · by_cases hfv : f v = 0
    · obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hf
      let y : E := (f x₀)⁻¹ • x₀
      have hfy : f y = 1 := by
        simp [y, map_smul, inv_mul_cancel₀ hx₀]
      have hfyv : f (y + v) = 1 := by
        simp [map_add, hfy, hfv]
      let P₁ : E →L[𝕜] E := f.smulRight y
      let P₂ : E →L[𝕜] E := f.smulRight (y + v)
      have hP₁ : P₁ ∈ Submodule.span 𝕜
          {P : E →L[𝕜] E | IsIdempotentElem P ∧ (P : E →ₗ[𝕜] E).HasFiniteRange} :=
        Submodule.subset_span
          ⟨isIdempotentElem_smulRight_of_apply_eq_one hfy, hasFiniteRange_smulRight f y⟩
      have hP₂ : P₂ ∈ Submodule.span 𝕜
          {P : E →L[𝕜] E | IsIdempotentElem P ∧ (P : E →ₗ[𝕜] E).HasFiniteRange} :=
        Submodule.subset_span
          ⟨isIdempotentElem_smulRight_of_apply_eq_one hfyv, hasFiniteRange_smulRight f (y + v)⟩
      have hsub : f.smulRight v = P₂ - P₁ := by
        ext x
        simp [P₁, P₂, smul_add]
      rw [hsub]
      exact Submodule.sub_mem _ hP₂ hP₁
    · let g : StrongDual 𝕜 E := (f v)⁻¹ • f
      have hgv : g v = 1 := by
        simp [g, inv_mul_cancel₀ hfv]
      let P : E →L[𝕜] E := g.smulRight v
      have hP : P ∈ Submodule.span 𝕜
          {P : E →L[𝕜] E | IsIdempotentElem P ∧ (P : E →ₗ[𝕜] E).HasFiniteRange} :=
        Submodule.subset_span
          ⟨isIdempotentElem_smulRight_of_apply_eq_one hgv, hasFiniteRange_smulRight g v⟩
      have hsmul : f.smulRight v = f v • P := by
        ext x
        simp only [P, g, smul_apply, smulRight_apply, smul_eq_mul, smul_smul]
        rw [← mul_assoc, mul_inv_cancel₀ hfv, one_mul]
      rw [hsmul]
      exact Submodule.smul_mem _ (f v) hP

/-- Every rank-one operator `f.smulRight v` lies in the `𝕜`-linear span of idempotents in
`E →L[𝕜] E`. -/
theorem mem_span_isIdempotentElem_smulRight (f : StrongDual 𝕜 E) (v : E) :
    f.smulRight v ∈ Submodule.span 𝕜 {P : E →L[𝕜] E | IsIdempotentElem P} :=
  Submodule.span_mono (fun _ h ↦ And.left h)
    (mem_span_isIdempotentElem_finiteRank_smulRight f v)

end IdempotentSpanRankOne

section IdempotentSpanFiniteRank

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E]

/-- Every bounded finite-rank operator on a Hausdorff topological vector space over a complete
nontrivially normed field lies in the `𝕜`-linear span of finite-rank idempotents. -/
theorem finiteRankTwoSidedIdeal_subset_span_isIdempotentElem_finiteRank :
    (finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      Submodule.span 𝕜
        {P : E →L[𝕜] E | IsIdempotentElem P ∧ (P : E →ₗ[𝕜] E).HasFiniteRange} := by
  intro T hT
  obtain ⟨k, v, f, -, -, hsum⟩ :=
    exists_eq_sum_smulRight_of_hasFiniteRange (mem_finiteRankTwoSidedIdeal_iff.mp hT)
  rw [SetLike.mem_coe, hsum]
  exact Submodule.sum_mem _ fun i _ ↦ mem_span_isIdempotentElem_finiteRank_smulRight (f i) (v i)

/-- Every bounded finite-rank endomorphism `T : E →L[𝕜] E` lies in the `𝕜`-linear span of
idempotents in `E →L[𝕜] E`. -/
theorem mem_span_isIdempotentElem_of_hasFiniteRange {T : E →L[𝕜] E}
    (hT : (T : E →ₗ[𝕜] E).HasFiniteRange) :
    T ∈ Submodule.span 𝕜 {P : E →L[𝕜] E | IsIdempotentElem P} :=
  Submodule.span_mono (fun _ h ↦ And.left h)
    (finiteRankTwoSidedIdeal_subset_span_isIdempotentElem_finiteRank
      (mem_finiteRankTwoSidedIdeal_iff.mpr hT))

/-- The finite-rank ideal `finiteRankTwoSidedIdeal 𝕜 E` is contained in the `𝕜`-linear span of
idempotents in `E →L[𝕜] E`. -/
theorem finiteRankTwoSidedIdeal_subset_span_isIdempotentElem :
    (finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      Submodule.span 𝕜 {P : E →L[𝕜] E | IsIdempotentElem P} := fun _ hT ↦
  mem_span_isIdempotentElem_of_hasFiniteRange (mem_finiteRankTwoSidedIdeal_iff.mp hT)

end IdempotentSpanFiniteRank

end ContinuousLinearMap

/-! ### 3. Quotient linear independence and biorthogonal Hahn–Banach functionals -/

namespace Submodule

section QuotientLinearIndependent

variable {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Given a finite-dimensional subspace `U ≤ E` and an infinite-dimensional subspace `K ≤ E`,
for every `k : ℕ` there exists a `k`-tuple in `K` whose images in `E ⧸ U` are linearly
independent. -/
theorem exists_linearIndependent_mkQ_of_not_finiteDimensional {U : Submodule 𝕜 E}
    (K : Submodule 𝕜 E) [FiniteDimensional 𝕜 U] (hK : ¬ FiniteDimensional 𝕜 K) (k : ℕ) :
    ∃ w : Fin k → E, (∀ j : Fin k, w j ∈ K) ∧ LinearIndependent 𝕜 (U.mkQ ∘ w) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun j ↦ j.elim0, linearIndependent_empty_type⟩
  | succ k ih =>
    obtain ⟨w, hwK, hw_ind⟩ := ih
    let U' : Submodule 𝕜 E := U ⊔ Submodule.span 𝕜 (Set.range w)
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range w)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
    have : FiniteDimensional 𝕜 U' := Submodule.finiteDimensional_sup U _
    have hnot_le : ¬ K ≤ U' := fun hle ↦
      hK (Submodule.finiteDimensional_of_le hle)
    obtain ⟨v, hvK, hvU'⟩ : ∃ v ∈ K, v ∉ U' := by
      by_contra! h
      exact hnot_le h
    refine ⟨Fin.snoc w v,
      fun i ↦ Fin.lastCases (by simpa using hvK) (fun j ↦ by simpa using hwK j) i, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsplit := hc
    rw [Fin.sum_univ_castSucc] at hsplit
    simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last] at hsplit
    have hmemU : (∑ j : Fin k, c (Fin.castSucc j) • w j) + c (Fin.last k) • v ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U]
      change U.mkQ ((∑ j : Fin k, c (Fin.castSucc j) • w j) + c (Fin.last k) • v) = 0
      simpa only [map_add, map_sum, map_smul] using hsplit
    have hlast : c (Fin.last k) = 0 := by
      by_contra hne
      have hspan : ∑ j : Fin k, c (Fin.castSucc j) • w j ∈ Submodule.span 𝕜 (Set.range w) :=
        Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hv_eq : v = (c (Fin.last k))⁻¹ •
          (((∑ j : Fin k, c (Fin.castSucc j) • w j) + c (Fin.last k) • v) -
            ∑ j : Fin k, c (Fin.castSucc j) • w j) := by
        rw [add_sub_cancel_left, inv_smul_smul₀ hne]
      have hv_mem : v ∈ U' := by
        rw [hv_eq]
        exact U'.smul_mem _ (U'.sub_mem (Submodule.mem_sup_left hmemU)
          (Submodule.mem_sup_right hspan))
      exact hvU' hv_mem
    have hprev : ∑ j : Fin k, c (Fin.castSucc j) • U.mkQ (w j) = 0 := by
      simpa only [hlast, zero_smul, add_zero] using hsplit
    have hcast : ∀ j : Fin k, c (Fin.castSucc j) = 0 :=
      (Fintype.linearIndependent_iff.mp hw_ind) (fun j ↦ c (Fin.castSucc j)) hprev
    exact Fin.lastCases hlast hcast i

end QuotientLinearIndependent

end Submodule

namespace SeparatingDual

section Biorthogonal

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E]

/-- Given a finite-dimensional subspace `U ≤ E` and vectors `w : Fin k → E` whose cosets in
`E ⧸ U` are linearly independent, a separating dual provides continuous linear functionals
`g : Fin k → StrongDual 𝕜 E` biorthogonal to `w` and vanishing identically on `U`. -/
theorem exists_strongDual_biorthogonal_eqOn_zero (U : Submodule 𝕜 E) [FiniteDimensional 𝕜 U]
    {k : ℕ} (w : Fin k → E) (hw : LinearIndependent 𝕜 (U.mkQ ∘ w)) :
    ∃ g : Fin k → StrongDual 𝕜 E,
      (∀ i j, g i (w j) = if i = j then 1 else 0) ∧ (∀ i, ∀ u ∈ U, g i u = 0) := by
  let W : Submodule 𝕜 E := U ⊔ Submodule.span 𝕜 (Set.range w)
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range w)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range w)
  have : FiniteDimensional 𝕜 W := Submodule.finiteDimensional_sup U _
  let Q : Submodule 𝕜 (E ⧸ U) := Submodule.span 𝕜 (Set.range (U.mkQ ∘ w))
  have hmap_le : ∀ x ∈ W, U.mkQ x ∈ Q := by
    intro x hx
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hu0 : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hu
    rw [map_add, hu0, zero_add]
    have hspan_eq : Submodule.map U.mkQ (Submodule.span 𝕜 (Set.range w)) = Q := by
      rw [Submodule.map_span, ← Set.range_comp]
    exact hspan_eq ▸ Submodule.mem_map_of_mem hz
  let q : W →ₗ[𝕜] Q := (U.mkQ.comp W.subtype).codRestrict Q fun x ↦ hmap_le x.val x.property
  have hex_i : ∀ i : Fin k, ∃ g_i : StrongDual 𝕜 E,
      W.subtype.dualMap (g_i : E →ₗ[𝕜] 𝕜) =
        ((FunLike.evalLinearMap 𝕜 (Fin k →₀ 𝕜) i).comp hw.repr).comp q := fun i ↦
    (dualMap_surjective_iff (f := W.subtype)).mpr W.injective_subtype
      (((FunLike.evalLinearMap 𝕜 (Fin k →₀ 𝕜) i).comp hw.repr).comp q)
  choose g hg using hex_i
  refine ⟨g, fun i j ↦ ?_, fun i u hu ↦ ?_⟩
  · have hwj : w j ∈ W := Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
    have hgeval := LinearMap.congr_fun (hg i) ⟨w j, hwj⟩
    have hqw : q ⟨w j, hwj⟩ = ⟨U.mkQ (w j), Submodule.subset_span ⟨j, rfl⟩⟩ := rfl
    have hrepr : hw.repr ⟨U.mkQ (w j), Submodule.subset_span ⟨j, rfl⟩⟩ = Finsupp.single j 1 :=
      hw.repr_eq_single j ⟨U.mkQ (w j), Submodule.subset_span ⟨j, rfl⟩⟩ rfl
    simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.coe_subtype, hqw, hrepr,
      FunLike.evalLinearMap_apply, Finsupp.single_apply] at hgeval
    exact hgeval
  · have huW : u ∈ W := Submodule.mem_sup_left hu
    have hgeval := LinearMap.congr_fun (hg i) ⟨u, huW⟩
    have hqu : q ⟨u, huW⟩ = 0 := Subtype.ext ((Submodule.Quotient.mk_eq_zero U).mpr hu)
    simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, Submodule.coe_subtype, hqu,
      map_zero] at hgeval
    exact hgeval

end Biorthogonal

end SeparatingDual

/-! ### 4. Primality, centrality, and preserver rigidity of operator subalgebras -/

section SubalgebraPrimalityCentrality

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [SeparatingDual 𝕜 E]

private lemma exists_sandwich_nonzero_of_subset
    (S : Subalgebra 𝕜 (E →L[𝕜] E))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      (S : Set (E →L[𝕜] E)))
    {A B : S} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ R : S, A * R * B ≠ 0 := by
  have hA0 : (A : E →L[𝕜] E) ≠ 0 := fun h ↦ hA (Subtype.ext h)
  have hB0 : (B : E →L[𝕜] E) ≠ 0 := fun h ↦ hB (Subtype.ext h)
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hA0
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hB0
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hy
  let R₀ : E →L[𝕜] E := g.smulRight x
  have hR₀ : R₀ ∈ S := hS (ContinuousLinearMap.smulRight_mem_finiteRankTwoSidedIdeal g x)
  refine ⟨⟨R₀, hR₀⟩, fun hmul ↦ hx ?_⟩
  have heval := congrArg (fun T : S ↦ (T : E →L[𝕜] E) y) hmul
  simpa [R₀, hg] using heval

/-- Any unital subalgebra `S` of `E →L[𝕜] E` containing `finiteRankTwoSidedIdeal 𝕜 E` on a
nontrivial space with separating dual is a prime ring. -/
theorem Subalgebra.isPrimeRing_of_finiteRankTwoSidedIdeal_le [Nontrivial E]
    (S : Subalgebra 𝕜 (E →L[𝕜] E))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      (S : Set (E →L[𝕜] E))) :
    IsPrimeRing S := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨?_, fun A B hab ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨⟨1, 0, fun h ↦ hv ?_⟩⟩
    simpa using congrArg (fun T : S ↦ (T : E →L[𝕜] E) v) h
  · by_contra! hne
    obtain ⟨R, hR⟩ := exists_sandwich_nonzero_of_subset S hS hne.1 hne.2
    exact hR (hab R)

/-- Any unital subalgebra `S` of `E →L[𝕜] E` containing `finiteRankTwoSidedIdeal 𝕜 E` on a space
with separating dual is a central `𝕜`-algebra. -/
theorem Subalgebra.isCentral_of_finiteRankTwoSidedIdeal_le
    (S : Subalgebra 𝕜 (E →L[𝕜] E))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      (S : Set (E →L[𝕜] E))) :
    Algebra.IsCentral 𝕜 S := by
  refine ⟨fun f hf ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine Algebra.mem_bot.mpr ⟨0, Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)⟩
    exact Subsingleton.elim _ _
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hx
    have hact : ∀ y : E, (f : E →L[𝕜] E) y = g ((f : E →L[𝕜] E) x) • y := fun y ↦ by
      let Ry : E →L[𝕜] E := g.smulRight y
      have hRy : Ry ∈ S := hS (ContinuousLinearMap.smulRight_mem_finiteRankTwoSidedIdeal g y)
      have hcomm := Subalgebra.mem_center_iff.mp hf ⟨Ry, hRy⟩
      have heval := congrArg (fun T : S ↦ (T : E →L[𝕜] E) x) hcomm
      simpa [Ry, hg] using heval.symm
    refine Algebra.mem_bot.mpr ⟨g ((f : E →L[𝕜] E) x), Subtype.ext ?_⟩
    ext y
    exact (hact y).symm

end SubalgebraPrimalityCentrality

namespace ContinuousLinearMap

variable (𝕜 E : Type*) [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [SeparatingDual 𝕜 E] [Nontrivial E]

/-- On a nontrivial topological vector space with separating dual, the algebra `E →L[𝕜] E` is a
prime ring. -/
theorem isPrimeRing : IsPrimeRing (E →L[𝕜] E) := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨?_, fun A B hab ↦ ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact ⟨⟨1, 0, fun h ↦ hv (by simpa using congrArg (fun T : E →L[𝕜] E ↦ T v) h)⟩⟩
  · by_contra! hne
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hne.1
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hne.2
    obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hy
    have heval := congrArg (fun T : E →L[𝕜] E ↦ T y) (hab (g.smulRight x))
    exact hx (by simpa [hg] using heval)

/-- Typeclass instance witnessing `IsPrimeRing (E →L[𝕜] E)` under `[SeparatingDual 𝕜 E]` and
`[Nontrivial E]`. -/
instance instIsPrimeRing : IsPrimeRing (E →L[𝕜] E) :=
  isPrimeRing 𝕜 E

end ContinuousLinearMap

section OperatorPreserverRigidity

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [SeparatingDual 𝕜 E] [Nontrivial E]

/-- **Herstein–Smiley classification for operator subalgebras**: when `2 ≠ 0` in `𝕜`, any bijective
`𝕜`-linear Jordan homomorphism from a unital `𝕜`-algebra `A` onto a subalgebra
`S : Subalgebra 𝕜 (E →L[𝕜] E)` containing `finiteRankTwoSidedIdeal 𝕜 E` is an algebra equivalence
or anti-equivalence. -/
theorem Subalgebra.algEquiv_or_mulOpposite_of_bijective_isJordanRingHom
    {A : Type*} [Ring A] [Algebra 𝕜 A] (h2 : (2 : 𝕜) ≠ 0)
    (S : Subalgebra 𝕜 (E →L[𝕜] E))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      (S : Set (E →L[𝕜] E)))
    (f : A →ₗ[𝕜] S) (hf : IsJordanRingHom f) (hbij : Function.Bijective f) :
    (∃ Φ : A ≃ₐ[𝕜] S, ∀ x : A, Φ x = f x) ∨
      (∃ Φ : A ≃ₐ[𝕜] Sᵐᵒᵖ, ∀ x : A, (Φ x).unop = f x) := by
  have : IsPrimeRing S := S.isPrimeRing_of_finiteRankTwoSidedIdeal_le hS
  have h2S : ∀ x : S, (2 : ℕ) • x = 0 → x = 0 :=
    Ring.two_torsion_free_of_isUnit_two (isUnit_iff_ne_zero.mpr h2)
  exact f.algEquiv_or_mulOpposite_of_bijective_isJordanRingHom h2S hf hbij

end OperatorPreserverRigidity

section OperatorBresarRigidity

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [SeparatingDual 𝕜 E] [Nontrivial E]

/-- Any unital subalgebra `S : Subalgebra 𝕜 (E →L[𝕜] E)` containing
`finiteRankTwoSidedIdeal 𝕜 E` possesses a nonzero two-sided ideal contained in the `𝕜`-span of
idempotents of `S`. -/
theorem Subalgebra.exists_twoSidedIdeal_idempotent_of_finiteRank_le
    (S : Subalgebra 𝕜 (E →L[𝕜] E))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      (S : Set (E →L[𝕜] E))) :
    ∃ I : TwoSidedIdeal S, I ≠ ⊥ ∧
      (I : Set S) ⊆ Submodule.span 𝕜 {P : S | IsIdempotentElem P} := by
  have : T2Space E := SeparatingDual.t2Space (R := 𝕜)
  let I : TwoSidedIdeal S :=
    (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E).comap S.val.toRingHom
  refine ⟨I, ?_, ?_⟩
  · intro hbot
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := 𝕜) hv
    let R₀ : E →L[𝕜] E := f.smulRight v
    have hR₀_ideal : R₀ ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E :=
      ContinuousLinearMap.smulRight_mem_finiteRankTwoSidedIdeal f v
    have hR₀_mem : ⟨R₀, hS hR₀_ideal⟩ ∈ I := by
      simpa [I, TwoSidedIdeal.mem_comap] using hR₀_ideal
    rw [hbot, TwoSidedIdeal.mem_bot] at hR₀_mem
    have heval := congrArg (fun T : S ↦ (T : E →L[𝕜] E) v) hR₀_mem
    simp only [R₀, ContinuousLinearMap.smulRight_apply, hf, one_smul, ZeroMemClass.coe_zero,
      zero_apply] at heval
    exact hv heval
  · intro T hT
    have hT_ideal : (T : E →L[𝕜] E) ∈ ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E := by
      simpa [I, TwoSidedIdeal.mem_comap] using hT
    have hspan :=
      ContinuousLinearMap.finiteRankTwoSidedIdeal_subset_span_isIdempotentElem_finiteRank
        hT_ideal
    let J : Submodule 𝕜 S := Submodule.span 𝕜 {P : S | IsIdempotentElem P}
    have hsub : Submodule.span 𝕜
        {P : E →L[𝕜] E | IsIdempotentElem P ∧ (P : E →ₗ[𝕜] E).HasFiniteRange} ≤
        J.map S.val.toLinearMap := by
      rw [Submodule.span_le]
      rintro P ⟨hP_idem, hP_fin⟩
      have hP_S : P ∈ S :=
        hS (ContinuousLinearMap.mem_finiteRankTwoSidedIdeal_iff.mpr hP_fin)
      refine ⟨⟨P, hP_S⟩, Submodule.subset_span ?_, rfl⟩
      exact Subtype.ext hP_idem.eq
    obtain ⟨T', hT'J, hT'eq⟩ := hsub hspan
    have hTT' : T = T' := Subtype.ext hT'eq.symm
    exact hTT' ▸ hT'J

/-- **Brešar scalar-times-equivalence theorem for operator subalgebras**: every bijective
`𝕜`-linear zero-product preserver `φ : S →ₗ[𝕜] A` from a subalgebra `S` containing all
finite-rank operators onto a central prime `𝕜`-algebra `A` factors as `φ x = (α : 𝕜) • Φ x`
for some `α : 𝕜ˣ` and `Φ : S ≃ₐ[𝕜] A`. -/
theorem Subalgebra.exists_smul_algEquiv_of_isZeroProductPreserving
    {A : Type*} [Ring A] [Algebra 𝕜 A] [IsPrimeRing A] [Algebra.IsCentral 𝕜 A]
    (S : Subalgebra 𝕜 (E →L[𝕜] E))
    (hS : (ContinuousLinearMap.finiteRankTwoSidedIdeal 𝕜 E : Set (E →L[𝕜] E)) ⊆
      (S : Set (E →L[𝕜] E)))
    (φ : S →ₗ[𝕜] A) (hbij : Function.Bijective φ) (hzero : IsZeroProductPreserving φ) :
    ∃ (α : 𝕜ˣ) (Φ : S ≃ₐ[𝕜] A), ∀ x : S, φ x = (α : 𝕜) • Φ x := by
  obtain ⟨I, hI_ne, hI_idem⟩ := S.exists_twoSidedIdeal_idempotent_of_finiteRank_le hS
  obtain ⟨hunit, hcenter, Φ, hΦ⟩ :=
    φ.isUnit_map_one_and_mem_center_and_algEquiv_of_isZeroProductPreserving
      I hI_ne hI_idem hbij hzero
  have hmem_sub : φ 1 ∈ Subalgebra.center 𝕜 A :=
    Subalgebra.mem_center_iff.mpr (Semigroup.mem_center_iff.mp hcenter)
  obtain ⟨c, hc⟩ := Algebra.IsCentral.mem_center_iff (K := 𝕜).mp hmem_sub
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    rw [hc] at hunit
    exact not_isUnit_zero hunit
  refine ⟨Units.mk0 c hc_ne, Φ, fun x ↦ ?_⟩
  rw [hΦ x, hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Units.val_mk0]

end OperatorBresarRigidity

/-! ### 5. Witnesses (under standard Lean axioms) on `ℓ²(ℕ, ℂ)` and sharpness counterexamples -/

namespace ContinuousLinearMap

section Witnesses

private theorem linearIndependent_l2_nat_complex :
    LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
  rw [linearIndependent_iff]
  intro l hl
  ext n
  have heval := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) 2 ↦ f n) hl
  simp only [Finsupp.linearCombination_apply, FunLike.coe_zero, Pi.zero_apply, Finsupp.sum] at heval
  have hsum : (∑ i ∈ l.support,
      (l i • lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))) n = l n := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, lp.coeFn_single, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, eq_comm]
    simp
  rwa [hsum] at heval

/-- The complex Hilbert sequence space `ℓ²(ℕ, ℂ)` is infinite-dimensional. -/
theorem _root_.lp.not_finiteDimensional_l2_nat_complex :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
  Infinite.not_finite (linearIndependent_l2_nat_complex.finite)

/-- Positive witness on `ℓ²(ℕ, ℂ)`: `B(ℓ²(ℕ, ℂ))` is a central prime ring whose finite-rank
two-sided ideal is nonzero, proper, compact, and spanned by finite-rank idempotents, while `1` has
infinite rank. -/
theorem l2NatComplex_finiteRank_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let I := finiteRankTwoSidedIdeal ℂ H
    IsPrimeRing (H →L[ℂ] H) ∧ Algebra.IsCentral ℂ (H →L[ℂ] H) ∧
      I ≠ ⊥ ∧ I ≠ ⊤ ∧
      (I : Set (H →L[ℂ] H)) ⊆ Submodule.span ℂ {P : H →L[ℂ] H | IsIdempotentElem P} ∧
      (∃ T ∈ I, T ≠ 0 ∧ IsCompactOperator T) ∧
      ¬ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  intro H I
  have : Nontrivial H := ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    have heval := congrArg (fun f : H ↦ f 0) h
    simp [H, lp.single_apply] at heval⟩⟩
  have hnotfin : ¬ FiniteDimensional ℂ H := lp.not_finiteDimensional_l2_nat_complex
  have hI_ne_top : I ≠ ⊤ := fun htop ↦
    hnotfin (finiteRankTwoSidedIdeal_eq_top_iff.mp htop)
  have h1_not : ¬ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := fun h1 ↦
    hnotfin (one_mem_finiteRankTwoSidedIdeal_iff.mp (mem_finiteRankTwoSidedIdeal_iff.mpr h1))
  let e0 : H := lp.single 2 0 (1 : ℂ)
  obtain ⟨f0, hf0⟩ := SeparatingDual.exists_eq_one (R := ℂ) (x := e0) fun h ↦ by
    have heval := congrArg (fun f : H ↦ f 0) h
    simp [H, e0, lp.single_apply] at heval
  let T₀ : H →L[ℂ] H := f0.smulRight e0
  have hT₀_mem : T₀ ∈ I := smulRight_mem_finiteRankTwoSidedIdeal f0 e0
  have hT₀_ne : T₀ ≠ 0 := fun h ↦ by
    have heval := congrArg (fun T : H →L[ℂ] H ↦ T e0 0) h
    simp [H, T₀, hf0, e0, lp.single_apply] at heval
  exact ⟨instIsPrimeRing ℂ H, inferInstance, finiteRankTwoSidedIdeal_ne_bot, hI_ne_top,
    finiteRankTwoSidedIdeal_subset_span_isIdempotentElem,
    ⟨T₀, hT₀_mem, hT₀_ne, isCompactOperator_of_mem_finiteRankTwoSidedIdeal hT₀_mem⟩, h1_not⟩

private noncomputable def evenCoordProjL2 :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if Even n then x n else 0, by
        refine (lp.memℓp x).mono' fun n ↦ ?_
        split_ifs <;> simp⟩
      map_add' := fun x y ↦ by
        ext n
        simp only [FunLike.coe_add, Pi.add_apply, lp.coe_mk]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext n
        simp only [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, lp.coe_mk]
        split_ifs <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) fun n ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, lp.coe_mk]
      split_ifs <;> simp)

private theorem evenCoordProjL2_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    evenCoordProjL2 x n = if Even n then x n else 0 := rfl

private theorem evenCoordProjL2_single_even (n : ℕ) :
    evenCoordProjL2 (lp.single 2 (2 * n) (1 : ℂ)) = lp.single 2 (2 * n) (1 : ℂ) := by
  ext m
  rw [evenCoordProjL2_apply]
  by_cases hm : m = 2 * n
  · subst hm; simp [show Even (2 * n) from ⟨n, by ring⟩]
  · simp [lp.single_apply, hm]

private theorem evenCoordProjL2_single_odd (n : ℕ) :
    evenCoordProjL2 (lp.single 2 (2 * n + 1) (1 : ℂ)) = 0 := by
  ext m
  rw [evenCoordProjL2_apply]
  by_cases hm : m = 2 * n + 1
  · subst hm
    simp [show ¬ Even (2 * n + 1) from by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩]
  · simp [lp.single_apply, hm]

/-- Proper operator subalgebra witness on `ℓ²(ℕ, ℂ)`: the unital subalgebra `ℂ·1 + F(ℓ²)`
is strictly contained in `B(ℓ²(ℕ, ℂ))`, contains `finiteRankTwoSidedIdeal`, is a central prime
ring, and admits a nonzero idempotent-spanned two-sided ideal. -/
theorem l2NatComplex_properSubalgebra_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ∃ S : Subalgebra ℂ (H →L[ℂ] H),
      S ≠ ⊤ ∧
      (finiteRankTwoSidedIdeal ℂ H : Set (H →L[ℂ] H)) ⊆ (S : Set (H →L[ℂ] H)) ∧
      IsPrimeRing S ∧ Algebra.IsCentral ℂ S ∧
      ∃ I : TwoSidedIdeal S, I ≠ ⊥ ∧
        (I : Set S) ⊆ Submodule.span ℂ {P : S | IsIdempotentElem P} := by
  intro H
  have : Nontrivial H := ⟨⟨lp.single 2 0 (1 : ℂ), 0, fun h ↦ by
    have heval := congrArg (fun f : H ↦ f 0) h
    simp [H, lp.single_apply] at heval⟩⟩
  let I0 := finiteRankTwoSidedIdeal ℂ H
  let S : Subalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {T : H →L[ℂ] H | ∃ c : ℂ, T - c • (1 : H →L[ℂ] H) ∈ I0}
      zero_mem' := ⟨0, by simp [I0.zero_mem]⟩
      one_mem' := ⟨1, by simp [I0.zero_mem]⟩
      add_mem' := by
        rintro A B ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, ?_⟩
        have heq : A + B - (a + b) • (1 : H →L[ℂ] H) =
            (A - a • (1 : H →L[ℂ] H)) + (B - b • (1 : H →L[ℂ] H)) := by
          rw [add_smul]; abel
        rw [heq]
        exact I0.add_mem ha hb
      mul_mem' := by
        rintro A B ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a * b, ?_⟩
        let F₁ := A - a • (1 : H →L[ℂ] H)
        let F₂ := B - b • (1 : H →L[ℂ] H)
        have hA : A = a • (1 : H →L[ℂ] H) + F₁ := by simp [F₁]
        have hB : B = b • (1 : H →L[ℂ] H) + F₂ := by simp [F₂]
        have heq : A * B - (a * b) • (1 : H →L[ℂ] H) =
            (a • (1 : H →L[ℂ] H)) * F₂ + (b • (1 : H →L[ℂ] H)) * F₁ + F₁ * F₂ := by
          conv_lhs => rw [hA, hB]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          rw [smul_add, smul_smul, mul_comm b a]
          abel
        rw [heq]
        exact I0.add_mem (I0.add_mem (I0.mul_mem_left _ _ hb) (I0.mul_mem_left _ _ ha))
          (I0.mul_mem_left _ _ hb)
      algebraMap_mem' := fun r ↦ ⟨r, by
        rw [Algebra.algebraMap_eq_smul_one, sub_self]
        exact I0.zero_mem⟩ }
  have hS_incl : (I0 : Set (H →L[ℂ] H)) ⊆ (S : Set (H →L[ℂ] H)) := fun T hT ↦
    ⟨0, by simpa using hT⟩
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : evenCoordProjL2 ∈ S := htop ▸ (trivial : evenCoordProjL2 ∈ (⊤ : Subalgebra ℂ _))
    obtain ⟨c, hc⟩ := hmem
    have hfin : ((evenCoordProjL2 - c • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange :=
      mem_finiteRankTwoSidedIdeal_iff.mp hc
    have hfd : FiniteDimensional ℂ
        (LinearMap.range ((evenCoordProjL2 - c • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H)) :=
      .of_fg hfin
    by_cases hc1 : 1 - c = 0
    · have hc_ne : -c ≠ 0 := by
        intro h0
        have : c = 0 := neg_eq_zero.mp h0
        rw [this, sub_zero] at hc1
        exact one_ne_zero hc1
      let g : ℕ → LinearMap.range
          ((evenCoordProjL2 - c • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) := fun n ↦
        ⟨(-c) • lp.single 2 (2 * n + 1) (1 : ℂ),
          ⟨lp.single 2 (2 * n + 1) (1 : ℂ), by
            simp [evenCoordProjL2_single_odd, neg_smul]⟩⟩
      have hg_ind : LinearIndependent ℂ g := by
        have hcomp : Submodule.subtype _ ∘ g =
            fun n : ℕ ↦ (-c) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n + 1) (1 : ℂ) := rfl
        have hli : LinearIndependent ℂ (Submodule.subtype _ ∘ g) := by
          rw [hcomp]
          have hsub := linearIndependent_l2_nat_complex.comp (fun n : ℕ ↦ 2 * n + 1)
            (fun a b hab ↦ by dsimp only at hab; omega)
          exact hsub.units_smul (fun _ ↦ Units.mk0 (-c) hc_ne)
        exact LinearIndependent.of_comp (Submodule.subtype _) hli
      exact Infinite.not_finite hg_ind.finite
    · let g : ℕ → LinearMap.range
          ((evenCoordProjL2 - c • (1 : H →L[ℂ] H) : H →L[ℂ] H) : H →ₗ[ℂ] H) := fun n ↦
        ⟨(1 - c) • lp.single 2 (2 * n) (1 : ℂ),
          ⟨lp.single 2 (2 * n) (1 : ℂ), by
            simp [evenCoordProjL2_single_even, sub_smul]⟩⟩
      have hg_ind : LinearIndependent ℂ g := by
        have hcomp : Submodule.subtype _ ∘ g =
            fun n : ℕ ↦ (1 - c) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (2 * n) (1 : ℂ) := rfl
        have hli : LinearIndependent ℂ (Submodule.subtype _ ∘ g) := by
          rw [hcomp]
          have hsub := linearIndependent_l2_nat_complex.comp (fun n : ℕ ↦ 2 * n)
            (fun a b hab ↦ by dsimp only at hab; omega)
          exact hsub.units_smul (fun _ ↦ Units.mk0 (1 - c) hc1)
        exact LinearIndependent.of_comp (Submodule.subtype _) hli
      exact Infinite.not_finite hg_ind.finite
  exact ⟨S, hS_ne_top, hS_incl, S.isPrimeRing_of_finiteRankTwoSidedIdeal_le hS_incl,
    S.isCentral_of_finiteRankTwoSidedIdeal_le hS_incl,
    S.exists_twoSidedIdeal_idempotent_of_finiteRank_le hS_incl⟩

/-- Intended-domain witness for quotient linear independence and biorthogonal separating
functionals on `ℓ²(ℕ, ℂ)` modulo the line spanned by `e₀`. -/
theorem l2NatComplex_biorthogonal_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let U : Submodule ℂ H := Submodule.span ℂ {lp.single 2 0 (1 : ℂ)}
    ∃ (w : Fin 2 → H) (g : Fin 2 → StrongDual ℂ H),
      LinearIndependent ℂ (U.mkQ ∘ w) ∧
      (∀ i j, g i (w j) = if i = j then 1 else 0) ∧
      (∀ i, ∀ u ∈ U, g i u = 0) := by
  intro H U
  have : FiniteDimensional ℂ U :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have htop : ¬ FiniteDimensional ℂ (⊤ : Submodule ℂ H) := fun _ ↦
    lp.not_finiteDimensional_l2_nat_complex
      ((LinearEquiv.ofTop (⊤ : Submodule ℂ H) rfl).finiteDimensional)
  obtain ⟨w, -, hw⟩ :=
    Submodule.exists_linearIndependent_mkQ_of_not_finiteDimensional (U := U) ⊤ htop 2
  obtain ⟨g, hbg, hvan⟩ := SeparatingDual.exists_strongDual_biorthogonal_eqOn_zero U w hw
  exact ⟨w, g, hw, hbg, hvan⟩

/-- Sharpness of `[Nontrivial E]` in `ContinuousLinearMap.isPrimeRing`: on the trivial space
`PUnit`, `PUnit →L[ℂ] PUnit` is subsingleton and therefore not a prime ring. -/
theorem not_isPrimeRing_punit_witness : ¬ IsPrimeRing (PUnit →L[ℂ] PUnit) := fun h ↦ by
  have hnt : Nontrivial (PUnit →L[ℂ] PUnit) := @IsPrimeRing.instNontrivial _ _ h
  obtain ⟨A, B, hne⟩ := hnt
  exact hne (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- Sharpness of infinite dimensionality in `finiteRankTwoSidedIdeal_eq_top_iff`: on `Fin 1 → ℂ`,
`finiteRankTwoSidedIdeal ℂ (Fin 1 → ℂ) = ⊤`. -/
theorem finiteRankTwoSidedIdeal_fin_one_eq_top :
    finiteRankTwoSidedIdeal ℂ (Fin 1 → ℂ) = ⊤ :=
  finiteRankTwoSidedIdeal_eq_top_iff.mpr inferInstance

end Witnesses

end ContinuousLinearMap

end

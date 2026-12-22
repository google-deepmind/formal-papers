module

public import PaperLib.Combinatorics.Matroid.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import PaperLib.Combinatorics.Matroid.Rado
import PaperLib.Combinatorics.Matroid.Representable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rado's Independent Transversal Theorem

This module derives the ground-included finite-rank form of Rado's theorem from
`Matroid.exists_inj_indep_iff_rk'`, together with its specializations to families of subspaces of a
finite-dimensional vector space and invertible column transversals of square matrices.

## Main Results

- `Matroid.exists_indep_transversal_iff`: Rado's theorem for a finite family of ground subsets of
  a finite-rank matroid.
- `LinearIndependent.exists_transversal_iff_forall_finrank_span_ge`: Rado's theorem for a
  finite family of subspaces of a finite-dimensional vector space.
- `Matrix.exists_col_transversal_isUnit_iff_forall_rank_ge`: characterization of invertible
  square matrices whose columns lie in prescribed subspaces.
- `Matrix.not_exists_col_transversal_isUnit_fin2_counterexample`: concrete negative witness in
  dimension two over `ℝ`.

## Axioms

All results in this module are proved using only standard Lean axioms.
-/

public section

namespace Matroid

/-- **Rado's theorem** for finite-rank matroids: a finite family `A` of subsets of the ground set
of a finite-rank matroid `M` admits an independent transversal (an injective selector `f` with
`f i ∈ A i` and `M.Indep (Set.range f)`) if and only if for every subset `S` of indices, the rank
of `⋃ i ∈ S, A i` is at least `S.card`. -/
theorem exists_indep_transversal_iff {α ι : Type*} [Finite ι] {M : Matroid α}
    [M.RankFinite] {A : ι → Set α} (hAE : ∀ i, A i ⊆ M.E) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ A i) ∧ M.Indep (Set.range f)) ↔
      ∀ S : Finset ι, S.card ≤ M.rk (⋃ i ∈ S, A i) := by
  have hiff := exists_inj_indep_iff_rk' M (fun i ↦ A i ∩ M.E)
  have hmem : ∀ f : ι → α, (∀ i, f i ∈ A i) ↔ (∀ i, f i ∈ A i ∩ M.E) := fun f ↦
    forall_congr' fun i ↦ ⟨fun h ↦ ⟨h, hAE i h⟩, fun h ↦ h.1⟩
  have hrk : ∀ S : Finset ι, M.rk (⋃ i ∈ S, A i ∩ M.E) = M.rk (⋃ i ∈ S, A i) := fun S ↦ by
    congr 1
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ⟨i, hi, hx, _⟩ ↦ ⟨i, hi, hx⟩, fun ⟨i, hi, hx⟩ ↦ ⟨i, hi, hx, hAE i hx⟩⟩
  simpa only [hmem, hrk] using hiff

end Matroid

namespace LinearIndependent

/-- **Vector-space Rado theorem**: a finite family `S` of subspaces of a finite-dimensional
vector space `V` over a field `K` admits a linearly independent transversal `v` with `v i ∈ S i`
if and only if `J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i)` for every `J : Finset ι`. -/
theorem exists_transversal_iff_forall_finrank_span_ge
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Finite ι] (S : ι → Submodule K V) :
    (∃ v : ι → V, LinearIndependent K v ∧ ∀ i, v i ∈ S i) ↔
      ∀ J : Finset ι, J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i) := by
  let M : Matroid V := Matroid.vectorMatroid K (id : V → V) Set.univ
  have hM_rf : M.RankFinite := by
    rw [← Matroid.eRank_ne_top_iff, Matroid.eRank_def, Matroid.eRk_ne_top_iff,
      Matroid.vectorMatroid_ground]
    exact Matroid.vectorMatroid_isRkFinite K (id : V → V) Set.univ Set.univ
  have hrk : ∀ J : Finset ι,
      M.rk (⋃ i ∈ J, (S i : Set V)) = Module.finrank K ↥(⨆ i ∈ J, S i) := by
    intro J
    have hspan :
        Submodule.span K ((id : V → V) '' ((⋃ i ∈ J, (S i : Set V)) ∩ Set.univ)) =
          ⨆ i ∈ J, S i := by
      simp only [Set.inter_univ, Set.image_id]
      rw [Submodule.span_iUnion]
      refine iSup_congr fun i ↦ ?_
      rw [Submodule.span_iUnion]
      refine iSup_congr fun _ ↦ ?_
      exact Submodule.span_eq (S i)
    rw [Matroid.vectorMatroid_rk_eq_finrank K (id : V → V) Set.univ (⋃ i ∈ J, (S i : Set V))]
    exact congrArg (fun N : Submodule K V ↦ Module.finrank K N) hspan
  have hr := Matroid.exists_inj_indep_iff_rk' M (fun i ↦ (S i : Set V))
  have hcond :
      (∀ J : Finset ι, J.card ≤ M.rk (⋃ i ∈ J, (S i : Set V))) ↔
        ∀ J : Finset ι, J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i) := by
    simp only [hrk]
  rw [← hcond, ← hr]
  constructor
  · rintro ⟨v, hv, hmem⟩
    refine ⟨v, hv.injective, hmem, ?_⟩
    rw [Matroid.vectorMatroid_indep_iff_linearIndepOn]
    exact ⟨Set.subset_univ _, hv.linearIndepOn_id⟩
  · rintro ⟨v, hinj, hmem, hind⟩
    rw [Matroid.vectorMatroid_indep_iff_linearIndepOn] at hind
    refine ⟨v, ?_, hmem⟩
    exact hind.2.comp (fun i ↦ (⟨v i, Set.mem_range_self i⟩ : Set.range v))
      (fun _ _ h ↦ hinj (congrArg Subtype.val h))

end LinearIndependent

namespace Matrix

/-- **Matrix column-transversal Rado theorem**: for a finite family `S` of subspaces of `ι → K`
over a field `K`, there exists a family `v : ι → ι → K` with `v i ∈ S i` whose column matrix
`Matrix.transpose (Matrix.of v)` is invertible if and only if
`J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i)` for every `J : Finset ι`. -/
theorem exists_col_transversal_isUnit_iff_forall_rank_ge
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (S : ι → Submodule K (ι → K)) :
    (∃ v : ι → ι → K, IsUnit (Matrix.transpose (Matrix.of v)) ∧ ∀ i, v i ∈ S i) ↔
      ∀ J : Finset ι, J.card ≤ Module.finrank K ↥(⨆ i ∈ J, S i) := by
  rw [← LinearIndependent.exists_transversal_iff_forall_finrank_span_ge S]
  constructor <;> rintro ⟨v, hv, hmem⟩
  · refine ⟨v, ?_, hmem⟩
    have hcol : (Matrix.transpose (Matrix.of v)).col = v := rfl
    exact hcol ▸ (Matrix.linearIndependent_col_iff_isUnit (A := Matrix.transpose (Matrix.of v))).mpr
      hv
  · refine ⟨v, ?_, hmem⟩
    have hcol : (Matrix.transpose (Matrix.of v)).col = v := rfl
    exact (Matrix.linearIndependent_col_iff_isUnit (A := Matrix.transpose (Matrix.of v))).mp
      (hcol.symm ▸ hv)

example :
    ∃ v : Fin 2 → Fin 2 → ℝ,
      IsUnit (Matrix.transpose (Matrix.of v)) ∧
        ∀ i, v i ∈ Submodule.span ℝ {(Pi.single i (1 : ℝ) : Fin 2 → ℝ)} := by
  refine ⟨fun i ↦ Pi.single i (1 : ℝ), ?_, fun i ↦ Submodule.subset_span (Set.mem_singleton _)⟩
  have h1 : Matrix.transpose (Matrix.of (fun i : Fin 2 ↦ Pi.single i (1 : ℝ))) = 1 := by
    ext r c
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc]
  rw [h1]
  exact isUnit_one

/-- Concrete negative counterexample to the matrix column-transversal Rado theorem in dimension
`2`: when both prescribed subspaces equal the same one-dimensional coordinate line in `ℝ²`, the
Rado rank condition fails on `Finset.univ` and no invertible column transversal exists. -/
theorem not_exists_col_transversal_isUnit_fin2_counterexample :
    ¬ ∃ v : Fin 2 → Fin 2 → ℝ,
      IsUnit (Matrix.transpose (Matrix.of v)) ∧
        ∀ i, v i ∈ Submodule.span ℝ {(Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ)} := by
  let e₀ : Fin 2 → ℝ := Pi.single (0 : Fin 2) (1 : ℝ)
  let S : Fin 2 → Submodule ℝ (Fin 2 → ℝ) := fun _ ↦ Submodule.span ℝ {e₀}
  change ¬ ∃ v : Fin 2 → Fin 2 → ℝ, IsUnit (Matrix.transpose (Matrix.of v)) ∧ ∀ i, v i ∈ S i
  rw [exists_col_transversal_isUnit_iff_forall_rank_ge S]
  push Not
  refine ⟨Finset.univ, ?_⟩
  have hsup : (⨆ i ∈ (Finset.univ : Finset (Fin 2)), S i) = Submodule.span ℝ {e₀} := by
    apply le_antisymm
    · exact iSup₂_le fun _ _ ↦ le_rfl
    · exact le_iSup₂_of_le (0 : Fin 2) (Finset.mem_univ 0) le_rfl
  rw [hsup]
  have hle : Module.finrank ℝ (Submodule.span ℝ {e₀}) ≤ 1 := by
    simpa using finrank_span_le_card ({e₀} : Set (Fin 2 → ℝ))
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
  omega

end Matrix

end

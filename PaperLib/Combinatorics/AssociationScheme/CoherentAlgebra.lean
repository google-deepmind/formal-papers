/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Reindex

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coherent Algebras, Coherent Closure, and Strongly Regular Designs

Real coherent algebras on a finite vertex set $X$, coherent closure and coherent rank of finite
simple graphs, standard $\{0, 1\}$-bases and their uniqueness, the real-to-complex symmetric
association scheme bridge, fibre diagonals and coherent type matrices (including Higman's strongly
regular designs), exact coherent rank formulas for complete, regular complete multipartite, and
strongly regular graphs, and a biregular two-fibre coherent rank lower bound.

## Main declarations

* `AssociationScheme.IsCoherentAlgebra`, `isCoherentAlgebra_top`, `isCoherentAlgebra_sInf`,
  `realCoherentClosure`, `graphCoherentClosure`, `coherentRank`,
  `coherentRank_eq_of_graphCoherentClosure_eq`, `coherentRank_le_of_isCoherentAlgebra`,
  `graphCoherentClosure_eq_of_le_finrank`, `SimpleGraph.Iso.coherentRank_eq`.
* `AssociationScheme.IsZeroOneMatrix.fromBlocks`, `AssociationScheme.IsZeroOneMatrix.sub_of_imp`,
  `Matrix.mul_mem_span_of_gens`.
* `AssociationScheme.IsCoherentBasis`, `linearIndependent_of_sum_allOnes_real`,
  `IsCoherentBasis.finrank_eq`, `IsCoherentBasis.hadamard_closed`,
  `IsCoherentBasis.isCoherentAlgebra_of_mul_closed`, `IsCoherentBasis.range_eq`,
  `isCoherentBasis_of_real_scheme`, `isCoherentAlgebra_of_real_scheme`,
  `isSymmAssociationScheme_of_real`.
* `AssociationScheme.fibreDiag`, `HasCoherentType`, `HasCoherentType.finrank_eq`,
  `HasCoherentType.of_coherentBasis`, `IsStronglyRegularDesign`,
  `IsStronglyRegularDesign.hasCoherentType`, `IsStronglyRegularDesign.finrank_eq`.
* `AssociationScheme.coherentRank_top_eq_two`, `coherentRank_ge_three`,
  `graphCoherentClosure_completeMultipartite`, `coherentRank_completeMultipartite_eq_three`,
  `graphCoherentClosure_isSRGWith`, `coherentRank_isSRGWith_eq_three`,
  `coherentRank_biregular_ge`, `coherentRank_biregular_ge_of_equiv`.
* `AssociationScheme.coherentRank_top_fin_two`, `coherentRank_cycleFour_eq_three`,
  `not_isCoherentAlgebra_span_one_fin_two`, `exists_isCoherentAlgebra`,
  `exists_not_isCoherentAlgebra`, `exists_isStronglyRegularDesign_fin4_sum_fin4`,
  `exists_hasCoherentType_fin4_sum_fin4`, `exists_isStronglyRegularDesign`,
  `exists_hasCoherentType`, `not_isStronglyRegularDesign_top_fin_two`,
  `not_hasCoherentType_top_fin_two`, `exists_not_isStronglyRegularDesign`,
  `exists_not_hasCoherentType`.

## References

* Gary Greaves, Jose Yip, *Graphs with three eigenvalues from group divisible designs*,
  arXiv:2610.21724 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace AssociationScheme

/-! ### Hadamard Product Helpers and Real Coherent Algebras -/

section HadamardHelpers
variable {X R : Type*}

@[simp] lemma hadamard_allOnes [MulOneClass R] (A : Matrix X X R) :
    Matrix.hadamard A (allOnes X R) = A := by ext x y; simp [Matrix.hadamard_apply]
@[simp] lemma allOnes_hadamard [MulOneClass R] (A : Matrix X X R) :
    Matrix.hadamard (allOnes X R) A = A := by ext x y; simp [Matrix.hadamard_apply]
private lemma hadamard_sum_left {ι : Type*} [NonUnitalNonAssocSemiring R] (s : Finset ι)
    (f : ι → Matrix X X R) (B : Matrix X X R) :
    Matrix.hadamard (∑ i ∈ s, f i) B = ∑ i ∈ s, Matrix.hadamard (f i) B := by
  ext x y; simp [Matrix.hadamard_apply, Matrix.sum_apply, Finset.sum_mul]
private lemma hadamard_sum_right {ι : Type*} [NonUnitalNonAssocSemiring R] (A : Matrix X X R)
    (s : Finset ι) (f : ι → Matrix X X R) :
    Matrix.hadamard A (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.hadamard A (f i) := by
  ext x y; simp [Matrix.hadamard_apply, Matrix.sum_apply, Finset.mul_sum]

end HadamardHelpers

section CoherentAlgebraDefs
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A real subspace $W \le \mathrm{Mat}_{X \times X}(\mathbb{R})$ is a *coherent algebra* if it
contains $I_X$ and $J_X$ and is closed under matrix multiplication, transposition, and the
entrywise Hadamard product. -/
structure IsCoherentAlgebra (W : Submodule ℝ (Matrix X X ℝ)) : Prop where
  /-- A coherent algebra contains the identity matrix $I_X$. -/
  one_mem : (1 : Matrix X X ℝ) ∈ W
  /-- A coherent algebra contains the all-ones matrix $J_X$. -/
  allOnes_mem : allOnes X ℝ ∈ W
  /-- A coherent algebra is closed under ordinary matrix multiplication. -/
  mul_mem : ∀ A ∈ W, ∀ B ∈ W, A * B ∈ W
  /-- A coherent algebra is closed under matrix transposition. -/
  transpose_mem : ∀ A ∈ W, Aᵀ ∈ W
  /-- A coherent algebra is closed under the entrywise Hadamard product. -/
  hadamard_mem : ∀ A ∈ W, ∀ B ∈ W, Matrix.hadamard A B ∈ W

/-- The full matrix space $\mathrm{Mat}_{X \times X}(\mathbb{R})$ is a coherent algebra. -/
lemma isCoherentAlgebra_top : IsCoherentAlgebra (⊤ : Submodule ℝ (Matrix X X ℝ)) :=
  ⟨Submodule.mem_top, Submodule.mem_top, fun _ _ _ _ ↦ Submodule.mem_top,
    fun _ _ ↦ Submodule.mem_top, fun _ _ _ _ ↦ Submodule.mem_top⟩

/-- Any intersection of coherent algebras on $X$ is a coherent algebra. -/
lemma isCoherentAlgebra_sInf {S : Set (Submodule ℝ (Matrix X X ℝ))}
    (hS : ∀ W ∈ S, IsCoherentAlgebra W) : IsCoherentAlgebra (sInf S) where
  one_mem := Submodule.mem_sInf.mpr fun W hW ↦ (hS W hW).one_mem
  allOnes_mem := Submodule.mem_sInf.mpr fun W hW ↦ (hS W hW).allOnes_mem
  mul_mem A hA B hB := Submodule.mem_sInf.mpr fun W hW ↦
    (hS W hW).mul_mem A (Submodule.mem_sInf.mp hA W hW) B (Submodule.mem_sInf.mp hB W hW)
  transpose_mem A hA := Submodule.mem_sInf.mpr fun W hW ↦
    (hS W hW).transpose_mem A (Submodule.mem_sInf.mp hA W hW)
  hadamard_mem A hA B hB := Submodule.mem_sInf.mpr fun W hW ↦
    (hS W hW).hadamard_mem A (Submodule.mem_sInf.mp hA W hW) B (Submodule.mem_sInf.mp hB W hW)

/-- The *real coherent closure* of $S \subseteq \mathrm{Mat}_{X \times X}(\mathbb{R})$, the
intersection of all coherent algebras containing $S$. -/
def realCoherentClosure (S : Set (Matrix X X ℝ)) : Submodule ℝ (Matrix X X ℝ) :=
  sInf {W | IsCoherentAlgebra W ∧ S ⊆ W}
/-- Definitional unfolding of `AssociationScheme.realCoherentClosure`. -/
lemma realCoherentClosure_def (S : Set (Matrix X X ℝ)) :
    realCoherentClosure S = sInf {W | IsCoherentAlgebra W ∧ S ⊆ W} := rfl
/-- The real coherent closure of any set of matrices is a coherent algebra. -/
lemma isCoherentAlgebra_realCoherentClosure (S : Set (Matrix X X ℝ)) :
    IsCoherentAlgebra (realCoherentClosure S) := isCoherentAlgebra_sInf fun _ hW ↦ hW.1
/-- Every set $S$ is contained in its real coherent closure. -/
lemma subset_realCoherentClosure (S : Set (Matrix X X ℝ)) : S ⊆ (realCoherentClosure S : Set _) :=
  fun _ hA ↦ Submodule.mem_sInf.mpr fun _ hW ↦ hW.2 hA
/-- Universal property of `realCoherentClosure`. -/
lemma realCoherentClosure_le_iff {S : Set (Matrix X X ℝ)} {W : Submodule ℝ (Matrix X X ℝ)}
    (hW : IsCoherentAlgebra W) : realCoherentClosure S ≤ W ↔ S ⊆ (W : Set _) :=
  ⟨fun hle ↦ (subset_realCoherentClosure S).trans hle, fun hsub ↦ sInf_le ⟨hW, hsub⟩⟩
/-- Monotonicity of real coherent closure with respect to set inclusion. -/
lemma realCoherentClosure_mono {S T : Set (Matrix X X ℝ)} (h : S ⊆ T) :
    realCoherentClosure S ≤ realCoherentClosure T :=
  (realCoherentClosure_le_iff (isCoherentAlgebra_realCoherentClosure T)).mpr
    (h.trans (subset_realCoherentClosure T))
/-- Any coherent algebra coincides with its own real coherent closure. -/
lemma IsCoherentAlgebra.realCoherentClosure_eq {W : Submodule ℝ (Matrix X X ℝ)}
    (hW : IsCoherentAlgebra W) : realCoherentClosure (W : Set (Matrix X X ℝ)) = W :=
  le_antisymm ((realCoherentClosure_le_iff hW).mpr Set.Subset.rfl) (subset_realCoherentClosure _)

/-- The coherent closure $W(G)$ of a finite simple graph $G$, generated by its adjacency matrix. -/
def graphCoherentClosure (G : SimpleGraph X) [DecidableRel G.Adj] :
    Submodule ℝ (Matrix X X ℝ) := realCoherentClosure {G.adjMatrix ℝ}
/-- Definitional unfolding of `AssociationScheme.graphCoherentClosure`. -/
lemma graphCoherentClosure_def (G : SimpleGraph X) [DecidableRel G.Adj] :
    graphCoherentClosure G = realCoherentClosure {G.adjMatrix ℝ} := rfl
/-- The coherent closure of a simple graph is a coherent algebra. -/
lemma isCoherentAlgebra_graphCoherentClosure (G : SimpleGraph X) [DecidableRel G.Adj] :
    IsCoherentAlgebra (graphCoherentClosure G) := isCoherentAlgebra_realCoherentClosure _
/-- The adjacency matrix of $G$ lies in its coherent closure $W(G)$. -/
lemma adjMatrix_mem_graphCoherentClosure (G : SimpleGraph X) [DecidableRel G.Adj] :
    G.adjMatrix ℝ ∈ graphCoherentClosure G := subset_realCoherentClosure _ rfl
/-- Universal property of `graphCoherentClosure`. -/
lemma graphCoherentClosure_le_iff (G : SimpleGraph X) [DecidableRel G.Adj]
    {W : Submodule ℝ (Matrix X X ℝ)} (hW : IsCoherentAlgebra W) :
    graphCoherentClosure G ≤ W ↔ G.adjMatrix ℝ ∈ W := by
  rw [graphCoherentClosure_def, realCoherentClosure_le_iff hW, Set.singleton_subset_iff]; rfl

/-- The *coherent rank* of a finite simple graph $G$, defined as $\dim_{\mathbb{R}} W(G)$. -/
noncomputable def coherentRank (G : SimpleGraph X) [DecidableRel G.Adj] : ℕ :=
  Module.finrank ℝ (graphCoherentClosure G)
/-- Definitional unfolding of `AssociationScheme.coherentRank`. -/
lemma coherentRank_def (G : SimpleGraph X) [DecidableRel G.Adj] :
    coherentRank G = Module.finrank ℝ (graphCoherentClosure G) := rfl
/-- Compute `coherentRank G` from an explicit identification of `graphCoherentClosure G`. -/
lemma coherentRank_eq_of_graphCoherentClosure_eq {G : SimpleGraph X} [DecidableRel G.Adj]
    {W : Submodule ℝ (Matrix X X ℝ)} (h : graphCoherentClosure G = W) :
    coherentRank G = Module.finrank ℝ W := by
  rw [coherentRank_def, h]
/-- Upper bound on `coherentRank G` from any coherent algebra containing $A(G)$. -/
lemma coherentRank_le_of_isCoherentAlgebra {G : SimpleGraph X} [DecidableRel G.Adj]
    {W : Submodule ℝ (Matrix X X ℝ)} (hW : IsCoherentAlgebra W) (hG : G.adjMatrix ℝ ∈ W) :
    coherentRank G ≤ Module.finrank ℝ W :=
  Submodule.finrank_mono ((graphCoherentClosure_le_iff G hW).mpr hG)
/-- A coherent algebra $W$ containing $A(G)$ with $\dim_{\mathbb{R}} W \le \mathrm{cr}(G)$ equals
$W(G)$. -/
lemma graphCoherentClosure_eq_of_le_finrank {G : SimpleGraph X} [DecidableRel G.Adj]
    {W : Submodule ℝ (Matrix X X ℝ)} (hW : IsCoherentAlgebra W) (hG : G.adjMatrix ℝ ∈ W)
    (hdim : Module.finrank ℝ W ≤ coherentRank G) : graphCoherentClosure G = W :=
  Submodule.eq_of_le_of_finrank_le ((graphCoherentClosure_le_iff G hW).mpr hG) hdim

end CoherentAlgebraDefs

section ZeroOneAndSpanHelpers

/-- A block matrix formed from four $\{0, 1\}$-matrices is a $\{0, 1\}$-matrix. -/
lemma IsZeroOneMatrix.fromBlocks {V₁ V₂ R : Type*} [Zero R] [One R]
    {A₁₁ : Matrix V₁ V₁ R} {A₁₂ : Matrix V₁ V₂ R} {A₂₁ : Matrix V₂ V₁ R} {A₂₂ : Matrix V₂ V₂ R}
    (h₁₁ : IsZeroOneMatrix A₁₁) (h₁₂ : IsZeroOneMatrix A₁₂)
    (h₂₁ : IsZeroOneMatrix A₂₁) (h₂₂ : IsZeroOneMatrix A₂₂) :
    IsZeroOneMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) := by
  intro x y
  rcases x with x | x <;> rcases y with y | y
  · exact h₁₁ x y
  · exact h₁₂ x y
  · exact h₂₁ x y
  · exact h₂₂ x y

/-- The difference $M - N$ of two $\{0, 1\}$-matrices is a $\{0, 1\}$-matrix whenever the support
of $N$ is contained in the support of $M$. -/
lemma IsZeroOneMatrix.sub_of_imp {V₁ V₂ R : Type*} [Ring R] {M N : Matrix V₁ V₂ R}
    (hM : IsZeroOneMatrix M) (hN : IsZeroOneMatrix N) (himp : ∀ x y, N x y = 1 → M x y = 1) :
    IsZeroOneMatrix (M - N) := by
  intro x y
  rcases hN x y with hN0 | hN1
  · simpa [Matrix.sub_apply, hN0] using hM x y
  · simp [Matrix.sub_apply, hN1, himp x y hN1]

/-- Closure of matrix multiplication under `R`-linear spans from generator products. -/
lemma _root_.Matrix.mul_mem_span_of_gens {X Y Z R : Type*} [CommSemiring R] [Fintype Y]
    {S : Set (Matrix X Y R)} {T : Set (Matrix Y Z R)} {U : Submodule R (Matrix X Z R)}
    (h : ∀ A ∈ S, ∀ B ∈ T, A * B ∈ U) :
    ∀ A ∈ Submodule.span R S, ∀ B ∈ Submodule.span R T, A * B ∈ U := by
  intro A hA B hB
  refine Submodule.span_induction (p := fun A _ ↦ A * B ∈ U) ?_ ?_ ?_ ?_ hA
  · intro A₀ hA₀
    refine Submodule.span_induction (p := fun B _ ↦ A₀ * B ∈ U) ?_ ?_ ?_ ?_ hB
    · intro B₀ hB₀; exact h A₀ hA₀ B₀ hB₀
    · rw [Matrix.mul_zero]; exact U.zero_mem
    · intro B₁ B₂ _ _ h₁ h₂; rw [Matrix.mul_add]; exact U.add_mem h₁ h₂
    · intro c B₀ _ h₀; rw [Matrix.mul_smul]; exact U.smul_mem c h₀
  · rw [Matrix.zero_mul]; exact U.zero_mem
  · intro A₁ A₂ _ _ h₁ h₂; rw [Matrix.add_mul]; exact U.add_mem h₁ h₂
  · intro c A₀ _ h₀; rw [Matrix.smul_mul]; exact U.smul_mem c h₀

end ZeroOneAndSpanHelpers

section ReindexInvariance
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Simultaneous row-and-column reindexing preserves coherent algebras. -/
lemma isCoherentAlgebra_map_reindex (e : X ≃ Y) {W : Submodule ℝ (Matrix X X ℝ)}
    (hW : IsCoherentAlgebra W) :
    IsCoherentAlgebra (W.map (Matrix.reindexLinearEquiv ℝ ℝ e e).toLinearMap) where
  one_mem := ⟨1, hW.one_mem, by ext y₁ y₂; simp [Matrix.reindex_apply, Matrix.one_apply]⟩
  allOnes_mem := ⟨allOnes X ℝ, hW.allOnes_mem, by ext y₁ y₂; simp [Matrix.reindex_apply]⟩
  mul_mem := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A * B, hW.mul_mem A hA B hB, by simp [Matrix.coe_reindexLinearEquiv]⟩
  transpose_mem := by rintro _ ⟨A, hA, rfl⟩; exact ⟨Aᵀ, hW.transpose_mem A hA, rfl⟩
  hadamard_mem := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨Matrix.hadamard A B, hW.hadamard_mem A hA B hB, rfl⟩

/-- Graph isomorphisms transport coherent closures via matrix reindexing. -/
lemma graphCoherentClosure_map_iso {G : SimpleGraph X} {H : SimpleGraph Y}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    (graphCoherentClosure G).map (Matrix.reindexLinearEquiv ℝ ℝ φ.toEquiv φ.toEquiv).toLinearMap =
      graphCoherentClosure H := by
  let e := Matrix.reindexLinearEquiv ℝ ℝ φ.toEquiv φ.toEquiv
  have hadj : e (G.adjMatrix ℝ) = H.adjMatrix ℝ := by
    ext y₁ y₂
    simp only [e, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      SimpleGraph.adjMatrix_apply]
    have hiff : G.Adj (φ.toEquiv.symm y₁) (φ.toEquiv.symm y₂) ↔ H.Adj y₁ y₂ := φ.symm.map_rel_iff
    by_cases h : H.Adj y₁ y₂ <;> simp [hiff, h]
  have hle1 : graphCoherentClosure H ≤ (graphCoherentClosure G).map e.toLinearMap :=
    (graphCoherentClosure_le_iff H
      (isCoherentAlgebra_map_reindex φ.toEquiv (isCoherentAlgebra_graphCoherentClosure G))).mpr
      ⟨G.adjMatrix ℝ, adjMatrix_mem_graphCoherentClosure G, hadj⟩
  have hle2 : (graphCoherentClosure G).map e.toLinearMap ≤ graphCoherentClosure H := by
    have hcoh := isCoherentAlgebra_map_reindex φ.symm.toEquiv
      (isCoherentAlgebra_graphCoherentClosure H)
    have hG : graphCoherentClosure G ≤ (graphCoherentClosure H).map e.symm.toLinearMap :=
      (graphCoherentClosure_le_iff G hcoh).mpr
        ⟨H.adjMatrix ℝ, adjMatrix_mem_graphCoherentClosure H,
          by rw [← hadj]; exact e.symm_apply_apply _⟩
    rintro _ ⟨A, hA, rfl⟩; rcases hG hA with ⟨B, hB, hBA⟩; simpa [← hBA] using hB
  exact le_antisymm hle2 hle1

/-- Graph isomorphisms preserve coherent rank. -/
theorem _root_.SimpleGraph.Iso.coherentRank_eq {G : SimpleGraph X} {H : SimpleGraph Y}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) :
    coherentRank G = coherentRank H := by
  rw [coherentRank_def, coherentRank_def, ← graphCoherentClosure_map_iso φ]
  exact ((Matrix.reindexLinearEquiv ℝ ℝ φ.toEquiv φ.toEquiv).finrank_map_eq _).symm

end ReindexInvariance

/-! ### Standard Binary Basis and Real-to-Complex Association Scheme Bridge -/

section RealZeroOnePartition
variable {X I : Type*} [Fintype I]

private lemma exists_apply_eq_one_of_ne_zero_real {M : Matrix X X ℝ}
    (hzo : IsZeroOneMatrix M) (hne : M ≠ 0) : ∃ x y, M x y = 1 := by
  by_contra! hall; exact hne (Matrix.ext fun x y ↦ (hzo x y).resolve_right (hall x y))

/-- For a family of real $\{0, 1\}$-matrices summing to $J_X$, each position $(x, y)$ has entry
`1` in a unique matrix `B i`. -/
lemma existsUnique_apply_eq_one_of_sum_allOnes_real {B : I → Matrix X X ℝ}
    (hzo : ∀ i, IsZeroOneMatrix (B i)) (hsum : ∑ i, B i = allOnes X ℝ) (x y : X) :
    ∃! i, B i x y = 1 := by
  classical
  let s : Finset I := Finset.univ.filter fun i ↦ B i x y = 1
  have hval : ∀ i : I, B i x y = ((if i ∈ s then 1 else 0 : ℕ) : ℝ) := fun i ↦ by
    rcases hzo i x y with h0 | h1 <;> simp [s, *]
  have h1 : ((s.card : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by
    calc ((s.card : ℕ) : ℝ) = ∑ i : I, B i x y := by simp [hval]
      _ = ((1 : ℕ) : ℝ) := by simpa [Matrix.sum_apply] using congr_fun (congr_fun hsum x) y
  obtain ⟨i₁, hi₁⟩ := Finset.card_eq_one.mp (Nat.cast_injective h1)
  have hmem : ∀ j, B j x y = 1 ↔ j = i₁ := fun j ↦ by simpa [s] using Finset.ext_iff.mp hi₁ j
  exact ⟨i₁, (hmem i₁).mpr rfl, fun j hj ↦ (hmem j).mp hj⟩

/-- In a real $\{0, 1\}$-partition summing to $J_X$, `B i x y = 1` forces `B j x y = 0` for
`j ≠ i`. -/
lemma apply_eq_zero_of_ne_of_sum_allOnes_real {B : I → Matrix X X ℝ}
    (hzo : ∀ i, IsZeroOneMatrix (B i)) (hsum : ∑ i, B i = allOnes X ℝ) {i j : I} {x y : X}
    (hi : B i x y = 1) (hne : j ≠ i) : B j x y = 0 := by
  obtain ⟨_, _, hk⟩ := existsUnique_apply_eq_one_of_sum_allOnes_real hzo hsum x y
  exact (hzo j x y).resolve_right fun h1 ↦ hne ((hk j h1).trans (hk i hi).symm)

private lemma sum_smul_apply_of_apply_eq_one_real {B : I → Matrix X X ℝ}
    (hzo : ∀ i, IsZeroOneMatrix (B i)) (hsum : ∑ i, B i = allOnes X ℝ)
    (c : I → ℝ) {k : I} {x y : X} (hk : B k x y = 1) : (∑ m, c m • B m) x y = c k := by
  rw [Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [hk]
  · exact fun m _ hmk ↦ by simp [apply_eq_zero_of_ne_of_sum_allOnes_real hzo hsum hk hmk]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ k))

/-- Entrywise (Hadamard) orthogonality $B_i \circ B_j = \delta_{i, j} B_i$ for a real
$\{0, 1\}$-partition summing to $J_X$. -/
lemma hadamard_eq_of_sum_allOnes_real [DecidableEq I] {B : I → Matrix X X ℝ}
    (hzo : ∀ i, IsZeroOneMatrix (B i)) (hsum : ∑ i, B i = allOnes X ℝ) (i j : I) :
    Matrix.hadamard (B i) (B j) = if i = j then B i else 0 := Matrix.ext fun x y ↦ by
  by_cases hij : i = j
  · subst hij; simpa [Matrix.hadamard_apply] using (hzo i).mul_self_entry x y
  · simp only [hij, ↓reduceIte, Matrix.hadamard_apply, Matrix.zero_apply]
    rcases hzo i x y with h0 | h1
    · simp [h0]
    · simp [apply_eq_zero_of_ne_of_sum_allOnes_real hzo hsum h1 (Ne.symm hij)]

/-- Nonzero real $\{0, 1\}$-matrices summing to $J_X$ are $\mathbb{R}$-linearly independent. -/
lemma linearIndependent_of_sum_allOnes_real {B : I → Matrix X X ℝ}
    (hzo : ∀ i, IsZeroOneMatrix (B i)) (hne : ∀ i, B i ≠ 0) (hsum : ∑ i, B i = allOnes X ℝ) :
    LinearIndependent ℝ B := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero_real (hzo i) (hne i)
  have heval := congr_fun (congr_fun hc x) y
  rwa [sum_smul_apply_of_apply_eq_one_real hzo hsum c hxy, Matrix.zero_apply] at heval

end RealZeroOnePartition

section CoherentBasis
variable {X I J : Type*} [DecidableEq X] [Fintype I] [Fintype J]

/-- A family $B = (B_i)_{i \in I}$ of real matrices is a *standard coherent basis* of a subspace
$W \le \mathrm{Mat}_{X \times X}(\mathbb{R})$ if the $B_i$ are nonzero $\{0, 1\}$-matrices
summing to $J_X$, closed under transposition, spanning $W$, and each $B_i$ is either diagonal or
off-diagonal. -/
structure IsCoherentBasis (W : Submodule ℝ (Matrix X X ℝ)) (B : I → Matrix X X ℝ) : Prop where
  /-- Every basis matrix is a $\{0, 1\}$-matrix. -/
  isZeroOne : ∀ i, IsZeroOneMatrix (B i)
  /-- Every basis matrix is nonzero. -/
  ne_zero : ∀ i, B i ≠ 0
  /-- The basis matrices sum to the all-ones matrix $J_X$. -/
  sum_eq_allOnes : ∑ i, B i = allOnes X ℝ
  /-- The set of basis matrices is closed under transposition. -/
  transpose_closed : ∀ i, ∃ j, (B i)ᵀ = B j
  /-- The basis matrices span $W$ over $\mathbb{R}$. -/
  span_eq : Submodule.span ℝ (Set.range B) = W
  /-- Each basis matrix is supported either on the diagonal or off the diagonal. -/
  diag_split : ∀ i, Matrix.hadamard (B i) 1 = B i ∨ Matrix.hadamard (B i) 1 = 0

namespace IsCoherentBasis
variable {W : Submodule ℝ (Matrix X X ℝ)} {B : I → Matrix X X ℝ}

/-- Every standard coherent basis is $\mathbb{R}$-linearly independent. -/
lemma linearIndependent (hB : IsCoherentBasis W B) : LinearIndependent ℝ B :=
  linearIndependent_of_sum_allOnes_real hB.isZeroOne hB.ne_zero hB.sum_eq_allOnes
/-- The indexing map of a standard coherent basis is injective. -/
lemma injective (hB : IsCoherentBasis W B) : Function.Injective B := hB.linearIndependent.injective
/-- Each basis element `B i` lies in `W`. -/
lemma mem (hB : IsCoherentBasis W B) (i : I) : B i ∈ W :=
  hB.span_eq ▸ Submodule.subset_span ⟨i, rfl⟩
/-- Entrywise Hadamard orthogonality $B_i \circ B_j = \delta_{i, j} B_i$ for a coherent basis. -/
lemma hadamard_eq [DecidableEq I] (hB : IsCoherentBasis W B) (i j : I) :
    Matrix.hadamard (B i) (B j) = if i = j then B i else 0 :=
  hadamard_eq_of_sum_allOnes_real hB.isZeroOne hB.sum_eq_allOnes i j
/-- The real dimension of a subspace with a standard coherent basis equals $|I|$. -/
lemma finrank_eq (hB : IsCoherentBasis W B) : Module.finrank ℝ W = Fintype.card I := by
  rw [← hB.span_eq, finrank_span_eq_card hB.linearIndependent]

/-- Any subspace spanned by a standard coherent basis is closed under the Hadamard product. -/
lemma hadamard_closed (hB : IsCoherentBasis W B) {M N : Matrix X X ℝ} (hM : M ∈ W) (hN : N ∈ W) :
    Matrix.hadamard M N ∈ W := by
  classical
  rw [← hB.span_eq, Submodule.mem_span_range_iff_exists_fun] at hM hN ⊢
  obtain ⟨c, rfl⟩ := hM; obtain ⟨d, rfl⟩ := hN
  refine ⟨fun i ↦ c i * d i, ?_⟩
  rw [hadamard_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hadamard_sum_right, Finset.sum_eq_single i]
  · simp [Matrix.smul_hadamard, Matrix.hadamard_smul, hB.hadamard_eq, smul_smul, mul_comm]
  · intro j _ hji; simp [Matrix.smul_hadamard, Matrix.hadamard_smul, hB.hadamard_eq, Ne.symm hji]
  · exact fun habs ↦ False.elim (habs (Finset.mem_univ i))

/-- A subspace with a standard coherent basis closed under basis products is a coherent algebra. -/
lemma isCoherentAlgebra_of_mul_closed [Fintype X] (hB : IsCoherentBasis W B)
    (hmul : ∀ i j, B i * B j ∈ W) : IsCoherentAlgebra W where
  one_mem := by
    have h1 : (1 : Matrix X X ℝ) = ∑ i, Matrix.hadamard (B i) 1 := by
      rw [← hadamard_sum_left, hB.sum_eq_allOnes, allOnes_hadamard]
    rw [h1]
    exact W.sum_mem fun i _ ↦ (hB.diag_split i).elim (fun h ↦ h.symm ▸ hB.mem i)
      (fun h ↦ h.symm ▸ W.zero_mem)
  allOnes_mem := hB.sum_eq_allOnes ▸ W.sum_mem fun i _ ↦ hB.mem i
  mul_mem M hM N hN := by
    rw [← hB.span_eq, Submodule.mem_span_range_iff_exists_fun] at hM hN
    obtain ⟨c, rfl⟩ := hM; obtain ⟨d, rfl⟩ := hN
    rw [Finset.sum_mul]; refine W.sum_mem fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact W.sum_mem fun j _ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul]; exact W.smul_mem _ (W.smul_mem _ (hmul i j))
  transpose_mem M hM := by
    rw [← hB.span_eq, Submodule.mem_span_range_iff_exists_fun] at hM
    obtain ⟨c, rfl⟩ := hM; rw [Matrix.transpose_sum]
    exact W.sum_mem fun i _ ↦ by
      rw [Matrix.transpose_smul]; obtain ⟨j, hj⟩ := hB.transpose_closed i
      exact W.smul_mem _ (hj ▸ hB.mem j)
  hadamard_mem _ hM _ hN := hB.hadamard_closed hM hN

/-- Reindexing a standard coherent basis along a bijection preserves `IsCoherentBasis`. -/
lemma reindex (hB : IsCoherentBasis W B) (e : J ≃ I) : IsCoherentBasis W (B ∘ e) where
  isZeroOne j := hB.isZeroOne (e j)
  ne_zero j := hB.ne_zero (e j)
  sum_eq_allOnes := by
    simpa [Function.comp_apply] using (Equiv.sum_comp e B).trans hB.sum_eq_allOnes
  transpose_closed j := let ⟨i', hi'⟩ := hB.transpose_closed (e j)
    ⟨e.symm i', by simp [Function.comp_apply, hi']⟩
  span_eq := by rw [Set.range_comp, e.range_eq_univ, Set.image_univ, hB.span_eq]
  diag_split j := hB.diag_split (e j)

private lemma range_subset {C : J → Matrix X X ℝ} (hB : IsCoherentBasis W B)
    (hC : IsCoherentBasis W C) : Set.range B ⊆ Set.range C := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_apply_eq_one_of_ne_zero_real (hB.isZeroOne i) (hB.ne_zero i)
  obtain ⟨j, hj₀, _⟩ := existsUnique_apply_eq_one_of_sum_allOnes_real
    hC.isZeroOne hC.sum_eq_allOnes x₀ y₀
  have hBi : B i ∈ Submodule.span ℝ (Set.range C) := hC.span_eq.symm ▸ hB.mem i
  rw [Submodule.mem_span_range_iff_exists_fun] at hBi; obtain ⟨c, hc⟩ := hBi
  have hcj : c j = 1 := by
    have hev := congr_fun (congr_fun hc x₀) y₀
    rwa [sum_smul_apply_of_apply_eq_one_real hC.isZeroOne hC.sum_eq_allOnes c hj₀, hxy₀] at hev
  have hCj : C j ∈ Submodule.span ℝ (Set.range B) := hB.span_eq.symm ▸ hC.mem j
  rw [Submodule.mem_span_range_iff_exists_fun] at hCj; obtain ⟨d, hd⟩ := hCj
  have hdi : d i = 1 := by
    have hev := congr_fun (congr_fun hd x₀) y₀
    rwa [sum_smul_apply_of_apply_eq_one_real hB.isZeroOne hB.sum_eq_allOnes d hxy₀, hj₀] at hev
  refine ⟨j, Matrix.ext fun x y ↦ ?_⟩
  rcases hB.isZeroOne i x y with h10 | h11 <;> rcases hC.isZeroOne j x y with h20 | h21
  · exact h20.trans h10.symm
  · exfalso; have hev := congr_fun (congr_fun hc x) y
    rw [sum_smul_apply_of_apply_eq_one_real hC.isZeroOne hC.sum_eq_allOnes c h21, hcj, h10] at hev
    exact one_ne_zero hev
  · exfalso; have hev := congr_fun (congr_fun hd x) y
    rw [sum_smul_apply_of_apply_eq_one_real hB.isZeroOne hB.sum_eq_allOnes d h11, hdi, h20] at hev
    exact one_ne_zero hev
  · exact h21.trans h11.symm

/-- Uniqueness of the standard coherent basis: any two standard coherent bases of the same subspace
$W$ have the exact same set of basis matrices. -/
theorem range_eq {C : J → Matrix X X ℝ} (hB : IsCoherentBasis W B)
    (hC : IsCoherentBasis W C) : Set.range B = Set.range C :=
  Set.Subset.antisymm (hB.range_subset hC) (hC.range_subset hB)

end IsCoherentBasis

/-- A real symmetric association scheme family $A : I \to \mathrm{Mat}_{X \times X}(\mathbb{R})$
with $A_{i_0} = I_X$ forms a standard coherent basis of its real linear span. -/
lemma isCoherentBasis_of_real_scheme {i₀ : I} {A : I → Matrix X X ℝ}
    (hi₀ : A i₀ = 1) (hzo : ∀ i, IsZeroOneMatrix (A i)) (hne : ∀ i, A i ≠ 0)
    (hsum : ∑ i, A i = allOnes X ℝ) (hsym : ∀ i, (A i)ᵀ = A i) :
    IsCoherentBasis (Submodule.span ℝ (Set.range A)) A where
  isZeroOne := hzo; ne_zero := hne; sum_eq_allOnes := hsum
  transpose_closed i := ⟨i, hsym i⟩; span_eq := rfl
  diag_split i := by
    by_cases hi : i = i₀
    · left; subst hi; rw [hi₀]; ext x y; by_cases h : x = y <;> simp [Matrix.one_apply, h]
    · right; ext x y; simp only [Matrix.hadamard_apply, Matrix.zero_apply]
      by_cases hxy : x = y
      · subst hxy
        have hi₀x : A i₀ x x = 1 := by rw [hi₀, Matrix.one_apply_eq]
        rw [apply_eq_zero_of_ne_of_sum_allOnes_real hzo hsum hi₀x hi, zero_mul]
      · simp [Matrix.one_apply_ne hxy]

/-- The real linear span of a real symmetric association scheme is a coherent algebra. -/
lemma isCoherentAlgebra_of_real_scheme [Fintype X] {i₀ : I} {A : I → Matrix X X ℝ}
    (hi₀ : A i₀ = 1) (hzo : ∀ i, IsZeroOneMatrix (A i)) (hne : ∀ i, A i ≠ 0)
    (hsum : ∑ i, A i = allOnes X ℝ) (hsym : ∀ i, (A i)ᵀ = A i)
    (hmul : ∀ i j, A i * A j ∈ Submodule.span ℝ (Set.range A)) :
    IsCoherentAlgebra (Submodule.span ℝ (Set.range A)) :=
  (isCoherentBasis_of_real_scheme hi₀ hzo hne hsum hsym).isCoherentAlgebra_of_mul_closed hmul

/-- Real-to-complex bridge: complexifying a real symmetric association scheme yields a complex
`IsSymmAssociationScheme`. -/
theorem isSymmAssociationScheme_of_real [Fintype X] {i₀ : I} {A : I → Matrix X X ℝ}
    (hi₀ : A i₀ = 1) (hzo : ∀ i, IsZeroOneMatrix (A i)) (hne : ∀ i, A i ≠ 0)
    (hsum : ∑ i, A i = allOnes X ℝ) (hsym : ∀ i, (A i)ᵀ = A i)
    (hmul : ∀ i j, A i * A j ∈ Submodule.span ℝ (Set.range A)) :
    IsSymmAssociationScheme i₀ (fun i ↦ (A i).map Complex.ofRealHom) := by
  refine ⟨⟨fun i x y ↦ ?_, fun i h0 ↦ hne i ?_, ?_, ?_, fun i ↦ ⟨i, ?_⟩, fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · rcases hzo i x y with h | h <;> simp [Matrix.map_apply, h]
  · ext x y; simpa [Matrix.map_apply] using congr_fun (congr_fun h0 x) y
  · dsimp only; rw [hi₀]; exact Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)
  · ext x y
    simpa [Matrix.sum_apply, Matrix.map_apply, map_sum] using
      congrArg Complex.ofRealHom (congr_fun (congr_fun hsum x) y)
  · rw [← Matrix.transpose_map, hsym i]
  · have hmem := hmul i j; rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun k ↦ (c k : ℂ), Matrix.ext fun x y ↦ ?_⟩
    simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      map_sum, map_mul, smul_eq_mul] using
        (congrArg Complex.ofRealHom (congr_fun (congr_fun hc x) y)).symm
  · rw [Matrix.IsSymm, ← Matrix.transpose_map, hsym i]

end CoherentBasis

/-! ### Fibres, Coherent Type, and Strongly Regular Designs -/

section FibresAndType
variable {X F : Type*} [DecidableEq X] [DecidableEq F]

/-- The diagonal projection matrix $\Delta_a \in \mathrm{Mat}_{X \times X}(\mathbb{R})$ of the
fibre $f^{-1}(a)$ for a fibre labelling $f : X \to F$. -/
def fibreDiag (f : X → F) (a : F) : Matrix X X ℝ :=
  Matrix.diagonal fun x ↦ if f x = a then 1 else 0
/-- Definitional unfolding of `AssociationScheme.fibreDiag`. -/
lemma fibreDiag_def (f : X → F) (a : F) :
    fibreDiag f a = Matrix.diagonal fun x ↦ if f x = a then 1 else 0 := rfl
@[simp, grind =] lemma fibreDiag_apply (f : X → F) (a : F) (x y : X) :
    fibreDiag f a x y = if x = y then (if f x = a then 1 else 0) else 0 := by
  by_cases h : x = y <;> simp [fibreDiag, h]
@[simp] lemma fibreDiag_mul_self [Fintype X] (f : X → F) (a : F) :
    fibreDiag f a * fibreDiag f a = fibreDiag f a := by
  ext x y; simp only [fibreDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp
/-- Distinct fibre diagonal matrices are mutually orthogonal. -/
lemma fibreDiag_mul_of_ne [Fintype X] (f : X → F) {a b : F} (hab : a ≠ b) :
    fibreDiag f a * fibreDiag f b = 0 := by
  ext x y; simp only [fibreDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.zero_apply]
  split_ifs with _ hfa hfb
  · exact False.elim (hab (hfa.symm.trans hfb))
  · simp
  · simp
  · simp
  · rfl
/-- The fibre diagonal matrices sum to the identity matrix $I_X$. -/
lemma sum_fibreDiag_eq_one [Fintype F] (f : X → F) : ∑ a : F, fibreDiag f a = 1 := by
  ext x y; rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; rw [Finset.sum_eq_single (f x)]
    · simp
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp [hxy]
@[simp] lemma transpose_fibreDiag (f : X → F) (a : F) : (fibreDiag f a)ᵀ = fibreDiag f a := by
  ext x y; by_cases h : x = y <;> simp [h, eq_comm]
lemma isZeroOneMatrix_fibreDiag (f : X → F) (a : F) : IsZeroOneMatrix (fibreDiag f a) := by
  intro x y; by_cases hxy : x = y
  · subst hxy; by_cases hfx : f x = a <;> simp [hfx]
  · simp [hxy]

private lemma fibreDiag_mul_eq_unique [Fintype X] {f : X → F} {M : Matrix X X ℝ}
    (hzo : IsZeroOneMatrix M) (hne : M ≠ 0) {a₁ b₁ a₂ b₂ : F}
    (h1 : fibreDiag f a₁ * M * fibreDiag f b₁ = M)
    (h2 : fibreDiag f a₂ * M * fibreDiag f b₂ = M) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨x, y, hxy⟩ := exists_apply_eq_one_of_ne_zero_real hzo hne
  have heval : ∀ a b, fibreDiag f a * M * fibreDiag f b = M → f x = a ∧ f y = b := fun a b hab ↦ by
    have h := congr_fun (congr_fun hab x) y
    simp only [fibreDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, hxy] at h
    by_cases hfx : f x = a <;> by_cases hfy : f y = b <;> simp [hfx, hfy] at h ⊢
  obtain ⟨ha1, hb1⟩ := heval a₁ b₁ h1; obtain ⟨ha2, hb2⟩ := heval a₂ b₂ h2
  exact ⟨ha1.symm.trans ha2, hb1.symm.trans hb2⟩

/-- A coherent algebra $W$ has *coherent type* $T \in \mathrm{Mat}_{F \times F}(\mathbb{N})$ if
it admits a standard coherent basis whose diagonal basis elements are the fibre projections
$\Delta_a$ ($a \in F$), every basis element is supported in a single fibre block $(a, b)$, and
exactly $T_{a, b}$ basis elements lie in block $(a, b)$. -/
structure HasCoherentType [Fintype X] [Fintype F]
    (W : Submodule ℝ (Matrix X X ℝ)) (T : Matrix F F ℕ) : Prop where
  /-- $W$ is a coherent algebra. -/
  isCoherent : IsCoherentAlgebra W
  /-- Existence of a fibre-compatible standard coherent basis of type $T$. -/
  exists_basis : ∃ (B : Fin (Module.finrank ℝ W) → Matrix X X ℝ) (f : X → F),
    IsCoherentBasis W B ∧ (∀ a : F, ∃ i, B i = fibreDiag f a) ∧
    (∀ i, ∃ a b : F, fibreDiag f a * B i * fibreDiag f b = B i) ∧
    (∀ a b : F, (Finset.univ.filter fun i ↦
      fibreDiag f a * B i * fibreDiag f b = B i).card = T a b)

/-- The dimension of a coherent algebra of type $T$ equals the sum of all entries of $T$. -/
lemma HasCoherentType.finrank_eq [Fintype X] [Fintype F] {W : Submodule ℝ (Matrix X X ℝ)}
    {T : Matrix F F ℕ} (hT : HasCoherentType W T) :
    Module.finrank ℝ W = ∑ a : F, ∑ b : F, T a b := by
  obtain ⟨B, f, hB, _, hblk, hcard⟩ := hT.exists_basis
  have hsum_prod : (∑ p : F × F, (Finset.univ.filter fun i ↦
      fibreDiag f p.1 * B i * fibreDiag f p.2 = B i).card) =
      (Finset.univ : Finset (Fin (Module.finrank ℝ W))).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      obtain ⟨a, b, hab⟩ := hblk i; exact ⟨(a, b), hab⟩
    · intro p _ q _ hpq; change Disjoint _ _; rw [Finset.disjoint_left]
      intro i hp hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      obtain ⟨h1, h2⟩ := fibreDiag_mul_eq_unique (hB.isZeroOne i) (hB.ne_zero i) hp hq
      exact hpq (Prod.ext h1 h2)
  rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type] at hsum_prod
  rw [← hsum_prod]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hcard a b

/-- Construct `HasCoherentType W T` from any finite-indexed standard coherent basis compatible with
a fibre labelling $f : X \to F$. -/
lemma HasCoherentType.of_coherentBasis [Fintype X] [Fintype F] {I : Type*} [Fintype I]
    {W : Submodule ℝ (Matrix X X ℝ)} {T : Matrix F F ℕ} (hW : IsCoherentAlgebra W)
    {B : I → Matrix X X ℝ} (f : X → F) (hB : IsCoherentBasis W B)
    (hfib : ∀ a : F, ∃ i : I, B i = fibreDiag f a)
    (hblk : ∀ i : I, ∃ a b : F, fibreDiag f a * B i * fibreDiag f b = B i)
    (hcard : ∀ a b : F, (Finset.univ.filter fun i : I ↦
      fibreDiag f a * B i * fibreDiag f b = B i).card = T a b) : HasCoherentType W T := by
  refine ⟨hW, ?_⟩
  let e : Fin (Module.finrank ℝ W) ≃ I :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hB.finrank_eq])
  refine ⟨B ∘ e, f, hB.reindex e, fun a ↦ ?_, fun i ↦ hblk (e i), fun a b ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hfib a; exact ⟨e.symm i, by simp [Function.comp_apply, hi]⟩
  · rw [← hcard a b]
    refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ by simpa [Function.comp_apply] using hi)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, by simpa [Function.comp_apply] using hj, e.apply_symm_apply j⟩)

/-- A coherent algebra $W$ on $X$ is a *strongly regular design* (in Higman's sense) if it has
two fibres of coherent type $\begin{psmallmatrix} 3 & 2 \\ 2 & 3 \end{psmallmatrix}$ and all
diagonal-fibre basis matrices are symmetric. -/
def IsStronglyRegularDesign [Fintype X] (W : Submodule ℝ (Matrix X X ℝ)) : Prop :=
  IsCoherentAlgebra W ∧ ∃ (B : Fin 10 → Matrix X X ℝ) (f : X → Fin 2),
    IsCoherentBasis W B ∧ (∀ a : Fin 2, ∃ i, B i = fibreDiag f a) ∧
    (∀ i, ∃ a b : Fin 2, fibreDiag f a * B i * fibreDiag f b = B i) ∧
    (∀ a b : Fin 2, (Finset.univ.filter fun i ↦
      fibreDiag f a * B i * fibreDiag f b = B i).card = if a = b then 3 else 2) ∧
    (∀ i a, fibreDiag f a * B i * fibreDiag f a = B i → (B i)ᵀ = B i)
/-- Definitional unfolding of `AssociationScheme.IsStronglyRegularDesign`. -/
lemma isStronglyRegularDesign_def [Fintype X] (W : Submodule ℝ (Matrix X X ℝ)) :
    IsStronglyRegularDesign W = (IsCoherentAlgebra W ∧
      ∃ (B : Fin 10 → Matrix X X ℝ) (f : X → Fin 2),
        IsCoherentBasis W B ∧ (∀ a : Fin 2, ∃ i, B i = fibreDiag f a) ∧
        (∀ i, ∃ a b : Fin 2, fibreDiag f a * B i * fibreDiag f b = B i) ∧
        (∀ a b : Fin 2, (Finset.univ.filter fun i ↦
          fibreDiag f a * B i * fibreDiag f b = B i).card = if a = b then 3 else 2) ∧
        (∀ i a, fibreDiag f a * B i * fibreDiag f a = B i → (B i)ᵀ = B i)) := rfl
/-- Characterization of `AssociationScheme.IsStronglyRegularDesign`. -/
lemma isStronglyRegularDesign_iff [Fintype X] {W : Submodule ℝ (Matrix X X ℝ)} :
    IsStronglyRegularDesign W ↔ IsCoherentAlgebra W ∧
      ∃ (B : Fin 10 → Matrix X X ℝ) (f : X → Fin 2),
        IsCoherentBasis W B ∧ (∀ a : Fin 2, ∃ i, B i = fibreDiag f a) ∧
        (∀ i, ∃ a b : Fin 2, fibreDiag f a * B i * fibreDiag f b = B i) ∧
        (∀ a b : Fin 2, (Finset.univ.filter fun i ↦
          fibreDiag f a * B i * fibreDiag f b = B i).card = if a = b then 3 else 2) ∧
        (∀ i a, fibreDiag f a * B i * fibreDiag f a = B i → (B i)ᵀ = B i) := Iff.rfl

/-- Every strongly regular design has coherent type `![![3, 2], ![2, 3]]`. -/
lemma IsStronglyRegularDesign.hasCoherentType [Fintype X] {W : Submodule ℝ (Matrix X X ℝ)}
    (h : IsStronglyRegularDesign W) :
    HasCoherentType W (![![3, 2], ![2, 3]] : Matrix (Fin 2) (Fin 2) ℕ) := by
  obtain ⟨hW, B, f, hB, hfib, hblk, hcard, _⟩ := h
  refine HasCoherentType.of_coherentBasis hW f hB hfib hblk fun a b ↦ ?_
  rw [hcard a b]; fin_cases a <;> fin_cases b <;> rfl

/-- Every strongly regular design has real dimension $10$. -/
lemma IsStronglyRegularDesign.finrank_eq [Fintype X] {W : Submodule ℝ (Matrix X X ℝ)}
    (h : IsStronglyRegularDesign W) : Module.finrank ℝ W = 10 := by
  rw [h.hasCoherentType.finrank_eq]; decide

end FibresAndType

/-! ### Coherent Rank of Complete, Multipartite, Strongly Regular, and Biregular Graphs -/

section SpecialGraphCoherentRank

private lemma allOnes_mul_allOnes {X : Type*} [Fintype X] :
    allOnes X ℝ * allOnes X ℝ = (Fintype.card X : ℝ) • allOnes X ℝ := by
  ext x y; simp [Matrix.mul_apply]

private lemma isCoherentBasis_three {X : Type*} [DecidableEq X]
    (G : SimpleGraph X) [DecidableRel G.Adj]
    (hedge : ∃ x y, G.Adj x y) (hnon : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) :
    IsCoherentBasis
      (Submodule.span ℝ ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} : Set (Matrix X X ℝ)))
      ![1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ] := by
  have hrange : Set.range ![1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ] =
      {1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} := by
    ext M; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  rw [← hrange]
  refine isCoherentBasis_of_real_scheme (i₀ := (0 : Fin 3)) rfl (fun i ↦ ?_) (fun i ↦ ?_)
    (by simp [Fin.sum_univ_three]) (fun i ↦ by fin_cases i <;> simp)
  · fin_cases i
    · exact IsZeroOneMatrix.one
    · intro x y; by_cases h : G.Adj x y <;> simp [SimpleGraph.adjMatrix_apply, h]
    · intro x y; by_cases hxy : x = y
      · subst hxy; simp [SimpleGraph.adjMatrix_apply]
      · by_cases h : G.Adj x y <;>
          simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply_ne hxy, h]
  · fin_cases i
    · obtain ⟨x, _, _⟩ := hedge; intro h0; have := congr_fun (congr_fun h0 x) x; simp at this
    · obtain ⟨x, y, hxy⟩ := hedge; intro h0; have := congr_fun (congr_fun h0 x) y
      simp [SimpleGraph.adjMatrix_apply, hxy] at this
    · obtain ⟨x, y, hxy, hna⟩ := hnon; intro h0; have := congr_fun (congr_fun h0 x) y
      simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply_ne hxy, hna] at this

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Every nontrivial complete graph $K_n$ ($n \ge 2$) has coherent rank $2$. -/
theorem coherentRank_top_eq_two [Nontrivial X] : coherentRank (⊤ : SimpleGraph X) = 2 := by
  let A : Matrix X X ℝ := (⊤ : SimpleGraph X).adjMatrix ℝ
  have hA : A = allOnes X ℝ - 1 := by ext x y; by_cases h : x = y <;> simp [A, h]
  let B : Fin 2 → Matrix X X ℝ := ![1, A]; let W := Submodule.span ℝ (Set.range B)
  have hB : IsCoherentBasis W B :=
    isCoherentBasis_of_real_scheme (i₀ := (0 : Fin 2)) rfl
      (fun i ↦ by fin_cases i; · exact IsZeroOneMatrix.one
                  · intro x y; by_cases h : x = y <;> simp [B, hA, h])
      (fun i ↦ by
        fin_cases i
        · obtain ⟨x⟩ := ‹Nontrivial X›.to_nonempty
          intro h0; have := congr_fun (congr_fun h0 x) x; simp [B] at this
        · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
          intro h0; have := congr_fun (congr_fun h0 x) y
          simp [B, hA, Matrix.one_apply_ne hxy] at this)
      (by simp [B, Fin.sum_univ_two, hA]) (fun i ↦ by fin_cases i <;> simp [B, hA])
  have hW : IsCoherentAlgebra W := hB.isCoherentAlgebra_of_mul_closed fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [B]
    · rw [mul_one]; exact hB.mem 0
    · rw [one_mul]; exact hB.mem 1
    · rw [mul_one]; exact hB.mem 1
    · have hsq : A * A = ((Fintype.card X : ℝ) - 1) • (1 : Matrix X X ℝ) +
          ((Fintype.card X : ℝ) - 2) • A := by
        rw [hA, sub_mul, mul_sub, mul_sub, allOnes_mul_allOnes]
        ext x y; by_cases h : x = y <;> simp [h]; ring
      simpa [B, hsq] using W.add_mem (W.smul_mem _ (hB.mem 0)) (W.smul_mem _ (hB.mem 1))
  have hle2 : W ≤ graphCoherentClosure (⊤ : SimpleGraph X) := by
    rw [← hB.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact (isCoherentAlgebra_graphCoherentClosure _).one_mem
    · exact adjMatrix_mem_graphCoherentClosure _
  rw [coherentRank_def, le_antisymm ((graphCoherentClosure_le_iff _ hW).mpr (hB.mem 1)) hle2,
    hB.finrank_eq, Fintype.card_fin]

/-- Any simple graph with at least one edge and at least one non-edge between distinct vertices has
coherent rank at least $3$. -/
lemma coherentRank_ge_three (G : SimpleGraph X) [DecidableRel G.Adj]
    (hedge : ∃ x y, G.Adj x y) (hnon : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) : 3 ≤ coherentRank G := by
  have hB := isCoherentBasis_three G hedge hnon
  have hle : Submodule.span ℝ ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} :
      Set (Matrix X X ℝ)) ≤ graphCoherentClosure G := by
    rw [Submodule.span_le]; have hW := isCoherentAlgebra_graphCoherentClosure G
    rintro M (rfl | rfl | rfl)
    · exact hW.one_mem
    · exact adjMatrix_mem_graphCoherentClosure G
    · exact (graphCoherentClosure G).sub_mem
        ((graphCoherentClosure G).sub_mem hW.allOnes_mem hW.one_mem)
        (adjMatrix_mem_graphCoherentClosure G)
  have hdim : Module.finrank ℝ (Submodule.span ℝ ({1, G.adjMatrix ℝ,
      allOnes X ℝ - 1 - G.adjMatrix ℝ} : Set (Matrix X X ℝ))) = 3 := by simpa using hB.finrank_eq
  rw [coherentRank_def, ← hdim]; exact Submodule.finrank_mono hle

private lemma graphCoherentClosure_and_rank_eq_three (G : SimpleGraph X) [DecidableRel G.Adj]
    (hedge : ∃ x y, G.Adj x y) (hnon : ∃ x y, x ≠ y ∧ ¬ G.Adj x y)
    (hmul_AA : G.adjMatrix ℝ * G.adjMatrix ℝ ∈
      Submodule.span ℝ ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} : Set (Matrix X X ℝ)))
    (hmul_AJ : G.adjMatrix ℝ * allOnes X ℝ ∈
      Submodule.span ℝ ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} : Set (Matrix X X ℝ))) :
    graphCoherentClosure G =
      Submodule.span ℝ ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} :
        Set (Matrix X X ℝ)) ∧ coherentRank G = 3 := by
  let A := G.adjMatrix ℝ; let C := allOnes X ℝ - 1 - A
  let B : Fin 3 → Matrix X X ℝ := ![1, A, C]
  let W := Submodule.span ℝ ({1, A, C} : Set (Matrix X X ℝ))
  have hB : IsCoherentBasis W B := isCoherentBasis_three G hedge hnon
  have h1W : (1 : Matrix X X ℝ) ∈ W := hB.mem 0
  have hAW : A ∈ W := hB.mem 1; have hCW : C ∈ W := hB.mem 2
  have hJW : allOnes X ℝ ∈ W := hB.sum_eq_allOnes ▸ W.sum_mem fun i _ ↦ hB.mem i
  have hJA : allOnes X ℝ * A ∈ W := by
    have htr : ∀ M ∈ W, Mᵀ ∈ W := fun M hM ↦ by
      rw [← hB.span_eq, Submodule.mem_span_range_iff_exists_fun] at hM; obtain ⟨c, rfl⟩ := hM
      rw [Matrix.transpose_sum]
      exact W.sum_mem fun i _ ↦ by
        rw [Matrix.transpose_smul]; obtain ⟨j, hj⟩ := hB.transpose_closed i
        exact W.smul_mem _ (hj ▸ hB.mem j)
    have h := htr (A * allOnes X ℝ) hmul_AJ
    rwa [Matrix.transpose_mul, transpose_allOnes, SimpleGraph.transpose_adjMatrix] at h
  have hJJ : allOnes X ℝ * allOnes X ℝ ∈ W := by rw [allOnes_mul_allOnes]; exact W.smul_mem _ hJW
  have hAC : A * C ∈ W := by
    rw [show A * C = A * allOnes X ℝ - A - A * A by simp [C, mul_sub]]
    exact W.sub_mem (W.sub_mem hmul_AJ hAW) hmul_AA
  have hCA : C * A ∈ W := by
    rw [show C * A = allOnes X ℝ * A - A - A * A by simp [C, sub_mul]]
    exact W.sub_mem (W.sub_mem hJA hAW) hmul_AA
  have hCJ : C * allOnes X ℝ ∈ W := by
    rw [show C * allOnes X ℝ = allOnes X ℝ * allOnes X ℝ - allOnes X ℝ - A * allOnes X ℝ by
      simp [C, sub_mul]]
    exact W.sub_mem (W.sub_mem hJJ hJW) hmul_AJ
  have hCC : C * C ∈ W := by
    rw [show C * C = C * allOnes X ℝ - C - C * A by simp [C, mul_sub]]
    exact W.sub_mem (W.sub_mem hCJ hCW) hCA
  have hW : IsCoherentAlgebra W := hB.isCoherentAlgebra_of_mul_closed fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [B]
    all_goals try simp only [one_mul, mul_one]
    all_goals assumption
  have hdimW : Module.finrank ℝ W = 3 := by simpa using hB.finrank_eq
  have hcl : graphCoherentClosure G = W :=
    graphCoherentClosure_eq_of_le_finrank hW hAW (hdimW.symm ▸ coherentRank_ge_three G hedge hnon)
  exact ⟨hcl, by rw [coherentRank_def, hcl, hdimW]⟩

private lemma completeMultipartite_closure_and_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : X → ι) (hm : 2 ≤ Fintype.card ι) {n : ℕ} (hn : 2 ≤ n)
    (hcard : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n)
    (G : SimpleGraph X) [DecidableRel G.Adj] (hG : ∀ x y : X, G.Adj x y ↔ g x ≠ g y) :
    graphCoherentClosure G = Submodule.span ℝ ({1,
        (Matrix.of fun x y : X ↦ if g x = g y then (1 : ℝ) else 0) - 1,
        allOnes X ℝ - Matrix.of fun x y : X ↦ if g x = g y then (1 : ℝ) else 0} :
        Set (Matrix X X ℝ)) ∧ coherentRank G = 3 := by
  let H : Matrix X X ℝ := Matrix.of fun x y ↦ if g x = g y then 1 else 0
  have hA : G.adjMatrix ℝ = allOnes X ℝ - H := by
    ext x y; by_cases h : g x = g y <;> simp [H, SimpleGraph.adjMatrix_apply, hG, h]
  have hC : allOnes X ℝ - 1 - G.adjMatrix ℝ = H - 1 := by rw [hA]; abel
  have hset : ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} : Set (Matrix X X ℝ)) =
      {1, H - 1, allOnes X ℝ - H} := by rw [hC, hA]; ext M; simp [or_comm]
  have hι : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₁, i₂, hi₁₂⟩ := exists_pair_ne ι
  obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := Finset.one_lt_card.mp (by rw [hcard i₁]; omega)
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by rw [hcard i₂]; omega)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂ hy₁
  have hedge : ∃ x y, G.Adj x y := ⟨x₁, y₁, (hG x₁ y₁).mpr (by rw [hx₁, hy₁]; exact hi₁₂)⟩
  have hnon : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := ⟨x₁, x₂, hx₁₂, by rw [hG, not_not, hx₁, hx₂]⟩
  have hHH : H * H = (n : ℝ) • H := by
    ext x y; rw [Matrix.mul_apply, Matrix.smul_apply]
    by_cases hxy : g x = g y
    · have hterm : ∀ z : X, H x z * H z y = if g z = g y then 1 else 0 := fun z ↦ by
        by_cases hz : g z = g y <;> simp [H, hxy, hz]
      simp_rw [hterm]; simp [H, hxy, hcard (g y)]
    · have hterm : ∀ z : X, H x z * H z y = 0 := fun z ↦ by
        by_cases hz : g x = g z
        · simp [H, hz, show g z ≠ g y by rwa [← hz]]
        · simp [H, hz]
      simp_rw [hterm]; simp [H, hxy]
  have hHJ : H * allOnes X ℝ = (n : ℝ) • allOnes X ℝ := by
    ext x y; rw [Matrix.mul_apply, Matrix.smul_apply]
    have hterm : ∀ z : X, H x z * allOnes X ℝ z y = if g z = g x then 1 else 0 := fun z ↦ by
      simp [H, eq_comm]
    simp_rw [hterm]; simp [hcard (g x)]
  have hJH : allOnes X ℝ * H = (n : ℝ) • allOnes X ℝ := by
    ext x y; rw [Matrix.mul_apply, Matrix.smul_apply]
    have hterm : ∀ z : X, allOnes X ℝ x z * H z y = if g z = g y then 1 else 0 := fun z ↦ by
      simp [H]
    simp_rw [hterm]; simp [hcard (g y)]
  let W := Submodule.span ℝ ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} :
    Set (Matrix X X ℝ))
  have hHW : H ∈ W := by
    rw [show H = 1 + (allOnes X ℝ - 1 - G.adjMatrix ℝ) by rw [hC]; abel]
    exact W.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  have hJW : allOnes X ℝ ∈ W := by
    rw [show allOnes X ℝ = H + G.adjMatrix ℝ by rw [hA]; abel]
    exact W.add_mem hHW (Submodule.subset_span (by simp))
  have hAA : G.adjMatrix ℝ * G.adjMatrix ℝ ∈ W := by
    rw [show G.adjMatrix ℝ * G.adjMatrix ℝ =
        ((Fintype.card X : ℝ) - 2 * n) • allOnes X ℝ + (n : ℝ) • H by
      rw [hA, sub_mul, mul_sub, mul_sub, allOnes_mul_allOnes, hHJ, hJH, hHH]; ext x y; simp; ring]
    exact W.add_mem (W.smul_mem _ hJW) (W.smul_mem _ hHW)
  have hAJ : G.adjMatrix ℝ * allOnes X ℝ ∈ W := by
    rw [show G.adjMatrix ℝ * allOnes X ℝ = ((Fintype.card X : ℝ) - n) • allOnes X ℝ by
      rw [hA, sub_mul, allOnes_mul_allOnes, hHJ]; ext x y; simp]
    exact W.smul_mem _ hJW
  have ⟨hcl, hrk⟩ := graphCoherentClosure_and_rank_eq_three G hedge hnon hAA hAJ
  exact ⟨by rwa [← hset], hrk⟩

/-- Coherent closure of a regular complete multipartite graph with $m \ge 2$ parts of equal size
$n \ge 2$. -/
theorem graphCoherentClosure_completeMultipartite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : X → ι) (hm : 2 ≤ Fintype.card ι) {n : ℕ} (hn : 2 ≤ n)
    (hcard : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n)
    (G : SimpleGraph X) [DecidableRel G.Adj] (hG : ∀ x y : X, G.Adj x y ↔ g x ≠ g y) :
    graphCoherentClosure G = Submodule.span ℝ ({1,
        (Matrix.of fun x y : X ↦ if g x = g y then (1 : ℝ) else 0) - 1,
        allOnes X ℝ - Matrix.of fun x y : X ↦ if g x = g y then (1 : ℝ) else 0} :
        Set (Matrix X X ℝ)) := (completeMultipartite_closure_and_rank g hm hn hcard G hG).1

/-- Every regular complete multipartite graph with $m \ge 2$ parts of equal size $n \ge 2$ has
coherent rank $3$. -/
theorem coherentRank_completeMultipartite_eq_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : X → ι) (hm : 2 ≤ Fintype.card ι) {n : ℕ} (hn : 2 ≤ n)
    (hcard : ∀ i : ι, (Finset.univ.filter fun x : X ↦ g x = i).card = n)
    (G : SimpleGraph X) [DecidableRel G.Adj] (hG : ∀ x y : X, G.Adj x y ↔ g x ≠ g y) :
    coherentRank G = 3 := (completeMultipartite_closure_and_rank g hm hn hcard G hG).2

private lemma isSRGWith_closure_and_rank {v k a c : ℕ} (G : SimpleGraph X) [DecidableRel G.Adj]
    (h : G.IsSRGWith v k a c) (hk0 : 0 < k) (hkv : k < v - 1) :
    graphCoherentClosure G =
      Submodule.span ℝ ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} :
        Set (Matrix X X ℝ)) ∧ coherentRank G = 3 := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card X by rw [h.card]; omega)
  have hdeg : (G.neighborFinset x₀).card = k := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using h.regular x₀
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (hdeg.symm ▸ hk0)
  obtain ⟨z₀, hz₀_er, hz₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (G.neighborFinset x₀).card < (Finset.univ.erase x₀).card by
      rw [hdeg, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, h.card]; exact hkv)
  let W := Submodule.span ℝ ({1, G.adjMatrix ℝ, allOnes X ℝ - 1 - G.adjMatrix ℝ} :
    Set (Matrix X X ℝ))
  have h1W : (1 : Matrix X X ℝ) ∈ W := Submodule.subset_span (by simp)
  have hAW : G.adjMatrix ℝ ∈ W := Submodule.subset_span (by simp)
  have hCW : allOnes X ℝ - 1 - G.adjMatrix ℝ ∈ W := Submodule.subset_span (by simp)
  have hJW : allOnes X ℝ ∈ W := by
    rw [show allOnes X ℝ = 1 + G.adjMatrix ℝ + (allOnes X ℝ - 1 - G.adjMatrix ℝ) by abel]
    exact W.add_mem (W.add_mem h1W hAW) hCW
  have hCeq : Gᶜ.adjMatrix ℝ = allOnes X ℝ - 1 - G.adjMatrix ℝ := by
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [SimpleGraph.adjMatrix_apply]
    · by_cases hadj : G.Adj x y <;>
        simp [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj, Matrix.one_apply_ne hxy,
          hxy, hadj]
  have hAA : G.adjMatrix ℝ * G.adjMatrix ℝ ∈ W := by
    have hsq := h.matrix_eq (α := ℝ); rw [sq, hCeq] at hsq; rw [hsq]
    exact W.add_mem (W.add_mem (W.nsmul_mem h1W k) (W.nsmul_mem hAW a)) (W.nsmul_mem hCW c)
  have hAJ : G.adjMatrix ℝ * allOnes X ℝ ∈ W := by
    have hmul : G.adjMatrix ℝ * allOnes X ℝ = (k : ℝ) • allOnes X ℝ := by
      ext x y; rw [Matrix.mul_apply, Matrix.smul_apply]
      have hterm : ∀ z : X, G.adjMatrix ℝ x z * allOnes X ℝ z y =
          if z ∈ G.neighborFinset x then 1 else 0 := fun z ↦ by
        by_cases hz : G.Adj x z <;>
          simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, hz]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        SimpleGraph.card_neighborFinset_eq_degree, h.regular x]; simp
    rw [hmul]; exact W.smul_mem _ hJW
  exact graphCoherentClosure_and_rank_eq_three G
    ⟨x₀, y₀, (G.mem_neighborFinset x₀ y₀).mp hy₀⟩
    ⟨x₀, z₀, (Finset.mem_erase.mp hz₀_er).1.symm,
      fun hadj ↦ hz₀_not ((G.mem_neighborFinset x₀ z₀).mpr hadj)⟩ hAA hAJ

/-- Coherent closure of a nontrivial strongly regular graph ($0 < k < v - 1$). -/
theorem graphCoherentClosure_isSRGWith {v k a c : ℕ} (G : SimpleGraph X) [DecidableRel G.Adj]
    (h : G.IsSRGWith v k a c) (hk0 : 0 < k) (hkv : k < v - 1) :
    graphCoherentClosure G = Submodule.span ℝ ({1, G.adjMatrix ℝ,
        allOnes X ℝ - 1 - G.adjMatrix ℝ} : Set (Matrix X X ℝ)) :=
  (isSRGWith_closure_and_rank G h hk0 hkv).1

/-- Every nontrivial strongly regular graph ($0 < k < v - 1$) has coherent rank $3$. -/
theorem coherentRank_isSRGWith_eq_three {v k a c : ℕ} (G : SimpleGraph X) [DecidableRel G.Adj]
    (h : G.IsSRGWith v k a c) (hk0 : 0 < k) (hkv : k < v - 1) :
    coherentRank G = 3 := (isSRGWith_closure_and_rank G h hk0 hkv).2

end SpecialGraphCoherentRank

section BiregularLowerBound

private def blockEmb₁₁ (V₁ V₂ : Type*) : Matrix V₁ V₁ ℝ →ₗ[ℝ] Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  ⟨⟨fun M ↦ Matrix.fromBlocks M 0 0 0, fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩,
    fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩
private def blockEmb₁₂ (V₁ V₂ : Type*) : Matrix V₁ V₂ ℝ →ₗ[ℝ] Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  ⟨⟨fun M ↦ Matrix.fromBlocks 0 M 0 0, fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩,
    fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩
private def blockEmb₂₁ (V₁ V₂ : Type*) : Matrix V₂ V₁ ℝ →ₗ[ℝ] Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  ⟨⟨fun M ↦ Matrix.fromBlocks 0 0 M 0, fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩,
    fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩
private def blockEmb₂₂ (V₁ V₂ : Type*) : Matrix V₂ V₂ ℝ →ₗ[ℝ] Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  ⟨⟨fun M ↦ Matrix.fromBlocks 0 0 0 M, fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩,
    fun _ _ ↦ by ext (_ | _) (_ | _) <;> simp⟩

private lemma finrank_ge_two_of_zeroOne_ne {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    {W : Submodule ℝ (Matrix (U₁ ⊕ U₂) (U₁ ⊕ U₂) ℝ)}
    {M₁ M₂ : Matrix (U₁ ⊕ U₂) (U₁ ⊕ U₂) ℝ} (hM₁ : M₁ ∈ W) (hM₂ : M₂ ∈ W)
    {p₁ p₂ : (U₁ ⊕ U₂) × (U₁ ⊕ U₂)}
    (h11 : M₁ p₁.1 p₁.2 = 1) (h10 : M₁ p₂.1 p₂.2 = 0) (h20 : M₂ p₂.1 p₂.2 = 1) :
    2 ≤ Module.finrank ℝ W := by
  let f : Fin 2 → Matrix (U₁ ⊕ U₂) (U₁ ⊕ U₂) ℝ := ![M₁, M₂]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc1 : c 1 = 0 := by
      simpa [f, Fin.sum_univ_two, h10, h20] using congr_fun (congr_fun hc p₂.1) p₂.2
    have hc0 : c 0 = 0 := by
      simpa [f, Fin.sum_univ_two, h11, hc1] using congr_fun (congr_fun hc p₁.1) p₁.2
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hle : Submodule.span ℝ (Set.range f) ≤ W := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  rw [← hdim]; exact Submodule.finrank_mono hle

private lemma coherentRank_le_block_of_emb {U Z : Type*} [Fintype U] [DecidableEq U]
    [Fintype Z] [DecidableEq Z] {W : Submodule ℝ (Matrix Z Z ℝ)} (hW : IsCoherentAlgebra W)
    {H : SimpleGraph U} [DecidableRel H.Adj]
    (e : Matrix U U ℝ →ₗ[ℝ] Matrix Z Z ℝ) (hinj : Function.Injective e)
    (h1 : e 1 ∈ W) (hJ : e (allOnes U ℝ) ∈ W) (hH : e (H.adjMatrix ℝ) ∈ W)
    (hmul : ∀ M N, e (M * N) = e M * e N) (htr : ∀ M, e Mᵀ = (e M)ᵀ)
    (hhad : ∀ M N, e (Matrix.hadamard M N) = Matrix.hadamard (e M) (e N)) :
    coherentRank H ≤ Module.finrank ℝ ↥(W ⊓ LinearMap.range e) := by
  have hU : IsCoherentAlgebra (W.comap e) :=
    ⟨h1, hJ, fun M hM N hN ↦ by change e (M * N) ∈ W; rw [hmul]; exact hW.mul_mem _ hM _ hN,
      fun M hM ↦ by change e Mᵀ ∈ W; rw [htr]; exact hW.transpose_mem _ hM,
      fun M hM N hN ↦ by
        change e (Matrix.hadamard M N) ∈ W; rw [hhad]; exact hW.hadamard_mem _ hM _ hN⟩
  calc coherentRank H ≤ Module.finrank ℝ (W.comap e) := coherentRank_le_of_isCoherentAlgebra hU hH
    _ = Module.finrank ℝ ((W.comap e).map e) :=
        (Submodule.equivMapOfInjective _ hinj (W.comap e)).finrank_eq
    _ ≤ Module.finrank ℝ ↥(W ⊓ LinearMap.range e) :=
        Submodule.finrank_mono (by rintro _ ⟨M, hM, rfl⟩; exact ⟨hM, M, rfl⟩)

private lemma fromBlocks_mul_F₁ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    (M : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) :
    Matrix.fromBlocks (1 : Matrix V₁ V₁ ℝ) 0 0 0 * M *
      Matrix.fromBlocks (1 : Matrix V₁ V₁ ℝ) 0 0 0 = Matrix.fromBlocks M.toBlocks₁₁ 0 0 0 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]; simp [Matrix.fromBlocks_multiply]
private lemma fromBlocks_mul_F₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (M : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) :
    Matrix.fromBlocks 0 0 0 (1 : Matrix V₂ V₂ ℝ) * M *
      Matrix.fromBlocks 0 0 0 (1 : Matrix V₂ V₂ ℝ) = Matrix.fromBlocks 0 0 0 M.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]; simp [Matrix.fromBlocks_multiply]
private lemma fromBlocks_mul_F₁_F₂ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (M : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) :
    Matrix.fromBlocks (1 : Matrix V₁ V₁ ℝ) 0 0 0 * M *
      Matrix.fromBlocks 0 0 0 (1 : Matrix V₂ V₂ ℝ) = Matrix.fromBlocks 0 M.toBlocks₁₂ 0 0 := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]; simp [Matrix.fromBlocks_multiply]

private lemma finrank_four_blocks_le {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (W : Submodule ℝ (Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)) :
    Module.finrank ℝ ↥(W ⊓ LinearMap.range (blockEmb₁₁ V₁ V₂)) +
      Module.finrank ℝ ↥(W ⊓ LinearMap.range (blockEmb₁₂ V₁ V₂)) +
      Module.finrank ℝ ↥(W ⊓ LinearMap.range (blockEmb₂₁ V₁ V₂)) +
      Module.finrank ℝ ↥(W ⊓ LinearMap.range (blockEmb₂₂ V₁ V₂)) ≤ Module.finrank ℝ W := by
  let W₁₁ := W ⊓ LinearMap.range (blockEmb₁₁ V₁ V₂)
  let W₁₂ := W ⊓ LinearMap.range (blockEmb₁₂ V₁ V₂)
  let W₂₁ := W ⊓ LinearMap.range (blockEmb₂₁ V₁ V₂)
  let W₂₂ := W ⊓ LinearMap.range (blockEmb₂₂ V₁ V₂)
  have h1 : W₁₁ ⊓ W₁₂ = ⊥ := by
    rw [eq_bot_iff]; rintro M ⟨⟨_, A₁, hA₁⟩, ⟨_, A₂, hA₂⟩⟩
    ext (x | y) (x' | y')
    · simpa [blockEmb₁₂] using (congr_fun (congr_fun hA₂ (Sum.inl x)) (Sum.inl x')).symm
    · simpa [blockEmb₁₁] using (congr_fun (congr_fun hA₁ (Sum.inl x)) (Sum.inr y')).symm
    · simpa [blockEmb₁₁] using (congr_fun (congr_fun hA₁ (Sum.inr y)) (Sum.inl x')).symm
    · simpa [blockEmb₁₁] using (congr_fun (congr_fun hA₁ (Sum.inr y)) (Sum.inr y')).symm
  have h2 : (W₁₁ ⊔ W₁₂) ⊓ W₂₁ = ⊥ := by
    rw [eq_bot_iff]; rintro M ⟨h12, ⟨_, A₃, hA₃⟩⟩
    obtain ⟨_, ⟨_, A₁, hA₁⟩, _, ⟨_, A₂, hA₂⟩, hsum⟩ := Submodule.mem_sup.mp h12
    ext (x | y) (x' | y')
    · simpa [blockEmb₂₁] using (congr_fun (congr_fun hA₃ (Sum.inl x)) (Sum.inl x')).symm
    · simpa [blockEmb₂₁] using (congr_fun (congr_fun hA₃ (Sum.inl x)) (Sum.inr y')).symm
    · simpa [← hA₁, ← hA₂, blockEmb₁₁, blockEmb₁₂] using
        (congr_fun (congr_fun hsum (Sum.inr y)) (Sum.inl x')).symm
    · simpa [blockEmb₂₁] using (congr_fun (congr_fun hA₃ (Sum.inr y)) (Sum.inr y')).symm
  have h3 : (W₁₁ ⊔ W₁₂ ⊔ W₂₁) ⊓ W₂₂ = ⊥ := by
    rw [eq_bot_iff]; rintro M ⟨h123, ⟨_, A₄, hA₄⟩⟩
    obtain ⟨_, h12, _, ⟨_, A₃, hA₃⟩, hsum1⟩ := Submodule.mem_sup.mp h123
    obtain ⟨_, ⟨_, A₁, hA₁⟩, _, ⟨_, A₂, hA₂⟩, hsum2⟩ := Submodule.mem_sup.mp h12
    ext (x | y) (x' | y')
    · simpa [blockEmb₂₂] using (congr_fun (congr_fun hA₄ (Sum.inl x)) (Sum.inl x')).symm
    · simpa [blockEmb₂₂] using (congr_fun (congr_fun hA₄ (Sum.inl x)) (Sum.inr y')).symm
    · simpa [blockEmb₂₂] using (congr_fun (congr_fun hA₄ (Sum.inr y)) (Sum.inl x')).symm
    · have ha := congr_fun (congr_fun hsum1 (Sum.inr y)) (Sum.inr y')
      have hb := congr_fun (congr_fun hsum2 (Sum.inr y)) (Sum.inr y')
      simp [← hA₁, ← hA₂, ← hA₃, blockEmb₁₁, blockEmb₁₂, blockEmb₂₁] at ha hb
      simpa [hb] using ha.symm
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq W₁₁ W₁₂
  rw [h1, finrank_bot, add_zero] at e1
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (W₁₁ ⊔ W₁₂) W₂₁
  rw [h2, finrank_bot, add_zero, e1] at e2
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq (W₁₁ ⊔ W₁₂ ⊔ W₂₁) W₂₂
  rw [h3, finrank_bot, add_zero, e2] at e3; rw [← e3]
  exact Submodule.finrank_mono (sup_le (sup_le (sup_le inf_le_left inf_le_left) inf_le_left)
    inf_le_left)

/-- Two-fibre biregular coherent rank lower bound: if a simple graph $G$ on $V_1 \sqcup V_2$ has
constant distinct degrees $d_1 \ne d_2$ on the two parts and the bipartite cross-adjacency block
$B$ is neither $0$ nor all-ones, then
$\mathrm{cr}(G) \ge \mathrm{cr}(G[V_1]) + \mathrm{cr}(G[V_2]) + 4$. -/
theorem coherentRank_biregular_ge {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel G.Adj] {d₁ d₂ : ℕ}
    (hd₁ : ∀ x : V₁, G.degree (Sum.inl x) = d₁)
    (hd₂ : ∀ y : V₂, G.degree (Sum.inr y) = d₂) (hne : d₁ ≠ d₂)
    (hB₀ : Matrix.of (fun (x : V₁) (y : V₂) ↦ G.adjMatrix ℝ (Sum.inl x) (Sum.inr y)) ≠ 0)
    (hB₁ : Matrix.of (fun (x : V₁) (y : V₂) ↦ G.adjMatrix ℝ (Sum.inl x) (Sum.inr y)) ≠
      Matrix.of fun _ _ ↦ 1) :
    coherentRank (G.comap Sum.inl) + coherentRank (G.comap Sum.inr) + 4 ≤ coherentRank G := by
  let W := graphCoherentClosure G; have hW := isCoherentAlgebra_graphCoherentClosure G
  let A := G.adjMatrix ℝ; have hAW : A ∈ W := adjMatrix_mem_graphCoherentClosure G
  let D := Matrix.hadamard (A * A) 1
  have hDW : D ∈ W := hW.hadamard_mem _ (hW.mul_mem _ hAW _ hAW) _ hW.one_mem
  have hD_diag : ∀ v : V₁ ⊕ V₂, (A * A) v v = (G.degree v : ℝ) := fun v ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ u : V₁ ⊕ V₂, A v u * A u v = if u ∈ G.neighborFinset v then 1 else 0 :=
      fun u ↦ by by_cases h : G.Adj v u
                 · simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, h, h.symm]
                 · simp [A, SimpleGraph.adjMatrix_apply, SimpleGraph.mem_neighborFinset, h]
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      SimpleGraph.card_neighborFinset_eq_degree]
  let F₁ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ := Matrix.fromBlocks 1 0 0 0
  let F₂ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ := Matrix.fromBlocks 0 0 0 1
  have hdne : ((d₁ : ℝ) - (d₂ : ℝ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hF₁W : F₁ ∈ W :=
    (show ((d₁ : ℝ) - d₂)⁻¹ • (D - (d₂ : ℝ) • (1 : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ)) = F₁ by
      ext (x | y) (x' | y')
      · by_cases hxx : x = x'
        · subst hxx; simp [D, F₁, Matrix.hadamard_apply, hD_diag, hd₁, inv_mul_cancel₀ hdne]
        · simp [D, F₁, Matrix.hadamard_apply, Matrix.one_apply_ne (Sum.inl_injective.ne hxx),
            Matrix.one_apply_ne hxx]
      · simp [D, F₁, Matrix.hadamard_apply]
      · simp [D, F₁, Matrix.hadamard_apply]
      · by_cases hyy : y = y'
        · subst hyy; simp [D, F₁, Matrix.hadamard_apply, hD_diag, hd₂]
        · simp [D, F₁, Matrix.hadamard_apply, Matrix.one_apply_ne (Sum.inr_injective.ne hyy)]) ▸
      W.smul_mem _ (W.sub_mem hDW (W.smul_mem _ hW.one_mem))
  have hF₂W : F₂ ∈ W :=
    (show (1 : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ) - F₁ = F₂ by
      ext (x | y) (x' | y') <;> simp [F₁, F₂, Matrix.one_apply]) ▸ W.sub_mem hW.one_mem hF₁W
  have hcr₁ := coherentRank_le_block_of_emb (W := W) hW (blockEmb₁₁ V₁ V₂) (H := G.comap Sum.inl)
    (fun M N h ↦ Matrix.ext fun x x' ↦ by
      simpa [blockEmb₁₁] using congr_fun (congr_fun h (Sum.inl x)) (Sum.inl x')) hF₁W
    (by rw [show blockEmb₁₁ V₁ V₂ (allOnes V₁ ℝ) = F₁ * allOnes (V₁ ⊕ V₂) ℝ * F₁ by
          rw [fromBlocks_mul_F₁ (allOnes (V₁ ⊕ V₂) ℝ)]; rfl]
        exact hW.mul_mem _ (hW.mul_mem _ hF₁W _ hW.allOnes_mem) _ hF₁W)
    (by rw [show blockEmb₁₁ V₁ V₂ ((G.comap Sum.inl).adjMatrix ℝ) = F₁ * A * F₁ by
          rw [fromBlocks_mul_F₁ A]; rfl]
        exact hW.mul_mem _ (hW.mul_mem _ hF₁W _ hAW) _ hF₁W)
    (fun _ _ ↦ by simp [blockEmb₁₁, Matrix.fromBlocks_multiply])
    (fun _ ↦ by simp [blockEmb₁₁, Matrix.fromBlocks_transpose])
    (fun _ _ ↦ by ext (x | y) (x' | y') <;> simp [blockEmb₁₁, Matrix.hadamard_apply])
  have hcr₂ := coherentRank_le_block_of_emb (W := W) hW (blockEmb₂₂ V₁ V₂) (H := G.comap Sum.inr)
    (fun M N h ↦ Matrix.ext fun y y' ↦ by
      simpa [blockEmb₂₂] using congr_fun (congr_fun h (Sum.inr y)) (Sum.inr y')) hF₂W
    (by rw [show blockEmb₂₂ V₁ V₂ (allOnes V₂ ℝ) = F₂ * allOnes (V₁ ⊕ V₂) ℝ * F₂ by
          rw [fromBlocks_mul_F₂ (allOnes (V₁ ⊕ V₂) ℝ)]; rfl]
        exact hW.mul_mem _ (hW.mul_mem _ hF₂W _ hW.allOnes_mem) _ hF₂W)
    (by rw [show blockEmb₂₂ V₁ V₂ ((G.comap Sum.inr).adjMatrix ℝ) = F₂ * A * F₂ by
          rw [fromBlocks_mul_F₂ A]; rfl]
        exact hW.mul_mem _ (hW.mul_mem _ hF₂W _ hAW) _ hF₂W)
    (fun _ _ ↦ by simp [blockEmb₂₂, Matrix.fromBlocks_multiply])
    (fun _ ↦ by simp [blockEmb₂₂, Matrix.fromBlocks_transpose])
    (fun _ _ ↦ by ext (x | y) (x' | y') <;> simp [blockEmb₂₂, Matrix.hadamard_apply])
  let B : Matrix V₁ V₂ ℝ := Matrix.of fun x y ↦ G.adjMatrix ℝ (Sum.inl x) (Sum.inr y)
  let J₁₂ : Matrix V₁ V₂ ℝ := Matrix.of fun _ _ ↦ 1
  have hBzo : IsZeroOneMatrix B := fun x y ↦ by
    by_cases h : G.Adj (Sum.inl x) (Sum.inr y) <;> simp [B, SimpleGraph.adjMatrix_apply, h]
  obtain ⟨x₁, y₁, hx₁y₁⟩ : ∃ x y, B x y = 1 := by
    by_contra! hall; exact hB₀ (Matrix.ext fun x y ↦ (hBzo x y).resolve_right (hall x y))
  obtain ⟨x₀, y₀, hx₀y₀⟩ : ∃ x y, B x y = 0 := by
    by_contra! hall; exact hB₁ (Matrix.ext fun x y ↦ (hBzo x y).resolve_left (hall x y))
  have hB₁₂ : blockEmb₁₂ V₁ V₂ B ∈ W ⊓ LinearMap.range (blockEmb₁₂ V₁ V₂) :=
    ⟨(show blockEmb₁₂ V₁ V₂ B = F₁ * A * F₂ by rw [fromBlocks_mul_F₁_F₂ A]; rfl) ▸
      hW.mul_mem _ (hW.mul_mem _ hF₁W _ hAW) _ hF₂W, B, rfl⟩
  have hJ₁₂ : blockEmb₁₂ V₁ V₂ J₁₂ ∈ W ⊓ LinearMap.range (blockEmb₁₂ V₁ V₂) :=
    ⟨(show blockEmb₁₂ V₁ V₂ J₁₂ = F₁ * allOnes (V₁ ⊕ V₂) ℝ * F₂ by
        rw [fromBlocks_mul_F₁_F₂ (allOnes (V₁ ⊕ V₂) ℝ)]; rfl) ▸
      hW.mul_mem _ (hW.mul_mem _ hF₁W _ hW.allOnes_mem) _ hF₂W, J₁₂, rfl⟩
  have hdim₁₂ := finrank_ge_two_of_zeroOne_ne hB₁₂ hJ₁₂ (p₁ := (Sum.inl x₁, Sum.inr y₁))
    (p₂ := (Sum.inl x₀, Sum.inr y₀))
    (by simp [blockEmb₁₂, hx₁y₁]) (by simp [blockEmb₁₂, hx₀y₀]) (by simp [blockEmb₁₂, J₁₂])
  have hB₂₁ : blockEmb₂₁ V₁ V₂ Bᵀ ∈ W ⊓ LinearMap.range (blockEmb₂₁ V₁ V₂) :=
    ⟨(show blockEmb₂₁ V₁ V₂ Bᵀ = (blockEmb₁₂ V₁ V₂ B)ᵀ by
        simp [blockEmb₂₁, blockEmb₁₂, Matrix.fromBlocks_transpose]) ▸
      hW.transpose_mem _ hB₁₂.1, Bᵀ, rfl⟩
  have hJ₂₁ : blockEmb₂₁ V₁ V₂ J₁₂ᵀ ∈ W ⊓ LinearMap.range (blockEmb₂₁ V₁ V₂) :=
    ⟨(show blockEmb₂₁ V₁ V₂ J₁₂ᵀ = (blockEmb₁₂ V₁ V₂ J₁₂)ᵀ by
        simp [blockEmb₂₁, blockEmb₁₂, Matrix.fromBlocks_transpose]) ▸
      hW.transpose_mem _ hJ₁₂.1, J₁₂ᵀ, rfl⟩
  have hdim₂₁ := finrank_ge_two_of_zeroOne_ne hB₂₁ hJ₂₁ (p₁ := (Sum.inr y₁, Sum.inl x₁))
    (p₂ := (Sum.inr y₀, Sum.inl x₀))
    (by simp [blockEmb₂₁, hx₁y₁]) (by simp [blockEmb₂₁, hx₀y₀]) (by simp [blockEmb₂₁, J₁₂])
  have hsum_le := finrank_four_blocks_le W
  change _ ≤ Module.finrank ℝ W; omega

/-- Coordinate-free form of `coherentRank_biregular_ge` for a simple graph on an arbitrary vertex
set $V$ partitioned via an equivalence $e : V \simeq V_1 \oplus V_2$. -/
theorem coherentRank_biregular_ge_of_equiv {V V₁ V₂ : Type*}
    [Fintype V] [DecidableEq V] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ V₁ ⊕ V₂) {d₁ d₂ : ℕ}
    (hd₁ : ∀ x : V₁, G.degree (e.symm (Sum.inl x)) = d₁)
    (hd₂ : ∀ y : V₂, G.degree (e.symm (Sum.inr y)) = d₂) (hne : d₁ ≠ d₂)
    (hB₀ : Matrix.of (fun (x : V₁) (y : V₂) ↦
      G.adjMatrix ℝ (e.symm (Sum.inl x)) (e.symm (Sum.inr y))) ≠ 0)
    (hB₁ : Matrix.of (fun (x : V₁) (y : V₂) ↦
      G.adjMatrix ℝ (e.symm (Sum.inl x)) (e.symm (Sum.inr y))) ≠ Matrix.of fun _ _ ↦ 1) :
    coherentRank (G.comap (e.symm ∘ Sum.inl)) +
      coherentRank (G.comap (e.symm ∘ Sum.inr)) + 4 ≤ coherentRank G := by
  let H : SimpleGraph (V₁ ⊕ V₂) := G.comap e.symm
  let φ : G ≃g H := { toEquiv := e, map_rel_iff' := by simp [H] }
  have hdeg : ∀ u : V₁ ⊕ V₂, H.degree u = G.degree (e.symm u) := fun u ↦ by
    have h := (φ.symm.degree_eq u).symm; convert h; rfl
  have hB₀' : Matrix.of (fun (x : V₁) (y : V₂) ↦ H.adjMatrix ℝ (Sum.inl x) (Sum.inr y)) ≠ 0 := by
    convert hB₀ using 1; ext x y; simp [H, SimpleGraph.adjMatrix_apply]
  have hB₁' : Matrix.of (fun (x : V₁) (y : V₂) ↦ H.adjMatrix ℝ (Sum.inl x) (Sum.inr y)) ≠
      Matrix.of fun _ _ ↦ 1 := by
    convert hB₁ using 1; ext x y; simp [H, SimpleGraph.adjMatrix_apply]
  have hmain := coherentRank_biregular_ge H
    (fun x ↦ (hdeg (Sum.inl x)).trans (hd₁ x))
    (fun y ↦ (hdeg (Sum.inr y)).trans (hd₂ y))
    hne hB₀' hB₁'
  simpa [H, φ.coherentRank_eq, SimpleGraph.comap_comap] using hmain

end BiregularLowerBound

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the complete graph $K_2$ on `Fin 2` has coherent rank $2$. -/
lemma coherentRank_top_fin_two : coherentRank (⊤ : SimpleGraph (Fin 2)) = 2 :=
  coherentRank_top_eq_two
/-- Positive witness: the $4$-cycle $C_4$ realized as $K_{2, 2}$ on `Fin 2 × Fin 2` has coherent
rank $3$. -/
lemma coherentRank_cycleFour_eq_three :
    coherentRank (SimpleGraph.fromRel (fun (x y : Fin 2 × Fin 2) ↦ x.1 ≠ y.1)) = 3 := by
  refine coherentRank_completeMultipartite_eq_three Prod.fst (by decide) (n := 2) le_rfl
    (fun i ↦ by fin_cases i <;> decide) _ (fun x y ↦ ?_)
  simp only [SimpleGraph.fromRel_adj, ne_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id Ne.symm, fun h ↦ ⟨fun heq ↦ h (congrArg Prod.fst heq), Or.inl h⟩⟩
/-- Negative witness: $\mathrm{span}_{\mathbb{R}}\{I_2\}$ on `Fin 2` is not a coherent algebra
because it does not contain $J_2$. -/
lemma not_isCoherentAlgebra_span_one_fin_two :
    ¬ IsCoherentAlgebra (Submodule.span ℝ ({(1 : Matrix (Fin 2) (Fin 2) ℝ)} :
      Set (Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro h; obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.allOnes_mem
  have := congr_fun (congr_fun hc 0) 1; simp at this
/-- Non-vacuity witness for `IsCoherentAlgebra` on a nontrivial vertex type. -/
lemma exists_isCoherentAlgebra :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (W : Submodule ℝ (Matrix X X ℝ)), IsCoherentAlgebra W :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    graphCoherentClosure (⊤ : SimpleGraph (Fin 2)), isCoherentAlgebra_graphCoherentClosure _⟩
/-- Non-tautology witness for `IsCoherentAlgebra` on a nontrivial vertex type. -/
lemma exists_not_isCoherentAlgebra :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (W : Submodule ℝ (Matrix X X ℝ)), ¬ IsCoherentAlgebra W :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    Submodule.span ℝ {(1 : Matrix (Fin 2) (Fin 2) ℝ)}, not_isCoherentAlgebra_span_one_fin_two⟩

private def srgDesignH : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ if i.val / 2 = j.val / 2 then 1 else 0

private def srgDesignBasis : Fin 10 → Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ
  | 0 => Matrix.fromBlocks 1 0 0 0
  | 1 => Matrix.fromBlocks (srgDesignH - 1) 0 0 0
  | 2 => Matrix.fromBlocks (allOnes (Fin 4) ℝ - srgDesignH) 0 0 0
  | 3 => Matrix.fromBlocks 0 srgDesignH 0 0
  | 4 => Matrix.fromBlocks 0 (allOnes (Fin 4) ℝ - srgDesignH) 0 0
  | 5 => Matrix.fromBlocks 0 0 srgDesignH 0
  | 6 => Matrix.fromBlocks 0 0 (allOnes (Fin 4) ℝ - srgDesignH) 0
  | 7 => Matrix.fromBlocks 0 0 0 1
  | 8 => Matrix.fromBlocks 0 0 0 (srgDesignH - 1)
  | 9 => Matrix.fromBlocks 0 0 0 (allOnes (Fin 4) ℝ - srgDesignH)

private lemma srgDesignH_symm : srgDesignHᵀ = srgDesignH := by ext i j; simp [srgDesignH, eq_comm]

private lemma srgDesignBasis_isCoherentBasis :
    IsCoherentBasis (Submodule.span ℝ (Set.range srgDesignBasis)) srgDesignBasis where
  isZeroOne i := by
    have hH : IsZeroOneMatrix srgDesignH := fun x y ↦ by
      by_cases h : x.val / 2 = y.val / 2 <;> simp [srgDesignH, h]
    have hH1 : IsZeroOneMatrix (srgDesignH - 1) := hH.sub_of_imp IsZeroOneMatrix.one fun x y h ↦ by
      rw [Matrix.one_apply] at h; split_ifs at h with hxy
      · subst hxy; simp [srgDesignH]
      · exact absurd h zero_ne_one
    have hJH : IsZeroOneMatrix (allOnes (Fin 4) ℝ - srgDesignH) :=
      (IsZeroOneMatrix.allOnes _ _).sub_of_imp hH fun _ _ _ ↦ rfl
    fin_cases i <;> exact IsZeroOneMatrix.fromBlocks
      (by first | exact IsZeroOneMatrix.zero | exact IsZeroOneMatrix.one | exact hH1 | exact hJH)
      (by first | exact IsZeroOneMatrix.zero | exact hH | exact hJH)
      (by first | exact IsZeroOneMatrix.zero | exact hH | exact hJH)
      (by first | exact IsZeroOneMatrix.zero | exact IsZeroOneMatrix.one | exact hH1 | exact hJH)
  ne_zero i := by
    let p : Fin 10 → (Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4) :=
      ![(.inl 0, .inl 0), (.inl 0, .inl ⟨1, by decide⟩), (.inl 0, .inl ⟨2, by decide⟩),
        (.inl 0, .inr 0), (.inl 0, .inr ⟨2, by decide⟩), (.inr 0, .inl 0),
        (.inr 0, .inl ⟨2, by decide⟩), (.inr 0, .inr 0), (.inr 0, .inr ⟨1, by decide⟩),
        (.inr 0, .inr ⟨2, by decide⟩)]
    intro h0
    have h1 : srgDesignBasis i (p i).1 (p i).2 = (1 : ℝ) := by
      fin_cases i <;> simp [p, srgDesignBasis, srgDesignH]
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using h1.symm)
  sum_eq_allOnes := by simp only [Fin.sum_univ_succ]; ext (x | x) (y | y) <;> simp [srgDesignBasis]
  transpose_closed i := by
    let σ : Fin 10 → Fin 10 := ![0, 1, 2, 5, 6, 3, 4, 7, 8, 9]
    refine ⟨σ i, ?_⟩
    fin_cases i <;> simp [σ, srgDesignBasis, Matrix.fromBlocks_transpose, srgDesignH_symm]
  span_eq := rfl
  diag_split i := by
    by_cases hi : i = 0 ∨ i = 7
    · left; rcases hi with rfl | rfl <;>
        (ext (x | x) (y | y) <;> simp [srgDesignBasis, Matrix.hadamard_apply, Matrix.one_apply])
    · right; fin_cases i <;> simp at hi <;>
        (ext (x | x) (y | y) <;> by_cases h : x = y <;>
          simp [srgDesignBasis, srgDesignH, Matrix.hadamard_apply, h])

private lemma srgDesignBasis_isCoherentAlgebra :
    IsCoherentAlgebra (Submodule.span ℝ (Set.range srgDesignBasis)) := by
  refine srgDesignBasis_isCoherentBasis.isCoherentAlgebra_of_mul_closed fun i j ↦ ?_
  set W := Submodule.span ℝ (Set.range srgDesignBasis)
  have hmem : ∀ k : Fin 10, srgDesignBasis k ∈ W := fun k ↦ Submodule.subset_span ⟨k, rfl⟩
  have hH11 : Matrix.fromBlocks srgDesignH 0 0 0 ∈ W := by
    convert W.add_mem (hmem 0) (hmem 1) using 1; ext (x | x) (y | y) <;> simp [srgDesignBasis]
  have hH22 : Matrix.fromBlocks 0 0 0 srgDesignH ∈ W := by
    convert W.add_mem (hmem 7) (hmem 8) using 1; ext (x | x) (y | y) <;> simp [srgDesignBasis]
  let U₃ : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
    Submodule.span ℝ ({1, srgDesignH, allOnes (Fin 4) ℝ - srgDesignH} : Set _)
  let U₂ : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) :=
    Submodule.span ℝ ({srgDesignH, allOnes (Fin 4) ℝ - srgDesignH} : Set _)
  have h1_3 : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ U₃ := Submodule.subset_span (by simp)
  have hH_3 : srgDesignH ∈ U₃ := Submodule.subset_span (by simp)
  have hJH_3 : allOnes (Fin 4) ℝ - srgDesignH ∈ U₃ := Submodule.subset_span (by simp)
  have hH_2 : srgDesignH ∈ U₂ := Submodule.subset_span (by simp)
  have hJH_2 : allOnes (Fin 4) ℝ - srgDesignH ∈ U₂ := Submodule.subset_span (by simp)
  have hU₂_le : U₂ ≤ U₃ := Submodule.span_le.mpr (by rintro M (rfl | rfl) <;> assumption)
  have hHH : srgDesignH * srgDesignH = (2 : ℝ) • srgDesignH := by
    ext x y; rw [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_four]
    fin_cases x <;> fin_cases y <;> simp [srgDesignH] <;> norm_num
  have hHJa : srgDesignH * allOnes (Fin 4) ℝ = (2 : ℝ) • allOnes (Fin 4) ℝ := by
    ext x y; rw [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_four]
    fin_cases x <;> fin_cases y <;> simp [srgDesignH] <;> norm_num
  have hJHa : allOnes (Fin 4) ℝ * srgDesignH = (2 : ℝ) • allOnes (Fin 4) ℝ := by
    have h := congrArg Matrix.transpose hHJa
    rwa [Matrix.transpose_mul, Matrix.transpose_smul, transpose_allOnes, srgDesignH_symm] at h
  have hHJ : srgDesignH * (allOnes (Fin 4) ℝ - srgDesignH) =
      (2 : ℝ) • (allOnes (Fin 4) ℝ - srgDesignH) := by
    rw [mul_sub, hHJa, hHH]; ext x y; simp; ring
  have hJH : (allOnes (Fin 4) ℝ - srgDesignH) * srgDesignH =
      (2 : ℝ) • (allOnes (Fin 4) ℝ - srgDesignH) := by
    rw [sub_mul, hJHa, hHH]; ext x y; simp; ring
  have hJJ : (allOnes (Fin 4) ℝ - srgDesignH) * (allOnes (Fin 4) ℝ - srgDesignH) =
      (2 : ℝ) • srgDesignH := by
    rw [sub_mul, mul_sub, mul_sub, allOnes_mul_allOnes, hJHa, hHJa, hHH]; ext x y; simp; ring
  have hmul₃₂ : ∀ A ∈ U₃, ∀ B ∈ U₂, A * B ∈ U₂ := Matrix.mul_mem_span_of_gens fun A hA B hB ↦ by
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl <;>
      simp only [one_mul, hHH, hHJ, hJH, hJJ] <;>
      first | exact hH_2 | exact hJH_2 | exact U₂.smul_mem _ hH_2 | exact U₂.smul_mem _ hJH_2
  have hmul₂₃ : ∀ A ∈ U₂, ∀ B ∈ U₃, A * B ∈ U₂ := Matrix.mul_mem_span_of_gens fun A hA B hB ↦ by
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      simp only [mul_one, hHH, hHJ, hJH, hJJ] <;>
      first | exact hH_2 | exact hJH_2 | exact U₂.smul_mem _ hH_2 | exact U₂.smul_mem _ hJH_2
  have hmul₃ : ∀ A ∈ U₃, ∀ B ∈ U₃, A * B ∈ U₃ := Matrix.mul_mem_span_of_gens fun A hA B hB ↦ by
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, hHH, hHJ, hJH, hJJ] <;>
      first | exact h1_3 | exact hH_3 | exact hJH_3 |
        exact U₃.smul_mem _ hH_3 | exact U₃.smul_mem _ hJH_3
  have hadd : ∀ (e : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
      {S : Set (Matrix (Fin 4) (Fin 4) ℝ)}, (∀ M ∈ S, e M ∈ W) →
      ∀ A ∈ Submodule.span ℝ S, e A ∈ W := fun e _ hS A hA ↦
    Submodule.span_induction (fun _ h ↦ hS _ h) (by simp)
      (fun A B _ _ h₁ h₂ ↦ by rw [map_add]; exact W.add_mem h₁ h₂)
      (fun c A _ h ↦ by rw [map_smul]; exact W.smul_mem c h) hA
  have hblk : ∀ {A B C D : Matrix (Fin 4) (Fin 4) ℝ}, A ∈ U₃ → B ∈ U₂ → C ∈ U₂ → D ∈ U₃ →
      Matrix.fromBlocks A B C D ∈ W := fun {A B C D} hA hB hC hD ↦ by
    rw [show Matrix.fromBlocks A B C D = blockEmb₁₁ _ _ A + blockEmb₁₂ _ _ B + blockEmb₂₁ _ _ C +
        blockEmb₂₂ _ _ D by
      ext (x | x) (y | y) <;> simp [blockEmb₁₁, blockEmb₁₂, blockEmb₂₁, blockEmb₂₂]]
    exact W.add_mem (W.add_mem (W.add_mem
      (hadd (blockEmb₁₁ _ _) (fun M hM ↦ by
        rcases hM with rfl | rfl | rfl <;> first | exact hmem 0 | exact hH11 | exact hmem 2) A hA)
      (hadd (blockEmb₁₂ _ _) (fun M hM ↦ by
        rcases hM with rfl | rfl <;> first | exact hmem 3 | exact hmem 4) B hB))
      (hadd (blockEmb₂₁ _ _) (fun M hM ↦ by
        rcases hM with rfl | rfl <;> first | exact hmem 5 | exact hmem 6) C hC))
      (hadd (blockEmb₂₂ _ _) (fun M hM ↦ by
        rcases hM with rfl | rfl | rfl <;> first | exact hmem 7 | exact hH22 | exact hmem 9) D hD)
  have hparts : ∀ k : Fin 10, (srgDesignBasis k).toBlocks₁₁ ∈ U₃ ∧
      (srgDesignBasis k).toBlocks₁₂ ∈ U₂ ∧ (srgDesignBasis k).toBlocks₂₁ ∈ U₂ ∧
      (srgDesignBasis k).toBlocks₂₂ ∈ U₃ := fun k ↦ by
    fin_cases k <;> simp [srgDesignBasis, h1_3, hJH_3, hH_2, hJH_2, U₃.sub_mem hH_3 h1_3]
  have ⟨hA₁, hB₁, hC₁, hD₁⟩ := hparts i; have ⟨hA₂, hB₂, hC₂, hD₂⟩ := hparts j
  rw [← Matrix.fromBlocks_toBlocks (srgDesignBasis i),
    ← Matrix.fromBlocks_toBlocks (srgDesignBasis j), Matrix.fromBlocks_multiply]
  exact hblk (U₃.add_mem (hmul₃ _ hA₁ _ hA₂) (hmul₃ _ (hU₂_le hB₁) _ (hU₂_le hC₂)))
    (U₂.add_mem (hmul₃₂ _ hA₁ _ hB₂) (hmul₂₃ _ hB₁ _ hD₂))
    (U₂.add_mem (hmul₂₃ _ hC₁ _ hA₂) (hmul₃₂ _ hD₁ _ hC₂))
    (U₃.add_mem (hmul₃ _ (hU₂_le hC₁) _ (hU₂_le hB₂)) (hmul₃ _ hD₁ _ hD₂))

/-- Positive witness: `Fin 4 ⊕ Fin 4` admits a strongly regular design. -/
lemma exists_isStronglyRegularDesign_fin4_sum_fin4 :
    ∃ W : Submodule ℝ (Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ), IsStronglyRegularDesign W := by
  let f : Fin 4 ⊕ Fin 4 → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hf0 : fibreDiag f 0 = Matrix.fromBlocks 1 0 0 0 := by
    ext (x | x) (y | y) <;> simp [f, fibreDiag_apply, Matrix.one_apply]
  have hf1 : fibreDiag f 1 = Matrix.fromBlocks 0 0 0 1 := by
    ext (x | x) (y | y) <;> simp [f, fibreDiag_apply, Matrix.one_apply]
  let blk : Fin 10 → Fin 2 × Fin 2 := fun i ↦
    if i.val < 3 then (0, 0) else if i.val < 5 then (0, 1) else if i.val < 7 then (1, 0) else (1, 1)
  have hblk_fn : ∀ i : Fin 10,
      fibreDiag f (blk i).1 * srgDesignBasis i * fibreDiag f (blk i).2 = srgDesignBasis i :=
    fun i ↦ by fin_cases i <;> simp [blk, hf0, hf1, srgDesignBasis, Matrix.fromBlocks_multiply]
  have huniq : ∀ i : Fin 10, ∀ a b : Fin 2,
      fibreDiag f a * srgDesignBasis i * fibreDiag f b = srgDesignBasis i ↔ (a, b) = blk i :=
    fun i a b ↦ ⟨fun hab ↦ Prod.ext_iff.mpr (fibreDiag_mul_eq_unique
        (srgDesignBasis_isCoherentBasis.isZeroOne i)
        (srgDesignBasis_isCoherentBasis.ne_zero i) hab (hblk_fn i)),
      fun heq ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; exact hblk_fn i⟩
  refine ⟨Submodule.span ℝ (Set.range srgDesignBasis), srgDesignBasis_isCoherentAlgebra,
    srgDesignBasis, f, srgDesignBasis_isCoherentBasis,
    fun a ↦ match a with | 0 => ⟨0, hf0.symm⟩ | 1 => ⟨7, hf1.symm⟩,
    fun i ↦ ⟨(blk i).1, (blk i).2, hblk_fn i⟩, fun a b ↦ ?_, fun i a ha ↦ ?_⟩
  · rw [show (Finset.univ.filter fun i : Fin 10 ↦
        fibreDiag f a * srgDesignBasis i * fibreDiag f b = srgDesignBasis i) =
        Finset.univ.filter fun i : Fin 10 ↦ (a, b) = blk i by ext i; simp [huniq i a b]]
    fin_cases a <;> fin_cases b <;> decide
  · have hpair := (huniq i a a).mp ha
    fin_cases i <;> fin_cases a <;> simp [blk] at hpair ⊢ <;>
      simp [srgDesignBasis, Matrix.fromBlocks_transpose, srgDesignH_symm]

/-- Positive witness: `Fin 4 ⊕ Fin 4` admits a coherent algebra of type `![![3, 2], ![2, 3]]`. -/
lemma exists_hasCoherentType_fin4_sum_fin4 :
    ∃ W : Submodule ℝ (Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ),
      HasCoherentType W (![![3, 2], ![2, 3]] : Matrix (Fin 2) (Fin 2) ℕ) :=
  let ⟨W, hW⟩ := exists_isStronglyRegularDesign_fin4_sum_fin4; ⟨W, hW.hasCoherentType⟩
/-- Non-vacuity witness for `IsStronglyRegularDesign` on a nontrivial vertex type. -/
lemma exists_isStronglyRegularDesign :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (W : Submodule ℝ (Matrix X X ℝ)), IsStronglyRegularDesign W :=
  let ⟨W, hW⟩ := exists_isStronglyRegularDesign_fin4_sum_fin4
  ⟨Fin 4 ⊕ Fin 4, inferInstance, inferInstance, inferInstance, W, hW⟩
/-- Non-vacuity witness for `HasCoherentType` on nontrivial vertex and fibre types. -/
lemma exists_hasCoherentType :
    ∃ (X F : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (_ : Fintype F) (_ : DecidableEq F) (_ : Nontrivial F)
      (W : Submodule ℝ (Matrix X X ℝ)) (T : Matrix F F ℕ), HasCoherentType W T :=
  let ⟨W, hW⟩ := exists_hasCoherentType_fin4_sum_fin4
  ⟨Fin 4 ⊕ Fin 4, Fin 2, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, W,
    (![![3, 2], ![2, 3]] : Matrix (Fin 2) (Fin 2) ℕ), hW⟩
/-- Negative witness: `⊤` on `Fin 2` has dimension `4 ≠ 10`, so it is not a strongly regular
design. -/
lemma not_isStronglyRegularDesign_top_fin_two :
    ¬ IsStronglyRegularDesign (⊤ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h; have hdim := h.finrank_eq
  rw [finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at hdim; omega
/-- Negative witness: `⊤` on `Fin 2` has dimension `4 ≠ 10`, so it does not have coherent type
`![![3, 2], ![2, 3]]`. -/
lemma not_hasCoherentType_top_fin_two :
    ¬ HasCoherentType (⊤ : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (![![3, 2], ![2, 3]] : Matrix (Fin 2) (Fin 2) ℕ) := fun h ↦ by
  have hdim := h.finrank_eq
  rw [finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at hdim
  norm_num at hdim
/-- Non-tautology witness for `IsStronglyRegularDesign` on a nontrivial vertex type. -/
lemma exists_not_isStronglyRegularDesign :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (W : Submodule ℝ (Matrix X X ℝ)), ¬ IsStronglyRegularDesign W :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, not_isStronglyRegularDesign_top_fin_two⟩
/-- Non-tautology witness for `HasCoherentType` on nontrivial vertex and fibre types. -/
lemma exists_not_hasCoherentType :
    ∃ (X F : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (_ : Fintype F) (_ : DecidableEq F) (_ : Nontrivial F)
      (W : Submodule ℝ (Matrix X X ℝ)) (T : Matrix F F ℕ), ¬ HasCoherentType W T :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⊤, (![![3, 2], ![2, 3]] : Matrix (Fin 2) (Fin 2) ℕ),
    not_hasCoherentType_top_fin_two⟩
end Witnesses
end AssociationScheme

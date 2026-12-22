module

public import PaperLib.LinearAlgebra.Matrix.InverseSubmatrixNullity
public import Mathlib.Algebra.MvPolynomial.Eval
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Digraph Transfer-Matrix Support, Vertex-Disjoint Path Capacity, and Upper Bound

This module develops the foundational graph-theoretic and linear-algebraic machinery for
transfer resolvents `((1 - G)⁻¹)_{I, J}` of digraph-supported matrices:

1. **Matrix support and symbolic adjacency**: `Digraph.IsMatrixSupported` (`G i j = 0` whenever
   `¬ D.Adj j i`, so `G i j` carries the weight of arc `j → i`), `Digraph.arcWeightMatrix`, and
   `Digraph.symbolicAdjMatrix` over `MvPolynomial {e : V × V // D.Adj e.1 e.2} K`.
2. **Vertex-disjoint path capacity and Menger duality**: `Digraph.maxVertexDisjointPaths` with
   full `sSup`/cardinal/separator APIs via `TauCeti`'s set-to-set Menger theorem
   (`TauCeti.exists_paths_setSeparator_card_eq`).
3. **Van der Woude's unconditional upper bound**: for every field `K`, finite digraph
   `D : Digraph V`, and `D`-supported matrix `G` with `IsUnit (1 - G).det`,
   `(((1 - G)⁻¹)_{I, J}).rank ≤ D.maxVertexDisjointPaths J I`
   (`Digraph.rank_inv_one_sub_submatrix_le` and `Digraph.rank_inv_one_sub_submatrix_embedding_le`),
   proved via Fiedler–Markham nullity (`Matrix.rank_inv_submatrix_le_of_partition_eq_zero`) on the
   reachability-from-`J`-avoiding-`X` partition around a minimum `J`–`I` separator `X`.

## Main declarations

* `Digraph.IsMatrixSupported`, `Digraph.arcWeightMatrix`, `Digraph.symbolicAdjMatrix`
* `Digraph.maxVertexDisjointPaths`, `Digraph.exists_vertexDisjointPaths_eq`,
  `Digraph.le_maxVertexDisjointPaths_iff`, `Digraph.exists_separator_card_eq_maxVertexDisjointPaths`
* `Digraph.rank_inv_one_sub_submatrix_le`, `Digraph.rank_inv_one_sub_submatrix_embedding_le`

## References

* Antoine Legat, Julien M. Hendrickx, *Path-Based Conditions for Local Network Identifiability
  -- Full Version*, arXiv:2110.00126 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Digraph

open Finset Matrix TauCeti

section MatrixSupport

variable {V K : Type*}

/-- A square matrix `G : Matrix V V K` is *supported* on a digraph `D : Digraph V` when every
entry `G i j` vanishes unless `D` has a directed arc from `j` to `i` (`D.Adj j i`). In
transfer-matrix notation, `G i j` represents the weight of arc `j → i`. -/
def IsMatrixSupported [Zero K] (D : Digraph V) (G : Matrix V V K) : Prop :=
  ∀ i j, ¬ D.Adj j i → G i j = 0

theorem isMatrixSupported_def [Zero K] (D : Digraph V) (G : Matrix V V K) :
    D.IsMatrixSupported G ↔ ∀ i j, ¬ D.Adj j i → G i j = 0 := Iff.rfl

/-- Entrywise vanishing of a `D`-supported matrix at any non-arc `(j, i)`. -/
theorem IsMatrixSupported.eq_zero [Zero K] {D : Digraph V} {G : Matrix V V K}
    (hG : D.IsMatrixSupported G) {i j : V} (hnot : ¬ D.Adj j i) : G i j = 0 :=
  hG i j hnot

@[simp]
theorem isMatrixSupported_zero [Zero K] (D : Digraph V) :
    D.IsMatrixSupported (0 : Matrix V V K) := fun _ _ _ ↦ rfl

/-- Applying a zero-preserving map entrywise preserves `Digraph.IsMatrixSupported`. -/
theorem IsMatrixSupported.map {L : Type*} [Zero K] [Zero L] {D : Digraph V} {G : Matrix V V K}
    (hG : D.IsMatrixSupported G) {f : K → L} (hf : f 0 = 0) :
    D.IsMatrixSupported (G.map f) := fun i j hnot ↦ by
  simp only [Matrix.map_apply]
  rw [hG i j hnot, hf]

/-- Sum of two `D`-supported matrices is `D`-supported. -/
theorem IsMatrixSupported.add [AddMonoid K] {D : Digraph V} {G₁ G₂ : Matrix V V K}
    (h₁ : D.IsMatrixSupported G₁) (h₂ : D.IsMatrixSupported G₂) :
    D.IsMatrixSupported (G₁ + G₂) := fun i j hnot ↦ by
  simp [h₁ i j hnot, h₂ i j hnot]

/-- Negation of a `D`-supported matrix is `D`-supported. -/
theorem IsMatrixSupported.neg [AddGroup K] {D : Digraph V} {G : Matrix V V K}
    (hG : D.IsMatrixSupported G) : D.IsMatrixSupported (-G) := fun i j hnot ↦ by
  simp [hG i j hnot]

/-- Difference of two `D`-supported matrices is `D`-supported. -/
theorem IsMatrixSupported.sub [AddGroup K] {D : Digraph V} {G₁ G₂ : Matrix V V K}
    (h₁ : D.IsMatrixSupported G₁) (h₂ : D.IsMatrixSupported G₂) :
    D.IsMatrixSupported (G₁ - G₂) := fun i j hnot ↦ by
  simp [h₁ i j hnot, h₂ i j hnot]

/-- Scalar multiple of a `D`-supported matrix is `D`-supported. -/
theorem IsMatrixSupported.smul {R : Type*} [MonoidWithZero R] [AddMonoid K] [DistribMulAction R K]
    {D : Digraph V} {G : Matrix V V K} (r : R) (hG : D.IsMatrixSupported G) :
    D.IsMatrixSupported (r • G) := fun i j hnot ↦ by
  simp [hG i j hnot]

/-- Monotonicity of `Digraph.IsMatrixSupported` under subdigraph inclusion `D₁ ≤ D₂`. -/
theorem IsMatrixSupported.mono [Zero K] {D₁ D₂ : Digraph V} (hD : D₁ ≤ D₂) {G : Matrix V V K}
    (hG : D₁.IsMatrixSupported G) : D₂.IsMatrixSupported G :=
  fun i j hnot ↦ hG i j fun h ↦ hnot (hD h)

/-- The `V × V` matrix over `R` associated with an arc weight assignment `x` on the directed arcs
`{e : V × V // D.Adj e.1 e.2}` of `D`, placing `x e` at entry `(e.1.2, e.1.1)` (the weight of
arc `e.1.1 → e.1.2`) and `0` on non-arcs. -/
noncomputable def arcWeightMatrix {R : Type*} [Zero R] (D : Digraph V)
    (x : {e : V × V // D.Adj e.1 e.2} → R) : Matrix V V R := by
  classical
  exact Matrix.of fun i j ↦ if h : D.Adj j i then x ⟨(j, i), h⟩ else 0

theorem arcWeightMatrix_def {R : Type*} [Zero R] (D : Digraph V)
    (x : {e : V × V // D.Adj e.1 e.2} → R) :
    D.arcWeightMatrix x =
      by classical exact Matrix.of fun i j ↦ if h : D.Adj j i then x ⟨(j, i), h⟩ else 0 := rfl

@[simp, grind =]
theorem arcWeightMatrix_apply_of_adj {R : Type*} [Zero R] (D : Digraph V)
    (x : {e : V × V // D.Adj e.1 e.2} → R) {i j : V} (h : D.Adj j i) :
    D.arcWeightMatrix x i j = x ⟨(j, i), h⟩ := by
  classical
  simp [arcWeightMatrix_def, h]

@[simp, grind =]
theorem arcWeightMatrix_apply_of_not_adj {R : Type*} [Zero R] (D : Digraph V)
    (x : {e : V × V // D.Adj e.1 e.2} → R) {i j : V} (h : ¬ D.Adj j i) :
    D.arcWeightMatrix x i j = 0 := by
  classical
  simp [arcWeightMatrix_def, h]

@[simp, grind =]
theorem isMatrixSupported_arcWeightMatrix {R : Type*} [Zero R] (D : Digraph V)
    (x : {e : V × V // D.Adj e.1 e.2} → R) :
    D.IsMatrixSupported (D.arcWeightMatrix x) :=
  fun _ _ hnot ↦ D.arcWeightMatrix_apply_of_not_adj x hnot

/-- Entrywise application of a zero-preserving map commutes with `Digraph.arcWeightMatrix`. -/
theorem arcWeightMatrix_map {R S : Type*} [Zero R] [Zero S] (D : Digraph V)
    (x : {e : V × V // D.Adj e.1 e.2} → R) {f : R → S} (hf : f 0 = 0) :
    (D.arcWeightMatrix x).map f = D.arcWeightMatrix (f ∘ x) := by
  ext i j
  by_cases h : D.Adj j i <;> simp [h, hf]

/-- Every `D`-supported matrix arises as `D.arcWeightMatrix x` for an arc-weight vector `x`. -/
theorem exists_arcWeightMatrix_eq_of_isMatrixSupported [Zero K] {D : Digraph V}
    {G : Matrix V V K} (hG : D.IsMatrixSupported G) :
    ∃ x : {e : V × V // D.Adj e.1 e.2} → K, D.arcWeightMatrix x = G := by
  refine ⟨fun e ↦ G e.val.2 e.val.1, ?_⟩
  ext i j
  by_cases h : D.Adj j i
  · simp [h]
  · simp [h, hG i j h]

/-- The symbolic adjacency matrix of `D` over the multivariate polynomial ring
`MvPolynomial {e : V × V // D.Adj e.1 e.2} K`, placing indeterminate `MvPolynomial.X e` at
entry `(e.1.2, e.1.1)` and `0` on non-arcs. -/
noncomputable def symbolicAdjMatrix (K : Type*) [CommSemiring K] (D : Digraph V) :
    Matrix V V (MvPolynomial {e : V × V // D.Adj e.1 e.2} K) :=
  D.arcWeightMatrix MvPolynomial.X

theorem symbolicAdjMatrix_def (K : Type*) [CommSemiring K] (D : Digraph V) :
    D.symbolicAdjMatrix K = D.arcWeightMatrix MvPolynomial.X := rfl

@[simp, grind =]
theorem symbolicAdjMatrix_apply_of_adj (K : Type*) [CommSemiring K] (D : Digraph V)
    {i j : V} (h : D.Adj j i) :
    D.symbolicAdjMatrix K i j = MvPolynomial.X ⟨(j, i), h⟩ :=
  D.arcWeightMatrix_apply_of_adj MvPolynomial.X h

@[simp, grind =]
theorem symbolicAdjMatrix_apply_of_not_adj (K : Type*) [CommSemiring K] (D : Digraph V)
    {i j : V} (h : ¬ D.Adj j i) :
    D.symbolicAdjMatrix K i j = 0 :=
  D.arcWeightMatrix_apply_of_not_adj MvPolynomial.X h

@[simp, grind =]
theorem isMatrixSupported_symbolicAdjMatrix (K : Type*) [CommSemiring K] (D : Digraph V) :
    D.IsMatrixSupported (D.symbolicAdjMatrix K) :=
  D.isMatrixSupported_arcWeightMatrix MvPolynomial.X

@[simp, grind =]
theorem map_eval_symbolicAdjMatrix (K : Type*) [CommSemiring K] (D : Digraph V)
    (x : {e : V × V // D.Adj e.1 e.2} → K) :
    (D.symbolicAdjMatrix K).map (MvPolynomial.eval x) = D.arcWeightMatrix x := by
  rw [symbolicAdjMatrix_def, D.arcWeightMatrix_map _ (MvPolynomial.eval x).map_zero]
  ext i j
  by_cases h : D.Adj j i <;> simp [h]

end MatrixSupport

section MaxVertexDisjointPaths

variable {V : Type*}

/-- The maximum cardinality of a family of pairwise vertex-disjoint directed paths in `D`
starting in `J` and ending in `I`. -/
noncomputable def maxVertexDisjointPaths (D : Digraph V) (J I : Finset V) : ℕ :=
  sSup {k : ℕ | ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
    (∀ i, a i ∈ J) ∧ (∀ i, b i ∈ I) ∧ (∀ i, (P i).IsPath) ∧
      Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices}

theorem maxVertexDisjointPaths_def (D : Digraph V) (J I : Finset V) :
    D.maxVertexDisjointPaths J I =
      sSup {k : ℕ | ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
        (∀ i, a i ∈ J) ∧ (∀ i, b i ∈ I) ∧ (∀ i, (P i).IsPath) ∧
          Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices} := rfl

private lemma vertexDisjointPaths_card_le_left {D : Digraph V} {J : Finset V} {k : ℕ}
    {a b : Fin k → V} {P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)}
    (ha : ∀ i, a i ∈ J) (hdisj : Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices) :
    k ≤ #J := by
  let f : Fin k → J := fun i ↦ ⟨a i, ha i⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : a i = a j := congrArg Subtype.val hij
    have ha_i : a i ∈ (P i).vertices := @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ (P i)
    have ha_j : a j ∈ (P j).vertices := @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ _ _ (P j)
    exact hdisj hne ha_i (by rw [hval]; exact ha_j)
  simpa using Fintype.card_le_of_injective f hfinj

private lemma vertexDisjointPaths_card_le_right {D : Digraph V} {I : Finset V} {k : ℕ}
    {a b : Fin k → V} {P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)}
    (hb : ∀ i, b i ∈ I) (hdisj : Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices) :
    k ≤ #I := by
  let f : Fin k → I := fun i ↦ ⟨b i, hb i⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : b i = b j := congrArg Subtype.val hij
    have hb_i : b i ∈ (P i).vertices := @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ (P i)
    have hb_j : b j ∈ (P j).vertices := @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ _ _ (P j)
    exact hdisj hne hb_i (by rw [hval]; exact hb_j)
  simpa using Fintype.card_le_of_injective f hfinj

private lemma vertexDisjointPaths_set_nonempty (D : Digraph V) (J I : Finset V) :
    (0 : ℕ) ∈ {k : ℕ | ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
      (∀ i, a i ∈ J) ∧ (∀ i, b i ∈ I) ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices} :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0⟩

private lemma vertexDisjointPaths_set_bddAbove (D : Digraph V) (J I : Finset V) :
    BddAbove {k : ℕ | ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
      (∀ i, a i ∈ J) ∧ (∀ i, b i ∈ I) ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices} :=
  ⟨#J, fun _ ⟨_, _, _, ha, _, _, hdisj⟩ ↦ vertexDisjointPaths_card_le_left ha hdisj⟩

/-- Existence of a family of `D.maxVertexDisjointPaths J I` pairwise vertex-disjoint `J`–`I`
directed paths achieving the supremum. -/
theorem exists_vertexDisjointPaths_eq (D : Digraph V) (J I : Finset V) :
    ∃ (a b : Fin (D.maxVertexDisjointPaths J I) → V)
      (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
      (∀ i, a i ∈ J) ∧ (∀ i, b i ∈ I) ∧ (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices :=
  Nat.sSup_mem ⟨0, vertexDisjointPaths_set_nonempty D J I⟩ (vertexDisjointPaths_set_bddAbove D J I)

/-- Characterization of `k ≤ D.maxVertexDisjointPaths J I` by existence of `k` pairwise
vertex-disjoint directed paths from `J` to `I`. -/
theorem le_maxVertexDisjointPaths_iff (D : Digraph V) (J I : Finset V) (k : ℕ) :
    k ≤ D.maxVertexDisjointPaths J I ↔
      ∃ (a b : Fin k → V) (P : ∀ i, TauCeti.ArrowWalk D.AdjHom (a i) (b i)),
        (∀ i, a i ∈ J) ∧ (∀ i, b i ∈ I) ∧ (∀ i, (P i).IsPath) ∧
          Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices := by
  constructor
  · intro hk
    obtain ⟨a, b, P, ha, hb, hpath, hdisj⟩ := D.exists_vertexDisjointPaths_eq J I
    refine ⟨fun i ↦ a (Fin.castLE hk i), fun i ↦ b (Fin.castLE hk i),
      fun i ↦ P (Fin.castLE hk i), fun i ↦ ha _, fun i ↦ hb _, fun i ↦ hpath _,
      fun i j hij ↦ hdisj fun h ↦ hij (Fin.castLE_injective hk h)⟩
  · intro h
    exact le_csSup (vertexDisjointPaths_set_bddAbove D J I) h

/-- The maximum number of vertex-disjoint paths from `J` to `I` is at most `#J`. -/
theorem maxVertexDisjointPaths_le_card_left (D : Digraph V) (J I : Finset V) :
    D.maxVertexDisjointPaths J I ≤ #J := by
  obtain ⟨_, _, _, ha, _, _, hdisj⟩ := D.exists_vertexDisjointPaths_eq J I
  exact vertexDisjointPaths_card_le_left ha hdisj

/-- The maximum number of vertex-disjoint paths from `J` to `I` is at most `#I`. -/
theorem maxVertexDisjointPaths_le_card_right (D : Digraph V) (J I : Finset V) :
    D.maxVertexDisjointPaths J I ≤ #I := by
  obtain ⟨_, _, _, _, hb, _, hdisj⟩ := D.exists_vertexDisjointPaths_eq J I
  exact vertexDisjointPaths_card_le_right hb hdisj

@[simp, grind =]
theorem maxVertexDisjointPaths_empty_left (D : Digraph V) (I : Finset V) :
    D.maxVertexDisjointPaths ∅ I = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using D.maxVertexDisjointPaths_le_card_left ∅ I)

@[simp, grind =]
theorem maxVertexDisjointPaths_empty_right (D : Digraph V) (J : Finset V) :
    D.maxVertexDisjointPaths J ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using D.maxVertexDisjointPaths_le_card_right J ∅)

/-- Monotonicity of `Digraph.maxVertexDisjointPaths` in the source set `J`. -/
theorem maxVertexDisjointPaths_mono_left (D : Digraph V) {J₁ J₂ : Finset V} (hJ : J₁ ⊆ J₂)
    (I : Finset V) : D.maxVertexDisjointPaths J₁ I ≤ D.maxVertexDisjointPaths J₂ I := by
  rw [le_maxVertexDisjointPaths_iff]
  obtain ⟨a, b, P, ha, hb, hpath, hdisj⟩ := D.exists_vertexDisjointPaths_eq J₁ I
  exact ⟨a, b, P, fun i ↦ hJ (ha i), hb, hpath, hdisj⟩

/-- Monotonicity of `Digraph.maxVertexDisjointPaths` in the target set `I`. -/
theorem maxVertexDisjointPaths_mono_right (D : Digraph V) (J : Finset V) {I₁ I₂ : Finset V}
    (hI : I₁ ⊆ I₂) : D.maxVertexDisjointPaths J I₁ ≤ D.maxVertexDisjointPaths J I₂ := by
  rw [le_maxVertexDisjointPaths_iff]
  obtain ⟨a, b, P, ha, hb, hpath, hdisj⟩ := D.exists_vertexDisjointPaths_eq J I₁
  exact ⟨a, b, P, ha, fun i ↦ hI (hb i), hpath, hdisj⟩

/-- Weak duality: any `J`–`I` vertex separator `X` has size at least
`D.maxVertexDisjointPaths J I`. -/
theorem maxVertexDisjointPaths_le_card_of_separator (D : Digraph V) {J I X : Finset V}
    (hX : ∀ j ∈ J, ∀ i ∈ I, ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) j i) :
    D.maxVertexDisjointPaths J I ≤ #X := by
  obtain ⟨_, _, _, ha, hb, _, hdisj⟩ := D.exists_vertexDisjointPaths_eq J I
  simpa using TauCeti.card_le_card_of_forall_not_reachableAvoiding ha hb hdisj hX

/-- **Menger's min-max theorem for `maxVertexDisjointPaths`**: on a finite digraph `D`, there
exists a `J`–`I` vertex separator `X : Finset V` of cardinality equal to
`D.maxVertexDisjointPaths J I`. -/
theorem exists_separator_card_eq_maxVertexDisjointPaths [Finite V] (D : Digraph V)
    (J I : Finset V) :
    ∃ X : Finset V,
      (∀ j ∈ J, ∀ i ∈ I, ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) j i) ∧
        #X = D.maxVertexDisjointPaths J I := by
  obtain ⟨k, a, b, P, X, ha, hb, hpath, _, hdisj, hX, hk⟩ :=
    TauCeti.exists_paths_setSeparator_card_eq (Q := D.AdjHom) J I
  refine ⟨X, hX, ?_⟩
  have hle : k ≤ D.maxVertexDisjointPaths J I :=
    (D.le_maxVertexDisjointPaths_iff J I k).mpr ⟨a, b, P, ha, hb, hpath, hdisj⟩
  have hge : D.maxVertexDisjointPaths J I ≤ #X := D.maxVertexDisjointPaths_le_card_of_separator hX
  omega

end MaxVertexDisjointPaths

section UpperBound

/-- Reindexing an embedding-indexed submatrix to its image subsets preserves matrix rank. -/
theorem rank_submatrix_embedding_eq_image {V K α β : Type*} [CommSemiring K]
    [DecidableEq V] [Fintype α] [Fintype β] (M : Matrix V V K) (ιA : α ↪ V) (ιB : β ↪ V) :
    (M.submatrix ιA ιB).rank =
      (M.submatrix (Subtype.val : ↥(Finset.univ.image ιA) → V)
        (Subtype.val : ↥(Finset.univ.image ιB) → V)).rank := by
  let eA : α ≃ ↥(Finset.univ.image ιA) :=
    Equiv.ofBijective (fun a ↦ ⟨ιA a, Finset.mem_image_of_mem ιA (Finset.mem_univ a)⟩)
      ⟨fun _ _ h ↦ ιA.injective (congrArg Subtype.val h), fun ⟨_, hv⟩ ↦ by
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hv
        exact ⟨a, Subtype.ext ha⟩⟩
  let eB : β ≃ ↥(Finset.univ.image ιB) :=
    Equiv.ofBijective (fun b ↦ ⟨ιB b, Finset.mem_image_of_mem ιB (Finset.mem_univ b)⟩)
      ⟨fun _ _ h ↦ ιB.injective (congrArg Subtype.val h), fun ⟨_, hv⟩ ↦ by
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hv
        exact ⟨b, Subtype.ext hb⟩⟩
  have hsub : M.submatrix ιA ιB =
      (M.submatrix (Subtype.val : ↥(Finset.univ.image ιA) → V)
        (Subtype.val : ↥(Finset.univ.image ιB) → V)).submatrix eA eB := by
    ext a b
    rfl
  rw [hsub, rank_submatrix]

/-- **Van der Woude upper bound** (`Finset` form): for any field `K`, finite digraph
`D : Digraph V`, and `D`-supported matrix `G` with `IsUnit (1 - G).det`, the transfer submatrix
`((1 - G)⁻¹)_{I, J}` has rank at most `D.maxVertexDisjointPaths J I`. -/
theorem rank_inv_one_sub_submatrix_le {V K : Type*} [Field K] [Fintype V] [DecidableEq V]
    {D : Digraph V} {G : Matrix V V K} (hsupp : D.IsMatrixSupported G)
    (hdet : IsUnit (1 - G).det) (I J : Finset V) :
    (((1 - G)⁻¹).submatrix (fun i : I ↦ i.val) (fun j : J ↦ j.val)).rank ≤
      D.maxVertexDisjointPaths J I := by
  classical
  obtain ⟨X, hX, hXcard⟩ := D.exists_separator_card_eq_maxVertexDisjointPaths J I
  let S : Finset V := Finset.univ.filter fun v ↦
    v ∉ X ∧ ∃ j ∈ J, TauCeti.ReachableAvoiding D.AdjHom (X : Set V) j v
  let Z : Finset V := (S ∪ X)ᶜ
  have hSX : Disjoint S X := Finset.disjoint_left.mpr fun v hvS hvX ↦
    ((Finset.mem_filter.mp hvS).2.1 hvX).elim
  have hSZ : Disjoint S Z := Finset.disjoint_left.mpr fun v hvS hvZ ↦
    (Finset.mem_compl.mp hvZ (Finset.mem_union_left X hvS)).elim
  have hXZ : Disjoint X Z := Finset.disjoint_left.mpr fun v hvX hvZ ↦
    (Finset.mem_compl.mp hvZ (Finset.mem_union_right S hvX)).elim
  have hpart : S ∪ X ∪ Z = Finset.univ := Finset.union_compl (S ∪ X)
  have hJ : J ⊆ S ∪ X := by
    intro j hj
    by_cases hjX : j ∈ X
    · exact Finset.mem_union_right S hjX
    · refine Finset.mem_union_left X (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjX, ?_⟩)
      exact ⟨j, hj, TauCeti.ReachableAvoiding.refl hjX⟩
  have hI : I ⊆ Z ∪ X := by
    intro i hi
    by_cases hiX : i ∈ X
    · exact Finset.mem_union_right Z hiX
    · refine Finset.mem_union_left X (Finset.mem_compl.mpr fun hiSX ↦ ?_)
      rcases Finset.mem_union.mp hiSX with hiS | hiX'
      · obtain ⟨j, hj, hreach⟩ := (Finset.mem_filter.mp hiS).2.2
        exact hX j hj i hi hreach
      · exact hiX hiX'
  have hzero : (1 - G).submatrix (Subtype.val : Z → V) (Subtype.val : S → V) = 0 := by
    ext ⟨z, hzZ⟩ ⟨s, hsS⟩
    have hzs : z ≠ s := fun h ↦ Finset.disjoint_left.mp hSZ hsS (h ▸ hzZ)
    have hnot_adj : ¬ D.Adj s z := by
      intro hadj
      have hzX : z ∉ X := fun hzX ↦ Finset.disjoint_left.mp hXZ hzX hzZ
      obtain ⟨_, _, j, hj, hreach⟩ := Finset.mem_filter.mp hsS
      have hreach_z : TauCeti.ReachableAvoiding D.AdjHom (X : Set V) j z :=
        hreach.tail ⟨hadj⟩ hzX
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzX, j, hj, hreach_z⟩
      exact Finset.disjoint_left.mp hSZ hzS hzZ
    simp [Matrix.submatrix_apply, Matrix.one_apply_ne hzs, hsupp.eq_zero hnot_adj]
  exact (Matrix.rank_inv_submatrix_le_of_partition_eq_zero
      hdet hSX hSZ hXZ hpart hI hJ hzero).trans_eq hXcard

/-- **Van der Woude upper bound** (`Embedding` form): for injective embeddings `ιI : α ↪ V` and
`ιJ : β ↪ V`,
`(((1 - G)⁻¹).submatrix ιI ιJ).rank ≤ D.maxVertexDisjointPaths (univ.image ιJ) (univ.image ιI)`. -/
theorem rank_inv_one_sub_submatrix_embedding_le {V K α β : Type*} [Field K] [Fintype V]
    [DecidableEq V] [Fintype α] [Fintype β] {D : Digraph V} {G : Matrix V V K}
    (hsupp : D.IsMatrixSupported G) (hdet : IsUnit (1 - G).det) (ιI : α ↪ V) (ιJ : β ↪ V) :
    (((1 - G)⁻¹).submatrix ιI ιJ).rank ≤
      D.maxVertexDisjointPaths (Finset.univ.image ιJ) (Finset.univ.image ιI) := by
  rw [rank_submatrix_embedding_eq_image]
  exact rank_inv_one_sub_submatrix_le hsupp hdet _ _

end UpperBound

end Digraph

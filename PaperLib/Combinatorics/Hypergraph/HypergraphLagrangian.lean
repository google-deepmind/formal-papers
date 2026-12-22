module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Hypergraph.TuranDensity
public import PaperLib.LinearAlgebra.NonnegativeTensor.WeakPerron

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Hypergraph Lagrangian, Combinatorial Upper Bound, and Lagrangian Density

Continuous and extremal theory of the **hypergraph Lagrangian** `λ(H)` (Motzkin–Straus,
Frankl–Rödl, Sidorenko) and the **Lagrangian density** `π_λ(F)` for finite `r`-uniform hypergraphs
over `TauCeti.UniformHypergraph`:

1. **Lagrangian polynomial (`lagrangianEval`)**: `H.lagrangianEval x = ∑ e ∈ H.edges, ∏ v ∈ e, x v`,
   continuity, nonnegativity on `ℝ≥0^V`, edge monotonicity, equivariance under `mapEquiv` and
   `Iso`, and degree-`r` homogeneity (`lagrangianEval_smul`).
2. **Hypergraph Lagrangian (`simplexLagrangian`)**: `H.simplexLagrangian = sSup (H.lagrangianEval ''
   Hypermatrix.probSimplex V)`, nonnegativity (handling both empty and nonempty vertex types),
   simplex attainment via compactness, edge monotonicity, isomorphism invariance, embedding
   monotonicity, isolated-vertex invariance (`simplexLagrangian_activeCore` for `1 ≤ r`), the
   combinatorial upper bound `(r.factorial : ℝ) * H.lagrangianEval x ≤ (∑ v, x v) ^ r` (`r! *
   λ(H) ≤ 1`), and the homogeneous form
   `H.lagrangianEval x ≤ H.simplexLagrangian * (∑ v, x v) ^ r`.
3. **Exact Lagrangians of complete hypergraphs**: `(complete r V).simplexLagrangian =
   ((Fintype.card V).choose r : ℝ) * (Fintype.card V : ℝ)⁻¹ ^ r` for nonempty finite `V`,
   specialization to `complete r (Fin r)` (`(r : ℝ)⁻¹ ^ r`) and `complete 1 V` (`1`).
4. **Lagrangian density (`lagrangianDensity`)**: `F.lagrangianDensity = π_λ(F)`, bounds `0 ≤ π_λ(F)
   ≤ 1`, embedding-free upper bound `(r.factorial : ℝ) * H.simplexLagrangian ≤ F.lagrangianDensity`
   and its embedding contrapositive, monotonicity under embeddings, isomorphism invariance,
   comparison `F.singleTuranDensity ≤ F.lagrangianDensity`, and
   `(complete r (Fin r)).lagrangianDensity = 0`.
5. **Non-vacuity and separation witnesses**: exact values
   `(complete 3 (Fin 3)).simplexLagrangian = 1 / 27`, `3! * λ(K_3^{(3)}) = 2 / 9`,
   `singleEdgeFin3.simplexLagrangian = 1 / 4`, and positive Lagrangian density lower bounds in
   uniformities `2` and `3`.

All results are proved under standard Lean axioms.

## Main declarations

- `TauCeti.UniformHypergraph.lagrangianEval`, `lagrangianEval_def`, `continuous_lagrangianEval`,
  `lagrangianEval_nonneg`, `lagrangianEval_eq_zero_of_edges_empty`, `lagrangianEval_empty`,
  `lagrangianEval_mono_edges`, `lagrangianEval_mapEquiv`, `Iso.lagrangianEval_eq`,
  `lagrangianEval_smul`, `lagrangianEval_const`
- `TauCeti.UniformHypergraph.simplexLagrangian`, `simplexLagrangian_def`,
  `simplexLagrangian_nonneg`, `lagrangianEval_le_simplexLagrangian`, `simplexLagrangian_le_iff`,
  `exists_probSimplex_lagrangianEval_eq`, `simplexLagrangian_eq_zero_of_edges_empty`,
  `simplexLagrangian_empty`, `simplexLagrangian_mono_edges`, `simplexLagrangian_mapEquiv`,
  `Iso.simplexLagrangian_eq`, `IsIso.simplexLagrangian_eq`, `simplexLagrangian_mono_of_embeds`,
  `factorial_mul_lagrangianEval_le_pow`, `factorial_mul_simplexLagrangian_le_one`,
  `lagrangianEval_le_simplexLagrangian_mul_pow`, `simplexLagrangian_activeCore`,
  `card_edges_div_pow_le_simplexLagrangian`
- `TauCeti.UniformHypergraph.simplexLagrangian_complete`, `simplexLagrangian_complete_fin`,
  `simplexLagrangian_complete_self`, `simplexLagrangian_complete_one`
- `TauCeti.UniformHypergraph.lagrangianDensity`, `lagrangianDensity_def`,
  `lagrangianDensity_nonneg`, `lagrangianDensity_le_one`,
  `factorial_mul_simplexLagrangian_le_lagrangianDensity`, `embeds_of_lagrangianDensity_lt`,
  `lagrangianDensity_mono_of_embeds`, `Iso.lagrangianDensity_eq`, `IsIso.lagrangianDensity_eq`,
  `singleTuranDensity_le_lagrangianDensity`, `lagrangianDensity_complete_self`
- `TauCeti.UniformHypergraph.simplexLagrangian_complete_three_three`,
  `factorial_mul_simplexLagrangian_complete_three_three`, `simplexLagrangian_singleEdgeFin3`,
  `lagrangianDensity_complete_three_three`, `one_half_le_lagrangianDensity_complete_two_three`,
  `three_fourths_le_lagrangianDensity_complete_three_five`

## References

* Jiang Zhou, Changjiang Bu, *Spectral characterizations of local structures of graphs and
  hypergraphs*, arXiv:2512.00896 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### Lagrangian polynomial of a uniform hypergraph -/

section LagrangianEval

variable {r : ℕ} {U V : Type*}

/-- The **Lagrangian polynomial** `p_H(x) = ∑ e ∈ H.edges, ∏ v ∈ e, x v` of an `r`-uniform
hypergraph `H`, evaluated at a vertex weight vector `x : V → ℝ`. -/
noncomputable def lagrangianEval (H : UniformHypergraph r V) (x : V → ℝ) : ℝ :=
  ∑ e ∈ H.edges, ∏ v ∈ e, x v

/-- Definitional unfolding of `H.lagrangianEval x`. -/
lemma lagrangianEval_def (H : UniformHypergraph r V) (x : V → ℝ) :
    H.lagrangianEval x = ∑ e ∈ H.edges, ∏ v ∈ e, x v := by rfl

/-- The Lagrangian polynomial `x ↦ H.lagrangianEval x` is continuous on `V → ℝ`. -/
theorem continuous_lagrangianEval (H : UniformHypergraph r V) : Continuous H.lagrangianEval :=
  continuous_finsetSum _ fun _ _ ↦ continuous_finsetProd _ fun v _ ↦ continuous_apply v

/-- On nonnegative vertex weights `x`, `H.lagrangianEval x` is nonnegative. -/
lemma lagrangianEval_nonneg (H : UniformHypergraph r V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    0 ≤ H.lagrangianEval x :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun v _ ↦ hx v

/-- Any `r`-uniform hypergraph with no edges has identically zero Lagrangian polynomial. -/
lemma lagrangianEval_eq_zero_of_edges_empty {H : UniformHypergraph r V} (hH : H.edges = ∅)
    (x : V → ℝ) : H.lagrangianEval x = 0 := by
  rw [lagrangianEval_def, hH, sum_empty]

/-- The empty `r`-uniform hypergraph has identically zero Lagrangian polynomial. -/
@[simp] lemma lagrangianEval_empty (r : ℕ) (V : Type*) (x : V → ℝ) :
    (empty r V).lagrangianEval x = 0 :=
  lagrangianEval_eq_zero_of_edges_empty edges_empty x

/-- Adding edges does not decrease `H.lagrangianEval x` on nonnegative vertex weights `x`. -/
theorem lagrangianEval_mono_edges {H₁ H₂ : UniformHypergraph r V} (hsub : H₁.edges ⊆ H₂.edges)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) : H₁.lagrangianEval x ≤ H₂.lagrangianEval x :=
  sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ prod_nonneg fun v _ ↦ hx v

/-- Pushing forward along a vertex bijection `φ : U ≃ V` transforms `lagrangianEval` by
precomposition with `φ`. -/
@[simp, grind =] theorem lagrangianEval_mapEquiv (H : UniformHypergraph r U) (φ : U ≃ V)
    (x : V → ℝ) : (H.mapEquiv φ).lagrangianEval x = H.lagrangianEval (x ∘ φ) := by
  rw [lagrangianEval_def, lagrangianEval_def, edges_mapEquiv, sum_map]
  refine sum_congr rfl fun e _ ↦ ?_
  change ∏ v ∈ e.map φ.toEmbedding, x v = ∏ u ∈ e, x (φ u)
  rw [prod_map]
  rfl

/-- An isomorphism `φ : F.Iso H` relates Lagrangian polynomials by precomposition. -/
theorem Iso.lagrangianEval_eq {F : UniformHypergraph r U} {H : UniformHypergraph r V} (φ : F.Iso H)
    (x : V → ℝ) : H.lagrangianEval x = F.lagrangianEval (x ∘ φ) := by
  have h := lagrangianEval_mapEquiv F φ.toEquiv x
  rw [φ.mapEquiv_eq] at h
  exact h

/-- The Lagrangian polynomial of an `r`-uniform hypergraph is homogeneous of degree `r`. -/
theorem lagrangianEval_smul (H : UniformHypergraph r V) (c : ℝ) (x : V → ℝ) :
    H.lagrangianEval (c • x) = c ^ r * H.lagrangianEval x := by
  rw [lagrangianEval_def, lagrangianEval_def, mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, H.edge_card e he]

/-- Evaluating the Lagrangian polynomial at a constant vector `fun _ ↦ c` gives
`(#H.edges : ℝ) * c ^ r`. -/
theorem lagrangianEval_const (H : UniformHypergraph r V) (c : ℝ) :
    H.lagrangianEval (fun _ ↦ c) = (#H.edges : ℝ) * c ^ r := by
  rw [lagrangianEval_def]
  calc ∑ e ∈ H.edges, ∏ _v ∈ e, c = ∑ e ∈ H.edges, c ^ r :=
        sum_congr rfl fun e he ↦ by rw [prod_const, H.edge_card e he]
    _ = (#H.edges : ℝ) * c ^ r := by rw [sum_const, nsmul_eq_mul]

end LagrangianEval

/-! ### Hypergraph Lagrangian and combinatorial bounds -/

section Lagrangian

variable {r : ℕ} {U V W : Type*}

private lemma isCompact_probSimplex (V : Type*) [Fintype V] :
    IsCompact (Hypermatrix.probSimplex V) := by
  have hClosed : IsClosed (Hypermatrix.probSimplex V) := by
    have hEq : Hypermatrix.probSimplex V =
        (⋂ i : V, { x : V → ℝ | 0 ≤ x i }) ∩ { x : V → ℝ | ∑ i : V, x i = 1 } := by
      ext x; simp [Hypermatrix.mem_probSimplex]
    rw [hEq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hSub : Hypermatrix.probSimplex V ⊆ Set.univ.pi fun _ : V ↦ Set.Icc (0 : ℝ) 1 :=
    fun x hx i _ ↦ ⟨(Hypermatrix.mem_probSimplex.mp hx).1 i,
      (Hypermatrix.mem_probSimplex.mp hx).2 ▸
        single_le_sum (fun j _ ↦ (Hypermatrix.mem_probSimplex.mp hx).1 j) (mem_univ i)⟩
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hClosed hSub

private lemma nonempty_probSimplex (V : Type*) [Fintype V] [Nonempty V] :
    (Hypermatrix.probSimplex V).Nonempty := by
  refine ⟨fun _ ↦ (Fintype.card V : ℝ)⁻¹, Hypermatrix.mem_probSimplex.mpr ⟨fun _ ↦ by positivity,
    ?_⟩⟩
  simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- The **hypergraph Lagrangian** `λ(H) = sup_{x ∈ Δ(V)} p_H(x)` of an `r`-uniform hypergraph `H`
on a finite vertex type `V`, where `Δ(V) = Hypermatrix.probSimplex V`. On an empty vertex type
`Δ(V) = ∅` and `sSup ∅ = 0`. -/
noncomputable def simplexLagrangian [Fintype V] (H : UniformHypergraph r V) : ℝ :=
  sSup (H.lagrangianEval '' Hypermatrix.probSimplex V)

/-- Definitional unfolding of `H.simplexLagrangian`. -/
lemma simplexLagrangian_def [Fintype V] (H : UniformHypergraph r V) :
    H.simplexLagrangian = sSup (H.lagrangianEval '' Hypermatrix.probSimplex V) := by rfl

private lemma bddAbove_lagrangianEval_probSimplex [Fintype V] (H : UniformHypergraph r V) :
    BddAbove (H.lagrangianEval '' Hypermatrix.probSimplex V) :=
  ((isCompact_probSimplex V).image H.continuous_lagrangianEval).bddAbove

/-- The hypergraph Lagrangian `H.simplexLagrangian` is nonnegative for every finite type `V`. -/
theorem simplexLagrangian_nonneg [Fintype V] (H : UniformHypergraph r V) :
    0 ≤ H.simplexLagrangian := by
  rw [simplexLagrangian_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩
  exact H.lagrangianEval_nonneg (Hypermatrix.mem_probSimplex.mp hx).1

/-- For every `x ∈ Hypermatrix.probSimplex V`, `H.lagrangianEval x ≤ H.simplexLagrangian`. -/
theorem lagrangianEval_le_simplexLagrangian [Fintype V] (H : UniformHypergraph r V) {x : V → ℝ}
    (hx : x ∈ Hypermatrix.probSimplex V) : H.lagrangianEval x ≤ H.simplexLagrangian :=
  le_csSup (bddAbove_lagrangianEval_probSimplex H) ⟨x, hx, rfl⟩

/-- On a nonempty finite vertex type `V`, `H.simplexLagrangian ≤ c` iff `H.lagrangianEval x ≤ c`
on the entire probability simplex `Hypermatrix.probSimplex V`. -/
theorem simplexLagrangian_le_iff [Fintype V] [Nonempty V] (H : UniformHypergraph r V) {c : ℝ} :
    H.simplexLagrangian ≤ c ↔ ∀ x ∈ Hypermatrix.probSimplex V, H.lagrangianEval x ≤ c := by
  refine ⟨fun h x hx ↦ (H.lagrangianEval_le_simplexLagrangian hx).trans h, fun h ↦ ?_⟩
  rw [simplexLagrangian_def]
  exact csSup_le ((nonempty_probSimplex V).image H.lagrangianEval)
    (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

/-- On a nonempty finite vertex type `V`, the supremum defining `H.simplexLagrangian` is attained
at some probability vector `x ∈ Hypermatrix.probSimplex V`. -/
theorem exists_probSimplex_lagrangianEval_eq [Fintype V] [Nonempty V] (H : UniformHypergraph r V) :
    ∃ x ∈ Hypermatrix.probSimplex V, H.lagrangianEval x = H.simplexLagrangian := by
  rcases (isCompact_probSimplex V).exists_isMaxOn (nonempty_probSimplex V)
    H.continuous_lagrangianEval.continuousOn with ⟨x, hx, hisMax⟩
  refine ⟨x, hx, ?_⟩
  rw [simplexLagrangian_def]
  exact (IsGreatest.csSup_eq (s := H.lagrangianEval '' Hypermatrix.probSimplex V)
    ⟨Set.mem_image_of_mem _ hx, by rintro _ ⟨y, hy, rfl⟩; exact hisMax hy⟩).symm

/-- Any `r`-uniform hypergraph with no edges has Lagrangian `0`. -/
theorem simplexLagrangian_eq_zero_of_edges_empty [Fintype V] {H : UniformHypergraph r V}
    (hH : H.edges = ∅) : H.simplexLagrangian = 0 := by
  refine le_antisymm ?_ H.simplexLagrangian_nonneg
  rw [simplexLagrangian_def]
  exact Real.sSup_le
    (by rintro _ ⟨x, _, rfl⟩; exact (lagrangianEval_eq_zero_of_edges_empty hH x).le) le_rfl

/-- The empty `r`-uniform hypergraph on `V` has Lagrangian `0`. -/
@[simp] theorem simplexLagrangian_empty (r : ℕ) (V : Type*) [Fintype V] :
    (empty r V).simplexLagrangian = 0 :=
  simplexLagrangian_eq_zero_of_edges_empty edges_empty

/-- Adding hyperedges does not decrease the hypergraph Lagrangian. -/
theorem simplexLagrangian_mono_edges [Fintype V] {H₁ H₂ : UniformHypergraph r V}
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.simplexLagrangian ≤ H₂.simplexLagrangian := by
  rw [simplexLagrangian_def]
  refine Real.sSup_le ?_ H₂.simplexLagrangian_nonneg
  rintro _ ⟨x, hx, rfl⟩
  exact (lagrangianEval_mono_edges hsub (Hypermatrix.mem_probSimplex.mp hx).1).trans
    (H₂.lagrangianEval_le_simplexLagrangian hx)

/-- Pushing forward along a vertex bijection `φ : U ≃ V` preserves the hypergraph Lagrangian. -/
@[simp] theorem simplexLagrangian_mapEquiv [Fintype U] [Fintype V] (H : UniformHypergraph r U)
    (φ : U ≃ V) : (H.mapEquiv φ).simplexLagrangian = H.simplexLagrangian := by
  rw [simplexLagrangian_def, simplexLagrangian_def]
  have himg : (H.mapEquiv φ).lagrangianEval '' Hypermatrix.probSimplex V =
      H.lagrangianEval '' Hypermatrix.probSimplex U := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases Hypermatrix.mem_probSimplex.mp hy with ⟨hy_nn, hy_sum⟩
      refine ⟨y ∘ φ, Hypermatrix.mem_probSimplex.mpr ⟨fun u ↦ hy_nn (φ u), ?_⟩,
        (lagrangianEval_mapEquiv H φ y).symm⟩
      simpa [Function.comp_apply] using (Equiv.sum_comp φ y).trans hy_sum
    · rintro ⟨x, hx, rfl⟩
      rcases Hypermatrix.mem_probSimplex.mp hx with ⟨hx_nn, hx_sum⟩
      refine ⟨x ∘ φ.symm, Hypermatrix.mem_probSimplex.mpr ⟨fun v ↦ hx_nn (φ.symm v), ?_⟩, ?_⟩
      · simpa [Function.comp_apply] using (Equiv.sum_comp φ.symm x).trans hx_sum
      · rw [lagrangianEval_mapEquiv]
        have hcomp : (x ∘ φ.symm) ∘ φ = x := by ext u; simp
        rw [hcomp]
  rw [himg]

/-- Isomorphic `r`-uniform hypergraphs have equal Lagrangians. -/
theorem Iso.simplexLagrangian_eq [Fintype U] [Fintype V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (φ : F.Iso H) : F.simplexLagrangian = H.simplexLagrangian := by
  rw [← φ.mapEquiv_eq, simplexLagrangian_mapEquiv]

/-- Isomorphic `r`-uniform hypergraphs have equal Lagrangians. -/
theorem IsIso.simplexLagrangian_eq [Fintype U] [Fintype V] {F : UniformHypergraph r U}
    {H : UniformHypergraph r V} (h : F.IsIso H) : F.simplexLagrangian = H.simplexLagrangian :=
  let ⟨φ⟩ := isIso_iff.mp h; φ.simplexLagrangian_eq

/-- If `F` embeds into `H`, then `F.simplexLagrangian ≤ H.simplexLagrangian`. -/
theorem simplexLagrangian_mono_of_embeds [Fintype U] [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r U} {H : UniformHypergraph r V} (h : F.Embeds H) :
    F.simplexLagrangian ≤ H.simplexLagrangian := by
  classical
  rcases embeds_iff.mp h with ⟨f, hf⟩
  rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  rw [simplexLagrangian_def]
  refine Real.sSup_le ?_ H.simplexLagrangian_nonneg
  rintro _ ⟨x, hx, rfl⟩
  rcases Hypermatrix.mem_probSimplex.mp hx with ⟨hx_nn, hx_sum⟩
  let y : V → ℝ := fun v ↦ if hv : ∃ u : U, f u = v then x hv.choose else 0
  have hy_apply : ∀ u : U, y (f u) = x u := fun u ↦ by
    have hv : ∃ u' : U, f u' = f u := ⟨u, rfl⟩
    simp only [y, hv, ↓reduceDIte]
    exact congrArg x (hfinj hv.choose_spec)
  have hy_nn : ∀ v : V, 0 ≤ y v := fun v ↦ by
    dsimp only [y]; split_ifs with hv
    · exact hx_nn hv.choose
    · exact le_rfl
  have hy_sum : ∑ v : V, y v = 1 := by
    have hbij : ∑ v ∈ (univ : Finset U).image f, y v = ∑ u : U, x u := by
      rw [sum_image fun a _ b _ hab ↦ hfinj hab]
      exact sum_congr rfl fun u _ ↦ hy_apply u
    have hsplit : ∑ v : V, y v = ∑ v ∈ (univ : Finset U).image f, y v := by
      rw [← sum_subset (subset_univ ((univ : Finset U).image f))]
      intro v _ hnot
      have hno : ¬ ∃ u : U, f u = v := fun ⟨u, hu⟩ ↦ hnot (mem_image.mpr ⟨u, mem_univ u, hu⟩)
      simp [y, hno]
    rw [hsplit, hbij, hx_sum]
  have hy_mem : y ∈ Hypermatrix.probSimplex V := Hypermatrix.mem_probSimplex.mpr ⟨hy_nn, hy_sum⟩
  have hle : F.lagrangianEval x ≤ H.lagrangianEval y := by
    rw [lagrangianEval_def, lagrangianEval_def]
    have h1 : ∑ e ∈ F.edges, ∏ u ∈ e, x u = ∑ e ∈ F.edges, ∏ v ∈ e.image f, y v := by
      refine sum_congr rfl fun e _ ↦ ?_
      rw [prod_image fun a _ b _ hab ↦ hfinj hab]
      exact prod_congr rfl fun u _ ↦ (hy_apply u).symm
    have himg : ∑ e ∈ F.edges, ∏ v ∈ e.image f, y v =
        ∑ e' ∈ F.edges.image (Finset.image f), ∏ v ∈ e', y v := by
      rw [sum_image fun e₁ _ e₂ _ hEq ↦ Finset.image_injective hfinj hEq]
    have hsub : F.edges.image (Finset.image f) ⊆ H.edges := fun e' he' ↦ by
      rcases mem_image.mp he' with ⟨e, he, rfl⟩
      exact (isHom_iff.mp hfhom) e he
    rw [h1, himg]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ prod_nonneg fun v _ ↦ hy_nn v
  exact hle.trans (H.lagrangianEval_le_simplexLagrangian hy_mem)

/-- **Combinatorial upper bound** for the Lagrangian polynomial: for every nonnegative vertex
weight vector `x : V → ℝ`, `(r.factorial : ℝ) * H.lagrangianEval x ≤ (∑ v : V, x v) ^ r`. -/
theorem factorial_mul_lagrangianEval_le_pow [Fintype V] (H : UniformHypergraph r V) {x : V → ℝ}
    (hx : ∀ v, 0 ≤ x v) : (r.factorial : ℝ) * H.lagrangianEval x ≤ (∑ v : V, x v) ^ r := by
  classical
  let S : Finset V → Finset (Fin r → V) := fun e ↦ univ.filter fun f ↦ Set.range f = (e : Set V)
  have hdisj : Set.PairwiseDisjoint (H.edges : Set (Finset V)) S := by
    intro e₁ _ e₂ _ hne
    change Disjoint (S e₁) (S e₂)
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have heq : (e₁ : Set V) = (e₂ : Set V) :=
      (mem_filter.mp hf₁).2.symm.trans (mem_filter.mp hf₂).2
    exact hne (Finset.coe_injective heq)
  have hterm : ∀ e ∈ H.edges,
      (r.factorial : ℝ) * ∏ v ∈ e, x v = ∑ f ∈ S e, ∏ j : Fin r, x (f j) := fun e he ↦ by
    have her : #e = r := H.edge_card e he
    have hcard_equiv : Fintype.card (Fin r ≃ ↥e) = r.factorial := by
      let φ : ↥e ≃ Fin r := e.equivFinOfCardEq her
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin r)) φ), Fintype.card_perm,
        Fintype.card_fin]
    have hbij : ∑ σ : Fin r ≃ ↥e, ∏ v ∈ e, x v = ∑ f ∈ S e, ∏ j : Fin r, x (f j) := by
      refine sum_bij (fun (σ : Fin r ≃ ↥e) _ j ↦ (σ j).val) ?_ ?_ ?_ ?_
      · intro σ _
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        ext v
        simp only [Set.mem_range, SetLike.mem_coe]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (σ j).property, fun hv ↦ ⟨σ.symm ⟨v, hv⟩, by simp⟩⟩
      · intro σ₁ _ σ₂ _ hEq
        ext j
        exact congrFun hEq j
      · intro f hf
        have hrange : Set.range f = (e : Set V) := (mem_filter.mp hf).2
        let g : Fin r → ↥e := fun j ↦ ⟨f j, by
          change f j ∈ (e : Set V); rw [← hrange]; exact ⟨j, rfl⟩⟩
        have hgsurj : Function.Surjective g := fun ⟨v, hv⟩ ↦ by
          have hv' : v ∈ (e : Set V) := hv
          rw [← hrange] at hv'
          rcases hv' with ⟨j, hj⟩
          exact ⟨j, Subtype.ext hj⟩
        have hgbij : Function.Bijective g :=
          (Fintype.bijective_iff_surjective_and_card g).mpr
            ⟨hgsurj, by rw [Fintype.card_fin, Fintype.card_coe, her]⟩
        refine ⟨Equiv.ofBijective g hgbij, mem_univ _, ?_⟩
        ext j
        rfl
      · intro σ _
        change ∏ v ∈ e, x v = ∏ j : Fin r, x (σ j).val
        rw [Fintype.prod_equiv σ _ (fun u : ↥e ↦ x u.val) (fun _ ↦ rfl), Finset.prod_coe_sort]
    rw [← hbij, sum_const, card_univ, hcard_equiv, nsmul_eq_mul]
  calc (r.factorial : ℝ) * H.lagrangianEval x
      = ∑ e ∈ H.edges, (r.factorial : ℝ) * ∏ v ∈ e, x v := by rw [lagrangianEval_def, mul_sum]
    _ = ∑ e ∈ H.edges, ∑ f ∈ S e, ∏ j : Fin r, x (f j) := sum_congr rfl hterm
    _ = ∑ f ∈ H.edges.biUnion S, ∏ j : Fin r, x (f j) := (sum_biUnion hdisj).symm
    _ ≤ ∑ f : Fin r → V, ∏ j : Fin r, x (f j) :=
        sum_le_univ_sum_of_nonneg fun f ↦ prod_nonneg fun j _ ↦ hx (f j)
    _ = ∏ _j : Fin r, ∑ v : V, x v := (Fintype.prod_sum fun _j v ↦ x v).symm
    _ = (∑ v : V, x v) ^ r := by rw [prod_const, card_univ, Fintype.card_fin]

/-- Universal upper bound `r! * λ(H) ≤ 1` for every `r`-uniform hypergraph `H` on a finite vertex
type `V`. -/
theorem factorial_mul_simplexLagrangian_le_one [Fintype V] (H : UniformHypergraph r V) :
    (r.factorial : ℝ) * H.simplexLagrangian ≤ 1 := by
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  have hle : H.simplexLagrangian ≤ (r.factorial : ℝ)⁻¹ := by
    rw [simplexLagrangian_def]
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨x, hx, rfl⟩
    have hbound := H.factorial_mul_lagrangianEval_le_pow (Hypermatrix.mem_probSimplex.mp hx).1
    rw [(Hypermatrix.mem_probSimplex.mp hx).2, one_pow] at hbound
    calc H.lagrangianEval x
        = (r.factorial : ℝ)⁻¹ * ((r.factorial : ℝ) * H.lagrangianEval x) := by
            rw [← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul]
      _ ≤ (r.factorial : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (r.factorial : ℝ)⁻¹ := mul_one _
  calc (r.factorial : ℝ) * H.simplexLagrangian ≤ (r.factorial : ℝ) * (r.factorial : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hle hfac_pos.le
    _ = 1 := mul_inv_cancel₀ hfac_pos.ne'

/-- Homogeneous Lagrangian bound on a nonempty finite vertex type `V`: for every nonnegative vector
`x : V → ℝ`, `H.lagrangianEval x ≤ H.simplexLagrangian * (∑ v : V, x v) ^ r`. -/
theorem lagrangianEval_le_simplexLagrangian_mul_pow [Fintype V] [Nonempty V]
    (H : UniformHypergraph r V) {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    H.lagrangianEval x ≤ H.simplexLagrangian * (∑ v : V, x v) ^ r := by
  by_cases hsum : ∑ v : V, x v = 0
  · have hx0 : ∀ v : V, x v = 0 := fun v ↦
      (sum_eq_zero_iff_of_nonneg fun w _ ↦ hx w).mp hsum v (mem_univ v)
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · let u : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
      have hu : u ∈ Hypermatrix.probSimplex V := Hypermatrix.mem_probSimplex.mpr
        ⟨fun _ ↦ by positivity, by simp [u, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]⟩
      have heval : H.lagrangianEval x = H.lagrangianEval u := by
        rw [lagrangianEval_def, lagrangianEval_def]
        refine sum_congr rfl fun e he ↦ ?_
        have he0 : e = ∅ := card_eq_zero.mp (H.edge_card e he)
        subst he0; simp
      rw [heval, hsum, pow_zero, mul_one]
      exact H.lagrangianEval_le_simplexLagrangian hu
    · have heval0 : H.lagrangianEval x = 0 := by
        rw [lagrangianEval_def]
        refine sum_eq_zero fun e he ↦ ?_
        have hne : e.Nonempty := card_pos.mp (by rw [H.edge_card e he]; exact hr)
        rcases hne with ⟨v, hv⟩
        exact prod_eq_zero hv (hx0 v)
      rw [heval0, hsum, zero_pow hr.ne', mul_zero]
  · have hpos : 0 < ∑ v : V, x v :=
      lt_of_le_of_ne (sum_nonneg fun v _ ↦ hx v) (Ne.symm hsum)
    let s : ℝ := ∑ v : V, x v
    let y : V → ℝ := s⁻¹ • x
    have hy : y ∈ Hypermatrix.probSimplex V := by
      refine Hypermatrix.mem_probSimplex.mpr ⟨fun v ↦ mul_nonneg (by positivity) (hx v), ?_⟩
      simp only [y, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact inv_mul_cancel₀ hpos.ne'
    have hxy : x = s • y := by
      ext v
      simp only [y, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    calc H.lagrangianEval x = H.lagrangianEval (s • y) := by rw [← hxy]
      _ = s ^ r * H.lagrangianEval y := H.lagrangianEval_smul s y
      _ ≤ s ^ r * H.simplexLagrangian :=
          mul_le_mul_of_nonneg_left (H.lagrangianEval_le_simplexLagrangian hy)
            (pow_nonneg hpos.le r)
      _ = H.simplexLagrangian * (∑ v : V, x v) ^ r := mul_comm _ _

/-- Deleting isolated vertices preserves the hypergraph Lagrangian whenever `1 ≤ r`. (At `r = 0`,
`complete 0 (Fin 1)` has `activeVertices = ∅` and therefore active-core Lagrangian `0 ≠ 1`.) -/
theorem simplexLagrangian_activeCore [Fintype V] [DecidableEq V] (H : UniformHypergraph r V)
    (hr : 1 ≤ r) : H.activeCore.simplexLagrangian = H.simplexLagrangian := by
  by_cases hemp : H.edges = ∅
  · have hact : H.activeCore.edges = ∅ := by
      rw [← card_eq_zero, card_edges_activeCore, hemp, card_empty]
    rw [simplexLagrangian_eq_zero_of_edges_empty hact,
      simplexLagrangian_eq_zero_of_edges_empty hemp]
  · rcases ne_empty_iff_nonempty.mp hemp with ⟨e₀, he₀⟩
    rcases card_pos.mp (by rw [H.edge_card e₀ he₀]; exact hr) with ⟨v₀, hv₀⟩
    have : Nonempty ↥H.activeVertices := ⟨⟨v₀, mem_activeVertices_iff.mpr ⟨e₀, he₀, hv₀⟩⟩⟩
    refine le_antisymm (simplexLagrangian_mono_of_embeds H.activeCore_embeds_self) ?_
    rw [simplexLagrangian_def]
    refine Real.sSup_le ?_ H.activeCore.simplexLagrangian_nonneg
    rintro _ ⟨x, hx, rfl⟩
    rcases Hypermatrix.mem_probSimplex.mp hx with ⟨hx_nn, hx_sum⟩
    let xAct : ↥H.activeVertices → ℝ := fun v ↦ x v.val
    have hact_eq : H.lagrangianEval x = H.activeCore.lagrangianEval xAct := by
      rw [lagrangianEval_def, lagrangianEval_def, edges_activeCore, sum_image]
      · refine sum_congr rfl fun e he ↦ ?_
        have himg : (e.subtype (· ∈ H.activeVertices)).image Subtype.val = e := by
          ext v; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨mem_activeVertices_iff.mpr ⟨e, he, hv⟩, hv⟩⟩
        conv_lhs => rw [← himg, prod_image fun a _ b _ hab ↦ Subtype.val_injective hab]
      · intro e₁ he₁ e₂ he₂ hEq
        have h1 : (e₁.subtype (· ∈ H.activeVertices)).image Subtype.val = e₁ := by
          ext v; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨mem_activeVertices_iff.mpr ⟨e₁, he₁, hv⟩, hv⟩⟩
        have h2 : (e₂.subtype (· ∈ H.activeVertices)).image Subtype.val = e₂ := by
          ext v; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right,
            exists_eq_right]
          exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨mem_activeVertices_iff.mpr ⟨e₂, he₂, hv⟩, hv⟩⟩
        rw [← h1, ← h2, hEq]
    have hsum_le : ∑ v : ↥H.activeVertices, xAct v ≤ 1 := by
      calc ∑ v : ↥H.activeVertices, xAct v
          = ∑ v ∈ H.activeVertices, x v := by rw [← sum_coe_sort H.activeVertices]
        _ ≤ ∑ v : V, x v := sum_le_univ_sum_of_nonneg hx_nn
        _ = 1 := hx_sum
    have hsum_nn : 0 ≤ ∑ v : ↥H.activeVertices, xAct v := sum_nonneg fun v _ ↦ hx_nn v.val
    calc H.lagrangianEval x = H.activeCore.lagrangianEval xAct := hact_eq
      _ ≤ H.activeCore.simplexLagrangian * (∑ v : ↥H.activeVertices, xAct v) ^ r :=
          H.activeCore.lagrangianEval_le_simplexLagrangian_mul_pow fun v ↦ hx_nn v.val
      _ ≤ H.activeCore.simplexLagrangian * 1 ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn hsum_le r)
            H.activeCore.simplexLagrangian_nonneg
      _ = H.activeCore.simplexLagrangian := by rw [one_pow, mul_one]

/-- Evaluating at the uniform probability vector gives `(#H.edges : ℝ) / (Fintype.card V : ℝ) ^ r ≤
H.simplexLagrangian` on any nonempty finite vertex type `V`. -/
theorem card_edges_div_pow_le_simplexLagrangian [Fintype V] [Nonempty V]
    (H : UniformHypergraph r V) :
    (#H.edges : ℝ) / (Fintype.card V : ℝ) ^ r ≤ H.simplexLagrangian := by
  let u : V → ℝ := fun _ ↦ (Fintype.card V : ℝ)⁻¹
  have hu : u ∈ Hypermatrix.probSimplex V := Hypermatrix.mem_probSimplex.mpr
    ⟨fun _ ↦ by positivity, by simp [u, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]⟩
  have heval := H.lagrangianEval_le_simplexLagrangian hu
  rw [lagrangianEval_const, inv_pow, ← div_eq_mul_inv] at heval
  exact heval

end Lagrangian

/-! ### Exact Lagrangians of complete hypergraphs -/

section CompleteLagrangian

private lemma lagrangianEval_complete_le_swap_avg {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) (hx : ∀ v, 0 ≤ x v) {i j : V} (hij : i ≠ j) :
    (complete r V).lagrangianEval x ≤
      (complete r V).lagrangianEval (fun v ↦ if v = i ∨ v = j then (x i + x j) / 2 else x v) := by
  let m : ℝ := (x i + x j) / 2
  let y : V → ℝ := fun v ↦ if v = i ∨ v = j then m else x v
  let E : Finset (Finset V) := (complete r V).edges
  let Esame : Finset (Finset V) := E.filter fun e ↦ (i ∈ e ↔ j ∈ e)
  let E10 : Finset (Finset V) := E.filter fun e ↦ i ∈ e ∧ j ∉ e
  let E01 : Finset (Finset V) := E.filter fun e ↦ i ∉ e ∧ j ∈ e
  have hy_same : ∀ v : V, v ≠ i → v ≠ j → y v = x v := fun v hvi hvj ↦ by
    simp [y, hvi, hvj]
  have hy_i : y i = m := by simp [y]
  have hy_j : y j = m := by simp [y]
  have hpart_all : ∀ g : Finset V → ℝ,
      ∑ e ∈ E, g e = (∑ e ∈ Esame, g e) + ((∑ e ∈ E10, g e) + (∑ e ∈ E01, g e)) := fun g ↦ by
    have h1 := (sum_filter_add_sum_filter_not E (fun e ↦ (i ∈ e ↔ j ∈ e)) g).symm
    have h2 : ∑ e ∈ E.filter (fun e ↦ ¬ (i ∈ e ↔ j ∈ e)), g e =
        (∑ e ∈ E10, g e) + (∑ e ∈ E01, g e) := by
      have hsub1 : E.filter (fun e ↦ ¬ (i ∈ e ↔ j ∈ e)) ⊆ E10 ∪ E01 := fun e he ↦ by
        rcases mem_filter.mp he with ⟨heE, hnot⟩
        by_cases hi : i ∈ e <;> by_cases hj : j ∈ e
        · exact absurd (iff_of_true hi hj) hnot
        · exact mem_union_left _ (mem_filter.mpr ⟨heE, hi, hj⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨heE, hi, hj⟩)
        · exact absurd (iff_of_false hi hj) hnot
      have hsub2 : E10 ∪ E01 ⊆ E.filter (fun e ↦ ¬ (i ∈ e ↔ j ∈ e)) := fun e he ↦ by
        rcases mem_union.mp he with he10 | he01
        · rcases mem_filter.mp he10 with ⟨heE, hi, hj⟩
          exact mem_filter.mpr ⟨heE, fun hiff ↦ hj (hiff.mp hi)⟩
        · rcases mem_filter.mp he01 with ⟨heE, hi, hj⟩
          exact mem_filter.mpr ⟨heE, fun hiff ↦ hi (hiff.mpr hj)⟩
      have heq : E.filter (fun e ↦ ¬ (i ∈ e ↔ j ∈ e)) = E10 ∪ E01 :=
        Subset.antisymm hsub1 hsub2
      have hdisj : Disjoint E10 E01 := by
        rw [Finset.disjoint_left]
        intro e he10 he01
        exact (mem_filter.mp he01).2.1 (mem_filter.mp he10).2.1
      rw [heq, sum_union hdisj]
    rw [h1, h2]
  have hsame : ∑ e ∈ Esame, ∏ v ∈ e, x v ≤ ∑ e ∈ Esame, ∏ v ∈ e, y v := by
    refine sum_le_sum fun e he ↦ ?_
    have hiff := (mem_filter.mp he).2
    by_cases hi : i ∈ e
    · have hj : j ∈ e := hiff.mp hi
      let e' : Finset V := (e.erase i).erase j
      have hj' : j ∈ e.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
      have hprod_x : ∏ v ∈ e, x v = x i * (x j * ∏ v ∈ e', x v) := by
        rw [← mul_prod_erase e x hi, ← mul_prod_erase (e.erase i) x hj']
      have hprod_y : ∏ v ∈ e, y v = m * (m * ∏ v ∈ e', y v) := by
        rw [← mul_prod_erase e y hi, ← mul_prod_erase (e.erase i) y hj', hy_i, hy_j]
      have hrest : ∏ v ∈ e', y v = ∏ v ∈ e', x v := prod_congr rfl fun v hv ↦
        hy_same v (ne_of_mem_erase (mem_of_mem_erase hv)) (ne_of_mem_erase hv)
      have hrest_nn : 0 ≤ ∏ v ∈ e', x v := prod_nonneg fun v _ ↦ hx v
      have hsq : x i * x j ≤ m * m := by dsimp only [m]; nlinarith [sq_nonneg (x i - x j)]
      rw [hprod_x, hprod_y, hrest, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsq hrest_nn
    · have hj : j ∉ e := fun h ↦ hi (hiff.mpr h)
      exact (prod_congr rfl fun v hv ↦
        hy_same v (fun h ↦ hi (h ▸ hv)) (fun h ↦ hj (h ▸ hv))).ge
  let τ : Equiv.Perm V := Equiv.swap i j
  have hdiff_eq : (∑ e ∈ E10, ∏ v ∈ e, x v) + (∑ e ∈ E01, ∏ v ∈ e, x v) =
      (∑ e ∈ E10, ∏ v ∈ e, y v) + (∑ e ∈ E01, ∏ v ∈ e, y v) := by
    have hswap : ∀ g : V → ℝ,
        ∑ e ∈ E01, ∏ v ∈ e, g v = ∑ e ∈ E10, ∏ v ∈ e.map τ.toEmbedding, g v := fun g ↦ by
      refine (sum_bij (fun e _ ↦ e.map τ.toEmbedding) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
      · intro e he
        rcases mem_filter.mp he with ⟨heE, hi, hj⟩
        refine mem_filter.mpr ⟨mem_edges_complete.mpr ?_, ?_, ?_⟩
        · rw [card_map]; exact mem_edges_complete.mp heE
        · intro hmem
          rcases Finset.mem_map.mp hmem with ⟨v, hv, hv_eq⟩
          have hv_i : v = τ.symm i := τ.injective (by simpa using hv_eq)
          have hτi : τ.symm i = j := Equiv.swap_apply_left i j
          rw [hv_i, hτi] at hv; exact hj hv
        · exact Finset.mem_map.mpr ⟨i, hi, Equiv.swap_apply_left i j⟩
      · intro e₁ _ e₂ _ hEq
        exact (Finset.mapEmbedding τ.toEmbedding).injective hEq
      · intro e he
        rcases mem_filter.mp he with ⟨heE, hi, hj⟩
        refine ⟨e.map τ.toEmbedding, mem_filter.mpr ⟨mem_edges_complete.mpr ?_, ?_, ?_⟩, ?_⟩
        · rw [card_map]; exact mem_edges_complete.mp heE
        · exact Finset.mem_map.mpr ⟨j, hj, Equiv.swap_apply_right i j⟩
        · intro hmem
          rcases Finset.mem_map.mp hmem with ⟨v, hv, hv_eq⟩
          have hv_j : v = τ.symm j := τ.injective (by simpa using hv_eq)
          have hτj : τ.symm j = i := Equiv.swap_apply_right i j
          rw [hv_j, hτj] at hv; exact hi hv
        · ext v; simp [τ]
    have hmap_eq : ∀ e ∈ E10, e.map τ.toEmbedding = insert j (e.erase i) := fun e he ↦ by
      rcases mem_filter.mp he with ⟨_, hi, hj⟩
      ext v
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, mem_insert, mem_erase]
      constructor
      · rintro ⟨w, hw, rfl⟩
        by_cases hwi : w = i
        · rw [hwi]; exact Or.inl (Equiv.swap_apply_left i j)
        · have hwj : w ≠ j := fun h ↦ hj (h ▸ hw)
          have hτw : τ w = w := Equiv.swap_apply_of_ne_of_ne hwi hwj
          rw [hτw]
          exact Or.inr ⟨hwi, hw⟩
      · rintro (hvj | ⟨hvi, hv⟩)
        · rw [hvj]; exact ⟨i, hi, Equiv.swap_apply_left i j⟩
        · have hvj : v ≠ j := fun h ↦ hj (h ▸ hv)
          exact ⟨v, hv, Equiv.swap_apply_of_ne_of_ne hvi hvj⟩
    have hpair_x : ∑ e ∈ E10, ((∏ v ∈ e, x v) + ∏ v ∈ e.map τ.toEmbedding, x v) =
        ∑ e ∈ E10, (x i + x j) * ∏ v ∈ e.erase i, x v := by
      refine sum_congr rfl fun e he ↦ ?_
      rcases mem_filter.mp he with ⟨_, hi, hj⟩
      have hj_erase : j ∉ e.erase i := fun h ↦ hj (mem_of_mem_erase h)
      rw [← mul_prod_erase e x hi, hmap_eq e he, prod_insert hj_erase]
      ring
    have hpair_y : ∑ e ∈ E10, ((∏ v ∈ e, y v) + ∏ v ∈ e.map τ.toEmbedding, y v) =
        ∑ e ∈ E10, (x i + x j) * ∏ v ∈ e.erase i, x v := by
      refine sum_congr rfl fun e he ↦ ?_
      rcases mem_filter.mp he with ⟨_, hi, hj⟩
      have hj_erase : j ∉ e.erase i := fun h ↦ hj (mem_of_mem_erase h)
      have hrest : ∏ v ∈ e.erase i, y v = ∏ v ∈ e.erase i, x v := prod_congr rfl fun v hv ↦
        hy_same v (ne_of_mem_erase hv) fun h ↦ hj (h ▸ mem_of_mem_erase hv)
      rw [← mul_prod_erase e y hi, hmap_eq e he, prod_insert hj_erase, hy_i, hy_j, hrest]
      dsimp only [m]; ring
    rw [hswap x, ← sum_add_distrib, hpair_x, hswap y, ← sum_add_distrib, hpair_y]
  rw [lagrangianEval_def, lagrangianEval_def, hpart_all, hpart_all]
  linarith [hsame, hdiff_eq]

/-- **Exact Lagrangian of a complete uniform hypergraph**: on any nonempty finite vertex type `V`,
`(complete r V).simplexLagrangian` equals
`((Fintype.card V).choose r : ℝ) * (Fintype.card V : ℝ)⁻¹ ^ r`. -/
theorem simplexLagrangian_complete {r : ℕ} (V : Type*) [Fintype V] [Nonempty V] :
    (complete r V).simplexLagrangian =
      ((Fintype.card V).choose r : ℝ) * (Fintype.card V : ℝ)⁻¹ ^ r := by
  classical
  let H := complete r V
  let M : Set (V → ℝ) := Hypermatrix.probSimplex V ∩ {x | H.lagrangianEval x = H.simplexLagrangian}
  have hM_ne : M.Nonempty := by
    rcases H.exists_probSimplex_lagrangianEval_eq with ⟨x, hx, hEq⟩
    exact ⟨x, hx, hEq⟩
  have hM_compact : IsCompact M :=
    (isCompact_probSimplex V).inter_right (isClosed_eq H.continuous_lagrangianEval continuous_const)
  let q : (V → ℝ) → ℝ := fun x ↦ ∑ v : V, x v ^ 2
  have hq_cont : Continuous q := continuous_finsetSum _ fun v _ ↦ (continuous_apply v).pow 2
  rcases hM_compact.exists_isMinOn hM_ne hq_cont.continuousOn with ⟨x, hxM, hx_min⟩
  rcases hxM with ⟨hx_prob, hx_eq⟩
  rcases Hypermatrix.mem_probSimplex.mp hx_prob with ⟨hx_nn, hx_sum⟩
  have hx_const : ∀ i j : V, x i = x j := fun i j ↦ by
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (congrArg x h)
    let m : ℝ := (x i + x j) / 2
    let y : V → ℝ := fun v ↦ if v = i ∨ v = j then m else x v
    have hm_nn : 0 ≤ m := by dsimp only [m]; linarith [hx_nn i, hx_nn j]
    have hy_nn : ∀ v : V, 0 ≤ y v := fun v ↦ by
      dsimp only [y]; split_ifs with h
      · exact hm_nn
      · exact hx_nn v
    have hy_sum : ∑ v : V, y v = 1 := by
      have hsplit : ∀ v : V,
          y v = x v + (if v = i then m - x i else 0) + (if v = j then m - x j else 0) :=
        fun v ↦ by
          by_cases hvi : v = i <;> by_cases hvj : v = j <;> simp [y, hvi, hvj, hij, hij.symm]
      simp_rw [hsplit, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      dsimp only [m]; linarith
    have hy_prob : y ∈ Hypermatrix.probSimplex V :=
      Hypermatrix.mem_probSimplex.mpr ⟨hy_nn, hy_sum⟩
    have hle_eval : H.lagrangianEval x ≤ H.lagrangianEval y :=
      lagrangianEval_complete_le_swap_avg x hx_nn hij
    have hy_eq : H.lagrangianEval y = H.simplexLagrangian :=
      le_antisymm (H.lagrangianEval_le_simplexLagrangian hy_prob) (hx_eq.ge.trans hle_eval)
    have hq_lt : q y < q x := by
      have hsplit : ∀ v : V,
          y v ^ 2 = x v ^ 2 + (if v = i then m ^ 2 - x i ^ 2 else 0) +
            (if v = j then m ^ 2 - x j ^ 2 else 0) := fun v ↦ by
        by_cases hvi : v = i <;> by_cases hvj : v = j <;> simp [y, hvi, hvj, hij, hij.symm]
      have hdiff : q y - q x = -((x i - x j) ^ 2 / 2) := by
        dsimp only [q]
        simp_rw [hsplit, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
        dsimp only [m]; ring
      have hpos_sq : 0 < (x i - x j) ^ 2 / 2 := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        two_pos
      linarith
    exact absurd (hx_min ⟨hy_prob, hy_eq⟩) (not_le_of_gt hq_lt)
  have hx_val : ∀ i : V, x i = (Fintype.card V : ℝ)⁻¹ := fun i ↦ by
    have hsum : (Fintype.card V : ℝ) * x i = 1 := by
      calc (Fintype.card V : ℝ) * x i = ∑ _v : V, x i := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ = ∑ v : V, x v := sum_congr rfl fun v _ ↦ hx_const i v
        _ = 1 := hx_sum
    exact eq_inv_of_mul_eq_one_right hsum
  have hx_fun : x = fun _ ↦ (Fintype.card V : ℝ)⁻¹ := funext hx_val
  rw [← hx_eq, hx_fun, lagrangianEval_const, card_edges_complete]

/-- Exact Lagrangian of `complete r (Fin n)` for `1 ≤ n`. -/
theorem simplexLagrangian_complete_fin (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (complete r (Fin n)).simplexLagrangian = (n.choose r : ℝ) * (n : ℝ)⁻¹ ^ r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using simplexLagrangian_complete (r := r) (Fin n)

/-- Exact Lagrangian of a single `r`-edge `complete r (Fin r)` for `1 ≤ r`: `(r : ℝ)⁻¹ ^ r`. -/
theorem simplexLagrangian_complete_self {r : ℕ} (hr : 1 ≤ r) :
    (complete r (Fin r)).simplexLagrangian = (r : ℝ)⁻¹ ^ r := by
  rw [simplexLagrangian_complete_fin r hr, Nat.choose_self, Nat.cast_one, one_mul]

/-- Exact Lagrangian of the complete `1`-uniform hypergraph on any nonempty finite vertex type `V`:
`(complete 1 V).simplexLagrangian = 1`. -/
theorem simplexLagrangian_complete_one (V : Type*) [Fintype V] [Nonempty V] :
    (complete 1 V).simplexLagrangian = 1 := by
  rw [simplexLagrangian_complete, Nat.choose_one_right, pow_one]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end CompleteLagrangian

/-! ### Lagrangian density -/

section LagrangianDensity

variable {r : ℕ} {U V W : Type*}

/-- The **Lagrangian density** `π_λ(F) = sup { r! * λ(H) | H is F-free }` of an `r`-uniform
hypergraph `F`, taking the supremum over all `F`-free `r`-uniform hypergraphs `H` on `Fin n`
(`n : ℕ`). -/
noncomputable def lagrangianDensity (F : UniformHypergraph r W) : ℝ :=
  sSup { t : ℝ | ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)),
    ¬ F.Embeds H ∧ t = (r.factorial : ℝ) * H.simplexLagrangian }

/-- Definitional unfolding of `F.lagrangianDensity`. -/
lemma lagrangianDensity_def (F : UniformHypergraph r W) :
    F.lagrangianDensity =
      sSup { t : ℝ | ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)),
        ¬ F.Embeds H ∧ t = (r.factorial : ℝ) * H.simplexLagrangian } := by rfl

private lemma bddAbove_lagrangianDensitySet (F : UniformHypergraph r W) :
    BddAbove { t : ℝ | ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      ¬ F.Embeds H ∧ t = (r.factorial : ℝ) * H.simplexLagrangian } :=
  ⟨1, by rintro _ ⟨_, H, _, rfl⟩; exact H.factorial_mul_simplexLagrangian_le_one⟩

/-- The Lagrangian density `F.lagrangianDensity` is nonnegative. -/
theorem lagrangianDensity_nonneg (F : UniformHypergraph r W) : 0 ≤ F.lagrangianDensity := by
  rw [lagrangianDensity_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, H, _, rfl⟩
  exact mul_nonneg (by positivity) H.simplexLagrangian_nonneg

/-- The Lagrangian density `F.lagrangianDensity` is at most `1`. -/
theorem lagrangianDensity_le_one (F : UniformHypergraph r W) : F.lagrangianDensity ≤ 1 := by
  rw [lagrangianDensity_def]
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨_, H, _, rfl⟩
  exact H.factorial_mul_simplexLagrangian_le_one

/-- For every `F`-free `r`-uniform hypergraph `H` on a finite vertex type `V`,
`(r.factorial : ℝ) * H.simplexLagrangian ≤ F.lagrangianDensity`. -/
theorem factorial_mul_simplexLagrangian_le_lagrangianDensity [Fintype V] [DecidableEq V]
    {F : UniformHypergraph r W} {H : UniformHypergraph r V} (hfree : ¬ F.Embeds H) :
    (r.factorial : ℝ) * H.simplexLagrangian ≤ F.lagrangianDensity := by
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : UniformHypergraph r (Fin (Fintype.card V)) := H.mapEquiv φ
  have hfree' : ¬ F.Embeds H' := fun hemb ↦ by
    rcases embeds_iff.mp hemb with ⟨f, hf⟩
    exact hfree ((H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.comp hf).embeds
  have hmem : (r.factorial : ℝ) * H'.simplexLagrangian ∈
      { t : ℝ | ∃ (n : ℕ) (G : UniformHypergraph r (Fin n)),
        ¬ F.Embeds G ∧ t = (r.factorial : ℝ) * G.simplexLagrangian } :=
    ⟨Fintype.card V, H', hfree', rfl⟩
  have hle := le_csSup (bddAbove_lagrangianDensitySet F) hmem
  rwa [simplexLagrangian_mapEquiv] at hle

/-- Contrapositive embedding criterion: if `F.lagrangianDensity < (r.factorial : ℝ) *
H.simplexLagrangian`, then `F` embeds into `H`. -/
theorem embeds_of_lagrangianDensity_lt [Fintype V] [DecidableEq V] {F : UniformHypergraph r W}
    {H : UniformHypergraph r V}
    (hlt : F.lagrangianDensity < (r.factorial : ℝ) * H.simplexLagrangian) :
    F.Embeds H := by
  by_contra hfree
  exact absurd (factorial_mul_simplexLagrangian_le_lagrangianDensity hfree) (not_le_of_gt hlt)

/-- If `F₁` embeds into `F₂`, then `F₁.lagrangianDensity ≤ F₂.lagrangianDensity`. -/
theorem lagrangianDensity_mono_of_embeds [DecidableEq W] {F₁ : UniformHypergraph r U}
    {F₂ : UniformHypergraph r W} (h : F₁.Embeds F₂) :
    F₁.lagrangianDensity ≤ F₂.lagrangianDensity := by
  rw [lagrangianDensity_def]
  refine Real.sSup_le ?_ F₂.lagrangianDensity_nonneg
  rintro _ ⟨n, H, hfree₁, rfl⟩
  have hfree₂ : ¬ F₂.Embeds H := fun h₂ ↦ by
    rcases embeds_iff.mp h with ⟨f, hf⟩
    rcases embeds_iff.mp h₂ with ⟨g, hg⟩
    exact hfree₁ (hg.comp hf).embeds
  exact factorial_mul_simplexLagrangian_le_lagrangianDensity hfree₂

/-- Isomorphic `r`-uniform hypergraphs have equal Lagrangian densities. -/
theorem Iso.lagrangianDensity_eq {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r W}
    (φ : F₁.Iso F₂) : F₁.lagrangianDensity = F₂.lagrangianDensity := by
  have heq : ∀ {n : ℕ} (H : UniformHypergraph r (Fin n)), F₁.Embeds H ↔ F₂.Embeds H := fun H ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases embeds_iff.mp h with ⟨g, hg⟩
      rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
      refine embeds_iff.mpr ⟨g ∘ φ.symm, isEmbed_iff.mpr
        ⟨hginj.comp (EquivLike.injective φ.symm), isHom_iff.mpr fun e he ↦ ?_⟩⟩
      have himg : e.image (g ∘ φ.symm) = (e.map φ.symm.toEquiv.toEmbedding).image g := by
        ext v; simp only [mem_image, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding,
          Iso.coe_toEquiv]
        exact ⟨fun ⟨w, hw, hv⟩ ↦ ⟨φ.symm w, ⟨w, hw, rfl⟩, hv⟩,
          fun ⟨_, ⟨w, hw, rfl⟩, hv⟩ ↦ ⟨w, hw, hv⟩⟩
      rw [himg]
      exact (isHom_iff.mp hghom) _ (φ.symm.map_mem_edges_iff.mpr he)
    · rcases embeds_iff.mp h with ⟨f, hf⟩
      rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      refine embeds_iff.mpr ⟨f ∘ φ, isEmbed_iff.mpr
        ⟨hfinj.comp (EquivLike.injective φ), isHom_iff.mpr fun e he ↦ ?_⟩⟩
      have himg : e.image (f ∘ φ) = (e.map φ.toEquiv.toEmbedding).image f := by
        ext v; simp only [mem_image, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding,
          Iso.coe_toEquiv]
        exact ⟨fun ⟨u, hu, hv⟩ ↦ ⟨φ u, ⟨u, hu, rfl⟩, hv⟩,
          fun ⟨_, ⟨u, hu, rfl⟩, hv⟩ ↦ ⟨u, hu, hv⟩⟩
      rw [himg]
      exact (isHom_iff.mp hfhom) _ (φ.map_mem_edges_iff.mpr he)
  simp only [lagrangianDensity_def, heq]

/-- Isomorphic `r`-uniform hypergraphs have equal Lagrangian densities. -/
theorem IsIso.lagrangianDensity_eq {F₁ : UniformHypergraph r U} {F₂ : UniformHypergraph r W}
    (h : F₁.IsIso F₂) : F₁.lagrangianDensity = F₂.lagrangianDensity :=
  let ⟨φ⟩ := isIso_iff.mp h; φ.lagrangianDensity_eq

/-- For every `r`-uniform hypergraph `F` on a finite vertex type `W`, its Turán density never
exceeds its Lagrangian density: `F.singleTuranDensity ≤ F.lagrangianDensity`. -/
theorem singleTuranDensity_le_lagrangianDensity [Fintype W] (F : UniformHypergraph r W) :
    F.singleTuranDensity ≤ F.lagrangianDensity := by
  by_cases hemp : F.edges = ∅
  · have hzero : ∀ n ≥ Fintype.card W, singleTuranNumber F n = 0 := fun n hn ↦ by
      rw [singleTuranNumber_def, turanNumber_def]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
      rw [mem_freeHypergraphs_iff, isFree_singletonFamily_iff] at hH
      let f : W → Fin n := fun w ↦ Fin.castLE hn (Fintype.equivFin W w)
      have hfinj : Function.Injective f :=
        (Fin.castLE_injective hn).comp (Fintype.equivFin W).injective
      have hfhom : F.IsHom H f := isHom_iff.mpr fun e he ↦ by
        rw [hemp] at he; exact absurd he (notMem_empty _)
      exact absurd (isEmbed_iff.mpr ⟨hfinj, hfhom⟩).embeds hH
    have hlim0 : Tendsto (fun n : ℕ ↦ (singleTuranNumber F n : ℝ) / (n.choose r : ℝ))
        atTop (nhds 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Fintype.card W)] with n hn
      simp [hzero n hn]
    rw [tendsto_nhds_unique (tendsto_singleTuranNumber_div_choose F) hlim0]
    exact F.lagrangianDensity_nonneg
  · have hne : F.edges.Nonempty := ne_empty_iff_nonempty.mp hemp
    have hnot_empty : ∀ n : ℕ, ¬ F.Embeds (empty r (Fin n)) := fun n hemb ↦ by
      rcases hne with ⟨e, he⟩
      rcases embeds_iff.mp hemb with ⟨f, hf⟩
      have hedge := (isEmbed_iff.mp hf).2.image_mem he
      rw [edges_empty] at hedge
      exact notMem_empty _ hedge
    refine le_of_tendsto (tendsto_factorial_mul_singleTuranNumber_div_pow F) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rcases exists_not_embeds_card_edges_eq_singleTuranNumber (hnot_empty n) with ⟨H, hHfree, hHcard⟩
    calc (r.factorial : ℝ) * (singleTuranNumber F n : ℝ) / (n : ℝ) ^ r
        = (r.factorial : ℝ) * ((#H.edges : ℝ) / (Fintype.card (Fin n) : ℝ) ^ r) := by
            rw [hHcard, Fintype.card_fin, mul_div_assoc]
      _ ≤ (r.factorial : ℝ) * H.simplexLagrangian :=
            mul_le_mul_of_nonneg_left H.card_edges_div_pow_le_simplexLagrangian (by positivity)
      _ ≤ F.lagrangianDensity := factorial_mul_simplexLagrangian_le_lagrangianDensity hHfree

/-- A single `r`-edge `complete r (Fin r)` has Lagrangian density `0`. -/
theorem lagrangianDensity_complete_self (r : ℕ) : (complete r (Fin r)).lagrangianDensity = 0 := by
  refine le_antisymm ?_ (complete r (Fin r)).lagrangianDensity_nonneg
  rw [lagrangianDensity_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨n, H, hfree, rfl⟩
  suffices h0 : H.edges = ∅ by rw [simplexLagrangian_eq_zero_of_edges_empty h0, mul_zero]
  by_contra hne
  rcases ne_empty_iff_nonempty.mp hne with ⟨e, he⟩
  let eFin : Fin r ≃ ↥e := (e.equivFinOfCardEq (H.edge_card e he)).symm
  let f : Fin r → Fin n := fun i ↦ (eFin i).val
  refine hfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨Subtype.val_injective.comp eFin.injective,
    isHom_iff.mpr fun a ha ↦ ?_⟩⟩)
  have himg : a.image f = e := by
    rw [eq_univ_of_card a (by simpa using mem_edges_complete.mp ha)]
    ext x; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eFin i).property, fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, by simp [f]⟩⟩
  rwa [himg]

end LagrangianDensity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete Lagrangian value on `Fin 3`: `(complete 3 (Fin 3)).simplexLagrangian = 1 / 27`. -/
theorem simplexLagrangian_complete_three_three :
    (complete 3 (Fin 3)).simplexLagrangian = 1 / 27 := by
  rw [simplexLagrangian_complete_self (by omega)]
  norm_num

/-- Normalized Lagrangian value on `Fin 3`: `3! * λ(K_3^{(3)}) = 2 / 9`. -/
theorem factorial_mul_simplexLagrangian_complete_three_three :
    (Nat.factorial 3 : ℝ) * (complete 3 (Fin 3)).simplexLagrangian = 2 / 9 := by
  rw [simplexLagrangian_complete_three_three]
  norm_num [Nat.factorial]

/-- Active-core non-vacuity witness: deleting the isolated vertex `2` of `singleEdgeFin3` gives
`singleEdgeFin3.simplexLagrangian = 1 / 4`. -/
theorem simplexLagrangian_singleEdgeFin3 : singleEdgeFin3.simplexLagrangian = 1 / 4 := by
  have hact_edges : singleEdgeFin3.activeVertices = {0, 1} := by
    rw [activeVertices_def, edges_singleEdgeFin3]; decide
  let eAct : ↥singleEdgeFin3.activeVertices ≃ Fin 2 :=
    { toFun := fun v ↦ if v.val = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨0, by rw [activeVertices_def, edges_singleEdgeFin3]; decide⟩
        else ⟨1, by rw [activeVertices_def, edges_singleEdgeFin3]; decide⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        rw [hact_edges] at hv
        fin_cases v <;> simp_all
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let φ : singleEdgeFin3.activeCore.Iso (complete 2 (Fin 2)) :=
    { toEquiv := eAct
      mem_edges_iff := fun {e} he ↦ by
        have hsub : e = univ := eq_univ_of_card e (by
          have hcard : Fintype.card ↥singleEdgeFin3.activeVertices = 2 := by
            rw [Fintype.card_coe, hact_edges]; decide
          omega)
        subst hsub
        have hmem_lhs : (univ : Finset ↥singleEdgeFin3.activeVertices) ∈
            singleEdgeFin3.activeCore.edges := by
          rw [edges_activeCore, mem_image]
          refine ⟨{0, 1}, by simp, ?_⟩
          ext ⟨v, hv⟩
          simp only [mem_subtype, mem_univ, iff_true]
          rw [hact_edges] at hv; exact hv
        have hmem_rhs : (univ : Finset ↥singleEdgeFin3.activeVertices).map eAct.toEmbedding ∈
            (complete 2 (Fin 2)).edges := by
          rw [mem_edges_complete, card_map]
          exact he
        exact iff_of_true hmem_lhs hmem_rhs }
  rw [← simplexLagrangian_activeCore singleEdgeFin3 (by omega), φ.simplexLagrangian_eq,
    simplexLagrangian_complete_self (by omega)]
  norm_num

/-- Separation witness: `complete 3 (Fin 3)` has Lagrangian density `0`. -/
theorem lagrangianDensity_complete_three_three :
    (complete 3 (Fin 3)).lagrangianDensity = 0 :=
  lagrangianDensity_complete_self 3

/-- Separation witness in uniformity `2`: `1 / 2 ≤ (complete 2 (Fin 3)).lagrangianDensity`. -/
theorem one_half_le_lagrangianDensity_complete_two_three :
    (1 : ℝ) / 2 ≤ (complete 2 (Fin 3)).lagrangianDensity :=
  one_half_le_singleTuranDensity_complete_two_three.trans
    (singleTuranDensity_le_lagrangianDensity _)

/-- Separation witness in uniformity `3`: `3 / 4 ≤ (complete 3 (Fin 5)).lagrangianDensity`. -/
theorem three_fourths_le_lagrangianDensity_complete_three_five :
    (3 : ℝ) / 4 ≤ (complete 3 (Fin 5)).lagrangianDensity :=
  three_fourths_le_singleTuranDensity_complete_three_five.trans
    (singleTuranDensity_le_lagrangianDensity _)

end Witnesses

end TauCeti.UniformHypergraph

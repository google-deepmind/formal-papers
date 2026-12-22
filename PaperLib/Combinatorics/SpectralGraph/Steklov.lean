module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Discrete Steklov Eigenvalues on Finite Simple Graphs

This module develops the discrete Steklov eigenvalue problem on a finite simple graph `G = (V, E)`
with boundary `B ⊆ V`, using `SimpleGraph.lapMatrix` and `PaperLib.Analysis.Matrix.Interlacing`.

## Main declarations

- `SimpleGraph.edgeDirichletEnergy`, `SimpleGraph.discreteLaplacian`,
  `SimpleGraph.normalDerivative`, `SimpleGraph.boundaryNormSq`, `SimpleGraph.steklovRayleigh`,
  `SimpleGraph.IsSteklovEigenfunction`, `SimpleGraph.IsSteklovEigenfunction.steklovRayleigh_eq`.
- `SimpleGraph.steklovUpperBounds`, `SimpleGraph.steklovOrthogonalUpperBounds`,
  `SimpleGraph.steklovEigenvalue`, `SimpleGraph.steklovEigenvalue_one_eq_zero`,
  `SimpleGraph.steklovEigenvalue_mono`, `SimpleGraph.steklovEigenvalue_mono_graph`,
  `SimpleGraph.steklovEigenvalue_eq_sInf_steklovOrthogonalUpperBounds`,
  `SimpleGraph.steklovEigenvalue_two_eq_sInf_rayleigh_of_sum_eq_zero`,
  `SimpleGraph.steklovEigenvalue_two_eq_two_mul_card_mul_sInf_div_pair_sum`,
  `SimpleGraph.steklovEigenvalue_univ_eq_eigenvaluesInc`,
  `SimpleGraph.IsSteklovEigenfunction.steklovEigenvalue_two_le`.
- `SimpleGraph.vectorEdgeDirichletEnergy`, `SimpleGraph.vectorBoundaryNormSq`,
  `SimpleGraph.steklovEigenvalue_two_le_vector_rayleigh`,
  `SimpleGraph.steklovEigenvalue_two_eq_sInf_vector_rayleigh`,
  `SimpleGraph.steklovEigenvalue_two_eq_zero_of_exists_not_reachable`,
  `SimpleGraph.connected_induce_reachable`, `SimpleGraph.steklovEigenvalue_eq_induce_component`,
  `SimpleGraph.steklovEigenvalue_two_eq_induce_component`,
  `SimpleGraph.steklovEigenvalue_two_top_univ`, `SimpleGraph.steklovEigenvalue_two_bot`.
-/

@[expose] public section

open Finset Matrix

namespace SimpleGraph

section BoundaryNorm
variable {V : Type*}

/-- Squared boundary `L²` norm `∑ x ∈ B, (f x) ^ 2` on `B`. -/
def boundaryNormSq (B : Finset V) (f : V → ℝ) : ℝ := ∑ x ∈ B, (f x) ^ 2

theorem boundaryNormSq_def (B : Finset V) (f : V → ℝ) :
    boundaryNormSq B f = ∑ x ∈ B, (f x) ^ 2 := rfl

theorem boundaryNormSq_nonneg (B : Finset V) (f : V → ℝ) : 0 ≤ boundaryNormSq B f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem boundaryNormSq_zero (B : Finset V) : boundaryNormSq B 0 = 0 := by simp [boundaryNormSq_def]

@[simp, grind =]
theorem boundaryNormSq_smul (B : Finset V) (c : ℝ) (f : V → ℝ) :
    boundaryNormSq B (c • f) = c ^ 2 * boundaryNormSq B f := by
  simp only [boundaryNormSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

@[simp, grind =]
theorem boundaryNormSq_eq_zero_iff (B : Finset V) (f : V → ℝ) :
    boundaryNormSq B f = 0 ↔ ∀ x ∈ B, f x = 0 := by
  simp only [boundaryNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _,
    sq_eq_zero_iff]

@[simp, grind =]
theorem boundaryNormSq_pos_iff (B : Finset V) (f : V → ℝ) :
    0 < boundaryNormSq B f ↔ ∃ x ∈ B, f x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (boundaryNormSq_nonneg B f), ne_comm, ne_eq,
    boundaryNormSq_eq_zero_iff]; push Not; rfl

theorem boundaryNormSq_univ_eq_dotProduct [Fintype V] (f : V → ℝ) :
    boundaryNormSq Finset.univ f = f ⬝ᵥ f := by simp only [boundaryNormSq_def, dotProduct, sq]

private lemma boundaryNormSq_sub_const_eq (B : Finset V) (f : V → ℝ) (c : ℝ) :
    boundaryNormSq B (fun x ↦ f x - c) =
      boundaryNormSq B f - 2 * c * (∑ x ∈ B, f x) + (#B : ℝ) * c ^ 2 := by
  simp only [boundaryNormSq_def, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  rw [show ∑ x ∈ B, 2 * f x * c = 2 * c * ∑ x ∈ B, f x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]

private lemma pair_sum_sq_eq_two_mul_card_mul_centered_normSq {B : Finset V} (hB : B.Nonempty)
    (f : V → ℝ) : ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2 =
      2 * (#B : ℝ) * boundaryNormSq B (fun x ↦ f x - (∑ y ∈ B, f y) / (#B : ℝ)) := by
  have hcard : (#B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB.card_pos).ne'
  set S := ∑ y ∈ B, f y
  rw [Finset.sum_congr rfl (fun u _ ↦ show ∑ v ∈ B, (f u - f v) ^ 2 =
      (#B : ℝ) * (f u) ^ 2 - 2 * f u * S + boundaryNormSq B f by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, boundaryNormSq_def, ← Finset.mul_sum, S]),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, show ∑ u ∈ B, 2 * f u * S = 2 * S ^ 2 by
      rw [Finset.sum_congr rfl (fun u _ ↦ show 2 * f u * S = (2 * S) * f u by ring),
        ← Finset.mul_sum]; ring,
    boundaryNormSq_sub_const_eq B f (S / (#B : ℝ)), boundaryNormSq_def]
  field_simp [hcard]; ring

private lemma exists_submodule_le_finrank_eq_local (U : Submodule ℝ (V → ℝ)) (k : ℕ)
    (hk : k ≤ Module.finrank ℝ U) : ∃ W : Submodule ℝ (V → ℝ), W ≤ U ∧ Module.finrank ℝ W = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
  exact ⟨Submodule.span ℝ (Set.range (U.subtype ∘ v)),
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (v j).property),
    by rw [finrank_span_eq_card (hv.map' U.subtype (Submodule.ker_subtype _)), Fintype.card_fin]⟩

private lemma exists_mem_ne_zero_of_finrank_pos {W : Submodule ℝ (V → ℝ)}
    (hWpos : 1 ≤ Module.finrank ℝ W) : ∃ f ∈ W, f ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot fun h : W = ⊥ ↦ by rw [h, finrank_bot] at hWpos; omega

private lemma exists_mem_ne_zero_on_boundary {B : Finset V} {W : Submodule ℝ (V → ℝ)}
    (hWpos : 1 ≤ Module.finrank ℝ W) (hWinj : ∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0) :
    ∃ f ∈ W, ∃ x ∈ B, f x ≠ 0 :=
  let ⟨f, hfW, hf0⟩ := exists_mem_ne_zero_of_finrank_pos hWpos
  ⟨f, hfW, by by_contra h; push Not at h; exact hf0 (hWinj f hfW h)⟩

private lemma exists_sum_eq_zero_ne_zero_of_two_le_card {B : Finset V} (hB : 2 ≤ #B) :
    ∃ f : V → ℝ, (∑ x ∈ B, f x = 0) ∧ (∃ x ∈ B, f x ≠ 0) := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #B)
  let f : V → ℝ := fun x ↦ if x = u then 1 else if x = v then -1 else 0
  have hsub : ({u, v} : Finset V) ⊆ B := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | h <;> [exact hu; exact Finset.mem_singleton.mp h ▸ hv]
  refine ⟨f, (Finset.sum_subset hsub fun x _ hx ↦ ?_).symm.trans ?_, ⟨u, hu, by simp [f]⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [f, hx.1, hx.2]
  · rw [Finset.sum_pair huv]; simp [f, huv.symm]

end BoundaryNorm

section EnergyAndRayleigh
variable {V : Type*} [Fintype V]

/-- Edge Dirichlet energy `(1 / 2) * ∑ x, ∑ y, if G.Adj x y then (f x - f y) ^ 2 else 0`. -/
noncomputable def edgeDirichletEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (f x - f y) ^ 2 else 0

theorem edgeDirichletEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    G.edgeDirichletEnergy f =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then (f x - f y) ^ 2 else 0 := rfl

theorem edgeDirichletEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    0 ≤ G.edgeDirichletEnergy f :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

@[simp, grind =]
theorem edgeDirichletEnergy_smul (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (f : V → ℝ) :
    G.edgeDirichletEnergy (c • f) = c ^ 2 * G.edgeDirichletEnergy f := by
  simp only [edgeDirichletEnergy_def, Pi.smul_apply, smul_eq_mul]
  have h : ∀ x y : V, (if G.Adj x y then (c * f x - c * f y) ^ 2 else 0) =
      c ^ 2 * (if G.Adj x y then (f x - f y) ^ 2 else 0) := fun _ _ ↦ by split_ifs <;> ring
  simp_rw [h, ← Finset.mul_sum]; ring

@[simp, grind =]
theorem edgeDirichletEnergy_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeDirichletEnergy 0 = 0 := by simp [edgeDirichletEnergy_def]

@[simp]
theorem edgeDirichletEnergy_const (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    G.edgeDirichletEnergy (fun _ ↦ c) = 0 := by simp [edgeDirichletEnergy_def]

@[simp]
theorem edgeDirichletEnergy_add_const (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (c : ℝ) : G.edgeDirichletEnergy (fun x ↦ f x + c) = G.edgeDirichletEnergy f := by
  simp only [edgeDirichletEnergy_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

@[simp]
theorem edgeDirichletEnergy_sub_const (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (c : ℝ) : G.edgeDirichletEnergy (fun x ↦ f x - c) = G.edgeDirichletEnergy f := by
  simpa only [sub_eq_add_neg] using G.edgeDirichletEnergy_add_const f (-c)

/-- Edge Dirichlet energy is monotone under spanning subgraphs `H ≤ G`. -/
theorem edgeDirichletEnergy_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) (f : V → ℝ) : H.edgeDirichletEnergy f ≤ G.edgeDirichletEnergy f :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
    by_cases hxy : H.Adj x y <;> [simp [hxy, hHG hxy]; (simp only [hxy, ↓reduceIte]; positivity)])
    (by positivity)

/-- Edge Dirichlet energy equals the Laplacian quadratic form `f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f)`. -/
theorem edgeDirichletEnergy_eq_dotProduct_lapMatrix [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    G.edgeDirichletEnergy f = f ⬝ᵥ (G.lapMatrix ℝ *ᵥ f) := by
  have h := G.lapMatrix_toLinearMap₂' ℝ f
  rw [Matrix.toLinearMap₂'_apply'] at h; rw [edgeDirichletEnergy_def, h, one_div, inv_mul_eq_div]

/-- Edge Dirichlet energy equals the sum of `(f u - f v) ^ 2` over `G.edgeFinset`. -/
theorem edgeDirichletEnergy_eq_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    G.edgeDirichletEnergy f =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun u v ↦ by ring⟩ e := by
  classical
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ (f u - f v) ^ 2, fun u v ↦ by ring⟩
  have h1 : ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
      ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; symm
    exact Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd))
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun _ _ _ _ h ↦ by ext <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h])
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [edgeDirichletEnergy_def, h1, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
    (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem),
    Finset.sum_congr rfl (g := fun e ↦ (2 : ℝ) * g e) fun e he ↦ by
      rw [Finset.sum_congr rfl (g := fun _ ↦ g e) fun _ hd ↦ congrArg g (Finset.mem_filter.mp hd).2,
        Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul,
        Nat.cast_ofNat],
    ← Finset.mul_sum]; ring

/-- Edge Dirichlet energy vanishes if and only if `f` is constant on connected components. -/
theorem edgeDirichletEnergy_eq_zero_iff_forall_reachable (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) : G.edgeDirichletEnergy f = 0 ↔ ∀ x y : V, G.Reachable x y → f x = f y := by
  classical
  rw [edgeDirichletEnergy_eq_dotProduct_lapMatrix, ← Matrix.toLinearMap₂'_apply',
    G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ f]

/-- Steklov Rayleigh quotient `ℰ_G(f) / ∑_{x ∈ B} f(x)²` (`0` when `f` vanishes on `B`). -/
noncomputable def steklovRayleigh (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (f : V → ℝ) : ℝ := G.edgeDirichletEnergy f / boundaryNormSq B f

theorem steklovRayleigh_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (f : V → ℝ) :
    G.steklovRayleigh B f = G.edgeDirichletEnergy f / boundaryNormSq B f := rfl

theorem steklovRayleigh_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (f : V → ℝ) : 0 ≤ G.steklovRayleigh B f :=
  div_nonneg (G.edgeDirichletEnergy_nonneg f) (boundaryNormSq_nonneg B f)

theorem steklovRayleigh_smul (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {c : ℝ} (hc : c ≠ 0) (f : V → ℝ) :
    G.steklovRayleigh B (c • f) = G.steklovRayleigh B f := by
  rw [steklovRayleigh_def, steklovRayleigh_def, edgeDirichletEnergy_smul, boundaryNormSq_smul,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem steklovRayleigh_univ_eq_rayleighQuotient [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    G.steklovRayleigh Finset.univ f = Matrix.rayleighQuotient (G.lapMatrix ℝ) f := by
  rw [steklovRayleigh_def, Matrix.rayleighQuotient_def,
    edgeDirichletEnergy_eq_dotProduct_lapMatrix, boundaryNormSq_univ_eq_dotProduct]

end EnergyAndRayleigh

section DiscreteLaplacian
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discrete combinatorial Laplacian `(Δ f)(x) = (G.lapMatrix ℝ *ᵥ f) x`. -/
def discreteLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : V → ℝ :=
  G.lapMatrix ℝ *ᵥ f

theorem discreteLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    G.discreteLaplacian f = G.lapMatrix ℝ *ᵥ f := rfl

@[simp, grind =]
theorem discreteLaplacian_apply (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (x : V) :
    G.discreteLaplacian f x = (G.lapMatrix ℝ *ᵥ f) x := rfl

theorem discreteLaplacian_apply_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (x : V) :
    G.discreteLaplacian f x = ∑ y : V, if G.Adj x y then f x - f y else 0 := by
  rw [discreteLaplacian_apply, G.lapMatrix_mulVec_apply' x f, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext y; simp [G.mem_neighborFinset]) fun _ _ ↦ rfl

@[simp, grind =]
theorem discreteLaplacian_smul (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (f : V → ℝ) :
    G.discreteLaplacian (c • f) = c • G.discreteLaplacian f :=
  Matrix.mulVec_smul (G.lapMatrix ℝ) c f

@[simp]
theorem discreteLaplacian_const (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    G.discreteLaplacian (fun _ ↦ c) = 0 := by ext x; rw [discreteLaplacian_apply_eq_sum]; simp

theorem dotProduct_discreteLaplacian_eq_edgeDirichletEnergy (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) : f ⬝ᵥ G.discreteLaplacian f = G.edgeDirichletEnergy f :=
  (G.edgeDirichletEnergy_eq_dotProduct_lapMatrix f).symm

theorem sum_mul_discreteLaplacian_eq_edgeDirichletEnergy (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) :
    ∑ x : V, f x * G.discreteLaplacian f x = G.edgeDirichletEnergy f :=
  G.dotProduct_discreteLaplacian_eq_edgeDirichletEnergy f

/-- Discrete outward normal derivative `∂_n f(x) = (Δ f)(x)` at vertex `x`. -/
def normalDerivative (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (x : V) : ℝ :=
  G.discreteLaplacian f x

theorem normalDerivative_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (x : V) :
    G.normalDerivative f x = G.discreteLaplacian f x := rfl

@[simp, grind =]
theorem normalDerivative_apply (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (x : V) :
    G.normalDerivative f x = G.discreteLaplacian f x := rfl

/-- Discrete Steklov eigenfunction of `(G, B)` with eigenvalue `σ`: `f|_B ≠ 0`, `Δ f = 0` on
`V \ B`, and `Δ f = σ f` on `B`. -/
def IsSteklovEigenfunction (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (σ : ℝ) (f : V → ℝ) : Prop :=
  (∃ x ∈ B, f x ≠ 0) ∧ (∀ x, x ∉ B → G.discreteLaplacian f x = 0) ∧
    (∀ x ∈ B, G.discreteLaplacian f x = σ * f x)

theorem isSteklovEigenfunction_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (σ : ℝ) (f : V → ℝ) : G.IsSteklovEigenfunction B σ f =
      ((∃ x ∈ B, f x ≠ 0) ∧ (∀ x, x ∉ B → G.discreteLaplacian f x = 0) ∧
        (∀ x ∈ B, G.discreteLaplacian f x = σ * f x)) := rfl

@[simp, grind =]
theorem isSteklovEigenfunction_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (σ : ℝ) (f : V → ℝ) : G.IsSteklovEigenfunction B σ f ↔
      (∃ x ∈ B, f x ≠ 0) ∧ (∀ x, x ∉ B → G.discreteLaplacian f x = 0) ∧
        (∀ x ∈ B, G.discreteLaplacian f x = σ * f x) := Iff.rfl

/-- Every Steklov eigenfunction with eigenvalue `σ` has Rayleigh quotient equal to `σ`. -/
theorem IsSteklovEigenfunction.steklovRayleigh_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {σ : ℝ} {f : V → ℝ} (hf : G.IsSteklovEigenfunction B σ f) :
    G.steklovRayleigh B f = σ := by
  rcases hf with ⟨hne, hint, hbd⟩
  have henergy : G.edgeDirichletEnergy f = σ * boundaryNormSq B f := by
    rw [← G.sum_mul_discreteLaplacian_eq_edgeDirichletEnergy f, boundaryNormSq_def, Finset.mul_sum,
      ← Finset.sum_subset (Finset.subset_univ B) fun x _ hxB ↦ by rw [hint x hxB, mul_zero]]
    exact Finset.sum_congr rfl fun x hxB ↦ by rw [hbd x hxB]; ring
  rw [steklovRayleigh_def, henergy,
    mul_div_cancel_right₀ _ ((boundaryNormSq_pos_iff B f).mpr hne).ne']

end DiscreteLaplacian

section Variational
variable {V : Type*} [Fintype V]

/-- Upper bounds for `σ_k(G, B)`: reals `r` admitting a `k`-dimensional `W ≤ (V → ℝ)` whose
restriction to `B` is injective (`dim(W|_B) = k`, giving immunity to interior components disjoint
from `B`) and on which `ℰ_G(f) ≤ r · ‖f‖_B²` for all `f ∈ W`. -/
def steklovUpperBounds (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (k : ℕ) : Set ℝ :=
  {r : ℝ | ∃ W : Submodule ℝ (V → ℝ), Module.finrank ℝ W = k ∧
    (∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0) ∧
    ∀ f ∈ W, G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f}

theorem steklovUpperBounds_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (k : ℕ) :
    G.steklovUpperBounds B k = {r : ℝ | ∃ W : Submodule ℝ (V → ℝ), Module.finrank ℝ W = k ∧
      (∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0) ∧
      ∀ f ∈ W, G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f} := rfl

@[simp, grind =]
theorem mem_steklovUpperBounds_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (k : ℕ) (r : ℝ) : r ∈ G.steklovUpperBounds B k ↔
      ∃ W : Submodule ℝ (V → ℝ), Module.finrank ℝ W = k ∧
        (∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0) ∧
        ∀ f ∈ W, G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f := Iff.rfl

/-- Orthogonal upper bounds for `σ_k(G, B)`: reals `r` admitting a `(k - 1)`-dimensional subspace
`W ≤ (V → ℝ)` injective on `B` with `∑_{x ∈ B} f(x) = 0` and `ℰ_G(f) ≤ r · ‖f‖_B²` on `W`. -/
def steklovOrthogonalUpperBounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (k : ℕ) : Set ℝ :=
  {r : ℝ | ∃ W : Submodule ℝ (V → ℝ), Module.finrank ℝ W = k - 1 ∧
    (∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0) ∧ (∀ f ∈ W, ∑ x ∈ B, f x = 0) ∧
    ∀ f ∈ W, G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f}

theorem steklovOrthogonalUpperBounds_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (k : ℕ) : G.steklovOrthogonalUpperBounds B k =
      {r : ℝ | ∃ W : Submodule ℝ (V → ℝ), Module.finrank ℝ W = k - 1 ∧
        (∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0) ∧ (∀ f ∈ W, ∑ x ∈ B, f x = 0) ∧
        ∀ f ∈ W, G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f} := rfl

@[simp, grind =]
theorem mem_steklovOrthogonalUpperBounds_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (k : ℕ) (r : ℝ) : r ∈ G.steklovOrthogonalUpperBounds B k ↔
      ∃ W : Submodule ℝ (V → ℝ), Module.finrank ℝ W = k - 1 ∧
        (∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0) ∧ (∀ f ∈ W, ∑ x ∈ B, f x = 0) ∧
        ∀ f ∈ W, G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f := Iff.rfl

/-- The `k`-th variational Steklov eigenvalue `σ_k(G, B)` (`1 ≤ k ≤ #B`) of `(G, B)`. -/
noncomputable def steklovEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (k : ℕ) : ℝ := sInf (G.steklovUpperBounds B k)

theorem steklovEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (k : ℕ) :
    G.steklovEigenvalue B k = sInf (G.steklovUpperBounds B k) := rfl

private lemma nonneg_of_mem_subspace_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {W : Submodule ℝ (V → ℝ)} (hWpos : 1 ≤ Module.finrank ℝ W)
    (hWinj : ∀ f ∈ W, (∀ x ∈ B, f x = 0) → f = 0) {r : ℝ}
    (hWbd : ∀ f ∈ W, G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f) : 0 ≤ r := by
  obtain ⟨f, hfW, hBne⟩ := exists_mem_ne_zero_on_boundary hWpos hWinj
  exact nonneg_of_mul_nonneg_left ((G.edgeDirichletEnergy_nonneg f).trans (hWbd f hfW))
    ((boundaryNormSq_pos_iff B f).mpr hBne)

private lemma span_singleton_subspace_props (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {f : V → ℝ} (hne : ∃ x ∈ B, f x ≠ 0) {r : ℝ}
    (hbd : G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f) :
    Module.finrank ℝ (Submodule.span ℝ {f}) = 1 ∧
      (∀ g ∈ Submodule.span ℝ {f}, (∀ x ∈ B, g x = 0) → g = 0) ∧
      (∀ g ∈ Submodule.span ℝ {f}, G.edgeDirichletEnergy g ≤ r * boundaryNormSq B g) :=
  ⟨finrank_span_singleton fun h ↦ by rcases hne with ⟨x, _, hx⟩; exact hx (congrFun h x),
    fun _ hg h0 ↦ by
      rcases Submodule.mem_span_singleton.mp hg with ⟨c, rfl⟩
      rcases hne with ⟨x, hxB, hfx⟩; simp [(mul_eq_zero.mp (h0 x hxB)).resolve_right hfx],
    fun _ hg ↦ by
      rcases Submodule.mem_span_singleton.mp hg with ⟨c, rfl⟩
      rw [edgeDirichletEnergy_smul, boundaryNormSq_smul]
      exact (mul_le_mul_of_nonneg_left hbd (sq_nonneg c)).trans_eq (by ring)⟩

/-- For `k ≤ #B`, the set `G.steklovUpperBounds B k` is nonempty. -/
theorem steklovUpperBounds_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {k : ℕ} (hk : k ≤ #B) : (G.steklovUpperBounds B k).Nonempty := by
  classical
  let extB : ({x : V // x ∈ B} → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun g x := if hx : x ∈ B then g ⟨x, hx⟩ else 0
      map_add' _ _ := by ext x; by_cases hx : x ∈ B <;> simp [hx]
      map_smul' _ _ := by ext x; by_cases hx : x ∈ B <;> simp [hx] }
  have hext_inj : Function.Injective extB := fun _ _ h ↦ by
    ext ⟨x, hx⟩; simpa [extB, hx] using congrFun h x
  obtain ⟨W, hWle, hWdim⟩ := exists_submodule_le_finrank_eq_local (LinearMap.range extB) k
    (by rw [LinearMap.finrank_range_of_inj hext_inj, Module.finrank_pi, Fintype.card_coe]; exact hk)
  refine ⟨2 * (Fintype.card V : ℝ), W, hWdim, fun f hf h0 ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hWle hf; ext x; by_cases hx : x ∈ B <;> [exact h0 x hx; simp [extB, hx]]
  · obtain ⟨g, rfl⟩ := hWle hf
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      show (if G.Adj x y then (extB g x - extB g y) ^ 2 else 0) ≤
        2 * (extB g x) ^ 2 + 2 * (extB g y) ^ 2 by
        split_ifs <;> [nlinarith [sq_nonneg (extB g x + extB g y)]; positivity])
      (by positivity)).trans_eq ?_
    have hsum_all : ∑ x : V, (extB g x) ^ 2 = boundaryNormSq B (extB g) :=
      (Finset.sum_subset (Finset.subset_univ B) fun x _ hxB ↦ by simp [extB, hxB]).symm
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_all]; ring

theorem bddBelow_steklovUpperBounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {k : ℕ} (hk : 1 ≤ k) : BddBelow (G.steklovUpperBounds B k) :=
  ⟨0, fun _ ⟨_, hWdim, hWinj, hWbd⟩ ↦ nonneg_of_mem_subspace_bound G (hWdim ▸ hk) hWinj hWbd⟩

theorem steklovEigenvalue_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {k : ℕ} (hk : 1 ≤ k) : 0 ≤ G.steklovEigenvalue B k :=
  Real.sInf_nonneg fun _ ⟨_, hWdim, hWinj, hWbd⟩ ↦
    nonneg_of_mem_subspace_bound G (hWdim ▸ hk) hWinj hWbd

/-- The first Steklov eigenvalue of any graph with nonempty boundary vanishes: `σ_1(G, B) = 0`. -/
theorem steklovEigenvalue_one_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} (hB : B.Nonempty) : G.steklovEigenvalue B 1 = 0 :=
  let ⟨x₀, hx₀⟩ := hB
  le_antisymm (csInf_le (G.bddBelow_steklovUpperBounds B le_rfl) ⟨_,
    span_singleton_subspace_props G (f := fun _ ↦ 1) ⟨x₀, hx₀, one_ne_zero⟩ (by simp)⟩)
    (G.steklovEigenvalue_nonneg B le_rfl)

/-- Monotonicity of `σ_k(G, B)` in `k` (`1 ≤ k₁ ≤ k₂ ≤ #B`). -/
theorem steklovEigenvalue_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ #B) :
    G.steklovEigenvalue B k₁ ≤ G.steklovEigenvalue B k₂ :=
  csInf_le_csInf (G.bddBelow_steklovUpperBounds B hk₁)
    (G.steklovUpperBounds_nonempty hk₂) fun _ ⟨W, hWdim, hWinj, hWbd⟩ ↦
      let ⟨W₁, hW₁le, hW₁dim⟩ := exists_submodule_le_finrank_eq_local W k₁ (hWdim ▸ hk₁₂)
      ⟨W₁, hW₁dim, fun f hf ↦ hWinj f (hW₁le hf), fun f hf ↦ hWbd f (hW₁le hf)⟩

/-- Monotonicity of `σ_k(G, B)` under spanning subgraphs `H ≤ G` (`1 ≤ k ≤ #B`). -/
theorem steklovEigenvalue_mono_graph {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) {B : Finset V} {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ #B) :
    H.steklovEigenvalue B k ≤ G.steklovEigenvalue B k :=
  csInf_le_csInf (H.bddBelow_steklovUpperBounds B hk₁) (G.steklovUpperBounds_nonempty hk₂)
    fun _ ⟨W, hWdim, hWinj, hWbd⟩ ↦
      ⟨W, hWdim, hWinj, fun f hf ↦ (edgeDirichletEnergy_mono hHG f).trans (hWbd f hf)⟩

/-- Orthogonal variational characterization of `σ_k(G, B)` (`2 ≤ k ≤ #B`). -/
theorem steklovEigenvalue_eq_sInf_steklovOrthogonalUpperBounds
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} {k : ℕ}
    (hk2 : 2 ≤ k) (hkB : k ≤ #B) :
    G.steklovEigenvalue B k = sInf (G.steklovOrthogonalUpperBounds B k) := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  let bsum : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun f := ∑ x ∈ B, f x, map_add' _ _ := by simp [Finset.sum_add_distrib],
      map_smul' _ _ := by simp [Finset.mul_sum] }
  rw [steklovEigenvalue_def]; congr 1; apply Set.Subset.antisymm
  · intro r ⟨W, hWdim, hWinj, hWbd⟩
    let φ : W →ₗ[ℝ] ℝ := bsum.comp W.subtype
    have hrank : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
      simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hKdim := (Submodule.equivMapOfInjective W.subtype
      (Submodule.subtype_injective W) (LinearMap.ker φ)).finrank_eq
    obtain ⟨U, hUle, hUdim⟩ := exists_submodule_le_finrank_eq_local
      ((LinearMap.ker φ).map W.subtype) (k - 1) (by rw [← hKdim]; rw [hWdim] at hrn; omega)
    exact ⟨U, hUdim,
      fun f hf ↦ by obtain ⟨⟨g, hgW⟩, _, rfl⟩ := Submodule.mem_map.mp (hUle hf); exact hWinj g hgW,
      fun f hf ↦ by obtain ⟨⟨_, _⟩, hker, rfl⟩ := Submodule.mem_map.mp (hUle hf); exact hker,
      fun f hf ↦ by obtain ⟨⟨g, hgW⟩, _, rfl⟩ := Submodule.mem_map.mp (hUle hf); exact hWbd g hgW⟩
  · intro r ⟨W, hWdim, hWinj, hWsum, hWbd⟩
    have hr0 : 0 ≤ r := nonneg_of_mem_subspace_bound G (by omega) hWinj hWbd
    let one : V → ℝ := fun _ ↦ 1
    let S : Submodule ℝ (V → ℝ) := Submodule.span ℝ {one}
    have hcard_ne : (#B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hBne.card_pos).ne'
    have hdisj : Disjoint W S := Submodule.disjoint_def.mpr fun f hfW hfS ↦ by
      rw [Submodule.mem_span_singleton] at hfS; rcases hfS with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · have honeW : one ∈ W := by simpa [inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hfW
        exact (hcard_ne <| by
          simpa only [one, Finset.sum_const, nsmul_eq_mul, mul_one] using hWsum one honeW).elim
    have hsupdim : Module.finrank ℝ (W ⊔ S : Submodule ℝ (V → ℝ)) = k := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq W S
      have hSdim : Module.finrank ℝ S = 1 := finrank_span_singleton fun h ↦ by
        rcases hBne with ⟨x₀, _⟩; simpa [one] using congrFun h x₀
      rw [hdisj.eq_bot, finrank_bot, add_zero, hWdim, hSdim] at h; omega
    refine ⟨W ⊔ S, hsupdim, fun f hf h0 ↦ ?_, fun f hf ↦ ?_⟩
    · rcases Submodule.mem_sup.mp hf with ⟨g, hgW, _, hhS, rfl⟩
      rcases Submodule.mem_span_singleton.mp hhS with ⟨c, rfl⟩
      have hc : c = 0 := (mul_eq_zero.mp (by
        have h1 : ∑ x ∈ B, (g + c • one) x = 0 := Finset.sum_eq_zero fun x hx ↦ h0 x hx
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one, mul_one,
          Finset.sum_add_distrib, hWsum g hgW, zero_add, Finset.sum_const, nsmul_eq_mul] using h1)
        ).resolve_left hcard_ne
      subst hc; simp only [zero_smul, add_zero] at h0 ⊢; exact hWinj g hgW h0
    · rcases Submodule.mem_sup.mp hf with ⟨g, hgW, _, hhS, rfl⟩
      rcases Submodule.mem_span_singleton.mp hhS with ⟨c, rfl⟩
      have hnorm : boundaryNormSq B (fun x ↦ g x + c) = boundaryNormSq B g + (#B : ℝ) * c ^ 2 := by
        simpa only [sub_neg_eq_add, hWsum g hgW, mul_zero, sub_zero, neg_sq] using
          boundaryNormSq_sub_const_eq B g (-c)
      rw [show g + c • one = fun x ↦ g x + c by ext _; simp [one], edgeDirichletEnergy_add_const,
        hnorm]
      have hpos : 0 ≤ r * ((#B : ℝ) * c ^ 2) := by positivity
      linarith [hWbd g hgW]

/-- Characterization of `σ_2(G, B)` as the infimum of `steklovRayleigh` over centered functions. -/
theorem steklovEigenvalue_two_eq_sInf_rayleigh_of_sum_eq_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} (hB : 2 ≤ #B) :
    G.steklovEigenvalue B 2 = sInf {r : ℝ | ∃ f : V → ℝ, (∑ x ∈ B, f x = 0) ∧
      (∃ x ∈ B, f x ≠ 0) ∧ G.steklovRayleigh B f = r} := by
  rw [G.steklovEigenvalue_eq_sInf_steklovOrthogonalUpperBounds le_rfl hB]
  set S₁ := G.steklovOrthogonalUpperBounds B 2
  set S₂ := {r : ℝ | ∃ f : V → ℝ, (∑ x ∈ B, f x = 0) ∧ (∃ x ∈ B, f x ≠ 0) ∧
    G.steklovRayleigh B f = r}
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ ⟨f, _, _, hr⟩ ↦ hr ▸ G.steklovRayleigh_nonneg B f⟩
  have hS₁_bdd : BddBelow S₁ :=
    ⟨0, fun _ ⟨_, hWdim, hWinj, _, hWbd⟩ ↦ nonneg_of_mem_subspace_bound G (by omega) hWinj hWbd⟩
  have hS₂_sub_S₁ : S₂ ⊆ S₁ := fun r ⟨f, hsum, hne, hr⟩ ↦ by
    have hbd : G.edgeDirichletEnergy f ≤ r * boundaryNormSq B f := by
      rw [← hr, steklovRayleigh_def, div_mul_cancel₀ _ ((boundaryNormSq_pos_iff B f).mpr hne).ne']
    obtain ⟨hdim, hinj, hWbd⟩ := span_singleton_subspace_props G hne hbd
    exact ⟨Submodule.span ℝ {f}, hdim, hinj, fun g hg ↦ by
      rcases Submodule.mem_span_singleton.mp hg with ⟨c, rfl⟩; simp [← Finset.mul_sum, hsum], hWbd⟩
  obtain ⟨f₀, hf₀_sum, hf₀_ne⟩ := exists_sum_eq_zero_ne_zero_of_two_le_card hB
  have hS₂_ne : S₂.Nonempty := ⟨G.steklovRayleigh B f₀, f₀, hf₀_sum, hf₀_ne, rfl⟩
  refine le_antisymm (csInf_le_csInf hS₁_bdd hS₂_ne hS₂_sub_S₁)
    (le_csInf (hS₂_ne.mono hS₂_sub_S₁) fun r ⟨W, hWdim, hWinj, hWsum, hWbd⟩ ↦ ?_)
  obtain ⟨f, hfW, hBne⟩ := exists_mem_ne_zero_on_boundary (by omega) hWinj
  exact (csInf_le hS₂_bdd ⟨f, hWsum f hfW, hBne, rfl⟩).trans
    ((div_le_iff₀ ((boundaryNormSq_pos_iff B f).mpr hBne)).mpr (hWbd f hfW))

/-- Rayleigh upper bound for `σ_2(G, B)` from any boundary-centered nonzero test function. -/
theorem steklovEigenvalue_two_le_of_sum_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {f : V → ℝ} (hsum : ∑ x ∈ B, f x = 0) (hne : ∃ x ∈ B, f x ≠ 0) :
    G.steklovEigenvalue B 2 ≤ G.steklovRayleigh B f := by
  have hB : 2 ≤ #B := by
    by_contra hlt; rcases hne with ⟨x₀, hx₀, hfx₀⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) (Finset.card_pos.mpr ⟨x₀, hx₀⟩))
    subst hy; simp only [Finset.mem_singleton] at hx₀; subst hx₀
    rw [Finset.sum_singleton] at hsum; exact hfx₀ hsum
  rw [G.steklovEigenvalue_two_eq_sInf_rayleigh_of_sum_eq_zero hB]
  exact csInf_le ⟨0, fun _ ⟨g, _, _, hr⟩ ↦ hr ▸ G.steklovRayleigh_nonneg B g⟩ ⟨f, hsum, hne, rfl⟩

/-- Pairwise-difference upper bound for `σ_2(G, B)`. -/
theorem steklovEigenvalue_two_le_two_mul_card_mul_div (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {f : V → ℝ} (hne : ∃ u ∈ B, ∃ v ∈ B, f u ≠ f v) :
    G.steklovEigenvalue B 2 ≤
      2 * (#B : ℝ) * (G.edgeDirichletEnergy f / ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2) := by
  rcases hne with ⟨u₀, hu₀, v₀, hv₀, huv⟩
  have hBne : B.Nonempty := ⟨u₀, hu₀⟩
  have hcard : (#B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hBne.card_pos).ne'
  let g : V → ℝ := fun x ↦ f x - (∑ y ∈ B, f y) / (#B : ℝ)
  have hg_sum : ∑ x ∈ B, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp [hcard]; simp
  have hg_ne : ∃ x ∈ B, g x ≠ 0 := by
    by_contra h; push Not at h; exact huv (sub_eq_zero.mp (by linarith [h u₀ hu₀, h v₀ hv₀]))
  have hle : G.steklovEigenvalue B 2 ≤ G.edgeDirichletEnergy f / boundaryNormSq B g := by
    simpa only [g, steklovRayleigh_def, edgeDirichletEnergy_sub_const] using
      G.steklovEigenvalue_two_le_of_sum_eq_zero hg_sum hg_ne
  have hpair : ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2 = 2 * (#B : ℝ) * boundaryNormSq B g :=
    pair_sum_sq_eq_two_mul_card_mul_centered_normSq hBne f
  have hgnorm : boundaryNormSq B g ≠ 0 := ((boundaryNormSq_pos_iff B g).mpr hg_ne).ne'
  exact hle.trans_eq (by rw [hpair]; field_simp [hcard, hgnorm])

/-- Pairwise-difference characterization of `σ_2(G, B)` (`2 ≤ #B`). -/
theorem steklovEigenvalue_two_eq_two_mul_card_mul_sInf_div_pair_sum
    (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} (hB : 2 ≤ #B) :
    G.steklovEigenvalue B 2 =
      2 * (#B : ℝ) * sInf {r : ℝ | ∃ f : V → ℝ, (∃ u ∈ B, ∃ v ∈ B, f u ≠ f v) ∧
        G.edgeDirichletEnergy f / (∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2) = r} := by
  classical
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have h2B_pos : 0 < 2 * (#B : ℝ) := by positivity
  set S_pair := {r : ℝ | ∃ f : V → ℝ, (∃ u ∈ B, ∃ v ∈ B, f u ≠ f v) ∧
    G.edgeDirichletEnergy f / (∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2) = r}
  have hS_pair_bdd : BddBelow S_pair := ⟨0, fun _ ⟨f, _, hr⟩ ↦ hr ▸ div_nonneg
    (G.edgeDirichletEnergy_nonneg f)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩
  obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #B)
  refine le_antisymm ((div_le_iff₀' h2B_pos).mp <| le_csInf ⟨_, fun x ↦ if x = u₀ then 1 else 0,
    ⟨u₀, hu₀, v₀, hv₀, by simp [huv.symm]⟩, rfl⟩ fun r ⟨f, hne, hr⟩ ↦
      (div_le_iff₀' h2B_pos).mpr (hr ▸ G.steklovEigenvalue_two_le_two_mul_card_mul_div hne)) ?_
  rw [G.steklovEigenvalue_two_eq_sInf_rayleigh_of_sum_eq_zero hB]
  obtain ⟨f₀, hf₀_sum, hf₀_ne⟩ := exists_sum_eq_zero_ne_zero_of_two_le_card hB
  refine le_csInf ⟨_, f₀, hf₀_sum, hf₀_ne, rfl⟩ fun r ⟨f, hsum, hne, hr⟩ ↦ ?_
  have hnonconst : ∃ u ∈ B, ∃ v ∈ B, f u ≠ f v := by
    by_contra hconst; push Not at hconst; rcases hne with ⟨a, ha, hfa⟩
    have hsum' : ∑ x ∈ B, f x = (#B : ℝ) * f a := by
      rw [Finset.sum_congr rfl fun x hx ↦ hconst x hx a ha, Finset.sum_const, nsmul_eq_mul]
    exact hfa ((mul_eq_zero.mp (hsum'.symm.trans hsum)).resolve_left
      (Nat.cast_pos.mpr hBne.card_pos).ne')
  have hpair : ∑ u ∈ B, ∑ v ∈ B, (f u - f v) ^ 2 = 2 * (#B : ℝ) * boundaryNormSq B f := by
    simpa only [hsum, zero_div, sub_zero] using
      pair_sum_sq_eq_two_mul_card_mul_centered_normSq hBne f
  have hnorm_ne : boundaryNormSq B f ≠ 0 := ((boundaryNormSq_pos_iff B f).mpr hne).ne'
  refine (mul_le_mul_of_nonneg_left (csInf_le hS_pair_bdd ⟨f, hnonconst, rfl⟩) h2B_pos.le).trans_eq
    (by rw [hpair, ← hr, steklovRayleigh_def]; field_simp [h2B_pos.ne', hnorm_ne])

/-- Full-boundary identity: `σ_{k + 1}(G, V)` equals the `k`-th ascending Laplacian eigenvalue. -/
theorem steklovEigenvalue_univ_eq_eigenvaluesInc [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k < Fintype.card V) :
    G.steklovEigenvalue Finset.univ (k + 1) =
      (G.isHermitian_lapMatrix ℝ).eigenvaluesInc ⟨k, hk⟩ := by
  have hH := G.isHermitian_lapMatrix ℝ
  rw [hH.eigenvaluesInc_eq_minMaxFunctional ⟨k, hk⟩, Matrix.minMaxFunctional_def,
    steklovEigenvalue_def]
  set S_mm := {r : ℝ | ∃ F : Submodule ℝ (V → ℝ), Module.finrank ℝ F = k + 1 ∧
    Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (G.lapMatrix ℝ)) F = r}
  obtain ⟨F₀, _, hF₀dim⟩ := exists_submodule_le_finrank_eq_local (⊤ : Submodule ℝ (V → ℝ)) (k + 1)
    (by rw [finrank_top, Module.finrank_pi]; exact hk)
  have hpos_univ : ∀ {f : V → ℝ}, f ≠ 0 → 0 < boundaryNormSq Finset.univ f := fun {f} hf0 ↦
    (boundaryNormSq_pos_iff _ _).mpr
      (by by_contra h; push Not at h; exact hf0 (funext fun x ↦ h x (Finset.mem_univ x)))
  have hS_mm_bdd : BddBelow S_mm := ⟨0, fun _ ⟨F, hFdim, hr⟩ ↦ by
    obtain ⟨x, hxF, hx0⟩ := exists_mem_ne_zero_of_finrank_pos (by omega : 1 ≤ Module.finrank ℝ F)
    rw [← hr, Matrix.subspaceSupNonZero_def]
    exact (G.steklovRayleigh_univ_eq_rayleighQuotient x ▸ G.steklovRayleigh_nonneg _ x).trans
      (le_csSup (hH.bddAbove_rayleighQuotient F) ⟨x, hxF, hx0, rfl⟩)⟩
  refine le_antisymm (csInf_le_csInf (G.bddBelow_steklovUpperBounds Finset.univ (Nat.succ_pos k))
    ⟨_, F₀, hF₀dim, rfl⟩ fun r ⟨F, hFdim, hr⟩ ↦
      ⟨F, hFdim, fun _ _ h0 ↦ funext fun x ↦ h0 x (Finset.mem_univ x), fun f hf ↦ ?_⟩) ?_
  · by_cases hf0 : f = 0
    · subst hf0; simp
    · have hray_le : G.steklovRayleigh Finset.univ f ≤ r := by
        rw [G.steklovRayleigh_univ_eq_rayleighQuotient, ← hr, Matrix.subspaceSupNonZero_def]
        exact le_csSup (hH.bddAbove_rayleighQuotient F) ⟨f, hf, hf0, rfl⟩
      exact (div_le_iff₀ (hpos_univ hf0)).mp hray_le
  · refine le_csInf (G.steklovUpperBounds_nonempty (by rw [Finset.card_univ]; exact hk))
      fun r ⟨W, hWdim, _, hWbd⟩ ↦ ?_
    obtain ⟨x₀, hx₀W, hx₀0⟩ := exists_mem_ne_zero_of_finrank_pos (by omega : 1 ≤ Module.finrank ℝ W)
    refine (csInf_le hS_mm_bdd ⟨W, hWdim, rfl⟩).trans ?_
    rw [Matrix.subspaceSupNonZero_def]
    refine csSup_le ⟨_, x₀, hx₀W, hx₀0, rfl⟩ fun _ ⟨x, hxW, hx0, hs⟩ ↦ ?_
    rw [← hs, ← G.steklovRayleigh_univ_eq_rayleighQuotient, steklovRayleigh_def]
    exact (div_le_iff₀ (hpos_univ hx0)).mpr (hWbd x hxW)

/-- Any Steklov eigenfunction orthogonal to `1_B` provides an upper bound on `σ_2(G, B)`. -/
theorem IsSteklovEigenfunction.steklovEigenvalue_two_le [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} {σ : ℝ} {f : V → ℝ}
    (hf : G.IsSteklovEigenfunction B σ f) (hsum : ∑ x ∈ B, f x = 0) :
    G.steklovEigenvalue B 2 ≤ σ :=
  (G.steklovEigenvalue_two_le_of_sum_eq_zero hsum hf.1).trans_eq hf.steklovRayleigh_eq

end Variational

section VectorEmbedding
variable {V : Type*}

/-- Vector boundary squared norm `∑ x ∈ B, ‖v x‖ ^ 2` for `v : V → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vectorBoundaryNormSq {d : ℕ} (B : Finset V)
    (v : V → EuclideanSpace ℝ (Fin d)) : ℝ := ∑ x ∈ B, ‖v x‖ ^ 2

theorem vectorBoundaryNormSq_def {d : ℕ} (B : Finset V) (v : V → EuclideanSpace ℝ (Fin d)) :
    vectorBoundaryNormSq B v = ∑ x ∈ B, ‖v x‖ ^ 2 := rfl

theorem vectorBoundaryNormSq_nonneg {d : ℕ} (B : Finset V) (v : V → EuclideanSpace ℝ (Fin d)) :
    0 ≤ vectorBoundaryNormSq B v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem vectorBoundaryNormSq_pos_iff {d : ℕ} (B : Finset V) (v : V → EuclideanSpace ℝ (Fin d)) :
    0 < vectorBoundaryNormSq B v ↔ ∃ x ∈ B, v x ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (vectorBoundaryNormSq_nonneg B v), ne_comm, ne_eq,
    vectorBoundaryNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [sq_eq_zero_iff, norm_eq_zero]; push Not; rfl

theorem vectorBoundaryNormSq_eq_sum_coords {d : ℕ} (B : Finset V)
    (v : V → EuclideanSpace ℝ (Fin d)) :
    vectorBoundaryNormSq B v = ∑ i : Fin d, boundaryNormSq B (fun x ↦ v x i) := by
  simp only [vectorBoundaryNormSq_def, boundaryNormSq_def]
  have hnorm : ∀ x ∈ B, ‖v x‖ ^ 2 = ∑ i : Fin d, (v x i) ^ 2 := fun x _ ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_congr rfl hnorm, Finset.sum_comm]

variable [Fintype V]

/-- Vector edge Dirichlet energy `(1 / 2) * ∑ x, ∑ y, if G.Adj x y then ‖v x - v y‖ ^ 2 else 0`. -/
noncomputable def vectorEdgeDirichletEnergy (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (v : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then ‖v x - v y‖ ^ 2 else 0

theorem vectorEdgeDirichletEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (v : V → EuclideanSpace ℝ (Fin d)) : G.vectorEdgeDirichletEnergy v =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, if G.Adj x y then ‖v x - v y‖ ^ 2 else 0 := rfl

theorem vectorEdgeDirichletEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (v : V → EuclideanSpace ℝ (Fin d)) : 0 ≤ G.vectorEdgeDirichletEnergy v :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)

theorem vectorEdgeDirichletEnergy_eq_sum_coords (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (v : V → EuclideanSpace ℝ (Fin d)) :
    G.vectorEdgeDirichletEnergy v = ∑ i : Fin d, G.edgeDirichletEnergy (fun x ↦ v x i) := by
  simp only [vectorEdgeDirichletEnergy_def, edgeDirichletEnergy_def, ← Finset.mul_sum]; congr 1
  simp_rw [show ∀ x y : V, (if G.Adj x y then ‖v x - v y‖ ^ 2 else 0) =
      ∑ i : Fin d, if G.Adj x y then (v x i - v y i) ^ 2 else 0 from fun x y ↦ by
    split_ifs <;> [exact (EuclideanSpace.norm_sq_eq _).trans
      (Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]); simp]]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Vector embedding upper bound for `σ_2(G, B)`. -/
theorem steklovEigenvalue_two_le_vector_rayleigh (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (B : Finset V) {v : V → EuclideanSpace ℝ (Fin d)}
    (hsum : ∑ x ∈ B, v x = 0) (hne : ∃ x ∈ B, v x ≠ 0) :
    G.steklovEigenvalue B 2 ≤ G.vectorEdgeDirichletEnergy v / vectorBoundaryNormSq B v := by
  rw [le_div_iff₀ ((vectorBoundaryNormSq_pos_iff B v).mpr hne),
    vectorEdgeDirichletEnergy_eq_sum_coords, vectorBoundaryNormSq_eq_sum_coords, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsum_i : ∑ x ∈ B, v x i = 0 := by
    simpa only [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply] using
      congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) hsum
  by_cases hni : ∃ x ∈ B, v x i ≠ 0
  · exact ((le_div_iff₀ ((boundaryNormSq_pos_iff B _).mpr hni)).mp
      (G.steklovEigenvalue_two_le_of_sum_eq_zero hsum_i hni))
  · push Not at hni; rw [(boundaryNormSq_eq_zero_iff B _).mpr hni, mul_zero]
    exact G.edgeDirichletEnergy_nonneg _

/-- Vector embedding variational characterization of `σ_2(G, B)` (`1 ≤ d`, `2 ≤ #B`). -/
theorem steklovEigenvalue_two_eq_sInf_vector_rayleigh (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (B : Finset V) (hB : 2 ≤ #B) :
    G.steklovEigenvalue B 2 = sInf {r : ℝ | ∃ v : V → EuclideanSpace ℝ (Fin d),
      (∑ x ∈ B, v x = 0) ∧ (∃ x ∈ B, v x ≠ 0) ∧
      G.vectorEdgeDirichletEnergy v / vectorBoundaryNormSq B v = r} := by
  set S_vec := {r : ℝ | ∃ v : V → EuclideanSpace ℝ (Fin d), (∑ x ∈ B, v x = 0) ∧
    (∃ x ∈ B, v x ≠ 0) ∧ G.vectorEdgeDirichletEnergy v / vectorBoundaryNormSq B v = r}
  have hS_vec_bdd : BddBelow S_vec := ⟨0, fun _ ⟨v, _, _, hr⟩ ↦
    hr ▸ div_nonneg (G.vectorEdgeDirichletEnergy_nonneg v) (vectorBoundaryNormSq_nonneg B v)⟩
  let i₀ : Fin d := ⟨0, hd⟩
  have hlift : ∀ f : V → ℝ, (∑ x ∈ B, f x = 0) → (∃ x ∈ B, f x ≠ 0) →
      G.steklovRayleigh B f ∈ S_vec := fun f hsum hne ↦ by
    let v : V → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ if j = i₀ then f x else 0)
    have hv : ∀ x j, v x j = if j = i₀ then f x else 0 := fun _ _ ↦ rfl
    have h0c : ∀ j : Fin d, j ≠ i₀ → (fun x ↦ v x j) = 0 := fun j hj ↦ by ext x; simp [hv, hj]
    refine ⟨v, PiLp.ext fun j ↦ ?_, ?_, ?_⟩
    · change (∑ x ∈ B, v x).ofLp j = 0; rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hj : j = i₀ <;> [simpa [hv, hj] using hsum; simp [hv, hj]]
    · rcases hne with ⟨x, hxB, hfx⟩
      exact ⟨x, hxB, fun h0 ↦ hfx (by simpa [hv] using congrArg (fun w ↦ w i₀) h0)⟩
    · rw [vectorEdgeDirichletEnergy_eq_sum_coords, vectorBoundaryNormSq_eq_sum_coords,
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [h0c j hj, edgeDirichletEnergy_zero])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim),
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [h0c j hj, boundaryNormSq_zero])
          (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
      simp [hv, steklovRayleigh_def]
  obtain ⟨f₀, hf₀_sum, hf₀_ne⟩ := exists_sum_eq_zero_ne_zero_of_two_le_card hB
  refine le_antisymm
    (le_csInf ⟨_, hlift f₀ hf₀_sum hf₀_ne⟩ fun _ ⟨v, hsum, hne, hr⟩ ↦
      hr ▸ G.steklovEigenvalue_two_le_vector_rayleigh B hsum hne)
    ((G.steklovEigenvalue_two_eq_sInf_rayleigh_of_sum_eq_zero hB).symm ▸
      csInf_le_csInf hS_vec_bdd ⟨_, f₀, hf₀_sum, hf₀_ne, rfl⟩
        fun _ ⟨f, hsum, hne, hr⟩ ↦ hr ▸ hlift f hsum hne)

end VectorEmbedding

section ComponentReduction
variable {V : Type*}

/-- The induced subgraph on `{v : V | G.Reachable u₀ v}` is connected. -/
theorem connected_induce_reachable (G : SimpleGraph V) (u₀ : V) :
    (G.induce {v : V | G.Reachable u₀ v}).Connected := by
  let S : Set V := {v : V | G.Reachable u₀ v}
  refine @Connected.mk _ (G.induce S) (fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_) ⟨⟨u₀, Reachable.refl u₀⟩⟩
  have lift : ∀ {a b : V} (p : G.Walk a b) (ha : G.Reachable u₀ a),
      (G.induce S).Reachable ⟨a, ha⟩ ⟨b, ha.trans p.reachable⟩ := by
    intro a b p ha; induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab p ih =>
      exact (@Adj.reachable _ (G.induce S) ⟨a, ha⟩ ⟨b, ha.trans hab.reachable⟩ hab).trans
        (ih (ha.trans hab.reachable))
  obtain ⟨px⟩ := hx; obtain ⟨py⟩ := hy
  exact (lift px (Reachable.refl u₀)).symm.trans (lift py (Reachable.refl u₀))

variable [Fintype V]

/-- If two boundary vertices lie in different connected components of `G`, then `σ_2(G, B) = 0`. -/
theorem steklovEigenvalue_two_eq_zero_of_exists_not_reachable (G : SimpleGraph V)
    [DecidableRel G.Adj] {B : Finset V} (h : ∃ u ∈ B, ∃ v ∈ B, ¬ G.Reachable u v) :
    G.steklovEigenvalue B 2 = 0 := by
  classical
  rcases h with ⟨u₀, hu₀, v₀, hv₀, huv⟩
  let A : Finset V := B.filter (G.Reachable u₀ ·)
  let C : Finset V := B.filter (¬ G.Reachable u₀ ·)
  have hCpos : (0 : ℝ) < (#C : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, huv⟩⟩)
  let f : V → ℝ := fun x ↦ if G.Reachable u₀ x then (#C : ℝ) else -(#A : ℝ)
  have hsum : ∑ x ∈ B, f x = 0 := by
    rw [← Finset.filter_union_filter_not_eq (G.Reachable u₀ ·) B,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
      Finset.sum_congr rfl (g := fun _ ↦ (#C : ℝ))
        (fun x hx ↦ ite_eq_left (Finset.mem_filter.mp hx).2),
      Finset.sum_congr rfl (g := fun _ ↦ -(#A : ℝ))
        (fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  have henergy : G.edgeDirichletEnergy f = 0 :=
    (G.edgeDirichletEnergy_eq_zero_iff_forall_reachable f).mpr fun x y hxy ↦ by
      by_cases hx : G.Reachable u₀ x <;>
        [simp [f, hx, hx.trans hxy];
         simp [f, hx, show ¬ G.Reachable u₀ y from fun hy ↦ hx (hy.trans hxy.symm)]]
  refine le_antisymm ?_ (G.steklovEigenvalue_nonneg B (by omega))
  have hle := G.steklovEigenvalue_two_le_of_sum_eq_zero hsum ⟨u₀, hu₀, by simp [f, hCpos.ne']⟩
  rwa [steklovRayleigh_def, henergy, zero_div] at hle

/-- Connected-component reduction: if all boundary vertices lie in `S = {v | G.Reachable u₀ v}`,
then `σ_k(G, B) = σ_k(G.induce S, B_S)`. -/
theorem steklovEigenvalue_eq_induce_component [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {u₀ : V} (hreach : ∀ u ∈ B, G.Reachable u₀ u) (k : ℕ) :
    G.steklovEigenvalue B k =
      (G.induce {v : V | G.Reachable u₀ v}).steklovEigenvalue
        (Finset.univ.filter (fun x : {v : V | G.Reachable u₀ v} ↦ (x : V) ∈ B)) k := by
  let S : Set V := {v : V | G.Reachable u₀ v}
  let B_S : Finset S := Finset.univ.filter (fun x : S ↦ (x : V) ∈ B)
  let res : (V → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun f x := f x.val, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let ext0 : (S → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun g x := if hx : G.Reachable u₀ x then g ⟨x, hx⟩ else 0
      map_add' _ _ := by ext x; by_cases hx : G.Reachable u₀ x <;> simp [hx]
      map_smul' _ _ := by ext x; by_cases hx : G.Reachable u₀ x <;> simp [hx] }
  have hres_ext0 : ∀ g : S → ℝ, res (ext0 g) = g := fun g ↦ by
    ext ⟨x, hx⟩; have hx' : G.Reachable u₀ x := hx; simp [res, ext0, hx']
  have h1 : ∀ h : V → ℝ, ∑ x : S, h x.val = ∑ x : V, if G.Reachable u₀ x then h x else 0 := fun h ↦
    (Finset.sum_bij (fun x _ ↦ x.val)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).trans
      (Finset.sum_filter _ _)
  have hadj : ∀ f : V → ℝ,
      ∑ x : S, ∑ y : S, (if (G.induce S).Adj x y then (f x.val - f y.val) ^ 2 else 0) =
      ∑ x : V, ∑ y : V,
        if G.Reachable u₀ x ∧ G.Reachable u₀ y ∧ G.Adj x y then (f x - f y) ^ 2 else 0 := fun f ↦ by
    simp_rw [show ∀ x : S,
        ∑ y : S, (if (G.induce S).Adj x y then (f x.val - f y.val) ^ 2 else 0) =
        ∑ y : V, if G.Reachable u₀ y ∧ G.Adj x.val y then (f x.val - f y) ^ 2 else 0 from fun x ↦ by
      simpa only [SimpleGraph.induce_adj] using
        (h1 (fun y ↦ if G.Adj x.val y then (f x.val - f y) ^ 2 else 0)).trans
          (Finset.sum_congr rfl fun y _ ↦ by by_cases hy : G.Reachable u₀ y <;> simp [hy])]
    exact (h1 (fun x ↦ ∑ y : V,
      if G.Reachable u₀ y ∧ G.Adj x y then (f x - f y) ^ 2 else 0)).trans
      (Finset.sum_congr rfl fun x _ ↦ by by_cases hx : G.Reachable u₀ x <;> simp [hx])
  have hnorm_res : ∀ f : V → ℝ, boundaryNormSq B_S (res f) = boundaryNormSq B f := fun f ↦
    Finset.sum_bij (fun (x : S) _ ↦ x.val) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hreach v hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [steklovEigenvalue_def, steklovEigenvalue_def]; congr 1; ext r
  simp only [mem_steklovUpperBounds_iff]; constructor
  · rintro ⟨W, hWdim, hWinj, hWbd⟩
    have hker : LinearMap.ker (res.comp W.subtype) = ⊥ := by
      rw [Submodule.eq_bot_iff]; exact fun ⟨f, hfW⟩ h ↦
        Subtype.ext (hWinj f hfW fun x hxB ↦ congrFun h ⟨x, hreach x hxB⟩)
    refine ⟨W.map res, ?_, fun g hg h0 ↦ ?_, fun g hg ↦ ?_⟩
    · have h := LinearMap.finrank_range_add_finrank_ker (res.comp W.subtype)
      rw [hker, finrank_bot, add_zero, hWdim,
        show LinearMap.range (res.comp W.subtype) = W.map res by
          ext g; simp [Submodule.mem_map]] at h; exact h
    · obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hg
      simp [hWinj f hfW fun x hxB ↦
        h0 ⟨x, hreach x hxB⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB⟩)]
    · obtain ⟨f, hfW, rfl⟩ := Submodule.mem_map.mp hg
      rw [hnorm_res f]; refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (hWbd f hfW)
      change ∑ x : S, ∑ y : S, (if (G.induce S).Adj x y then (f x.val - f y.val) ^ 2 else 0) ≤ _
      rw [hadj f]; exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
        split_ifs with h1 h2 <;> [exact le_rfl; exact (h2 h1.2.2).elim; positivity; exact le_rfl]
  · rintro ⟨U, hUdim, hUinj, hUbd⟩
    refine ⟨U.map ext0, by rw [← (Submodule.equivMapOfInjective ext0
      (Function.LeftInverse.injective hres_ext0) U).finrank_eq, hUdim], fun f hf h0 ↦ ?_,
      fun f hf ↦ ?_⟩
    · obtain ⟨g, hgU, rfl⟩ := Submodule.mem_map.mp hf
      simp [hUinj g hgU fun x hxB ↦ by
        have hx : G.Reachable u₀ x.val := x.property
        simpa [ext0, hx] using h0 x.val (Finset.mem_filter.mp hxB).2]
    · obtain ⟨g, hgU, rfl⟩ := Submodule.mem_map.mp hf
      have he : G.edgeDirichletEnergy (ext0 g) = (G.induce S).edgeDirichletEnergy g := by
        rw [edgeDirichletEnergy_def, edgeDirichletEnergy_def]; congr 1
        simp_rw [show ∀ x y : V, (if G.Adj x y then (ext0 g x - ext0 g y) ^ 2 else 0) =
            if G.Reachable u₀ x ∧ G.Reachable u₀ y ∧ G.Adj x y then
              (ext0 g x - ext0 g y) ^ 2 else 0 from fun x y ↦ by
          by_cases hadj' : G.Adj x y
          · by_cases hx : G.Reachable u₀ x
            · simp [hadj', hx, hx.trans hadj'.reachable]
            · simp [hadj', hx, show ¬ G.Reachable u₀ y from
                fun hy ↦ hx (hy.trans hadj'.symm.reachable), ext0]
          · simp [hadj']]
        rw [← hadj (ext0 g)]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          have hx : G.Reachable u₀ x.val := x.property; have hy : G.Reachable u₀ y.val := y.property
          simp [ext0, hx, hy]
      rw [he, ← hnorm_res (ext0 g), hres_ext0]; exact hUbd g hgU

/-- Specialization of connected-component reduction to `σ_2(G, B)`. -/
theorem steklovEigenvalue_two_eq_induce_component [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Finset V} {u₀ : V} (hreach : ∀ u ∈ B, G.Reachable u₀ u) :
    G.steklovEigenvalue B 2 =
      (G.induce {v : V | G.Reachable u₀ v}).steklovEigenvalue
        (Finset.univ.filter (fun x : {v : V | G.Reachable u₀ v} ↦ (x : V) ∈ B)) 2 :=
  G.steklovEigenvalue_eq_induce_component hreach 2

end ComponentReduction

section ConcreteWitnesses

/-- Complete graph `⊤` on `Fin n` (`2 ≤ n`) with full boundary `Finset.univ`: `σ_2(K_n, V) = n`. -/
theorem steklovEigenvalue_two_top_univ {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).steklovEigenvalue Finset.univ 2 = (n : ℝ) := by
  have hB : 2 ≤ #(Finset.univ : Finset (Fin n)) := by simpa using hn
  rw [(⊤ : SimpleGraph (Fin n)).steklovEigenvalue_two_eq_sInf_rayleigh_of_sum_eq_zero hB]
  have hray : ∀ f : Fin n → ℝ, ∑ x : Fin n, f x = 0 → (∃ x : Fin n, f x ≠ 0) →
      (⊤ : SimpleGraph (Fin n)).steklovRayleigh Finset.univ f = (n : ℝ) := fun f hsum ⟨x₀, hx₀⟩ ↦ by
    have hlap : ∀ x : Fin n, (⊤ : SimpleGraph (Fin n)).discreteLaplacian f x = (n : ℝ) * f x :=
      fun x ↦ by
        rw [discreteLaplacian_apply_eq_sum]
        have h1 : ∑ y : Fin n, (if x ≠ y then f x - f y else 0) = ∑ y : Fin n, (f x - f y) :=
          Finset.sum_congr rfl fun y _ ↦ by by_cases hxy : x = y <;> simp [hxy]
        simpa [Finset.sum_sub_distrib, hsum] using h1
    have henergy : (⊤ : SimpleGraph (Fin n)).edgeDirichletEnergy f =
        (n : ℝ) * boundaryNormSq Finset.univ f := by
      rw [← (⊤ : SimpleGraph (Fin n)).sum_mul_discreteLaplacian_eq_edgeDirichletEnergy f,
        boundaryNormSq_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hlap x]; ring
    rw [steklovRayleigh_def, henergy, mul_div_cancel_right₀ _
      ((boundaryNormSq_pos_iff Finset.univ f).mpr ⟨x₀, Finset.mem_univ _, hx₀⟩).ne']
  rw [show {r : ℝ | ∃ f : Fin n → ℝ, (∑ x ∈ (Finset.univ : Finset (Fin n)), f x = 0) ∧
      (∃ x ∈ (Finset.univ : Finset (Fin n)), f x ≠ 0) ∧
      (⊤ : SimpleGraph (Fin n)).steklovRayleigh Finset.univ f = r} = {(n : ℝ)} by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨f, hsum, ⟨x, _, hfx⟩, hr⟩ ↦ hr ▸ hray f hsum ⟨x, hfx⟩, fun hr ↦ ?_⟩
    subst hr; obtain ⟨f, hsum, x, _, hfx⟩ := exists_sum_eq_zero_ne_zero_of_two_le_card hB
    exact ⟨f, hsum, ⟨x, Finset.mem_univ _, hfx⟩, hray f hsum ⟨x, hfx⟩⟩, csInf_singleton]

/-- On the edgeless graph `⊥` with boundary `2 ≤ #B`, `σ_2(⊥, B) = 0`. -/
theorem steklovEigenvalue_two_bot {V : Type*} [Fintype V] {B : Finset V} (hB : 2 ≤ #B) :
    (⊥ : SimpleGraph V).steklovEigenvalue B 2 = 0 := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < #B)
  exact (⊥ : SimpleGraph V).steklovEigenvalue_two_eq_zero_of_exists_not_reachable
    ⟨u, hu, v, hv, fun ⟨p⟩ ↦ huv (by cases p with | nil => rfl | cons h _ => exact h.elim)⟩

/-- Positive non-vacuity witness on `Fin 2`: `![1, -1]` is a Steklov eigenfunction of `K_2`. -/
theorem exists_isSteklovEigenfunction_fin_two :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (B : Finset (Fin 2)) (σ : ℝ)
      (f : Fin 2 → ℝ), G.IsSteklovEigenfunction B σ f ∧ σ = 2 := by
  refine ⟨⊤, inferInstance, Finset.univ, 2, ![1, -1],
    ⟨⟨0, Finset.mem_univ 0, by simp⟩, fun x hx ↦ (hx (Finset.mem_univ x)).elim, fun x _ ↦ ?_⟩, rfl⟩
  rw [discreteLaplacian_apply_eq_sum]; fin_cases x <;> simp [Fin.sum_univ_two] <;> norm_num

/-- Negative non-tautology witness on `Fin 2`: `![1, 0]` is not a Steklov eigenfunction of `K_2`. -/
theorem exists_not_isSteklovEigenfunction_fin_two :
    ∃ (G : SimpleGraph (Fin 2)) (_ : DecidableRel G.Adj) (B : Finset (Fin 2))
      (f : Fin 2 → ℝ), ∀ σ : ℝ, ¬ G.IsSteklovEigenfunction B σ f := by
  refine ⟨⊤, inferInstance, Finset.univ, ![1, 0], fun σ h ↦ ?_⟩
  have h1 := h.2.2 1 (Finset.mem_univ 1)
  rw [discreteLaplacian_apply_eq_sum] at h1; simp [Fin.sum_univ_two] at h1

/-- Positive separation witness on `Fin 3`: `σ_2(K_3, V) = 3`, whereas `σ_2(⊥, V) = 0`. -/
theorem exists_steklovEigenvalue_two_pos_fin_three :
    ∃ (G₁ G₂ : SimpleGraph (Fin 3)) (_ : DecidableRel G₁.Adj) (_ : DecidableRel G₂.Adj),
      G₁.steklovEigenvalue Finset.univ 2 = 3 ∧ G₂.steklovEigenvalue Finset.univ 2 = 0 :=
  ⟨⊤, ⊥, inferInstance, inferInstance,
    by simpa using steklovEigenvalue_two_top_univ (n := 3) (by omega),
    steklovEigenvalue_two_bot (B := (Finset.univ : Finset (Fin 3))) (by simp)⟩

end ConcreteWitnesses

end SimpleGraph

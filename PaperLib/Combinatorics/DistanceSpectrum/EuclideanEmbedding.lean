/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian

/-!
# Quadratic Embeddings, Schoenberg's Criterion, and Variational QEC Foundations

Quadratic embeddings of simple graphs into real seminormed and Hilbert spaces, the QE class
`SimpleGraph.IsOfQEClass`, the codimension-two unit zero-sum sphere `SimpleGraph.qecSphere`, and
the Obata–Zakiyyah quadratic embedding constant `SimpleGraph.qec` (`QEC(G)`), building on
`SimpleGraph.distanceMatrix` and `TauCeti.IsConditionallyNegDef`.

For general and finite simple graphs, this module establishes Schoenberg's equivalence between
membership in the QE class, Euclidean embeddability into `EuclideanSpace ℝ V`, conditional
negative definiteness of `G.distanceMatrix ℝ`, and nonpositivity `G.qec ≤ 0`, together with
isomorphism invariance, isometric-embedding monotonicity, and the `-1 ≤ G.qec` edge lower bound
for connected finite graphs on at least `2` vertices.

## Main declarations

- **Quadratic embeddings & QE class (`SimpleGraph`)**: `IsQuadraticEmbedding`,
  `isQuadraticEmbedding_def`, `isQuadraticEmbedding_iff`, `IsOfQEClass`, `isOfQEClass_def`.
- **Unit zero-sum sphere & `qec` (`SimpleGraph`)**: `qecSphere`, `qecSphere_def`,
  `mem_qecSphere_iff`, `nonempty_qecSphere`, `isCompact_qecSphere`, `qec`, `qec_def`,
  `isGreatest_image_qecSphere`, `exists_mem_qecSphere_eq_qec`, `le_qec_of_mem_qecSphere`,
  `dotProduct_distanceMatrix_le_qec_mul_sum_sq`, `qec_le_iff`.
- **Schoenberg's equivalence (`SimpleGraph`)**:
  `IsQuadraticEmbedding.isConditionallyNegDef_distanceMatrix`,
  `isConditionallyNegDef_distanceMatrix_iff_forall_zero_sum`,
  `exists_euclideanSpace_isQuadraticEmbedding_of_isConditionallyNegDef`,
  `isOfQEClass_iff_exists_euclideanSpace`,
  `isOfQEClass_iff_isConditionallyNegDef_distanceMatrix`,
  `isConditionallyNegDef_distanceMatrix_iff_qec_le_zero`, `isOfQEClass_iff_qec_le_zero`.
- **Invariance, monotonicity & edge bound (`SimpleGraph`)**: `Iso.qec_eq`, `Iso.isOfQEClass_iff`,
  `qec_le_of_dist_eq`, `Connected.neg_one_le_qec`.

## References

* Ferdi, Edy Tri Baskoro, Nobuaki Obata, Aditya Purwa Santika, *Quadratic Embedding Constants of
  Corona Graphs*, arXiv:2512.17258 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace

universe u

namespace SimpleGraph

/-! ### 1. Quadratic Embeddings and the QE Class -/

section QuadraticEmbeddingDefs

/-- A map `φ : V → E` from the vertex type of a simple graph `G` into a seminormed group `E` is a
*quadratic embedding* if `‖φ x - φ y‖ ^ 2 = (G.dist x y : ℝ)` for all vertices `x, y : V`. -/
def IsQuadraticEmbedding {V E : Type*} [SeminormedAddCommGroup E] (G : SimpleGraph V)
    (φ : V → E) : Prop :=
  ∀ x y : V, ‖φ x - φ y‖ ^ 2 = (G.dist x y : ℝ)

theorem isQuadraticEmbedding_def {V E : Type*} [SeminormedAddCommGroup E] (G : SimpleGraph V)
    (φ : V → E) : G.IsQuadraticEmbedding φ = ∀ x y : V, ‖φ x - φ y‖ ^ 2 = (G.dist x y : ℝ) := rfl

@[simp, grind =]
theorem isQuadraticEmbedding_iff {V E : Type*} [SeminormedAddCommGroup E] {G : SimpleGraph V}
    {φ : V → E} : G.IsQuadraticEmbedding φ ↔ ∀ x y : V, ‖φ x - φ y‖ ^ 2 = (G.dist x y : ℝ) :=
  Iff.rfl

/-- A simple graph `G` on `V : Type u` belongs to the *QE class* (`IsOfQEClass`) if it admits a
quadratic embedding into some real Hilbert space `H : Type u`. -/
def IsOfQEClass {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (φ : V → H), G.IsQuadraticEmbedding φ

theorem isOfQEClass_def {V : Type u} (G : SimpleGraph V) :
    G.IsOfQEClass =
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (φ : V → H), G.IsQuadraticEmbedding φ := rfl

end QuadraticEmbeddingDefs

/-! ### 2. The Unit Zero-Sum Sphere and Quadratic Embedding Constant -/

section QECSphereAndConstant

/-- The codimension-two unit sphere `{f : V → ℝ | ∑ v, f v ^ 2 = 1 ∧ ∑ v, f v = 0}` on a finite
vertex type `V`, serving as the variational domain of the quadratic embedding constant. -/
def qecSphere (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {f | ∑ v, f v ^ 2 = 1 ∧ ∑ v, f v = 0}

theorem qecSphere_def (V : Type*) [Fintype V] :
    qecSphere V = {f | ∑ v, f v ^ 2 = 1 ∧ ∑ v, f v = 0} := rfl

@[simp, grind =]
theorem mem_qecSphere_iff {V : Type*} [Fintype V] {f : V → ℝ} :
    f ∈ qecSphere V ↔ ∑ v, f v ^ 2 = 1 ∧ ∑ v, f v = 0 := Iff.rfl

private lemma sum_pair_eq_of_eq_zero_off {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (g : V → ℝ) (hg : ∀ w, w ≠ u → w ≠ v → g w = 0) :
    ∑ w : V, g w = g u + g v := by
  classical
  refine (Finset.sum_subset (Finset.subset_univ ({u, v} : Finset V)) fun w _ hw ↦ ?_).symm.trans
    (Finset.sum_pair huv)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact hg w hw.1 hw.2

private noncomputable def twoPointQecVec {V : Type*} [DecidableEq V] (u v : V) : V → ℝ :=
  fun w ↦ if w = u then 1 / Real.sqrt 2 else if w = v then -(1 / Real.sqrt 2) else 0

private lemma twoPointQecVec_mem_qecSphere {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) : twoPointQecVec u v ∈ qecSphere V := by
  have hsum := sum_pair_eq_of_eq_zero_off huv (twoPointQecVec u v) fun w hu hv ↦ by
    simp [twoPointQecVec, hu, hv]
  have hsq := sum_pair_eq_of_eq_zero_off huv (fun w ↦ twoPointQecVec u v w ^ 2) fun w hu hv ↦ by
    simp [twoPointQecVec, hu, hv]
  rw [mem_qecSphere_iff, hsq, hsum]
  simp only [twoPointQecVec, ↓reduceIte, huv.symm, add_neg_cancel, and_true]
  rw [neg_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num

private lemma dotProduct_distanceMatrix_twoPointQecVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    dotProduct (twoPointQecVec u v) ((G.distanceMatrix ℝ) *ᵥ twoPointQecVec u v) =
      -(G.dist u v : ℝ) := by
  have hmul : ∀ x : V, ((G.distanceMatrix ℝ) *ᵥ twoPointQecVec u v) x =
      (G.dist x u : ℝ) * (1 / Real.sqrt 2) + (G.dist x v : ℝ) * -(1 / Real.sqrt 2) := fun x ↦ by
    rw [Matrix.mulVec, dotProduct,
      sum_pair_eq_of_eq_zero_off huv (fun w ↦ G.distanceMatrix ℝ x w * twoPointQecVec u v w)
        fun w hu hv ↦ by simp [twoPointQecVec, hu, hv]]
    simp [twoPointQecVec, huv.symm]
  rw [dotProduct, sum_pair_eq_of_eq_zero_off huv
    (fun w ↦ twoPointQecVec u v w * ((G.distanceMatrix ℝ) *ᵥ twoPointQecVec u v) w)
    fun w hu hv ↦ by simp [twoPointQecVec, hu, hv]]
  simp only [hmul, twoPointQecVec, ↓reduceIte, huv.symm, dist_self, Nat.cast_zero, zero_mul,
    zero_add, add_zero]
  rw [G.dist_comm (u := v) (v := u)]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt zero_le_two]
  linear_combination -2 * (G.dist u v : ℝ) * hsq

/-- On any nontrivial finite vertex type `V`, the unit zero-sum sphere `qecSphere V` is nonempty. -/
theorem nonempty_qecSphere {V : Type*} [Fintype V] [Nontrivial V] : (qecSphere V).Nonempty := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨twoPointQecVec u v, twoPointQecVec_mem_qecSphere huv⟩

/-- On any finite vertex type `V`, the unit zero-sum sphere `qecSphere V` is compact. -/
theorem isCompact_qecSphere {V : Type*} [Fintype V] : IsCompact (qecSphere V) := by
  have hclosed : IsClosed (qecSphere V) :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  refine (isCompact_univ_pi fun _ : V ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun f hf v _ ↦ ?_
  have hle : f v ^ 2 ≤ 1 :=
    hf.1 ▸ Finset.single_le_sum (fun w _ ↦ sq_nonneg (f w)) (Finset.mem_univ v)
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa only [sq] using hle))

/-- The *quadratic embedding constant* `QEC(G)` of a finite simple graph `G`, defined as the
supremum of `dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)` over `f ∈ qecSphere V`. -/
noncomputable def qec {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup ((fun f : V → ℝ ↦ dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)) '' qecSphere V)

theorem qec_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.qec = sSup ((fun f : V → ℝ ↦ dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)) '' qecSphere V) := rfl

section NontrivialQEC
variable {V : Type*} [Fintype V] [Nontrivial V]

/-- On a nontrivial finite vertex type `V`, `G.qec` is the greatest element of the image of
`qecSphere V` under `f ↦ dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)`. -/
theorem isGreatest_image_qecSphere (G : SimpleGraph V) :
    IsGreatest ((fun f : V → ℝ ↦ dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)) '' qecSphere V)
      G.qec := by
  have hcont : Continuous (fun f : V → ℝ ↦ dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  have hK := isCompact_qecSphere.image hcont
  exact ⟨hK.sSup_mem (nonempty_qecSphere.image _), fun _ hy ↦ le_csSup hK.bddAbove hy⟩

/-- On a nontrivial finite vertex type `V`, some vector `f ∈ qecSphere V` attains `G.qec`. -/
theorem exists_mem_qecSphere_eq_qec (G : SimpleGraph V) :
    ∃ f ∈ qecSphere V, dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) = G.qec :=
  G.isGreatest_image_qecSphere.1

/-- Variational upper bound on `qecSphere V`: every `f ∈ qecSphere V` satisfies
`dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) ≤ G.qec`. -/
theorem le_qec_of_mem_qecSphere (G : SimpleGraph V) {f : V → ℝ} (hf : f ∈ qecSphere V) :
    dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) ≤ G.qec :=
  G.isGreatest_image_qecSphere.2 ⟨f, hf, rfl⟩

/-- Homogeneous zero-sum Rayleigh inequality for `G.qec`: for every `f : V → ℝ` with
`∑ v, f v = 0`, `dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) ≤ G.qec * ∑ v, f v ^ 2`. -/
theorem dotProduct_distanceMatrix_le_qec_mul_sum_sq (G : SimpleGraph V) {f : V → ℝ}
    (hf : ∑ v, f v = 0) :
    dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) ≤ G.qec * ∑ v, f v ^ 2 := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun v _ ↦ sq_nonneg (f v)) with hS0 | hS_pos
  · have hf0 : f = 0 := funext fun v ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sq_nonneg (f w)).mp hS0.symm v
        (Finset.mem_univ v))
    rw [← hS0, hf0]; simp only [Matrix.mulVec_zero, dotProduct_zero, mul_zero, le_refl]
  · let S : ℝ := ∑ v, f v ^ 2
    let s : ℝ := Real.sqrt S
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hS_pos).ne'
    let g : V → ℝ := s⁻¹ • f
    have hg_mem : g ∈ qecSphere V := by
      rw [mem_qecSphere_iff]
      refine ⟨?_, by simp [g, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf]⟩
      have hsq : ∑ v, g v ^ 2 = s⁻¹ ^ 2 * S := by
        dsimp only [g, S]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [Pi.smul_apply, smul_eq_mul]; ring
      rw [hsq, inv_pow, Real.sq_sqrt hS_pos.le, inv_mul_cancel₀ hS_pos.ne']
    have hf_eq : f = s • g := by ext v; simp [g, mul_inv_cancel_left₀ hs_ne]
    have hquad : dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) =
        S * dotProduct g ((G.distanceMatrix ℝ) *ᵥ g) := by
      conv_lhs => rw [hf_eq]
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, Real.sq_sqrt hS_pos.le]
    rw [hquad, mul_comm G.qec S]
    exact mul_le_mul_of_nonneg_left (G.le_qec_of_mem_qecSphere hg_mem) hS_pos.le

/-- Upper-bound characterization of `G.qec` on a nontrivial finite vertex type `V`: `G.qec ≤ c` if
and only if `dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) ≤ c` for every `f ∈ qecSphere V`. -/
theorem qec_le_iff {G : SimpleGraph V} {c : ℝ} :
    G.qec ≤ c ↔ ∀ f ∈ qecSphere V, dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) ≤ c := by
  refine ⟨fun hc f hf ↦ (G.le_qec_of_mem_qecSphere hf).trans hc, fun hc ↦ ?_⟩
  obtain ⟨f, hf, hfeq⟩ := G.exists_mem_qecSphere_eq_qec
  exact hfeq ▸ hc f hf

end NontrivialQEC
end QECSphereAndConstant

/-! ### 3. Schoenberg's Equivalence for Graph Distance Matrices -/

section SchoenbergEquivalence

private lemma sum_fiberwise_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (x : α → β) (c : α → ℝ) (F : β → ℝ) :
    (∑ b : β, (∑ a ∈ Finset.univ.filter (fun a ↦ x a = b), c a) * F b) =
      ∑ a : α, c a * F (x a) := by
  simp_rw [Finset.sum_mul]
  have h : ∀ b : β, ∑ a ∈ Finset.univ.filter (fun a ↦ x a = b), c a * F b =
      ∑ a ∈ Finset.univ.filter (fun a ↦ x a = b), c a * F (x a) := fun b ↦
    Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  simp_rw [h]
  exact Finset.sum_fiberwise_of_maps_to (fun a _ ↦ Finset.mem_univ (x a)) _

/-- **Schoenberg necessity**: if `G` admits a quadratic embedding `φ : V → E` into any real inner
product space `E`, then the all-pairs distance kernel `G.distanceMatrix ℝ` is conditionally
negative definite. -/
theorem IsQuadraticEmbedding.isConditionallyNegDef_distanceMatrix {V E : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V} {φ : V → E}
    (hφ : G.IsQuadraticEmbedding φ) :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) :=
  ((TauCeti.isConditionallyNegDef_norm_sub_sq (V := E)).comp φ).congr fun x y ↦
    (hφ x y).trans (G.distanceMatrix_apply ℝ x y).symm

/-- On a finite vertex type `V`, `G.distanceMatrix ℝ` is conditionally negative definite if and
only if every zero-sum vector `f : V → ℝ` satisfies
`dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) ≤ 0`. -/
theorem isConditionallyNegDef_distanceMatrix_iff_forall_zero_sum {V : Type*} [Fintype V]
    {G : SimpleGraph V} :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) ↔
      ∀ f : V → ℝ, ∑ v, f v = 0 → dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) ≤ 0 := by
  refine ⟨fun hD f hf ↦ ?_, fun h ↦ TauCeti.isConditionallyNegDef_iff.mpr
    ⟨fun x y ↦ by simp [G.dist_comm], fun m x c hc ↦ ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (hD.sum_nonpos id hf)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, id_eq]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  · classical
    let f : V → ℝ := fun v ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ x i = v), c i
    have hf_sum : ∑ v : V, f v = 0 := by
      rw [show ∑ v : V, f v = ∑ v : V, f v * 1 by simp, sum_fiberwise_mul x c (fun _ ↦ 1)]
      simpa using hc
    have hmul : ∀ u : V, ((G.distanceMatrix ℝ) *ᵥ f) u =
        ∑ j : Fin m, c j * G.distanceMatrix ℝ u (x j) := fun u ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact (Finset.sum_congr rfl fun v _ ↦ mul_comm _ _).trans
        (sum_fiberwise_mul x c fun v ↦ G.distanceMatrix ℝ u v)
    have hquad : dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) =
        ∑ i : Fin m, ∑ j : Fin m, c i * c j * G.distanceMatrix ℝ (x i) (x j) := by
      rw [dotProduct, sum_fiberwise_mul x c ((G.distanceMatrix ℝ) *ᵥ f)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmul, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hquad ▸ h f hf_sum

/-- **Schoenberg sufficiency for finite graphs**: if `G.distanceMatrix ℝ` is conditionally negative
definite on a finite vertex type `V`, then `G` admits a quadratic embedding into
`EuclideanSpace ℝ V`. -/
theorem exists_euclideanSpace_isQuadraticEmbedding_of_isConditionallyNegDef {V : Type*}
    [Fintype V] {G : SimpleGraph V}
    (hD : TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ)) :
    ∃ φ : V → EuclideanSpace ℝ V, G.IsQuadraticEmbedding φ := by
  classical
  rcases isEmpty_or_nonempty V with hE | hne
  · exact ⟨fun v ↦ isEmptyElim v, fun x ↦ isEmptyElim x⟩
  · obtain ⟨v₀⟩ := hne
    have hzero := isConditionallyNegDef_distanceMatrix_iff_forall_zero_sum.mp hD
    let D : Matrix V V ℝ := G.distanceMatrix ℝ
    let K : Matrix V V ℝ := Matrix.of fun u v ↦ (D u v₀ + D v₀ v - D u v) / 2
    have hK_herm : K.IsHermitian := by
      ext u v
      simp only [K, D, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial,
        distanceMatrix_apply, G.dist_comm]; ring
    have hK_psd : K.PosSemidef := by
      refine .of_dotProduct_mulVec_nonneg hK_herm fun c ↦ ?_
      rw [star_trivial]
      let S : ℝ := ∑ v : V, c v
      let p : V → ℝ := Pi.single v₀ 1
      let c' : V → ℝ := c - S • p
      have hc'_sum : ∑ v : V, c' v = 0 := by
        simp [c', p, S, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hc'_nonpos : dotProduct c' (D *ᵥ c') ≤ 0 := hzero c' hc'_sum
      have hDp : D *ᵥ p = fun u ↦ D u v₀ := by ext u; simp [p]
      have hpDc : dotProduct p (D *ᵥ c) = ∑ v : V, D v₀ v * c v := by
        rw [dotProduct, show (∑ x : V, p x * (D *ᵥ c) x) =
          ∑ x : V, if x = v₀ then (D *ᵥ c) v₀ else 0 from Finset.sum_congr rfl fun x _ ↦ by
            by_cases hx : x = v₀ <;> simp [p, hx], Finset.sum_ite_eq' Finset.univ v₀]
        simp [Matrix.mulVec, dotProduct]
      have hcDp : dotProduct c (D *ᵥ p) = ∑ u : V, c u * D u v₀ := by simp [hDp, dotProduct]
      have hpDp : dotProduct p (D *ᵥ p) = 0 := by simp [p, hDp, D]
      have hrel : dotProduct c' (D *ᵥ c') = -2 * dotProduct c (K *ᵥ c) := by
        dsimp only [c']
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
          dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, hpDp, hcDp, hpDc]
        simp only [smul_eq_mul, mul_zero, sub_zero]
        have h1 : dotProduct c (D *ᵥ c) = ∑ u : V, ∑ v : V, c u * c v * D u v := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
        have h2 : S * ∑ u : V, c u * D u v₀ = ∑ u : V, ∑ v : V, c u * c v * D u v₀ := by
          dsimp only [S]; rw [Finset.sum_mul, Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
        have h3 : S * ∑ v : V, D v₀ v * c v = ∑ u : V, ∑ v : V, c u * c v * D v₀ v := by
          dsimp only [S]; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
        have h4 : -2 * dotProduct c (K *ᵥ c) =
            ∑ u : V, ∑ v : V, c u * c v * (D u v - D u v₀ - D v₀ v) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by simp only [K, Matrix.of_apply]; ring
        rw [h1, h2, h3, h4, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
      linarith
    let φ : V → EuclideanSpace ℝ V := fun u ↦
      WithLp.toLp 2 fun i : V ↦
        Real.sqrt (hK_herm.eigenvalues i) * (hK_herm.eigenvectorBasis i).ofLp u
    have hinner : ∀ u v : V, ⟪φ u, φ v⟫ = K u v := fun u v ↦ by
      rw [PiLp.inner_apply]
      have hspec := congrFun (congrFun hK_herm.spectral_theorem u) v
      rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hspec
      rw [hspec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
      dsimp only [φ, RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq]
      rw [RCLike.inner_apply, conj_trivial]
      have hsq := Real.mul_self_sqrt (hK_psd.eigenvalues_nonneg i)
      linear_combination ((hK_herm.eigenvectorBasis i).ofLp v *
        (hK_herm.eigenvectorBasis i).ofLp u) * hsq
    refine ⟨φ, fun u v ↦ ?_⟩
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hinner u u, hinner u v, hinner v v]
    simp only [K, D, Matrix.of_apply, distanceMatrix_apply, dist_self, Nat.cast_zero, sub_zero]
    rw [G.dist_comm (u := v₀) (v := u), G.dist_comm (u := v) (v := v₀)]; ring

/-- A finite simple graph `G` belongs to the QE class if and only if it admits a quadratic
embedding into the finite-dimensional Euclidean space `EuclideanSpace ℝ V`. -/
theorem isOfQEClass_iff_exists_euclideanSpace {V : Type u} [Fintype V] {G : SimpleGraph V} :
    G.IsOfQEClass ↔ ∃ φ : V → EuclideanSpace ℝ V, G.IsQuadraticEmbedding φ :=
  ⟨fun ⟨_, _, _, _, _, hφ⟩ ↦ exists_euclideanSpace_isQuadraticEmbedding_of_isConditionallyNegDef
    hφ.isConditionallyNegDef_distanceMatrix,
    fun ⟨φ, hφ⟩ ↦ ⟨EuclideanSpace ℝ V, inferInstance, inferInstance, inferInstance, φ, hφ⟩⟩

/-- **Schoenberg's theorem for finite graphs**: `G` belongs to the QE class if and only if its
all-pairs distance matrix `G.distanceMatrix ℝ` is conditionally negative definite. -/
theorem isOfQEClass_iff_isConditionallyNegDef_distanceMatrix {V : Type u} [Finite V]
    {G : SimpleGraph V} :
    G.IsOfQEClass ↔ TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨fun ⟨_, _, _, _, _, hφ⟩ ↦ hφ.isConditionallyNegDef_distanceMatrix,
    fun hD ↦ isOfQEClass_iff_exists_euclideanSpace.mpr
      (exists_euclideanSpace_isQuadraticEmbedding_of_isConditionallyNegDef hD)⟩

/-- On a nontrivial finite vertex type `V`, `G.distanceMatrix ℝ` is conditionally negative definite
if and only if `G.qec ≤ 0`. -/
theorem isConditionallyNegDef_distanceMatrix_iff_qec_le_zero {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} :
    TauCeti.IsConditionallyNegDef (G.distanceMatrix ℝ) ↔ G.qec ≤ 0 := by
  rw [isConditionallyNegDef_distanceMatrix_iff_forall_zero_sum, qec_le_iff]
  exact ⟨fun h f hf ↦ h f hf.2, fun h f hf ↦
    (G.dotProduct_distanceMatrix_le_qec_mul_sum_sq hf).trans
      (mul_nonpos_of_nonpos_of_nonneg (qec_le_iff.mpr h)
        (Finset.sum_nonneg fun v _ ↦ sq_nonneg _))⟩

/-- **Variational QE criterion**: on a nontrivial finite vertex type `V`, `G` belongs to the QE
class if and only if `G.qec ≤ 0`. -/
theorem isOfQEClass_iff_qec_le_zero {V : Type u} [Fintype V] [Nontrivial V] {G : SimpleGraph V} :
    G.IsOfQEClass ↔ G.qec ≤ 0 :=
  isOfQEClass_iff_isConditionallyNegDef_distanceMatrix.trans
    isConditionallyNegDef_distanceMatrix_iff_qec_le_zero

end SchoenbergEquivalence

/-! ### 4. Isomorphism Invariance, Isometric Monotonicity, and Edge Lower Bound -/

section InvarianceAndMonotonicity

private lemma Iso.image_qecSphere_subset {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    ((fun f : V → ℝ ↦ dotProduct f ((G.distanceMatrix ℝ) *ᵥ f)) '' qecSphere V) ⊆
      ((fun g : W → ℝ ↦ dotProduct g ((H.distanceMatrix ℝ) *ᵥ g)) '' qecSphere W) := by
  rintro _ ⟨f, hf, rfl⟩
  let g : W → ℝ := fun w ↦ f (e.symm w)
  refine ⟨g, ?_, ?_⟩
  · rw [mem_qecSphere_iff] at hf ⊢
    exact ⟨(Equiv.sum_comp e.symm.toEquiv fun v ↦ f v ^ 2).trans hf.1,
      (Equiv.sum_comp e.symm.toEquiv f).trans hf.2⟩
  · simp only [dotProduct, Matrix.mulVec, distanceMatrix_apply, g]
    refine (Finset.sum_congr rfl fun w₁ _ ↦ ?_).trans
      (Equiv.sum_comp e.symm.toEquiv fun v₁ ↦ f v₁ * ∑ v₂ : V, (G.dist v₁ v₂ : ℝ) * f v₂)
    congr 1
    refine (Finset.sum_congr rfl fun w₂ _ ↦ ?_).trans
      (Equiv.sum_comp e.symm.toEquiv fun v₂ ↦ (G.dist (e.symm w₁) v₂ : ℝ) * f v₂)
    simp [e.symm.dist_eq w₁ w₂]

/-- Isomorphic finite simple graphs have equal quadratic embedding constants. -/
theorem Iso.qec_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.qec = H.qec := by
  rw [qec_def, qec_def,
    Set.Subset.antisymm e.image_qecSphere_subset e.symm.image_qecSphere_subset]

/-- Graph isomorphisms between finite simple graphs preserve membership in the QE class. -/
theorem Iso.isOfQEClass_iff {V W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.IsOfQEClass ↔ H.IsOfQEClass := by
  rw [isOfQEClass_iff_isConditionallyNegDef_distanceMatrix,
    isOfQEClass_iff_isConditionallyNegDef_distanceMatrix]
  exact ⟨fun hG ↦ (hG.comp e.symm).congr fun w₁ w₂ ↦ by simp [e.symm.dist_eq w₁ w₂],
    fun hH ↦ (hH.comp e).congr fun v₁ v₂ ↦ by simp [e.dist_eq v₁ v₂]⟩

/-- **Isometric-embedding monotonicity**: if `e : U ↪ V` embeds a nontrivial finite graph `G`
isometrically into a finite graph `H` (`H.dist (e u) (e v) = G.dist u v` for all `u, v : U`), then
`G.qec ≤ H.qec`. -/
theorem qec_le_of_dist_eq {U V : Type*} [Fintype U] [Nontrivial U] [Fintype V]
    {G : SimpleGraph U} {H : SimpleGraph V} (e : U ↪ V)
    (hdist : ∀ u v : U, H.dist (e u) (e v) = G.dist u v) : G.qec ≤ H.qec := by
  classical
  have : Nontrivial V := e.injective.nontrivial
  refine qec_le_iff.mpr fun f hf ↦ ?_
  let g : V → ℝ := fun v ↦ ∑ u ∈ Finset.univ.filter (fun u : U ↦ e u = v), f u
  have hg_apply : ∀ u : U, g (e u) = f u := fun u ↦ by
    dsimp only [g]
    rw [show (Finset.univ.filter fun u' : U ↦ e u' = e u) = {u} by ext; simp [e.injective.eq_iff],
      Finset.sum_singleton]
  have hg_mem : g ∈ qecSphere V := by
    rw [mem_qecSphere_iff] at hf ⊢
    refine ⟨?_, ?_⟩
    · simp_rw [sq]
      rw [sum_fiberwise_mul e f g]
      exact (Finset.sum_congr rfl fun u _ ↦ by rw [hg_apply u]).trans
        (by simpa only [sq] using hf.1)
    · rw [show ∑ v : V, g v = ∑ v : V, g v * 1 by simp, sum_fiberwise_mul e f (fun _ ↦ 1)]
      simpa using hf.2
  have hquad : dotProduct f ((G.distanceMatrix ℝ) *ᵥ f) =
      dotProduct g ((H.distanceMatrix ℝ) *ᵥ g) := by
    rw [dotProduct, dotProduct, sum_fiberwise_mul e f ((H.distanceMatrix ℝ) *ᵥ g)]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    congr 1
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      show ∑ v : V, H.distanceMatrix ℝ (e u₁) v * g v = ∑ v : V, g v * H.distanceMatrix ℝ (e u₁) v
        from Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      sum_fiberwise_mul e f (fun v ↦ H.distanceMatrix ℝ (e u₁) v)]
    exact Finset.sum_congr rfl fun u₂ _ ↦ by
      rw [mul_comm (f u₂), distanceMatrix_apply, distanceMatrix_apply, hdist u₁ u₂]
  exact hquad ▸ H.le_qec_of_mem_qecSphere hg_mem

/-- Every connected finite simple graph on at least `2` vertices satisfies `-1 ≤ G.qec`. -/
theorem Connected.neg_one_le_qec {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : -1 ≤ G.qec := by
  classical
  obtain ⟨u, w, huw⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hG u w
  cases p with
  | nil => exact (huw rfl).elim
  | @cons _ v _ hadj _ =>
    have huv : u ≠ v := G.ne_of_adj hadj
    have hval := dotProduct_distanceMatrix_twoPointQecVec G huv
    rw [dist_eq_one_iff_adj.mpr hadj, Nat.cast_one] at hval
    exact hval ▸ G.le_qec_of_mem_qecSphere (twoPointQecVec_mem_qecSphere huv)

end InvarianceAndMonotonicity
end SimpleGraph

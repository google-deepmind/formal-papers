/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.GroverWalk
public import PaperLib.NumberTheory.Cyclotomic.CosineOrbits

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Trace

/-!
# Grover Walk Spectral Mapping Theorem and Cosine Eigenvalue Decompositions

Formalizes the Higuchi–Konno–Sato–Segawa Spectral Mapping Theorem for discrete-time Grover walks
on finite simple graphs `G : SimpleGraph V`, together with periodicity cosine decompositions:
1. `SimpleGraph.groverOrbitMultiset`: local lift mapping `t ∈ [-1, 1]` to `{1}` (`t = 1`),
   `{-1}` (`t = -1`), and `{exp (i arccos t), exp (-i arccos t)}` (`|t| < 1`).
2. Universal degree-positive SMT (`roots_charpoly_groverMatrix_of_degree_pos`): for
   `∀ v, 0 < G.degree v`,
   `Spec(U(G)) = Spec(T(G)).bind groverOrbitMultiset + [1]^{|E|+m_1-|V|} + [-1]^{|E|+m_{-1}-|V|}`.
3. Connected SMT (`Connected.roots_charpoly_groverMatrix`): under `G.Connected` and
   `2 ≤ Fintype.card V`, `m_1(T) = 1` and `m_{-1}(T) = dim ker(T(G) + I)`.
4. Periodicity cosine spectrum under `U(G) ^ (2l) = 1` (`0 < l`) and `K_2`/`K_3`/`K_1` witnesses.

## Main declarations

- `SimpleGraph.groverOrbitMultiset` (`_def`, `mem_`, `_one`, `_neg_one`, `_of_abs_lt_one`,
  `_cos_of_mem_Icc`, `card_groverOrbitMultiset_eq_one_iff`).
- `SimpleGraph.abs_le_one_of_mem_roots_charpoly_symNormAdjMatrix`,
  `SimpleGraph.card_roots_charpoly_groverMatrix`,
  `SimpleGraph.card_le_card_edgeFinset_add_count_one_of_degree_pos`,
  `SimpleGraph.card_le_card_edgeFinset_add_count_neg_one_of_degree_pos`,
  `SimpleGraph.roots_charpoly_groverMatrix_of_degree_pos`.
- `SimpleGraph.Connected.card_le_card_edgeFinset_add_one`,
  `SimpleGraph.Connected.card_le_card_edgeFinset_add_finrank_ker_add_id`,
  `SimpleGraph.Connected.roots_charpoly_groverMatrix`,
  `SimpleGraph.Connected.groverOrbitMultiset_subset_roots_charpoly_groverMatrix`,
  `SimpleGraph.Connected.exp_I_mul_arccos_mem_roots_charpoly_groverMatrix`,
  `SimpleGraph.Connected.exp_neg_I_mul_arccos_mem_roots_charpoly_groverMatrix`.
- `SimpleGraph.mem_roots_symNormAdjMatrix_eq_cyclotomicCos_of_pow_eq_one`,
  `SimpleGraph.cyclotomicCos_strictAntiOn_le`,
  `SimpleGraph.roots_charpoly_symNormAdjMatrix_eq_sum_cyclotomicCos`,
  `SimpleGraph.Connected.roots_charpoly_symNormAdjMatrix_eq_sum_cyclotomicCos_of_pow_eq_one`,
  `SimpleGraph.Connected.count_cyclotomicCos_zero_of_pow_eq_one`,
  `SimpleGraph.Connected.count_cyclotomicCos_half_of_pow_eq_one`,
  `SimpleGraph.Connected.isBipartite_iff_count_cyclotomicCos_half_eq_one`.
- `SimpleGraph.roots_charpoly_groverMatrix_top_fin_two`,
  `SimpleGraph.card_roots_charpoly_groverMatrix_top_fin_three`,
  `SimpleGraph.not_roots_charpoly_groverMatrix_bot_fin_one`.

## References

* Sho Kubota, Hiroto Sekido, Kiyoto Yoshino, *Regular graphs to induce even periodic Grover
  walks*, arXiv:2307.13227 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix Polynomial

namespace SimpleGraph

/-! ### 1. The Grover Spectral Orbit `SimpleGraph.groverOrbitMultiset` -/

section GroverOrbit

/-- Local Grover spectral lift of a normalized adjacency eigenvalue `t ∈ [-1, 1]`:
`({exp (i arccos t), exp (-i arccos t)} : Finset ℂ).val`, collapsing to `{1}` at `t = 1`, `{-1}`
at `t = -1`, and a `2`-element conjugate pair for `|t| < 1`. -/
noncomputable def groverOrbitMultiset (t : ℝ) : Multiset ℂ :=
  ({Complex.exp (Complex.I * Real.arccos t), Complex.exp (-Complex.I * Real.arccos t)} :
    Finset ℂ).val

/-- Definitional expansion of `SimpleGraph.groverOrbitMultiset`. -/
theorem groverOrbitMultiset_def (t : ℝ) :
    groverOrbitMultiset t =
      ({Complex.exp (Complex.I * Real.arccos t), Complex.exp (-Complex.I * Real.arccos t)} :
        Finset ℂ).val := rfl

/-- Membership characterization for `SimpleGraph.groverOrbitMultiset`. -/
@[simp, grind =]
theorem mem_groverOrbitMultiset_iff {t : ℝ} {μ : ℂ} :
    μ ∈ groverOrbitMultiset t ↔
      μ = Complex.exp (Complex.I * Real.arccos t) ∨
        μ = Complex.exp (-Complex.I * Real.arccos t) := by simp [groverOrbitMultiset_def]

/-- At `t = 1`, `groverOrbitMultiset 1 = {1}`. -/
@[simp, grind =]
theorem groverOrbitMultiset_one : groverOrbitMultiset 1 = {1} := by
  have h1 : ({(1 : ℂ), (1 : ℂ)} : Finset ℂ) = {1} := by ext z; simp
  simp [groverOrbitMultiset_def, h1]

/-- At `t = -1`, `groverOrbitMultiset (-1) = {-1}`. -/
@[simp, grind =]
theorem groverOrbitMultiset_neg_one : groverOrbitMultiset (-1) = {-1} := by
  have h1 : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    simpa [mul_comm] using Complex.exp_pi_mul_I
  have h2 : Complex.exp (-(Complex.I * ↑Real.pi)) = -1 := by
    rw [Complex.exp_neg, h1, inv_neg, inv_one]
  rw [groverOrbitMultiset_def, Real.arccos_neg_one, neg_mul, h1, h2]; simp

/-- For `|t| < 1`, the two conjugate exponentials `exp (±i arccos t)` are distinct. -/
theorem exp_I_mul_arccos_ne_neg {t : ℝ} (ht : |t| < 1) :
    Complex.exp (Complex.I * Real.arccos t) ≠ Complex.exp (-Complex.I * Real.arccos t) := by
  have ht' := abs_lt.mp ht
  have hpos : 0 < Real.sin (Real.arccos t) := by
    rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith)
  intro heq
  have him := congrArg Complex.im heq
  rw [show Complex.I * (Real.arccos t : ℂ) = (Real.arccos t : ℂ) * Complex.I by ring,
    show -Complex.I * (Real.arccos t : ℂ) = ((-Real.arccos t : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at him
  linarith

/-- For `|t| < 1`, `groverOrbitMultiset t` splits as
`{exp (i arccos t)} + {exp (-i arccos t)}`. -/
theorem groverOrbitMultiset_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    groverOrbitMultiset t =
      {Complex.exp (Complex.I * Real.arccos t)} +
        {Complex.exp (-Complex.I * Real.arccos t)} := by
  have hne := exp_I_mul_arccos_ne_neg ht
  rw [groverOrbitMultiset_def, Finset.insert_val_of_notMem (by simpa using hne),
    ← Multiset.singleton_add]
  rfl

/-- For `|t| < 1`, `groverOrbitMultiset t` has cardinality `2`. -/
theorem card_groverOrbitMultiset_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    (groverOrbitMultiset t).card = 2 := by rw [groverOrbitMultiset_of_abs_lt_one ht]; simp

/-- For `t ∈ [-1, 1]`, `(groverOrbitMultiset t).card = 1 ↔ t = 1 ∨ t = -1`. -/
theorem card_groverOrbitMultiset_eq_one_iff {t : ℝ} (ht : |t| ≤ 1) :
    (groverOrbitMultiset t).card = 1 ↔ t = 1 ∨ t = -1 := by
  rcases eq_or_lt_of_le ht with habs | hlt
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl <;> simp
  · rw [card_groverOrbitMultiset_of_abs_lt_one hlt]
    exact ⟨fun h ↦ by omega, by rintro (rfl | rfl) <;> norm_num at hlt⟩

/-- For `θ ∈ [0, π]`, `groverOrbitMultiset (Real.cos θ)` simplifies using `arccos (cos θ) = θ`. -/
theorem groverOrbitMultiset_cos_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    groverOrbitMultiset (Real.cos θ) =
      ({Complex.exp (Complex.I * θ), Complex.exp (-Complex.I * θ)} : Finset ℂ).val := by
  rw [groverOrbitMultiset_def, Real.arccos_cos h0 hπ]

/-- The positive-phase exponential `exp (i arccos t)` always lies in `groverOrbitMultiset t`. -/
theorem exp_I_mul_arccos_mem_groverOrbitMultiset (t : ℝ) :
    Complex.exp (Complex.I * Real.arccos t) ∈ groverOrbitMultiset t :=
  mem_groverOrbitMultiset_iff.mpr (Or.inl rfl)

/-- The negative-phase exponential `exp (-i arccos t)` always lies in `groverOrbitMultiset t`. -/
theorem exp_neg_I_mul_arccos_mem_groverOrbitMultiset (t : ℝ) :
    Complex.exp (-Complex.I * Real.arccos t) ∈ groverOrbitMultiset t :=
  mem_groverOrbitMultiset_iff.mpr (Or.inr rfl)

end GroverOrbit

/-! ### 2. Linear-Algebra Helpers for the Spectral Mapping Theorem -/

section SMTHelpers

private lemma norm_eq_one_of_inner_eq_one {E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v : E} (hv : inner 𝕜 v v = 1) : ‖v‖ = 1 := by
  have h : (‖v‖ : 𝕜) ^ 2 = ((1 : ℝ) : 𝕜) := by simpa [inner_self_eq_norm_sq_to_K] using hv
  norm_cast at h
  rcases sq_eq_one_iff.mp h with h1 | h1
  · exact h1
  · linarith [norm_nonneg v]

private lemma orthonormal_inner_self_one {ι E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v : ι → E} (hv : Orthonormal 𝕜 v) (i : ι) :
    inner 𝕜 (v i) (v i) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hv.norm_eq_one i, RCLike.ofReal_one, one_pow]

private lemma orthonormal_sum_elim {ι₁ ι₂ E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {v₁ : ι₁ → E} {v₂ : ι₂ → E}
    (h₁ : Orthonormal 𝕜 v₁) (h₂ : Orthonormal 𝕜 v₂)
    (h12 : ∀ i j, inner 𝕜 (v₁ i) (v₂ j) = 0) : Orthonormal 𝕜 (Sum.elim v₁ v₂) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · cases i with
    | inl i => exact h₁.norm_eq_one i
    | inr i => exact h₂.norm_eq_one i
  · cases i with
    | inl i => cases j with
      | inl j => exact h₁.inner_eq_zero (fun h ↦ hij (congrArg Sum.inl h))
      | inr j => exact h12 i j
    | inr i => cases j with
      | inl j =>
        simp only [Sum.elim_inr, Sum.elim_inl]; rw [← inner_conj_symm, h12 j i, map_zero]
      | inr j => exact h₂.inner_eq_zero (fun h ↦ hij (congrArg Sum.inr h))

private lemma val_univ_sum (α β : Type*) [Fintype α] [Fintype β] :
    (Finset.univ : Finset (α ⊕ β)).val =
      (Finset.univ : Finset α).val.map Sum.inl + (Finset.univ : Finset β).val.map Sum.inr := by
  classical
  refine Multiset.ext.mpr fun x ↦ ?_
  cases x with
  | inl a =>
    have h0 : Multiset.count (Sum.inl a) (Multiset.map Sum.inr (Finset.univ : Finset β).val) = 0 :=
      Multiset.count_eq_zero.mpr (by simp)
    rw [Multiset.count_add, Multiset.count_map_eq_count' _ _ Sum.inl_injective, h0, add_zero,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _),
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)]
  | inr b =>
    have h0 : Multiset.count (Sum.inr b) (Multiset.map Sum.inl (Finset.univ : Finset α).val) = 0 :=
      Multiset.count_eq_zero.mpr (by simp)
    rw [Multiset.count_add, h0, zero_add, Multiset.count_map_eq_count' _ _ Sum.inr_injective,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _),
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)]

private lemma inner_mulVec_toEuclideanLin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (M : Matrix β α ℝ) (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) :
    inner ℝ (Matrix.toEuclideanLin M x) y = dotProduct x.ofLp (Mᵀ *ᵥ y.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    Matrix.toLpLin_apply, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]

private noncomputable def ofRealVec {α : Type*} (x : EuclideanSpace ℝ α) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun i ↦ (x i : ℂ)

private lemma ofRealVec_apply {α : Type*} (x : EuclideanSpace ℝ α) (i : α) :
    ofRealVec x i = (x i : ℂ) := rfl

private lemma ofRealVec_add {α : Type*} (x y : EuclideanSpace ℝ α) :
    ofRealVec (x + y) = ofRealVec x + ofRealVec y := by ext i; simp [ofRealVec]

private lemma ofRealVec_sub {α : Type*} (x y : EuclideanSpace ℝ α) :
    ofRealVec (x - y) = ofRealVec x - ofRealVec y := by ext i; simp [ofRealVec]

private lemma ofRealVec_smul {α : Type*} (c : ℝ) (x : EuclideanSpace ℝ α) :
    ofRealVec (c • x) = (c : ℂ) • ofRealVec x := by ext i; simp [ofRealVec]

private lemma inner_ofRealVec {α : Type*} [Fintype α] (x y : EuclideanSpace ℝ α) :
    inner ℂ (ofRealVec x) (ofRealVec y) = (inner ℝ x y : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, ofRealVec_apply,
    Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma orthonormal_ofRealVec_comp {α ι : Type*} [Fintype α] {w : ι → EuclideanSpace ℝ α}
    (hw : Orthonormal ℝ w) : Orthonormal ℂ (fun i ↦ ofRealVec (w i)) :=
  ⟨fun i ↦ norm_eq_one_of_inner_eq_one (𝕜 := ℂ)
    (by rw [inner_ofRealVec, orthonormal_inner_self_one hw i, Complex.ofReal_one]),
   fun i j hij ↦ by dsimp only; rw [inner_ofRealVec, hw.inner_eq_zero hij, Complex.ofReal_zero]⟩

private lemma toEuclideanLin_map_ofReal_ofRealVec {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (x : EuclideanSpace ℝ α) :
    Matrix.toEuclideanLin (M.map Complex.ofRealHom) (ofRealVec x) =
      ofRealVec (Matrix.toEuclideanLin M x) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ofRealVec_apply]

private lemma trace_eq_sum_inner_of_orthonormal {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ι → E} (hv : Orthonormal ℝ v) (hcard : Fintype.card ι = Module.finrank ℝ E)
    (T : E →ₗ[ℝ] E) : LinearMap.trace ℝ E T = ∑ i : ι, inner ℝ (v i) (T (v i)) := by
  classical
  let B : Module.Basis ι ℝ E := basisOfOrthonormalOfCardEqFinrank hv hcard
  have hB : ⇑B = v := coe_basisOfOrthonormalOfCardEqFinrank hv hcard
  rw [LinearMap.trace_eq_matrix_trace ℝ B T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  conv_rhs => rw [← hB, ← B.sum_repr (T (B i)), inner_sum]
  rw [Finset.sum_eq_single i]
  · simp only [inner_smul_right, hB, orthonormal_inner_self_one hv i, mul_one]
  · intro j _ hji; simp only [inner_smul_right, hB, hv.inner_eq_zero hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma toMatrix_diagonal_of_eigenvectors {ι E 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] (B : Module.Basis ι 𝕜 E)
    (T : E →ₗ[𝕜] E) (μ : ι → 𝕜) (heig : ∀ i : ι, T (B i) = μ i • B i) :
    LinearMap.toMatrix B B T = Matrix.diagonal μ := by
  ext i j
  rw [LinearMap.toMatrix_apply, heig j, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma multiset_map_sign_eq_replicate {α : Type*} [Fintype α] (ε : α → ℝ)
    (hε : ∀ k : α, ε k = 1 ∨ ε k = -1) :
    Multiset.map (fun k : α ↦ -(ε k : ℂ)) Finset.univ.val =
      Multiset.replicate (Finset.univ.filter fun k : α ↦ ε k = -1).card (1 : ℂ) +
        Multiset.replicate (Finset.univ.filter fun k : α ↦ ε k = 1).card (-1 : ℂ) := by
  classical
  have hne : (1 : ℂ) ≠ (-1 : ℂ) := by norm_num
  refine Multiset.ext.mpr fun z ↦ ?_
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  by_cases hz1 : (1 : ℂ) = z
  · subst hz1
    simp only [↓reduceIte, hne.symm, add_zero]
    exact congrArg Multiset.card <| Multiset.filter_congr fun k _ ↦ by
      rcases hε k with hk | hk <;> simp [hk]; norm_num
  · by_cases hzn1 : (-1 : ℂ) = z
    · subst hzn1
      simp only [hz1, ↓reduceIte, zero_add]
      exact congrArg Multiset.card <| Multiset.filter_congr fun k _ ↦ by
        rcases hε k with hk | hk <;> simp [hk]; norm_num
    · simp only [hz1, hzn1, ↓reduceIte, add_zero, Multiset.card_eq_zero]
      rw [Multiset.filter_eq_nil]
      intro k _ hz_eq
      rcases hε k with hk | hk
      · exact hzn1 (by simpa [hk] using hz_eq.symm)
      · exact hz1 (by simpa [hk] using hz_eq.symm)

private lemma matrix_eq_of_dotProduct_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V → ℝ) :
    (∀ v : V, dotProduct (⇑(G.isHermitian_symNormAdjMatrix.eigenvectorBasis v)) w = 0) →
      w = 0 := by
  intro hw
  let b := G.isHermitian_symNormAdjMatrix.eigenvectorBasis
  let y : EuclideanSpace ℝ V := WithLp.toLp 2 w
  have hrepr : b.repr y = 0 := by
    ext v
    have hinner : inner ℝ (b v) y = dotProduct (⇑(b v)) w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [b.repr_apply_apply, hinner, PiLp.zero_apply]; exact hw v
  exact funext fun v ↦
    congrArg (fun z : EuclideanSpace ℝ V ↦ z v) (b.repr.map_eq_zero_iff.mp hrepr)

private lemma inv_sqrt_two_mul_self :
    (starRingEnd ℂ) (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, hs2]

private lemma complex_pair_unit {α : Type*} [Fintype α] {x y : EuclideanSpace ℝ α}
    (hx : inner ℝ x x = 1) (hy : inner ℝ y y = 1) (hxy : inner ℝ x y = 0)
    (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    inner ℂ (c • (ofRealVec x + ((sg : ℂ) * Complex.I) • ofRealVec y))
      (c • (ofRealVec x + ((sg : ℂ) * Complex.I) • ofRealVec y)) = 1 := by
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
  intro c
  rw [inner_smul_left, inner_smul_right, ← mul_assoc,
    show starRingEnd ℂ c * c = (2⁻¹ : ℂ) from inv_sqrt_two_mul_self,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_ofRealVec, inner_ofRealVec, inner_ofRealVec,
    inner_ofRealVec, hx, hy, hxy, hyx]
  rcases hsg with rfl | rfl <;> simp <;> norm_num

private lemma complex_pair_orth {α : Type*} [Fintype α] {x₁ y₁ x₂ y₂ : EuclideanSpace ℝ α}
    (hx12 : inner ℝ x₁ x₂ = 0) (hy12 : inner ℝ y₁ y₂ = 0)
    (hxy12 : inner ℝ x₁ y₂ = 0) (hyx12 : inner ℝ y₁ x₂ = 0) (s₁ s₂ : ℂ) :
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    inner ℂ (c • (ofRealVec x₁ + s₁ • ofRealVec y₁))
      (c • (ofRealVec x₂ + s₂ • ofRealVec y₂)) = 0 := by
  intro c
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_ofRealVec,
    inner_ofRealVec, inner_ofRealVec, inner_ofRealVec, hx12, hy12, hxy12, hyx12]
  simp

private lemma complex_pair_pm_orth {α : Type*} [Fintype α] {x y : EuclideanSpace ℝ α}
    (hx : inner ℝ x x = 1) (hy : inner ℝ y y = 1) (hxy : inner ℝ x y = 0) :
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    inner ℂ (c • (ofRealVec x + (((1 : ℝ) : ℂ) * Complex.I) • ofRealVec y))
      (c • (ofRealVec x + (((-1 : ℝ) : ℂ) * Complex.I) • ofRealVec y)) = 0 := by
  have hyx : inner ℝ y x = 0 := by rw [real_inner_comm, hxy]
  intro c
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_ofRealVec,
    inner_ofRealVec, inner_ofRealVec, inner_ofRealVec, hx, hy, hxy, hyx]
  simp

private lemma inner_ofRealVec_complex_pair_zero {α : Type*} [Fintype α]
    {a x y : EuclideanSpace ℝ α} (hax : inner ℝ a x = 0) (hay : inner ℝ a y = 0) (c s : ℂ) :
    inner ℂ (ofRealVec a) (c • (ofRealVec x + s • ofRealVec y)) = 0 := by
  rw [inner_smul_right, inner_add_right, inner_smul_right, inner_ofRealVec, inner_ofRealVec,
    hax, hay]
  simp

end SMTHelpers

/-! ### 3. The Grover Spectral Mapping Theorem -/

section SpectralMapping

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every root of `G.symNormAdjMatrix.charpoly` lies in `[-1, 1]`. -/
theorem abs_le_one_of_mem_roots_charpoly_symNormAdjMatrix {t : ℝ}
    (ht : t ∈ G.symNormAdjMatrix.charpoly.roots) : |t| ≤ 1 := by
  rw [G.isHermitian_symNormAdjMatrix.roots_charpoly_eq_eigenvalues] at ht
  rcases Multiset.mem_map.mp ht with ⟨v, _, rfl⟩
  exact G.abs_eigenvalues₀_symNormAdjMatrix_le_one
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm v)

/-- Every eigenvalue multiset of `G.groverMatrix` has cardinality `2 * |E(G)|`. -/
theorem card_roots_charpoly_groverMatrix :
    G.groverMatrix.charpoly.roots.card = 2 * G.edgeFinset.card := by
  have hspl : G.groverMatrix.charpoly.Splits := IsAlgClosed.splits _
  rw [Polynomial.splits_iff_card_roots.mp hspl, Matrix.charpoly_natDegree_eq_dim,
    G.dart_card_eq_twice_card_edges]

end

private lemma partition_abs_le_one {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ)
    (hd : ∀ a, |d a| ≤ 1) :
    let s₁ := Finset.univ.filter fun u : α ↦ d u = 1
    let s₂ := Finset.univ.filter fun u : α ↦ d u = -1
    let s₃ := Finset.univ.filter fun u : α ↦ |d u| < 1
    Disjoint s₁ s₂ ∧ Disjoint (s₁ ∪ s₂) s₃ ∧ s₁ ∪ s₂ ∪ s₃ = Finset.univ ∧
      Fintype.card α = s₁.card + s₂.card + s₃.card := by
  classical
  intro s₁ s₂ s₃
  have hd12 : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
  have hd123 : Disjoint (s₁ ∪ s₂) s₃ := Finset.disjoint_left.mpr fun u h1 h2 ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
    rw [Finset.mem_filter] at h2
    rcases h1 with ⟨_, h⟩ | ⟨_, h⟩ <;>
      [linarith [(abs_lt.mp h2.2).2]; linarith [(abs_lt.mp h2.2).1]]
  have hu : s₁ ∪ s₂ ∪ s₃ = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      s₁, s₂, s₃]
    rcases eq_or_lt_of_le (hd u) with h | h
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
    · exact Or.inr h
  refine ⟨hd12, hd123, hu, ?_⟩
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd123, hu,
    Finset.card_univ]

private lemma sum_filter_eq_const {γ : Type*} [Fintype γ] (g : γ → ℝ) (c : ℝ) :
    ∑ u ∈ Finset.univ.filter (fun x : γ ↦ g x = c), g u =
      ((Finset.univ.filter fun x : γ ↦ g x = c).card : ℝ) * c := by
  classical
  rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2, Finset.sum_const, nsmul_eq_mul]

private lemma partition_card_and_balance {α β : Type*} [Fintype α] [Fintype β]
    (d : α → ℝ) (hd : ∀ a, |d a| ≤ 1) (ε : β → ℝ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (htr : (∑ a : α, d a) + (∑ a ∈ Finset.univ.filter (fun u : α ↦ |d u| < 1), -d a) +
      ∑ k : β, ε k = 0)
    (hedg : ℕ) (hdim : 2 * hedg = Fintype.card α +
      (Finset.univ.filter fun u : α ↦ |d u| < 1).card + Fintype.card β) :
    let m₁ := (Finset.univ.filter fun u : α ↦ d u = 1).card
    let mNeg1 := (Finset.univ.filter fun u : α ↦ d u = -1).card
    let p := (Finset.univ.filter fun k : β ↦ ε k = 1).card
    let q := (Finset.univ.filter fun k : β ↦ ε k = -1).card
    p = hedg + mNeg1 - Fintype.card α ∧ q = hedg + m₁ - Fintype.card α ∧
      Fintype.card α ≤ hedg + m₁ ∧ Fintype.card α ≤ hedg + mNeg1 := by
  classical
  intro m₁ mNeg1 p q
  obtain ⟨hd12, hd123, hu, hcard_α⟩ := partition_abs_le_one d hd
  let s₁ := Finset.univ.filter fun u : α ↦ d u = 1
  let s₂ := Finset.univ.filter fun u : α ↦ d u = -1
  let s₃ := Finset.univ.filter fun u : α ↦ |d u| < 1
  have hsum_α : (∑ a : α, d a) = (m₁ : ℝ) - (mNeg1 : ℝ) + ∑ a ∈ s₃, d a := by
    conv_lhs => rw [← hu]
    rw [Finset.sum_union hd123, Finset.sum_union hd12, sum_filter_eq_const d 1,
      sum_filter_eq_const d (-1)]; ring
  have hdisj_β : Disjoint (Finset.univ.filter fun k : β ↦ ε k = 1)
      (Finset.univ.filter fun k : β ↦ ε k = -1) := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    rw [Finset.mem_filter] at hk1 hk2; linarith [hk1.2, hk2.2]
  have hu_β : (Finset.univ.filter fun k : β ↦ ε k = 1) ∪
      (Finset.univ.filter fun k : β ↦ ε k = -1) = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hε k
  have hpq : p + q = Fintype.card β := by
    rw [← Finset.card_union_of_disjoint hdisj_β, hu_β, Finset.card_univ]
  have hsum_β : ∑ k : β, ε k = (p : ℝ) - (q : ℝ) := by
    conv_lhs => rw [← hu_β]
    rw [Finset.sum_union hdisj_β, sum_filter_eq_const ε 1, sum_filter_eq_const ε (-1)]; ring
  have hbal : ((m₁ : ℝ) - (mNeg1 : ℝ)) + ((p : ℝ) - (q : ℝ)) = 0 := by
    rw [hsum_α, hsum_β, Finset.sum_neg_distrib] at htr; linarith
  have hbal_int : (m₁ : ℤ) - mNeg1 + (p : ℤ) - q = 0 :=
    Int.cast_injective (α := ℝ) (by push_cast; linarith)
  refine ⟨by omega, by omega, by omega, by omega⟩

private noncomputable def groverWalkEigVal {V : Type*} (d : V → ℝ) :
    {v : V // d v = 1} ⊕ {v : V // d v = -1} ⊕ ({v : V // |d v| < 1} ⊕ {v : V // |d v| < 1}) →
      ℂ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ -1)
    (Sum.elim (fun v ↦ Complex.exp (Complex.I * Real.arccos (d v.val)))
      (fun v ↦ Complex.exp (-Complex.I * Real.arccos (d v.val)))))

private lemma bind_groverOrbitMultiset_eq {V : Type*} [Fintype V] (d : V → ℝ)
    (hd : ∀ v, |d v| ≤ 1) :
    Multiset.map (groverWalkEigVal d) Finset.univ.val =
      (Multiset.map d Finset.univ.val).bind groverOrbitMultiset := by
  let V₁ := {v : V // d v = 1}
  let VNeg1 := {v : V // d v = -1}
  let V₀ := {v : V // |d v| < 1}
  let eV : V₁ ⊕ VNeg1 ⊕ V₀ ≃ V := by
    classical
    exact
      { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
        invFun := fun v ↦
          if h1 : d v = 1 then .inl ⟨v, h1⟩
          else if h2 : d v = -1 then .inr (.inl ⟨v, h2⟩)
          else .inr (.inr ⟨v, lt_of_le_of_ne (hd v) fun habs ↦ by
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h | h <;> contradiction⟩)
        left_inv := fun x ↦ by
          rcases x with v | (v | v)
          · simp [v.property]
          · simp [v.property]; norm_num
          · have h1 : d v.val ≠ 1 := fun h ↦ by linarith [(abs_lt.mp v.property).2]
            have h2 : d v.val ≠ -1 := fun h ↦ by linarith [(abs_lt.mp v.property).1]
            simp [h1, h2]
        right_inv := fun v ↦ by dsimp only; split_ifs <;> rfl }
  have heq_finset : (Finset.univ : Finset V) =
      (Finset.univ : Finset (V₁ ⊕ VNeg1 ⊕ V₀)).map eV.toEmbedding := by
    ext v; simp only [Finset.mem_univ, Finset.mem_map, Equiv.coe_toEmbedding, true_and, true_iff]
    exact ⟨eV.symm v, eV.apply_symm_apply v⟩
  have heq : (Finset.univ : Finset V).val =
      (Finset.univ : Finset (V₁ ⊕ VNeg1 ⊕ V₀)).val.map eV := congrArg Finset.val heq_finset
  have hV_roots : Multiset.map d (Finset.univ : Finset V).val =
      (Finset.univ : Finset V₁).val.map (fun v : V₁ ↦ d v.val) +
      (Finset.univ : Finset VNeg1).val.map (fun v : VNeg1 ↦ d v.val) +
      (Finset.univ : Finset V₀).val.map (fun v : V₀ ↦ d v.val) := by
    rw [heq, val_univ_sum, val_univ_sum]
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, eV, Equiv.coe_fn_mk,
      Sum.elim_inl, Sum.elim_inr]
    rw [← add_assoc]
  rw [hV_roots, Multiset.add_bind, Multiset.add_bind, Multiset.bind_map, Multiset.bind_map,
    Multiset.bind_map]
  have hb₁ : (Finset.univ : Finset V₁).val.bind (fun v : V₁ ↦ groverOrbitMultiset (d v.val)) =
      (Finset.univ : Finset V₁).val.map (fun _ ↦ (1 : ℂ)) := by
    have hfn : (fun v : V₁ ↦ groverOrbitMultiset (d v.val)) = fun _ ↦ {1} := by
      ext1 v; simp [v.property, groverOrbitMultiset_one]
    rw [hfn]; simp [Multiset.bind_singleton]
  have hbNeg1 :
      (Finset.univ : Finset VNeg1).val.bind (fun v : VNeg1 ↦ groverOrbitMultiset (d v.val)) =
        (Finset.univ : Finset VNeg1).val.map (fun _ ↦ (-1 : ℂ)) := by
    have hfn : (fun v : VNeg1 ↦ groverOrbitMultiset (d v.val)) = fun _ ↦ {-1} := by
      ext1 v; simp [v.property, groverOrbitMultiset_neg_one]
    rw [hfn]; simp [Multiset.bind_singleton]
  have hb₀ : (Finset.univ : Finset V₀).val.bind (fun v : V₀ ↦ groverOrbitMultiset (d v.val)) =
      (Finset.univ : Finset V₀).val.map
          (fun v : V₀ ↦ Complex.exp (Complex.I * Real.arccos (d v.val))) +
        (Finset.univ : Finset V₀).val.map
          (fun v : V₀ ↦ Complex.exp (-Complex.I * Real.arccos (d v.val))) := by
    induction (Finset.univ : Finset V₀).val using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.cons_bind, groverOrbitMultiset_of_abs_lt_one a.property, ih, Multiset.map_cons,
        Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add]
      ac_rfl
  rw [hb₁, hbNeg1, hb₀]
  simp only [groverWalkEigVal, val_univ_sum, Multiset.map_add, Multiset.map_map,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rfl

private lemma dartReversal_toEuclideanLin_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : EuclideanSpace ℝ G.Dart) :
    Matrix.toEuclideanLin G.dartReversal (Matrix.toEuclideanLin G.dartReversal x) = x := by
  ext a
  rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  change ((G.dartReversal *ᵥ (G.dartReversal *ᵥ x.ofLp)) a) = x a
  rw [Matrix.mulVec_mulVec, G.dartReversal_mul_dartReversal, Matrix.one_mulVec]

private lemma inner_dartIncidence {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (x y : EuclideanSpace ℝ V) :
    inner ℝ (Matrix.toEuclideanLin G.dartIncidence x) (Matrix.toEuclideanLin G.dartIncidence y) =
      inner ℝ x y := by
  rw [inner_mulVec_toEuclideanLin, Matrix.toLpLin_apply]
  change dotProduct x.ofLp (G.dartIncidenceᵀ *ᵥ (G.dartIncidence *ᵥ y.ofLp)) = _
  rw [Matrix.mulVec_mulVec, G.dartIncidence_transpose_mul_dartIncidence_of_degree_pos hdeg,
    Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_dartIncidence_dartReversal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : EuclideanSpace ℝ V) :
    inner ℝ (Matrix.toEuclideanLin G.dartIncidence x)
        (Matrix.toEuclideanLin G.dartReversal (Matrix.toEuclideanLin G.dartIncidence y)) =
      inner ℝ x (Matrix.toEuclideanLin G.symNormAdjMatrix y) := by
  rw [inner_mulVec_toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLpLin_apply]
  change dotProduct x.ofLp
      (G.dartIncidenceᵀ *ᵥ (G.dartReversal *ᵥ (G.dartIncidence *ᵥ y.ofLp))) =
    inner ℝ x (WithLp.toLp 2 (G.symNormAdjMatrix *ᵥ y.ofLp))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    G.dartIncidence_transpose_mul_dartReversal_mul_dartIncidence,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma groverReal_toEuclideanLin_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : EuclideanSpace ℝ G.Dart) :
    Matrix.toEuclideanLin G.groverRealMatrix z =
      2 • Matrix.toEuclideanLin G.dartIncidence
          (WithLp.toLp 2 (G.dartIncidenceᵀ *ᵥ (Matrix.toEuclideanLin G.dartReversal z).ofLp)) -
        Matrix.toEuclideanLin G.dartReversal z := by
  ext a
  rw [Matrix.toLpLin_apply, G.groverRealMatrix_def, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]
  simp [Matrix.toLpLin_apply]

private structure GroverKSpan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  d : V → ℝ
  hd_eq : d = G.isHermitian_symNormAdjMatrix.eigenvalues
  hd_le : ∀ v, |d v| ≤ 1
  f : V → EuclideanSpace ℝ G.Dart
  e : {v : V // |d v| < 1} → EuclideanSpace ℝ G.Dart
  s : {v : V // |d v| < 1} → ℝ
  hs_pos : ∀ v, 0 < s v
  hs_eq : ∀ v, s v = Real.sqrt (1 - d v.val ^ 2)
  hf_ortho : Orthonormal ℝ f
  he_ortho : Orthonormal ℝ e
  hfe : ∀ u v, inner ℝ (f u) (e v) = 0
  hS_f_abs_one : ∀ u, |d u| = 1 → Matrix.toEuclideanLin G.dartReversal (f u) = d u • f u
  hS_f_lt : ∀ u₀ : {v : V // |d v| < 1},
    Matrix.toEuclideanLin G.dartReversal (f u₀.val) = d u₀.val • f u₀.val + s u₀ • e u₀
  hS_e : ∀ v : {v : V // |d v| < 1},
    Matrix.toEuclideanLin G.dartReversal (e v) = s v • f v.val - d v.val • e v
  hU_one : ∀ v : {v : V // d v = 1},
    Matrix.toEuclideanLin G.groverRealMatrix (f v.val) = f v.val
  hU_neg_one : ∀ v : {v : V // d v = -1},
    Matrix.toEuclideanLin G.groverRealMatrix (f v.val) = -f v.val
  hU_f : ∀ v : {v : V // |d v| < 1},
    Matrix.toEuclideanLin G.groverRealMatrix (f v.val) = d v.val • f v.val - s v • e v
  hU_e : ∀ v : {v : V // |d v| < 1},
    Matrix.toEuclideanLin G.groverRealMatrix (e v) = s v • f v.val + d v.val • e v
  hinner_Sf : ∀ v : V, inner ℝ (f v) (Matrix.toEuclideanLin G.dartReversal (f v)) = d v
  hinner_Se : ∀ v : {v : V // |d v| < 1},
    inner ℝ (e v) (Matrix.toEuclideanLin G.dartReversal (e v)) = -d v.val
  hDT_zero_of_perp : ∀ {w : EuclideanSpace ℝ G.Dart},
    (∀ v : V, inner ℝ (f v) w = 0) → G.dartIncidenceᵀ *ᵥ w.ofLp = 0

private noncomputable def buildGroverKSpan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    GroverKSpan G := by
  classical
  let Eℝ := EuclideanSpace ℝ G.Dart
  let hT := G.isHermitian_symNormAdjMatrix
  let d : V → ℝ := hT.eigenvalues
  let b := hT.eigenvectorBasis
  let Dlin : EuclideanSpace ℝ V →ₗ[ℝ] Eℝ := Matrix.toEuclideanLin G.dartIncidence
  let Slin : Eℝ →ₗ[ℝ] Eℝ := Matrix.toEuclideanLin G.dartReversal
  let Tlin := Matrix.toEuclideanLin G.symNormAdjMatrix
  let Uℝlin : Eℝ →ₗ[ℝ] Eℝ := Matrix.toEuclideanLin G.groverRealMatrix
  have hS_symm : Slin.IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := G.dartReversal)).mpr G.isHermitian_dartReversal
  have hS_sq (x : Eℝ) : Slin (Slin x) = x := dartReversal_toEuclideanLin_sq G x
  have hinner_D (x y : EuclideanSpace ℝ V) : inner ℝ (Dlin x) (Dlin y) = inner ℝ x y :=
    inner_dartIncidence G hdeg x y
  have hinner_DSD (x y : EuclideanSpace ℝ V) :
      inner ℝ (Dlin x) (Slin (Dlin y)) = inner ℝ x (Tlin y) :=
    inner_dartIncidence_dartReversal G x y
  have hTb (v : V) : Tlin (b v) = d v • b v := by
    ext u; simpa [Tlin, Matrix.toLpLin_apply, d, b] using
      congrFun (hT.mulVec_eigenvectorBasis v) u
  have hd_le (v : V) : |d v| ≤ 1 := G.abs_eigenvalues₀_symNormAdjMatrix_le_one _
  let f : V → Eℝ := fun v ↦ Dlin (b v)
  let g : V → Eℝ := fun v ↦ Slin (f v) - d v • f v
  have hf_ortho : Orthonormal ℝ f :=
    ⟨fun v ↦ norm_eq_one_of_inner_eq_one (𝕜 := ℝ)
      (by dsimp only [f]; rw [hinner_D]; exact orthonormal_inner_self_one b.orthonormal v),
     fun u v huv ↦ by dsimp only [f]; rw [hinner_D]; exact b.orthonormal.inner_eq_zero huv⟩
  have hfg (u v : V) : inner ℝ (f u) (g v) = 0 := by
    dsimp only [g]
    rw [inner_sub_right, inner_smul_right, hinner_DSD, hTb, inner_smul_right,
      ← hinner_D, ← sub_mul, mul_comm, sub_self, mul_zero]
  have hgg (u v : V) : inner ℝ (g u) (g v) = (1 - d u * d v) * inner ℝ (f u) (f v) := by
    have hSfg : inner ℝ (Slin (f u)) (Slin (f v)) = inner ℝ (f u) (f v) := by
      rw [hS_symm (f u) (Slin (f v)), hS_sq]
    have h1 : inner ℝ (Slin (f u)) (Slin (f v)) =
        d u * d v * inner ℝ (f u) (f v) + inner ℝ (g u) (g v) := by
      have hfu : Slin (f u) = d u • f u + g u := by simp [g]
      have hfv : Slin (f v) = d v • f v + g v := by simp [g]
      rw [hfu, hfv, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, hfg u v,
        real_inner_comm (f v) (g u), hfg v u]
      simp only [conj_trivial, mul_zero, add_zero, zero_add]; ring
    linarith
  let V₀ := {v : V // |d v| < 1}
  let s (v : V₀) : ℝ := Real.sqrt (1 - d v.val ^ 2)
  have hs_pos (v : V₀) : 0 < s v := Real.sqrt_pos.mpr (by have := abs_lt.mp v.property; nlinarith)
  let e : V₀ → Eℝ := fun v ↦ (s v)⁻¹ • g v.val
  have he_ortho : Orthonormal ℝ e := by
    refine ⟨fun u ↦ norm_eq_one_of_inner_eq_one (𝕜 := ℝ) ?_, fun u v huv ↦ ?_⟩
    · dsimp only [e]
      rw [inner_smul_left, inner_smul_right, hgg u.val u.val, orthonormal_inner_self_one hf_ortho
          u.val]
      have hsq : 1 - d u.val * d u.val = (s u) ^ 2 := by
        rw [← sq, Real.sq_sqrt (le_of_lt (by have := abs_lt.mp u.property; nlinarith))]
      simp only [conj_trivial, mul_one, hsq]; field_simp [(hs_pos u).ne']
    · dsimp only [e]
      rw [inner_smul_left, inner_smul_right, hgg u.val v.val,
        hf_ortho.inner_eq_zero (fun h ↦ huv (Subtype.ext h))]; simp
  have hfe (u : V) (v : V₀) : inner ℝ (f u) (e v) = 0 := by
    dsimp only [e]; rw [inner_smul_right, hfg, mul_zero]
  have hSe (v : V₀) : Slin (e v) = s v • f v.val - d v.val • e v := by
    have he_def : s v • e v = Slin (f v.val) - d v.val • f v.val := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ (hs_pos v).ne', one_smul]
    have hSse : s v • Slin (e v) = f v.val - d v.val • Slin (f v.val) := by
      rw [← LinearMap.map_smul, he_def, map_sub, LinearMap.map_smul, hS_sq]
    have hSfv : Slin (f v.val) = d v.val • f v.val + s v • e v := by rw [he_def]; abel
    rw [hSfv] at hSse
    have hss : s v * s v = 1 - d v.val ^ 2 := Real.mul_self_sqrt
      (le_of_lt (by have := abs_lt.mp v.property; nlinarith))
    have hscaled : s v • Slin (e v) = s v • (s v • f v.val - d v.val • e v) := by
      calc s v • Slin (e v) = f v.val - d v.val • (d v.val • f v.val + s v • e v) := hSse
        _ = (1 - d v.val ^ 2) • f v.val - (d v.val * s v) • e v := by module
        _ = (s v * s v) • f v.val - (s v * d v.val) • e v := by rw [hss, mul_comm (d v.val)]
        _ = s v • (s v • f v.val - d v.val • e v) := by module
    exact smul_right_injective Eℝ (hs_pos v).ne' hscaled
  have hDT_zero {w : Eℝ} (hw : ∀ v : V, inner ℝ (f v) w = 0) :
      G.dartIncidenceᵀ *ᵥ w.ofLp = 0 := by
    refine matrix_eq_of_dotProduct_eigenvectorBasis (G := G) _ fun v ↦ ?_
    change dotProduct (⇑(b v)) (G.dartIncidenceᵀ *ᵥ w.ofLp) = 0
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h1 : dotProduct (G.dartIncidence *ᵥ ⇑(b v)) w.ofLp = inner ℝ (f v) w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
    rw [h1, hw v]
  have hDTD := G.dartIncidence_transpose_mul_dartIncidence_of_degree_pos hdeg
  have hDT_f (u : V) : G.dartIncidenceᵀ *ᵥ (f u).ofLp = ⇑(b u) := by
    change G.dartIncidenceᵀ *ᵥ (G.dartIncidence *ᵥ ⇑(b u)) = ⇑(b u)
    rw [Matrix.mulVec_mulVec, hDTD, Matrix.one_mulVec]
  have hU_f_gen (v : V) : Uℝlin (f v) = (2 * d v) • f v - Slin (f v) := by
    have hSf : Slin (f v) = d v • f v + g v := by simp [g]
    rw [groverReal_toEuclideanLin_eq G (f v), hSf]
    have hDT_Sf : G.dartIncidenceᵀ *ᵥ (d v • f v + g v).ofLp = d v • ⇑(b v) := by
      change G.dartIncidenceᵀ *ᵥ (d v • (f v).ofLp + (g v).ofLp) = _
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hDT_f v, hDT_zero fun u ↦ hfg u v, add_zero]
    rw [hDT_Sf, show Dlin (WithLp.toLp 2 (d v • ⇑(b v))) = d v • f v by
      rw [WithLp.toLp_smul, LinearMap.map_smul]]
    simp only [two_smul, two_mul, add_smul]
  have hS_abs (u : V) (hu : |d u| = 1) : Slin (f u) = d u • f u := by
    have hsq : d u * d u = 1 := by nlinarith [sq_abs (d u), hu]
    have hnorm : inner ℝ (g u) (g u) = 0 := by rw [hgg u u, hsq, sub_self, zero_mul]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm : Slin (f u) - d u • f u = 0)
  have hS_lt (u₀ : V₀) : Slin (f u₀.val) = d u₀.val • f u₀.val + s u₀ • e u₀ := by
    have he0 : s u₀ • e u₀ = Slin (f u₀.val) - d u₀.val • f u₀.val := by
      dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ (hs_pos u₀).ne', one_smul]
    rw [he0]; abel
  refine
    { d, hd_eq := rfl, hd_le, f, e, s, hs_pos, hs_eq := fun _ ↦ rfl, hf_ortho, he_ortho, hfe,
      hS_f_abs_one := hS_abs, hS_f_lt := hS_lt, hS_e := hSe,
      hU_one := fun v ↦ by
        have hSf : Slin (f v.val) = f v.val := by
            simpa [v.property] using hS_abs v.val (by rw [v.property, abs_one])
        rw [hU_f_gen, v.property, hSf]; simp [two_smul]
      hU_neg_one := fun v ↦ by
        have hSf : Slin (f v.val) = -f v.val := by
            simpa [v.property] using hS_abs v.val (by rw [v.property]; norm_num)
        rw [hU_f_gen, v.property, hSf]; simp [two_smul]
      hU_f := fun v ↦ by rw [hU_f_gen, hS_lt v, two_mul, add_smul]; abel
      hU_e := fun v ↦ by
        rw [groverReal_toEuclideanLin_eq G (e v), hSe v]
        have hDT_Se : G.dartIncidenceᵀ *ᵥ (s v • f v.val - d v.val • e v).ofLp =
            s v • ⇑(b v.val) := by
          change G.dartIncidenceᵀ *ᵥ (s v • (f v.val).ofLp - d v.val • (e v).ofLp) = _
          rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hDT_f v.val,
            hDT_zero fun u ↦ hfe u v, smul_zero, sub_zero]
        rw [hDT_Se, show Dlin (WithLp.toLp 2 (s v • ⇑(b v.val))) = s v • f v.val by
          rw [WithLp.toLp_smul, LinearMap.map_smul], two_smul]; abel
      hinner_Sf := fun v ↦ by
        rw [hinner_DSD, hTb, inner_smul_right, orthonormal_inner_self_one b.orthonormal v, mul_one]
      hinner_Se := fun v ↦ by
        have hfe' : inner ℝ (e v) (f v.val) = 0 := by rw [real_inner_comm, hfe v.val v]
        rw [hSe v, inner_sub_right, inner_smul_right, inner_smul_right, hfe',
          orthonormal_inner_self_one he_ortho v, mul_zero, zero_sub, mul_one]
      hDT_zero_of_perp := @hDT_zero }

private structure GroverDartDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  d : V → ℝ
  hd_eq : d = G.isHermitian_symNormAdjMatrix.eigenvalues
  hd_le : ∀ v, |d v| ≤ 1
  f : V → EuclideanSpace ℝ G.Dart
  e : {v : V // |d v| < 1} → EuclideanSpace ℝ G.Dart
  s : {v : V // |d v| < 1} → ℝ
  hf_ortho : Orthonormal ℝ f
  he_ortho : Orthonormal ℝ e
  hfe : ∀ u v, inner ℝ (f u) (e v) = 0
  K : Submodule ℝ (EuclideanSpace ℝ G.Dart)
  hK_def : K = Submodule.span ℝ (Set.range (Sum.elim f e))
  nW₀ : ℕ
  bw₀ : OrthonormalBasis (Fin nW₀) ℝ Kᗮ
  hnW₀ : nW₀ = Module.finrank ℝ Kᗮ
  ε : Fin nW₀ → ℝ
  hε : ∀ k, ε k = 1 ∨ ε k = -1
  hU_one : ∀ v : {v : V // d v = 1},
    Matrix.toEuclideanLin G.groverRealMatrix (f v.val) = f v.val
  hU_neg_one : ∀ v : {v : V // d v = -1},
    Matrix.toEuclideanLin G.groverRealMatrix (f v.val) = -f v.val
  hU_f : ∀ v : {v : V // |d v| < 1},
    Matrix.toEuclideanLin G.groverRealMatrix (f v.val) = d v.val • f v.val - s v • e v
  hU_e : ∀ v : {v : V // |d v| < 1},
    Matrix.toEuclideanLin G.groverRealMatrix (e v) = s v • f v.val + d v.val • e v
  hU_bw₀ : ∀ k : Fin nW₀,
    Matrix.toEuclideanLin G.groverRealMatrix (bw₀ k : EuclideanSpace ℝ G.Dart) =
      (-ε k) • (bw₀ k : EuclideanSpace ℝ G.Dart)
  hs_eq : ∀ v, s v = Real.sqrt (1 - d v.val ^ 2)
  hdim : Fintype.card G.Dart = Fintype.card V +
    (Finset.univ.filter fun u : V ↦ |d u| < 1).card + nW₀
  htrace : (∑ v : V, d v) +
    (∑ v ∈ Finset.univ.filter (fun u : V ↦ |d u| < 1), -d v) + ∑ k : Fin nW₀, ε k = 0

private noncomputable def buildGroverDartDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] (hdeg : ∀ v : V, 0 < G.degree v) :
    GroverDartDecomp G := by
  classical
  let Eℝ := EuclideanSpace ℝ G.Dart
  let ks := buildGroverKSpan G hdeg
  let Slin : Eℝ →ₗ[ℝ] Eℝ := Matrix.toEuclideanLin G.dartReversal
  let V₀ := {v : V // |ks.d v| < 1}
  have hS_symm : Slin.IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := G.dartReversal)).mpr G.isHermitian_dartReversal
  let ιK := V ⊕ V₀
  let vK : ιK → Eℝ := Sum.elim ks.f ks.e
  have hvK : Orthonormal ℝ vK := orthonormal_sum_elim ks.hf_ortho ks.he_ortho ks.hfe
  let K : Submodule ℝ Eℝ := Submodule.span ℝ (Set.range vK)
  have hSvK_mem (i : ιK) : Slin (vK i) ∈ K := by
    cases i with
    | inl u =>
      dsimp only [vK, Sum.elim_inl]
      rcases eq_or_lt_of_le (ks.hd_le u) with h1 | hlt
      · rw [ks.hS_f_abs_one u h1]
        exact K.smul_mem (ks.d u) (Submodule.subset_span ⟨.inl u, rfl⟩)
      · rw [ks.hS_f_lt ⟨u, hlt⟩]
        exact K.add_mem (K.smul_mem _ (Submodule.subset_span ⟨.inl u, rfl⟩))
          (K.smul_mem _ (Submodule.subset_span ⟨.inr ⟨u, hlt⟩, rfl⟩))
    | inr v =>
      dsimp only [vK, Sum.elim_inr]; rw [ks.hS_e v]
      exact K.sub_mem (K.smul_mem _ (Submodule.subset_span ⟨.inl v.val, rfl⟩))
        (K.smul_mem _ (Submodule.subset_span ⟨.inr v, rfl⟩))
  have hS_inv : ∀ ⦃x : Eℝ⦄, x ∈ Kᗮ → Slin x ∈ Kᗮ := by
    intro x hx
    rw [Submodule.mem_orthogonal] at hx ⊢
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      rw [real_inner_comm, hS_symm, real_inner_comm]
      exact hx _ (hSvK_mem i)
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [inner_smul_left, conj_trivial, ha, mul_zero]
  let SW₀ : Kᗮ →ₗ[ℝ] Kᗮ := Slin.restrict hS_inv
  have hSW₀_symm : SW₀.IsSymmetric := fun x y ↦ hS_symm (x : Eℝ) (y : Eℝ)
  let nW₀ := Module.finrank ℝ Kᗮ
  let bw₀ := hSW₀_symm.eigenvectorBasis (n := nW₀) rfl
  let ε : Fin nW₀ → ℝ := hSW₀_symm.eigenvalues (n := nW₀) rfl
  have hS_bw₀ (k : Fin nW₀) : Slin (bw₀ k : Eℝ) = ε k • (bw₀ k : Eℝ) :=
    congrArg Subtype.val (hSW₀_symm.apply_eigenvectorBasis (n := nW₀) rfl k)
  have hε (k : Fin nW₀) : ε k = 1 ∨ ε k = -1 := by
    have h2 : (ε k * ε k) • (bw₀ k : Eℝ) = (1 : ℝ) • (bw₀ k : Eℝ) := by
      calc (ε k * ε k) • (bw₀ k : Eℝ) = ε k • (ε k • (bw₀ k : Eℝ)) := by rw [smul_smul]
        _ = ε k • Slin (bw₀ k : Eℝ) := by rw [hS_bw₀ k]
        _ = Slin (ε k • (bw₀ k : Eℝ)) := (LinearMap.map_smul Slin _ _).symm
        _ = Slin (Slin (bw₀ k : Eℝ)) := by rw [hS_bw₀ k]
        _ = (bw₀ k : Eℝ) := dartReversal_toEuclideanLin_sq G _
        _ = (1 : ℝ) • (bw₀ k : Eℝ) := (one_smul _ _).symm
    have hne0 : (bw₀ k : Eℝ) ≠ 0 := fun h0 ↦ (bw₀.orthonormal.ne_zero k) (Subtype.ext h0)
    exact sq_eq_one_iff.mp (by linear_combination smul_left_injective ℝ hne0 h2)
  have hU_bw₀ (k : Fin nW₀) :
      Matrix.toEuclideanLin G.groverRealMatrix (bw₀ k : Eℝ) = (-ε k) • (bw₀ k : Eℝ) := by
    have hperp : ∀ v : V, inner ℝ (ks.f v) (Slin (bw₀ k : Eℝ)) = 0 := fun v ↦ by
      rw [← hS_symm (ks.f v)]
      exact (bw₀ k).property (Slin (ks.f v)) (hSvK_mem (.inl v))
    rw [groverReal_toEuclideanLin_eq G, ks.hDT_zero_of_perp hperp]
    simp only [WithLp.toLp_zero, map_zero, smul_zero, zero_sub, Slin, hS_bw₀ k, neg_smul]
  let ιℝ := ιK ⊕ Fin nW₀
  let vBW₀ : Fin nW₀ → Eℝ := fun k ↦ (bw₀ k : Eℝ)
  let vℝ : ιℝ → Eℝ := Sum.elim vK vBW₀
  have hbw₀_orth : Orthonormal ℝ vBW₀ :=
    ⟨fun k ↦ norm_eq_one_of_inner_eq_one (𝕜 := ℝ) (by
      dsimp only [vBW₀]; rw [← Submodule.coe_inner]
      exact orthonormal_inner_self_one bw₀.orthonormal k),
     fun k l hkl ↦ by
      dsimp only [vBW₀]; rw [← Submodule.coe_inner]; exact bw₀.orthonormal.inner_eq_zero hkl⟩
  have hvℝ : Orthonormal ℝ vℝ := orthonormal_sum_elim hvK hbw₀_orth fun i k ↦
    (bw₀ k).property (vK i) (Submodule.subset_span ⟨i, rfl⟩)
  have hcardℝ : Fintype.card ιℝ = Module.finrank ℝ Eℝ := by
    rw [Fintype.card_sum, ← finrank_span_eq_card hvK.linearIndependent, Fintype.card_fin]
    exact Submodule.finrank_add_finrank_orthogonal K
  have hdim : Fintype.card G.Dart = Fintype.card V +
      (Finset.univ.filter fun u : V ↦ |ks.d u| < 1).card + nW₀ := by
    have h1 := hcardℝ; rw [finrank_euclideanSpace] at h1
    simpa [ιℝ, ιK, V₀, Fintype.card_sum, Fintype.card_subtype, add_assoc] using h1.symm
  have hS_trace_zero : LinearMap.trace ℝ Eℝ Slin = 0 := by
    dsimp only [Slin]
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq, Matrix.trace]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [Matrix.diag, a.symm_ne.symm]
  have htrace_raw : (∑ v : V, ks.d v) + (∑ v : V₀, (-ks.d v.val)) + ∑ k : Fin nW₀, ε k = 0 := by
    have h1 : (∑ v : V, ks.d v) = ∑ v : V, inner ℝ (ks.f v) (Slin (ks.f v)) :=
      Finset.sum_congr rfl fun v _ ↦ (ks.hinner_Sf v).symm
    have h2 : (∑ v : V₀, -ks.d v.val) = ∑ v : V₀, inner ℝ (ks.e v) (Slin (ks.e v)) :=
      Finset.sum_congr rfl fun v _ ↦ (ks.hinner_Se v).symm
    have h3 : (∑ k : Fin nW₀, ε k) = ∑ k : Fin nW₀, inner ℝ (vBW₀ k) (Slin (vBW₀ k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [vBW₀]; rw [hS_bw₀ k, inner_smul_right, ← Submodule.coe_inner,
          orthonormal_inner_self_one bw₀.orthonormal k, mul_one]
    rw [h1, h2, h3, ← hS_trace_zero, trace_eq_sum_inner_of_orthonormal hvℝ hcardℝ Slin]
    simp only [ιℝ, ιK, Fintype.sum_sum_type, vℝ, vK, Sum.elim_inl, Sum.elim_inr]
  have hV₀_neg :
      ∑ v : V₀, (-ks.d v.val) = ∑ v ∈ Finset.univ.filter (fun u : V ↦ |ks.d u| < 1), -ks.d v :=
    (Finset.sum_subtype (Finset.univ.filter fun u : V ↦ |ks.d u| < 1)
      (fun _ ↦ by simp) (fun u ↦ -ks.d u)).symm
  exact
    { d := ks.d, hd_eq := ks.hd_eq, hd_le := ks.hd_le, f := ks.f, e := ks.e, s := ks.s,
      hf_ortho := ks.hf_ortho, he_ortho := ks.he_ortho, hfe := ks.hfe, K, hK_def := rfl, nW₀,
      bw₀, hnW₀ := rfl, ε, hε, hU_one := ks.hU_one, hU_neg_one := ks.hU_neg_one, hU_f := ks.hU_f,
      hU_e := ks.hU_e, hU_bw₀, hs_eq := ks.hs_eq, hdim, htrace := by rwa [← hV₀_neg] }

private lemma groverComplex_pair_eig {α : Type*} [Fintype α] [DecidableEq α]
    (Uℝ : Matrix α α ℝ) (f e : EuclideanSpace ℝ α) (d s : ℝ) (hd : |d| ≤ 1)
    (hs : s = Real.sqrt (1 - d ^ 2))
    (hUf : Matrix.toEuclideanLin Uℝ f = d • f - s • e)
    (hUe : Matrix.toEuclideanLin Uℝ e = s • f + d • e)
    (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let u : EuclideanSpace ℂ α := c • (ofRealVec f + ((sg : ℂ) * Complex.I) • ofRealVec e)
    Matrix.toEuclideanLin (Uℝ.map Complex.ofRealHom) u =
      Complex.exp (((sg : ℂ) * Complex.I) * Real.arccos d) • u := by
  intro c u
  have hcos : Real.cos (Real.arccos d) = d :=
    Real.cos_arccos (abs_le.mp hd).1 (abs_le.mp hd).2
  have hsin : Real.sin (Real.arccos d) = s := by rw [Real.sin_arccos, hs]
  have hexp :
      Complex.exp (((sg : ℂ) * Complex.I) * Real.arccos d) =
        (d : ℂ) + (sg : ℂ) * Complex.I * s := by
    rcases hsg with rfl | rfl
    · rw [Complex.ofReal_one, one_mul,
        show Complex.I * (Real.arccos d : ℂ) = (Real.arccos d : ℂ) * Complex.I by ring,
        Complex.exp_ofReal_mul_I, hcos, hsin]
      ring
    · rw [show ((-1 : ℝ) : ℂ) * Complex.I * (Real.arccos d : ℂ) =
          ((-Real.arccos d : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hcos, hsin]
      push_cast; ring
  have hsg2 : (sg : ℂ) ^ 2 = 1 := by rcases hsg with rfl | rfl <;> norm_num
  dsimp only [u]
  rw [LinearMap.map_smul, map_add, LinearMap.map_smul, toEuclideanLin_map_ofReal_ofRealVec,
    toEuclideanLin_map_ofReal_ofRealVec, hUf, hUe, ofRealVec_sub, ofRealVec_add, ofRealVec_smul,
    ofRealVec_smul, ofRealVec_smul, ofRealVec_smul, hexp]
  ext a
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ofRealVec_apply]
  ring_nf
  rw [Complex.I_sq, hsg2]
  ring

private noncomputable def groverWalkPairVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (dec : GroverDartDecomp G) (sg : ℝ)
    (v : {v : V // |dec.d v| < 1}) : EuclideanSpace ℂ G.Dart :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    (ofRealVec (dec.f v.val) + ((sg : ℂ) * Complex.I) • ofRealVec (dec.e v))

private lemma groverComplex_orthonormal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (dec : GroverDartDecomp G) :
    Orthonormal ℂ
      (Sum.elim
        (Sum.elim (fun v : {v : V // dec.d v = 1} ↦ ofRealVec (dec.f v.val))
          (Sum.elim (fun v : {v : V // dec.d v = -1} ↦ ofRealVec (dec.f v.val))
            (Sum.elim (groverWalkPairVec dec 1) (groverWalkPairVec dec (-1)))))
        (fun k : Fin dec.nW₀ ↦ ofRealVec (dec.bw₀ k : EuclideanSpace ℝ G.Dart))) := by
  let V₁ := {v : V // dec.d v = 1}
  let VNeg1 := {v : V // dec.d v = -1}
  let V₀ := {v : V // |dec.d v| < 1}
  have hf_diag (v : V) : inner ℝ (dec.f v) (dec.f v) = 1 :=
    orthonormal_inner_self_one dec.hf_ortho v
  have he_diag (v : V₀) : inner ℝ (dec.e v) (dec.e v) = 1 :=
    orthonormal_inner_self_one dec.he_ortho v
  have huPair_orth (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
      Orthonormal ℂ (groverWalkPairVec dec sg) :=
    ⟨fun x ↦ norm_eq_one_of_inner_eq_one (𝕜 := ℂ)
      (complex_pair_unit (hf_diag x.val) (he_diag x) (dec.hfe x.val x) sg hsg),
     fun x y hxy ↦ complex_pair_orth (dec.hf_ortho.inner_eq_zero fun h ↦ hxy (Subtype.ext h))
      (dec.he_ortho.inner_eq_zero hxy) (dec.hfe x.val y) (by rw [real_inner_comm, dec.hfe y.val x])
      ((sg : ℂ) * Complex.I) ((sg : ℂ) * Complex.I)⟩
  have hOne_orth : Orthonormal ℂ (fun v : V₁ ↦ ofRealVec (dec.f v.val)) :=
    orthonormal_ofRealVec_comp ⟨fun v ↦ dec.hf_ortho.norm_eq_one v.val,
      fun u v huv ↦ dec.hf_ortho.inner_eq_zero fun h ↦ huv (Subtype.ext h)⟩
  have hNeg1_orth : Orthonormal ℂ (fun v : VNeg1 ↦ ofRealVec (dec.f v.val)) :=
    orthonormal_ofRealVec_comp ⟨fun v ↦ dec.hf_ortho.norm_eq_one v.val,
      fun u v huv ↦ dec.hf_ortho.inner_eq_zero fun h ↦ huv (Subtype.ext h)⟩
  have huPM_orth :
      Orthonormal ℂ (Sum.elim (groverWalkPairVec dec 1) (groverWalkPairVec dec (-1))) :=
    orthonormal_sum_elim (huPair_orth 1 (Or.inl rfl)) (huPair_orth (-1) (Or.inr rfl)) fun x y ↦ by
      by_cases h : x = y
      · subst h; dsimp only [groverWalkPairVec]
        exact complex_pair_pm_orth (hf_diag x.val) (he_diag x) (dec.hfe x.val x)
      · exact complex_pair_orth (dec.hf_ortho.inner_eq_zero fun heq ↦ h (Subtype.ext heq))
          (dec.he_ortho.inner_eq_zero h) (dec.hfe x.val y)
              (by rw [real_inner_comm, dec.hfe y.val x])
          (((1 : ℝ) : ℂ) * Complex.I) (((-1 : ℝ) : ℂ) * Complex.I)
  have hOfReal_PM {u : V} (x : V₀) (hne : u ≠ x.val) (sg : ℝ) :
      inner ℂ (ofRealVec (dec.f u)) (groverWalkPairVec dec sg x) = 0 :=
    inner_ofRealVec_complex_pair_zero (dec.hf_ortho.inner_eq_zero hne) (dec.hfe u x)
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((sg : ℂ) * Complex.I)
  have hNeg1_PM : Orthonormal ℂ (Sum.elim (fun v : VNeg1 ↦ ofRealVec (dec.f v.val))
      (Sum.elim (groverWalkPairVec dec 1) (groverWalkPairVec dec (-1)))) :=
    orthonormal_sum_elim hNeg1_orth huPM_orth fun v x ↦ by
      rcases x with y | y <;>
        exact hOfReal_PM y (fun h ↦ by linarith [v.property,
            (abs_lt.mp y.property).1, congrArg dec.d h]) _
  have hvWalk_orth : Orthonormal ℂ
      (Sum.elim (fun v : V₁ ↦ ofRealVec (dec.f v.val))
        (Sum.elim (fun v : VNeg1 ↦ ofRealVec (dec.f v.val))
          (Sum.elim (groverWalkPairVec dec 1) (groverWalkPairVec dec (-1))))) :=
    orthonormal_sum_elim hOne_orth hNeg1_PM fun v j ↦ by
      rcases j with w | (y | y)
      · have hne : v.val ≠ w.val := fun h ↦ by linarith [v.property, w.property, congrArg dec.d h]
        dsimp only [Sum.elim_inl]
        rw [inner_ofRealVec, dec.hf_ortho.inner_eq_zero hne, Complex.ofReal_zero]
      · exact hOfReal_PM y (fun h ↦ by linarith [v.property,
          (abs_lt.mp y.property).2, congrArg dec.d h]) 1
      · exact hOfReal_PM y (fun h ↦ by linarith [v.property,
          (abs_lt.mp y.property).2, congrArg dec.d h]) (-1)
  have hvBW₀_orth :
      Orthonormal ℂ (fun k : Fin dec.nW₀ ↦ ofRealVec (dec.bw₀ k : EuclideanSpace ℝ G.Dart)) :=
    orthonormal_ofRealVec_comp
      ⟨fun k ↦ norm_eq_one_of_inner_eq_one (𝕜 := ℝ) (by
        dsimp only; rw [← Submodule.coe_inner]
        exact orthonormal_inner_self_one dec.bw₀.orthonormal k),
       fun k l hkl ↦ by
        dsimp only; rw [← Submodule.coe_inner]; exact dec.bw₀.orthonormal.inner_eq_zero hkl⟩
  exact orthonormal_sum_elim hvWalk_orth hvBW₀_orth fun i k ↦ by
    have hbw_f (u : V) : inner ℝ (dec.f u) (dec.bw₀ k : EuclideanSpace ℝ G.Dart) = 0 :=
      (dec.bw₀ k).property _ (dec.hK_def ▸ Submodule.subset_span ⟨.inl u, rfl⟩)
    have hbw_e (x : V₀) : inner ℝ (dec.e x) (dec.bw₀ k : EuclideanSpace ℝ G.Dart) = 0 :=
      (dec.bw₀ k).property _ (dec.hK_def ▸ Submodule.subset_span ⟨.inr x, rfl⟩)
    have hbw_pair (sg : ℝ) (y : V₀) :
        inner ℂ (groverWalkPairVec dec sg y)
          (ofRealVec (dec.bw₀ k : EuclideanSpace ℝ G.Dart)) = 0 := by
      rw [← inner_conj_symm]
      dsimp only [groverWalkPairVec]
      rw [inner_ofRealVec_complex_pair_zero (by rw [real_inner_comm, hbw_f y.val])
        (by rw [real_inner_comm, hbw_e y]) ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((sg : ℂ) * Complex.I),
        map_zero]
    rcases i with v | (v | (y | y))
    · dsimp only [Sum.elim_inl]; rw [inner_ofRealVec, hbw_f v.val, Complex.ofReal_zero]
    · dsimp only [Sum.elim_inr, Sum.elim_inl]; rw [inner_ofRealVec, hbw_f v.val,
        Complex.ofReal_zero]
    · exact hbw_pair 1 y
    · exact hbw_pair (-1) y

private lemma groverMatrix_charpoly_roots_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (dec : GroverDartDecomp G) :
    G.groverMatrix.charpoly.roots = Multiset.map
      (Sum.elim (groverWalkEigVal dec.d) (fun k : Fin dec.nW₀ ↦ -(dec.ε k : ℂ)))
      Finset.univ.val := by
  classical
  let V₁ := {v : V // dec.d v = 1}
  let VNeg1 := {v : V // dec.d v = -1}
  let V₀ := {v : V // |dec.d v| < 1}
  let μℂ := Sum.elim (groverWalkEigVal dec.d) (fun k : Fin dec.nW₀ ↦ -(dec.ε k : ℂ))
  let Eℂ := EuclideanSpace ℂ G.Dart
  let Uℂlin : Eℂ →ₗ[ℂ] Eℂ := Matrix.toEuclideanLin G.groverMatrix
  let vℂ := Sum.elim
    (Sum.elim (fun v : V₁ ↦ ofRealVec (dec.f v.val))
      (Sum.elim (fun v : VNeg1 ↦ ofRealVec (dec.f v.val))
        (Sum.elim (groverWalkPairVec dec 1) (groverWalkPairVec dec (-1)))))
    (fun k : Fin dec.nW₀ ↦ ofRealVec (dec.bw₀ k : EuclideanSpace ℝ G.Dart))
  have hvℂ : Orthonormal ℂ vℂ := groverComplex_orthonormal dec
  have heigℂ (i : (V₁ ⊕ VNeg1 ⊕ (V₀ ⊕ V₀)) ⊕ Fin dec.nW₀) : Uℂlin (vℂ i) = μℂ i • vℂ i := by
    rcases i with (v | (v | (v | v))) | k
    · dsimp only [vℂ, μℂ, groverWalkEigVal, Uℂlin, Sum.elim_inl]
      rw [G.groverMatrix_def, toEuclideanLin_map_ofReal_ofRealVec, dec.hU_one v, one_smul]
    · dsimp only [vℂ, μℂ, groverWalkEigVal, Uℂlin, Sum.elim_inl, Sum.elim_inr]
      rw [G.groverMatrix_def, toEuclideanLin_map_ofReal_ofRealVec, dec.hU_neg_one v,
        ← neg_one_smul ℝ (dec.f v.val), ofRealVec_smul, Complex.ofReal_neg, Complex.ofReal_one]
    · dsimp only [vℂ, μℂ, groverWalkEigVal, Uℂlin, Sum.elim_inl, Sum.elim_inr, groverWalkPairVec]
      simpa only [Complex.ofReal_one, one_mul, G.groverMatrix_def] using
        groverComplex_pair_eig G.groverRealMatrix (dec.f v.val) (dec.e v) (dec.d v.val) (dec.s v)
          (dec.hd_le v.val) (dec.hs_eq v) (dec.hU_f v) (dec.hU_e v) 1 (Or.inl rfl)
    · dsimp only [vℂ, μℂ, groverWalkEigVal, Uℂlin, Sum.elim_inl, Sum.elim_inr, groverWalkPairVec]
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, G.groverMatrix_def] using
        groverComplex_pair_eig G.groverRealMatrix (dec.f v.val) (dec.e v) (dec.d v.val) (dec.s v)
          (dec.hd_le v.val) (dec.hs_eq v) (dec.hU_f v) (dec.hU_e v) (-1) (Or.inr rfl)
    · dsimp only [vℂ, μℂ, Uℂlin, Sum.elim_inr]
      rw [G.groverMatrix_def, toEuclideanLin_map_ofReal_ofRealVec, dec.hU_bw₀ k,
        ofRealVec_smul, Complex.ofReal_neg]
  have hcard_V := (partition_abs_le_one dec.d dec.hd_le).2.2.2
  have hcardℂ :
      Fintype.card ((V₁ ⊕ VNeg1 ⊕ (V₀ ⊕ V₀)) ⊕ Fin dec.nW₀) = Module.finrank ℂ Eℂ := by
    rw [finrank_euclideanSpace, dec.hdim, hcard_V]
    simp only [Fintype.card_sum, Fintype.card_fin, V₁, VNeg1, V₀, Fintype.card_subtype]; omega
  have : Nonempty ((V₁ ⊕ VNeg1 ⊕ (V₀ ⊕ V₀)) ⊕ Fin dec.nW₀) := by
    obtain ⟨v⟩ := ‹Nonempty V›
    rcases eq_or_lt_of_le (dec.hd_le v) with h | h
    · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h1 | h1
      exacts [⟨.inl (.inl ⟨v, h1⟩)⟩, ⟨.inl (.inr (.inl ⟨v, h1⟩))⟩]
    · exact ⟨.inl (.inr (.inr (.inl ⟨v, h⟩)))⟩
  let Bℂ := basisOfOrthonormalOfCardEqFinrank hvℂ hcardℂ
  have hBℂ : ⇑Bℂ = vℂ := coe_basisOfOrthonormalOfCardEqFinrank hvℂ hcardℂ
  have hcharℂ : G.groverMatrix.charpoly =
      ∏ i : (V₁ ⊕ VNeg1 ⊕ (V₀ ⊕ V₀)) ⊕ Fin dec.nW₀, (Polynomial.X - Polynomial.C (μℂ i)) := by
    have h1 : G.groverMatrix.charpoly = Uℂlin.charpoly := by
      dsimp only [Uℂlin]; rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]
    rw [h1, ← LinearMap.charpoly_toMatrix Uℂlin Bℂ,
      toMatrix_diagonal_of_eigenvectors Bℂ Uℂlin μℂ (fun i ↦ by rw [hBℂ]; exact heigℂ i),
      Matrix.charpoly_diagonal]
  rw [hcharℂ, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rfl

private lemma smt_roots_from_decomp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Nonempty V] (dec : GroverDartDecomp G) :
    G.groverMatrix.charpoly.roots =
      G.symNormAdjMatrix.charpoly.roots.bind groverOrbitMultiset +
        Multiset.replicate
          (G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count 1 - Fintype.card V) 1 +
        Multiset.replicate
          (G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count (-1) - Fintype.card V)
          (-1) ∧
      Fintype.card V ≤ G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count 1 ∧
      Fintype.card V ≤ G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count (-1) := by
  classical
  have hdim_edg : 2 * G.edgeFinset.card =
      Fintype.card V + (Finset.univ.filter fun u : V ↦ |dec.d u| < 1).card +
        Fintype.card (Fin dec.nW₀) := by
    simpa [← G.dart_card_eq_twice_card_edges, Fintype.card_fin] using dec.hdim
  have hbal := partition_card_and_balance dec.d dec.hd_le dec.ε dec.hε dec.htrace
    G.edgeFinset.card hdim_edg
  have hT_roots : G.symNormAdjMatrix.charpoly.roots = Multiset.map dec.d Finset.univ.val := by
    rw [dec.hd_eq]
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      G.isHermitian_symNormAdjMatrix.roots_charpoly_eq_eigenvalues
  have hm_count (r : ℝ) : G.symNormAdjMatrix.charpoly.roots.count r =
      (Finset.univ.filter fun u : V ↦ dec.d u = r).card := by
    rw [hT_roots, Multiset.count_map]; simp only [Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun v _ ↦ eq_comm)
  have hbind : Multiset.map (groverWalkEigVal dec.d) Finset.univ.val =
      G.symNormAdjMatrix.charpoly.roots.bind groverOrbitMultiset := by
    simpa [← hT_roots] using bind_groverOrbitMultiset_eq dec.d dec.hd_le
  have hp_eq : (Finset.univ.filter fun k : Fin dec.nW₀ ↦ dec.ε k = 1).card =
      G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count (-1) - Fintype.card V := by
    dsimp only at hbal; rw [hm_count (-1)]; exact hbal.1
  have hq_eq : (Finset.univ.filter fun k : Fin dec.nW₀ ↦ dec.ε k = -1).card =
      G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count 1 - Fintype.card V := by
    dsimp only at hbal; rw [hm_count 1]; exact hbal.2.1
  rw [groverMatrix_charpoly_roots_decomp dec, val_univ_sum, Multiset.map_add, Multiset.map_map,
    Multiset.map_map]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  rw [show (fun x ↦ groverWalkEigVal dec.d x) = groverWalkEigVal dec.d from rfl, hbind,
    multiset_map_sign_eq_replicate dec.ε dec.hε, hp_eq, hq_eq, ← add_assoc]
  exact ⟨rfl, hm_count 1 ▸ hbal.2.2.1, hm_count (-1) ▸ hbal.2.2.2⟩

private lemma empty_domain_card_edge_eq_zero {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [IsEmpty V] : G.edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e _
  exact Sym2.ind (fun u _ ↦ IsEmpty.false u) e

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For every finite simple graph with no isolated vertices (`∀ v, 0 < G.degree v`),
`|V| ≤ |E| + m_1(T(G))`. -/
theorem card_le_card_edgeFinset_add_count_one_of_degree_pos (hdeg : ∀ v : V, 0 < G.degree v) :
    Fintype.card V ≤ G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count 1 := by
  by_cases hV : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    exact (smt_roots_from_decomp (buildGroverDartDecomp G hdeg)).2.1

/-- For every finite simple graph with no isolated vertices (`∀ v, 0 < G.degree v`),
`|V| ≤ |E| + m_{-1}(T(G))`. -/
theorem card_le_card_edgeFinset_add_count_neg_one_of_degree_pos (hdeg : ∀ v : V, 0 < G.degree v) :
    Fintype.card V ≤ G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count (-1) := by
  by_cases hV : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · have : Nonempty V := not_isEmpty_iff.mp hV
    exact (smt_roots_from_decomp (buildGroverDartDecomp G hdeg)).2.2

/-- **Grover Spectral Mapping Theorem (degree-positive form)**: for every finite simple graph `G`
with `∀ v, 0 < G.degree v`,
`Spec(U(G)) = {e^{±i arccos(λ_T)} | λ_T ∈ Spec(T(G))} + [1]^{|E| + m_1(T) - |V|} +
[-1]^{|E| + m_{-1}(T) - |V|}`. -/
theorem roots_charpoly_groverMatrix_of_degree_pos (hdeg : ∀ v : V, 0 < G.degree v) :
    G.groverMatrix.charpoly.roots =
      G.symNormAdjMatrix.charpoly.roots.bind groverOrbitMultiset +
        Multiset.replicate
          (G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count 1 - Fintype.card V) 1 +
        Multiset.replicate
          (G.edgeFinset.card + G.symNormAdjMatrix.charpoly.roots.count (-1) - Fintype.card V)
          (-1) := by
  by_cases hV : IsEmpty V
  · have := hV
    have hdart : IsEmpty G.Dart := ⟨fun d ↦ IsEmpty.false d.fst⟩
    have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hedg0 : G.edgeFinset.card = 0 := empty_domain_card_edge_eq_zero
    have hUchar : G.groverMatrix.charpoly = 1 := Matrix.charpoly_isEmpty
    have hTchar : G.symNormAdjMatrix.charpoly = 1 := Matrix.charpoly_isEmpty
    rw [hUchar, hTchar, hcard0, hedg0]
    simp
  · have : Nonempty V := not_isEmpty_iff.mp hV
    exact (smt_roots_from_decomp (buildGroverDartDecomp G hdeg)).1

/-- For every connected graph with `2 ≤ |V|`, `|V| ≤ |E| + dim ker(T(G) + I)`. -/
theorem Connected.card_le_card_edgeFinset_add_finrank_ker_add_id (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) :
    Fintype.card V ≤ G.edgeFinset.card +
      Module.finrank ℝ
        (LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id)) := by
  classical
  have h := card_le_card_edgeFinset_add_count_neg_one_of_degree_pos
    (hconn.degree_pos_of_two_le_card h2)
  rwa [hconn.count_roots_charpoly_symNormAdjMatrix_neg_one h2,
    ← hconn.finrank_ker_symNormAdjMatrix_add_id h2] at h

/-- **Grover Spectral Mapping Theorem on connected graphs (`thm:specgraph-grover-smt`)**:
for a connected graph `G` with `2 ≤ Fintype.card V`,
`Spec(U(G)) = Spec(T(G)).bind groverOrbitMultiset + [1]^{|E| + 1 - |V|} +
[-1]^{|E| + dim ker(T(G) + I) - |V|}`. -/
theorem Connected.roots_charpoly_groverMatrix (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    G.groverMatrix.charpoly.roots =
      G.symNormAdjMatrix.charpoly.roots.bind groverOrbitMultiset +
        Multiset.replicate (G.edgeFinset.card + 1 - Fintype.card V) 1 +
        Multiset.replicate
          (G.edgeFinset.card +
            Module.finrank ℝ
              (LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id)) -
            Fintype.card V)
          (-1) := by
  classical
  have h := roots_charpoly_groverMatrix_of_degree_pos (hconn.degree_pos_of_two_le_card h2)
  rwa [hconn.count_roots_charpoly_symNormAdjMatrix_one_eq_one h2,
    hconn.count_roots_charpoly_symNormAdjMatrix_neg_one h2,
    ← hconn.finrank_ker_symNormAdjMatrix_add_id h2] at h

/-- Every lifted orbit `groverOrbitMultiset t` (`t ∈ Spec(T(G))`) is contained in `Spec(U(G))`
when every vertex has positive degree. -/
theorem groverOrbitMultiset_subset_roots_charpoly_groverMatrix_of_degree_pos
    (hdeg : ∀ v : V, 0 < G.degree v) {t : ℝ} (ht : t ∈ G.symNormAdjMatrix.charpoly.roots)
    {μ : ℂ} (hμ : μ ∈ groverOrbitMultiset t) :
    μ ∈ G.groverMatrix.charpoly.roots := by
  rw [roots_charpoly_groverMatrix_of_degree_pos hdeg]
  simp only [Multiset.mem_add, Multiset.mem_bind]
  exact Or.inl (Or.inl ⟨t, ht, hμ⟩)

/-- Every lifted orbit `groverOrbitMultiset t` (`t ∈ Spec(T(G))`) is contained in `Spec(U(G))`
on connected graphs with `2 ≤ Fintype.card V`. -/
theorem Connected.groverOrbitMultiset_subset_roots_charpoly_groverMatrix (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {t : ℝ} (ht : t ∈ G.symNormAdjMatrix.charpoly.roots)
    {μ : ℂ} (hμ : μ ∈ groverOrbitMultiset t) :
    μ ∈ G.groverMatrix.charpoly.roots :=
  groverOrbitMultiset_subset_roots_charpoly_groverMatrix_of_degree_pos
    (hconn.degree_pos_of_two_le_card h2) ht hμ

/-- On connected graphs with `2 ≤ |V|`, `exp (i arccos t)` is an eigenvalue of `U(G)` for every
eigenvalue `t` of `T(G)`. -/
theorem Connected.exp_I_mul_arccos_mem_roots_charpoly_groverMatrix (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {t : ℝ} (ht : t ∈ G.symNormAdjMatrix.charpoly.roots) :
    Complex.exp (Complex.I * Real.arccos t) ∈ G.groverMatrix.charpoly.roots :=
  hconn.groverOrbitMultiset_subset_roots_charpoly_groverMatrix h2 ht
    (exp_I_mul_arccos_mem_groverOrbitMultiset t)

/-- On connected graphs with `2 ≤ |V|`, `exp (-i arccos t)` is an eigenvalue of `U(G)` for every
eigenvalue `t` of `T(G)`. -/
theorem Connected.exp_neg_I_mul_arccos_mem_roots_charpoly_groverMatrix (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {t : ℝ} (ht : t ∈ G.symNormAdjMatrix.charpoly.roots) :
    Complex.exp (-Complex.I * Real.arccos t) ∈ G.groverMatrix.charpoly.roots :=
  hconn.groverOrbitMultiset_subset_roots_charpoly_groverMatrix h2 ht
    (exp_neg_I_mul_arccos_mem_groverOrbitMultiset t)

end SpectralMapping

section SpectralMappingNoDecEq

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For every connected graph with `2 ≤ |V|`, `|V| ≤ |E| + 1`. -/
theorem Connected.card_le_card_edgeFinset_add_one (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) : Fintype.card V ≤ G.edgeFinset.card + 1 := by
  classical
  have h := card_le_card_edgeFinset_add_count_one_of_degree_pos (hconn.degree_pos_of_two_le_card h2)
  rwa [hconn.count_roots_charpoly_symNormAdjMatrix_one_eq_one h2] at h

end SpectralMappingNoDecEq

/-! ### 4. Cosine Spectrum Decomposition Under Periodicity -/

section CosineSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Under `∀ v, 0 < G.degree v` and `G.groverMatrix ^ τ = 1` (`0 < τ`), every eigenvalue `t` of
`T(G)` has the form `Complex.cyclotomicCos τ j` for some `j : ℕ` with `2 * j ≤ τ`. -/
theorem mem_roots_symNormAdjMatrix_eq_cyclotomicCos_of_pow_eq_one
    (hdeg : ∀ v : V, 0 < G.degree v) {τ : ℕ} (hτ : 0 < τ) (hpow : G.groverMatrix ^ τ = 1)
    {t : ℝ} (ht : t ∈ G.symNormAdjMatrix.charpoly.roots) :
    ∃ j : ℕ, 2 * j ≤ τ ∧ t = Complex.cyclotomicCos τ j := by
  have hμ : Complex.exp (Complex.I * Real.arccos t) ∈ G.groverMatrix.charpoly.roots :=
    groverOrbitMultiset_subset_roots_charpoly_groverMatrix_of_degree_pos hdeg ht
      (exp_I_mul_arccos_mem_groverOrbitMultiset t)
  have hμpow : Complex.exp (Complex.I * Real.arccos t) ^ τ = 1 :=
    (G.groverMatrix_pow_eq_one_iff_forall_roots τ).mp hpow _ hμ
  rw [← Complex.exp_natCast_mul] at hμpow
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hμpow
  have hk_real : (τ : ℝ) * Real.arccos t = 2 * Real.pi * k := by
    have him2 := congrArg Complex.im hk
    have hl : Complex.im ((τ : ℂ) * (Complex.I * Real.arccos t)) = (τ : ℝ) * Real.arccos t := by
      rw [show (τ : ℂ) * (Complex.I * Real.arccos t) =
        (((τ : ℝ) * Real.arccos t : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
    have hr : Complex.im (↑k * (2 * ↑Real.pi * Complex.I)) = 2 * Real.pi * k := by
      rw [show (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
        ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I by push_cast; ring]; simp
    linarith
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have harc_nn : 0 ≤ Real.arccos t := Real.arccos_nonneg t
  have harc_le : Real.arccos t ≤ Real.pi := Real.arccos_le_pi t
  have hk_nn : (0 : ℤ) ≤ k := by
    by_contra hlt
    push Not at hlt
    have hkR : (k : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
    nlinarith [Real.pi_pos, mul_nonneg hτ_pos.le harc_nn]
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
  have hj_le : 2 * j ≤ τ := by
    have hjR : (2 * (j : ℝ)) * Real.pi ≤ (τ : ℝ) * Real.pi := by
      have : (τ : ℝ) * Real.arccos t ≤ (τ : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left harc_le hτ_pos.le
      simp only [Int.cast_natCast] at hk_real
      linarith
    exact_mod_cast (mul_le_mul_iff_left₀ Real.pi_pos).mp hjR
  refine ⟨j, hj_le, ?_⟩
  have harc_eq : Real.arccos t = 2 * Real.pi * j / τ := by
    simp only [Int.cast_natCast] at hk_real
    rw [eq_div_iff hτ_pos.ne']
    linarith
  have ht_bounds := abs_le.mp (abs_le_one_of_mem_roots_charpoly_symNormAdjMatrix ht)
  rw [← Real.cos_arccos ht_bounds.1 ht_bounds.2, harc_eq]
  rfl

/-- Strict antitonicity of `j ↦ Complex.cyclotomicCos (2 * l) j` on `{j : ℕ | j ≤ l}` (`0 < l`). -/
theorem cyclotomicCos_strictAntiOn_le {l : ℕ} (hl : 0 < l) :
    StrictAntiOn (fun j : ℕ ↦ Complex.cyclotomicCos (2 * l) j) {j : ℕ | j ≤ l} := by
  intro a ha b hb hab
  change Real.cos (2 * Real.pi * a / ↑(2 * l)) > Real.cos (2 * Real.pi * b / ↑(2 * l))
  have hl_pos : (0 : ℝ) < ↑(2 * l) := by positivity
  have hleπ (x : ℕ) (hx : x ≤ l) : 2 * Real.pi * x / ↑(2 * l) ≤ Real.pi := by
    rw [div_le_iff₀ hl_pos]
    calc 2 * Real.pi * (x : ℝ) ≤ 2 * Real.pi * l :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity)
      _ = Real.pi * ↑(2 * l) := by push_cast; ring
  have hlt : 2 * Real.pi * a / ↑(2 * l) < 2 * Real.pi * b / ↑(2 * l) := by
    rw [div_lt_div_iff_of_pos_right hl_pos]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hab) (by positivity)
  exact Real.strictAntiOn_cos ⟨by positivity, hleπ a ha⟩ ⟨by positivity, hleπ b hb⟩ hlt

private lemma multiset_eq_sum_replicate_of_subset_image {α β : Type*} [DecidableEq β]
    (s : Multiset β) (t : Finset α) (f : α → β) (hinj : Set.InjOn f t)
    (hmem : ∀ x ∈ s, ∃ i ∈ t, f i = x) :
    s = ∑ i ∈ t, Multiset.replicate (s.count (f i)) (f i) := by
  classical
  refine Multiset.ext.mpr fun y ↦ ?_
  rw [Multiset.count_sum']
  simp only [Multiset.count_replicate]
  by_cases hy : ∃ i ∈ t, f i = y
  · obtain ⟨i₀, hi₀, rfl⟩ := hy
    rw [Finset.sum_eq_single i₀ (fun j hj hne ↦ by
        split_ifs with heq
        exacts [absurd (hinj hj hi₀ heq) hne, rfl]) (fun hnot ↦ absurd hi₀ hnot)]
    simp
  · rw [Finset.sum_eq_zero fun j hj ↦ by
        split_ifs with heq; exacts [absurd ⟨j, hj, heq⟩ hy, rfl]]
    exact Multiset.count_eq_zero.mpr fun hys ↦ hy (hmem y hys)

/-- Under `∀ v, 0 < G.degree v` and `G.groverMatrix ^ (2 * l) = 1` (`0 < l`), the eigenvalue
multiset of `T(G)` decomposes explicitly over the pairwise distinct cosines
`cyclotomicCos (2 * l) j` for `j ∈ Finset.range (l + 1)`. -/
theorem roots_charpoly_symNormAdjMatrix_eq_sum_cyclotomicCos (hdeg : ∀ v : V, 0 < G.degree v)
    {l : ℕ} (hl : 0 < l) (hpow : G.groverMatrix ^ (2 * l) = 1) :
    G.symNormAdjMatrix.charpoly.roots =
      ∑ j ∈ Finset.range (l + 1),
        Multiset.replicate
          (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j))
          (Complex.cyclotomicCos (2 * l) j) := by
  refine multiset_eq_sum_replicate_of_subset_image _ (Finset.range (l + 1))
    (fun j ↦ Complex.cyclotomicCos (2 * l) j) ?_ ?_
  · exact (cyclotomicCos_strictAntiOn_le hl).injOn.mono fun j hj ↦
      Nat.lt_succ_iff.mp (by simpa using hj)
  · intro t ht
    obtain ⟨j, hj_le, rfl⟩ :=
      mem_roots_symNormAdjMatrix_eq_cyclotomicCos_of_pow_eq_one hdeg
        (mul_pos (by decide) hl) hpow ht
    exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩

/-- Connected specialization (`thm:specgraph-grover-cosine-spec`): multiset cosine
decomposition of `Spec(T(G))` for `G.Connected`, `2 ≤ Fintype.card V`, `0 < l`, and
`G.groverMatrix ^ (2 * l) = 1`. -/
theorem Connected.roots_charpoly_symNormAdjMatrix_eq_sum_cyclotomicCos_of_pow_eq_one
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) {l : ℕ} (hl : 0 < l)
    (hpow : G.groverMatrix ^ (2 * l) = 1) :
    G.symNormAdjMatrix.charpoly.roots =
      ∑ j ∈ Finset.range (l + 1),
        Multiset.replicate
          (G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) j))
          (Complex.cyclotomicCos (2 * l) j) :=
  roots_charpoly_symNormAdjMatrix_eq_sum_cyclotomicCos (hconn.degree_pos_of_two_le_card h2) hl hpow

/-- On a connected graph with `2 ≤ Fintype.card V`, the multiplicity of
`cyclotomicCos (2 * l) 0 = 1` in `Spec(T(G))` is `1`. -/
theorem Connected.count_cyclotomicCos_zero_of_pow_eq_one (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (l : ℕ) :
    G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) 0) = 1 := by
  rw [Complex.cyclotomicCos_zero_right]
  exact hconn.count_roots_charpoly_symNormAdjMatrix_one_eq_one h2

/-- On a connected graph with `2 ≤ Fintype.card V`, for `0 < l`, the multiplicity of
`cyclotomicCos (2 * l) l = -1` in `Spec(T(G))` is `1` if `G.IsBipartite` and `0` otherwise. -/
theorem Connected.count_cyclotomicCos_half_of_pow_eq_one (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) [Decidable G.IsBipartite] {l : ℕ} (hl : 0 < l) :
    G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) =
      if G.IsBipartite then 1 else 0 := by
  have hcos : Complex.cyclotomicCos (2 * l) l = -1 := by
    rw [Complex.cyclotomicCos_dvd (by omega) (dvd_mul_left l 2) hl.ne',
      Nat.mul_div_left 2 hl, Complex.cyclotomicCos_two_one]
  rw [hcos]
  exact hconn.count_roots_charpoly_symNormAdjMatrix_neg_one h2

/-- On a connected graph with `2 ≤ Fintype.card V` and `0 < l`, `G` is bipartite if and only if
`cyclotomicCos (2 * l) l = -1` has multiplicity `1` in `Spec(T(G))`. -/
theorem Connected.isBipartite_iff_count_cyclotomicCos_half_eq_one (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) {l : ℕ} (hl : 0 < l) :
    G.IsBipartite ↔
      G.symNormAdjMatrix.charpoly.roots.count (Complex.cyclotomicCos (2 * l) l) = 1 := by
  classical
  rw [hconn.count_cyclotomicCos_half_of_pow_eq_one h2 hl]
  split_ifs with hbip <;> simp [hbip]

end CosineSpectrum

/-! ### 5. Canonical Witnesses and `K_1` Erratum Refutation -/

section SMTWitnesses

/-- Concrete benchmark witness: on `K_2 = (⊤ : SimpleGraph (Fin 2))` (`|V|=2, |E|=1`, `T` has
eigenvalues `{1, -1}`), the SMT gives `Spec(U(K_2)) = {1, -1}` with `M_1 = M_{-1} = 0`. -/
theorem roots_charpoly_groverMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).groverMatrix.charpoly.roots = {1, -1} ∧
      (⊤ : SimpleGraph (Fin 2)).edgeFinset.card + 1 - Fintype.card (Fin 2) = 0 := by
  classical
  let G : SimpleGraph (Fin 2) := ⊤
  have hconn : G.Connected := SimpleGraph.connected_top
  have h2 : 2 ≤ Fintype.card (Fin 2) := by decide
  have hbip : G.IsBipartite := ⟨⟨fun v ↦ v, fun {_ _} h ↦ h⟩⟩
  have hedg : G.edgeFinset.card = 1 := by decide
  have hspecT : G.symNormAdjMatrix.charpoly.roots = {1, -1} := by
    have hcard : G.symNormAdjMatrix.charpoly.roots.card = 2 := by
      simp [G.isHermitian_symNormAdjMatrix.roots_charpoly_eq_eigenvalues]
    have hc1 := hconn.count_roots_charpoly_symNormAdjMatrix_one_eq_one h2
    have hc2 : G.symNormAdjMatrix.charpoly.roots.count (-1) = 1 := by
      simpa [hbip] using hconn.count_roots_charpoly_symNormAdjMatrix_neg_one h2
    have h1mem : (1 : ℝ) ∈ G.symNormAdjMatrix.charpoly.roots := Multiset.count_pos.mp (by omega)
    have hm1 : (-1 : ℝ) ∈ G.symNormAdjMatrix.charpoly.roots := Multiset.count_pos.mp (by omega)
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h1mem
    rw [hs] at hm1 hcard
    obtain ⟨t, rfl⟩ :=
      Multiset.exists_cons_of_mem (by simpa [show (-1 : ℝ) ≠ 1 by norm_num] using hm1)
    have ht0 : t = 0 := Multiset.card_eq_zero.mp
      (by rw [Multiset.card_cons, Multiset.card_cons] at hcard; omega)
    simp [hs, ht0, Multiset.insert_eq_cons]
  have hsmt := hconn.roots_charpoly_groverMatrix h2
  have hker := hconn.finrank_ker_symNormAdjMatrix_add_id_eq_one h2 hbip
  rw [hspecT, hedg, Fintype.card_fin, hker] at hsmt
  simp only [Nat.reduceAdd, Nat.sub_self, Multiset.replicate_zero, add_zero] at hsmt
  exact ⟨by simpa [Multiset.insert_eq_cons] using hsmt, by rw [hedg]; decide⟩

/-- Concrete benchmark witness: on `K_3 = (⊤ : SimpleGraph (Fin 3))` (`|V|=3, |E|=3`), the SMT
formula accounts for all `2|E| = 6` eigenvalues of `U(K_3)`. -/
theorem card_roots_charpoly_groverMatrix_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).groverMatrix.charpoly.roots.card = 6 := by
  have hedg : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [card_roots_charpoly_groverMatrix, hedg]

/-- Sharpness & Erratum Witness (`K_1`): on the connected graph `K_1 = (⊥ : SimpleGraph (Fin 1))`,
`Spec(U(K_1)) = ∅`, whereas `Spec(T(K_1)) = {0}` lifts via `groverOrbitMultiset` to `{i, -i} ≠ ∅`
(and the integer formula `|E| - |V| + dim ker(T + I) = -1 < 0`). Thus `2 ≤ |V|` is essential. -/
theorem not_roots_charpoly_groverMatrix_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).groverMatrix.charpoly.roots = 0 ∧
      (⊥ : SimpleGraph (Fin 1)).symNormAdjMatrix.charpoly.roots.bind groverOrbitMultiset ≠ 0 ∧
      ((⊥ : SimpleGraph (Fin 1)).edgeFinset.card : ℤ) - (Fintype.card (Fin 1) : ℤ) +
        (Module.finrank ℝ
          (LinearMap.ker (Matrix.toEuclideanLin (⊥ : SimpleGraph (Fin 1)).symNormAdjMatrix +
            LinearMap.id)) : ℤ) = -1 := by
  let G : SimpleGraph (Fin 1) := ⊥
  have hT0 : G.symNormAdjMatrix = 0 := symNormAdjMatrix_bot
  have hdart : IsEmpty G.Dart := ⟨fun d ↦ by simpa [G] using d.adj⟩
  have hUroots : G.groverMatrix.charpoly.roots = 0 := by
    rw [Matrix.charpoly_isEmpty, Polynomial.roots_one, Multiset.empty_eq_zero]
  have hTroots : G.symNormAdjMatrix.charpoly.roots = {0} := by simp [hT0]
  have hbind_ne : G.symNormAdjMatrix.charpoly.roots.bind groverOrbitMultiset ≠ 0 := by
    rw [hTroots, Multiset.singleton_bind]
    intro h0
    have hcard := congrArg Multiset.card h0
    rw [card_groverOrbitMultiset_of_abs_lt_one (by norm_num)] at hcard; norm_num at hcard
  have hker0 :
      Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id)) =
        0 := by
    rw [hT0, _root_.map_zero, zero_add, LinearMap.ker_id, finrank_bot]
  refine ⟨hUroots, hbind_ne, ?_⟩
  rw [show G.edgeFinset.card = 0 by simp [G], Fintype.card_fin, hker0]; norm_num

end SMTWitnesses

end SimpleGraph

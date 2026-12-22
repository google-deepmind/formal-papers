module

public import PaperLib.Combinatorics.Polytope.ContainersGTheoremCore.PolytopeAlgebra
public import PaperLib.Combinatorics.SimplePolytope.FaceVector
public import PaperLib.Combinatorics.SimplePolytope.Homeomorph
public import PaperLib.Combinatorics.SimplePolytope.NormalFan

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Polytope Algebra Bridge: Degree-1 Annihilator, Hilbert Values, and `GeomHPolytope`

This module establishes two bridges for McMullen's polytope algebra `A^*(T)`:

1. **Degree-1 annihilator and exact Hilbert functions on `Convex.SimplePolytopeType`**: proving by
   dimension induction on `T.volumePoly` that
   `supportLinearForm x ∈ T.polytopeAnnIdeal ↔ x ∈ translationSubspace T.normals`, proving that
   cone support vectors `h ∈ T.cone` define nonzero degree-1 elements inducing an injective
   degree-0 Lefschetz map `L_h : A^0(T) → A^1(T)`, and computing exact Hilbert values
   `H(A^*(T), 1) = H(A^*(T), n - 1) = m + 1 - n` and `H(A^*(T)/(L_h), 1) = m - n`.
2. **Canonical bridge from `GeomHPolytope.IsCompactSimpleHPolytope` to
   `Convex.SimplePolytopeType`**: normalizing outer normals and support heights to construct
   `P.toSimplePolytopeType hP` and its support vector in `(P.toSimplePolytopeType hP).cone`,
   matching halfspace carriers and facet nerves, proving Dehn--Sommerville symmetry
   `h_{n - i}(P) = h_i(P)` via generic linear functionals, and identifying
   `H(A^*(T_P), 1) = h_1(P) = m + 1 - n`.

All proofs use standard Lean axioms only.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace PaperLib.Convex
open PaperLib _root_.Convex

namespace SimplePolytopeType
open _root_.Convex.SimplePolytopeType
/-! ### Part A: Degree-1 annihilator, Lefschetz injectivity, and exact Hilbert functions -/

section DegreeOneAnnihilator

private lemma degree_eq_of_isHomogeneous {N d : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous d) {α : Fin N →₀ ℕ} (hα : P.coeff α ≠ 0) : α.degree = d := by
  rw [Finsupp.degree_eq_weight_one]; exact hP hα

private lemma eval_aeval_eq {M N : ℕ} (h : Fin N → ℝ) (f : Fin M → MvPolynomial (Fin N) ℝ)
    (Q : MvPolynomial (Fin M) ℝ) :
    MvPolynomial.eval h (MvPolynomial.aeval f Q) =
      MvPolynomial.eval (fun k ↦ MvPolynomial.eval h (f k)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P k hP => simp [hP]

private lemma finsupp_eq_zero_of_degree_eq_zero {N : ℕ} {α : Fin N →₀ ℕ} (h : α.degree = 0) :
    α = 0 := by
  ext i; simp only [FunLike.coe_zero, Pi.zero_apply]
  have hle : α i ≤ α.degree := by
    rw [Finsupp.degree_apply]
    by_cases hi : i ∈ α.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    · simp [Finsupp.notMem_support_iff.mp hi]
  omega

private lemma eq_C_constantCoeff_of_isHomogeneous_zero {N : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous 0) : P = MvPolynomial.C (MvPolynomial.constantCoeff P) := by
  ext α
  by_cases hα : α = 0
  · subst hα; simp [MvPolynomial.constantCoeff_eq]
  · rw [MvPolynomial.coeff_C, ite_eq_right hα]
    by_contra hne
    exact hα (finsupp_eq_zero_of_degree_eq_zero (degree_eq_of_isHomogeneous hP hne))

private lemma eq_linear_comb_of_isHomogeneous_one {N : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous 1) :
    P = ∑ i : Fin N, P.coeff (Finsupp.single i 1) • MvPolynomial.X i := by
  ext e; rw [MvPolynomial.coeff_sum]
  by_cases h1 : e.degree = 1
  · obtain ⟨i, hi⟩ : ∃ i : Fin N, e = Finsupp.single i 1 := by
      have hne : e.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h; simp [h] at h1
      obtain ⟨i, hi⟩ := hne
      have hi1 : e i = 1 := by
        have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        have := Finset.single_le_sum (f := fun k ↦ e k) (fun _ _ ↦ Nat.zero_le _) hi
        rw [Finsupp.degree_apply] at h1; omega
      refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hi1]
      · rw [Finsupp.single_eq_of_ne hji]; by_contra hj0
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ e k)
          (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr
            (Finsupp.mem_support_iff.mpr hj0)⟩) (fun _ _ _ ↦ Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hji), ← Finsupp.degree_apply] at hle
        have := Nat.one_le_iff_ne_zero.mpr hj0; omega
    subst hi; rw [Finset.sum_eq_single i]
    · simp [MvPolynomial.coeff_X]
    · intro j _ hji; simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hji.symm]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · rw [show P.coeff e = 0 by by_contra hne; exact h1 (degree_eq_of_isHomogeneous hP hne)]
    exact (Finset.sum_eq_zero fun i _ ↦ by
      have hne : e ≠ Finsupp.single i 1 := fun heq ↦ by
        rw [heq] at h1; simp [Finsupp.degree_single] at h1
      simp [MvPolynomial.coeff_X, hne]).symm

private lemma polyDiffOp_linearSum_apply {N : ℕ} (v : Fin N → ℝ) (P : MvPolynomial (Fin N) ℝ) :
    polyDiffOp (∑ i : Fin N, v i • MvPolynomial.X i) P =
      ∑ i : Fin N, v i • MvPolynomial.pderiv i P := by
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, polyDiffOp_X]; rfl

private lemma pderiv_polyDiffOp_comm {N : ℕ} (i : Fin N) (A P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.pderiv i (polyDiffOp A P) = polyDiffOp A (MvPolynomial.pderiv i P) := by
  have h1 : MvPolynomial.pderiv i (polyDiffOp A P) =
      (polyDiffOp (MvPolynomial.X i) * polyDiffOp A) P := by
    rw [mul_apply_eq_comp, polyDiffOp_X]; rfl
  have h2 : polyDiffOp A (MvPolynomial.pderiv i P) =
      (polyDiffOp A * polyDiffOp (MvPolynomial.X i)) P := by
    rw [mul_apply_eq_comp, polyDiffOp_X]; rfl
  rw [h1, h2, ← polyDiffOp_mul, ← polyDiffOp_mul, mul_comm]

private lemma polyDiffOp_linearSum_mul {N : ℕ} (v : Fin N → ℝ) (P Q : MvPolynomial (Fin N) ℝ) :
    polyDiffOp (∑ i : Fin N, v i • MvPolynomial.X i) (P * Q) =
      P * polyDiffOp (∑ i : Fin N, v i • MvPolynomial.X i) Q +
        polyDiffOp (∑ i : Fin N, v i • MvPolynomial.X i) P * Q := by
  simp only [polyDiffOp_linearSum_apply, Derivation.leibniz, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [smul_eq_mul, MvPolynomial.smul_eq_C_mul]; ring

private lemma polyDiffOp_linearSum_X {N : ℕ} (v : Fin N → ℝ) (k : Fin N) :
    polyDiffOp (∑ i : Fin N, v i • MvPolynomial.X i) (MvPolynomial.X k) = MvPolynomial.C (v k) := by
  rw [polyDiffOp_linearSum_apply, Finset.sum_eq_single k]
  · simp [MvPolynomial.smul_eq_C_mul]
  · intro i _ hik; rw [MvPolynomial.pderiv_X_of_ne hik.symm, smul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma polyDiffOp_linearSum_linearFormOfLM {N M : ℕ}
    (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (x : Fin N → ℝ) (k : Fin M) :
    polyDiffOp (∑ i : Fin N, x i • MvPolynomial.X i) (linearFormOfLM L k) =
      MvPolynomial.C (L x k) := by
  rw [polyDiffOp_linearSum_apply]
  simp_rw [pderiv_linearFormOfLM, MvPolynomial.smul_eq_C_mul, ← map_mul, ← map_sum]
  congr 1
  have hx : x = ∑ i : Fin N, x i • Pi.single i (1 : ℝ) := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  conv_rhs => rw [hx, map_sum]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by simp [map_smul]

/-- Chain rule for directional polynomial differentiation under a linear substitution
`MvPolynomial.aeval (linearFormOfLM L)`. -/
private lemma polyDiffOp_linearSum_aeval_linearFormOfLM {N M : ℕ}
    (L : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (x : Fin N → ℝ) (Q : MvPolynomial (Fin M) ℝ) :
    polyDiffOp (∑ i : Fin N, x i • MvPolynomial.X i)
        (MvPolynomial.aeval (linearFormOfLM L) Q) =
      MvPolynomial.aeval (linearFormOfLM L)
        (polyDiffOp (∑ k : Fin M, L x k • MvPolynomial.X k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
      polyDiffOp_linearSum_apply, polyDiffOp_linearSum_apply]
    simp
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    rw [map_mul, MvPolynomial.aeval_X, polyDiffOp_linearSum_mul, hP,
      polyDiffOp_linearSum_linearFormOfLM, polyDiffOp_linearSum_mul, polyDiffOp_linearSum_X,
      map_add, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]

private lemma surjective_facetHeightMap {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    (i : Fin N) : Function.Surjective (T.facetHeightMap hn i) := by
  classical
  intro y
  let h : Fin N → ℝ := fun j ↦
    if hj : ∃ l : Fin (T.neighborCount i), T.neighborIdx i l = j then
      T.facetNormalScale i hj.choose * y hj.choose
    else 0
  refine ⟨h, funext fun l ↦ ?_⟩
  have hi : h i = 0 :=
    dite_eq_right_iff.mpr fun ⟨l', hl'⟩ ↦ absurd hl' (T.neighborIdx_ne i l')
  have hl : h (T.neighborIdx i l) = T.facetNormalScale i l * y l := by
    have hex : ∃ l' : Fin (T.neighborCount i), T.neighborIdx i l' = T.neighborIdx i l := ⟨l, rfl⟩
    simp only [h, hex, ↓reduceDIte]
    have hch : hex.choose = l := T.neighborIdx_injective i hex.choose_spec
    rw [hch]
  rw [T.facetHeightMap_apply hn i h l, hl, hi, zero_mul, sub_zero,
    inv_mul_cancel_left₀ (T.facetNormalScale_pos i l).ne']

private lemma mem_translationSubspace_of_polyDiffOp_linearSum_eq_zero :
    ∀ (k : ℕ) {N : ℕ} (T : SimplePolytopeType (k + 2) N),
      T.cone.Nonempty → ∀ {x : Fin N → ℝ},
      polyDiffOp (∑ i : Fin N, x i • MvPolynomial.X i) (volumePoly T) = 0 →
      x ∈ translationSubspace T.normals
  | 0, _, T, hne, x, hx => by
    refine T.mem_translationSubspace_of_forall_edgeLengthLM hne fun i ↦ ?_
    have hp : polyDiffOp (∑ j, x j • MvPolynomial.X j)
        (MvPolynomial.pderiv i (volumePoly T)) = 0 := by
      rw [← pderiv_polyDiffOp_comm, hx, map_zero]
    rw [(pderiv_volumePoly T) (le_refl 2) hne i, polyDiffOp_linearSum_aeval_linearFormOfLM,
      volumePoly_one, map_sum] at hp
    have hsum : ∑ l : Fin (T.neighborCount i),
        polyDiffOp (∑ k', T.facetHeightMap (le_refl 2) i x k' • MvPolynomial.X k')
          (MvPolynomial.X l) = MvPolynomial.C (T.edgeLengthLM i x) := by
      simp_rw [polyDiffOp_linearSum_X, ← map_sum, ← T.edgeLengthLM_apply i x]
    rw [hsum, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, mul_one] at hp
    exact MvPolynomial.C_injective _ _ (by simpa using hp)
  | k + 1, _, T, hne, x, hx => by
    have hn : 2 ≤ k + 3 := by omega
    refine T.mem_translationSubspace_of_forall_facetHeightMap_ge_two hn hne fun i ↦ ?_
    obtain ⟨h₀, hh₀⟩ := hne
    have hne_f : (T.facetType hn i).cone.Nonempty := ⟨_, T.facetHeightMap_mem_cone hn i hh₀⟩
    have hp : MvPolynomial.aeval (linearFormOfLM (T.facetHeightMap hn i))
        (polyDiffOp (∑ l, T.facetHeightMap hn i x l • MvPolynomial.X l)
          (volumePoly (T.facetType hn i))) = 0 := by
      rw [← polyDiffOp_linearSum_aeval_linearFormOfLM, ← (pderiv_volumePoly T) hn ⟨h₀, hh₀⟩ i,
        ← pderiv_polyDiffOp_comm, hx, map_zero]
    have hzero : polyDiffOp (∑ l, T.facetHeightMap hn i x l • MvPolynomial.X l)
        (volumePoly (T.facetType hn i)) = 0 := by
      refine mvPolynomial_eq_zero_of_eval_eq_zero_on_open isOpen_univ Set.univ_nonempty
        fun y _ ↦ ?_
      obtain ⟨h, rfl⟩ := (surjective_facetHeightMap T) hn i y
      have hev := congrArg (MvPolynomial.eval h) hp
      have hfn : (fun k' ↦ MvPolynomial.eval h (linearFormOfLM (T.facetHeightMap hn i) k')) =
          T.facetHeightMap hn i h := funext fun k' ↦ eval_linearFormOfLM _ k' h
      rw [eval_aeval_eq, hfn, map_zero] at hev
      exact hev
    exact mem_translationSubspace_of_polyDiffOp_linearSum_eq_zero k (T.facetType hn i) hne_f hzero

private lemma eval_polyDiffOp_linearSum {N d : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hP : P.IsHomogeneous d) (h : Fin N → ℝ) :
    MvPolynomial.eval h (polyDiffOp (∑ i : Fin N, h i • MvPolynomial.X i) P) =
      (d : ℝ) * MvPolynomial.eval h P := by
  rw [polyDiffOp_linearSum_apply, map_sum]
  have h2 : ∑ i : Fin N, MvPolynomial.eval h (h i • MvPolynomial.pderiv i P) =
      MvPolynomial.eval h (∑ i : Fin N, MvPolynomial.X i * MvPolynomial.pderiv i P) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [MvPolynomial.smul_eq_C_mul]
  rw [h2, hP.sum_X_mul_pderiv, map_nsmul, nsmul_eq_mul]

private lemma polyDiffOp_linearSum_volumePoly_ne_zero {n N : ℕ} (T : SimplePolytopeType n N)
    (hn : 2 ≤ n) {h : Fin N → ℝ} (hh : h ∈ T.cone) :
    polyDiffOp (∑ i : Fin N, h i • MvPolynomial.X i) (volumePoly T) ≠ 0 := by
  intro hzero
  have hvol_pos : 0 < volume.real (halfspacePolytope T.normals h) :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hh.2.2).trans_le (measure_mono interior_subset)).ne'
      (T.isCompact_halfspacePolytope hh).measure_lt_top.ne
  have hev := eval_polyDiffOp_linearSum (isHomogeneous_volumePoly T) h
  rw [hzero, map_zero, (eval_volumePoly_eq_volume_real T) hn hh] at hev
  have hpos : 0 < (n : ℝ) * volume.real (halfspacePolytope T.normals h) :=
    mul_pos (Nat.cast_pos.mpr (by omega : 0 < n)) hvol_pos
  linarith

/-- In degree `1`, the annihilator ideal `T.polytopeAnnIdeal` coincides exactly with the
translation subspace `translationSubspace T.normals`. -/
theorem supportLinearForm_mem_polytopeAnnIdeal_iff {n m : ℕ}
    (T : SimplePolytopeType n (m + 1)) (hn : 2 ≤ n) (hne : T.cone.Nonempty)
    (x : Fin (m + 1) → ℝ) :
    supportLinearForm x ∈ (polytopeAnnIdeal T) ↔ x ∈ translationSubspace T.normals := by
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [(mem_polytopeAnnIdeal_iff T), supportLinearForm_def] at hx
    exact mem_translationSubspace_of_polyDiffOp_linearSum_eq_zero k T hne hx
  · intro hx
    obtain ⟨v, hv⟩ := mem_translationSubspace_iff.mp hx
    have heq : supportLinearForm x =
        ∑ i : Fin (m + 1), ⟪v, T.normals i⟫ • MvPolynomial.X i := by
      rw [supportLinearForm_def]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
    rw [heq]
    exact (translationForm_mem_polytopeAnnIdeal T) hn hne v

/-- Any support vector `h ∈ T.cone` does not lie in `translationSubspace T.normals`. -/
theorem notMem_translationSubspace_of_mem_cone {n N : ℕ} (T : SimplePolytopeType n N) (hn : 2 ≤ n)
    {h : Fin N → ℝ} (hh : h ∈ T.cone) : h ∉ translationSubspace T.normals := by
  intro hmem
  obtain ⟨v, hv⟩ := mem_translationSubspace_iff.mp hmem
  apply (polyDiffOp_linearSum_volumePoly_ne_zero T) hn hh
  have heq : (∑ i : Fin N, h i • (MvPolynomial.X i : MvPolynomial (Fin N) ℝ)) =
      ∑ i : Fin N, ⟪v, T.normals i⟫ • MvPolynomial.X i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hv i]
  rw [heq]
  exact (mem_polytopeAnnIdeal_iff T).mp ((translationForm_mem_polytopeAnnIdeal T) hn ⟨h, hh⟩ v)

/-- For `2 ≤ n` and `h ∈ T.cone`, the linear form `supportLinearForm h` is nonzero in the
polytope algebra `A^*(T)`. -/
theorem supportLinearForm_notMem_polytopeAnnIdeal_of_mem_cone {n m : ℕ}
    (T : SimplePolytopeType n (m + 1)) (hn : 2 ≤ n) {h : Fin (m + 1) → ℝ} (hh : h ∈ T.cone) :
    supportLinearForm h ∉ (polytopeAnnIdeal T) := fun hmem ↦
  (polyDiffOp_linearSum_volumePoly_ne_zero T) hn hh
    (by rw [← supportLinearForm_def]; exact (mem_polytopeAnnIdeal_iff T).mp hmem)

/-- The translation subspace of facet normals of any `SimplePolytopeType n N` has dimension `n`. -/
theorem finrank_translationSubspace_eq {n N : ℕ} (T : SimplePolytopeType n N) :
    Module.finrank ℝ (translationSubspace T.normals) = n := by
  obtain ⟨I, hI⟩ := T.vertices_nonempty
  have hinj : Function.Injective (translationVecLM T.normals) := fun v₁ v₂ hv ↦ by
    have h1 := T.vertexPoint_translationVecLM hI v₁
    have h2 := T.vertexPoint_translationVecLM hI v₂
    rw [hv] at h1; exact h1.symm.trans h2
  rw [translationSubspace_def, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

private noncomputable def supportLinearFormEquiv (m : ℕ) :
    (Fin (m + 1) → ℝ) ≃ₗ[ℝ] MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ 1 where
  toFun x := ⟨supportLinearForm x, isHomogeneous_supportLinearForm x⟩
  map_add' x y := Subtype.ext <| by
    change supportLinearForm (x + y) = supportLinearForm x + supportLinearForm y
    simp only [supportLinearForm_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := Subtype.ext <| by
    change supportLinearForm (c • x) = c • supportLinearForm x
    simp only [supportLinearForm_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  invFun P i := P.val.coeff (Finsupp.single i 1)
  left_inv x := funext fun i ↦ by
    change (supportLinearForm x).coeff (Finsupp.single i 1) = x i
    rw [supportLinearForm_def, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · simp [MvPolynomial.coeff_X]
    · intro j _ hji; simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  right_inv P := Subtype.ext <| (eq_linear_comb_of_isHomogeneous_one P.property).symm

/-- **Exact degree-1 Hilbert function** of McMullen's polytope algebra: for `2 ≤ n` and
`T.cone.Nonempty`, `H(A^*(T), 1) = m + 1 - n`. -/
theorem hilbertFun_polytopeAnnIdeal_one {n m : ℕ} (T : SimplePolytopeType n (m + 1)) (hn : 2 ≤ n)
    (hne : T.cone.Nonempty) :
    MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) 1 = m + 1 - n := by
  let H1 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ 1
  let I1 := ((polytopeAnnIdeal T).restrictScalars ℝ).comap H1.subtype
  let e : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] H1 := supportLinearFormEquiv m
  have hmap : Submodule.map e.toLinearMap (translationSubspace T.normals) = I1 := by
    ext ⟨P, hP⟩
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, I1, Submodule.mem_comap,
      Submodule.restrictScalars_mem, Submodule.coe_subtype]
    constructor
    · rintro ⟨x, hx, heq⟩
      have hPx : P = supportLinearForm x := (congrArg Subtype.val heq).symm
      rw [hPx]
      exact ((supportLinearForm_mem_polytopeAnnIdeal_iff T) hn hne x).mpr hx
    · intro hPmem
      refine ⟨e.symm ⟨P, hP⟩, ?_, e.apply_symm_apply ⟨P, hP⟩⟩
      rw [← (supportLinearForm_mem_polytopeAnnIdeal_iff T) hn hne]
      have heq : supportLinearForm (e.symm ⟨P, hP⟩) = P :=
        congrArg Subtype.val (e.apply_symm_apply ⟨P, hP⟩)
      rwa [heq]
  let qEquiv : ((Fin (m + 1) → ℝ) ⧸ translationSubspace T.normals) ≃ₗ[ℝ]
      homogeneousQuotient m (polytopeAnnIdeal T) 1 :=
    Submodule.Quotient.equiv (translationSubspace T.normals) I1 e hmap
  have hadd := Submodule.finrank_quotient_add_finrank (translationSubspace T.normals)
  rw [(finrank_translationSubspace_eq T), Module.finrank_fin_fun] at hadd
  change Module.finrank ℝ (homogeneousQuotient m (polytopeAnnIdeal T) 1) = m + 1 - n
  rw [← qEquiv.finrank_eq]
  omega

/-- **Exact codimension-1 Hilbert function** of McMullen's polytope algebra by Poincaré duality:
`H(A^*(T), n - 1) = m + 1 - n`. -/
theorem hilbertFun_polytopeAnnIdeal_sub_one {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) :
    MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal T) (n - 1) = m + 1 - n := by
  rw [← (hilbertFun_polytopeAnnIdeal_symm T) (by omega : 1 ≤ n)]
  exact (hilbertFun_polytopeAnnIdeal_one T) hn hne

/-- **Degree-0 Lefschetz injectivity**: for `2 ≤ n` and `h ∈ T.cone`, multiplication by
`supportLinearForm h` from `A^0(T)` to `A^1(T)` is injective. -/
theorem injective_lefschetzMulMap_zero {n m : ℕ} (T : SimplePolytopeType n (m + 1)) (hn : 2 ≤ n)
    {h : Fin (m + 1) → ℝ} (hh : h ∈ T.cone) :
    Function.Injective ((lefschetzMulMap T) h 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [lefschetzMulMap_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.restrictScalars_mem, Submodule.coe_subtype, (mem_polytopeAnnIdeal_iff T)] at hx
  dsimp only at hx
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.restrictScalars_mem,
    Submodule.coe_subtype, (mem_polytopeAnnIdeal_iff T)]
  have hPC := eq_C_constantCoeff_of_isHomogeneous_zero P.property
  have hL_ne : polyDiffOp (supportLinearForm h) (volumePoly T) ≠ 0 := fun h0 ↦
    (supportLinearForm_notMem_polytopeAnnIdeal_of_mem_cone T) hn hh
      ((mem_polytopeAnnIdeal_iff T).mpr h0)
  rw [hPC, mul_comm, map_mul, mul_apply_eq_comp, polyDiffOp_C, LinearMap.smul_apply] at hx
  have hc0 : MvPolynomial.constantCoeff P.val = 0 := (smul_eq_zero_iff_left hL_ne).mp hx
  rw [hPC, hc0, map_zero, map_zero, LinearMap.zero_apply]

/-- For `2 ≤ n` and `T.cone.Nonempty`, the degree-`0` Hilbert function of the reduced polytope
algebra `A^*(T) / (L_h)` equals `1`. -/
theorem hilbertFun_reducedPolytopeIdeal_zero {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (hn : 2 ≤ n) (hne : T.cone.Nonempty) (h : Fin (m + 1) → ℝ) :
    MvPolynomial.hilbertFun ℝ m ((reducedPolytopeIdeal T) h) 0 = 1 := by
  let H0 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) ℝ 0
  let φ : H0 →ₗ[ℝ] ℝ :=
    { toFun := fun P ↦ MvPolynomial.constantCoeff P.val
      map_add' := fun P Q ↦ map_add MvPolynomial.constantCoeff P.val Q.val
      map_smul' := fun c P ↦ by simp [MvPolynomial.smul_eq_C_mul] }
  have hker : LinearMap.ker φ =
      (((reducedPolytopeIdeal T) h).restrictScalars ℝ).comap H0.subtype := by
    ext ⟨P, hP⟩
    have hPC := eq_C_constantCoeff_of_isHomogeneous_zero hP
    simp only [φ, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mem_comap,
      Submodule.restrictScalars_mem, Submodule.coe_subtype]
    refine ⟨fun h0 ↦ by rw [hPC, h0, map_zero]; exact Ideal.zero_mem _, fun hmem ↦ ?_⟩
    obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨C, rfl⟩ := Ideal.mem_span_singleton.mp hB
    have h0L : MvPolynomial.homogeneousComponent 0 (supportLinearForm h * C) = 0 := by
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent,
        show (0 : MvPolynomial (Fin (m + 1)) ℝ).coeff e = 0 by simp]
      split_ifs with he
      · rw [finsupp_eq_zero_of_degree_eq_zero he, ← MvPolynomial.constantCoeff_eq, map_mul,
          supportLinearForm_def, map_sum,
          Finset.sum_eq_zero fun i _ ↦ by simp [MvPolynomial.smul_eq_C_mul], zero_mul]
      · rfl
    have hP_mem : P ∈ (polytopeAnnIdeal T) := by
      rw [← MvPolynomial.homogeneousComponent_eq_self hP, ← hAB, map_add, h0L, add_zero]
      exact MvPolynomial.homogeneousComponent_mem_of_mem (isHomogeneous_polytopeAnnIdeal T) hA 0
    rw [mem_polytopeAnnIdeal_iff, hPC, polyDiffOp_C, LinearMap.smul_apply] at hP_mem
    exact (smul_eq_zero_iff_left ((volumePoly_ne_zero T) hn hne)).mp hP_mem
  have hsurj : Function.Surjective φ := fun r ↦
    ⟨⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩, by simp [φ]⟩
  let e : homogeneousQuotient m ((reducedPolytopeIdeal T) h) 0 ≃ₗ[ℝ] ℝ :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearEquiv.ofBijective (Submodule.liftQ _ φ le_rfl)
        ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
          fun w ↦ let ⟨v, hv⟩ := hsurj w; ⟨Submodule.Quotient.mk v, hv⟩⟩)
  change Module.finrank ℝ (homogeneousQuotient m ((reducedPolytopeIdeal T) h) 0) = 1
  rw [e.finrank_eq, Module.finrank_self]

/-- **Exact `g_1` value**: for `2 ≤ n` and `h ∈ T.cone`, the degree-`1` Hilbert function of the
reduced polytope algebra `A^*(T) / (L_h)` equals `m - n`. -/
theorem hilbertFun_reducedPolytopeIdeal_one {n m : ℕ} (T : SimplePolytopeType n (m + 1))
    (hn : 2 ≤ n) {h : Fin (m + 1) → ℝ} (hh : h ∈ T.cone) :
    MvPolynomial.hilbertFun ℝ m ((reducedPolytopeIdeal T) h) 1 = m - n := by
  rw [(hilbertFun_reducedPolytopeIdeal_eq_sub_of_injective T) h
      ((injective_lefschetzMulMap_zero T) hn hh),
    (hilbertFun_polytopeAnnIdeal_one T) hn ⟨h, hh⟩,
    (hilbertFun_polytopeAnnIdeal_zero_eq_one T) ((volumePoly_ne_zero T) hn ⟨h, hh⟩)]
  omega

end DegreeOneAnnihilator

end SimplePolytopeType

end PaperLib.Convex

/-! ### Part B: Canonical bridge from `GeomHPolytope` to `Convex.SimplePolytopeType` -/

namespace PaperLib.GeomHPolytope
open PaperLib _root_.GeomHPolytope PaperLib.Convex PaperLib.Convex.SimplePolytopeType

section SimplePolytopeBridge

open scoped Matrix

private lemma inner_equiv_symm_eq_dotProduct {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (v : Fin n → ℝ) :
    ⟪x, (WithLp.equiv 2 (Fin n → ℝ)).symm v⟫ = v ⬝ᵥ WithLp.equiv 2 (Fin n → ℝ) x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, WithLp.equiv]

private lemma normal_equiv_symm_ne_zero {n N : ℕ} {P : GeomHPolytope (Fin N) n}
    (hP : P.IsCompactSimpleHPolytope) (i : Fin N) :
    (WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i) ≠ 0 := fun h0 ↦
  hP.normal_ne_zero i (by simpa using congrArg (WithLp.equiv 2 (Fin n → ℝ)) h0)

/-- Canonical `Convex.SimplePolytopeType n N` constructed from a compact simple facet
`H`-polytope `P : GeomHPolytope (Fin N) n` by normalizing each outer normal to unit Euclidean
length and taking all `n`-element nonempty vertex facet sets. -/
noncomputable def toSimplePolytopeType {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) : Convex.SimplePolytopeType n N where
  normals i :=
    (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)‖)⁻¹ •
      (WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)
  norm_normals i := by
    have hpos : 0 < ‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)‖ :=
      norm_pos_iff.mpr (normal_equiv_symm_ne_zero hP i)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  vertices := by
    classical exact Finset.univ.filter fun σ : Finset (Fin N) ↦ σ.card = n ∧ (P.faceSet σ).Nonempty
  vertices_nonempty := by
    classical
    obtain ⟨w, hw⟩ := hP.vertices_nonempty
    obtain ⟨hw_car, hw_card⟩ := mem_vertices_iff.mp hw
    exact ⟨P.activeFacets w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_card,
      ⟨w, (subset_activeFacets_iff_mem_faceSet hw_car).mp Finset.Subset.rfl⟩⟩⟩
  card_vertex I hI := by classical exact (Finset.mem_filter.mp hI).2.1
  linIndep_vertex I hI := by
    classical
    let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
    have hli_e : LinearIndependent ℝ (fun i : I ↦
        (WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i.val)) :=
      (hP.geomSimple I (Finset.mem_filter.mp hI).2.2).map' e.toLinearMap e.ker
    have hunit : ∀ i : I, IsUnit (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i.val)‖)⁻¹ :=
      fun i ↦ (inv_ne_zero (norm_ne_zero_iff.mpr (normal_equiv_symm_ne_zero hP i.val))).isUnit
    convert hli_e.units_smul (fun i ↦ (hunit i).unit) using 1
    funext i; simp [Units.smul_def, IsUnit.unit_spec]
  incident_facet i := by
    classical
    obtain ⟨x, hxP, hact⟩ := hP.irredundant i
    obtain ⟨w, hwv, _, hsub⟩ := hP.exists_vertex_superset
      ⟨x, (subset_activeFacets_iff_mem_faceSet hxP).mp (by rw [hact])⟩
    obtain ⟨hw_car, hw_card⟩ := mem_vertices_iff.mp hwv
    exact ⟨P.activeFacets w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_card,
      ⟨w, (subset_activeFacets_iff_mem_faceSet hw_car).mp Finset.Subset.rfl⟩⟩,
      hsub (Finset.mem_singleton_self i)⟩

theorem toSimplePolytopeType_normals {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) (i : Fin N) :
    ((toSimplePolytopeType P) hP).normals i =
      (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)‖)⁻¹ •
        (WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i) := by rfl

@[simp, grind =]
theorem mem_toSimplePolytopeType_vertices_iff {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) {I : Finset (Fin N)} :
    I ∈ ((toSimplePolytopeType P) hP).vertices ↔ I.card = n ∧ (P.faceSet I).Nonempty := by
  classical simp [toSimplePolytopeType]

/-- The rescaled support-height vector associated with `P : GeomHPolytope (Fin N) n` in the unit
normal normalization of `P.toSimplePolytopeType hP`. -/
noncomputable def toSimplePolytopeSupport {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (_hP : P.IsCompactSimpleHPolytope) : Fin N → ℝ :=
  fun i ↦ (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)‖)⁻¹ * P.bound i

theorem toSimplePolytopeSupport_def {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) :
    (toSimplePolytopeSupport P) hP =
      fun i ↦ (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)‖)⁻¹ * P.bound i := by rfl

@[simp, grind =]
theorem toSimplePolytopeSupport_apply {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) (i : Fin N) :
    (toSimplePolytopeSupport P) hP i =
      (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)‖)⁻¹ * P.bound i := by rfl

private lemma inv_norm_pos {n N : ℕ} {P : GeomHPolytope (Fin N) n}
    (hP : P.IsCompactSimpleHPolytope) (i : Fin N) :
    0 < (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)‖)⁻¹ :=
  inv_pos.mpr (norm_pos_iff.mpr (normal_equiv_symm_ne_zero hP i))

private lemma inner_toSimplePolytopeType_normals {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    ⟪x, ((toSimplePolytopeType P) hP).normals i⟫ =
      (‖(WithLp.equiv 2 (Fin n → ℝ)).symm (P.normal i)‖)⁻¹ *
        (P.normal i ⬝ᵥ WithLp.equiv 2 (Fin n → ℝ) x) := by
  rw [toSimplePolytopeType_normals, real_inner_smul_right, inner_equiv_symm_eq_dotProduct]

/-- The Euclidean halfspace polytope of `P.toSimplePolytopeType hP` at
`P.toSimplePolytopeSupport hP` maps bijectively under `WithLp.equiv 2` onto `P.carrier`. -/
theorem image_halfspacePolytope_toSimplePolytopeType {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) :
    (WithLp.equiv 2 (Fin n → ℝ)) ''
        Convex.halfspacePolytope ((toSimplePolytopeType P) hP).normals
          ((toSimplePolytopeSupport P) hP) =
      P.carrier := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine mem_carrier_iff.mpr fun i ↦ ?_
    have hle := hx i
    rw [inner_toSimplePolytopeType_normals, toSimplePolytopeSupport_apply,
      mul_le_mul_iff_right₀ (inv_norm_pos hP i)] at hle
    exact hle
  · intro hy
    refine ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm y, fun i ↦ ?_, (WithLp.equiv 2 _).apply_symm_apply y⟩
    rw [inner_toSimplePolytopeType_normals, toSimplePolytopeSupport_apply,
      (WithLp.equiv 2 _).apply_symm_apply y, mul_le_mul_iff_right₀ (inv_norm_pos hP i)]
    exact mem_carrier_iff.mp hy i

private lemma symm_image_carrier_eq_halfspacePolytope {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) :
    (WithLp.equiv 2 (Fin n → ℝ)).symm '' P.carrier =
      Convex.halfspacePolytope ((toSimplePolytopeType P) hP).normals
        ((toSimplePolytopeSupport P) hP) := by
  rw [← (image_halfspacePolytope_toSimplePolytopeType P) hP, Set.image_image]
  simp

/-- The rescaled support vector `P.toSimplePolytopeSupport hP` belongs to the open realization
cone `(P.toSimplePolytopeType hP).cone`. -/
theorem toSimplePolytopeSupport_mem_cone {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) :
    (toSimplePolytopeSupport P) hP ∈ ((toSimplePolytopeType P) hP).cone := by
  let T := (toSimplePolytopeType P) hP
  let h := (toSimplePolytopeSupport P) hP
  have hv_eq : ∀ I (hI : I ∈ T.vertices),
      ∃ w ∈ P.vertices, P.activeFacets w = I ∧
        T.vertexPoint I h = (WithLp.equiv 2 (Fin n → ℝ)).symm w := fun I hI ↦ by
    obtain ⟨hcard, hne⟩ := ((mem_toSimplePolytopeType_vertices_iff P) hP).mp hI
    obtain ⟨w, hwv, hfw, hact⟩ := hP.faceSet_eq_singleton hne hcard
    have hw_face : w ∈ P.faceSet I := hfw ▸ Set.mem_singleton w
    refine ⟨w, hwv, hact, (T.eq_vertexPoint_of_inner_eq hI fun i hi ↦ ?_).symm⟩
    dsimp only [T, h]
    rw [inner_toSimplePolytopeType_normals, toSimplePolytopeSupport_apply,
      (WithLp.equiv 2 _).apply_symm_apply w, (mem_faceSet_iff.mp hw_face).2 i hi]
  refine ⟨?_, ?_, ?_⟩
  · intro I hI j hj
    obtain ⟨w, hwv, hact, hw_eq⟩ := hv_eq I hI
    obtain ⟨hw_car, _⟩ := mem_vertices_iff.mp hwv
    rw [hw_eq, inner_toSimplePolytopeType_normals, toSimplePolytopeSupport_apply,
      (WithLp.equiv 2 _).apply_symm_apply w, mul_lt_mul_iff_right₀ (inv_norm_pos hP j)]
    refine (mem_carrier_iff.mp hw_car j).lt_of_ne fun heq ↦ hj ?_
    rw [← hact, mem_activeFacets_iff]; exact heq
  · have hverts : (fun I ↦ T.vertexPoint I h) '' (T.vertices : Set (Finset (Fin N))) =
        (WithLp.equiv 2 (Fin n → ℝ)).symm '' P.vertices := by
      ext x
      constructor
      · rintro ⟨I, hI, rfl⟩
        obtain ⟨w, hwv, _, hw_eq⟩ := hv_eq I hI
        exact ⟨w, hwv, hw_eq.symm⟩
      · rintro ⟨w, hwv, rfl⟩
        obtain ⟨hw_car, hw_card⟩ := mem_vertices_iff.mp hwv
        have hI : P.activeFacets w ∈ T.vertices :=
          ((mem_toSimplePolytopeType_vertices_iff P) hP).mpr
            ⟨hw_card, ⟨w, (subset_activeFacets_iff_mem_faceSet hw_car).mp Finset.Subset.rfl⟩⟩
        refine ⟨P.activeFacets w, hI, (T.eq_vertexPoint_of_inner_eq hI fun i hi ↦ ?_).symm⟩
        dsimp only [T, h]
        rw [inner_toSimplePolytopeType_normals, toSimplePolytopeSupport_apply,
          (WithLp.equiv 2 _).apply_symm_apply w, mem_activeFacets_iff.mp hi]
    rw [← (symm_image_carrier_eq_halfspacePolytope P) hP, hverts, hP.carrier_eq_convexHull_vertices]
    exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.image_convexHull P.vertices)
  · obtain ⟨x₀, hx₀⟩ := hP.interior_nonempty
    refine ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm x₀,
      T.mem_interior_halfspacePolytope_iff.mpr fun i ↦ ?_⟩
    dsimp only [T, h]
    rw [inner_toSimplePolytopeType_normals, toSimplePolytopeSupport_apply,
      (WithLp.equiv 2 _).apply_symm_apply x₀, mul_lt_mul_iff_right₀ (inv_norm_pos hP i)]
    exact mem_strictInterior_iff.mp hx₀ i

/-- Agreement of the geometric facet nerve `P.geomNerve` with faces of
`(P.toSimplePolytopeType hP).vertices`. -/
theorem mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices {n N : ℕ}
    (P : GeomHPolytope (Fin N) n) (hP : P.IsCompactSimpleHPolytope) (σ : Finset (Fin N)) :
    σ ∈ P.geomNerve ↔ ∃ I ∈ ((toSimplePolytopeType P) hP).vertices, σ ⊆ I := by
  rw [mem_geomNerve_iff]
  constructor
  · intro hσ
    obtain ⟨w, hwv, _, hsub⟩ := hP.exists_vertex_superset hσ
    obtain ⟨hw_car, hw_card⟩ := mem_vertices_iff.mp hwv
    exact ⟨P.activeFacets w, ((mem_toSimplePolytopeType_vertices_iff P) hP).mpr
      ⟨hw_card, ⟨w, (subset_activeFacets_iff_mem_faceSet hw_car).mp Finset.Subset.rfl⟩⟩, hsub⟩
  · rintro ⟨I, hI, hσI⟩
    exact (((mem_toSimplePolytopeType_vertices_iff P) hP).mp hI).2.mono (P.faceSet_anti hσI)

end SimplePolytopeBridge

/-! ### Part B.2: Morse-theoretic Dehn--Sommerville and `h_1` identification -/

section MorseDehnSommerville

private lemma exists_forall_inner_ne_zero {n : ℕ} (S : Finset (EuclideanSpace ℝ (Fin n)))
    (h0 : ∀ v ∈ S, v ≠ 0) : ∃ c : EuclideanSpace ℝ (Fin n), ∀ v ∈ S, ⟪v, c⟫ ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert w s _ ih =>
    obtain ⟨c, hc⟩ := ih fun v hv ↦ h0 v (Finset.mem_insert_of_mem hv)
    by_cases hwc : ⟪w, c⟫ ≠ 0
    · exact ⟨c, fun v hv ↦ (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ hwc) (hc v)⟩
    · push Not at hwc
      have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.mpr (h0 w (Finset.mem_insert_self w s))
      let B : Finset ℝ := (s.filter fun v ↦ ⟪v, w⟫ ≠ 0).image fun v ↦ -⟪v, c⟫ / ⟪v, w⟫
      let t' : ℝ := if hB : B.Nonempty then max 0 (B.max' hB) + 1 else 1
      have ht'_ne : t' ≠ 0 := by
        by_cases hB : B.Nonempty
        · have := le_max_left 0 (B.max' hB); simp only [t', hB, ↓reduceDIte]; linarith
        · simp [t', hB]
      have ht'_not : t' ∉ B := by
        by_cases hB : B.Nonempty
        · intro hm; have h1 := Finset.le_max' B t' hm; have h2 := le_max_right 0 (B.max' hB)
          simp only [t', hB, ↓reduceDIte] at h1; linarith
        · exact fun hm ↦ hB ⟨t', hm⟩
      refine ⟨c + t' • w, fun v hv ↦ ?_⟩
      rw [inner_add_right, real_inner_smul_right]
      rcases Finset.mem_insert.mp hv with rfl | hvs
      · rw [hwc, zero_add]; exact mul_ne_zero ht'_ne hww.ne'
      · by_cases hvw : ⟪v, w⟫ = 0
        · rw [hvw, mul_zero, add_zero]; exact hc v hvs
        · exact fun hsum ↦ ht'_not (Finset.mem_image.mpr
            ⟨v, Finset.mem_filter.mpr ⟨hvs, hvw⟩, by field_simp; linarith⟩)

private lemma exists_pos_mul_lt_of_forall_pos {N : ℕ} {S : Finset (Fin N)} {a s : Fin N → ℝ}
    (hs : ∀ j ∈ S, 0 < s j) : ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ S, ε * a j < s j := by
  by_cases hS : S.Nonempty
  · let M : ℝ := S.sup' hS (fun j ↦ |a j|) + 1
    let δ : ℝ := S.inf' hS s
    have hM : 0 < M := by
      obtain ⟨j₀, hj₀⟩ := hS; linarith [abs_nonneg (a j₀), Finset.le_sup' (fun j ↦ |a j|) hj₀]
    have hδ : 0 < δ := (Finset.lt_inf'_iff hS).mpr hs
    refine ⟨δ / (2 * M), by positivity, fun j hj ↦ ?_⟩
    have h1 : a j ≤ M := by linarith [le_abs_self (a j), Finset.le_sup' (fun j ↦ |a j|) hj]
    have h2 : (δ / (2 * M)) * a j ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp)
    linarith [Finset.inf'_le s hj]
  · exact ⟨1, zero_lt_one, fun j hj ↦ absurd ⟨j, hj⟩ hS⟩

private lemma hPoly_eq_sum_downDeg {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) (c : EuclideanSpace ℝ (Fin n))
    (hc_vert : ∀ I ∈ ((toSimplePolytopeType P) hP).vertices,
      ∀ J ∈ ((toSimplePolytopeType P) hP).vertices, I ≠ J →
        ⟪((toSimplePolytopeType P) hP).vertexPoint I ((toSimplePolytopeSupport P) hP), c⟫ ≠
          ⟪((toSimplePolytopeType P) hP).vertexPoint J ((toSimplePolytopeSupport P) hP), c⟫)
    (hc_edge : ∀ I (hI : I ∈ ((toSimplePolytopeType P) hP).vertices) (i : Fin N) (hi : i ∈ I),
      ⟪(((toSimplePolytopeType P) hP).vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ ≠ 0) :
    let T := (toSimplePolytopeType P) hP
    (CombPolytope.mk n P.geomNerve).hPoly =
      ∑ I ∈ T.vertices.attach,
        Polynomial.X ^ (I.val.attach.filter fun i ↦
          ⟪(T.vertexInnerEquiv I.property).symm (Pi.single i (-1)), c⟫ < 0).card := by
  classical
  let T := (toSimplePolytopeType P) hP; let h := (toSimplePolytopeSupport P) hP
  have hh : h ∈ T.cone := (toSimplePolytopeSupport_mem_cone P) hP
  let down (I : {I // I ∈ T.vertices}) : Finset (Fin N) :=
    I.val.filter fun i ↦
      if hi : i ∈ I.val then ⟪(T.vertexInnerEquiv I.property).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ < 0
      else False
  have hdown_sub : ∀ I : {I // I ∈ T.vertices}, down I ⊆ I.val := fun _ ↦ Finset.filter_subset _ _
  have hdown_card : ∀ I : {I // I ∈ T.vertices},
      (down I).card = (I.val.attach.filter fun i ↦
        ⟪(T.vertexInnerEquiv I.property).symm (Pi.single i (-1)), c⟫ < 0).card := fun I ↦ by
    refine Finset.card_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).1⟩)
      (fun i hi ↦ by
        obtain ⟨hiI, hlt⟩ := Finset.mem_filter.mp hi; simp only [hiI, ↓reduceDIte] at hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hlt⟩)
      (fun _ _ _ _ hab ↦ congrArg Subtype.val hab)
      (fun ⟨i, hiI⟩ hmem ↦ ⟨i, Finset.mem_filter.mpr
        ⟨hiI, by simpa [hiI] using (Finset.mem_filter.mp hmem).2⟩, rfl⟩)
  have hmax_iff : ∀ {σ : Finset (Fin N)} {I : {I // I ∈ T.vertices}}, σ ⊆ I.val →
      ((∀ J ∈ T.vertices, σ ⊆ J → ⟪T.vertexPoint J h, c⟫ ≤ ⟪T.vertexPoint I.val h, c⟫) ↔
        I.val \ σ ⊆ down I) := fun {σ I} hσI ↦ by
    constructor
    · intro hmax i hi
      obtain ⟨hiI, hiσ⟩ := Finset.mem_sdiff.mp hi
      refine Finset.mem_filter.mpr ⟨hiI, ?_⟩; simp only [hiI, ↓reduceDIte]
      let d := (T.vertexInnerEquiv I.property).symm (Pi.single ⟨i, hiI⟩ (-1))
      have hd_in := (T.inner_dual_neg_basis I.property hiI c).1
      obtain ⟨ε, hε, hε_lt⟩ := exists_pos_mul_lt_of_forall_pos
        (S := Finset.univ.filter (· ∉ I.val)) (a := fun j ↦ ⟪d, T.normals j⟫)
        (s := fun j ↦ h j - ⟪T.vertexPoint I.val h, T.normals j⟫)
        fun j hj ↦ sub_pos.mpr (hh.1 I.val I.property j (Finset.mem_filter.mp hj).2)
      let x := T.vertexPoint I.val h + ε • d
      have hx_mem : x ∈ Convex.halfspacePolytope T.normals h := fun j ↦ by
        change ⟪T.vertexPoint I.val h + ε • d, T.normals j⟫ ≤ h j
        rw [inner_add_left, real_inner_smul_left]
        by_cases hj : j ∈ I.val
        · rw [T.inner_vertexPoint_eq I.property h hj, hd_in j hj]; split_ifs <;> linarith
        · linarith [hε_lt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)]
      have hx_eq : ∀ k ∈ σ, ⟪x, T.normals k⟫ = h k := fun k hk ↦ by
        have hki : k ≠ i := fun h0 ↦ hiσ (h0 ▸ hk)
        change ⟪T.vertexPoint I.val h + ε • d, T.normals k⟫ = h k
        rw [inner_add_left, real_inner_smul_left, T.inner_vertexPoint_eq I.property h (hσI hk),
          hd_in k (hσI hk)]
        simp [hki]
      have hx_hull : x ∈ convexHull ℝ ((fun J ↦ T.vertexPoint J h) ''
          (T.vertices : Set (Finset (Fin N)))) := hh.2.1 ▸ hx_mem
      rw [← Finset.coe_image, Finset.convexHull_eq] at hx_hull
      obtain ⟨w, hw0, hw1, hcm⟩ := hx_hull
      have hxc : ⟪x, c⟫ ≤ ⟪T.vertexPoint I.val h, c⟫ := by
        rw [← hcm, Finset.centerMass_eq_of_sum_1 _ id hw1, sum_inner]
        calc
          ∑ y ∈ T.vertices.image (fun J ↦ T.vertexPoint J h), ⟪w y • y, c⟫
              ≤ ∑ y ∈ T.vertices.image (fun J ↦ T.vertexPoint J h),
                  w y * ⟪T.vertexPoint I.val h, c⟫ := Finset.sum_le_sum fun y hy ↦ by
                rw [real_inner_smul_left]
                by_cases hwy : w y = 0
                · simp [hwy]
                · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hy
                  exact mul_le_mul_of_nonneg_left (hmax J hJ fun k hk ↦
                    T.mem_vertex_of_centerMass_tight hh hw0 hw1 hJ hwy
                      (by rw [hcm]; exact hx_eq k hk)) (hw0 _ hy)
          _ = ⟪T.vertexPoint I.val h, c⟫ := by rw [← Finset.sum_mul, hw1, one_mul]
      have hle : ⟪d, c⟫ ≤ 0 := by
        have hcalc : ⟪x, c⟫ = ⟪T.vertexPoint I.val h, c⟫ + ε * ⟪d, c⟫ := by
          change ⟪T.vertexPoint I.val h + ε • d, c⟫ = _; rw [inner_add_left, real_inner_smul_left]
        nlinarith
      exact lt_of_le_of_ne hle (hc_edge I.val I.property i hiI)
    · intro hsub J hJ hσJ
      let b := T.vertexBasis I.property
      have hc_sum : c = ∑ i ∈ I.val.attach, b.repr c i • T.normals i.val := by
        conv_lhs => rw [← b.sum_repr c]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [b]
      rw [hc_sum, inner_sum, inner_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, T.inner_vertexPoint_eq I.property h
          i.property]
      by_cases hiσ : i.val ∈ σ
      · rw [T.inner_vertexPoint_eq hJ h (hσJ hiσ)]
      · have hlt := (Finset.mem_filter.mp (hsub (Finset.mem_sdiff.mpr ⟨i.property, hiσ⟩))).2
        simp only [i.property, ↓reduceDIte] at hlt
        exact mul_le_mul_of_nonneg_left (T.vertexPoint_mem_halfspacePolytope hh hJ i.val)
          (by linarith [(T.inner_dual_neg_basis I.property i.property c).2])
  have hf_eq : ∀ k ≤ n, (CombPolytope.mk n P.geomNerve).fVector k =
      ∑ I ∈ T.vertices.attach, (down I).card.choose k := fun k hk ↦ by
    rw [CombPolytope.fVector_eq_card_nerve _ hk]
    change (P.geomNerve.filter fun σ ↦ σ.card = n - k).card = _
    have hcard_sigma : ∑ I ∈ T.vertices.attach, (down I).card.choose k =
        (T.vertices.attach.sigma fun I ↦ (down I).powersetCard k).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun I _ ↦ (Finset.card_powersetCard k (down I)).symm
    rw [hcard_sigma]; symm
    refine Finset.card_bij (fun p _ ↦ p.1.val \ p.2) ?_ ?_ ?_
    · rintro ⟨I, τ⟩ hp
      obtain ⟨hτ_sub, hτ_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
      exact Finset.mem_filter.mpr
        ⟨((mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices P) hP _).mpr
          ⟨I.val, I.property, Finset.sdiff_subset⟩,
          by rw [Finset.card_sdiff_of_subset (hτ_sub.trans
              (hdown_sub I)), T.card_vertex I.val I.property,
            hτ_card]⟩
    · rintro ⟨I₁, τ₁⟩ hp₁ ⟨I₂, τ₂⟩ hp₂ heq
      dsimp only at heq
      obtain ⟨hτ₁_sub, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2
      obtain ⟨hτ₂_sub, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2
      have hτ₁I : τ₁ ⊆ I₁.val := hτ₁_sub.trans (hdown_sub I₁)
      have hτ₂I : τ₂ ⊆ I₂.val := hτ₂_sub.trans (hdown_sub I₂)
      let σ := I₁.val \ τ₁
      have hσI₁ : σ ⊆ I₁.val := Finset.sdiff_subset
      have hσI₂ : σ ⊆ I₂.val := by rw [show σ = I₂.val \ τ₂ from heq]; exact Finset.sdiff_subset
      have hmax₁ := (hmax_iff hσI₁).mpr (by
        have hsd : I₁.val \ σ = τ₁ := Finset.sdiff_sdiff_eq_self hτ₁I; rwa [hsd])
      have hmax₂ := (hmax_iff hσI₂).mpr (by
        have hsd : I₂.val \ σ = τ₂ := by
          rw [show σ = I₂.val \ τ₂ from heq, Finset.sdiff_sdiff_eq_self hτ₂I]
        rwa [hsd])
      have hIeq : I₁ = I₂ := Subtype.ext <| by
        by_contra hne
        exact hc_vert I₁.val I₁.property I₂.val I₂.property hne
          (le_antisymm (hmax₂ I₁.val I₁.property hσI₁) (hmax₁ I₂.val I₂.property hσI₂))
      subst hIeq
      have hτeq : τ₁ = τ₂ := by
        simpa [Finset.sdiff_sdiff_eq_self hτ₁I, Finset.sdiff_sdiff_eq_self hτ₂I] using
          congrArg (I₁.val \ ·) heq
      subst hτeq; rfl
    · intro σ hσ
      obtain ⟨hσ_nerve, hσ_card⟩ := Finset.mem_filter.mp hσ
      obtain ⟨I₀, hI₀, hσI₀⟩ :=
        ((mem_geomNerve_iff_exists_subset_toSimplePolytopeType_vertices P) hP σ).mp hσ_nerve
      let Vσ := T.vertices.filter fun I ↦ σ ⊆ I
      obtain ⟨I, hIV, hI_max⟩ := Vσ.exists_max_image (fun J ↦ ⟪T.vertexPoint J h, c⟫)
        ⟨I₀, Finset.mem_filter.mpr ⟨hI₀, hσI₀⟩⟩
      obtain ⟨hI, hσI⟩ := Finset.mem_filter.mp hIV
      have hdownI : I \ σ ⊆ down ⟨I, hI⟩ := (hmax_iff (I := ⟨I, hI⟩) hσI).mp fun J hJ hσJ ↦
        hI_max J (Finset.mem_filter.mpr ⟨hJ, hσJ⟩)
      refine ⟨⟨⟨I, hI⟩, I \ σ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
        Finset.mem_powersetCard.mpr ⟨hdownI, ?_⟩⟩, Finset.sdiff_sdiff_eq_self hσI⟩
      rw [Finset.card_sdiff_of_subset hσI, T.card_vertex I hI, hσ_card]; omega
  rw [CombPolytope.hPoly_eq_sum_fVector]
  change ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (((CombPolytope.mk n P.geomNerve).fVector k : ℕ) : ℤ) *
        (Polynomial.X - 1) ^ k = _
  calc
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (((CombPolytope.mk n P.geomNerve).fVector k : ℕ) : ℤ) *
          (Polynomial.X - 1) ^ k
        = ∑ k ∈ Finset.range (n + 1), ∑ I ∈ T.vertices.attach,
            Polynomial.C (((down I).card.choose k : ℕ) : ℤ) * (Polynomial.X - 1) ^ k :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [hf_eq k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), Nat.cast_sum, map_sum,
              Finset.sum_mul]
    _ = ∑ I ∈ T.vertices.attach, ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (((down I).card.choose k : ℕ) : ℤ) * (Polynomial.X - 1) ^ k :=
          Finset.sum_comm
    _ = ∑ I ∈ T.vertices.attach, Polynomial.X ^ (down I).card :=
          Finset.sum_congr rfl fun I _ ↦ by
            have hle : (down I).card ≤ n :=
              (Finset.card_le_card (hdown_sub I)).trans_eq (T.card_vertex I.val I.property)
            rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k _ hk ↦ by
              rw [Finset.mem_range, not_lt] at hk
              simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le hk)]]
            have hbin := add_pow (Polynomial.X - 1 : Polynomial ℤ) 1 (down I).card
            rw [sub_add_cancel] at hbin; rw [hbin]
            exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    _ = ∑ I ∈ T.vertices.attach,
          Polynomial.X ^ (I.val.attach.filter fun i ↦
            ⟪(T.vertexInnerEquiv I.property).symm (Pi.single i (-1)), c⟫ < 0).card :=
          Finset.sum_congr rfl fun I _ ↦ by rw [hdown_card I]

private lemma exists_generic_functional {n N : ℕ} (P : GeomHPolytope (Fin N) n)
    (hP : P.IsCompactSimpleHPolytope) :
    let T := (toSimplePolytopeType P) hP; let h := (toSimplePolytopeSupport P) hP
    ∃ c : EuclideanSpace ℝ (Fin n),
      (∀ I ∈ T.vertices, ∀ J ∈ T.vertices, I ≠ J →
        ⟪T.vertexPoint I h, c⟫ ≠ ⟪T.vertexPoint J h, c⟫) ∧
      (∀ I (hI : I ∈ T.vertices) (i : Fin N) (hi : i ∈ I),
        ⟪(T.vertexInnerEquiv hI).symm (Pi.single ⟨i, hi⟩ (-1)), c⟫ ≠ 0) := by
  classical
  let T := (toSimplePolytopeType P) hP; let h := (toSimplePolytopeSupport P) hP
  have hh : h ∈ T.cone := (toSimplePolytopeSupport_mem_cone P) hP
  have hv_inj : ∀ I ∈ T.vertices, ∀ J ∈ T.vertices, T.vertexPoint I h = T.vertexPoint J h →
      I = J := fun I hI J hJ heq ↦
    Finset.eq_of_subset_of_card_le (fun m hm ↦ by
      by_contra hm2
      have hlt := hh.1 J hJ m hm2; rw [← heq, T.inner_vertexPoint_eq hI h hm] at hlt
      exact lt_irrefl _ hlt) (by rw [T.card_vertex I hI, T.card_vertex J hJ])
  let S₁ := ((T.vertices ×ˢ T.vertices).filter fun p ↦ p.1 ≠ p.2).image
    fun p ↦ T.vertexPoint p.1 h - T.vertexPoint p.2 h
  let S₂ := (T.vertices.attach.sigma fun I ↦ I.val.attach).image
    fun p ↦ (T.vertexInnerEquiv p.1.property).symm (Pi.single p.2 (-1))
  obtain ⟨c, hc⟩ := exists_forall_inner_ne_zero (S₁ ∪ S₂) fun v hv ↦ by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨hp_prod, hne⟩ := Finset.mem_filter.mp hp
      exact sub_ne_zero.mpr fun heq ↦
        hne (hv_inj p.1 (Finset.mem_product.mp hp_prod).1 p.2 (Finset.mem_product.mp hp_prod).2 heq)
    · obtain ⟨⟨I, i⟩, _, rfl⟩ := Finset.mem_image.mp hv2
      intro h0; have h1 :=
          (T.inner_dual_neg_basis I.property i.property 0).1 i.val i.property; simp [h0] at h1
  refine ⟨c, fun I hI J hJ hne heq ↦ hc _ (Finset.mem_union_left S₂ <| Finset.mem_image.mpr
      ⟨(I, J), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI, hJ⟩, hne⟩, rfl⟩)
      (by rw [inner_sub_left, heq, sub_self]),
    fun I hI i hi ↦ hc _ (Finset.mem_union_right S₁ <| Finset.mem_image.mpr
      ⟨⟨⟨I, hI⟩, ⟨i, hi⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
        rfl⟩)⟩

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℤ k) f s

private lemma natDegree_X_sub_one_pow (k : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ k).natDegree = k := by
  rw [Polynomial.natDegree_pow, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C, mul_one]

private lemma coeff_X_sub_one_pow_self (k : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ k).coeff k = 1 := by
  have hm : ((Polynomial.X - 1 : Polynomial ℤ) ^ k).Monic := by
    rw [← Polynomial.C_1]; exact (Polynomial.monic_X_sub_C (1 : ℤ)).pow k
  conv_lhs => arg 2; rw [← natDegree_X_sub_one_pow k]
  exact hm.leadingCoeff

/-- **Dehn--Sommerville symmetry** for every compact simple geometric `H`-polytope:
for all `i ≤ n`, `h_{n - i}(P) = h_i(P)`. -/
theorem IsCompactSimpleHPolytope.hVector_sub_eq {n N : ℕ} {P : GeomHPolytope (Fin N) n}
    (hP : P.IsCompactSimpleHPolytope) {i : ℕ} (hi : i ≤ n) :
    (CombPolytope.mk n P.geomNerve).hVector (n - i) =
      (CombPolytope.mk n P.geomNerve).hVector i := by
  classical
  obtain ⟨c, hc_vert, hc_edge⟩ := exists_generic_functional P hP
  have h1 := hPoly_eq_sum_downDeg P hP c hc_vert hc_edge
  have h2 := hPoly_eq_sum_downDeg P hP (-c)
    (fun I hI J hJ hne heq ↦ hc_vert I hI J hJ hne (by simpa [inner_neg_right] using heq))
    (fun I hI j hj heq ↦ hc_edge I hI j hj (by simpa [inner_neg_right] using heq))
  let T := (toSimplePolytopeType P) hP
  have hcoeff : ∀ (v : EuclideanSpace ℝ (Fin n))
      (hv : (CombPolytope.mk n P.geomNerve).hPoly = ∑ I ∈ T.vertices.attach,
        Polynomial.X ^ (I.val.attach.filter fun j ↦
          ⟪(T.vertexInnerEquiv I.property).symm (Pi.single j (-1)), v⟫ < 0).card) (k : ℕ),
      (CombPolytope.mk n P.geomNerve).hVector k = ((T.vertices.attach.filter fun I ↦
        (I.val.attach.filter fun j ↦
          ⟪(T.vertexInnerEquiv I.property).symm (Pi.single j (-1)), v⟫ < 0).card = k).card : ℤ) :=
    fun v hv k ↦ by
      rw [CombPolytope.hVector_def, hv, finset_sum_coeff]; simp only [Polynomial.coeff_X_pow]
      rw [Finset.sum_boole]
      exact congrArg (Nat.cast : ℕ → ℤ)
        (congrArg Finset.card (Finset.filter_congr fun I _ ↦ eq_comm))
  rw [hcoeff c h1 (n - i), hcoeff (-c) h2 i]
  congr 1; congr 1; refine Finset.filter_congr fun I _ ↦ ?_
  have hcomp : (I.val.attach.filter fun j ↦
      ⟪(T.vertexInnerEquiv I.property).symm (Pi.single j (-1)), c⟫ < 0).card +
      (I.val.attach.filter fun j ↦
        ⟪(T.vertexInnerEquiv I.property).symm (Pi.single j (-1)), -c⟫ < 0).card = n := by
    have hneg_iff : ∀ j : {x // x ∈ I.val},
        (⟪(T.vertexInnerEquiv I.property).symm (Pi.single j (-1)), -c⟫ < 0) ↔
          ¬ (⟪(T.vertexInnerEquiv I.property).symm (Pi.single j (-1)), c⟫ < 0) := fun j ↦ by
      rw [inner_neg_right, neg_lt_zero, not_lt]
      exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle
          (hc_edge I.val I.property j.val j.property).symm⟩
    have hfilt := Finset.card_filter_add_card_filter_not (s := I.val.attach)
      (p := fun j ↦ ⟪(T.vertexInnerEquiv I.property).symm (Pi.single j (-1)), c⟫ < 0)
    rw [Finset.card_attach, T.card_vertex I.val I.property] at hfilt
    exact (congrArg _ (congrArg Finset.card (Finset.filter_congr fun j _ ↦ hneg_iff j))).trans hfilt
  omega

/-- Constant-term `h`-vector value `h_0(P) = 1` for every compact simple `GeomHPolytope`. -/
theorem IsCompactSimpleHPolytope.hVector_zero_eq_one {n N : ℕ} {P : GeomHPolytope (Fin N) n}
    (hP : P.IsCompactSimpleHPolytope) :
    (CombPolytope.mk n P.geomNerve).hVector 0 = 1 := by
  rw [← (IsCompactSimpleHPolytope.hVector_sub_eq hP) (Nat.zero_le n), Nat.sub_zero,
    CombPolytope.hVector_def,
    CombPolytope.hPoly_eq_sum_fVector, finset_sum_coeff]
  change ∑ k ∈ Finset.range (n + 1),
      (Polynomial.C (((CombPolytope.mk n P.geomNerve).fVector k : ℕ) : ℤ) *
        (Polynomial.X - 1) ^ k).coeff n = 1
  rw [Finset.sum_eq_single n]
  · rw [Polynomial.coeff_C_mul, coeff_X_sub_one_pow_self, mul_one,
      CombPolytope.fVector_dim_eq_one (by simp [hP.nonempty])]
    simp
  · intro k hk hkn
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_X_sub_one_pow]; have := Finset.mem_range.mp hk; omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Linear `h`-vector value `h_1(P) = N - n` for every compact simple `GeomHPolytope (Fin N) n`
with `1 ≤ n`. -/
theorem IsCompactSimpleHPolytope.hVector_one_eq {n N : ℕ} {P : GeomHPolytope (Fin N) n}
    (hP : P.IsCompactSimpleHPolytope) (hn : 1 ≤ n) :
    (CombPolytope.mk n P.geomNerve).hVector 1 = (N : ℤ) - n := by
  rw [← (IsCompactSimpleHPolytope.hVector_sub_eq hP) hn, CombPolytope.hVector_def,
    CombPolytope.hPoly_eq_sum_fVector,
    finset_sum_coeff]
  change ∑ k ∈ Finset.range (n + 1),
      (Polynomial.C (((CombPolytope.mk n P.geomNerve).fVector k : ℕ) : ℤ) *
        (Polynomial.X - 1) ^ k).coeff (n - 1) = (N : ℤ) - n
  have hf_top : (CombPolytope.mk n P.geomNerve).fVector n = 1 :=
    CombPolytope.fVector_dim_eq_one (by simp [hP.nonempty])
  have hf_facet : (CombPolytope.mk n P.geomNerve).fVector (n - 1) = N := by
    rw [CombPolytope.fVector_eq_card_nerve _ (Nat.sub_le n 1)]
    change (P.geomNerve.filter fun σ ↦ σ.card = n - (n - 1)).card = N
    rw [show n - (n - 1) = 1 by omega]
    have hbij : (P.geomNerve.filter fun σ ↦ σ.card = 1).card =
        (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij
        (fun σ hσ ↦ (Finset.card_eq_one.mp (Finset.mem_filter.mp hσ).2).choose)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro σ₁ hσ₁ σ₂ hσ₂ heq
        rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp hσ₁).2).choose_spec,
          (Finset.card_eq_one.mp (Finset.mem_filter.mp hσ₂).2).choose_spec, heq]
      · intro i _
        obtain ⟨x, hxP, hact⟩ := hP.irredundant i
        have hmem : ({i} : Finset (Fin N)) ∈ P.geomNerve.filter fun σ ↦ σ.card = 1 :=
          Finset.mem_filter.mpr ⟨mem_geomNerve_iff.mpr
            ⟨x, (subset_activeFacets_iff_mem_faceSet hxP).mp (by rw [hact])⟩,
              Finset.card_singleton i⟩
        refine ⟨{i}, hmem, (Finset.singleton_injective
          (Finset.card_eq_one.mp (Finset.mem_filter.mp hmem).2).choose_spec).symm⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hcoeff_sub : ((Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff (n - 1) = -(n : ℤ) := by
    have hbin : (Polynomial.X - 1 : Polynomial ℤ) ^ n =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)) * Polynomial.X ^ j := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ by simp; ring
    rw [hbin, finset_sum_coeff, Finset.sum_eq_single (n - 1)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        show n - (n - 1) = 1 by omega, pow_one, ← Nat.choose_symm (Nat.sub_le n 1),
        show n - (n - 1) = 1 by omega, Nat.choose_one_right]; ring
    · intro j _ hjn
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjn), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hsplit : Finset.range (n + 1) = insert n (insert (n - 1) (Finset.range (n - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
  have hrest : ∑ k ∈ Finset.range (n - 1),
      (Polynomial.C (((CombPolytope.mk n P.geomNerve).fVector k : ℕ) : ℤ) *
        (Polynomial.X - 1) ^ k).coeff (n - 1) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_X_sub_one_pow]; exact Finset.mem_range.mp hk), mul_zero]
  rw [hrest, add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hf_top, hf_facet,
    hcoeff_sub, coeff_X_sub_one_pow_self]
  push_cast; ring

/-- Degree-`0` Hilbert function of McMullen's polytope algebra for a compact simple
`GeomHPolytope (Fin (m + 1)) n` (`2 ≤ n`): `H(A^*(T_P), 0) = 1`. -/
theorem IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_zero {n m : ℕ}
    {P : GeomHPolytope (Fin (m + 1)) n} (hP : P.IsCompactSimpleHPolytope) (hn : 2 ≤ n) :
    MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal ((toSimplePolytopeType P) hP)) 0 = 1 :=
  (hilbertFun_polytopeAnnIdeal_zero_eq_one ((toSimplePolytopeType P) hP))
    ((volumePoly_ne_zero ((toSimplePolytopeType P) hP)) hn ⟨_,
      (toSimplePolytopeSupport_mem_cone P) hP⟩)

/-- Degree-`1` Hilbert function of McMullen's polytope algebra for a compact simple
`GeomHPolytope (Fin (m + 1)) n` (`2 ≤ n`): `H(A^*(T_P), 1) = m + 1 - n`. -/
theorem IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_one {n m : ℕ}
    {P : GeomHPolytope (Fin (m + 1)) n} (hP : P.IsCompactSimpleHPolytope) (hn : 2 ≤ n) :
    MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal ((toSimplePolytopeType P) hP)) 1 = m + 1 - n :=
  (hilbertFun_polytopeAnnIdeal_one ((toSimplePolytopeType P) hP)) hn
    ⟨_, (toSimplePolytopeSupport_mem_cone P) hP⟩

/-- Identification of the degree-`1` Hilbert function of McMullen's polytope algebra with
the combinatorial `h`-vector entry `h_1(P) = (m + 1) - n` for every compact simple
`GeomHPolytope (Fin (m + 1)) n` (`2 ≤ n`). -/
theorem IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_one_eq_hVector {n m : ℕ}
    {P : GeomHPolytope (Fin (m + 1)) n} (hP : P.IsCompactSimpleHPolytope) (hn : 2 ≤ n) :
    ((MvPolynomial.hilbertFun ℝ m (polytopeAnnIdeal ((toSimplePolytopeType P) hP)) 1 : ℕ) : ℤ) =
      (CombPolytope.mk n P.geomNerve).hVector 1 := by
  rw [(IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_one hP) hn,
    (IsCompactSimpleHPolytope.hVector_one_eq hP) (by omega)]
  have hle : n ≤ m + 1 := by
    have hfr := Submodule.finrank_le
      (Convex.translationSubspace ((toSimplePolytopeType P) hP).normals)
    rw [(finrank_translationSubspace_eq ((toSimplePolytopeType P) hP)),
      Module.finrank_fin_fun] at hfr
    exact hfr
  omega

/-- Degree-`1` Hilbert function of the reduced polytope algebra of a compact simple
`GeomHPolytope (Fin (m + 1)) n` (`2 ≤ n`): `g_1(P) = m - n`. -/
theorem IsCompactSimpleHPolytope.hilbertFun_reducedPolytopeIdeal_toSimplePolytopeType_one
    {n m : ℕ} {P : GeomHPolytope (Fin (m + 1)) n} (hP : P.IsCompactSimpleHPolytope) (hn : 2 ≤ n) :
    MvPolynomial.hilbertFun ℝ m
        ((reducedPolytopeIdeal ((toSimplePolytopeType P) hP))
          ((toSimplePolytopeSupport P) hP)) 1 =
      m - n :=
  (hilbertFun_reducedPolytopeIdeal_one ((toSimplePolytopeType P) hP)) hn
    ((toSimplePolytopeSupport_mem_cone P) hP)

end MorseDehnSommerville

/-! ### Concrete non-degenerate witnesses on `stdSimplex 2` -/

section SimplexWitness

/-- Degree-`0` Hilbert function of `stdSimplex 2` via `toSimplePolytopeType`: `H(0) = 1`. -/
theorem hilbertFun_toSimplePolytopeType_stdSimplex_two_zero :
    MvPolynomial.hilbertFun ℝ 2
        (polytopeAnnIdeal ((toSimplePolytopeType (stdSimplex 2))
          (isCompactSimpleHPolytope_stdSimplex 2 (by omega)))) 0 = 1 :=
  (IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_zero
    (isCompactSimpleHPolytope_stdSimplex 2 (by omega)))
    (le_refl 2)

/-- Degree-`1` Hilbert function of `stdSimplex 2` via `toSimplePolytopeType`: `H(1) = 1`. -/
theorem hilbertFun_toSimplePolytopeType_stdSimplex_two_one :
    MvPolynomial.hilbertFun ℝ 2
        (polytopeAnnIdeal ((toSimplePolytopeType (stdSimplex 2))
          (isCompactSimpleHPolytope_stdSimplex 2 (by omega)))) 1 = 1 :=
  (IsCompactSimpleHPolytope.hilbertFun_toSimplePolytopeType_one
    (isCompactSimpleHPolytope_stdSimplex 2 (by omega)))
    (le_refl 2)

/-- Reduced degree-`1` Hilbert function of `stdSimplex 2`: `g_1(Δ_2) = 0`. -/
theorem hilbertFun_reduced_toSimplePolytopeType_stdSimplex_two_one :
    MvPolynomial.hilbertFun ℝ 2
        ((reducedPolytopeIdeal ((toSimplePolytopeType (stdSimplex 2))
          (isCompactSimpleHPolytope_stdSimplex 2 (by omega))))
            ((toSimplePolytopeSupport (stdSimplex 2))
              (isCompactSimpleHPolytope_stdSimplex 2 (by omega)))) 1 = 0 :=
  (IsCompactSimpleHPolytope.hilbertFun_reducedPolytopeIdeal_toSimplePolytopeType_one
    (isCompactSimpleHPolytope_stdSimplex 2
    (by omega))) (le_refl 2)

end SimplexWitness

end PaperLib.GeomHPolytope

/-! ### Concrete non-degenerate witnesses on `Convex.squareSimplePolytopeType` -/

namespace PaperLib.Convex
open PaperLib _root_.Convex

section SquareBridgeWitness
open SimplePolytopeType

/-- The translation subspace of `squareSimplePolytopeType` has dimension `2`. -/
theorem finrank_translationSubspace_squareSimplePolytopeType :
    Module.finrank ℝ (translationSubspace squareSimplePolytopeType.normals) = 2 :=
  (finrank_translationSubspace_eq squareSimplePolytopeType)

/-- The support linear form for `h = (1, 1, 1, 1)` is nonzero in `A^*(squareSimplePolytopeType)`. -/
theorem supportLinearForm_ones_notMem_squareSimplePolytopeType_polytopeAnnIdeal :
    supportLinearForm (fun _ ↦ 1) ∉
      (polytopeAnnIdeal squareSimplePolytopeType) :=
  (supportLinearForm_notMem_polytopeAnnIdeal_of_mem_cone squareSimplePolytopeType) (le_refl 2)
    ones_mem_squareSimplePolytopeType_cone

/-- Degree-0 Lefschetz injectivity on `squareSimplePolytopeType` at `h = (1, 1, 1, 1)`. -/
theorem injective_lefschetzMulMap_zero_squareSimplePolytopeType :
    Function.Injective ((lefschetzMulMap squareSimplePolytopeType) (fun _ ↦ 1) 0)
      :=
  (injective_lefschetzMulMap_zero squareSimplePolytopeType) (le_refl 2)
    ones_mem_squareSimplePolytopeType_cone

end SquareBridgeWitness

end PaperLib.Convex

module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SylvesterResultant
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSplit
public import PaperLib.RingTheory.Gorenstein.SocleIdeal
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Quadric Complete-Intersection Socle-2 Characterization and Gram Matrix Rank

This module proves common-zero exclusion for smooth cubics `F = f₁ * g₁ + f₂ * g₂`, develops
binary restriction of quadrics along `{f₁ = f₂ = 0}` (`MvPolynomial.restrictQuadric`,
`MvPolynomial.no_common_zero_restrictQuadric`, `MvPolynomial.linearIndependent_restrictQuadric`,
`MvPolynomial.sylvesterMat_det_restrictQuadric_ne_zero`), establishes the main socle-`2`
complete-intersection theorem and quadratic Gram matrix rank/kernel characterization
(`MvPolynomial.gradedSocleIdeal_eq_span_quadric_ci`,
`MvPolynomial.mem_gradedSocleIdeal_one_iff_mem_span_quadric_ci`,
`MvPolynomial.ker_mulVecLin_quadraticGramMatrix_quadric_ci`,
`MvPolynomial.rank_quadraticGramMatrix_quadric_ci`,
`MvPolynomial.gradedSocleIdeal_eq_span_of_isSmoothHypersurfaceForm`), and gives explicit witnesses
over `ℚ`.

## Main declarations

- `MvPolynomial.no_common_nonzero_zero_of_isSmoothHypersurfaceForm_add_mul`,
  `MvPolynomial.no_common_nonzero_zero_map_of_isSmoothHypersurfaceForm`,
  `MvPolynomial.restrictQuadric`, `MvPolynomial.evalBinaryForm_restrictQuadric`,
  `MvPolynomial.no_common_zero_restrictQuadric`, `MvPolynomial.linearIndependent_restrictQuadric`,
  `MvPolynomial.sylvesterMat_det_restrictQuadric_ne_zero`.
- `MvPolynomial.gradedSocleIdeal_eq_span_quadric_ci`,
  `MvPolynomial.mem_gradedSocleIdeal_one_iff_mem_span_quadric_ci`,
  `MvPolynomial.ker_mulVecLin_quadraticGramMatrix_quadric_ci`,
  `MvPolynomial.rank_quadraticGramMatrix_quadric_ci`,
  `MvPolynomial.gradedSocleIdeal_eq_span_of_isSmoothHypersurfaceForm`.
- `MvPolynomial.quadricWitnessFunctional`, `MvPolynomial.socleIdeal_quadric_ci_pos_witness`,
  `MvPolynomial.socleIdeal_quadric_ci_common_zero_witness`.

## References

* Hossein Movasati, *Computing the lines of a smooth cubic surface*, arXiv:2210.13947 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace MvPolynomial

/-! ### Part 1: Smooth Cubic Common-Zero Exclusion and Binary Restriction -/

section BinaryRestriction

/-- Smoothness of `f₁ * g₁ + f₂ * g₂` excludes common nonzero zeros of `f₁, f₂, g₁, g₂`. -/
theorem no_common_nonzero_zero_of_isSmoothHypersurfaceForm_add_mul
    {k κ : Type*} [Field k] {d : ℕ} {f₁ f₂ g₁ g₂ : MvPolynomial κ k}
    (hs : IsSmoothHypersurfaceForm d (f₁ * g₁ + f₂ * g₂)) {v : κ → k} (hv : v ≠ 0)
    (hf₁ : eval v f₁ = 0) (hf₂ : eval v f₂ = 0) (hg₁ : eval v g₁ = 0) (hg₂ : eval v g₂ = 0) :
    False := by
  obtain ⟨i, hi⟩ := hs.exists_pderiv_ne_zero hv (by simp [hf₁, hg₁, hf₂, hg₂])
  exact hi (by simp [map_add, hf₁, hf₂, hg₁, hg₂])

/-- Base-change version of `no_common_nonzero_zero_of_isSmoothHypersurfaceForm_add_mul`. -/
theorem no_common_nonzero_zero_map_of_isSmoothHypersurfaceForm
    {K L κ : Type*} [Field K] [Field L] (φ : K →+* L) {d : ℕ} {f₁ f₂ g₁ g₂ : MvPolynomial κ K}
    (hs : IsSmoothHypersurfaceForm d (MvPolynomial.map φ (f₁ * g₁ + f₂ * g₂)))
    {v : κ → L} (hv : v ≠ 0) (hf₁ : eval v (MvPolynomial.map φ f₁) = 0)
    (hf₂ : eval v (MvPolynomial.map φ f₂) = 0) (hg₁ : eval v (MvPolynomial.map φ g₁) = 0)
    (hg₂ : eval v (MvPolynomial.map φ g₂) = 0) : False :=
  no_common_nonzero_zero_of_isSmoothHypersurfaceForm_add_mul
    (by rwa [map_add, map_mul, map_mul] at hs) hv hf₁ hf₂ hg₁ hg₂

/-- Restriction `MvPolynomial (Fin 4) R →ₗ[R] (Fin 3 → R)` of a quadric along `u, w : Fin 4 → R`. -/
noncomputable def restrictQuadric {R : Type*} [CommSemiring R] (u w : Fin 4 → R) :
    MvPolynomial (Fin 4) R →ₗ[R] (Fin 3 → R) where
  toFun g j := (aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) R) + C (w i) * X 1) g).coeff
    (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

@[simp, grind =]
theorem restrictQuadric_apply {R : Type*} [CommSemiring R] (u w : Fin 4 → R)
    (g : MvPolynomial (Fin 4) R) (j : Fin 3) :
    restrictQuadric u w g j =
      (aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) R) + C (w i) * X 1) g).coeff
        (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val) := rfl

private theorem fin2_deg_two_eq (l : Fin 2 →₀ ℕ) (hl : l.degree = 2) :
    ∃ j : Fin 3, l = Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val := by
  have hsum : l 0 + l 1 = 2 := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hl
  refine ⟨⟨l 1, by omega⟩, Finsupp.ext fun i ↦ ?_⟩
  fin_cases i
  · simp; omega
  · simp

private theorem fin2_deg_two_inj : Function.Injective
    (fun j : Fin 3 ↦ Finsupp.single (0 : Fin 2) (2 - j.val) + Finsupp.single 1 j.val) := by
  intro j₁ j₂ h; have h1 := DFunLike.congr_fun h 1; have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, h10, ↓reduceIte, zero_add] at h1
  exact Fin.ext h1

private theorem isHomogeneous_binarySubst {R : Type*} [CommSemiring R] (u w : Fin 4 → R)
    {d : ℕ} {g : MvPolynomial (Fin 4) R} (hg : g.IsHomogeneous d) :
    (aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) R) + C (w i) * X 1) g).IsHomogeneous
      d := by
  simpa using hg.aeval _ fun i ↦ (isHomogeneous_C_mul_X (u i) 0).add (isHomogeneous_C_mul_X (w i) 1)

private theorem bin_deg_two_expand {R : Type*} [CommSemiring R] {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous 2) :
    q = ∑ j : Fin 3, C (q.coeff (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val)) *
      ((X 0 : MvPolynomial (Fin 2) R) ^ (2 - j.val) * X 1 ^ j.val) := by
  classical
  ext m; rw [coeff_sum]
  have hmon : ∀ j : Fin 3, (C (q.coeff (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val)) *
      ((X 0 : MvPolynomial (Fin 2) R) ^ (2 - j.val) * X 1 ^ j.val)).coeff m =
      if m = Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val then q.coeff m else 0 :=
    fun j ↦ by
      have hx : (X 0 : MvPolynomial (Fin 2) R) ^ (2 - j.val) * X 1 ^ j.val =
          monomial (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val) 1 := by
        simp [X_pow_eq_monomial, monomial_mul_monomial]
      rw [coeff_C_mul, hx, coeff_monomial]; split_ifs with h <;> [rw [h, mul_one]; rw [mul_zero]]
  simp_rw [hmon]
  by_cases hm : m.degree = 2
  · obtain ⟨k, hk⟩ := fin2_deg_two_eq m hm
    rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right fun h ↦
      hj (fin2_deg_two_inj (h.symm.trans hk))) (fun h ↦ absurd (Finset.mem_univ k) h),
      ite_eq_left hk]
  · rw [hq.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm)]
    symm; refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd ?_ hm
    rw [h, map_add, Finsupp.degree_single, Finsupp.degree_single]; omega

private theorem eval₂_aeval_eq {R S σ τ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    (f : σ → MvPolynomial τ R) (x : τ → S) (p : MvPolynomial σ R) :
    eval₂ (algebraMap R S) x (aeval f p) =
      eval₂ (algebraMap R S) (fun i ↦ eval₂ (algebraMap R S) x (f i)) p := by
  rw [aeval_def, ← coe_eval₂Hom, eval₂_comp_left (eval₂Hom (algebraMap R S) x)]
  congr 1; ext r; simp

/-- Evaluating `restrictQuadric u w g` at `(s, t)` over an `R`-algebra `S` equals evaluating
`MvPolynomial.map (algebraMap R S) g` at `s • (algebraMap R S ∘ u) + t • (algebraMap R S ∘ w)`. -/
theorem evalBinaryForm_restrictQuadric {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (u w : Fin 4 → R) {g : MvPolynomial (Fin 4) R} (hg : g.IsHomogeneous 2)
    (s t : S) :
    AlgebraicGeometry.evalBinaryForm 2 (fun j ↦ algebraMap R S (restrictQuadric u w g j)) s t =
      eval (s • (algebraMap R S ∘ u) + t • (algebraMap R S ∘ w))
        (MvPolynomial.map (algebraMap R S) g) := by
  let σ : Fin 4 → MvPolynomial (Fin 2) R := fun i ↦ C (u i) * X 0 + C (w i) * X 1
  have hev := congrArg (eval₂ (algebraMap R S) ![s, t])
    (show aeval σ g = _ from bin_deg_two_expand (isHomogeneous_binarySubst u w hg))
  have hlhs : eval₂ (algebraMap R S) ![s, t] (aeval σ g) =
      eval (s • (algebraMap R S ∘ u) + t • (algebraMap R S ∘ w))
        (MvPolynomial.map (algebraMap R S) g) := by
    rw [eval₂_aeval_eq, ← eval₂_eq_eval_map]; congr 1; ext i; simp [σ, mul_comm]
  rw [hlhs] at hev
  change (fun j ↦ algebraMap R S (restrictQuadric u w g j)) ⬝ᵥ
      AlgebraicGeometry.veroneseHom 2 s t = _
  rw [hev, dotProduct, eval₂_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [restrictQuadric_apply, σ, AlgebraicGeometry.veroneseHom_apply]

section PlaneRestriction

variable {K : Type*} [Field K] {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) K}
  (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1)
  (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
  (hno : ∀ v : Fin 4 → AlgebraicClosure K, v ≠ 0 →
    eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f₁) = 0 →
    eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f₂) = 0 →
    eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g₁) = 0 →
    eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g₂) = 0 → False)
  {u w : Fin 4 → K} (hli : LinearIndependent K ![u, w])
  (hu₁ : eval u f₁ = 0) (hw₁ : eval w f₁ = 0) (hu₂ : eval u f₂ = 0) (hw₂ : eval w f₂ = 0)

include hf₁ hf₂ hg₁ hg₂ hno hli hu₁ hw₁ hu₂ hw₂ in
/-- Over `AlgebraicClosure K`, linearly independent `u, w ∈ {x | eval x f₁ = 0 ∧ eval x f₂ = 0}`
restrict `g₁, g₂` to binary quadrics with no common nonzero zero in `(AlgebraicClosure K)²`. -/
theorem no_common_zero_restrictQuadric :
    ∀ s t : AlgebraicClosure K, (s ≠ 0 ∨ t ≠ 0) →
      AlgebraicGeometry.evalBinaryForm 2
        (fun j ↦ algebraMap K (AlgebraicClosure K) (restrictQuadric u w g₁ j)) s t = 0 →
      AlgebraicGeometry.evalBinaryForm 2
        (fun j ↦ algebraMap K (AlgebraicClosure K) (restrictQuadric u w g₂ j)) s t = 0 →
      False := by
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hli.ne_zero 0)
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at hi₀
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp (show w - (w i₀ / u i₀) • u ≠ 0 from fun h0 ↦
    one_ne_zero (Fintype.linearIndependent_iff.mp hli ![-(w i₀ / u i₀), 1] (by
      simpa [Fin.sum_univ_two, sub_eq_neg_add, add_comm] using h0) 1))
  have hdet_ne : u i₀ * w i₁ - u i₁ * w i₀ ≠ 0 := fun h0 ↦ hi₁ (by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_eq_zero]
    rw [div_mul_eq_mul_div, eq_div_iff hi₀]; linear_combination h0)
  intro s t hst hg1b hg2b
  let v : Fin 4 → AlgebraicClosure K := s • (φ ∘ u) + t • (φ ∘ w)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hv0' := congrFun hv0 i₀; have hv1' := congrFun hv0 i₁
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Pi.zero_apply] at hv0' hv1'
    have hdetφ : φ (u i₀ * w i₁ - u i₁ * w i₀) ≠ 0 := (map_ne_zero φ).mpr hdet_ne
    have hs0 : s * φ (u i₀ * w i₁ - u i₁ * w i₀) = 0 := by
      rw [map_sub, map_mul, map_mul]; linear_combination φ (w i₁) * hv0' - φ (w i₀) * hv1'
    have ht0 : t * φ (u i₀ * w i₁ - u i₁ * w i₀) = 0 := by
      rw [map_sub, map_mul, map_mul]; linear_combination φ (u i₀) * hv1' - φ (u i₁) * hv0'
    exact hst.elim (fun hs ↦ hs ((mul_eq_zero.mp hs0).resolve_right hdetφ))
      fun ht ↦ ht ((mul_eq_zero.mp ht0).resolve_right hdetφ)
  have hmap_eval : ∀ f : MvPolynomial (Fin 4) K, f.IsHomogeneous 1 →
      eval u f = 0 → eval w f = 0 → eval v (MvPolynomial.map φ f) = 0 := fun f hf hfu hfw ↦ by
    have hf' : MvPolynomial.map φ f = ∑ i, C (φ (coeffVec f i)) * X i := by
      conv_lhs => rw [← linearForm_coeffVec hf]; simp only [map_sum, map_mul, map_C, map_X]
    have hevu : ∑ i, φ (coeffVec f i) * φ (u i) = 0 := by
      simpa [← map_mul, ← map_sum, eval_eq_dotProduct_coeffVec hf u, dotProduct] using
        congrArg φ hfu
    have hevw : ∑ i, φ (coeffVec f i) * φ (w i) = 0 := by
      simpa [← map_mul, ← map_sum, eval_eq_dotProduct_coeffVec hf w, dotProduct] using
        congrArg φ hfw
    rw [hf', map_sum]; simp only [map_mul, eval_C, eval_X, v, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Function.comp_apply]
    calc ∑ i, φ (coeffVec f i) * (s * φ (u i) + t * φ (w i))
        = s * ∑ i, φ (coeffVec f i) * φ (u i) + t * ∑ i, φ (coeffVec f i) * φ (w i) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by rw [hevu, hevw, mul_zero, mul_zero, add_zero]
  rw [evalBinaryForm_restrictQuadric u w hg₁ s t] at hg1b
  rw [evalBinaryForm_restrictQuadric u w hg₂ s t] at hg2b
  exact hno v hv_ne (hmap_eval f₁ hf₁ hu₁ hw₁) (hmap_eval f₂ hf₂ hu₂ hw₂) hg1b hg2b

private theorem exists_nonzero_zero_binary_quadric {k : Type*} [Field k] [IsAlgClosed k]
    (q : Fin 3 → k) :
    ∃ s t : k, (s ≠ 0 ∨ t ≠ 0) ∧ AlgebraicGeometry.evalBinaryForm 2 q s t = 0 := by
  by_cases h2 : q 2 = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    change q ⬝ᵥ AlgebraicGeometry.veroneseHom 2 0 1 = 0
    simp [dotProduct, AlgebraicGeometry.veroneseHom_apply, Fin.sum_univ_three, h2]
  · let P : k[X] := Polynomial.C (q 2) * Polynomial.X ^ 2 + Polynomial.C (q 1) * Polynomial.X +
      Polynomial.C (q 0)
    have hn : P.natDegree = 2 := by dsimp only [P]; compute_degree!
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hn), hn]; exact by decide)
    refine ⟨1, t, Or.inl one_ne_zero, ?_⟩
    change q ⬝ᵥ AlgebraicGeometry.veroneseHom 2 1 t = 0
    rw [dotProduct, Fin.sum_univ_three]
    simp only [AlgebraicGeometry.veroneseHom_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      one_pow, pow_zero, pow_one, one_mul]
    have hPt : q 2 * t ^ 2 + q 1 * t + q 0 = 0 := by simpa [P, Polynomial.IsRoot.def] using ht
    linear_combination hPt

include hf₁ hf₂ hg₁ hg₂ hno hli hu₁ hw₁ hu₂ hw₂ in
/-- Restricted binary quadratic forms `restrictQuadric u w g₁` and `restrictQuadric u w g₂` are
`K`-linearly independent in `Fin 3 → K`. -/
theorem linearIndependent_restrictQuadric :
    LinearIndependent K ![restrictQuadric u w g₁, restrictQuadric u w g₂] := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hnc := no_common_zero_restrictQuadric hf₁ hf₂ hg₁ hg₂ hno hli hu₁ hw₁ hu₂ hw₂
  rw [Fintype.linearIndependent_iff]; intro c hc
  by_cases hc0 : c 0 = 0
  · by_cases hc1 : c 1 = 0
    · intro i; fin_cases i <;> assumption
    · have hg2_zero : restrictQuadric u w g₂ = 0 := by
        ext j; have hj := congrFun hc j
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, zero_smul,
          zero_add, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        exact (mul_eq_zero.mp hj).resolve_left hc1
      obtain ⟨s, t, hst, hs1⟩ :=
        exists_nonzero_zero_binary_quadric (fun j ↦ φ (restrictQuadric u w g₁ j))
      have hbin0 : AlgebraicGeometry.evalBinaryForm 2
          (fun j ↦ φ (restrictQuadric u w g₂ j)) s t = 0 := by
        change (fun j ↦ φ (restrictQuadric u w g₂ j)) ⬝ᵥ AlgebraicGeometry.veroneseHom 2 s t = 0
        rw [dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [congrFun hg2_zero j, Pi.zero_apply, map_zero, zero_mul]
      exact (hnc s t hst hs1 hbin0).elim
  · have hlin : ∀ j, φ (restrictQuadric u w g₁ j) =
        (-φ (c 1 / c 0)) * φ (restrictQuadric u w g₂ j) := by
      intro j; have hj := congrFun hc j
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      have hdiv : restrictQuadric u w g₁ j = -(c 1 / c 0) * restrictQuadric u w g₂ j := by
        field_simp [hc0]; linear_combination hj
      have hφ := congrArg φ hdiv; rwa [map_mul, map_neg] at hφ
    obtain ⟨s, t, hst, hs2⟩ :=
      exists_nonzero_zero_binary_quadric (fun j ↦ φ (restrictQuadric u w g₂ j))
    have hs1 : AlgebraicGeometry.evalBinaryForm 2 (fun j ↦ φ (restrictQuadric u w g₁ j)) s t =
        0 := by
      change (fun j ↦ φ (restrictQuadric u w g₁ j)) ⬝ᵥ AlgebraicGeometry.veroneseHom 2 s t = 0
      have hs2' : (fun j ↦ φ (restrictQuadric u w g₂ j)) ⬝ᵥ
          AlgebraicGeometry.veroneseHom 2 s t = 0 := hs2
      rw [dotProduct] at hs2' ⊢
      calc ∑ j, φ (restrictQuadric u w g₁ j) * AlgebraicGeometry.veroneseHom 2 s t j
          = (-φ (c 1 / c 0)) * ∑ j, φ (restrictQuadric u w g₂ j) *
              AlgebraicGeometry.veroneseHom 2 s t j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [hlin j]; ring
        _ = 0 := by rw [hs2', mul_zero]
    exact (hnc s t hst hs1 hs2).elim

include hf₁ hf₂ hg₁ hg₂ hno hli hu₁ hw₁ hu₂ hw₂ in
/-- The Sylvester determinant of `restrictQuadric u w g₁` and `restrictQuadric u w g₂` at degree
`2` is nonzero over `K`. -/
theorem sylvesterMat_det_restrictQuadric_ne_zero :
    (AlgebraicGeometry.sylvesterMat 2 (restrictQuadric u w g₁)
      (restrictQuadric u w g₂)).det ≠ 0 := by
  let φ := algebraMap K (AlgebraicClosure K)
  have hdetφ := AlgebraicGeometry.sylvesterMat_det_ne_zero_of_no_common_zero
    (k := AlgebraicClosure K) (by decide : 1 ≤ 2)
    (fun j ↦ φ (restrictQuadric u w g₁ j)) (fun j ↦ φ (restrictQuadric u w g₂ j))
    (no_common_zero_restrictQuadric hf₁ hf₂ hg₁ hg₂ hno hli hu₁ hw₁ hu₂ hw₂)
  intro hdet; apply hdetφ; rw [← AlgebraicGeometry.sylvesterMat_map φ 2]
  change (φ.mapMatrix (AlgebraicGeometry.sylvesterMat 2
    (restrictQuadric u w g₁) (restrictQuadric u w g₂))).det = 0
  rw [← RingHom.map_det φ, hdet, map_zero]

end PlaneRestriction

end BinaryRestriction

/-! ### Part 2: Quadric Complete-Intersection Socle-2 Theorem -/

section QuadricCompleteIntersectionSocle

private noncomputable def linearFormsEvalMap {K : Type*} [CommSemiring K]
    (f₁ f₂ : MvPolynomial (Fin 4) K) : (Fin 4 → K) →ₗ[K] (Fin 2 → K) where
  toFun x := ![coeffVec f₁ ⬝ᵥ x, coeffVec f₂ ⬝ᵥ x]
  map_add' _ _ := by ext i; fin_cases i <;> simp [dotProduct_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [dotProduct_smul]

private theorem exists_plane_split {K : Type*} [Field K] {f₁ f₂ : MvPolynomial (Fin 4) K}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent K ![f₁, f₂]) :
    ∃ (u w : Fin 4 → K) (L₁ L₂ : MvPolynomial (Fin 4) K)
      (e : MvPolynomial (Fin 4) K ≃ₐ[K] MvPolynomial (Fin 4) K),
      LinearIndependent K ![u, w] ∧ eval u f₁ = 0 ∧ eval w f₁ = 0 ∧
      eval u f₂ = 0 ∧ eval w f₂ = 0 ∧ L₁.IsHomogeneous 1 ∧ L₂.IsHomogeneous 1 ∧
      eval u L₁ = 1 ∧ eval w L₁ = 0 ∧ eval u L₂ = 0 ∧ eval w L₂ = 1 ∧
      e (X 0) = f₁ ∧ e (X 1) = f₂ ∧ e (X 2) = L₁ ∧ e (X 3) = L₂ ∧
      (∀ d p, p.IsHomogeneous d → (e p).IsHomogeneous d) ∧
      (∀ d p, p.IsHomogeneous d → (e.symm p).IsHomogeneous d) := by
  let A : Matrix (Fin 2) (Fin 4) K := Matrix.of ![coeffVec f₁, coeffVec f₂]
  have hsurj : Function.Surjective (linearFormsEvalMap f₁ f₂) := by
    have hA : linearFormsEvalMap f₁ f₂ = A.mulVecLin := by
      ext x i; fin_cases i <;> simp [linearFormsEvalMap, A, Matrix.mulVec]
    exact hA ▸ (linearIndependent_coeffVec hf₁ hf₂ hfli).mulVec_surjective
  have hker_fr : Module.finrank K (LinearMap.ker (linearFormsEvalMap f₁ f₂)) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (linearFormsEvalMap f₁ f₂)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hr; omega
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker (linearFormsEvalMap f₁ f₂)) hker_fr
  let u := (b 0).val; let w := (b 1).val
  obtain ⟨u₀, hu₀⟩ := hsurj ![1, 0]; obtain ⟨u₁, hu₁⟩ := hsurj ![0, 1]
  have hli_B : LinearIndependent K ![u, w, u₀, u₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hev := congrArg (linearFormsEvalMap f₁ f₂) hc
    have hbu : linearFormsEvalMap f₁ f₂ u = 0 := (b 0).property
    have hbw : linearFormsEvalMap f₁ f₂ w = 0 := (b 1).property
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      hbu, hbw, smul_zero, zero_add, hu₀, hu₁, map_zero, Matrix.cons_val] at hev
    have hc2 : c 2 = 0 := by simpa using congrFun hev 0
    have hc3 : c 3 = 0 := by simpa using congrFun hev 1
    have hsub : (c 0 • b 0 + c 1 • b 1).val = 0 := by
      simpa [Fin.sum_univ_four, hc2, hc3, u, w] using hc
    have hbc := Fintype.linearIndependent_iff.mp b.linearIndependent ![c 0, c 1]
      (by simpa [Fin.sum_univ_two] using Subtype.ext hsub)
    intro i; fin_cases i <;> [exact hbc 0; exact hbc 1; exact hc2; exact hc3]
  let B := basisOfLinearIndependentOfCardEqFinrank hli_B (by simp)
  let L₁ : MvPolynomial (Fin 4) K := ∑ i : Fin 4, C (B.coord 0 (Pi.single i 1)) * X i
  let L₂ : MvPolynomial (Fin 4) K := ∑ i : Fin 4, C (B.coord 1 (Pi.single i 1)) * X i
  have hL₁ : L₁.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ i
  have hL₂ : L₂.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_C_mul_X _ i
  have hev_L : ∀ (k : Fin 4) (x : Fin 4 → K),
      eval x (∑ i : Fin 4, C (B.coord k (Pi.single i 1)) * X i) = B.coord k x := fun k x ↦ by
    have hx : x = ∑ i : Fin 4, x i • Pi.single i (1 : K) := by ext j; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [mul_comm]
  have hBu : B 0 = u := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hBw : B 1 = w := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hBu0 : B 2 = u₀ := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hBu1 : B 3 = u₁ := by simp [B, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hBc : ∀ (k m : Fin 4), B.coord k (B m) = if k = m then 1 else 0 := fun k m ↦ by
    rw [B.coord_apply, B.repr_self, Finsupp.single_apply]
  have hLvals : eval u L₁ = 1 ∧ eval w L₁ = 0 ∧ eval u₀ L₁ = 0 ∧ eval u₁ L₁ = 0 ∧
      eval u L₂ = 0 ∧ eval w L₂ = 1 ∧ eval u₀ L₂ = 0 ∧ eval u₁ L₂ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      [rw [hev_L 0, ← hBu]; rw [hev_L 0, ← hBw]; rw [hev_L 0, ← hBu0]; rw [hev_L 0, ← hBu1];
       rw [hev_L 1, ← hBu]; rw [hev_L 1, ← hBw]; rw [hev_L 1, ← hBu0]; rw [hev_L 1, ← hBu1]] <;>
      simp [hBc]
  have hvals : eval u f₁ = 0 ∧ eval w f₁ = 0 ∧ eval u f₂ = 0 ∧ eval w f₂ = 0 ∧
      eval u₀ f₁ = 1 ∧ eval u₀ f₂ = 0 ∧ eval u₁ f₁ = 0 ∧ eval u₁ f₂ = 1 :=
    ⟨by rw [eval_eq_dotProduct_coeffVec hf₁]; exact congrFun (b 0).property 0,
     by rw [eval_eq_dotProduct_coeffVec hf₁]; exact congrFun (b 1).property 0,
     by rw [eval_eq_dotProduct_coeffVec hf₂]; exact congrFun (b 0).property 1,
     by rw [eval_eq_dotProduct_coeffVec hf₂]; exact congrFun (b 1).property 1,
     by rw [eval_eq_dotProduct_coeffVec hf₁]; exact congrFun hu₀ 0,
     by rw [eval_eq_dotProduct_coeffVec hf₂]; exact congrFun hu₀ 1,
     by rw [eval_eq_dotProduct_coeffVec hf₁]; exact congrFun hu₁ 0,
     by rw [eval_eq_dotProduct_coeffVec hf₂]; exact congrFun hu₁ 1⟩
  let M : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of ![coeffVec f₁, coeffVec f₂, coeffVec L₁, coeffVec L₂]
  let N : Matrix (Fin 4) (Fin 4) K := (Matrix.of ![u₀, u₁, u, w])ᵀ
  have hMN : M * N = 1 := by
    ext a b_idx
    have hdot : (M * N) a b_idx = eval (![u₀, u₁, u, w] b_idx) (![f₁, f₂, L₁, L₂] a) := by
      rw [Matrix.mul_apply]
      fin_cases a <;> fin_cases b_idx <;>
        simp [M, N, eval_eq_dotProduct_coeffVec, hf₁, hf₂, hL₁, hL₂, dotProduct]
    rw [hdot]; fin_cases a <;> fin_cases b_idx <;> simp [hvals, hLvals]
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  let eHom : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K := aeval ![f₁, f₂, L₁, L₂]
  let eInv : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    aeval (fun i : Fin 4 ↦ ∑ j : Fin 4, C (N i j) * X j)
  have hmat_alg : ∀ (P Q : Matrix (Fin 4) (Fin 4) K) (hPQ : P * Q = 1)
      (g h : Fin 4 → MvPolynomial (Fin 4) K) (hg : ∀ a, g a = ∑ i : Fin 4, C (P a i) * X i)
      (hh : ∀ i, h i = ∑ j : Fin 4, C (Q i j) * X j), (aeval h).comp (aeval g) = AlgHom.id K _ :=
    fun P Q hPQ g h hg hh ↦ by
      apply algHom_ext; intro a
      simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, hg a, map_sum, map_mul, aeval_C,
        algebraMap_eq, hh, Finset.mul_sum]; rw [Finset.sum_comm]
      calc ∑ j : Fin 4, ∑ i : Fin 4, C (P a i) * (C (Q i j) * X j)
          = ∑ j : Fin 4, (∑ i : Fin 4, C (P a i * Q i j)) * X j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← mul_assoc, ← map_mul]
        _ = ∑ j : Fin 4, C ((P * Q) a j) * X j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← map_sum, Matrix.mul_apply]
        _ = X a := by simp [hPQ, Matrix.one_apply]
  have hM_rows : ∀ a : Fin 4, ![f₁, f₂, L₁, L₂] a = ∑ i : Fin 4, C (M a i) * X i := fun a ↦ by
    fin_cases a <;> [exact (linearForm_coeffVec hf₁).symm; exact (linearForm_coeffVec hf₂).symm;
      exact (linearForm_coeffVec hL₁).symm; exact (linearForm_coeffVec hL₂).symm]
  let e := AlgEquiv.ofAlgHom eHom eInv
    (hmat_alg N M hNM _ ![f₁, f₂, L₁, L₂] (fun _ ↦ rfl) hM_rows)
    (hmat_alg M N hMN ![f₁, f₂, L₁, L₂] _ hM_rows fun _ ↦ rfl)
  refine ⟨u, w, L₁, L₂, e, ?_, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1,
    hL₁, hL₂, hLvals.1, hLvals.2.1, hLvals.2.2.2.2.1, hLvals.2.2.2.2.2.1,
    by simp [e, eHom], by simp [e, eHom], by simp [e, eHom], by simp [e, eHom],
    fun d p hp ↦ ?_, fun d p hp ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c
      (Subtype.ext (by simpa [Fin.sum_univ_two, u, w] using hc))
  · have hhom : ∀ k : Fin 4, (![f₁, f₂, L₁, L₂] k).IsHomogeneous 1 := fun k ↦ by
      fin_cases k <;> assumption
    simpa [e, eHom, one_mul] using hp.aeval ![f₁, f₂, L₁, L₂] hhom
  · have hhom : ∀ i : Fin 4, (∑ j : Fin 4, C (N i j) * X j).IsHomogeneous 1 := fun i ↦
      IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (N i j) j
    simpa [e, eInv, one_mul] using hp.aeval (fun i ↦ ∑ j : Fin 4, C (N i j) * X j) hhom

private theorem mem_span_X0_X1_of_aeval_proj_eq_zero {K : Type*} [CommRing K]
    {d : ℕ} {P : MvPolynomial (Fin 4) K} (hP : P.IsHomogeneous d)
    (hproj : aeval ![0, 0, (X 0 : MvPolynomial (Fin 2) K), X 1] P = 0) :
    ∃ Q₀ Q₁ : MvPolynomial (Fin 4) K,
      Q₀.IsHomogeneous (d - 1) ∧ Q₁.IsHomogeneous (d - 1) ∧ P = X 0 * Q₀ + X 1 * Q₁ := by
  classical
  let π : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![0, 0, X 0, X 1]
  have hvan : ∀ m ∈ P.support, 0 < m 0 ∨ 0 < m 1 := by
    intro m hm; by_contra hboth; simp only [not_or, not_lt, Nat.le_zero] at hboth
    let m₂ : Fin 2 →₀ ℕ := Finsupp.single 0 (m 2) + Finsupp.single 1 (m 3)
    have hπ_zero : ∀ s : Fin 4 →₀ ℕ, s 0 = 0 → s 1 = 0 →
        π (monomial s (P.coeff s)) =
          monomial (Finsupp.single 0 (s 2) + Finsupp.single 1 (s 3)) (P.coeff s) :=
      fun s hs0 hs1 ↦ by
        simp only [π, aeval_monomial, algebraMap_eq, Finsupp.prod]
        rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hi ↦ by
          simp [Finsupp.notMem_support_iff.mp hi])]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, hs0, hs1,
          pow_zero, one_mul, Matrix.cons_val]
        rw [← mul_assoc, C_mul_X_pow_eq_monomial,
          ← one_mul ((X 1 : MvPolynomial (Fin 2) K) ^ s 3), ← C_1, C_mul_X_pow_eq_monomial,
          monomial_mul_monomial, mul_one]
    have hcoeff : (π P).coeff m₂ = P.coeff m := by
      conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
      rw [Finset.sum_eq_single m]
      · rw [hπ_zero m hboth.1 hboth.2, coeff_monomial, ite_eq_left rfl]
      · intro s _ hs; by_cases hs01 : s 0 = 0 ∧ s 1 = 0
        · rw [hπ_zero s hs01.1 hs01.2, coeff_monomial]
          refine ite_eq_right fun hEq ↦ hs (Finsupp.ext fun i ↦ ?_)
          fin_cases i <;> [exact hs01.1.trans hboth.1.symm; exact hs01.2.trans hboth.2.symm;
            simpa [m₂, Finsupp.single_apply] using DFunLike.congr_fun hEq.symm 0;
            simpa [m₂, Finsupp.single_apply] using DFunLike.congr_fun hEq.symm 1]
        · have hπs : π (monomial s (P.coeff s)) = 0 := by
            simp only [π, aeval_monomial, algebraMap_eq, Finsupp.prod]
            rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hi ↦ by
              simp [Finsupp.notMem_support_iff.mp hi])]
            rw [not_and_or] at hs01; rcases hs01 with h0 | h1 <;>
              simp [Fin.prod_univ_four, zero_pow (by assumption)]
          simp [hπs]
      · intro hm'; exact absurd hm hm'
    have hcoeff0 : (π P).coeff m₂ = 0 := by rw [hproj]; rfl
    rw [hcoeff0] at hcoeff; exact (mem_support_iff.mp hm) hcoeff.symm
  let s₀ := P.support.filter fun m : Fin 4 →₀ ℕ ↦ 0 < m 0
  let s₁ := P.support.filter fun m : Fin 4 →₀ ℕ ↦ m 0 = 0 ∧ 0 < m 1
  have hhom_sub : ∀ (idx : Fin 4) (s : Finset (Fin 4 →₀ ℕ))
      (hs : ∀ m ∈ s, m ∈ P.support ∧ 1 ≤ m idx),
      (∑ m ∈ s, monomial (m - Finsupp.single idx 1) (P.coeff m)).IsHomogeneous (d - 1) :=
    fun idx s hs ↦ IsHomogeneous.sum _ _ _ fun m hm ↦ isHomogeneous_monomial _ (by
      obtain ⟨hmp, h1⟩ := hs m hm
      have hdeg : m.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hmp)
      have hadd : (m - Finsupp.single idx 1) + Finsupp.single idx 1 = m :=
        Finsupp.ext fun i ↦ by by_cases hi : i = idx <;> simp [hi]; omega
      have := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single] at this; omega)
  refine ⟨_, _, hhom_sub 0 s₀ fun m hm ↦ Finset.mem_filter.mp hm,
    hhom_sub 1 s₁ fun m hm ↦ ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.2⟩, ?_⟩
  have hmul_sub : ∀ (idx : Fin 4) (s : Finset (Fin 4 →₀ ℕ)) (hs : ∀ m ∈ s, 1 ≤ m idx),
      X idx * ∑ m ∈ s, monomial (m - Finsupp.single idx 1) (P.coeff m) =
        ∑ m ∈ s, monomial m (P.coeff m) := fun idx s hs ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_; have h1 := hs m hm
    rw [← pow_one (X idx), X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    exact congrArg (fun e ↦ monomial e (P.coeff m))
      (Finsupp.ext fun i ↦ by by_cases hi : i = idx <;> simp [hi]; omega)
  rw [hmul_sub 0 s₀ fun m hm ↦ (Finset.mem_filter.mp hm).2,
    hmul_sub 1 s₁ fun m hm ↦ (Finset.mem_filter.mp hm).2.2,
    ← Finset.sum_union (Finset.disjoint_filter.mpr fun m _ h1 h2 ↦ Nat.ne_of_gt h1 h2.1)]
  have hun : s₀ ∪ s₁ = P.support := by
    ext m; simp only [s₀, s₁, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hm ↦ ?_⟩
    rcases hvan m hm with h0 | h1
    · exact Or.inl ⟨hm, h0⟩
    · by_cases h0 : m 0 = 0
      · exact Or.inr ⟨hm, h0, h1⟩
      · exact Or.inl ⟨hm, Nat.pos_of_ne_zero h0⟩
  rw [hun]; exact P.as_sum

private noncomputable def binTwoEquiv (K : Type*) [CommRing K] :
    homogeneousSubmodule (Fin 2) K 2 ≃ₗ[K] (Fin 3 → K) where
  toFun p j := p.val.coeff (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val)
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp
  invFun v := ⟨∑ j : Fin 3,
      C (v j) * ((X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val),
    IsHomogeneous.sum _ _ _ fun j _ ↦ by
      have h := ((isHomogeneous_X K (0 : Fin 2)).pow (2 - j.val)).mul
        ((isHomogeneous_X K (1 : Fin 2)).pow j.val)
      have hj : 1 * (2 - j.val) + 1 * j.val = 2 := by omega
      rw [hj] at h; exact h.C_mul (v j)⟩
  left_inv p := Subtype.ext (bin_deg_two_expand p.property).symm
  right_inv v := by
    classical
    ext k; simp only [coeff_sum, coeff_C_mul]; rw [Finset.sum_eq_single k]
    · have hk : (X 0 : MvPolynomial (Fin 2) K) ^ (2 - k.val) * X 1 ^ k.val =
          monomial (Finsupp.single 0 (2 - k.val) + Finsupp.single 1 k.val) 1 := by
        simp [X_pow_eq_monomial, monomial_mul_monomial]
      rw [hk, coeff_monomial, ite_eq_left rfl, mul_one]
    · intro j _ hjk
      have hj : (X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val =
          monomial (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val) 1 := by
        simp [X_pow_eq_monomial, monomial_mul_monomial]
      rw [hj, coeff_monomial, ite_eq_right (fun h ↦ hjk (fin2_deg_two_inj h.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h

private theorem binarySubst_linear {K : Type*} [CommRing K] (u w : Fin 4 → K)
    {f : MvPolynomial (Fin 4) K} (hf : f.IsHomogeneous 1) :
    aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) f =
      C (eval u f) * X 0 + C (eval w f) * X 1 := by
  conv_lhs => rw [← linearForm_coeffVec hf]
  simp only [eval_eq_dotProduct_coeffVec hf, dotProduct]
  rw [map_sum]; simp only [map_mul, aeval_C, algebraMap_eq, aeval_X, mul_add,
    Finset.sum_add_distrib]
  have hs0 : ∑ x : Fin 4, C (coeffVec f x) * (C (u x) * (X 0 : MvPolynomial (Fin 2) K)) =
      C (∑ i : Fin 4, coeffVec f i * u i) * X 0 := by
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
  have hs1 : ∑ x : Fin 4, C (coeffVec f x) * (C (w x) * (X 1 : MvPolynomial (Fin 2) K)) =
      C (∑ i : Fin 4, coeffVec f i * w i) * X 1 := by
    rw [map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_assoc]
  rw [hs0, hs1]

private theorem deg1_binary_vanish {K : Type*} [Field K]
    {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) K}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1)
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
    (hno : ∀ v : Fin 4 → AlgebraicClosure K, v ≠ 0 →
      eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f₁) = 0 →
      eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f₂) = 0 →
      eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g₁) = 0 →
      eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g₂) = 0 → False)
    {u w : Fin 4 → K} (hli_uw : LinearIndependent K ![u, w])
    (hu₁ : eval u f₁ = 0) (hw₁ : eval w f₁ = 0) (hu₂ : eval u f₂ = 0) (hw₂ : eval w f₂ = 0)
    (hli_g : LinearIndependent K ![restrictQuadric u w g₁, restrictQuadric u w g₂])
    {Q : MvPolynomial (Fin 4) K} (hQ1 : Q.IsHomogeneous 1)
    (hX0Q : (X 0 : MvPolynomial (Fin 2) K) *
        aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) Q ∈
      Submodule.span K
        {aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) g₁,
         aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) g₂})
    (hX1Q : (X 1 : MvPolynomial (Fin 2) K) *
        aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) Q ∈
      Submodule.span K
        {aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) g₁,
         aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) g₂}) :
    aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) Q = 0 := by
  let Ψ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (fun i ↦ C (u i) * X 0 + C (w i) * X 1)
  by_contra hΨne
  have hli_XQ : LinearIndependent K ![X 0 * Ψ Q, X 1 * Ψ Q] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmul : (C (c 0) * X 0 + C (c 1) * X 1) * Ψ Q = 0 := by
      simpa [Fin.sum_univ_two, smul_eq_C_mul, add_mul, mul_assoc] using hc
    have hl0 := (mul_eq_zero.mp hmul).resolve_right hΨne
    have h0 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ coeffVec p 0) hl0
    have h1 := congrArg (fun p : MvPolynomial (Fin 2) K ↦ coeffVec p 1) hl0
    have hc0 : c 0 = 0 := by simpa using h0
    have hc1 : c 1 = 0 := by simpa using h1
    intro i; fin_cases i <;> assumption
  have hli_Ψg : LinearIndependent K ![Ψ g₁, Ψ g₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    apply Fintype.linearIndependent_iff.mp hli_g c; ext j
    have hj := congrArg (lcoeff K (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val)) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      map_zero, lcoeff_apply, smul_eq_mul] at hj
    simpa [Fin.sum_univ_two, restrictQuadric_apply, Ψ] using hj
  have _ : FiniteDimensional K (Submodule.span K {Ψ g₁, Ψ g₂}) :=
    FiniteDimensional.span_of_finite K (Set.toFinite _)
  have hsp_eq := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.insert_subset_iff.mpr ⟨hX0Q, Set.singleton_subset_iff.mpr hX1Q⟩))
    (by rw [← Matrix.range_cons_cons_empty, ← Matrix.range_cons_cons_empty,
      finrank_span_eq_card hli_XQ, finrank_span_eq_card hli_Ψg])
  obtain ⟨a₁, b₁, ha1⟩ := Submodule.mem_span_pair.mp
    (hsp_eq.symm ▸ Submodule.subset_span (Set.mem_insert (Ψ g₁) {Ψ g₂}))
  obtain ⟨a₂, b₂, ha2⟩ := Submodule.mem_span_pair.mp
    (hsp_eq.symm ▸ Submodule.subset_span (Set.mem_insert_of_mem (Ψ g₁) (Set.mem_singleton (Ψ g₂))))
  let α := coeffVec (Ψ Q) 0; let β := coeffVec (Ψ Q) 1
  have hq_eq : Ψ Q = C α * X 0 + C β * X 1 := by
    have hq_exp := linearForm_coeffVec (isHomogeneous_binarySubst u w hQ1)
    change ∑ i : Fin 2, C (coeffVec (Ψ Q) i) * X i = Ψ Q at hq_exp
    simpa [α, β, Fin.sum_univ_two] using hq_exp.symm
  have hαβ : (-β ≠ 0 ∨ α ≠ 0) := by
    by_contra h0; simp only [not_or, not_ne_iff, neg_eq_zero] at h0
    exact hΨne (by rw [hq_eq, h0.1, h0.2]; simp)
  let φ := algebraMap K (AlgebraicClosure K)
  have hev_zero : ∀ g : MvPolynomial (Fin 4) K, g.IsHomogeneous 2 →
      ∀ a b : K, a • (X 0 * Ψ Q) + b • (X 1 * Ψ Q) = Ψ g →
      AlgebraicGeometry.evalBinaryForm 2 (fun j ↦ φ (restrictQuadric u w g j)) (φ (-β)) (φ α) = 0 :=
    fun g hg a b hab ↦ by
      rw [evalBinaryForm_restrictQuadric u w hg]
      have hbin : eval (![-β, α]) (Ψ g) = 0 := by
        rw [← hab]; simp only [smul_eq_C_mul, map_add, map_mul, eval_C, eval_X, hq_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hval : eval ((-β) • u + α • w) g = eval (![-β, α]) (Ψ g) := by
        change eval₂ (algebraMap K K) ((-β) • u + α • w) g = eval₂ (algebraMap K K) ![-β, α] (Ψ g)
        rw [eval₂_aeval_eq]; congr 1; ext i; simp [mul_comm]
      have hmap : eval (φ (-β) • (φ ∘ u) + φ α • (φ ∘ w)) (MvPolynomial.map φ g) =
          φ (eval ((-β) • u + α • w) g) :=
        (congrArg (fun z ↦ eval z (MvPolynomial.map φ g)) (funext fun i ↦ by simp)).trans
          (map_eval φ ((-β) • u + α • w) g).symm
      rw [hmap, hval, hbin, map_zero]
  exact no_common_zero_restrictQuadric hf₁ hf₂ hg₁ hg₂ hno hli_uw hu₁ hw₁ hu₂ hw₂
    (φ (-β)) (φ α) (hαβ.imp (map_ne_zero φ).mpr (map_ne_zero φ).mpr)
    (hev_zero g₁ hg₁ a₁ b₁ ha1) (hev_zero g₂ hg₂ a₂ b₂ ha2)

private theorem sylvesterMat_two_mulVec_coeff {K : Type*} [CommRing K]
    (q₁ q₂ : Fin 3 → K) (z : Fin 4 → K) (r : Fin 4) :
    ((C (z 0) * X 0 + C (z 1) * X 1) *
      (∑ j : Fin 3, C (q₁ j) * ((X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val)) +
     (C (z 2) * X 0 + C (z 3) * X 1) *
      (∑ j : Fin 3, C (q₂ j) * ((X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val))).coeff
      (Finsupp.single 0 (3 - r.val) + Finsupp.single 1 r.val) =
      (AlgebraicGeometry.sylvesterMat 2 q₁ q₂ *ᵥ z) r := by
  classical
  have hsingle : ∀ a b c d : ℕ, (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b =
      Finsupp.single 0 c + Finsupp.single 1 d) ↔ a = c ∧ b = d := fun a b c d ↦
    ⟨fun h ↦ ⟨by simpa [Finsupp.single_apply] using DFunLike.congr_fun h 0,
      by simpa [Finsupp.single_apply] using DFunLike.congr_fun h 1⟩,
     fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have hq : ∀ (q : Fin 3 → K) (a b : ℕ) (hab : a + b = 2),
      (∑ j : Fin 3, C (q j) * ((X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val)).coeff
        (Finsupp.single 0 a + Finsupp.single 1 b) = q ⟨b, by omega⟩ := by
    intro q a b hab
    have hx : ∀ j : Fin 3, (X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val =
        monomial (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val) 1 := fun j ↦ by
      simp [X_pow_eq_monomial, monomial_mul_monomial]
    simp_rw [hx, coeff_sum, coeff_C_mul, coeff_monomial, hsingle]
    rw [Finset.sum_eq_single (⟨b, by omega⟩ : Fin 3)]
    · simp [show 2 - b = a by omega]
    · intro j _ hj; by_cases h : a = 2 - j.val ∧ b = j.val
      · exact absurd (Fin.ext h.2.symm) hj
      · simp [h]
    · intro h; exact absurd (Finset.mem_univ (⟨b, by omega⟩ : Fin 3)) h
  have hmul_lin : ∀ (c₀ c₁ : K) (q : Fin 3 → K) (m : Fin 2 →₀ ℕ),
      ((C c₀ * X 0 + C c₁ * X 1) * ∑ j : Fin 3,
        C (q j) * ((X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val)).coeff m =
      c₀ * (X 0 * ∑ j : Fin 3, C (q j) *
        ((X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val)).coeff m +
      c₁ * (X 1 * ∑ j : Fin 3, C (q j) *
        ((X 0 : MvPolynomial (Fin 2) K) ^ (2 - j.val) * X 1 ^ j.val)).coeff m := fun c₀ c₁ q m ↦ by
    rw [add_mul, mul_assoc, mul_assoc, ← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply,
      coeff_C_mul, coeff_C_mul]
  rw [← lcoeff_apply, map_add, lcoeff_apply, lcoeff_apply, hmul_lin, hmul_lin,
    coeff_X_mul', coeff_X_mul', coeff_X_mul', coeff_X_mul']
  have hrow : ∀ r : Fin 4, (AlgebraicGeometry.sylvesterMat 2 q₁ q₂ *ᵥ z) r =
      ∑ x : Fin 4, (if hx : x.val < 2 then
        if h : x.val ≤ r.val ∧ r.val - x.val ≤ 2 then q₁ ⟨r.val - x.val, by omega⟩ else 0
      else if h : x.val - 2 ≤ r.val ∧ r.val - (x.val - 2) ≤ 2 then
        q₂ ⟨r.val - (x.val - 2), by omega⟩ else 0) * z x := fun _ ↦ rfl
  rw [hrow]
  fin_cases r <;>
    simp only [Nat.reduceSub, Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply,
      Finsupp.single_apply, Fin.zero_eq_one_iff, ↓reduceIte, add_zero, zero_add, ne_eq,
      Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
  · rw [show (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 0 - Finsupp.single 0 1) =
        Finsupp.single 0 2 + Finsupp.single 1 0 from by ext i; fin_cases i <;> simp,
      hq q₁ 2 0 rfl, hq q₂ 2 0 rfl]; simp; ring
  · rw [show (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 - Finsupp.single 0 1) =
        Finsupp.single 0 1 + Finsupp.single 1 1 from by ext i; fin_cases i <;> simp,
      show (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 - Finsupp.single 1 1) =
        Finsupp.single 0 2 + Finsupp.single 1 0 from by ext i; fin_cases i <;> simp,
      hq q₁ 1 1 rfl, hq q₁ 2 0 rfl, hq q₂ 1 1 rfl, hq q₂ 2 0 rfl]; simp; ring
  · rw [show (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 - Finsupp.single 0 1) =
        Finsupp.single 0 0 + Finsupp.single 1 2 from by ext i; fin_cases i <;> simp,
      show (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 - Finsupp.single 1 1) =
        Finsupp.single 0 1 + Finsupp.single 1 1 from by ext i; fin_cases i <;> simp,
      hq q₁ 0 2 rfl, hq q₁ 1 1 rfl, hq q₂ 0 2 rfl, hq q₂ 1 1 rfl]; simp; ring
  · rw [show (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 3 - Finsupp.single 1 1) =
        Finsupp.single 0 0 + Finsupp.single 1 2 from by ext i; fin_cases i <;> simp,
      hq q₁ 0 2 rfl, hq q₂ 0 2 rfl]; simp; ring

private theorem deg3_mem_span_of_sylvester {K : Type*} [Field K]
    {f₁ f₂ g₁ g₂ L₁ L₂ : MvPolynomial (Fin 4) K}
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
    (hL₁ : L₁.IsHomogeneous 1) (hL₂ : L₂.IsHomogeneous 1)
    {u w : Fin 4 → K} (huL₁ : eval u L₁ = 1) (hwL₁ : eval w L₁ = 0)
    (huL₂ : eval u L₂ = 0) (hwL₂ : eval w L₂ = 1)
    (hs_det : (AlgebraicGeometry.sylvesterMat 2
      (restrictQuadric u w g₁) (restrictQuadric u w g₂)).det ≠ 0)
    (hmem_Ψ : ∀ {P : MvPolynomial (Fin 4) K} {d : ℕ}, P.IsHomogeneous d →
      aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) P = 0 →
      P ∈ Ideal.span {f₁, f₂, g₁, g₂})
    {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 3) :
    H ∈ Ideal.span {f₁, f₂, g₁, g₂} := by
  let Ψ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (fun i ↦ C (u i) * X 0 + C (w i) * X 1)
  let s := AlgebraicGeometry.sylvesterMat 2 (restrictQuadric u w g₁) (restrictQuadric u w g₂)
  let wv : Fin 4 → K := fun r ↦
    (Ψ H).coeff (Finsupp.single 0 (3 - r.val) + Finsupp.single 1 r.val)
  let z : Fin 4 → K := s⁻¹ *ᵥ wv
  have hsz : s *ᵥ z = wv := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv s (Ne.isUnit hs_det), Matrix.one_mulVec]
  let A₁ := C (z 0) * L₁ + C (z 1) * L₂; let A₂ := C (z 2) * L₁ + C (z 3) * L₂
  have hA₁ : A₁.IsHomogeneous 1 := (hL₁.C_mul _).add (hL₂.C_mul _)
  have hA₂ : A₂.IsHomogeneous 1 := (hL₁.C_mul _).add (hL₂.C_mul _)
  have hdiff_Ψ : Ψ (H - (A₁ * g₁ + A₂ * g₂)) = 0 := by
    have h3hom := isHomogeneous_binarySubst u w (hH.sub ((hA₁.mul hg₁).add (hA₂.mul hg₂)))
    have hg1e := bin_deg_two_expand (isHomogeneous_binarySubst u w hg₁)
    have hg2e := bin_deg_two_expand (isHomogeneous_binarySubst u w hg₂)
    have hL1Ψ : Ψ L₁ = X 0 := by rw [binarySubst_linear u w hL₁, huL₁, hwL₁]; simp
    have hL2Ψ : Ψ L₂ = X 1 := by rw [binarySubst_linear u w hL₂, huL₂, hwL₂]; simp
    ext m; change _ = (0 : K)
    by_cases hm3 : m.degree = 3
    · have hsum3 : m 0 + m 1 = 3 := by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hm3
      obtain ⟨r, hm_eq⟩ : ∃ r : Fin 4, m = Finsupp.single 0 (3 - r.val) + Finsupp.single 1 r.val :=
        ⟨⟨m 1, by omega⟩, Finsupp.ext fun i ↦ by fin_cases i <;> simp; omega⟩
      rw [hm_eq, map_sub, ← lcoeff_apply, map_sub, lcoeff_apply, lcoeff_apply, sub_eq_zero]
      have hΨ12 : Ψ (A₁ * g₁ + A₂ * g₂) =
          (C (z 0) * X 0 + C (z 1) * X 1) * Ψ g₁ +
          (C (z 2) * X 0 + C (z 3) * X 1) * Ψ g₂ := by
        rw [map_add, map_mul, map_mul, show Ψ A₁ = C (z 0) * X 0 + C (z 1) * X 1 by
          simp [A₁, hL1Ψ, hL2Ψ], show Ψ A₂ = C (z 2) * X 0 + C (z 3) * X 1 by
          simp [A₂, hL1Ψ, hL2Ψ]]
      have hr_eq : (Ψ (A₁ * g₁ + A₂ * g₂)).coeff
          (Finsupp.single 0 (3 - r.val) + Finsupp.single 1 r.val) = (s *ᵥ z) r := by
        rw [hΨ12]; conv_lhs => rw [hg1e, hg2e]
        exact sylvesterMat_two_mulVec_coeff (restrictQuadric u w g₁) (restrictQuadric u w g₂) z r
      rw [hr_eq, hsz]
    · exact h3hom.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hm3)
  have hH_eq : H = (H - (A₁ * g₁ + A₂ * g₂)) + (A₁ * g₁ + A₂ * g₂) := by ring
  rw [hH_eq]
  exact Ideal.add_mem _ (hmem_Ψ (hH.sub ((hA₁.mul hg₁).add (hA₂.mul hg₂))) hdiff_Ψ)
    (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))

private theorem deg0_socle_eq_zero {K : Type*} [Field K]
    {Λ : homogeneousSubmodule (Fin 4) K 2 →ₗ[K] K} (hΛ : Λ ≠ 0)
    {Q : MvPolynomial (Fin 4) K} (ha : Q ∈ gradedSoclePiece Λ 0) : Q = 0 := by
  obtain ⟨hc1, hc2⟩ := (mem_gradedSoclePiece_iff_of_le Λ (by decide : 0 ≤ 2)).mp ha
  rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
    totalDegree_eq_zero_iff_eq_C] at hc1
  by_contra hne
  have hc0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hne (by rw [hc1, h0, map_zero])
  apply hΛ; ext ⟨P, hP⟩
  have hQhom : Q ∈ homogeneousSubmodule (Fin 4) K 0 := by
    rw [hc1]; exact isHomogeneous_C _ (Q.coeff 0)
  have hP0 := hc2 P hP (hP.mul hQhom)
  have hPQ : P * Q = Q.coeff 0 • P := by conv_lhs => rw [hc1, mul_comm, ← smul_eq_C_mul]
  have hsm : (⟨P * Q, hP.mul hQhom⟩ : homogeneousSubmodule (Fin 4) K 2) = Q.coeff 0 • ⟨P, hP⟩ :=
    Subtype.ext hPQ
  rw [hsm, map_smul, smul_eq_mul] at hP0
  exact (mul_eq_zero.mp hP0).resolve_left hc0

private theorem deg2_socle_mem_span {K : Type*} [Field K] {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) K}
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2) (u w : Fin 4 → K)
    (hmem_Ψ : ∀ {P : MvPolynomial (Fin 4) K} {d : ℕ}, P.IsHomogeneous d →
      aeval (fun i ↦ C (u i) * (X 0 : MvPolynomial (Fin 2) K) + C (w i) * X 1) P = 0 →
      P ∈ Ideal.span {f₁, f₂, g₁, g₂})
    (Λ : homogeneousSubmodule (Fin 4) K 2 →ₗ[K] K)
    (Λbar : homogeneousSubmodule (Fin 2) K 2 →ₗ[K] K)
    (hΛ_factor : ∀ (Q : MvPolynomial (Fin 4) K) (hQ : Q ∈ homogeneousSubmodule (Fin 4) K 2),
      Λ ⟨Q, hQ⟩ = Λbar ⟨aeval (fun i ↦ C (u i) * X 0 + C (w i) * X 1) Q,
        isHomogeneous_binarySubst u w hQ⟩)
    (hker_eq_span : Submodule.span K
      {(⟨aeval (fun i ↦ C (u i) * X 0 + C (w i) * X 1) g₁, isHomogeneous_binarySubst u w hg₁⟩ :
          homogeneousSubmodule (Fin 2) K 2),
       ⟨aeval (fun i ↦ C (u i) * X 0 + C (w i) * X 1) g₂, isHomogeneous_binarySubst u w hg₂⟩} =
      LinearMap.ker Λbar)
    {Q : MvPolynomial (Fin 4) K} (ha : Q ∈ gradedSoclePiece Λ 2) :
    Q ∈ Ideal.span {f₁, f₂, g₁, g₂} := by
  let Ψ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (fun i ↦ C (u i) * X 0 + C (w i) * X 1)
  have hQ2 := gradedSoclePiece_le_homogeneousSubmodule Λ 2 ha
  have hkerQ : ⟨Ψ Q, isHomogeneous_binarySubst u w hQ2⟩ ∈ LinearMap.ker Λbar := by
    rw [LinearMap.mem_ker, ← hΛ_factor Q hQ2, (mem_gradedSoclePiece_self_iff Λ hQ2).mp ha]
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hker_eq_span.symm ▸ hkerQ)
  have hdiff := hmem_Ψ (hQ2.sub ((hg₁.C_mul a).add (hg₂.C_mul b))) (by
    have h1 : Ψ (C a * g₁ + C b * g₂) = a • Ψ g₁ + b • Ψ g₂ := by simp [Ψ, smul_eq_C_mul]
    have hab' : Ψ Q = a • Ψ g₁ + b • Ψ g₂ := (congrArg Subtype.val hab).symm
    rw [map_sub, h1, ← hab', sub_self])
  have hQeq : Q = (Q - (C a * g₁ + C b * g₂)) + (C a * g₁ + C b * g₂) := by ring
  rw [hQeq]; exact Ideal.add_mem _ hdiff (Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))

section MainSocleTwo

variable {K : Type*} [Field K] {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) K}
  (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent K ![f₁, f₂])
  (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
  (hno : ∀ v : Fin 4 → AlgebraicClosure K, v ≠ 0 →
    eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f₁) = 0 →
    eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) f₂) = 0 →
    eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g₁) = 0 →
    eval v (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) g₂) = 0 → False)
  (Λ : homogeneousSubmodule (Fin 4) K 2 →ₗ[K] K) (hΛ : Λ ≠ 0)
  (hΛf₁ : ∀ P (hP : P ∈ homogeneousSubmodule (Fin 4) K 1), Λ ⟨f₁ * P, hf₁.mul hP⟩ = 0)
  (hΛf₂ : ∀ P (hP : P ∈ homogeneousSubmodule (Fin 4) K 1), Λ ⟨f₂ * P, hf₂.mul hP⟩ = 0)
  (hΛg₁ : Λ ⟨g₁, hg₁⟩ = 0) (hΛg₂ : Λ ⟨g₂, hg₂⟩ = 0)

include hf₁ hf₂ hfli hg₁ hg₂ hno hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂ in
/-- **Main Socle-2 Theorem (Ideal Equality)**:
`Ideal.span {f₁, f₂, g₁, g₂} = gradedSocleIdeal Λ`. -/
theorem gradedSocleIdeal_eq_span_quadric_ci :
    Ideal.span {f₁, f₂, g₁, g₂} = gradedSocleIdeal Λ := by
  classical
  obtain ⟨u, w, L₁, L₂, e, hli_uw, hu₁, hw₁, hu₂, hw₂, hL₁, hL₂,
    huL₁, hwL₁, huL₂, hwL₂, he0, he1, he2, he3, he_hom, he_symm_hom⟩ :=
    exists_plane_split hf₁ hf₂ hfli
  let Ψ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
    aeval (fun i ↦ C (u i) * X 0 + C (w i) * X 1)
  have hΨ_comp : Ψ.comp e.toAlgHom = aeval ![0, 0, (X 0 : MvPolynomial (Fin 2) K), X 1] := by
    apply algHom_ext; intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, aeval_X]; fin_cases k
    · change Ψ (e (X 0)) = 0; rw [he0, binarySubst_linear u w hf₁, hu₁, hw₁]; simp
    · change Ψ (e (X 1)) = 0; rw [he1, binarySubst_linear u w hf₂, hu₂, hw₂]; simp
    · change Ψ (e (X 2)) = X 0; rw [he2, binarySubst_linear u w hL₁, huL₁, hwL₁]; simp
    · change Ψ (e (X 3)) = X 1; rw [he3, binarySubst_linear u w hL₂, huL₂, hwL₂]; simp
  have hker_Ψ : ∀ {d : ℕ} {P : MvPolynomial (Fin 4) K}, P.IsHomogeneous d → Ψ P = 0 →
      ∃ Q₀ Q₁ : MvPolynomial (Fin 4) K,
        Q₀.IsHomogeneous (d - 1) ∧ Q₁.IsHomogeneous (d - 1) ∧ P = f₁ * Q₀ + f₂ * Q₁ := by
    intro d P hPd hP0
    have hproj : aeval ![0, 0, (X 0 : MvPolynomial (Fin 2) K), X 1] (e.symm P) = 0 := by
      rw [← hΨ_comp]; simp [hP0]
    obtain ⟨R₀, R₁, hR₀, hR₁, hR⟩ :=
      mem_span_X0_X1_of_aeval_proj_eq_zero (he_symm_hom d P hPd) hproj
    exact ⟨e R₀, e R₁, he_hom _ R₀ hR₀, he_hom _ R₁ hR₁,
      by simpa [map_add, map_mul, he0, he1] using congrArg e hR⟩
  let liftBin : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 4) K := aeval ![L₁, L₂]
  have hΨ_lift : ∀ q : MvPolynomial (Fin 2) K, Ψ (liftBin q) = q := by
    have hcomp : Ψ.comp liftBin = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply algHom_ext; intro i; fin_cases i
      · change Ψ (liftBin (X 0)) = X 0
        rw [show liftBin (X 0) = L₁ from by simp [liftBin], binarySubst_linear u w hL₁, huL₁, hwL₁]
        simp
      · change Ψ (liftBin (X 1)) = X 1
        rw [show liftBin (X 1) = L₂ from by simp [liftBin], binarySubst_linear u w hL₂, huL₂, hwL₂]
        simp
    exact DFunLike.congr_fun hcomp
  have hlift_hom : ∀ {d : ℕ} {q : MvPolynomial (Fin 2) K}, q.IsHomogeneous d →
      (liftBin q).IsHomogeneous d := fun {d q} hq ↦ by
    have hhom : ∀ i : Fin 2, (![L₁, L₂] i).IsHomogeneous 1 := fun i ↦ by fin_cases i <;> assumption
    simpa [liftBin, one_mul] using hq.aeval ![L₁, L₂] hhom
  let Λbar : homogeneousSubmodule (Fin 2) K 2 →ₗ[K] K :=
    { toFun q := Λ ⟨liftBin q.val, hlift_hom q.property⟩
      map_add' q₁ q₂ := by
        have h : (⟨liftBin (q₁ + q₂).val, hlift_hom (q₁ + q₂).property⟩ :
            homogeneousSubmodule (Fin 4) K 2) =
            ⟨liftBin q₁.val, hlift_hom q₁.property⟩ +
              ⟨liftBin q₂.val, hlift_hom q₂.property⟩ :=
          Subtype.ext (map_add liftBin q₁.val q₂.val)
        rw [h, map_add]
      map_smul' c q := by
        have h : (⟨liftBin (c • q).val, hlift_hom (c • q).property⟩ :
            homogeneousSubmodule (Fin 4) K 2) =
            c • ⟨liftBin q.val, hlift_hom q.property⟩ :=
          Subtype.ext (map_smul liftBin c q.val)
        rw [h, map_smul, RingHom.id_apply] }
  have hΛ_factor : ∀ (Q : MvPolynomial (Fin 4) K) (hQ : Q ∈ homogeneousSubmodule (Fin 4) K 2),
      Λ ⟨Q, hQ⟩ = Λbar ⟨Ψ Q, isHomogeneous_binarySubst u w hQ⟩ := fun Q hQ ↦ by
    obtain ⟨P₁, P₂, hP₁, hP₂, hP⟩ := hker_Ψ (hQ.sub (hlift_hom (isHomogeneous_binarySubst u w hQ)))
      (by rw [map_sub, hΨ_lift, sub_self])
    have hsub : (⟨Q, hQ⟩ : homogeneousSubmodule (Fin 4) K 2) =
        ⟨liftBin (Ψ Q), hlift_hom (isHomogeneous_binarySubst u w hQ)⟩ +
          ⟨f₁ * P₁, hf₁.mul hP₁⟩ + ⟨f₂ * P₂, hf₂.mul hP₂⟩ := by
      apply Subtype.ext; change Q = liftBin (Ψ Q) + f₁ * P₁ + f₂ * P₂; linear_combination hP
    rw [hsub, map_add, map_add, hΛf₁ P₁ hP₁, hΛf₂ P₂ hP₂, add_zero, add_zero]; rfl
  have hΛbar_ne : Λbar ≠ 0 := fun h0 ↦ hΛ (LinearMap.ext fun ⟨Q, hQ⟩ ↦ by
    rw [hΛ_factor Q hQ, h0, LinearMap.zero_apply, LinearMap.zero_apply])
  let g1p : homogeneousSubmodule (Fin 2) K 2 := ⟨Ψ g₁, isHomogeneous_binarySubst u w hg₁⟩
  let g2p : homogeneousSubmodule (Fin 2) K 2 := ⟨Ψ g₂, isHomogeneous_binarySubst u w hg₂⟩
  have hli_r := linearIndependent_restrictQuadric hf₁ hf₂ hg₁ hg₂ hno hli_uw hu₁ hw₁ hu₂ hw₂
  have hli_g : LinearIndependent K ![g1p, g2p] := by
    rw [Fintype.linearIndependent_iff] at hli_r ⊢; intro c hc; apply hli_r c; ext j
    have hj := congrArg (fun p : homogeneousSubmodule (Fin 2) K 2 ↦
      lcoeff K (Finsupp.single 0 (2 - j.val) + Finsupp.single 1 j.val) p.val) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, lcoeff_apply] at hj
    simpa [Fin.sum_univ_two, restrictQuadric_apply, Ψ, g1p, g2p] using hj
  have hfr_bin : Module.finrank K (homogeneousSubmodule (Fin 2) K 2) = 3 := by
    rw [(binTwoEquiv K).finrank_eq, Module.finrank_fin_fun]
  have _ : FiniteDimensional K (homogeneousSubmodule (Fin 2) K 2) :=
    (binTwoEquiv K).symm.finiteDimensional
  have _ : FiniteDimensional K (LinearMap.ker Λbar) := inferInstance
  have hker_eq_span : Submodule.span K {g1p, g2p} = LinearMap.ker Λbar := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.insert_subset_iff.mpr
        ⟨by rw [SetLike.mem_coe, LinearMap.mem_ker, ← hΛ_factor g₁ hg₁, hΛg₁],
         Set.singleton_subset_iff.mpr
          (by rw [SetLike.mem_coe, LinearMap.mem_ker, ← hΛ_factor g₂ hg₂, hΛg₂])⟩)) ?_
    have h1 : Module.finrank K (Submodule.span K {g1p, g2p}) = 2 := by
      rw [← Matrix.range_cons_cons_empty, finrank_span_eq_card hli_g, Fintype.card_fin]
    have hsurj : Function.Surjective Λbar := fun c ↦ by
      obtain ⟨q, hq⟩ := Function.ne_iff.mp
        (show (Λbar : _ → K) ≠ 0 from fun h ↦ hΛbar_ne (LinearMap.ext (congrFun h)))
      refine ⟨(c / Λbar q) • q, ?_⟩; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hq]
    have h2 := LinearMap.finrank_range_add_finrank_ker Λbar
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hfr_bin] at h2; omega
  have hmem_Ψ : ∀ {P : MvPolynomial (Fin 4) K} {d : ℕ}, P.IsHomogeneous d → Ψ P = 0 →
      P ∈ Ideal.span {f₁, f₂, g₁, g₂} := fun hPd hP0 ↦ by
    obtain ⟨P₁, P₂, _, _, hP⟩ := hker_Ψ hPd hP0; rw [hP]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have hdeg3_le : ∀ {H : MvPolynomial (Fin 4) K}, H.IsHomogeneous 3 →
      H ∈ Ideal.span {f₁, f₂, g₁, g₂} := fun {H} hH ↦
    deg3_mem_span_of_sylvester hg₁ hg₂ hL₁ hL₂ huL₁ hwL₁ huL₂ hwL₂
      (sylvesterMat_det_restrictQuadric_ne_zero hf₁ hf₂ hg₁ hg₂ hno hli_uw hu₁ hw₁ hu₂ hw₂)
      hmem_Ψ hH
  refine le_antisymm (Ideal.span_le.mpr fun x hx ↦ ?_) (by
    rw [gradedSocleIdeal_def, Ideal.span_le]; intro Q hQ
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hQ
    rcases Nat.lt_trichotomy a 2 with ha2 | rfl | ha2
    · interval_cases a
      · rw [deg0_socle_eq_zero hΛ ha]; exact Ideal.zero_mem _
      · have hQ1 := gradedSoclePiece_le_homogeneousSubmodule Λ 1 ha
        have hmem1 := (mem_gradedSoclePiece_iff_of_mem Λ (by decide : 1 ≤ 2) hQ1).mp ha
        have hker_step : ∀ (L : MvPolynomial (Fin 4) K) (hL : L.IsHomogeneous 1) (k : Fin 2),
            Ψ L = X k → (X k : MvPolynomial (Fin 2) K) * Ψ Q ∈ Submodule.span K {Ψ g₁, Ψ g₂} :=
          fun L hL k hLk ↦ by
            have hkerL : ⟨Ψ (L * Q), isHomogeneous_binarySubst u w (hL.mul hQ1)⟩ ∈
                LinearMap.ker Λbar := by
              rw [LinearMap.mem_ker, ← hΛ_factor _ (hL.mul hQ1), hmem1 L hL]
            obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hker_eq_span.symm ▸ hkerL)
            rw [← hLk, ← map_mul, (by simpa [g1p, g2p] using (congrArg Subtype.val hab).symm :
              Ψ (L * Q) = a • Ψ g₁ + b • Ψ g₂)]
            exact Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
        exact hmem_Ψ hQ1 (deg1_binary_vanish hf₁ hf₂ hg₁ hg₂ hno hli_uw hu₁ hw₁ hu₂ hw₂ hli_r hQ1
          (hker_step L₁ hL₁ 0 (by rw [binarySubst_linear u w hL₁, huL₁, hwL₁]; simp))
          (hker_step L₂ hL₂ 1 (by rw [binarySubst_linear u w hL₂, huL₂, hwL₂]; simp)))
    · exact deg2_socle_mem_span hg₁ hg₂ u w hmem_Ψ Λ Λbar hΛ_factor hker_eq_span ha
    · rw [gradedSoclePiece_of_gt Λ ha2] at ha
      have hQa : Q ∈ homogeneousSubmodule (Fin 4) K a := ha
      have hpow : Q ∈ (homogeneousSubmodule (Fin 4) K 1) ^ a := by
        simpa only [homogeneousSubmodule_one_pow] using hQa
      have hsplit : a = 3 + (a - 3) := (Nat.add_sub_of_le ha2).symm
      rw [hsplit, pow_add] at hpow
      refine Submodule.mul_induction_on hpow (fun x hx y _ ↦ ?_) (fun _ _ ↦ Ideal.add_mem _)
      have hx3 : x.IsHomogeneous 3 := by
        simpa only [← mem_homogeneousSubmodule, homogeneousSubmodule_one_pow] using hx
      exact Ideal.mul_mem_right y _ (hdeg3_le hx3))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxf₁ | hxf₂ | hxg₁ | hxg₂
  · rw [hxf₁]
    exact (mem_gradedSocleIdeal_iff_of_homogeneous Λ (by decide : 1 ≤ 2) hf₁).mpr fun P hP ↦ by
      rw [show (⟨P * f₁, _⟩ : homogeneousSubmodule (Fin 4) K 2) = ⟨f₁ * P, hf₁.mul hP⟩ from
        Subtype.ext (mul_comm P f₁)]; exact hΛf₁ P hP
  · rw [hxf₂]
    exact (mem_gradedSocleIdeal_iff_of_homogeneous Λ (by decide : 1 ≤ 2) hf₂).mpr fun P hP ↦ by
      rw [show (⟨P * f₂, _⟩ : homogeneousSubmodule (Fin 4) K 2) = ⟨f₂ * P, hf₂.mul hP⟩ from
        Subtype.ext (mul_comm P f₂)]; exact hΛf₂ P hP
  · rw [hxg₁]; exact (mem_gradedSocleIdeal_self_iff Λ hg₁).mpr hΛg₁
  · rw [hxg₂]; exact (mem_gradedSocleIdeal_self_iff Λ hg₂).mpr hΛg₂

include hf₁ hf₂ hfli hg₁ hg₂ hno hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂ in
/-- **Main Socle-2 Theorem (Degree-1 Characterization)**: a homogeneous linear form `Q` lies in
`gradedSocleIdeal Λ` iff `Q ∈ Submodule.span K {f₁, f₂}`. -/
theorem mem_gradedSocleIdeal_one_iff_mem_span_quadric_ci
    {Q : MvPolynomial (Fin 4) K} (hQ : Q.IsHomogeneous 1) :
    Q ∈ gradedSocleIdeal Λ ↔ Q ∈ Submodule.span K {f₁, f₂} := by
  rw [← gradedSocleIdeal_eq_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hno Λ hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂]
  refine ⟨fun hQI ↦ ?_, fun hQsp ↦ ?_⟩
  · have hsp : ({f₁, f₂, g₁, g₂} : Set (MvPolynomial (Fin 4) K)) = Set.range ![f₁, f₂, g₁, g₂] := by
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons,
        Matrix.range_empty, Set.union_empty, Set.singleton_union, Set.singleton_union,
        Set.singleton_union]
    rw [hsp, Ideal.mem_span_range_iff_exists_fun] at hQI; obtain ⟨c, hc⟩ := hQI
    have hc1 := congrArg (homogeneousComponent 1) hc
    rw [homogeneousComponent_eq_self hQ, Fin.sum_univ_four, map_add, map_add, map_add] at hc1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hf₁.homogeneousComponent_mul_right, hf₂.homogeneousComponent_mul_right,
      hg₁.homogeneousComponent_mul_right, hg₂.homogeneousComponent_mul_right] at hc1
    simp only [Nat.sub_self, homogeneousComponent_zero, show ¬ 2 ≤ 1 by decide,
      ↓reduceIte, add_zero] at hc1
    rw [← hc1, Submodule.mem_span_pair]
    exact ⟨(c 0).coeff 0, (c 1).coeff 0, by simp [smul_eq_C_mul]⟩
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hQsp
    simp_rw [smul_eq_C_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ (C a) (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ (C b) (Ideal.subset_span (by simp)))

include hf₁ hf₂ hfli hg₁ hg₂ hno hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂ in
/-- **Main Socle-2 Theorem (Gram Kernel)**: `LinearMap.ker (quadraticGramMatrix Λ).mulVecLin`
equals `Submodule.span K {coeffVec f₁, coeffVec f₂}`. -/
theorem ker_mulVecLin_quadraticGramMatrix_quadric_ci :
    LinearMap.ker (quadraticGramMatrix Λ).mulVecLin =
      Submodule.span K {coeffVec f₁, coeffVec f₂} := by
  ext v
  have hv1 : (∑ j : Fin 4, C (v j) * X j).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun j _ ↦ isHomogeneous_C_mul_X (v j) j
  rw [mem_ker_mulVecLin_quadraticGramMatrix_iff,
    mem_gradedSocleIdeal_one_iff_mem_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hno Λ hΛ hΛf₁ hΛf₂
      hΛg₁ hΛg₂ hv1,
    Submodule.mem_span_pair, Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩, fun ⟨a, b, hab⟩ ↦ ⟨a, b, ?_⟩⟩
  · simpa only [map_add, map_smul, coeffVec_linearForm] using congrArg coeffVec hab
  · have h : (⟨∑ j : Fin 4, C (v j) * X j, hv1⟩ : homogeneousSubmodule (Fin 4) K 1) =
        a • ⟨f₁, hf₁⟩ + b • ⟨f₂, hf₂⟩ := by
      apply (homogeneousOneEquiv (Fin 4) K).injective
      simp only [map_add, map_smul, homogeneousOneEquiv_apply]
      rw [coeffVec_linearForm v]; exact hab.symm
    have hval := congrArg Subtype.val h
    simp only [Submodule.coe_add, Submodule.coe_smul] at hval; exact hval.symm

include hf₁ hf₂ hfli hg₁ hg₂ hno hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂ in
/-- **Main Socle-2 Theorem (Gram Rank)**: `Matrix.rank (quadraticGramMatrix Λ) = 2`. -/
theorem rank_quadraticGramMatrix_quadric_ci : Matrix.rank (quadraticGramMatrix Λ) = 2 := by
  have hker := ker_mulVecLin_quadraticGramMatrix_quadric_ci
    hf₁ hf₂ hfli hg₁ hg₂ hno Λ hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂
  have hfr_ker : Module.finrank K (LinearMap.ker (quadraticGramMatrix Λ).mulVecLin) = 2 := by
    rw [hker, ← Matrix.range_cons_cons_empty,
      finrank_span_eq_card (linearIndependent_coeffVec hf₁ hf₂ hfli), Fintype.card_fin]
  have hrn := LinearMap.finrank_range_add_finrank_ker (quadraticGramMatrix Λ).mulVecLin
  rw [Module.finrank_fin_fun, hfr_ker, Matrix.finrank_range_mulVecLin] at hrn; omega

end MainSocleTwo

/-- Smooth-cubic corollary: if
`MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (f₁ * g₁ + f₂ * g₂)` is smooth of degree
`3`, then `Ideal.span {f₁, f₂, g₁, g₂} = gradedSocleIdeal Λ`. -/
theorem gradedSocleIdeal_eq_span_of_isSmoothHypersurfaceForm {K : Type*} [Field K]
    {f₁ f₂ g₁ g₂ : MvPolynomial (Fin 4) K}
    (hf₁ : f₁.IsHomogeneous 1) (hf₂ : f₂.IsHomogeneous 1) (hfli : LinearIndependent K ![f₁, f₂])
    (hg₁ : g₁.IsHomogeneous 2) (hg₂ : g₂.IsHomogeneous 2)
    (hs : IsSmoothHypersurfaceForm 3
      (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (f₁ * g₁ + f₂ * g₂)))
    (Λ : homogeneousSubmodule (Fin 4) K 2 →ₗ[K] K) (hΛ : Λ ≠ 0)
    (hΛf₁ : ∀ P (hP : P ∈ homogeneousSubmodule (Fin 4) K 1), Λ ⟨f₁ * P, hf₁.mul hP⟩ = 0)
    (hΛf₂ : ∀ P (hP : P ∈ homogeneousSubmodule (Fin 4) K 1), Λ ⟨f₂ * P, hf₂.mul hP⟩ = 0)
    (hΛg₁ : Λ ⟨g₁, hg₁⟩ = 0) (hΛg₂ : Λ ⟨g₂, hg₂⟩ = 0) :
    Ideal.span {f₁, f₂, g₁, g₂} = gradedSocleIdeal Λ :=
  gradedSocleIdeal_eq_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂
    (fun _ hv hf₁' hf₂' hg₁' hg₂' ↦ no_common_nonzero_zero_map_of_isSmoothHypersurfaceForm
      (algebraMap K (AlgebraicClosure K)) hs hv hf₁' hf₂' hg₁' hg₂')
    Λ hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂

end QuadricCompleteIntersectionSocle

/-! ### Part 3: Under standard Lean axioms Nontrivial Witnesses over `ℚ` -/

section RationalWitnesses

private theorem single_add_single_eq_iff {α : Type*} (i j a b : α) :
    Finsupp.single i (1 : ℕ) + Finsupp.single j 1 = Finsupp.single a 1 + Finsupp.single b 1 ↔
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  classical
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm _ _]⟩
  have hi := DFunLike.congr_fun h i
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply] at hi
  by_cases hia : i = a
  · subst hia; exact Or.inl ⟨rfl, (Finsupp.single_left_inj one_ne_zero).mp (add_left_cancel h)⟩
  · by_cases hib : i = b
    · subst hib; rw [add_comm (Finsupp.single a 1)] at h
      exact Or.inr ⟨rfl, (Finsupp.single_left_inj one_ne_zero).mp (add_left_cancel h)⟩
    · simp [hia, hib] at hi

/-- Concrete degree-`2` functional on `MvPolynomial (Fin 4) ℚ` sending
`X 0 * X 2, X 0 * X 3, X 1 * X 2, X 1 * X 3` to `1` and all other degree-`2` monomials to `0`. -/
noncomputable def quadricWitnessFunctional : homogeneousSubmodule (Fin 4) ℚ 2 →ₗ[ℚ] ℚ :=
  let s (i j : Fin 4) : Fin 4 →₀ ℕ := Finsupp.single i 1 + Finsupp.single j 1
  (lcoeff ℚ (s 0 2) + lcoeff ℚ (s 0 3) + lcoeff ℚ (s 1 2) + lcoeff ℚ (s 1 3)).comp
    (homogeneousSubmodule (Fin 4) ℚ 2).subtype

/-- Evaluation of `quadricWitnessFunctional` on monomial products `X i * X j`. -/
@[simp, grind =]
theorem quadricWitnessFunctional_X_mul_X (i j : Fin 4) :
    quadricWitnessFunctional ⟨X i * X j, (isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ j)⟩ =
      if (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∨ (j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3) then 1 else 0 := by
  have hc : ∀ a b : Fin 4, (X i * X j : MvPolynomial (Fin 4) ℚ).coeff
      (Finsupp.single a 1 + Finsupp.single b 1) =
      if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0 := fun a b ↦ by
    rw [← pow_one (X i : MvPolynomial (Fin 4) ℚ), ← pow_one (X j : MvPolynomial (Fin 4) ℚ),
      X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
    simp only [single_add_single_eq_iff]
  simp only [quadricWitnessFunctional, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearMap.add_apply, lcoeff_apply, hc]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem quadricWitnessFunctional_diff_mul_eq_zero {a b : Fin 4}
    (hab : (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)) (P : MvPolynomial (Fin 4) ℚ)
    (hP : P ∈ homogeneousSubmodule (Fin 4) ℚ 1) :
    quadricWitnessFunctional ⟨(X a - X b) * P,
      ((isHomogeneous_X ℚ a).sub (isHomogeneous_X ℚ b)).mul hP⟩ = 0 := by
  have hsum : (⟨(X a - X b) * P,
        ((isHomogeneous_X ℚ a).sub (isHomogeneous_X ℚ b)).mul hP⟩ :
        homogeneousSubmodule (Fin 4) ℚ 2) =
      ∑ i : Fin 4, coeffVec P i •
        (⟨X a * X i, (isHomogeneous_X ℚ a).mul (isHomogeneous_X ℚ i)⟩ -
         ⟨X b * X i, (isHomogeneous_X ℚ b).mul (isHomogeneous_X ℚ i)⟩) := by
    apply Subtype.ext; dsimp only
    conv_lhs => rw [← linearForm_coeffVec (show P.IsHomogeneous 1 from hP)]
    simp only [Finset.mul_sum, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      AddSubgroupClass.coe_sub, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, map_sub, quadricWitnessFunctional_X_mul_X, quadricWitnessFunctional_X_mul_X]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> simp

private theorem quadricWitnessFunctional_sum_eq_zero (i j : Fin 4)
    (hij : (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) :
    quadricWitnessFunctional ⟨X i ^ 2 + X i * X j + X j ^ 2,
      ((isHomogeneous_X ℚ i).pow 2).add ((isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ j)) |>.add
        ((isHomogeneous_X ℚ j).pow 2)⟩ = 0 := by
  have h : (⟨X i ^ 2 + X i * X j + X j ^ 2,
        ((isHomogeneous_X ℚ i).pow 2).add ((isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ j)) |>.add
          ((isHomogeneous_X ℚ j).pow 2)⟩ : homogeneousSubmodule (Fin 4) ℚ 2) =
      ⟨X i * X i, (isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ i)⟩ +
      ⟨X i * X j, (isHomogeneous_X ℚ i).mul (isHomogeneous_X ℚ j)⟩ +
      ⟨X j * X j, (isHomogeneous_X ℚ j).mul (isHomogeneous_X ℚ j)⟩ :=
    Subtype.ext (by simp [sq])
  rw [h, map_add, map_add, quadricWitnessFunctional_X_mul_X, quadricWitnessFunctional_X_mul_X,
    quadricWitnessFunctional_X_mul_X]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- Positive witness over `ℚ`:
`gradedSocleIdeal quadricWitnessFunctional = Ideal.span {f₁, f₂, g₁, g₂}` and
`Matrix.rank (quadraticGramMatrix quadricWitnessFunctional) = 2`. -/
theorem socleIdeal_quadric_ci_pos_witness :
    let f₁ : MvPolynomial (Fin 4) ℚ := X 0 - X 1
    let f₂ : MvPolynomial (Fin 4) ℚ := X 2 - X 3
    let g₁ : MvPolynomial (Fin 4) ℚ := X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2
    let g₂ : MvPolynomial (Fin 4) ℚ := X 2 ^ 2 + X 2 * X 3 + X 3 ^ 2
    gradedSocleIdeal quadricWitnessFunctional = Ideal.span {f₁, f₂, g₁, g₂} ∧
      Matrix.rank (quadraticGramMatrix quadricWitnessFunctional) = 2 := by
  intro f₁ f₂ g₁ g₂
  have hf₁ : f₁.IsHomogeneous 1 := (isHomogeneous_X ℚ 0).sub (isHomogeneous_X ℚ 1)
  have hf₂ : f₂.IsHomogeneous 1 := (isHomogeneous_X ℚ 2).sub (isHomogeneous_X ℚ 3)
  have hg₁ : g₁.IsHomogeneous 2 := ((isHomogeneous_X ℚ 0).pow 2).add
    ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)) |>.add ((isHomogeneous_X ℚ 1).pow 2)
  have hg₂ : g₂.IsHomogeneous 2 := ((isHomogeneous_X ℚ 2).pow 2).add
    ((isHomogeneous_X ℚ 2).mul (isHomogeneous_X ℚ 3)) |>.add ((isHomogeneous_X ℚ 3).pow 2)
  have hfli : LinearIndependent ℚ ![f₁, f₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrArg (fun p ↦ coeffVec p 0) hc; have h2 := congrArg (fun p ↦ coeffVec p 2) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, f₁, f₂, map_sub] at h0 h2
    have hc0 : c 0 = 0 := by simpa using h0
    have hc1 : c 1 = 0 := by simpa using h2
    intro i; fin_cases i <;> assumption
  have hno : ∀ v : Fin 4 → AlgebraicClosure ℚ, v ≠ 0 →
      eval v (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f₁) = 0 →
      eval v (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) f₂) = 0 →
      eval v (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) g₁) = 0 →
      eval v (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) g₂) = 0 → False := by
    intro v hv hvf1 hvf2 hvg1 hvg2
    simp only [f₁, f₂, map_sub, map_X, eval_X] at hvf1 hvf2
    simp only [g₁, g₂, map_add, map_mul, map_pow, map_X, eval_X] at hvg1 hvg2
    have hv01 : v 0 = v 1 := sub_eq_zero.mp hvf1
    have hv23 : v 2 = v 3 := sub_eq_zero.mp hvf2
    have hv0_sq : (3 : AlgebraicClosure ℚ) * v 0 ^ 2 = 0 := by
      rw [← hv01] at hvg1; linear_combination hvg1
    have hv2_sq : (3 : AlgebraicClosure ℚ) * v 2 ^ 2 = 0 := by
      rw [← hv23] at hvg2; linear_combination hvg2
    have h3 : (3 : AlgebraicClosure ℚ) ≠ 0 := by norm_num
    have hv0 : v 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv0_sq).resolve_left h3)
    have hv2 : v 2 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv2_sq).resolve_left h3)
    exact hv (funext fun i ↦ by fin_cases i <;>
      [exact hv0; exact hv01 ▸ hv0; exact hv2; exact hv23 ▸ hv2])
  have hΛ : quadricWitnessFunctional ≠ 0 := fun h0 ↦ by
    have := DFunLike.congr_fun h0 ⟨X 0 * X 2, (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 2)⟩
    rw [quadricWitnessFunctional_X_mul_X] at this; norm_num at this
  have hΛf₁ := quadricWitnessFunctional_diff_mul_eq_zero (Or.inl ⟨rfl, rfl⟩)
  have hΛf₂ := quadricWitnessFunctional_diff_mul_eq_zero (Or.inr ⟨rfl, rfl⟩)
  have hΛg₁ := quadricWitnessFunctional_sum_eq_zero 0 1 (Or.inl ⟨rfl, rfl⟩)
  have hΛg₂ := quadricWitnessFunctional_sum_eq_zero 2 3 (Or.inr ⟨rfl, rfl⟩)
  exact ⟨(gradedSocleIdeal_eq_span_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hno _ hΛ
      hΛf₁ hΛf₂ hΛg₁ hΛg₂).symm,
    rank_quadraticGramMatrix_quadric_ci hf₁ hf₂ hfli hg₁ hg₂ hno _ hΛ hΛf₁ hΛf₂ hΛg₁ hΛg₂⟩

/-- Common-zero sharpness witness over `ℚ`: when `g₁ = X 2^2` and `g₂ = X 2 * X 3` share the
projective zero `(1, 1, 0, 0)` on `{X 0 - X 1 = 0, X 2 - X 3 = 0}`, `X 0^2` belongs to
`gradedSocleIdeal quadricWitnessFunctional` but not to `Ideal.span {f₁, f₂, g₁, g₂}`. -/
theorem socleIdeal_quadric_ci_common_zero_witness :
    let f₁ : MvPolynomial (Fin 4) ℚ := X 0 - X 1
    let f₂ : MvPolynomial (Fin 4) ℚ := X 2 - X 3
    let g₁ : MvPolynomial (Fin 4) ℚ := X 2 ^ 2
    let g₂ : MvPolynomial (Fin 4) ℚ := X 2 * X 3
    let hg₁ : g₁ ∈ homogeneousSubmodule (Fin 4) ℚ 2 := (isHomogeneous_X ℚ 2).pow 2
    let hg₂ : g₂ ∈ homogeneousSubmodule (Fin 4) ℚ 2 :=
      (isHomogeneous_X ℚ 2).mul (isHomogeneous_X ℚ 3)
    quadricWitnessFunctional ⟨g₁, hg₁⟩ = 0 ∧ quadricWitnessFunctional ⟨g₂, hg₂⟩ = 0 ∧
      (X 0 : MvPolynomial (Fin 4) ℚ) ^ 2 ∈ gradedSocleIdeal quadricWitnessFunctional ∧
      (X 0 : MvPolynomial (Fin 4) ℚ) ^ 2 ∉ Ideal.span {f₁, f₂, g₁, g₂} ∧
      gradedSocleIdeal quadricWitnessFunctional ≠ Ideal.span {f₁, f₂, g₁, g₂} := by
  intro f₁ f₂ g₁ g₂ hg₁ hg₂
  have hx02 : (X 0 : MvPolynomial (Fin 4) ℚ) ^ 2 ∈ homogeneousSubmodule (Fin 4) ℚ 2 :=
    (isHomogeneous_X ℚ 0).pow 2
  have hΛg1 : quadricWitnessFunctional ⟨g₁, hg₁⟩ = 0 := by
    have h : (⟨g₁, hg₁⟩ : homogeneousSubmodule (Fin 4) ℚ 2) =
        ⟨X 2 * X 2, (isHomogeneous_X ℚ 2).mul (isHomogeneous_X ℚ 2)⟩ := Subtype.ext (sq (X 2))
    rw [h, quadricWitnessFunctional_X_mul_X]; norm_num
  have hΛg2 : quadricWitnessFunctional ⟨g₂, hg₂⟩ = 0 := by
    rw [quadricWitnessFunctional_X_mul_X]; norm_num
  have hΛx0 : quadricWitnessFunctional ⟨X 0 ^ 2, hx02⟩ = 0 := by
    have h : (⟨X 0 ^ 2, hx02⟩ : homogeneousSubmodule (Fin 4) ℚ 2) =
        ⟨X 0 * X 0, (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 0)⟩ := Subtype.ext (sq (X 0))
    rw [h, quadricWitnessFunctional_X_mul_X]; norm_num
  have hx0_mem : (X 0 : MvPolynomial (Fin 4) ℚ) ^ 2 ∈ gradedSocleIdeal quadricWitnessFunctional :=
    (mem_gradedSocleIdeal_self_iff quadricWitnessFunctional hx02).mpr hΛx0
  have hx0_not : (X 0 : MvPolynomial (Fin 4) ℚ) ^ 2 ∉ Ideal.span {f₁, f₂, g₁, g₂} := by
    intro hmem
    have hle : Ideal.span {f₁, f₂, g₁, g₂} ≤ RingHom.ker (eval ![1, 1, 0, 0]) := by
      rw [Ideal.span_le]; intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [RingHom.mem_ker, f₁, f₂, g₁, g₂]
    have h0 := hle hmem; simp [RingHom.mem_ker] at h0
  exact ⟨hΛg1, hΛg2, hx0_mem, hx0_not, fun heq ↦ hx0_not (heq ▸ hx0_mem)⟩

end RationalWitnesses

end MvPolynomial

end

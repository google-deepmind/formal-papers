module

public import PaperLib.Probability.HaarFactorization.Basic

/-!
# Conditional Gaussian Matrix Replacement and Conjugation Invariance

Zero non-degeneracy, complex-conjugation (`star`) and conjugate-transpose invariance, conditional
row/column replacement identities via Fubini product factorizations, and combined random
unitary/orthogonal invariance for i.i.d. real and complex Gaussian matrix laws.

## Main declarations

* `ProbabilityTheory.nullSingletonClass_stdRealVecMeasure`,
  `ProbabilityTheory.nullSingletonClass_stdComplexGaussian`,
  `ProbabilityTheory.nullSingletonClass_stdComplexVecMeasure`,
  `ProbabilityTheory.stdRealVecMeasure_singleton_zero`,
  `ProbabilityTheory.stdComplexVecMeasure_singleton_zero`: non-degeneracy of real and complex
  standard Gaussian vectors at zero.
* `ProbabilityTheory.map_star_stdComplexGaussian`,
  `ProbabilityTheory.map_star_stdComplexVecMeasure`,
  `ProbabilityTheory.map_conjTranspose_matMeasure`: complex conjugation invariance on vectors and
  conjugate-transpose invariance on i.i.d. product matrix measures.
* `ProbabilityTheory.map_rowReplace_matMeasure`, `ProbabilityTheory.map_colReplace_matMeasure`,
  `ProbabilityTheory.map_prod_snd_rowReplace`, `ProbabilityTheory.map_prod_snd_colReplace`:
  unconditional and conditional row/column replacement invariance on `matMeasure`.
* `ProbabilityTheory.map_prod_snd_colReplace_mul`,
  `ProbabilityTheory.map_prod_snd_mul_rowReplace`,
  `ProbabilityTheory.map_prod_snd_colReplace_mul_real`,
  `ProbabilityTheory.map_prod_snd_mul_rowReplace_real`,
  `ProbabilityTheory.map_prod_snd_colReplace_mul_complex`,
  `ProbabilityTheory.map_prod_snd_mul_rowReplace_complex`,
  `ProbabilityTheory.map_prod_snd_mul_rowReplace_star_complex`: combined conditional Gaussian
  replacement followed by right or left measurable unitary transformation.

## References

* Yue M. Lu, *Householder Dice: A Matrix-Free Algorithm for Simulating Dynamics on Gaussian and
  Random Orthogonal Ensembles*, arXiv:2101.07464 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix

namespace ProbabilityTheory

/-! ### Non-degeneracy at zero and conjugation invariance -/

section NonDegeneracyAndStar

private lemma continuous_complexPair : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ) := by
  have h : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
      fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    ext ⟨a, b⟩; simp [Complex.ext_iff]
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

/-- `stdRealVecMeasure (m + 1)` assigns zero measure to every singleton. -/
instance nullSingletonClass_stdRealVecMeasure (m : ℕ) :
    NullSingletonClass (stdRealVecMeasure (m + 1)) := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [stdRealVecMeasure_def]
  exact Measure.pi_nullSingletonClass (0 : Fin (m + 1))

/-- The singleton `{0}` has measure zero under `stdRealVecMeasure (m + 1)`. -/
theorem stdRealVecMeasure_singleton_zero (m : ℕ) :
    stdRealVecMeasure (m + 1) {0} = 0 :=
  measure_singleton 0

/-- `stdComplexGaussian` assigns zero measure to every singleton. -/
instance nullSingletonClass_stdComplexGaussian :
    NullSingletonClass stdComplexGaussian := by
  refine ⟨fun z ↦ ?_⟩
  rw [stdComplexGaussian_def, Measure.map_apply continuous_complexPair.measurable
    (measurableSet_singleton z)]
  have hpre : (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ⁻¹' {z} ⊆ ({z.re} : Set ℝ) ×ˢ Set.univ := by
    intro p hp
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Complex.ext_iff] at hp
    exact ⟨hp.1, Set.mem_univ _⟩
  refine measure_mono_null hpre ?_
  have h0 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [Measure.prod_prod, measure_singleton z.re, zero_mul]

/-- The singleton `{0}` has measure zero under `stdComplexGaussian`. -/
theorem stdComplexGaussian_singleton_zero :
    stdComplexGaussian ({0} : Set ℂ) = 0 :=
  measure_singleton 0

/-- `stdComplexVecMeasure (m + 1)` assigns zero measure to every singleton. -/
instance nullSingletonClass_stdComplexVecMeasure (m : ℕ) :
    NullSingletonClass (stdComplexVecMeasure (m + 1)) := by
  rw [stdComplexVecMeasure_def]
  exact Measure.pi_nullSingletonClass (0 : Fin (m + 1))

/-- The singleton `{0}` has measure zero under `stdComplexVecMeasure (m + 1)`. -/
theorem stdComplexVecMeasure_singleton_zero (m : ℕ) :
    stdComplexVecMeasure (m + 1) {0} = 0 :=
  measure_singleton 0

/-- Complex conjugation preserves `stdComplexGaussian`. -/
theorem map_star_stdComplexGaussian :
    stdComplexGaussian.map star = stdComplexGaussian := by
  have hneg : (gaussianReal 0 1).map (fun y : ℝ ↦ -y) = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hpair_eq : (star ∘ fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) =
      (fun p : ℝ × ℝ ↦ (⟨p.1, p.2⟩ : ℂ)) ∘ (Prod.map id fun y : ℝ ↦ -y) := by
    funext ⟨a, b⟩
    apply Complex.ext <;> simp
  have hneg_meas : Measurable (fun y : ℝ ↦ -y) := continuous_neg.measurable
  rw [stdComplexGaussian_def,
    Measure.map_map continuous_star.measurable continuous_complexPair.measurable, hpair_eq,
    ← Measure.map_map continuous_complexPair.measurable (measurable_id.prodMap hneg_meas),
    ← Measure.map_prod_map _ _ measurable_id hneg_meas, Measure.map_id, hneg]

/-- Entrywise complex conjugation preserves `stdComplexVecMeasure m`. -/
theorem map_star_stdComplexVecMeasure (m : ℕ) :
    (stdComplexVecMeasure m).map (star : (Fin m → ℂ) → (Fin m → ℂ)) = stdComplexVecMeasure m := by
  have hstar_fn : (star : (Fin m → ℂ) → (Fin m → ℂ)) = fun v i ↦ star (v i) := rfl
  rw [stdComplexVecMeasure_def, hstar_fn,
    Measure.pi_map_pi fun _ ↦ continuous_star.aemeasurable]
  congr 1; funext _; exact map_star_stdComplexGaussian

/-- Conjugate-transpose maps `matMeasure μ₀ p n` to `matMeasure μ₀ n p` whenever `star` preserves
`μ₀`. -/
theorem map_conjTranspose_matMeasure {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    (hstar_meas : Measurable (star : 𝕜 → 𝕜)) (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀]
    (hstar : μ₀.map star = μ₀) (p n : ℕ) :
    (matMeasure μ₀ p n).map Matrix.conjTranspose = matMeasure μ₀ n p := by
  let rowStar : (Fin n → 𝕜) → (Fin n → 𝕜) := fun v j ↦ star (v j)
  have hrowStar : Measurable rowStar :=
    measurable_pi_iff.mpr fun j ↦ hstar_meas.comp (measurable_pi_apply j)
  let matStar : Matrix (Fin p) (Fin n) 𝕜 → Matrix (Fin p) (Fin n) 𝕜 :=
    fun A ↦ Matrix.of fun i ↦ rowStar (A i)
  have hmatStar : Measurable matStar :=
    measurable_pi_iff.mpr fun i ↦ hrowStar.comp (measurable_pi_apply i)
  have hcomp :
      (Matrix.conjTranspose : Matrix (Fin p) (Fin n) 𝕜 → Matrix (Fin n) (Fin p) 𝕜) =
      Matrix.transpose ∘ matStar := by
    ext A j i
    rfl
  have hmap_matStar : (matMeasure μ₀ p n).map matStar = matMeasure μ₀ p n := by
    have hrow_map :
        (Measure.pi fun _ : Fin n ↦ μ₀).map rowStar = Measure.pi fun _ : Fin n ↦ μ₀ := by
      rw [show rowStar = fun v j ↦ star (v j) from rfl,
        Measure.pi_map_pi fun _ ↦ hstar_meas.aemeasurable]
      congr 1; funext _; exact hstar
    rw [matMeasure_def]
    change (Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀).map
        (fun (A : Fin p → Fin n → 𝕜) i ↦ rowStar (A i)) =
      Measure.pi fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ μ₀
    rw [Measure.pi_map_pi fun _ ↦ hrowStar.aemeasurable]
    congr 1; funext _; exact hrow_map
  rw [hcomp, ← Measure.map_map measurable_matrix_transpose hmatStar, hmap_matStar,
    map_transpose_matMeasure]

/-- Conjugate-transpose maps `stdRealMatrixMeasure p n` to `stdRealMatrixMeasure n p`. -/
theorem map_conjTranspose_stdRealMatrixMeasure (p n : ℕ) :
    (stdRealMatrixMeasure p n).map Matrix.conjTranspose = stdRealMatrixMeasure n p := by
  rw [stdRealMatrixMeasure_eq_matMeasure, stdRealMatrixMeasure_eq_matMeasure]
  exact map_conjTranspose_matMeasure measurable_id (gaussianReal 0 1) Measure.map_id p n

/-- Conjugate-transpose maps `stdComplexMatrixMeasure p n` to `stdComplexMatrixMeasure n p`. -/
theorem stdComplexMatrixMeasure_map_conjTranspose (p n : ℕ) :
    (stdComplexMatrixMeasure p n).map Matrix.conjTranspose = stdComplexMatrixMeasure n p := by
  rw [stdComplexMatrixMeasure_eq_matMeasure, stdComplexMatrixMeasure_eq_matMeasure]
  exact map_conjTranspose_matMeasure continuous_star.measurable stdComplexGaussian
    map_star_stdComplexGaussian p n

end NonDegeneracyAndStar

/-! ### Row and column replacement invariance on `matMeasure` -/

section Replacement

/-- Replacing row `k` of an i.i.d. `m × n` matrix `G` with an independent i.i.d. row `w` preserves
`matMeasure μ₀ m n`. -/
theorem map_rowReplace_matMeasure {𝕜 : Type*} [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] {m n : ℕ} (k : Fin m) :
    ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n)).map
        (fun x : (Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜 ↦ rowReplace k x.2 x.1) =
      matMeasure μ₀ m n := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m' =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ (Fin n → 𝕜)) k
    let νrow : Measure (Fin n → 𝕜) := Measure.pi fun _ : Fin n ↦ μ₀
    let stripRow : (Fin n → 𝕜) × Matrix (Fin (m' + 1)) (Fin n) 𝕜 →
        (Fin n → 𝕜) × (Fin m' → Fin n → 𝕜) :=
      fun x ↦ (x.1, (e x.2).2)
    let reass : (Fin n → 𝕜) × (Fin m' → Fin n → 𝕜) → Matrix (Fin (m' + 1)) (Fin n) 𝕜 :=
      fun y ↦ Matrix.of (e.symm y)
    have hstrip : Measurable stripRow :=
      measurable_fst.prodMk (measurable_snd.comp (e.measurable.comp measurable_snd))
    have hreass_meas : Measurable reass :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp e.symm.measurable)
    have hreass : (fun x : (Fin n → 𝕜) × Matrix (Fin (m' + 1)) (Fin n) 𝕜 ↦
          rowReplace k x.2 x.1) =
        reass ∘ stripRow := by
      funext x
      ext i j
      change rowReplace k x.2 x.1 i j =
        (Fin.insertNth (α := fun _ ↦ Fin n → 𝕜) k x.1 (fun t ↦ x.2 (k.succAbove t)) :
          Fin (m' + 1) → Fin n → 𝕜) i j
      by_cases hik : i = k
      · subst hik
        rw [Fin.insertNth_apply_same, rowReplace_apply_self]
      · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hik
        rw [← ht, Fin.insertNth_apply_succAbove, rowReplace_apply_of_ne (Fin.succAbove_ne k t)]
    have he_map : (matMeasure μ₀ (m' + 1) n).map (fun A : Matrix (Fin (m' + 1)) (Fin n) 𝕜 ↦ e A) =
        νrow.prod (Measure.pi fun _ : Fin m' ↦ νrow) := by
      rw [matMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ νrow) k).map_eq
    have hstrip_map : (νrow.prod (matMeasure μ₀ (m' + 1) n)).map stripRow =
        νrow.prod (Measure.pi fun _ : Fin m' ↦ νrow) := by
      let eMat : Matrix (Fin (m' + 1)) (Fin n) 𝕜 → (Fin n → 𝕜) × (Fin m' → Fin n → 𝕜) :=
        fun A ↦ e A
      let step1 : (Fin n → 𝕜) × Matrix (Fin (m' + 1)) (Fin n) 𝕜 →
          (Fin n → 𝕜) × ((Fin n → 𝕜) × (Fin m' → Fin n → 𝕜)) := Prod.map id eMat
      let step2 : (Fin n → 𝕜) × ((Fin n → 𝕜) × (Fin m' → Fin n → 𝕜)) →
          (Fin n → 𝕜) × (Fin m' → Fin n → 𝕜) := Prod.map id Prod.snd
      have hcomp : stripRow = step2 ∘ step1 := rfl
      have heMat : Measurable eMat := e.measurable
      rw [hcomp, ← Measure.map_map (measurable_id.prodMap measurable_snd)
        (measurable_id.prodMap heMat),
        ← Measure.map_prod_map _ _ measurable_id heMat, Measure.map_id, he_map,
        ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hes_map : (νrow.prod (Measure.pi fun _ : Fin m' ↦ νrow)).map reass =
        matMeasure μ₀ (m' + 1) n := by
      rw [matMeasure_def]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ νrow) k).symm.map_eq
    rw [hreass, ← Measure.map_map hreass_meas hstrip, hstrip_map, hes_map]

/-- Replacing column `k` of an i.i.d. `m × n` matrix `G` with an independent i.i.d. column `u`
preserves `matMeasure μ₀ m n`. -/
theorem map_colReplace_matMeasure {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] {m n : ℕ} (k : Fin n) :
    ((Measure.pi fun _ : Fin m ↦ μ₀).prod (matMeasure μ₀ m n)).map
        (fun x : (Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜 ↦ colReplace k x.2 x.1) =
      matMeasure μ₀ m n := by
  let sw : (Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜 → (Fin m → 𝕜) × Matrix (Fin n) (Fin m) 𝕜 :=
    Prod.map id Matrix.transpose
  let repl : (Fin m → 𝕜) × Matrix (Fin n) (Fin m) 𝕜 → Matrix (Fin n) (Fin m) 𝕜 :=
    fun y ↦ rowReplace k y.2 y.1
  have hsw : Measurable sw := measurable_id.prodMap measurable_matrix_transpose
  have hrepl : Measurable repl :=
    (measurable_rowReplace k).comp (measurable_snd.prodMk measurable_fst)
  have hcomp : (fun x : (Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜 ↦ colReplace k x.2 x.1) =
      Matrix.transpose ∘ repl ∘ sw := by
    ext x i j
    simp only [Function.comp_apply, Matrix.transpose_apply, repl, sw]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hsw_map : ((Measure.pi fun _ : Fin m ↦ μ₀).prod (matMeasure μ₀ m n)).map sw =
      (Measure.pi fun _ : Fin m ↦ μ₀).prod (matMeasure μ₀ n m) := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_matrix_transpose, Measure.map_id,
      map_transpose_matMeasure]
  rw [hcomp, ← Measure.map_map measurable_matrix_transpose (hrepl.comp hsw),
    ← Measure.map_map hrepl hsw, hsw_map, map_rowReplace_matMeasure, map_transpose_matMeasure]

/-- Conditional row replacement: given any `ν` on `α`, replacing row `k` of an independent
`matMeasure μ₀ m n` matrix with an independent vector `w` preserves
`ν.prod (matMeasure μ₀ m n)`. -/
theorem map_prod_snd_rowReplace {𝕜 : Type*} [MeasurableSpace 𝕜] {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] {m n : ℕ} (k : Fin m) :
    (ν.prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n))).map
        (fun x : α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
          (x.1, rowReplace k x.2.2 x.2.1)) =
      ν.prod (matMeasure μ₀ m n) := by
  let rMap : (Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 :=
    fun y ↦ rowReplace k y.2 y.1
  have hrMap : Measurable rMap :=
    (measurable_rowReplace k).comp (measurable_snd.prodMk measurable_fst)
  change (ν.prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n))).map
      (Prod.map id rMap) = ν.prod (matMeasure μ₀ m n)
  rw [← Measure.map_prod_map _ _ measurable_id hrMap, Measure.map_id, map_rowReplace_matMeasure]

/-- Conditional column replacement: given any `ν` on `α`, replacing column `k` of an independent
`matMeasure μ₀ m n` matrix with an independent vector `u` preserves
`ν.prod (matMeasure μ₀ m n)`. -/
theorem map_prod_snd_colReplace {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] {α : Type*}
    [MeasurableSpace α] (ν : Measure α) (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀]
    {m n : ℕ} (k : Fin n) :
    (ν.prod ((Measure.pi fun _ : Fin m ↦ μ₀).prod (matMeasure μ₀ m n))).map
        (fun x : α × ((Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
          (x.1, colReplace k x.2.2 x.2.1)) =
      ν.prod (matMeasure μ₀ m n) := by
  let cMap : (Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜 → Matrix (Fin m) (Fin n) 𝕜 :=
    fun y ↦ colReplace k y.2 y.1
  have hcMap : Measurable cMap :=
    (measurable_colReplace k).comp (measurable_snd.prodMk measurable_fst)
  change (ν.prod ((Measure.pi fun _ : Fin m ↦ μ₀).prod (matMeasure μ₀ m n))).map
      (Prod.map id cMap) = ν.prod (matMeasure μ₀ m n)
  rw [← Measure.map_prod_map _ _ measurable_id hcMap, Measure.map_id, map_colReplace_matMeasure]

end Replacement

/-! ### Combined conditional replacement and random unitary invariance -/

section CombinedInvariance

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- Conditional column replacement composed with random right-unitary multiplication:
`(a, (u, G)) ↦ (a, colReplace ℓ G u * R a)` pushes `ν.prod ((μ₀^⊗m).prod (matMeasure μ₀ m n))`
forward to `ν.prod (matMeasure μ₀ m n)`. -/
theorem map_prod_snd_colReplace_mul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    (hinv : ∀ p (U : Matrix (Fin p) (Fin p) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    {m n : ℕ} (ℓ : Fin n) {R : α → Matrix (Fin n) (Fin n) 𝕜} (hR_meas : Measurable R)
    (hR_unit : ∀ a, (R a)ᴴ * R a = 1) :
    (ν.prod ((Measure.pi fun _ : Fin m ↦ μ₀).prod (matMeasure μ₀ m n))).map
        (fun x : α × ((Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
          (x.1, colReplace ℓ x.2.2 x.2.1 * R x.1)) =
      ν.prod (matMeasure μ₀ m n) := by
  let f₁ : α × ((Fin m → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) → α × Matrix (Fin m) (Fin n) 𝕜 :=
    fun x ↦ (x.1, colReplace ℓ x.2.2 x.2.1)
  let f₂ : α × Matrix (Fin m) (Fin n) 𝕜 → α × Matrix (Fin m) (Fin n) 𝕜 :=
    fun y ↦ (y.1, y.2 * R y.1)
  have hf₁ : Measurable f₁ :=
    measurable_fst.prodMk ((measurable_colReplace ℓ).comp
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
  have hf₂ : Measurable f₂ := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_matrix_entry i k).comp measurable_snd).mul
        ((measurable_matrix_entry k j).comp (hR_meas.comp measurable_fst))
  change (ν.prod ((Measure.pi fun _ : Fin m ↦ μ₀).prod (matMeasure μ₀ m n))).map (f₂ ∘ f₁) = _
  rw [← Measure.map_map hf₂ hf₁, map_prod_snd_colReplace ν μ₀ ℓ]
  exact map_prod_snd_mul_right hinv hR_meas hR_unit

/-- Conditional row replacement composed with random left-unitary multiplication:
`(a, (w, G)) ↦ (a, L a * rowReplace k G w)` pushes `ν.prod ((μ₀^⊗n).prod (matMeasure μ₀ m n))`
forward to `ν.prod (matMeasure μ₀ m n)`. -/
theorem map_prod_snd_mul_rowReplace {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀]
    (hinv : ∀ p (U : Matrix (Fin p) (Fin p) 𝕜), Uᴴ * U = 1 →
      (Measure.pi fun _ : Fin p ↦ μ₀).map U.mulVec = Measure.pi fun _ : Fin p ↦ μ₀)
    {m n : ℕ} (k : Fin m) {L : α → Matrix (Fin m) (Fin m) 𝕜} (hL_meas : Measurable L)
    (hL_unit : ∀ a, (L a)ᴴ * L a = 1) :
    (ν.prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n))).map
        (fun x : α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) ↦
          (x.1, L x.1 * rowReplace k x.2.2 x.2.1)) =
      ν.prod (matMeasure μ₀ m n) := by
  let f₁ : α × ((Fin n → 𝕜) × Matrix (Fin m) (Fin n) 𝕜) → α × Matrix (Fin m) (Fin n) 𝕜 :=
    fun x ↦ (x.1, rowReplace k x.2.2 x.2.1)
  let f₂ : α × Matrix (Fin m) (Fin n) 𝕜 → α × Matrix (Fin m) (Fin n) 𝕜 :=
    fun y ↦ (y.1, L y.1 * y.2)
  have hf₁ : Measurable f₁ :=
    measurable_fst.prodMk ((measurable_rowReplace k).comp
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)))
  have hf₂ : Measurable f₂ := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_matrix_entry i r).comp (hL_meas.comp measurable_fst)).mul
        ((measurable_matrix_entry r j).comp measurable_snd)
  change (ν.prod ((Measure.pi fun _ : Fin n ↦ μ₀).prod (matMeasure μ₀ m n))).map (f₂ ∘ f₁) = _
  rw [← Measure.map_map hf₂ hf₁, map_prod_snd_rowReplace ν μ₀ k]
  exact map_prod_snd_mul_left hinv hL_meas hL_unit

end CombinedInvariance

/-- Real Ginibre specialization of `map_prod_snd_colReplace_mul`. -/
theorem map_prod_snd_colReplace_mul_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {m n : ℕ} (ℓ : Fin n) {R : α → Matrix (Fin n) (Fin n) ℝ} (hR_meas : Measurable R)
    (hR_orth : ∀ a, (R a)ᴴ * R a = 1) :
    (ν.prod ((stdRealVecMeasure m).prod (stdRealMatrixMeasure m n))).map
        (fun x : α × ((Fin m → ℝ) × Matrix (Fin m) (Fin n) ℝ) ↦
          (x.1, colReplace ℓ x.2.2 x.2.1 * R x.1)) =
      ν.prod (stdRealMatrixMeasure m n) := by
  rw [stdRealVecMeasure_def, stdRealMatrixMeasure_eq_matMeasure]
  exact map_prod_snd_colReplace_mul
    (fun _ _ hQ ↦ by rw [← stdRealVecMeasure_def]; exact map_mulVec_stdRealVecMeasure hQ)
    ℓ hR_meas hR_orth

/-- Real Ginibre specialization of `map_prod_snd_mul_rowReplace`. -/
theorem map_prod_snd_mul_rowReplace_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {m n : ℕ} (k : Fin m) {L : α → Matrix (Fin m) (Fin m) ℝ} (hL_meas : Measurable L)
    (hL_orth : ∀ a, (L a)ᴴ * L a = 1) :
    (ν.prod ((stdRealVecMeasure n).prod (stdRealMatrixMeasure m n))).map
        (fun x : α × ((Fin n → ℝ) × Matrix (Fin m) (Fin n) ℝ) ↦
          (x.1, L x.1 * rowReplace k x.2.2 x.2.1)) =
      ν.prod (stdRealMatrixMeasure m n) := by
  rw [stdRealVecMeasure_def, stdRealMatrixMeasure_eq_matMeasure]
  exact map_prod_snd_mul_rowReplace
    (fun _ _ hQ ↦ by rw [← stdRealVecMeasure_def]; exact map_mulVec_stdRealVecMeasure hQ)
    k hL_meas hL_orth

/-- Complex Ginibre specialization of `map_prod_snd_colReplace_mul`. -/
theorem map_prod_snd_colReplace_mul_complex {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {m n : ℕ} (ℓ : Fin n) {R : α → Matrix (Fin n) (Fin n) ℂ} (hR_meas : Measurable R)
    (hR_unit : ∀ a, (R a)ᴴ * R a = 1) :
    (ν.prod ((stdComplexVecMeasure m).prod (stdComplexMatrixMeasure m n))).map
        (fun x : α × ((Fin m → ℂ) × Matrix (Fin m) (Fin n) ℂ) ↦
          (x.1, colReplace ℓ x.2.2 x.2.1 * R x.1)) =
      ν.prod (stdComplexMatrixMeasure m n) := by
  rw [stdComplexVecMeasure_def, stdComplexMatrixMeasure_eq_matMeasure]
  exact map_prod_snd_colReplace_mul
    (fun _ _ hQ ↦ by rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure hQ)
    ℓ hR_meas hR_unit

/-- Complex Ginibre specialization of `map_prod_snd_mul_rowReplace`. -/
theorem map_prod_snd_mul_rowReplace_complex {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {m n : ℕ} (k : Fin m) {L : α → Matrix (Fin m) (Fin m) ℂ} (hL_meas : Measurable L)
    (hL_unit : ∀ a, (L a)ᴴ * L a = 1) :
    (ν.prod ((stdComplexVecMeasure n).prod (stdComplexMatrixMeasure m n))).map
        (fun x : α × ((Fin n → ℂ) × Matrix (Fin m) (Fin n) ℂ) ↦
          (x.1, L x.1 * rowReplace k x.2.2 x.2.1)) =
      ν.prod (stdComplexMatrixMeasure m n) := by
  rw [stdComplexVecMeasure_def, stdComplexMatrixMeasure_eq_matMeasure]
  exact map_prod_snd_mul_rowReplace
    (fun _ _ hQ ↦ by rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure hQ)
    k hL_meas hL_unit

/-- Complex Ginibre adjoint-step replacement invariance:
`(a, (w, G)) ↦ (a, L a * rowReplace k G (star w))` preserves
`ν.prod ((stdComplexVecMeasure n).prod (stdComplexMatrixMeasure m n))`. -/
theorem map_prod_snd_mul_rowReplace_star_complex {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {m n : ℕ} (k : Fin m) {L : α → Matrix (Fin m) (Fin m) ℂ} (hL_meas : Measurable L)
    (hL_unit : ∀ a, (L a)ᴴ * L a = 1) :
    (ν.prod ((stdComplexVecMeasure n).prod (stdComplexMatrixMeasure m n))).map
        (fun x : α × ((Fin n → ℂ) × Matrix (Fin m) (Fin n) ℂ) ↦
          (x.1, L x.1 * rowReplace k x.2.2 (star x.2.1))) =
      ν.prod (stdComplexMatrixMeasure m n) := by
  let sw : α × ((Fin n → ℂ) × Matrix (Fin m) (Fin n) ℂ) →
      α × ((Fin n → ℂ) × Matrix (Fin m) (Fin n) ℂ) :=
    Prod.map id (Prod.map (star : (Fin n → ℂ) → (Fin n → ℂ)) id)
  let main : α × ((Fin n → ℂ) × Matrix (Fin m) (Fin n) ℂ) →
      α × Matrix (Fin m) (Fin n) ℂ :=
    fun x ↦ (x.1, L x.1 * rowReplace k x.2.2 x.2.1)
  have hstar_vec : Measurable (star : (Fin n → ℂ) → (Fin n → ℂ)) :=
    measurable_pi_iff.mpr fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  have hsw : Measurable sw := measurable_id.prodMap (hstar_vec.prodMap measurable_id)
  have hmain : Measurable main := by
    refine measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum Finset.univ fun r _ ↦
      ((measurable_matrix_entry i r).comp (hL_meas.comp measurable_fst)).mul
        ((measurable_matrix_entry r j).comp ((measurable_rowReplace k).comp
          ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))))
  have hsw_map :
      (ν.prod ((stdComplexVecMeasure n).prod (stdComplexMatrixMeasure m n))).map sw =
        ν.prod ((stdComplexVecMeasure n).prod (stdComplexMatrixMeasure m n)) := by
    change (ν.prod ((stdComplexVecMeasure n).prod (stdComplexMatrixMeasure m n))).map
        (Prod.map id (Prod.map (star : (Fin n → ℂ) → (Fin n → ℂ)) id)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (hstar_vec.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hstar_vec measurable_id,
      Measure.map_id, Measure.map_id, map_star_stdComplexVecMeasure]
  have hcomp : (fun x : α × ((Fin n → ℂ) × Matrix (Fin m) (Fin n) ℂ) ↦
        (x.1, L x.1 * rowReplace k x.2.2 (star x.2.1))) = main ∘ sw := rfl
  rw [hcomp, ← Measure.map_map hmain hsw, hsw_map]
  exact map_prod_snd_mul_rowReplace_complex k hL_meas hL_unit

end ProbabilityTheory

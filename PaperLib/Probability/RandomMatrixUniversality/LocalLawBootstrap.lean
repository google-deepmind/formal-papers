module

public import PaperLib.Probability.RandomMatrixUniversality.LocalLawEvents

import Mathlib.Probability.Independence.Integration

/-!
# Product-Space Pushforward and Deterministic Local Law Bootstrap

Under standard Lean axioms, pushforward of asymptotic Wigner matrices onto `(BUpIdx N → ℂ,
Measure.pi μ)` and
the deterministic Schur-complement bootstrap for the unified bulk/exterior/macroscopic local
semicircle law:

1. **Product-space pushforward** (`upperMap`, `upperMarginals`, `measurePreserving_upperMap`,
   `wignerVarianceMatrix_pi_upperMarginals`, `upperMarginals_memLp_and_moment`).
2. **Exact Schur self-consistent equation and deterministic bootstrap**
   (`condRowExp_neg_inv_diag_eq`, `fluctOp_neg_inv_diag_eq`, `schur_vectorSemicircle_eq`,
   `top_bootstrap_of_ld`, `deterministic_bootstrap_step`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### Product-space pushforward for asymptotic Wigner matrices -/

section Pushforward

/-- Canonical map extracting the upper-triangular entries of a matrix `H ω`. -/
def upperMap {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω) :
    BUpIdx N → ℂ :=
  fun p ↦ H ω p.val.1 p.val.2

/-- Definitional expansion of `ProbabilityTheory.upperMap`. -/
theorem upperMap_def {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (ω : Ω)
    (p : BUpIdx N) :
    upperMap H ω p = H ω p.val.1 p.val.2 := (rfl)

/-- Marginal laws of the upper-triangular entries of `H` under `P`. -/
def upperMarginals {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) : BUpIdx N → Measure ℂ :=
  fun p ↦ P.map (fun ω ↦ H ω p.val.1 p.val.2)

/-- Definitional expansion of `ProbabilityTheory.upperMarginals`. -/
theorem upperMarginals_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (p : BUpIdx N) :
    upperMarginals H P p = P.map (fun ω ↦ H ω p.val.1 p.val.2) := (rfl)

/-- Measurability of `upperMap H` when every matrix entry is measurable. -/
theorem measurable_upperMap {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) :
    Measurable (upperMap H) :=
  measurable_pi_iff.mpr fun p ↦ hmeas p.val.1 p.val.2

/-- Each coordinate marginal of `upperMarginals H P` is a probability measure. -/
theorem isProbabilityMeasure_upperMarginals {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) (p : BUpIdx N) :
    IsProbabilityMeasure (upperMarginals H P p) :=
  (Measure.isProbabilityMeasure_map_iff (hmeas p.val.1 p.val.2).aemeasurable).mpr inferInstance

/-- Reconstructing `H ω` from `upperMap H ω` via `hermMatrixOfUpper` for Hermitian matrices. -/
@[simp]
theorem hermMatrixOfUpper_upperMap {Ω : Type*} {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ ω, (H ω).IsHermitian) (ω : Ω) :
    hermMatrixOfUpper (upperMap H ω) = H ω :=
  hermMatrixOfUpper_eq_of_isHermitian (hH ω)

/-- `upperMap H` is measure-preserving from `P` to `Measure.pi (upperMarginals H P)` for any
asymptotic Wigner matrix. -/
theorem measurePreserving_upperMap {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) :
    MeasurePreserving (upperMap H) P (Measure.pi (upperMarginals H P)) := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, _, hmeas, hindep, _, _, _, _, _⟩
  refine ⟨measurable_upperMap hmeas, ?_⟩
  exact hindep.map_fun_eq_pi_map fun p ↦ (hmeas p.val.1 p.val.2).aemeasurable

/-- Entrywise transfer of `wignerVarianceMatrix` across `measurePreserving_upperMap`. -/
theorem wignerVarianceMatrix_pi_upperMarginals {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (i j : Fin N) :
    wignerVarianceMatrix (Measure.pi (upperMarginals H P)) i j =
      ∫ ω, ‖H ω i j‖ ^ 2 ∂P := by
  have hmp := measurePreserving_upperMap hW
  have hcont : Continuous (fun x : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper x i j‖ ^ 2) := by
    have h1 := continuous_hermMatrixOfUpper_apply (N := N) i j
    fun_prop
  have hcomp :=
    integral_map (μ := P) hmp.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [hmp.map_eq] at hcomp
  rw [wignerVarianceMatrix_def, hcomp]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [hermMatrixOfUpper_upperMap hW.isHermitian ω]

/-- Zero mean of every marginal `upperMarginals H P p`. -/
theorem integral_upperMarginals_eq_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : BUpIdx N) :
    ∫ w, w ∂(upperMarginals H P p) = 0 := by
  rcases (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW with
    ⟨_, _, _, _, hmeas, _, _, hmean, _, _, _⟩
  have h := integral_map (μ := P) (hmeas p.val.1 p.val.2).aemeasurable
    (aestronglyMeasurable_id (μ := P.map (fun ω ↦ H ω p.val.1 p.val.2)))
  dsimp only [id_eq] at h
  rw [upperMarginals_def]
  exact h.trans (hmean p.val.1 p.val.2)

/-- Transfer of `L^p` integrability and `√N`-rescaled moment bounds to `upperMarginals H P`. -/
theorem upperMarginals_memLp_and_moment {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 1 ≤ N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    (hmeas : ∀ i j : Fin N, Measurable fun ω ↦ H ω i j) {p : ℕ} {M : ℝ}
    (hmom : ∀ i j : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ M) (e : BUpIdx N) :
    MemLp (fun w : ℂ ↦ w) p (upperMarginals H P e) ∧
    ∫ w, ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p ∂(upperMarginals H P e) ≤ M := by
  have hsq_ne : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have hmem_ω : MemLp (fun ω ↦ H ω e.val.1 e.val.2) p P := by
    have h1 := ((hmom e.val.1 e.val.2).1).const_mul ((Real.sqrt N : ℝ) : ℂ)⁻¹
    exact h1.ae_eq (ae_of_all P fun ω ↦ by simp only [inv_mul_cancel_left₀ hsq_ne])
  refine ⟨?_, ?_⟩
  · rw [upperMarginals_def]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hmeas e.val.1 e.val.2).aemeasurable).mpr
      hmem_ω
  · rw [upperMarginals_def,
      integral_map (hmeas e.val.1 e.val.2).aemeasurable
        (by fun_prop :
          Continuous fun w : ℂ ↦ ‖((Real.sqrt N : ℝ) : ℂ) * w‖ ^ p).aestronglyMeasurable]
    exact (hmom e.val.1 e.val.2).2

end Pushforward

/-! ### Exact Schur self-consistent equation and deterministic bootstrap -/

section DeterministicBootstrap

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Column Ward identity for `bMinRes`: `∑ a, ‖G^{(U)}_{ai}‖² = Im (G^{(U)}_{ii}) / Im z`. -/
theorem sum_norm_minorRes_col_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (U : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    ∑ a : Fin N, ‖bMinRes A U z a i‖ ^ 2 = (bMinRes A U z i i).im / z.im := by
  have hAt : Aᵀ.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA b) a
  have hmin_tr (a b : Fin N) : bMinRes A U z a b = bMinRes Aᵀ U z b a := by
    rw [bMinRes_def, bMinRes_def]
    by_cases ha : a ∉ U <;> by_cases hb : b ∉ U
    · simp only [ha, hb]
      have hsub : (Aᵀ.submatrix (fun x : {x : Fin N // x ∉ U} ↦ x.val)
          (fun x : {x : Fin N // x ∉ U} ↦ x.val)) - z • 1 =
          ((A.submatrix (fun x : {x : Fin N // x ∉ U} ↦ x.val)
            (fun x : {x : Fin N // x ∉ U} ↦ x.val)) - z • 1)ᵀ := by
        ext u v; simp [Matrix.one_apply, eq_comm]
      have hinv : ((Aᵀ.submatrix (fun x : {x : Fin N // x ∉ U} ↦ x.val)
          (fun x : {x : Fin N // x ∉ U} ↦ x.val)) - z • 1)⁻¹ =
          ((A.submatrix (fun x : {x : Fin N // x ∉ U} ↦ x.val)
            (fun x : {x : Fin N // x ∉ U} ↦ x.val)) - z • 1)⁻¹ᵀ := by
        rw [hsub, Matrix.transpose_nonsing_inv]
      exact (congrFun (congrFun hinv ⟨b, hb⟩) ⟨a, ha⟩).symm
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  have hcol := sum_norm_minorRes_sq hAt U hz i
  rw [← hmin_tr i i] at hcol
  simpa only [hmin_tr] using hcol

/-- Exact pointwise formula for `condRowExp` of the negated inverse diagonal resolvent entry. -/
theorem condRowExp_neg_inv_diag_eq {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ e, IsProbabilityMeasure (μ e)] {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    (i : Fin N) (x : BUpIdx N → ℂ) :
    condRowExp (Measure.pi μ) i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x =
      z + ∑ a ∈ Finset.univ.erase i,
        ((wignerVarianceMatrix (Measure.pi μ) i a : ℝ) : ℂ) *
          bMinRes (hermMatrixOfUpper x) {i} z a a := by
  set ν := Measure.pi μ
  have hint1 : ∀ e : BUpIdx N, Integrable (fun w : ℂ ↦ w) (μ e) := fun e ↦
    ((hLp e).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hfun : ∀ y : BUpIdx N → ℂ,
      -((hermMatrixOfUpper (mergeRow i x y) - z • 1)⁻¹ i i)⁻¹ =
        (z - hermMatrixOfUpper y i i) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            bMinRes (hermMatrixOfUpper x) {i} z a b *
              (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) := fun y ↦ by
    have hinv := inv_minorRes_self_eq (isHermitian_hermMatrixOfUpper (mergeRow i x y)) ∅ hz
      (Finset.notMem_empty i)
    rw [bMinRes_empty, show insert i (∅ : Finset (Fin N)) = {i} from rfl] at hinv
    have hfilt : Finset.univ.filter (fun a : Fin N ↦ a ∉ ({i} : Finset (Fin N))) =
        Finset.univ.erase i := by ext a; simp
    rw [hfilt] at hinv
    rw [hinv, (hermMatrixOfUpper_mergeRow_row i x y i).1]
    have hsum : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
        hermMatrixOfUpper (mergeRow i x y) i a *
          bMinRes (hermMatrixOfUpper (mergeRow i x y)) {i} z a b *
          hermMatrixOfUpper (mergeRow i x y) b i =
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          bMinRes (hermMatrixOfUpper x) {i} z a b *
            (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [(hermMatrixOfUpper_mergeRow_row i x y a).1,
        (hermMatrixOfUpper_mergeRow_row i x y b).2,
        minorRes_hermMatrixOfUpper_mergeRow_of_mem {i} z (Finset.mem_singleton_self i) x y]
      ring
    rw [hsum]; ring
  have hLp2 (a b : Fin N) :
      MemLp (fun y : BUpIdx N → ℂ ↦ hermMatrixOfUpper y a b) 2 ν :=
    memLp_hermMatrixOfUpper μ hLp a b
  have hint_prod (a b : Fin N) :
      Integrable (fun y : BUpIdx N → ℂ ↦
        hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ν :=
    (hLp2 i a).integrable_mul (hLp2 b i)
  have hint_term (a b : Fin N) :
      Integrable (fun y : BUpIdx N → ℂ ↦
        bMinRes (hermMatrixOfUpper x) {i} z a b *
          (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i)) ν :=
    (hint_prod a b).const_mul _
  have hint_Aii : Integrable (fun y : BUpIdx N → ℂ ↦ hermMatrixOfUpper y i i) ν :=
    ((hLp2 i i).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hcongr : ∫ y, -((hermMatrixOfUpper (mergeRow i x y) - z • 1)⁻¹ i i)⁻¹ ∂ν =
      ∫ y, (z - hermMatrixOfUpper y i i) +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
          bMinRes (hermMatrixOfUpper x) {i} z a b *
            (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν :=
    integral_congr_ae (ae_of_all ν hfun)
  have hadd := integral_add ((integrable_const z).sub hint_Aii)
    (integrable_finsetSum (Finset.univ.erase i) fun a _ ↦
      integrable_finsetSum (Finset.univ.erase i) fun b _ ↦ hint_term a b)
  have hsub : ∫ y : BUpIdx N → ℂ, (z - hermMatrixOfUpper y i i) ∂ν = z := by
    have hs := integral_sub (integrable_const (μ := ν) z) hint_Aii
    have hc : ∫ _y : BUpIdx N → ℂ, z ∂ν = z := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hs, hc, integral_hermMatrixOfUpper_eq_zero μ hmean hint1 i i, sub_zero]
  have houter := integral_finsetSum (Finset.univ.erase i) fun a _ ↦
    integrable_finsetSum (Finset.univ.erase i) fun b _ ↦ hint_term a b
  have hrow : ∀ a ∈ Finset.univ.erase i,
      ∫ y, ∑ b ∈ Finset.univ.erase i,
        bMinRes (hermMatrixOfUpper x) {i} z a b *
          (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν =
      ((wignerVarianceMatrix ν i a : ℝ) : ℂ) *
        bMinRes (hermMatrixOfUpper x) {i} z a a := fun a ha ↦ by
    have hinner := integral_finsetSum (Finset.univ.erase i) fun b _ ↦ hint_term a b
    have hoff_zero : ∑ b ∈ (Finset.univ.erase i).erase a,
        ∫ y, bMinRes (hermMatrixOfUpper x) {i} z a b *
          (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hba : b ≠ a := (Finset.mem_erase.mp hb).1
      have hind : IndepFun (fun y : BUpIdx N → ℂ ↦ hermMatrixOfUpper y i a)
          (fun y : BUpIdx N → ℂ ↦ hermMatrixOfUpper y b i) ν := by
        have hne_idx : upperIdxOfPair i a ≠ upperIdxOfPair b i := by
          intro heq
          rw [upperIdxOfPair_comm b i] at heq
          exact hba.symm (upperIdxOfPair_injective_row i heq)
        have hpair := (iIndepFun_eval_pi μ).indepFun hne_idx
        have hc := hpair.comp (measurable_entryOfUpper i a) (measurable_entryOfUpper b i)
        convert hc using 1 <;> ext y <;> simp [hermMatrixOfUpper_eq_entryOfUpper]
      rw [integral_const_mul,
        IndepFun.integral_fun_mul_eq_mul_integral hind
          (continuous_hermMatrixOfUpper_apply i a).aestronglyMeasurable
          (continuous_hermMatrixOfUpper_apply b i).aestronglyMeasurable,
        integral_hermMatrixOfUpper_eq_zero μ hmean hint1 i a, zero_mul, mul_zero]
    have hdiag : ∀ y : BUpIdx N → ℂ,
        hermMatrixOfUpper y i a * hermMatrixOfUpper y a i =
          ((‖hermMatrixOfUpper y i a‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
      have hst : hermMatrixOfUpper y a i = star (hermMatrixOfUpper y i a) := by
        simpa [Matrix.conjTranspose_apply] using
          (congr_fun (congr_fun (isHermitian_hermMatrixOfUpper y) a) i).symm
      rw [hst, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hdiag_int : ∫ y, bMinRes (hermMatrixOfUpper x) {i} z a a *
        (hermMatrixOfUpper y i a * hermMatrixOfUpper y a i) ∂ν =
        ((wignerVarianceMatrix ν i a : ℝ) : ℂ) *
          bMinRes (hermMatrixOfUpper x) {i} z a a := by
      rw [integral_const_mul]
      have hc : ∫ y, hermMatrixOfUpper y i a * hermMatrixOfUpper y a i ∂ν =
          ∫ y, ((‖hermMatrixOfUpper y i a‖ ^ 2 : ℝ) : ℂ) ∂ν :=
        integral_congr_ae (ae_of_all ν hdiag)
      have hof : ∫ y, ((‖hermMatrixOfUpper y i a‖ ^ 2 : ℝ) : ℂ) ∂ν =
          ((∫ y, ‖hermMatrixOfUpper y i a‖ ^ 2 ∂ν : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (f := fun y : BUpIdx N → ℂ ↦ ‖hermMatrixOfUpper y i a‖ ^ 2)
      rw [hc, hof, ← wignerVarianceMatrix_def, mul_comm]
    calc ∫ y, ∑ b ∈ Finset.univ.erase i,
          bMinRes (hermMatrixOfUpper x) {i} z a b *
            (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν
        = ∑ b ∈ Finset.univ.erase i,
            ∫ y, bMinRes (hermMatrixOfUpper x) {i} z a b *
              (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν := hinner
      _ = (∫ y, bMinRes (hermMatrixOfUpper x) {i} z a a *
            (hermMatrixOfUpper y i a * hermMatrixOfUpper y a i) ∂ν) +
          ∑ b ∈ (Finset.univ.erase i).erase a,
            ∫ y, bMinRes (hermMatrixOfUpper x) {i} z a b *
              (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν :=
          (Finset.add_sum_erase _ _ ha).symm
      _ = ((wignerVarianceMatrix ν i a : ℝ) : ℂ) *
            bMinRes (hermMatrixOfUpper x) {i} z a a := by
          rw [hoff_zero, add_zero, hdiag_int]
  calc condRowExp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x
      = ∫ y, -((hermMatrixOfUpper (mergeRow i x y) - z • 1)⁻¹ i i)⁻¹ ∂ν := condRowExp_def _ _ _ _
    _ = ∫ y, (z - hermMatrixOfUpper y i i) +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            bMinRes (hermMatrixOfUpper x) {i} z a b *
              (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν := hcongr
    _ = (∫ y, (z - hermMatrixOfUpper y i i) ∂ν) +
          ∫ y, ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
            bMinRes (hermMatrixOfUpper x) {i} z a b *
              (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν := hadd
    _ = z + ∑ a ∈ Finset.univ.erase i,
          ∫ y, ∑ b ∈ Finset.univ.erase i,
            bMinRes (hermMatrixOfUpper x) {i} z a b *
              (hermMatrixOfUpper y i a * hermMatrixOfUpper y b i) ∂ν := by
          rw [hsub, houter]
    _ = z + ∑ a ∈ Finset.univ.erase i,
          ((wignerVarianceMatrix ν i a : ℝ) : ℂ) *
            bMinRes (hermMatrixOfUpper x) {i} z a a := by
          congr 1; exact Finset.sum_congr rfl hrow

/-- Exact pointwise formula for `fluctOp` of the negated inverse diagonal resolvent entry. -/
theorem fluctOp_neg_inv_diag_eq {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ e, IsProbabilityMeasure (μ e)] {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    (i : Fin N) (x : BUpIdx N → ℂ) :
    fluctOp (Measure.pi μ) i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x =
      -hermMatrixOfUpper x i i +
        ∑ a ∈ Finset.univ.erase i,
          ((‖hermMatrixOfUpper x i a‖ ^ 2 -
            wignerVarianceMatrix (Measure.pi μ) i a : ℝ) : ℂ) *
            bMinRes (hermMatrixOfUpper x) {i} z a a +
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
            hermMatrixOfUpper x b i := by
  rw [fluctOp_def, condRowExp_neg_inv_diag_eq μ hz hmean hLp i x]
  have hinv := inv_minorRes_self_eq (isHermitian_hermMatrixOfUpper x) ∅ hz (Finset.notMem_empty i)
  rw [bMinRes_empty, show insert i (∅ : Finset (Fin N)) = {i} from rfl] at hinv
  have hfilt : Finset.univ.filter (fun a : Fin N ↦ a ∉ ({i} : Finset (Fin N))) =
      Finset.univ.erase i := by ext a; simp
  rw [hfilt] at hinv
  have hsplit : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i,
      hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
        hermMatrixOfUpper x b i =
      (∑ a ∈ Finset.univ.erase i,
        ((‖hermMatrixOfUpper x i a‖ ^ 2 : ℝ) : ℂ) *
          bMinRes (hermMatrixOfUpper x) {i} z a a) +
      ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        hermMatrixOfUpper x i a * bMinRes (hermMatrixOfUpper x) {i} z a b *
          hermMatrixOfUpper x b i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← Finset.add_sum_erase _ _ ha]
    congr 1
    have hst : hermMatrixOfUpper x a i = star (hermMatrixOfUpper x i a) := by
      simpa [Matrix.conjTranspose_apply] using
        (congr_fun (congr_fun (isHermitian_hermMatrixOfUpper x) a) i).symm
    rw [hst, mul_right_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hsub : (∑ a ∈ Finset.univ.erase i,
        ((‖hermMatrixOfUpper x i a‖ ^ 2 : ℝ) : ℂ) *
          bMinRes (hermMatrixOfUpper x) {i} z a a) -
      (∑ a ∈ Finset.univ.erase i,
        ((wignerVarianceMatrix (Measure.pi μ) i a : ℝ) : ℂ) *
          bMinRes (hermMatrixOfUpper x) {i} z a a) =
      ∑ a ∈ Finset.univ.erase i,
        ((‖hermMatrixOfUpper x i a‖ ^ 2 -
          wignerVarianceMatrix (Measure.pi μ) i a : ℝ) : ℂ) *
          bMinRes (hermMatrixOfUpper x) {i} z a a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast; ring
  rw [hinv, hsplit]
  linear_combination hsub

/-- Rank-one Schur defect `Δ_i(z, x) = S_{ii} G_{ii} + ∑_{a ≠ i} S_{ia} G_{ai} G_{ia} / G_{ii}`. -/
def schurDefect {N : ℕ} (S : Fin N → Fin N → ℝ) (z : ℂ) (x : BUpIdx N → ℂ)
    (i : Fin N) : ℂ :=
  (S i i : ℂ) * (hermMatrixOfUpper x - z • 1)⁻¹ i i +
    ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) *
      ((hermMatrixOfUpper x - z • 1)⁻¹ a i * (hermMatrixOfUpper x - z • 1)⁻¹ i a /
        (hermMatrixOfUpper x - z • 1)⁻¹ i i)

/-- Definitional expansion of `ProbabilityTheory.schurDefect`. -/
theorem schurDefect_def {N : ℕ} (S : Fin N → Fin N → ℝ) (z : ℂ) (x : BUpIdx N → ℂ)
    (i : Fin N) :
    schurDefect S z x i =
      (S i i : ℂ) * (hermMatrixOfUpper x - z • 1)⁻¹ i i +
        ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) *
          ((hermMatrixOfUpper x - z • 1)⁻¹ a i * (hermMatrixOfUpper x - z • 1)⁻¹ i a /
            (hermMatrixOfUpper x - z • 1)⁻¹ i i) := (rfl)

/-- Total local error `Z'_i(z, x)` in the cleared-denominator vector semicircle equation. -/
def schurError {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (S : Fin N → Fin N → ℝ) (z : ℂ)
    (x : BUpIdx N → ℂ) (i : Fin N) : ℂ :=
  -fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x +
    schurDefect S z x i -
    ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * resolventTransform (semicircleReal 0 1) z

/-- Definitional expansion of `ProbabilityTheory.schurError`. -/
theorem schurError_def {N : ℕ} (ν : Measure (BUpIdx N → ℂ)) (S : Fin N → Fin N → ℝ)
    (z : ℂ) (x : BUpIdx N → ℂ) (i : Fin N) :
    schurError ν S z x i =
      -fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x +
        schurDefect S z x i -
        ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * resolventTransform (semicircleReal 0 1) z := (rfl)

/-- Exact cleared-denominator vector semicircle equation for `u_i = G_{ii} - m_sc(z)`. -/
theorem schur_vectorSemicircle_eq {N : ℕ} (μ : BUpIdx N → Measure ℂ)
    [∀ e, IsProbabilityMeasure (μ e)] {z : ℂ} (hz : 0 < z.im)
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    (x : BUpIdx N → ℂ) (i : Fin N) :
    let ν := Measure.pi μ
    let S := wignerVarianceMatrix ν
    let m := resolventTransform (semicircleReal 0 1) z
    let u : Fin N → ℂ := fun j ↦ (hermMatrixOfUpper x - z • 1)⁻¹ j j - m
    let Z' : Fin N → ℂ := fun j ↦ schurError ν S z x j
    u i - m ^ 2 * (∑ j : Fin N, (S i j : ℂ) * u j) =
      m * u i * (∑ j : Fin N, (S i j : ℂ) * u j) - m * (m + u i) * Z' i := by
  intro ν S m u Z'
  set A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  set G := (A - z • 1)⁻¹
  have hGii_ne : G i i ≠ 0 := by
    simpa only [bMinRes_empty] using minorRes_self_ne_zero hA ∅ hz (Finset.notMem_empty i)
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_quad : m * m + z * m + 1 = 0 := by
    simpa [m, semicircleResidual_def] using
      semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  have hmin_sum : ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * bMinRes A {i} z a a =
      (∑ j : Fin N, (S i j : ℂ) * G j j) - schurDefect S z x i := by
    have hupd : ∀ a ∈ Finset.univ.erase i,
        bMinRes A {i} z a a = G a a - G a i * G i a / G i i := fun a ha ↦ by
      have hai : a ≠ i := (Finset.mem_erase.mp ha).1
      have h := minorRes_update hA ∅ hz (k := i) (i := a) (j := a)
        (Finset.notMem_empty i) (by simp [hai]) (by simp [hai])
      rw [bMinRes_empty, show insert i (∅ : Finset (Fin N)) = {i} from rfl] at h
      linear_combination -h
    have hsum1 : ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * bMinRes A {i} z a a =
        (∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * G a a) -
          ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i) := by
      calc ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * bMinRes A {i} z a a
          = ∑ a ∈ Finset.univ.erase i,
              ((S i a : ℂ) * G a a - (S i a : ℂ) * (G a i * G i a / G i i)) :=
            Finset.sum_congr rfl fun a ha ↦ by rw [hupd a ha, mul_sub]
        _ = (∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * G a a) -
              ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i) :=
            Finset.sum_sub_distrib _ _
    have hsum2 : ∑ j : Fin N, (S i j : ℂ) * G j j =
        (S i i : ℂ) * G i i + ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * G a a :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hsd : schurDefect S z x i =
        (S i i : ℂ) * G i i +
          ∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i) :=
      schurDefect_def S z x i
    linear_combination hsum1 - hsum2 + hsd
  have hQ : -(G i i)⁻¹ =
      z + (∑ j : Fin N, (S i j : ℂ) * G j j) - schurDefect S z x i +
        fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x := by
    have hfl : fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x =
        -(G i i)⁻¹ - condRowExp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x :=
      fluctOp_def ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x
    rw [condRowExp_neg_inv_diag_eq μ hz hmean hLp i x, hmin_sum] at hfl
    linear_combination -hfl
  have hSg : ∑ j : Fin N, (S i j : ℂ) * G j j =
      (∑ j : Fin N, (S i j : ℂ) * u j) + m + ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * m := by
    have h1 : ∀ j : Fin N, (S i j : ℂ) * G j j = (S i j : ℂ) * u j + (S i j : ℂ) * m :=
      fun j ↦ by simp only [u, G, A]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
    push_cast; ring
  have hinv_eq : -(G i i)⁻¹ = -m⁻¹ + (∑ j : Fin N, (S i j : ℂ) * u j) - Z' i := by
    have hm_inv : -m⁻¹ = z + m := by
      apply mul_left_cancel₀ hm_ne
      rw [mul_neg, mul_inv_cancel₀ hm_ne]
      linear_combination -hm_quad
    have hse : Z' i =
        -fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x +
          schurDefect S z x i -
          ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * m := schurError_def ν S z x i
    linear_combination hQ + hSg - hm_inv + hse
  have hmu : m + u i = G i i := by simp [u, G, A]
  have hcleared : -m = -(m + u i) + m * (m + u i) * (∑ j : Fin N, (S i j : ℂ) * u j) -
      m * (m + u i) * Z' i := by
    have hmul := congrArg (fun w : ℂ ↦ m * G i i * w) hinv_eq
    have hlhs : m * G i i * -(G i i)⁻¹ = -m := by
      rw [mul_neg, mul_assoc, mul_inv_cancel₀ hGii_ne, mul_one]
    have hrhs1 : m * G i i * -m⁻¹ = -G i i := by
      rw [mul_neg, mul_comm m (G i i), mul_assoc, mul_inv_cancel₀ hm_ne, mul_one]
    rw [hlhs, mul_sub, mul_add, hrhs1, ← hmu] at hmul
    exact hmul
  linear_combination hcleared

private lemma norm_inv_minorRes_self_add_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (U : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ U) :
    ‖(bMinRes A U z i i)⁻¹ + z‖ ≤ ‖A i i‖ + z.im⁻¹ * ∑ a : Fin N, ‖A a i‖ ^ 2 := by
  rw [inv_minorRes_self_eq hA U hz hi]
  let F := Finset.univ.filter (fun x : Fin N ↦ x ∉ insert i U)
  have hcancel : A i i - z -
      (∑ a ∈ F, ∑ b ∈ F, A i a * bMinRes A (insert i U) z a b * A b i) + z =
      A i i - ∑ a ∈ F, ∑ b ∈ F, A i a * bMinRes A (insert i U) z a b * A b i := by ring
  rw [hcancel]
  let B : Matrix {x : Fin N // x ∉ insert i U} {x : Fin N // x ∉ insert i U} ℂ :=
    A.submatrix Subtype.val Subtype.val
  have hB : B.IsHermitian := hA.submatrix _
  let v : {x : Fin N // x ∉ insert i U} → ℂ := fun a ↦ A a.val i
  have hquad_eq : ∑ a ∈ F, ∑ b ∈ F, A i a * bMinRes A (insert i U) z a b * A b i =
      star v ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩)]
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    rw [Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ ↦ ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩, rfl⟩)]
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    have hstar : star (v ⟨a, ha'⟩) = A i a := by simpa [v] using hA.apply i a
    simp only [hstar, bMinRes_def, ha', hb']
    change A i a * (B - z • 1)⁻¹ ⟨a, ha'⟩ ⟨b, hb'⟩ * A b i =
      A i a * ((B - z • 1)⁻¹ ⟨a, ha'⟩ ⟨b, hb'⟩ * A b i)
    ring
  have hquad_le : ‖∑ a ∈ F, ∑ b ∈ F, A i a * bMinRes A (insert i U) z a b * A b i‖ ≤
      z.im⁻¹ * ∑ a : Fin N, ‖A a i‖ ^ 2 := by
    rw [hquad_eq]
    let x : EuclideanSpace ℂ {x : Fin N // x ∉ insert i U} := WithLp.toLp 2 v
    let y : EuclideanSpace ℂ {x : Fin N // x ∉ insert i U} :=
      WithLp.toLp 2 ((B - z • 1)⁻¹ *ᵥ v)
    have hinner : inner ℂ x y = star v ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ v) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply,
        starRingEnd_apply, x, y]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hop := hB.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
    rw [RCLike.im_eq_complex_im, abs_of_pos hz] at hop
    have hy_le : ‖y‖ ≤ z.im⁻¹ * ‖x‖ := by
      have h1 : ‖y‖ ≤ ‖(B - z • 1)⁻¹‖ * ‖x‖ := by
        simpa [x, y, Matrix.l2_opNorm_toEuclideanCLM] using
          (Matrix.toEuclideanCLM (n := {x : Fin N // x ∉ insert i U}) (𝕜 := ℂ)
            (B - z • 1)⁻¹).le_opNorm x
      exact h1.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg x))
    have hx_sq : ‖x‖ ^ 2 ≤ ∑ a : Fin N, ‖A a i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ a : {x : Fin N // x ∉ insert i U}, ‖A a.val i‖ ^ 2
          = ∑ a ∈ F, ‖A a i‖ ^ 2 :=
            Finset.sum_bij (fun a _ ↦ a.val)
              (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
        _ ≤ ∑ a : Fin N, ‖A a i‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    rw [← hinner]
    calc ‖inner ℂ x y‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
      _ ≤ ‖x‖ * (z.im⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left hy_le (norm_nonneg x)
      _ = z.im⁻¹ * ‖x‖ ^ 2 := by ring
      _ ≤ z.im⁻¹ * ∑ a : Fin N, ‖A a i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hx_sq (inv_nonneg.mpr hz.le)
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hquad_le)

/-- Top-of-bootstrap base case at `z.im ≥ max 600 (max (600 / c₁) (200 / c_D))` on
`localLawLDEvent`. -/
theorem top_bootstrap_of_ld {N : ℕ} (hN : 1 ≤ N) {c₁ c₃ cD ε₁ : ℝ}
    (hc₁ : 0 < c₁) (hcD : 0 < cD)
    (hS : Matrix (Fin N) (Fin N) ℝ)
    (hS_sym : ∀ i j, hS i j = hS j i)
    (hS_row : ∀ i, |∑ j : Fin N, hS i j - 1| ≤ c₃ / N)
    (hc₃N : c₃ ≤ N)
    {z : ℂ} (hy_top : max 600 (max (600 / c₁) (200 / cD)) ≤ z.im)
    (hsmall : (N : ℝ) ^ ε₁ / Real.sqrt N ≤ 1 / 128)
    {x : BUpIdx N → ℂ} (hld : x ∈ localLawLDEvent z ε₁ hS) :
    (∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        min (c₁ / 48) (min (cD / 8) ((16 * (‖z‖ + 1))⁻¹))) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤ (16 * (‖z‖ + 1))⁻¹) := by
  rw [mem_localLawLDEvent_iff] at hld
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hz600 : (600 : ℝ) ≤ z.im := (le_max_left _ _).trans hy_top
  have hz_pos : 0 < z.im := by linarith
  have hzc1 : 600 / c₁ ≤ z.im := ((le_max_left _ _).trans (le_max_right _ _)).trans hy_top
  have hzcD : 200 / cD ≤ z.im := ((le_max_right _ _).trans (le_max_right _ _)).trans hy_top
  have hz_le_norm : z.im ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z)
  have hzp1_ge600 : (600 : ℝ) ≤ ‖z‖ + 1 := by linarith
  have hzp1_pos : 0 < ‖z‖ + 1 := by linarith
  set A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  have hcol_sq (j : Fin N) : ∑ a : Fin N, ‖A a j‖ ^ 2 ≤ 3 := by
    have hrow_diff := hld.2.1 j
    have hre : ‖∑ a : Fin N, ((‖A a j‖ ^ 2 - hS a j : ℝ) : ℂ)‖ =
        |∑ a : Fin N, (‖A a j‖ ^ 2 - hS a j)| := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    rw [hre, abs_le] at hrow_diff
    have hS_col : ∑ a : Fin N, hS a j = ∑ a : Fin N, hS j a :=
      Finset.sum_congr rfl fun a _ ↦ hS_sym a j
    have hS_le2 : ∑ a : Fin N, hS j a ≤ 2 := by
      have hr := (abs_le.mp (hS_row j)).2
      have hdiv : c₃ / N ≤ 1 := (div_le_one hN_pos).mpr hc₃N
      linarith
    rw [Finset.sum_sub_distrib, hS_col] at hrow_diff
    linarith
  have hmin_le (U : Finset (Fin N)) (j : Fin N) (hj : j ∉ U) :
      ‖bMinRes A U z j j‖ ≤ 2 / (‖z‖ + 1) := by
    have hadd := norm_inv_minorRes_self_add_le hA U hz_pos hj
    have hAjj : ‖A j j‖ ≤ 1 := (hld.1 j j).trans (by linarith)
    have h3 : z.im⁻¹ * ∑ a : Fin N, ‖A a j‖ ^ 2 ≤ 1 := by
      calc z.im⁻¹ * ∑ a : Fin N, ‖A a j‖ ^ 2
          ≤ z.im⁻¹ * 3 := mul_le_mul_of_nonneg_left (hcol_sq j) (inv_nonneg.mpr hz_pos.le)
        _ ≤ (600 : ℝ)⁻¹ * 3 := by gcongr
        _ ≤ 1 := by norm_num
    have hadd2 : ‖(bMinRes A U z j j)⁻¹ + z‖ ≤ 2 := by linarith
    have hrev := norm_sub_norm_le z (-(bMinRes A U z j j)⁻¹)
    simp only [sub_neg_eq_add, norm_neg] at hrev
    have hadd_comm : ‖z + (bMinRes A U z j j)⁻¹‖ ≤ 2 := by rwa [add_comm]
    have hinv_ge : (‖z‖ + 1) / 2 ≤ ‖(bMinRes A U z j j)⁻¹‖ := by linarith
    have hne : bMinRes A U z j j ≠ 0 := minorRes_self_ne_zero hA U hz_pos hj
    rw [norm_inv] at hinv_ge
    calc ‖bMinRes A U z j j‖ = (‖bMinRes A U z j j‖⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ ((‖z‖ + 1) / 2)⁻¹ := inv_anti₀ (by positivity) hinv_ge
      _ = 2 / (‖z‖ + 1) := by rw [inv_div]
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz_pos
  have hm_add : m⁻¹ + z = -m := by
    have hq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz_pos
    rw [semicircleResidual_def] at hq
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hq
    apply mul_left_cancel₀ hm_ne
    rw [mul_add, mul_inv_cancel₀ hm_ne]
    linear_combination hq
  have hm_inv_ge : (‖z‖ + 1) / 2 ≤ ‖m⁻¹‖ := by
    have hrev := norm_sub_norm_le z (-m⁻¹)
    simp only [sub_neg_eq_add, norm_neg] at hrev
    have hle1 : ‖z + m⁻¹‖ ≤ 1 := by
      rw [add_comm, hm_add, norm_neg]
      exact norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
    linarith
  have hm_le : ‖m‖ ≤ 2 / (‖z‖ + 1) := by
    rw [norm_inv] at hm_inv_ge
    calc ‖m‖ = (‖m‖⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ ((‖z‖ + 1) / 2)⁻¹ := inv_anti₀ (by positivity) hm_inv_ge
      _ = 2 / (‖z‖ + 1) := by rw [inv_div]
  constructor
  · intro i
    have hGi_ne : (A - z • 1)⁻¹ i i ≠ 0 := by
      simpa only [bMinRes_empty] using minorRes_self_ne_zero hA ∅ hz_pos (Finset.notMem_empty i)
    have hdiff_id : (A - z • 1)⁻¹ i i - m =
        -((A - z • 1)⁻¹ i i) * m * (((A - z • 1)⁻¹ i i)⁻¹ - m⁻¹) := by
      field_simp [hGi_ne, hm_ne]; ring
    have hinv_diff : ‖((A - z • 1)⁻¹ i i)⁻¹ - m⁻¹‖ ≤ 3 := by
      have hadd := norm_inv_minorRes_self_add_le hA ∅ hz_pos (Finset.notMem_empty i)
      rw [bMinRes_empty] at hadd
      have hAii : ‖A i i‖ ≤ 1 := (hld.1 i i).trans (by linarith)
      have h3 : z.im⁻¹ * ∑ a : Fin N, ‖A a i‖ ^ 2 ≤ 1 := by
        calc z.im⁻¹ * ∑ a : Fin N, ‖A a i‖ ^ 2
            ≤ z.im⁻¹ * 3 := mul_le_mul_of_nonneg_left (hcol_sq i) (inv_nonneg.mpr hz_pos.le)
          _ ≤ (600 : ℝ)⁻¹ * 3 := by gcongr
          _ ≤ 1 := by norm_num
      have h1 : ‖((A - z • 1)⁻¹ i i)⁻¹ + z‖ ≤ 2 := by linarith
      have h2 : ‖m⁻¹ + z‖ ≤ 1 := by
        rw [hm_add, norm_neg]; exact norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
      have heq : ((A - z • 1)⁻¹ i i)⁻¹ - m⁻¹ = (((A - z • 1)⁻¹ i i)⁻¹ + z) - (m⁻¹ + z) := by ring
      rw [heq]
      linarith [norm_sub_le (((A - z • 1)⁻¹ i i)⁻¹ + z) (m⁻¹ + z)]
    have hGi_le : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 / (‖z‖ + 1) := by
      simpa only [bMinRes_empty] using hmin_le ∅ i (Finset.notMem_empty i)
    have h12 : ‖(A - z • 1)⁻¹ i i - m‖ ≤ 12 / (‖z‖ + 1) ^ 2 := by
      rw [hdiff_id, norm_mul, norm_mul, norm_neg]
      calc ‖(A - z • 1)⁻¹ i i‖ * ‖m‖ * ‖((A - z • 1)⁻¹ i i)⁻¹ - m⁻¹‖
          ≤ (2 / (‖z‖ + 1)) * (2 / (‖z‖ + 1)) * 3 :=
            mul_le_mul (mul_le_mul hGi_le hm_le (norm_nonneg _) (by positivity))
              hinv_diff (norm_nonneg _) (by positivity)
        _ = 12 / (‖z‖ + 1) ^ 2 := by field_simp [hzp1_pos.ne']; ring
    refine h12.trans (le_min ?_ (le_min ?_ ?_))
    · rw [div_le_div_iff₀ (sq_pos_of_pos hzp1_pos) (by norm_num : (0 : ℝ) < 48)]
      have h1 : 600 ≤ c₁ * (‖z‖ + 1) := by
        have h' := (div_le_iff₀ hc₁).mp (hzc1.trans (by linarith : z.im ≤ ‖z‖ + 1))
        linarith
      nlinarith
    · rw [div_le_div_iff₀ (sq_pos_of_pos hzp1_pos) (by norm_num : (0 : ℝ) < 8)]
      have h1 : 200 ≤ cD * (‖z‖ + 1) := by
        have h' := (div_le_iff₀ hcD).mp (hzcD.trans (by linarith : z.im ≤ ‖z‖ + 1))
        linarith
      nlinarith
    · rw [inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hzp1_pos) (by positivity)]
      nlinarith
  · intro i j hij
    have hoff := minorRes_offDiag_eq hA ∅ hz_pos (Finset.notMem_empty i) (Finset.notMem_empty j) hij
    rw [bMinRes_empty, show insert i (∅ : Finset (Fin N)) = {i} from rfl] at hoff
    let Sij : Finset (Fin N) := insert j (insert i ∅)
    let Fij : Finset (Fin N) := Finset.univ.filter (fun a : Fin N ↦ a ∉ Sij)
    have hGi : ‖(A - z • 1)⁻¹ i i‖ ≤ 2 / (‖z‖ + 1) := by
      simpa only [bMinRes_empty] using hmin_le ∅ i (Finset.notMem_empty i)
    have hGj : ‖bMinRes A {i} z j j‖ ≤ 2 / (‖z‖ + 1) := hmin_le {i} j (by simp [hij.symm])
    have hbil_sq : ∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2 ≤ (N : ℝ) / z.im ^ 2 := by
      calc ∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2
          ≤ ∑ a ∈ Fij, ∑ b : Fin N, ‖bMinRes A Sij z a b‖ ^ 2 :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖bMinRes A Sij z a b‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        _ = ∑ a : Fin N, (bMinRes A Sij z a a).im / z.im :=
            Finset.sum_congr rfl fun a _ ↦ sum_norm_minorRes_sq hA Sij hz_pos a
        _ ≤ ∑ _a : Fin N, z.im⁻¹ / z.im := Finset.sum_le_sum fun a _ ↦
            div_le_div_of_nonneg_right (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
              (norm_minorRes_apply_le hA Sij hz_pos a a)) hz_pos.le
        _ = (N : ℝ) / z.im ^ 2 := by simp [div_eq_mul_inv, sq]
    have hbil_sqrt : Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2) ≤
        Real.sqrt N / z.im :=
      (Real.sqrt_le_sqrt hbil_sq).trans_eq
        (by rw [Real.sqrt_div (Nat.cast_nonneg N), Real.sqrt_sq hz_pos.le])
    have hbil_le : ‖∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j‖ ≤ 1 / 128 := by
      have hb := hld.2.2.2.2 i j hij; dsimp only at hb
      calc ‖∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j‖
          ≤ (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
              Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2) := hb
        _ ≤ (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * (Real.sqrt N / z.im) := by gcongr
        _ = ((N : ℝ) ^ ε₁ / Real.sqrt N) / z.im := by
            field_simp [hN_pos.ne', hsq_pos.ne', hz_pos.ne']; rw [Real.sq_sqrt hN_pos.le]
        _ ≤ (1 / 128) / 1 := div_le_div₀ (by positivity) hsmall zero_lt_one (by linarith)
        _ = 1 / 128 := div_one _
    have hbracket : ‖A i j - ∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j‖ ≤
        1 / 64 := by
      have hAij : ‖A i j‖ ≤ 1 / 128 := (hld.1 i j).trans hsmall
      linarith [norm_sub_le (A i j) (∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j)]
    rw [hoff]
    change ‖-((A - z • 1)⁻¹ i i) * bMinRes A {i} z j j *
      (A i j - ∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j)‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg]
    calc ‖(A - z • 1)⁻¹ i i‖ * ‖bMinRes A {i} z j j‖ *
          ‖A i j - ∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j‖
        ≤ (2 / (‖z‖ + 1)) * (2 / (‖z‖ + 1)) * (1 / 64) :=
          mul_le_mul (mul_le_mul hGi hGj (norm_nonneg _) (by positivity))
            hbracket (norm_nonneg _) (by positivity)
      _ = 1 / (16 * (‖z‖ + 1) ^ 2) := by field_simp [hzp1_pos.ne']; ring
      _ ≤ (16 * (‖z‖ + 1))⁻¹ := by
          rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Explicit constant `K₀(c₁, c_D)` in the deterministic bootstrap step. -/
def bootstrapK0 (c₁ cD : ℝ) : ℝ := (2 / cD) * (32 / c₁ + 2) + 16 / c₁ + 6 / cD

/-- Explicit diagonal constant `C_d(c₁, c₂, c₃, c_D)` in the deterministic bootstrap step. -/
def bootstrapCd (c₁ c₂ c₃ cD : ℝ) : ℝ :=
  2 * (bootstrapK0 c₁ cD * (8 + 7 * c₂ + c₃) + (bootstrapK0 c₁ cD) ^ 2)

/-- Explicit off-diagonal constant `C_o(c₁, c₂, c₃, cD)` in the deterministic bootstrap step. -/
def bootstrapCo (c₁ c₂ c₃ cD : ℝ) : ℝ := 30 * (4 + Real.sqrt (bootstrapCd c₁ c₂ c₃ cD))

/-- Positivity of `bootstrapK0`. -/
theorem bootstrapK0_pos {c₁ cD : ℝ} (hc₁ : 0 < c₁) (hcD : 0 < cD) : 0 < bootstrapK0 c₁ cD := by
  unfold bootstrapK0; positivity

/-- Positivity of `bootstrapCd`. -/
theorem bootstrapCd_pos {c₁ c₂ c₃ cD : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hcD : 0 < cD) : 0 < bootstrapCd c₁ c₂ c₃ cD := by
  unfold bootstrapCd; have := bootstrapK0_pos hc₁ hcD; positivity

/-- Positivity of `bootstrapCo`. -/
theorem bootstrapCo_pos (c₁ c₂ c₃ cD : ℝ) : 0 < bootstrapCo c₁ c₂ c₃ cD := by
  unfold bootstrapCo; positivity

private lemma bootstrap_schurError_le {N : ℕ} (hN : 1 ≤ N)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₂ c₃ ε₁ Λd : ℝ} (hc₂_nn : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hε₁_nn : 0 ≤ ε₁) (hΛd_nn : 0 ≤ Λd)
    (hS_hi : ∀ i j, wignerVarianceMatrix (Measure.pi μ) i j ≤ c₂ / N)
    (hS_row : ∀ i, |∑ j : Fin N, wignerVarianceMatrix (Measure.pi μ) i j - 1| ≤ c₃ / N)
    {z : ℂ} (hz : 0 < z.im) (hz_le_sqrt : ‖z‖ + 1 ≤ Real.sqrt ((N : ℝ) * z.im))
    {x : BUpIdx N → ℂ} (hld : x ∈ localLawLDEvent z ε₁ (wignerVarianceMatrix (Measure.pi μ)))
    (hu_le : ∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤ Λd)
    (hGii_lo : ∀ i : Fin N, (2 * (‖z‖ + 1))⁻¹ ≤ ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i‖)
    (hGii_hi : ∀ i : Fin N, ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i‖ ≤ 5 / (‖z‖ + 1))
    (hGmin_hi : ∀ i a : Fin N, a ≠ i → ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ≤ 6 / (‖z‖ + 1))
    (hminor_im_sum : ∀ i : Fin N,
      ∑ a : Fin N, (bMinRes (hermMatrixOfUpper x) {i} z a a).im ≤
        (N : ℝ) * ((resolventTransform (semicircleReal 0 1) z).im + Λd) + z.im⁻¹)
    (i : Fin N) :
    ‖schurError (Measure.pi μ) (wignerVarianceMatrix (Measure.pi μ)) z x i‖ ≤
      (8 + 7 * c₂ + c₃) * (N : ℝ) ^ ε₁ * localLawPsi N z +
        (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) +
        2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd := by
  replace hld :=
    (mem_localLawLDEvent_iff (S := (wignerVarianceMatrix (Measure.pi μ) : Matrix _ _ ℝ))).mp hld
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  set A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  set G := (A - z • 1)⁻¹
  set m := resolventTransform (semicircleReal 0 1) z
  set Ψ := localLawPsi N z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hNy_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz
  have hNε_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε₁ := Real.one_le_rpow (Nat.one_le_cast.mpr hN) hε₁_nn
  have hΨ_nn : 0 ≤ Ψ := localLawPsi_nonneg hz.le
  have hinv_sqN_le : (Real.sqrt N)⁻¹ ≤ Ψ := inv_sqrt_le_localLawPsi hz.le
  have hinv_N_le : (N : ℝ)⁻¹ ≤ Ψ := inv_nat_le_localLawPsi hN hz.le
  have hsqrt_im_le : Real.sqrt (m.im / ((N : ℝ) * z.im)) ≤ Ψ := sqrt_im_div_le_localLawPsi hz.le
  have hfl_norm : ‖fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x‖ ≤
      8 * (N : ℝ) ^ ε₁ * Ψ + (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) := by
    rw [fluctOp_neg_inv_diag_eq μ hz hmean hLp i x]
    have h1 : ‖-A i i‖ ≤ (N : ℝ) ^ ε₁ * Ψ := by
      rw [norm_neg]
      calc ‖A i i‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N := hld.1 i i
        _ = (N : ℝ) ^ ε₁ * (Real.sqrt N)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (N : ℝ) ^ ε₁ * Ψ := by gcongr
    have h2 : ‖∑ a ∈ Finset.univ.erase i, ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) *
          bMinRes A {i} z a a‖ ≤ 6 * (N : ℝ) ^ ε₁ * Ψ := by
      have hsq_le : ∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2 ≤ 36 * (N : ℝ) := by
        calc ∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2
            ≤ ∑ _a ∈ Finset.univ.erase i, (6 : ℝ) ^ 2 := Finset.sum_le_sum fun a ha ↦
              pow_le_pow_left₀ (norm_nonneg _) ((hGmin_hi i a (Finset.mem_erase.mp ha).1).trans
                (div_le_self (by norm_num) (by linarith [norm_nonneg z]))) 2
          _ ≤ ∑ _a : Fin N, (6 : ℝ) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by norm_num
          _ = 36 * (N : ℝ) := by simp; ring
      have hrt : Real.sqrt (∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2) ≤
          6 * Real.sqrt N :=
        (Real.sqrt_le_sqrt hsq_le).trans_eq (by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt (36 : ℝ) = 6 by
              rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
      calc ‖∑ a ∈ Finset.univ.erase i, ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) *
            bMinRes A {i} z a a‖
          ≤ (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ *
              Real.sqrt (∑ a ∈ Finset.univ.erase i, ‖bMinRes A {i} z a a‖ ^ 2) := hld.2.2.1 i
        _ ≤ (N : ℝ) ^ ε₁ * (N : ℝ)⁻¹ * (6 * Real.sqrt N) := by gcongr
        _ = 6 * (N : ℝ) ^ ε₁ * (Real.sqrt N)⁻¹ := by
            field_simp [hN_pos.ne', hsq_pos.ne']; exact Real.sq_sqrt hN_pos.le
        _ ≤ 6 * (N : ℝ) ^ ε₁ * Ψ := by gcongr
    have h3 : ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
          A i a * bMinRes A {i} z a b * A b i‖ ≤
        (N : ℝ) ^ ε₁ * Ψ + (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) := by
      have hsq_le : (N : ℝ)⁻¹ ^ 2 *
          (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            ‖bMinRes A {i} z a b‖ ^ 2) ≤
          m.im / ((N : ℝ) * z.im) + Λd / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 := by
        have hsum_le : ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            ‖bMinRes A {i} z a b‖ ^ 2 ≤ ((N : ℝ) * (m.im + Λd) + z.im⁻¹) / z.im := by
          calc ∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
                ‖bMinRes A {i} z a b‖ ^ 2
              ≤ ∑ a ∈ Finset.univ.erase i, ∑ b : Fin N, ‖bMinRes A {i} z a b‖ ^ 2 :=
                Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
            _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖bMinRes A {i} z a b‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            _ = ∑ a : Fin N, (bMinRes A {i} z a a).im / z.im :=
                Finset.sum_congr rfl fun a _ ↦ sum_norm_minorRes_sq hA {i} hz a
            _ = (∑ a : Fin N, (bMinRes A {i} z a a).im) / z.im := (Finset.sum_div _ _ _).symm
            _ ≤ ((N : ℝ) * (m.im + Λd) + z.im⁻¹) / z.im :=
                div_le_div_of_nonneg_right (hminor_im_sum i) hz.le
        calc (N : ℝ)⁻¹ ^ 2 * _
            ≤ (N : ℝ)⁻¹ ^ 2 * (((N : ℝ) * (m.im + Λd) + z.im⁻¹) / z.im) :=
              mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
          _ = m.im / ((N : ℝ) * z.im) + Λd / ((N : ℝ) * z.im) + ((N : ℝ) * z.im)⁻¹ ^ 2 := by
              field_simp [hN_pos.ne', hz.ne']
      have hrt : (N : ℝ)⁻¹ *
          Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            ‖bMinRes A {i} z a b‖ ^ 2) ≤
          Real.sqrt (m.im / ((N : ℝ) * z.im)) + Real.sqrt (Λd / ((N : ℝ) * z.im)) +
            ((N : ℝ) * z.im)⁻¹ := by
        have hm_im_nn : 0 ≤ m.im :=
          (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
        calc (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Finset.univ.erase i,
              ∑ b ∈ (Finset.univ.erase i).erase a, ‖bMinRes A {i} z a b‖ ^ 2)
            = Real.sqrt ((N : ℝ)⁻¹ ^ 2 *
                (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
                  ‖bMinRes A {i} z a b‖ ^ 2)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hN_pos.le)]
          _ ≤ Real.sqrt (m.im / ((N : ℝ) * z.im) + Λd / ((N : ℝ) * z.im) +
                ((N : ℝ) * z.im)⁻¹ ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ ≤ Real.sqrt (m.im / ((N : ℝ) * z.im) + Λd / ((N : ℝ) * z.im)) +
                Real.sqrt (((N : ℝ) * z.im)⁻¹ ^ 2) := sqrt_add_le (by positivity) (by positivity)
          _ ≤ Real.sqrt (m.im / ((N : ℝ) * z.im)) + Real.sqrt (Λd / ((N : ℝ) * z.im)) +
                ((N : ℝ) * z.im)⁻¹ := by
              rw [Real.sqrt_sq (inv_nonneg.mpr hNy_pos.le)]
              linarith [sqrt_add_le (a := m.im / ((N : ℝ) * z.im)) (b := Λd / ((N : ℝ) * z.im))
                (by positivity) (by positivity)]
      calc ‖∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
            A i a * bMinRes A {i} z a b * A b i‖
          ≤ (N : ℝ) ^ ε₁ * ((N : ℝ)⁻¹ *
              Real.sqrt (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
                ‖bMinRes A {i} z a b‖ ^ 2)) := by rw [← mul_assoc]; exact hld.2.2.2.1 i
        _ ≤ (N : ℝ) ^ ε₁ * (Real.sqrt (m.im / ((N : ℝ) * z.im)) +
              Real.sqrt (Λd / ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹) := by gcongr
        _ ≤ (N : ℝ) ^ ε₁ * Ψ + (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) := by
            have hle : Real.sqrt (m.im / ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹ ≤ Ψ := by
              dsimp only [Ψ]; rw [localLawPsi_def]; linarith [inv_nonneg.mpr hsq_pos.le]
            nlinarith [Real.rpow_nonneg hN_pos.le ε₁]
    linarith [norm_add_le (-A i i + ∑ a ∈ Finset.univ.erase i,
      ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a)
      (∑ a ∈ Finset.univ.erase i, ∑ b ∈ (Finset.univ.erase i).erase a,
        A i a * bMinRes A {i} z a b * A b i),
      norm_add_le (-A i i) (∑ a ∈ Finset.univ.erase i,
        ((‖A i a‖ ^ 2 - S i a : ℝ) : ℂ) * bMinRes A {i} z a a)]
  have hdef_norm : ‖schurDefect S z x i‖ ≤
      7 * c₂ * Ψ + 2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd := by
    rw [schurDefect_def]
    have hS_nn (a b : Fin N) : 0 ≤ S a b := wignerVarianceMatrix_nonneg ν a b
    have ht1 : ‖(S i i : ℂ) * G i i‖ ≤ 5 * c₂ * Ψ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i i)]
      have hG5 : ‖G i i‖ ≤ 5 :=
        (hGii_hi i).trans (div_le_self (by norm_num) (by linarith [norm_nonneg z]))
      calc S i i * ‖G i i‖ ≤ (c₂ / N) * 5 :=
            mul_le_mul (hS_hi i i) hG5 (norm_nonneg _) (by positivity)
        _ = 5 * c₂ * (N : ℝ)⁻¹ := by ring
        _ ≤ 5 * c₂ * Ψ := by gcongr
    have ht2 : ‖∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i)‖ ≤
        2 * c₂ * Ψ + 2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd := by
      have hcs : ∑ a ∈ Finset.univ.erase i, ‖G a i‖ * ‖G i a‖ ≤ (m.im + Λd) / z.im := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i)
          (fun a ↦ ‖G a i‖) (fun a ↦ ‖G i a‖)
        have hcol : ∑ a ∈ Finset.univ.erase i, ‖G a i‖ ^ 2 ≤ (G i i).im / z.im :=
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
            (by simpa only [bMinRes_empty] using sum_norm_minorRes_col_sq hA ∅ hz i)
        have hrow : ∑ a ∈ Finset.univ.erase i, ‖G i a‖ ^ 2 ≤ (G i i).im / z.im :=
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
            (by simpa only [bMinRes_empty] using sum_norm_minorRes_sq hA ∅ hz i)
        have him_le : (G i i).im ≤ m.im + Λd := by
          have : (G i i - m).im = (G i i).im - m.im := by simp
          linarith [(le_abs_self (G i i - m).im).trans (Complex.abs_im_le_norm _), hu_le i]
        have hGii_im_nn : 0 ≤ (G i i).im := by
          simpa only [bMinRes_empty] using
            (im_minorRes_self_pos hA ∅ hz (Finset.notMem_empty i)).le
        have hsq_le : (∑ a ∈ Finset.univ.erase i, ‖G a i‖ * ‖G i a‖) ^ 2 ≤
            ((G i i).im / z.im) ^ 2 := by
          rw [sq ((G i i).im / z.im)]
          exact h1.trans (mul_le_mul hcol hrow
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
        exact ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).mp
          hsq_le).trans (div_le_div_of_nonneg_right him_le hz.le)
      have hsum_le : ‖∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i)‖ ≤
          2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * (m.im + Λd) := by
        calc ‖∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i)‖
            ≤ ∑ a ∈ Finset.univ.erase i, ‖(S i a : ℂ) * (G a i * G i a / G i i)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ a ∈ Finset.univ.erase i,
                (c₂ / N) * (2 * (‖z‖ + 1)) * (‖G a i‖ * ‖G i a‖) := Finset.sum_le_sum fun a _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i a), norm_div, norm_mul]
              have hinv : (‖G i i‖)⁻¹ ≤ 2 * (‖z‖ + 1) := by
                have h0 := inv_anti₀ (by positivity) (hGii_lo i); rwa [inv_inv] at h0
              rw [div_eq_mul_inv]
              calc S i a * (‖G a i‖ * ‖G i a‖ * ‖G i i‖⁻¹)
                  ≤ (c₂ / N) * (‖G a i‖ * ‖G i a‖ * (2 * (‖z‖ + 1))) :=
                    mul_le_mul (hS_hi i a) (mul_le_mul_of_nonneg_left hinv (by positivity))
                      (by positivity) (by positivity)
                _ = (c₂ / N) * (2 * (‖z‖ + 1)) * (‖G a i‖ * ‖G i a‖) := by ring
          _ = (c₂ / N) * (2 * (‖z‖ + 1)) * ∑ a ∈ Finset.univ.erase i, ‖G a i‖ * ‖G i a‖ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (c₂ / N) * (2 * (‖z‖ + 1)) * ((m.im + Λd) / z.im) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = 2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * (m.im + Λd) := by
              field_simp [hN_pos.ne', hz.ne']
      have hm_term : ((‖z‖ + 1) / ((N : ℝ) * z.im)) * m.im ≤ Ψ := by
        have hm_im_nn : 0 ≤ m.im :=
          (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
        have hrt_im : Real.sqrt m.im ≤ 1 :=
          Real.sqrt_le_one.mpr (im_resolventTransform_semicircleReal_zero_one_le_one hz)
        have hrt_frac : (‖z‖ + 1) / Real.sqrt ((N : ℝ) * z.im) ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr hNy_pos)).mpr hz_le_sqrt
        have hrew : ((‖z‖ + 1) / ((N : ℝ) * z.im)) * m.im =
            ((‖z‖ + 1) / Real.sqrt ((N : ℝ) * z.im)) * Real.sqrt m.im *
              Real.sqrt (m.im / ((N : ℝ) * z.im)) := by
          rw [Real.sqrt_div hm_im_nn]
          field_simp [(Real.sqrt_pos.mpr hNy_pos).ne']
          rw [Real.sq_sqrt hm_im_nn, Real.sq_sqrt hNy_pos.le]; ring
        calc ((‖z‖ + 1) / ((N : ℝ) * z.im)) * m.im
            = ((‖z‖ + 1) / Real.sqrt ((N : ℝ) * z.im)) * Real.sqrt m.im *
                Real.sqrt (m.im / ((N : ℝ) * z.im)) := hrew
          _ ≤ 1 * 1 * Real.sqrt (m.im / ((N : ℝ) * z.im)) :=
              mul_le_mul (mul_le_mul hrt_frac hrt_im (Real.sqrt_nonneg _) zero_le_one)
                le_rfl (Real.sqrt_nonneg _) (by norm_num)
          _ ≤ Ψ := by simpa only [one_mul] using hsqrt_im_le
      calc ‖∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i)‖
          ≤ 2 * c₂ * (((‖z‖ + 1) / ((N : ℝ) * z.im)) * m.im) +
              2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd := by
            linarith [show 2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * (m.im + Λd) =
              2 * c₂ * (((‖z‖ + 1) / ((N : ℝ) * z.im)) * m.im) +
              2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd by ring]
        _ ≤ 2 * c₂ * Ψ + 2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd := by gcongr
    linarith [norm_add_le ((S i i : ℂ) * G i i)
      (∑ a ∈ Finset.univ.erase i, (S i a : ℂ) * (G a i * G i a / G i i))]
  have hr_norm : ‖((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * m‖ ≤ c₃ * Ψ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |∑ j : Fin N, S i j - 1| * ‖m‖
        ≤ (c₃ / N) * 1 := mul_le_mul (hS_row i)
          (norm_resolventTransform_semicircleReal_zero_one_le_one hz)
          (norm_nonneg _) (by positivity)
      _ = c₃ * (N : ℝ)⁻¹ := by ring
      _ ≤ c₃ * Ψ := by gcongr
  rw [schurError_def]
  have ht1 := norm_sub_le
    (-fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x + schurDefect S z x i)
    (((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * m)
  have ht2 := norm_add_le
    (-fluctOp ν i (fun y ↦ -((hermMatrixOfUpper y - z • 1)⁻¹ i i)⁻¹) x) (schurDefect S z x i)
  rw [norm_neg] at ht2
  have hΨ_le := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΨ_nn hNε_ge1)
    (by positivity : (0 : ℝ) ≤ 7 * c₂ + c₃)
  linarith [show (7 * c₂ + c₃) * ((N : ℝ) ^ ε₁ * Ψ) = (7 * c₂ + c₃) * (N : ℝ) ^ ε₁ * Ψ by ring]

private lemma bootstrap_diag_bound {N : ℕ} (hN : 1 ≤ N)
    {c₁ c₂ c₃ cD ε₁ Λd : ℝ} (hc₁ : 0 < c₁) (hc₂_nn : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hcD : 0 < cD) (hε₁_nn : 0 ≤ ε₁) (hΛd_nn : 0 ≤ Λd)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS_sym : ∀ i j, S i j = S j i)
    (hS_nn : ∀ i j, 0 ≤ S i j) (hS_lo : ∀ i j, i ≠ j → c₁ / N ≤ S i j)
    (hS_row : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / N)
    (hN_large : 2 * (c₃ + 2 * c₁) ≤ c₁ * N) (hc₃N : c₃ ≤ N)
    {z : ℂ} (hz : 0 < z.im) (hdenom : cD ≤ ‖semicircleStabilityDenom 0 1 z‖)
    (habsorb : bootstrapK0 c₁ cD *
      (2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) + c₃ / N) ≤ 1 / 4)
    (u Z' : Fin N → ℂ)
    (heq : ∀ i : Fin N,
      let m := resolventTransform (semicircleReal 0 1) z
      u i - m ^ 2 * (∑ j : Fin N, (S i j : ℂ) * u j) =
        m * u i * (∑ j : Fin N, (S i j : ℂ) * u j) - m * (m + u i) * Z' i)
    (hΛd_c1 : Λd ≤ c₁ / 24) (hΛd_cD : Λd ≤ cD / 4)
    (hu_le : ∀ i : Fin N, ‖u i‖ ≤ Λd) (hΛd_le : ∀ M : ℝ, (∀ i : Fin N, ‖u i‖ ≤ M) → Λd ≤ M)
    (hZ_bound : ∀ i : Fin N, ‖Z' i‖ ≤
      (8 + 7 * c₂ + c₃) * (N : ℝ) ^ ε₁ * localLawPsi N z +
        (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) +
        2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd) :
    Λd ≤ bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z := by
  set m := resolventTransform (semicircleReal 0 1) z
  set Ψ := localLawPsi N z
  set BZ : ℝ := (8 + 7 * c₂ + c₃) * (N : ℝ) ^ ε₁ * Ψ +
    (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) +
    2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNy_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz
  have hNε_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε₁ := Real.one_le_rpow (Nat.one_le_cast.mpr hN) hε₁_nn
  have hN2ε_eq : (N : ℝ) ^ (2 * ε₁) = (N : ℝ) ^ ε₁ * (N : ℝ) ^ ε₁ := by
    rw [two_mul, Real.rpow_add hN_pos]
  have hNε_le : (N : ℝ) ^ ε₁ ≤ (N : ℝ) ^ (2 * ε₁) := by
    rw [hN2ε_eq]; exact le_mul_of_one_le_right (by positivity) hNε_ge1
  have hΨ_nn : 0 ≤ Ψ := localLawPsi_nonneg hz.le
  have hinv_Ny_le : ((N : ℝ) * z.im)⁻¹ ≤ Ψ := inv_mul_im_le_localLawPsi
  have hstab := vectorSemicircle_stability hN hc₁ hc₃ hN_large S hS_sym hS_nn hS_lo hS_row hz u Z'
    heq hΛd_c1 hu_le hZ_bound
  set ubar : ℂ := ((N : ℂ)⁻¹) * ∑ i : Fin N, u i
  set v : Fin N → ℂ := fun i ↦ u i - ubar
  have hv_le : ∀ i, ‖v i‖ ≤ (16 / c₁) * (BZ + (c₃ / N) * Λd) := hstab.1
  have hres_eq := hstab.2
  have hubar_le : ‖ubar‖ ≤ Λd := by
    dsimp only [ubar]; rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, u i‖
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖u i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, Λd :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hu_le i) (by positivity)
      _ = Λd := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
  have hBZ_nn : 0 ≤ BZ := by positivity
  have hc₁_le_two : c₁ ≤ 2 := by
    let z0 : Fin N := ⟨0, hN⟩
    have hsum_le : ∑ j : Fin N, S z0 j ≤ 1 + c₃ / N := by linarith [(abs_le.mp (hS_row z0)).2]
    have hcard_ge : ((N - 1 : ℕ) : ℝ) * (c₁ / N) ≤ ∑ j ∈ Finset.univ.erase z0, S z0 j := by
      calc ((N - 1 : ℕ) : ℝ) * (c₁ / N)
          = ∑ _j ∈ Finset.univ.erase z0, (c₁ / N) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase z0, S z0 j :=
            Finset.sum_le_sum fun j hj ↦ hS_lo _ _ (Finset.ne_of_mem_erase hj).symm
    have hle_sum : ∑ j ∈ Finset.univ.erase z0, S z0 j ≤ ∑ j : Fin N, S z0 j :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ hS_nn _ j
    have hsub_eq : ((N - 1 : ℕ) : ℝ) * (c₁ / N) = c₁ - c₁ / N := by
      rw [Nat.cast_sub hN, Nat.cast_one]; field_simp [hN_pos.ne']
    have hfrac : (c₃ + 2 * c₁) / N ≤ c₁ / 2 :=
      (div_le_div_iff₀ hN_pos zero_lt_two).mpr (by linarith)
    have hsplit : c₃ / N + 2 * (c₁ / N) = (c₃ + 2 * c₁) / N := by rw [add_div, mul_div_assoc]
    linarith [div_nonneg hc₁.le hN_pos.le]
  have hΛd_le1 : Λd ≤ 1 / 2 := by linarith
  have hv_le1 (i : Fin N) : ‖v i‖ ≤ 1 := by
    linarith [norm_sub_le (u i) ubar, hu_le i, hubar_le]
  have hSrow_le2 (i : Fin N) : ∑ j : Fin N, S i j ≤ 2 := by
    linarith [(abs_le.mp (hS_row i)).2, (div_le_one hN_pos).mpr hc₃N]
  have hres_le : ‖semicircleResidual 0 1 z (m + ubar)‖ ≤
      (32 / c₁ + 2) * BZ + (32 / c₁ + 3) * (c₃ / N) * Λd := by
    set Vb : ℝ := (16 / c₁) * (BZ + (c₃ / N) * Λd)
    have hVb_nn : 0 ≤ Vb := by positivity
    have havg_r (w : Fin N → ℂ) {W : ℝ} (hW : ∀ i, ‖w i‖ ≤ W) :
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * w i‖ ≤ (c₃ / N) * W := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * w i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * w i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (c₃ / N) * W := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul (hS_row i) (hW i) (norm_nonneg _) (by positivity)) (by positivity)
        _ = (c₃ / N) * W := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
    have ht1 : ‖-((N : ℂ)⁻¹ * ∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j))‖ ≤ 2 * Vb := by
      rw [norm_neg, norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖v i * (∑ j : Fin N, (S i j : ℂ) * v j)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, 2 * Vb := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul]
              have hSv : ‖∑ j : Fin N, (S i j : ℂ) * v j‖ ≤ 2 * Vb := by
                calc ‖∑ j : Fin N, (S i j : ℂ) * v j‖
                    ≤ ∑ j : Fin N, ‖(S i j : ℂ) * v j‖ := norm_sum_le _ _
                  _ ≤ ∑ j : Fin N, S i j * Vb := Finset.sum_le_sum fun j _ ↦ by
                      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i j)]
                      exact mul_le_mul_of_nonneg_left (hv_le j) (hS_nn i j)
                  _ = (∑ j : Fin N, S i j) * Vb := (Finset.sum_mul _ _ _).symm
                  _ ≤ 2 * Vb := mul_le_mul_of_nonneg_right (hSrow_le2 i) hVb_nn
              exact (mul_le_mul (hv_le1 i) hSv (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
            (by positivity)
        _ = 2 * Vb := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
    have ht2 : ‖ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * v i)‖ ≤
        (c₃ / N) * Λd := by
      rw [norm_mul]
      have h2L : ∀ i, ‖v i‖ ≤ 2 * Λd := fun i ↦ by
        linarith [norm_sub_le (u i) ubar, hu_le i, hubar_le]
      calc ‖ubar‖ * ‖(N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * v i‖
          ≤ (1 / 2) * ((c₃ / N) * (2 * Λd)) :=
            mul_le_mul (hubar_le.trans hΛd_le1) (havg_r v h2L) (norm_nonneg _) (by norm_num)
        _ = (c₃ / N) * Λd := by ring
    have ht3 : ‖ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * u i)‖ ≤
        (c₃ / N) * Λd := by
      rw [norm_mul]
      exact (mul_le_mul (hubar_le.trans (by linarith)) (havg_r u hu_le) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have ht4 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (m + u i) * Z' i‖ ≤ 2 * BZ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (m + u i) * Z' i‖
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(m + u i) * Z' i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, 2 * BZ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_mul]
              have hmu : ‖m + u i‖ ≤ 2 := by
                linarith [norm_add_le m (u i),
                  norm_resolventTransform_semicircleReal_zero_one_le_one hz, hu_le i]
              exact mul_le_mul hmu (hZ_bound i) (norm_nonneg _) (by norm_num)) (by positivity)
        _ = 2 * BZ := by simp [← mul_assoc, inv_mul_cancel₀ hN_pos.ne']
    have ht5 : ‖m * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * u i)‖ ≤
        (c₃ / N) * Λd := by
      rw [norm_mul]
      exact (mul_le_mul (norm_resolventTransform_semicircleReal_zero_one_le_one hz)
        (havg_r u hu_le) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [hres_eq]
    let a1 := -((N : ℂ)⁻¹ * ∑ i : Fin N, v i * (∑ j : Fin N, (S i j : ℂ) * v j))
    let a2 := ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * v i)
    let a3 := ubar * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * u i)
    let a4 := (N : ℂ)⁻¹ * ∑ i : Fin N, (m + u i) * Z' i
    let a5 := m * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, S i j - 1 : ℝ) : ℂ) * u i)
    change ‖a1 - a2 - a3 + a4 - a5‖ ≤ _
    have hVb_eq : 2 * Vb + 3 * ((c₃ / N) * Λd) + 2 * BZ =
        (32 / c₁ + 2) * BZ + (32 / c₁ + 3) * (c₃ / N) * Λd := by dsimp only [Vb]; ring
    linarith [norm_sub_le (a1 - a2 - a3 + a4) a5, norm_add_le (a1 - a2 - a3) a4,
      norm_sub_le (a1 - a2) a3, norm_sub_le a1 a2]
  have hubar_stab : ‖ubar‖ ≤
      (2 / cD) * ((32 / c₁ + 2) * BZ + (32 / c₁ + 3) * (c₃ / N) * Λd) := by
    have hclose : ((1 : ℝ≥0) : ℝ) * ‖(m + ubar) - m‖ ≤ ‖semicircleStabilityDenom 0 1 z‖ / 2 := by
      simp only [NNReal.coe_one, one_mul, add_sub_cancel_left]
      linarith [hubar_le, hΛd_cD, hdenom]
    have h2 : ‖ubar‖ ≤ 2 * ‖semicircleResidual 0 1 z (m + ubar)‖ /
        ‖semicircleStabilityDenom 0 1 z‖ := by
      simpa [m] using
        norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1) hz hclose
    calc ‖ubar‖ ≤ 2 * ‖semicircleResidual 0 1 z (m + ubar)‖ / ‖semicircleStabilityDenom 0 1 z‖ := h2
      _ ≤ 2 * ((32 / c₁ + 2) * BZ + (32 / c₁ + 3) * (c₃ / N) * Λd) / cD :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hres_le zero_le_two) hcD hdenom
      _ = (2 / cD) * ((32 / c₁ + 2) * BZ + (32 / c₁ + 3) * (c₃ / N) * Λd) := by ring
  have hΛd_ineq : Λd ≤ bootstrapK0 c₁ cD * BZ + bootstrapK0 c₁ cD * (c₃ / N) * Λd := by
    refine hΛd_le _ fun i ↦ ?_
    have hui : ‖u i‖ ≤ ‖ubar‖ + ‖v i‖ := by
      simpa only [v, add_sub_cancel] using norm_add_le ubar (u i - ubar)
    have hcoef_le : (2 / cD) * (32 / c₁ + 3) + 16 / c₁ ≤ bootstrapK0 c₁ cD := by
      unfold bootstrapK0
      have hd : ((2 / cD) * (32 / c₁ + 2) + 16 / c₁ + 6 / cD) -
          ((2 / cD) * (32 / c₁ + 3) + 16 / c₁) = 4 / cD := by ring
      linarith [div_pos (by norm_num : (0 : ℝ) < 4) hcD]
    have hK_eq : (2 / cD) * (32 / c₁ + 2) + 16 / c₁ ≤ bootstrapK0 c₁ cD := by
      unfold bootstrapK0; linarith [div_pos (by norm_num : (0 : ℝ) < 6) hcD]
    have h1 := hv_le i
    calc ‖u i‖ ≤ ‖ubar‖ + ‖v i‖ := hui
      _ ≤ ((2 / cD) * (32 / c₁ + 2) + 16 / c₁) * BZ +
            ((2 / cD) * (32 / c₁ + 3) + 16 / c₁) * ((c₃ / N) * Λd) := by
          linarith [show (2 / cD) * ((32 / c₁ + 2) * BZ + (32 / c₁ + 3) * (c₃ / N) * Λd) +
            (16 / c₁) * (BZ + (c₃ / N) * Λd) =
            ((2 / cD) * (32 / c₁ + 2) + 16 / c₁) * BZ +
            ((2 / cD) * (32 / c₁ + 3) + 16 / c₁) * ((c₃ / N) * Λd) by ring]
      _ ≤ bootstrapK0 c₁ cD * BZ + bootstrapK0 c₁ cD * (c₃ / N) * Λd := by
          have hc3L : 0 ≤ (c₃ / N) * Λd := by positivity
          have hm1 := mul_le_mul_of_nonneg_right hK_eq hBZ_nn
          have hm2 := mul_le_mul_of_nonneg_right hcoef_le hc3L
          linarith [show bootstrapK0 c₁ cD * ((c₃ / N) * Λd) =
            bootstrapK0 c₁ cD * (c₃ / N) * Λd by ring]
  have hK0_pos := bootstrapK0_pos hc₁ hcD
  have hamgm : bootstrapK0 c₁ cD * (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) ≤
      (1 / 4) * Λd + (bootstrapK0 c₁ cD) ^ 2 * (N : ℝ) ^ (2 * ε₁) * Ψ := by
    have htight : 0 ≤ (Real.sqrt Λd / 2 -
        bootstrapK0 c₁ cD * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im)) ^ 2 := sq_nonneg _
    have hcross : 2 * (Real.sqrt Λd / 2) *
        (bootstrapK0 c₁ cD * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im)) =
        bootstrapK0 c₁ cD * (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) := by
      rw [Real.sqrt_div hΛd_nn]; ring
    have hsq1 : (Real.sqrt Λd / 2) ^ 2 = (1 / 4) * Λd := by
      rw [div_pow, Real.sq_sqrt hΛd_nn]; ring
    have hsq2 : (bootstrapK0 c₁ cD * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im)) ^ 2 =
        (bootstrapK0 c₁ cD) ^ 2 * (N : ℝ) ^ (2 * ε₁) * ((N : ℝ) * z.im)⁻¹ := by
      rw [div_pow, Real.sq_sqrt hNy_pos.le, mul_pow,
        show ((N : ℝ) ^ ε₁) ^ 2 = (N : ℝ) ^ (2 * ε₁) by rw [sq, hN2ε_eq], div_eq_mul_inv]
    have hexp := sub_sq (Real.sqrt Λd / 2)
      (bootstrapK0 c₁ cD * (N : ℝ) ^ ε₁ / Real.sqrt ((N : ℝ) * z.im))
    rw [hsq1, hsq2, hcross] at hexp
    have hny_to_Ψ : (bootstrapK0 c₁ cD) ^ 2 * (N : ℝ) ^ (2 * ε₁) * ((N : ℝ) * z.im)⁻¹ ≤
        (bootstrapK0 c₁ cD) ^ 2 * (N : ℝ) ^ (2 * ε₁) * Ψ := by gcongr
    linarith
  have habs_Λ : bootstrapK0 c₁ cD * (2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) + c₃ / N) * Λd ≤
      (1 / 4) * Λd := mul_le_mul_of_nonneg_right habsorb hΛd_nn
  have hterm1 : bootstrapK0 c₁ cD * ((8 + 7 * c₂ + c₃) * (N : ℝ) ^ ε₁ * Ψ) ≤
      bootstrapK0 c₁ cD * (8 + 7 * c₂ + c₃) * (N : ℝ) ^ (2 * ε₁) * Ψ := by
    have hpos : 0 ≤ bootstrapK0 c₁ cD * (8 + 7 * c₂ + c₃) * Ψ := by positivity
    have hmul := mul_le_mul_of_nonneg_right hNε_le hpos
    linarith [show (N : ℝ) ^ ε₁ * (bootstrapK0 c₁ cD * (8 + 7 * c₂ + c₃) * Ψ) =
      bootstrapK0 c₁ cD * ((8 + 7 * c₂ + c₃) * (N : ℝ) ^ ε₁ * Ψ) by ring,
      show (N : ℝ) ^ (2 * ε₁) * (bootstrapK0 c₁ cD * (8 + 7 * c₂ + c₃) * Ψ) =
      bootstrapK0 c₁ cD * (8 + 7 * c₂ + c₃) * (N : ℝ) ^ (2 * ε₁) * Ψ by ring]
  have hexp_BZ : bootstrapK0 c₁ cD * BZ + bootstrapK0 c₁ cD * (c₃ / N) * Λd =
      bootstrapK0 c₁ cD * ((8 + 7 * c₂ + c₃) * (N : ℝ) ^ ε₁ * Ψ) +
      bootstrapK0 c₁ cD * (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) +
      bootstrapK0 c₁ cD * (2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) + c₃ / N) * Λd := by
    dsimp only [BZ]; ring
  unfold bootstrapCd
  linarith

private lemma bootstrap_offDiag_bound {N : ℕ} (hN : 1 ≤ N)
    {c₁ c₂ c₃ cD ε₁ Λd : ℝ} (hc₁ : 0 < c₁) (hc₂_nn : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hcD : 0 < cD) (hε₁_nn : 0 ≤ ε₁) (hΛd_nn : 0 ≤ Λd)
    (S : Matrix (Fin N) (Fin N) ℝ) {z : ℂ} (hz : 0 < z.im)
    {x : BUpIdx N → ℂ} (hld : x ∈ localLawLDEvent z ε₁ S)
    (hGii_hi : ∀ i : Fin N, ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i‖ ≤ 5 / (‖z‖ + 1))
    (hGmin_hi : ∀ i a : Fin N, a ≠ i → ‖bMinRes (hermMatrixOfUpper x) {i} z a a‖ ≤ 6 / (‖z‖ + 1))
    (hminor_im_sum : ∀ i : Fin N,
      ∑ a : Fin N, (bMinRes (hermMatrixOfUpper x) {i} z a a).im ≤
        (N : ℝ) * ((resolventTransform (semicircleReal 0 1) z).im + Λd) + z.im⁻¹)
    (hΛd_bound : Λd ≤ bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z)
    {i j : Fin N} (hij : i ≠ j) :
    ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤
      bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z / (‖z‖ + 1) ^ 2 := by
  rw [mem_localLawLDEvent_iff] at hld
  set A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  set G := (A - z • 1)⁻¹
  set m := resolventTransform (semicircleReal 0 1) z
  set Ψ := localLawPsi N z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNy_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz
  have hzp1_pos : 0 < ‖z‖ + 1 := by positivity
  have hNε_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ε₁ := Real.one_le_rpow (Nat.one_le_cast.mpr hN) hε₁_nn
  have hN2ε_eq : (N : ℝ) ^ (2 * ε₁) = (N : ℝ) ^ ε₁ * (N : ℝ) ^ ε₁ := by
    rw [two_mul, Real.rpow_add hN_pos]
  have hNε_le : (N : ℝ) ^ ε₁ ≤ (N : ℝ) ^ (2 * ε₁) := by
    rw [hN2ε_eq]; exact le_mul_of_one_le_right (by positivity) hNε_ge1
  have hΨ_nn : 0 ≤ Ψ := localLawPsi_nonneg hz.le
  have hinv_sqN_le : (Real.sqrt N)⁻¹ ≤ Ψ := inv_sqrt_le_localLawPsi hz.le
  have hsqrt_im_le : Real.sqrt (m.im / ((N : ℝ) * z.im)) ≤ Ψ := sqrt_im_div_le_localLawPsi hz.le
  have hinv_Ny_le : ((N : ℝ) * z.im)⁻¹ ≤ Ψ := inv_mul_im_le_localLawPsi
  have hoff_eq := minorRes_offDiag_eq hA ∅ hz (Finset.notMem_empty i) (Finset.notMem_empty j) hij
  rw [bMinRes_empty, show insert i (∅ : Finset (Fin N)) = {i} from rfl] at hoff_eq
  let Sij : Finset (Fin N) := insert j (insert i ∅)
  let Fij : Finset (Fin N) := Finset.univ.filter (fun a : Fin N ↦ a ∉ Sij)
  have htr2 : ∑ a : Fin N, (bMinRes A Sij z a a).im ≤ (N : ℝ) * (m.im + Λd) + 2 * z.im⁻¹ := by
    have htr_j := norm_minorRes_trace_sub_insert_le hA {i} hz
      (by simp [hij.symm] : j ∉ ({i} : Finset (Fin N)))
    have hdiff : (∑ a : Fin N, (bMinRes A Sij z a a).im) -
        ∑ a : Fin N, (bMinRes A {i} z a a).im ≤ z.im⁻¹ := by
      have him_eq : (∑ a : Fin N, (bMinRes A Sij z a a).im) -
          ∑ a : Fin N, (bMinRes A {i} z a a).im =
          -((∑ a : Fin N, bMinRes A {i} z a a) - ∑ a : Fin N, bMinRes A Sij z a a).im := by
        simp [Sij, Complex.im_sum]
      rw [him_eq]; exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans htr_j)
    linarith [hminor_im_sum i]
  have hbil_sq : (N : ℝ)⁻¹ ^ 2 * (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2) ≤
      m.im / ((N : ℝ) * z.im) + Λd / ((N : ℝ) * z.im) + 2 * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
    have hsum_le : ∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2 ≤
        ((N : ℝ) * (m.im + Λd) + 2 * z.im⁻¹) / z.im := by
      calc ∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2
          ≤ ∑ a ∈ Fij, ∑ b : Fin N, ‖bMinRes A Sij z a b‖ ^ 2 :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
        _ ≤ ∑ a : Fin N, ∑ b : Fin N, ‖bMinRes A Sij z a b‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        _ = ∑ a : Fin N, (bMinRes A Sij z a a).im / z.im :=
            Finset.sum_congr rfl fun a _ ↦ sum_norm_minorRes_sq hA Sij hz a
        _ = (∑ a : Fin N, (bMinRes A Sij z a a).im) / z.im := (Finset.sum_div _ _ _).symm
        _ ≤ ((N : ℝ) * (m.im + Λd) + 2 * z.im⁻¹) / z.im := div_le_div_of_nonneg_right htr2 hz.le
    calc (N : ℝ)⁻¹ ^ 2 * _
        ≤ (N : ℝ)⁻¹ ^ 2 * (((N : ℝ) * (m.im + Λd) + 2 * z.im⁻¹) / z.im) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = m.im / ((N : ℝ) * z.im) + Λd / ((N : ℝ) * z.im) + 2 * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
          field_simp [hN_pos.ne', hz.ne']
  have hbil_rt : (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2) ≤
      Real.sqrt (m.im / ((N : ℝ) * z.im)) + Real.sqrt (Λd / ((N : ℝ) * z.im)) +
        2 * ((N : ℝ) * z.im)⁻¹ := by
    have hm_im_nn : 0 ≤ m.im :=
      (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
    calc (N : ℝ)⁻¹ * Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2)
        = Real.sqrt ((N : ℝ)⁻¹ ^ 2 * (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hN_pos.le)]
      _ ≤ Real.sqrt (m.im / ((N : ℝ) * z.im) + Λd / ((N : ℝ) * z.im) +
            (2 * ((N : ℝ) * z.im)⁻¹) ^ 2) := Real.sqrt_le_sqrt (hbil_sq.trans (by
          have : 2 * ((N : ℝ) * z.im)⁻¹ ^ 2 ≤ (2 * ((N : ℝ) * z.im)⁻¹) ^ 2 := by
            rw [mul_pow]; nlinarith [sq_nonneg ((N : ℝ) * z.im)⁻¹]
          linarith))
      _ ≤ Real.sqrt (m.im / ((N : ℝ) * z.im) + Λd / ((N : ℝ) * z.im)) +
            Real.sqrt ((2 * ((N : ℝ) * z.im)⁻¹) ^ 2) := sqrt_add_le (by positivity) (by positivity)
      _ ≤ Real.sqrt (m.im / ((N : ℝ) * z.im)) + Real.sqrt (Λd / ((N : ℝ) * z.im)) +
            2 * ((N : ℝ) * z.im)⁻¹ := by
          rw [Real.sqrt_sq (by positivity)]
          linarith [sqrt_add_le (a := m.im / ((N : ℝ) * z.im)) (b := Λd / ((N : ℝ) * z.im))
            (by positivity) (by positivity)]
  have hrt_Λ : Real.sqrt (Λd / ((N : ℝ) * z.im)) ≤
      Real.sqrt (bootstrapCd c₁ c₂ c₃ cD) * (N : ℝ) ^ ε₁ * Ψ := by
    have hCd_nn : 0 ≤ bootstrapCd c₁ c₂ c₃ cD := (bootstrapCd_pos hc₁ hc₂_nn hc₃ hcD).le
    calc Real.sqrt (Λd / ((N : ℝ) * z.im))
        ≤ Real.sqrt (bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * Ψ * Ψ) := Real.sqrt_le_sqrt (by
          rw [div_eq_mul_inv]
          exact mul_le_mul hΛd_bound hinv_Ny_le (inv_nonneg.mpr hNy_pos.le) (by positivity))
      _ = Real.sqrt (bootstrapCd c₁ c₂ c₃ cD * ((N : ℝ) ^ ε₁ * Ψ) ^ 2) := by
          congr 1; rw [mul_pow, sq ((N : ℝ) ^ ε₁), ← hN2ε_eq]; ring
      _ = Real.sqrt (bootstrapCd c₁ c₂ c₃ cD) * (N : ℝ) ^ ε₁ * Ψ := by
          rw [Real.sqrt_mul hCd_nn, Real.sqrt_sq (by positivity)]; ring
  have hbracket : ‖A i j - ∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j‖ ≤
      (4 + Real.sqrt (bootstrapCd c₁ c₂ c₃ cD)) * (N : ℝ) ^ (2 * ε₁) * Ψ := by
    have hAij : ‖A i j‖ ≤ (N : ℝ) ^ (2 * ε₁) * Ψ := by
      calc ‖A i j‖ ≤ (N : ℝ) ^ ε₁ / Real.sqrt N := hld.1 i j
        _ = (N : ℝ) ^ ε₁ * (Real.sqrt N)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (N : ℝ) ^ (2 * ε₁) * Ψ := mul_le_mul hNε_le hinv_sqN_le (by positivity) (by positivity)
    have hbil : ‖∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j‖ ≤
        (3 + Real.sqrt (bootstrapCd c₁ c₂ c₃ cD)) * (N : ℝ) ^ (2 * ε₁) * Ψ := by
      have hb := hld.2.2.2.2 i j hij; dsimp only at hb
      calc ‖∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j‖
          ≤ (N : ℝ) ^ ε₁ * ((N : ℝ)⁻¹ *
              Real.sqrt (∑ a ∈ Fij, ∑ b ∈ Fij, ‖bMinRes A Sij z a b‖ ^ 2)) := by
            rw [← mul_assoc]; exact hb
        _ ≤ (N : ℝ) ^ ε₁ * (Real.sqrt (m.im / ((N : ℝ) * z.im)) +
              Real.sqrt (Λd / ((N : ℝ) * z.im)) + 2 * ((N : ℝ) * z.im)⁻¹) := by gcongr
        _ ≤ (N : ℝ) ^ ε₁ * (3 * Ψ + Real.sqrt (bootstrapCd c₁ c₂ c₃ cD) * (N : ℝ) ^ ε₁ * Ψ) :=
            mul_le_mul_of_nonneg_left (by linarith [hsqrt_im_le, hinv_Ny_le, hrt_Λ]) (by positivity)
        _ = 3 * (N : ℝ) ^ ε₁ * Ψ +
              Real.sqrt (bootstrapCd c₁ c₂ c₃ cD) * (N : ℝ) ^ (2 * ε₁) * Ψ := by
            rw [hN2ε_eq]; ring
        _ ≤ 3 * (N : ℝ) ^ (2 * ε₁) * Ψ +
              Real.sqrt (bootstrapCd c₁ c₂ c₃ cD) * (N : ℝ) ^ (2 * ε₁) * Ψ := by gcongr
        _ = (3 + Real.sqrt (bootstrapCd c₁ c₂ c₃ cD)) * (N : ℝ) ^ (2 * ε₁) * Ψ := by ring
    linarith [norm_sub_le (A i j) (∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j)]
  have hGij : G i j = -G i i * bMinRes A {i} z j j *
      (A i j - ∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j) := hoff_eq
  rw [hGij, norm_mul, norm_mul, norm_neg]
  calc ‖G i i‖ * ‖bMinRes A {i} z j j‖ *
        ‖A i j - ∑ a ∈ Fij, ∑ b ∈ Fij, A i a * bMinRes A Sij z a b * A b j‖
      ≤ (5 / (‖z‖ + 1)) * (6 / (‖z‖ + 1)) *
          ((4 + Real.sqrt (bootstrapCd c₁ c₂ c₃ cD)) * (N : ℝ) ^ (2 * ε₁) * Ψ) :=
        mul_le_mul (mul_le_mul (hGii_hi i) (hGmin_hi i j hij.symm) (norm_nonneg _) (by positivity))
          hbracket (norm_nonneg _) (by positivity)
    _ = bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * Ψ / (‖z‖ + 1) ^ 2 := by
        unfold bootstrapCo; field_simp [hzp1_pos.ne']; ring

/-- **Deterministic self-improving bootstrap step on `localLawLDEvent`.**
Under the weak a priori entrywise bounds at `z`, every sample `x ∈ localLawLDEvent z ε₁ S`
satisfies the sharp entrywise diagonal and off-diagonal bounds in terms of `localLawPsi N z`. -/
theorem deterministic_bootstrap_step {N : ℕ} (hN : 1 ≤ N)
    (μ : BUpIdx N → Measure ℂ) [∀ e, IsProbabilityMeasure (μ e)]
    (hmean : ∀ e : BUpIdx N, ∫ w, w ∂(μ e) = 0)
    (hLp : ∀ e : BUpIdx N, MemLp (fun w : ℂ ↦ w) 2 (μ e))
    {c₁ c₂ c₃ cD ε₁ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hcD : 0 < cD) (hε₁_nn : 0 ≤ ε₁)
    (hS_lo : ∀ i j, i ≠ j → c₁ / N ≤ wignerVarianceMatrix (Measure.pi μ) i j)
    (hS_hi : ∀ i j, wignerVarianceMatrix (Measure.pi μ) i j ≤ c₂ / N)
    (hS_row : ∀ i, |∑ j : Fin N, wignerVarianceMatrix (Measure.pi μ) i j - 1| ≤ c₃ / N)
    (hN_large : 2 * (c₃ + 2 * c₁) ≤ c₁ * N) (hc₃N : c₃ ≤ N)
    {z : ℂ} (hz : 0 < z.im)
    (hdenom : cD ≤ ‖semicircleStabilityDenom 0 1 z‖)
    (hz_le_sqrt : ‖z‖ + 1 ≤ Real.sqrt ((N : ℝ) * z.im))
    (habsorb : bootstrapK0 c₁ cD *
      (2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) + c₃ / N) ≤ 1 / 4)
    {x : BUpIdx N → ℂ} (hld : x ∈ localLawLDEvent z ε₁ (wignerVarianceMatrix (Measure.pi μ)))
    (hdiag : ∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        min (c₁ / 24) (min (cD / 4) ((8 * (‖z‖ + 1))⁻¹)))
    (hoff : ∀ i j : Fin N, i ≠ j →
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤ (8 * (‖z‖ + 1))⁻¹) :
    (∀ i : Fin N,
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖(hermMatrixOfUpper x - z • 1)⁻¹ i j‖ ≤
        bootstrapCo c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z / (‖z‖ + 1) ^ 2) := by
  set ν := Measure.pi μ
  set S := wignerVarianceMatrix ν
  set A := hermMatrixOfUpper x
  have hA : A.IsHermitian := isHermitian_hermMatrixOfUpper x
  set G := (A - z • 1)⁻¹
  set m := resolventTransform (semicircleReal 0 1) z
  have hzp1_pos : 0 < ‖z‖ + 1 := by positivity
  have hc₂_nn : 0 ≤ c₂ := hc₁.le.trans hc₂
  let u : Fin N → ℂ := fun i ↦ G i i - m
  set Λd : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N ↦ ‖u i‖)
  have hu_le (i : Fin N) : ‖u i‖ ≤ Λd :=
    Finset.le_sup' (fun j : Fin N ↦ ‖u j‖) (Finset.mem_univ i)
  have hΛd_nn : 0 ≤ Λd := (norm_nonneg (u ⟨0, hN⟩)).trans (hu_le _)
  have hΛd_c1 : Λd ≤ c₁ / 24 :=
    Finset.sup'_le _ _ fun i _ ↦ (hdiag i).trans (min_le_left _ _)
  have hΛd_cD : Λd ≤ cD / 4 :=
    Finset.sup'_le _ _ fun i _ ↦ (hdiag i).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΛd_z : Λd ≤ (8 * (‖z‖ + 1))⁻¹ :=
    Finset.sup'_le _ _ fun i _ ↦ (hdiag i).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hGii_lo (i : Fin N) : (2 * (‖z‖ + 1))⁻¹ ≤ ‖G i i‖ := by
    have hm_lo := inv_norm_add_one_le_norm_resolventTransform_semicircleReal_zero_one hz
    have hrev := norm_sub_norm_le m (m - G i i)
    have hsub_eq : m - (m - G i i) = G i i := by ring
    rw [hsub_eq, norm_sub_rev] at hrev
    have h1 : (‖z‖ + 1)⁻¹ - (8 * (‖z‖ + 1))⁻¹ ≤ ‖G i i‖ := by
      have : ‖u i‖ ≤ (8 * (‖z‖ + 1))⁻¹ := (hu_le i).trans hΛd_z
      linarith
    have h2 : (2 * (‖z‖ + 1))⁻¹ ≤ (‖z‖ + 1)⁻¹ - (8 * (‖z‖ + 1))⁻¹ := by
      rw [mul_inv, mul_inv]; linarith [inv_pos.mpr hzp1_pos]
    linarith
  have hGii_hi (i : Fin N) : ‖G i i‖ ≤ 5 / (‖z‖ + 1) := by
    have hm_hi := norm_resolventTransform_semicircleReal_zero_one_le_four_div hz
    have htri : ‖G i i‖ ≤ ‖m‖ + ‖u i‖ := by
      simpa only [u, add_sub_cancel] using norm_add_le m (G i i - m)
    have h8 : (8 * (‖z‖ + 1))⁻¹ ≤ 1 / (‖z‖ + 1) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hzp1_pos]; linarith
    have : ‖u i‖ ≤ (8 * (‖z‖ + 1))⁻¹ := (hu_le i).trans hΛd_z
    linarith [show 4 / (‖z‖ + 1) + 1 / (‖z‖ + 1) = 5 / (‖z‖ + 1) by ring]
  have hGmin_hi (i a : Fin N) (hai : a ≠ i) : ‖bMinRes A {i} z a a‖ ≤ 6 / (‖z‖ + 1) := by
    have hupd := minorRes_update hA ∅ hz (k := i) (i := a) (j := a)
      (Finset.notMem_empty i) (by simp [hai]) (by simp [hai])
    rw [bMinRes_empty, show insert i (∅ : Finset (Fin N)) = {i} from rfl] at hupd
    have heq : bMinRes A {i} z a a = G a a - G a i * G i a / G i i := by linear_combination -hupd
    rw [heq]
    have hfrac : ‖G a i * G i a / G i i‖ ≤ 1 / (‖z‖ + 1) := by
      rw [norm_div, norm_mul]
      calc ‖G a i‖ * ‖G i a‖ / ‖G i i‖
          ≤ ((8 * (‖z‖ + 1))⁻¹ * (8 * (‖z‖ + 1))⁻¹) / (2 * (‖z‖ + 1))⁻¹ :=
            div_le_div₀ (by positivity)
              (mul_le_mul (hoff a i hai) (hoff i a hai.symm) (norm_nonneg _) (by positivity))
              (by positivity) (hGii_lo i)
        _ = (32 * (‖z‖ + 1))⁻¹ := by field_simp [hzp1_pos.ne']; ring
        _ ≤ 1 / (‖z‖ + 1) := by
            rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hzp1_pos]; linarith
    linarith [norm_sub_le (G a a) (G a i * G i a / G i i), hGii_hi a,
      show 5 / (‖z‖ + 1) + 1 / (‖z‖ + 1) = 6 / (‖z‖ + 1) by ring]
  have hminor_im_sum (i : Fin N) :
      ∑ a : Fin N, (bMinRes A {i} z a a).im ≤ (N : ℝ) * (m.im + Λd) + z.im⁻¹ := by
    have hsum_imG : ∑ a : Fin N, (G a a).im ≤ (N : ℝ) * (m.im + Λd) := by
      calc ∑ a : Fin N, (G a a).im
          ≤ ∑ _a : Fin N, (m.im + Λd) := Finset.sum_le_sum fun a _ ↦ by
            have : (G a a).im - m.im ≤ ‖u a‖ := by
              have hsub : (u a).im = (G a a).im - m.im := by simp [u]
              rw [← hsub]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
            linarith [hu_le a]
        _ = (N : ℝ) * (m.im + Λd) := by simp; ring
    have htr := norm_minorRes_trace_sub_insert_le hA ∅ hz (Finset.notMem_empty i)
    rw [show insert i (∅ : Finset (Fin N)) = {i} from rfl] at htr
    have hdiff : (∑ a : Fin N, (bMinRes A {i} z a a).im) - ∑ a : Fin N, (G a a).im ≤ z.im⁻¹ := by
      have him_eq : (∑ a : Fin N, (bMinRes A {i} z a a).im) - ∑ a : Fin N, (G a a).im =
          -((∑ a : Fin N, bMinRes A ∅ z a a) - ∑ a : Fin N, bMinRes A {i} z a a).im := by
        simp [bMinRes_empty, G, Complex.im_sum]
      rw [him_eq]
      exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans htr)
    linarith
  have hZ_bound : ∀ i : Fin N, ‖schurError ν S z x i‖ ≤
      (8 + 7 * c₂ + c₃) * (N : ℝ) ^ ε₁ * localLawPsi N z +
        (N : ℝ) ^ ε₁ * Real.sqrt (Λd / ((N : ℝ) * z.im)) +
        2 * c₂ * ((‖z‖ + 1) / ((N : ℝ) * z.im)) * Λd :=
    bootstrap_schurError_le hN μ hmean hLp hc₂_nn hc₃ hε₁_nn hΛd_nn hS_hi hS_row hz hz_le_sqrt
      hld hu_le hGii_lo hGii_hi hGmin_hi hminor_im_sum
  have hΛd_bound : Λd ≤ bootstrapCd c₁ c₂ c₃ cD * (N : ℝ) ^ (2 * ε₁) * localLawPsi N z :=
    bootstrap_diag_bound hN hc₁ hc₂_nn hc₃ hcD hε₁_nn hΛd_nn S
      (wignerVarianceMatrix_symm ν) (wignerVarianceMatrix_nonneg ν) hS_lo hS_row hN_large hc₃N
      hz hdenom habsorb u (fun i ↦ schurError ν S z x i)
      (fun i ↦ schur_vectorSemicircle_eq μ hz hmean hLp x i)
      hΛd_c1 hΛd_cD hu_le (fun _ hM ↦ Finset.sup'_le _ _ fun i _ ↦ hM i) hZ_bound
  exact ⟨fun i ↦ (hu_le i).trans hΛd_bound,
    fun _ _ hij ↦ bootstrap_offDiag_bound hN hc₁ hc₂_nn hc₃ hcD hε₁_nn hΛd_nn S hz hld
      hGii_hi hGmin_hi hminor_im_sum hΛd_bound hij⟩

end DeterministicBootstrap

end ProbabilityTheory

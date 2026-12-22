module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeLargeDeviation
public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolventAlgebra

/-!
# Row Conditioning and Unconditional Ratio LDI Tail Bounds

This module supplies concrete row conditioning (`replaceRow`, `condExpRow`) and unconditional
ratio large-deviation tail bounds for standard real Wigner ensembles:

1. **Concrete row conditioning** (`rowIncident`, `replaceRow`, `condExpRow`): pointwise conditional
   expectation given all upper-triangular entries outside row/column `i`, with Fubini,
   orthogonality against row-`i`-independent functionals, and exact invariance of minor resolvents
   `jMinRes (symmMatrixOfUpper N x) T z` for `i ∈ T`.
2. **Unconditional ratio LDI tail bounds** (`measureReal_diag_abs_gt_le`,
   `measureReal_rowLinear_ratio_gt_le`, `measureReal_rowSchur_ratio_gt_le`): proved via Tonelli
   and Markov on `ℝ≥0∞` without conditioning on good events, yielding the single-point union bound
   `measureReal_not_isLdiGood_le` for `IsLdiGood N x z K t`.

## Main declarations

* `ProbabilityTheory.replaceRow`, `ProbabilityTheory.condExpRow`,
  `ProbabilityTheory.minorRes_symmMatrixOfUpper_replaceRow`,
  `ProbabilityTheory.integral_condExpRow`,
  `ProbabilityTheory.integral_sub_condExpRow_mul_indep_eq_zero`: concrete row conditioning.
* `ProbabilityTheory.continuous_minorRes_apply`, `ProbabilityTheory.rowLinearSum`,
  `ProbabilityTheory.schurQuadFluct`, `ProbabilityTheory.jeRowFluct`,
  `ProbabilityTheory.measureReal_diag_abs_gt_le`,
  `ProbabilityTheory.measureReal_rowLinear_ratio_gt_le`,
  `ProbabilityTheory.measureReal_rowSchur_ratio_gt_le`: unconditional ratio LDI tail bounds.
* `ProbabilityTheory.IsLdiGood`, `ProbabilityTheory.ldiUnionConst`,
  `ProbabilityTheory.measureReal_not_isLdiGood_le`: single-point LDI good event and union bound.
-/

public section
noncomputable section

open Complex MeasureTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Concrete Row Conditioning -/

section RowConditioning

/-- Predicate characterizing upper-triangular coordinates incident to row/column `i`. -/
abbrev rowIncident {N : ℕ} (i : Fin N) (p : UpperTri N) : Prop := p.val.1 = i ∨ p.val.2 = i

/-- Predicate characterizing off-diagonal upper-triangular entries incident to row/column `i`. -/
abbrev rowOffDiag {N : ℕ} (i : Fin N) (p : UpperTri N) : Prop :=
  rowIncident i p ∧ p ≠ upperTriIdx i i

/-- Replace all upper-triangular entries incident to row/column `i` by `y`. -/
def replaceRow {N : ℕ} (i : Fin N) (x : UpperTri N → ℝ)
    (y : {p : UpperTri N // rowIncident i p} → ℝ) : UpperTri N → ℝ :=
  fun p ↦ if h : rowIncident i p then y ⟨p, h⟩ else x p

/-- Definitional expansion of `replaceRow`. -/
theorem replaceRow_def {N : ℕ} (i : Fin N) (x : UpperTri N → ℝ)
    (y : {p : UpperTri N // rowIncident i p} → ℝ) (p : UpperTri N) :
    replaceRow i x y p = if h : rowIncident i p then y ⟨p, h⟩ else x p := by rfl

/-- Replacing row `i` with its existing entries leaves `x` unchanged. -/
@[simp]
theorem replaceRow_self {N : ℕ} (i : Fin N) (x : UpperTri N → ℝ) :
    replaceRow i x (fun p ↦ x p.val) = x := by
  funext p
  rw [replaceRow_def]
  split_ifs <;> rfl

/-- Replacing row `i` twice keeps only the second replacement. -/
@[simp]
theorem replaceRow_replaceRow {N : ℕ} (i : Fin N) (x : UpperTri N → ℝ)
    (y₁ y₂ : {p : UpperTri N // rowIncident i p} → ℝ) :
    replaceRow i (replaceRow i x y₁) y₂ = replaceRow i x y₂ := by
  funext p
  rw [replaceRow_def, replaceRow_def, replaceRow_def]
  split_ifs <;> rfl

/-- On coordinates incident to `i`, `replaceRow i x y` returns `y`. -/
theorem replaceRow_apply_of_mem {N : ℕ} (i : Fin N) (x : UpperTri N → ℝ)
    (y : {p : UpperTri N // rowIncident i p} → ℝ) {p : UpperTri N} (hp : rowIncident i p) :
    replaceRow i x y p = y ⟨p, hp⟩ := by
  rw [replaceRow_def, dite_eq_left hp]

/-- On coordinates not incident to `i`, `replaceRow i x y` returns `x`. -/
theorem replaceRow_apply_of_notMem {N : ℕ} (i : Fin N) (x : UpperTri N → ℝ)
    (y : {p : UpperTri N // rowIncident i p} → ℝ) {p : UpperTri N} (hp : ¬ rowIncident i p) :
    replaceRow i x y p = x p := by
  rw [replaceRow_def, dite_eq_right hp]

/-- `replaceRow i` is jointly continuous in `(x, y)`. -/
theorem continuous_replaceRow {N : ℕ} (i : Fin N) :
    Continuous (fun xy : (UpperTri N → ℝ) × ({p : UpperTri N // rowIncident i p} → ℝ) ↦
      replaceRow i xy.1 xy.2) := by
  refine continuous_pi fun p ↦ ?_
  by_cases hp : rowIncident i p
  · simp only [replaceRow_apply_of_mem i _ _ hp]
    exact (continuous_apply (⟨p, hp⟩ : {q : UpperTri N // rowIncident i q})).comp continuous_snd
  · simp only [replaceRow_apply_of_notMem i _ _ hp]
    exact (continuous_apply p).comp continuous_fst

/-- `replaceRow i` is jointly measurable in `(x, y)`. -/
theorem measurable_replaceRow {N : ℕ} (i : Fin N) :
    Measurable (fun xy : (UpperTri N → ℝ) × ({p : UpperTri N // rowIncident i p} → ℝ) ↦
      replaceRow i xy.1 xy.2) :=
  (continuous_replaceRow i).measurable

/-- Any minor resolvent `jMinRes (symmMatrixOfUpper N x) T z` with `i ∈ T` is independent of all
coordinates incident to row/column `i`. -/
theorem minorRes_symmMatrixOfUpper_replaceRow {N : ℕ} {T : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ T) (x : UpperTri N → ℝ) (y : {p : UpperTri N // rowIncident i p} → ℝ) (z : ℂ) :
    Matrix.jMinRes (symmMatrixOfUpper N (replaceRow i x y)) T z =
      Matrix.jMinRes (symmMatrixOfUpper N x) T z := by
  ext a b
  by_cases ha : a ∈ T
  · rw [Matrix.minorRes_apply_of_mem_left _ ha, Matrix.minorRes_apply_of_mem_left _ ha]
  · by_cases hb : b ∈ T
    · rw [Matrix.minorRes_apply_of_mem_right _ _ hb, Matrix.minorRes_apply_of_mem_right _ _ hb]
    · rw [Matrix.minorRes_apply_of_notMem _ ha hb, Matrix.minorRes_apply_of_notMem _ ha hb]
      have hsub : (symmMatrixOfUpper N (replaceRow i x y)).submatrix
          ((↑) : {c : Fin N // c ∉ T} → Fin N) ((↑) : {c : Fin N // c ∉ T} → Fin N) =
          (symmMatrixOfUpper N x).submatrix
            ((↑) : {c : Fin N // c ∉ T} → Fin N) ((↑) : {c : Fin N // c ∉ T} → Fin N) := by
        ext c d
        simp only [Matrix.submatrix_apply, symmMatrixOfUpper_def]
        congr 1
        refine replaceRow_apply_of_notMem i x y ?_
        intro hinc
        have hc : c.val ≠ i := fun h ↦ c.property (h ▸ hi)
        have hd : d.val ≠ i := fun h ↦ d.property (h ▸ hi)
        rw [upperTriIdx_def] at hinc
        split_ifs at hinc
        · rcases hinc with h1 | h2
          · exact hc h1
          · exact hd h2
        · rcases hinc with h1 | h2
          · exact hd h1
          · exact hc h2
      rw [hsub]

/-- Pointwise conditional expectation of `f` given all coordinates outside row/column `i`, under
the product measure `Measure.pi ν`. -/
def condExpRow {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) : ℂ :=
  ∫ y : {p : UpperTri N // rowIncident i p} → ℝ,
    f (replaceRow i x y) ∂(Measure.pi fun p : {p : UpperTri N // rowIncident i p} ↦ ν p.val)

/-- Definitional expansion of `condExpRow`. -/
theorem condExpRow_def {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) :
    condExpRow ν i f x =
      ∫ y : {p : UpperTri N // rowIncident i p} → ℝ,
        f (replaceRow i x y)
        ∂(Measure.pi fun p : {p : UpperTri N // rowIncident i p} ↦ ν p.val) := by
  rfl

/-- `condExpRow ν i f` is itself independent of row `i`. -/
theorem condExpRow_replaceRow {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ)
    (y : {p : UpperTri N // rowIncident i p} → ℝ) :
    condExpRow ν i f (replaceRow i x y) = condExpRow ν i f x := by
  simp only [condExpRow_def, replaceRow_replaceRow]

/-- If `f` is independent of row `i`, then `condExpRow ν i f x = f x`. -/
theorem condExpRow_eq_of_indep {N : ℕ} {ν : UpperTri N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) {f : (UpperTri N → ℝ) → ℂ} {x : UpperTri N → ℝ}
    (hf : ∀ y, f (replaceRow i x y) = f x) :
    condExpRow ν i f x = f x := by
  rw [condExpRow_def]
  simp [hf, probReal_univ]

/-- Factoring a row-`i`-independent multiplier out of `condExpRow ν i`. -/
theorem condExpRow_mul_indep {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f g : (UpperTri N → ℝ) → ℂ) {x : UpperTri N → ℝ}
    (hg : ∀ y, g (replaceRow i x y) = g x) :
    condExpRow ν i (fun u ↦ f u * g u) x = condExpRow ν i f x * g x := by
  rw [condExpRow_def, condExpRow_def]
  simp_rw [hg]
  exact integral_mul_const _ _

/-- `condExpRow ν i` is idempotent. -/
theorem condExpRow_idemp {N : ℕ} {ν : UpperTri N → Measure ℝ} [∀ p, IsProbabilityMeasure (ν p)]
    (i : Fin N) (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) :
    condExpRow ν i (condExpRow ν i f) x = condExpRow ν i f x :=
  condExpRow_eq_of_indep i fun y ↦ condExpRow_replaceRow ν i f x y

/-- `condExpRow ν i` commutes with complex conjugation. -/
theorem condExpRow_conj {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) :
    condExpRow ν i (fun u ↦ conj (f u)) x = conj (condExpRow ν i f x) := by
  rw [condExpRow_def, condExpRow_def]
  exact integral_conj

/-- Jensen bound `‖condExpRow ν i f x‖ ≤ ∫ y, ‖f (replaceRow i x y)‖`. -/
theorem norm_condExpRow_le {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) :
    ‖condExpRow ν i f x‖ ≤
      ∫ y : {p : UpperTri N // rowIncident i p} → ℝ,
        ‖f (replaceRow i x y)‖
        ∂(Measure.pi fun p : {p : UpperTri N // rowIncident i p} ↦ ν p.val) :=
  norm_integral_le_integral_norm _

/-- Product-space split equivalence for `rowIncident i`. -/
private lemma measurePreserving_rowIncident_split {N : ℕ} (ν : UpperTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) :
    let νRow : {p : UpperTri N // rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
    let νRest : {p : UpperTri N // ¬ rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowIncident i))
      (Measure.pi ν) ((Measure.pi νRow).prod (Measure.pi νRest)) := by
  intro νRow νRest
  have hmp0 := measurePreserving_piEquivPiSubtypeProd ν (rowIncident i)
  have hmeas_eq : ((@Measure.pi _ _ (Subtype.fintype (rowIncident i)) _ fun p ↦ ν p.val).prod
        (Measure.pi fun p ↦ ν p.val)) = (Measure.pi νRow).prod (Measure.pi νRest) := by
    congr!
  exact hmeas_eq ▸ hmp0

/-- Helper showing `replaceRow i` agrees with reassembling `(y, xRest)`. -/
private lemma replaceRow_eq_piEquiv_symm {N : ℕ} (i : Fin N) (x : UpperTri N → ℝ)
    (y : {p : UpperTri N // rowIncident i p} → ℝ) :
    replaceRow i x y =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowIncident i)).symm
        (y, fun p : {p : UpperTri N // ¬ rowIncident i p} ↦ x p.val) := by
  funext p
  rw [replaceRow_def]
  simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

/-- Tower law (Fubini): integrating `condExpRow ν i f` under `Measure.pi ν` equals the integral of
`f`. -/
theorem integral_condExpRow {N : ℕ} {ν : UpperTri N → Measure ℝ} [∀ p, IsProbabilityMeasure (ν p)]
    (i : Fin N) {f : (UpperTri N → ℝ) → ℂ} (hf : Integrable f (Measure.pi ν)) :
    ∫ x, condExpRow ν i f x ∂(Measure.pi ν) = ∫ x, f x ∂(Measure.pi ν) := by
  let νRow : {p : UpperTri N // rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  let νRest : {p : UpperTri N // ¬ rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowIncident i)
  have hmp := measurePreserving_rowIncident_split ν i
  have hfe_int : Integrable (fun z ↦ f (e.symm z)) ((Measure.pi νRow).prod (Measure.pi νRest)) := by
    have hcomp : Integrable ((fun z ↦ f (e.symm z)) ∘ e) (Measure.pi ν) := by
      simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hf
    exact (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp
  let G : ({p : UpperTri N // rowIncident i p} → ℝ) ×
      ({p : UpperTri N // ¬ rowIncident i p} → ℝ) → ℂ :=
    fun z ↦ ∫ y, f (e.symm (y, z.2)) ∂(Measure.pi νRow)
  have hG_eq : ∀ x, condExpRow ν i f x = G (e x) := fun x ↦ by
    rw [condExpRow_def]
    dsimp only [G, e, MeasurableEquiv.piEquivPiSubtypeProd_apply]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [replaceRow_eq_piEquiv_symm]
    rfl
  calc ∫ x, condExpRow ν i f x ∂(Measure.pi ν)
      = ∫ x, G (e x) ∂(Measure.pi ν) := by simp_rw [hG_eq]
    _ = ∫ z, G z ∂((Measure.pi νRow).prod (Measure.pi νRest)) := hmp.integral_comp' (g := G)
    _ = ∫ z₂, (∫ _ : {p : UpperTri N // rowIncident i p} → ℝ,
          (∫ y, f (e.symm (y, z₂)) ∂(Measure.pi νRow)) ∂(Measure.pi νRow)) ∂(Measure.pi νRest) := by
        have hG_int : Integrable G ((Measure.pi νRow).prod (Measure.pi νRest)) := by
          have hint2 : Integrable (fun z₂ ↦ ∫ y, f (e.symm (y, z₂)) ∂(Measure.pi νRow))
              (Measure.pi νRest) := hfe_int.integral_prod_right
          exact hint2.comp_snd (μ := Measure.pi νRow)
        exact integral_prod_symm G hG_int
    _ = ∫ z₂, (∫ y, f (e.symm (y, z₂)) ∂(Measure.pi νRow)) ∂(Measure.pi νRest) := by
        simp [probReal_univ]
    _ = ∫ z, f (e.symm z) ∂((Measure.pi νRow).prod (Measure.pi νRest)) :=
        (integral_prod_symm (fun z ↦ f (e.symm z)) hfe_int).symm
    _ = ∫ x, f (e.symm (e x)) ∂(Measure.pi ν) :=
        (hmp.integral_comp' (g := fun z ↦ f (e.symm z))).symm
    _ = ∫ x, f x ∂(Measure.pi ν) := by simp

/-- **Row-conditioning orthogonality**: for any row-`i`-independent functional `g`,
`∫ (f - condExpRow ν i f) * g = 0`. -/
theorem integral_sub_condExpRow_mul_indep_eq_zero {N : ℕ} {ν : UpperTri N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) {f g : (UpperTri N → ℝ) → ℂ}
    (hg : ∀ x y, g (replaceRow i x y) = g x)
    (hfg : Integrable (fun x ↦ f x * g x) (Measure.pi ν))
    (hcg : Integrable (fun x ↦ condExpRow ν i f x * g x) (Measure.pi ν)) :
    ∫ x, (f x - condExpRow ν i f x) * g x ∂(Measure.pi ν) = 0 := by
  have hsub : (fun x ↦ (f x - condExpRow ν i f x) * g x) =
      (fun x ↦ f x * g x - condExpRow ν i f x * g x) := by
    funext x; ring
  rw [hsub, integral_sub hfg hcg]
  have heq : ∫ x, condExpRow ν i f x * g x ∂(Measure.pi ν) =
      ∫ x, f x * g x ∂(Measure.pi ν) := by
    have hmul : (fun x ↦ condExpRow ν i f x * g x) =
        condExpRow ν i (fun u ↦ f u * g u) := by
      funext x; exact (condExpRow_mul_indep ν i f g (hg x)).symm
    rw [hmul, integral_condExpRow i hfg]
  rw [heq, sub_self]

/-- Measurability of `condExpRow ν i f` for strongly measurable `f`. -/
theorem stronglyMeasurable_condExpRow {N : ℕ} {ν : UpperTri N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) {f : (UpperTri N → ℝ) → ℂ}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable (condExpRow ν i f) := by
  have hcomp : StronglyMeasurable
      (fun xy : (UpperTri N → ℝ) × ({p : UpperTri N // rowIncident i p} → ℝ) ↦
        f (replaceRow i xy.1 xy.2)) :=
    hf.comp_measurable (measurable_replaceRow i)
  exact hcomp.integral_prod_right

end RowConditioning

/-! ### Section 2: Continuity and Unconditional Ratio LDI Tail Bounds -/

section UnconditionalRatioLDI

/-- Continuity of `x ↦ jMinRes (symmMatrixOfUpper N x) T z a b` for `z.im ≠ 0`. -/
theorem continuous_minorRes_apply {N : ℕ} (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0)
    (a b : Fin N) :
    Continuous (fun x : UpperTri N → ℝ ↦
      Matrix.jMinRes (symmMatrixOfUpper N x) T z a b) := by
  by_cases ha : a ∉ T
  · by_cases hb : b ∉ T
    · simp_rw [Matrix.minorRes_apply_of_notMem _ ha hb]
      let M : (UpperTri N → ℝ) → Matrix {c : Fin N // c ∉ T} {c : Fin N // c ∉ T} ℂ :=
        fun x ↦ (symmMatrixOfUpper N x).submatrix
          ((↑) : {c : Fin N // c ∉ T} → Fin N) ((↑) : {c : Fin N // c ∉ T} → Fin N) - z • 1
      have hM_cont : Continuous M := by
        refine continuous_pi fun c ↦ continuous_pi fun d ↦ ?_
        have h1 : Continuous (fun x : UpperTri N → ℝ ↦ symmMatrixOfUpper N x c.val d.val) :=
          ((continuous_apply d.val).comp
            ((continuous_apply c.val).comp (continuous_symmMatrixOfUpper N)))
        exact h1.sub continuous_const
      have hdet_ne : ∀ x : UpperTri N → ℝ, (M x).det ≠ 0 := fun x ↦ by
        have hH : ((symmMatrixOfUpper N x).submatrix
            ((↑) : {c : Fin N // c ∉ T} → Fin N)
            ((↑) : {c : Fin N // c ∉ T} → Fin N)).IsHermitian :=
          (isHermitian_symmMatrixOfUpper N x).submatrix _
        exact ((Matrix.isUnit_iff_isUnit_det (M x)).mp
          (hH.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))).ne_zero
      have hdet_cont : Continuous (fun x ↦ (M x).det) := hM_cont.matrix_det
      have hadj_cont : Continuous (fun x ↦ (M x).adjugate ⟨a, ha⟩ ⟨b, hb⟩) :=
        hM_cont.matrix_adjugate.matrix_elem ⟨a, ha⟩ ⟨b, hb⟩
      have hinv_eq : ∀ x : UpperTri N → ℝ,
          (M x)⁻¹ ⟨a, ha⟩ ⟨b, hb⟩ = ((M x).det)⁻¹ * (M x).adjugate ⟨a, ha⟩ ⟨b, hb⟩ := fun x ↦ by
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      exact (show (fun x ↦ (M x)⁻¹ ⟨a, ha⟩ ⟨b, hb⟩) =
          (fun x ↦ ((M x).det)⁻¹ * (M x).adjugate ⟨a, ha⟩ ⟨b, hb⟩) from funext hinv_eq) ▸
        (hdet_cont.inv₀ hdet_ne).mul hadj_cont
    · push Not at hb
      simp_rw [Matrix.minorRes_apply_of_mem_right _ _ hb]
      exact continuous_const
  · push Not at ha
    simp_rw [Matrix.minorRes_apply_of_mem_left _ ha]
    exact continuous_const

/-- Row-`i` off-diagonal linear resolvent sum
`∑ a, H_{ia} * G^{(iT)}_{ak}` for `i ∉ T`, `k ∉ insert i T`. -/
def rowLinearSum (N : ℕ) (x : UpperTri N → ℝ) (T : Finset (Fin N)) (z : ℂ) (i k : Fin N) : ℂ :=
  ∑ a : Fin N,
    symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a k

/-- Definitional expansion of `rowLinearSum`. -/
theorem rowLinearSum_def (N : ℕ) (x : UpperTri N → ℝ) (T : Finset (Fin N)) (z : ℂ) (i k : Fin N) :
    rowLinearSum N x T z i k =
      ∑ a : Fin N,
        symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a k := by
  rfl

/-- Off-diagonal resolvent entry factored via `rowLinearSum`. -/
theorem minorRes_offDiag_eq_rowLinearSum {N : ℕ} (x : UpperTri N → ℝ) {T : Finset (Fin N)}
    {z : ℂ} (hz : z.im ≠ 0) {i k : Fin N} (hi : i ∉ T) (hk : k ∉ insert i T) :
    Matrix.jMinRes (symmMatrixOfUpper N x) T z i k =
      -Matrix.jMinRes (symmMatrixOfUpper N x) T z i i * rowLinearSum N x T z i k := by
  rw [rowLinearSum_def]
  exact (isHermitian_symmMatrixOfUpper N x).minorRes_offDiag_eq hz hi hk

/-- Centered Schur quadratic fluctuation
`W^{(T)}_i = ∑_{a,b} H_{ia} G^{(iT)}_{ab} H_{bi} - N⁻¹ ∑_a G^{(iT)}_{aa}`. -/
def schurQuadFluct (N : ℕ) (x : UpperTri N → ℝ) (T : Finset (Fin N)) (z : ℂ) (i : Fin N) : ℂ :=
  (∑ a : Fin N, ∑ b : Fin N,
      symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a b *
        symmMatrixOfUpper N x b i) -
    ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a

/-- Definitional expansion of `schurQuadFluct`. -/
theorem schurQuadFluct_def (N : ℕ) (x : UpperTri N → ℝ) (T : Finset (Fin N)) (z : ℂ) (i : Fin N) :
    schurQuadFluct N x T z i =
      (∑ a : Fin N, ∑ b : Fin N,
          symmMatrixOfUpper N x i a * Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a b *
            symmMatrixOfUpper N x b i) -
        ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a := by
  rfl

/-- Centered row-`i` Schur fluctuation `Z_i = H_{ii} - W^{(∅)}_i`. -/
def jeRowFluct (N : ℕ) (x : UpperTri N → ℝ) (z : ℂ) (i : Fin N) : ℂ :=
  symmMatrixOfUpper N x i i - schurQuadFluct N x ∅ z i

/-- Definitional expansion of `jeRowFluct`. -/
theorem jeRowFluct_def (N : ℕ) (x : UpperTri N → ℝ) (z : ℂ) (i : Fin N) :
    jeRowFluct N x z i = symmMatrixOfUpper N x i i - schurQuadFluct N x ∅ z i := by rfl

/-- Exact relation between `Matrix.schurFluctuation 1 z i` and `jeRowFluct N x z i`. -/
theorem schurFluctuation_eq_rowFluct {N : ℕ} (x : UpperTri N → ℝ) {z : ℂ} (hz : z.im ≠ 0)
    (i : Fin N) :
    (symmMatrixOfUpper N x).schurFluctuation 1 z i =
      jeRowFluct N x z i +
        (((N : ℂ)⁻¹) * ((symmMatrixOfUpper N x - z • 1)⁻¹).trace -
          ((N : ℂ)⁻¹) * ∑ a : Fin N, Matrix.jMinRes (symmMatrixOfUpper N x) {i} z a a) := by
  have h := (isHermitian_symmMatrixOfUpper N x).schurFluctuation_eq_minorRes hz i
  have hcard : (Fintype.card (Fin N) : ℂ) = (N : ℂ) := by simp
  have hins : insert i (∅ : Finset (Fin N)) = {i} := rfl
  rw [hcard] at h
  rw [jeRowFluct_def, schurQuadFluct_def, hins]
  exact h

/-- Bijection between `{k : Fin N // k ≠ i}` and `{p : UpperTri N // rowOffDiag i p}`. -/
private def rowOffDiagEquiv {N : ℕ} (i : Fin N) :
    {k : Fin N // k ≠ i} ≃ {p : UpperTri N // rowOffDiag i p} where
  toFun k := ⟨upperTriIdx i k.val, by
    refine ⟨?_, ?_⟩
    · dsimp only [rowIncident]; rw [upperTriIdx_def]; split_ifs <;> simp
    · intro h
      have h1 := congrArg (fun q : UpperTri N ↦ q.val) h
      rw [upperTriIdx_def, upperTriIdx_def] at h1
      rw [dite_eq_left (le_refl i)] at h1
      by_cases hle : i ≤ k.val
      · rw [dite_eq_left hle] at h1
        exact k.property (Prod.mk.inj h1).2
      · rw [dite_eq_right hle] at h1
        exact k.property (Prod.mk.inj h1).1⟩
  invFun p :=
    if h : p.val.val.1 = i then
      ⟨p.val.val.2, fun h2 ↦ p.property.2 (Subtype.ext (by
        rw [upperTriIdx_def, dite_eq_left (le_refl i)]
        exact Prod.ext h h2))⟩
    else
      ⟨p.val.val.1, h⟩
  left_inv k := by
    apply Subtype.ext
    dsimp only
    by_cases hle : i ≤ k.val
    · have h1 : (upperTriIdx i k.val).val = (i, k.val) := by
        rw [upperTriIdx_def, dite_eq_left hle]
      simp [h1]
    · have h1 : (upperTriIdx i k.val).val = (k.val, i) := by
        rw [upperTriIdx_def, dite_eq_right hle]
      simp [h1, k.property]
  right_inv p := by
    apply Subtype.ext
    dsimp only
    by_cases h1 : p.val.val.1 = i
    · rw [dite_eq_left h1]
      have hself := upperTriIdx_self p.val
      rw [h1] at hself
      exact hself
    · rw [dite_eq_right h1]
      have h2 : p.val.val.2 = i := p.property.1.resolve_left h1
      have hself := upperTriIdx_self p.val
      rw [h2] at hself
      rw [upperTriIdx_comm]
      exact hself

/-- Reassembling an upper-triangular configuration from off-diagonal row `i` entries `yRow` and
the complementary coordinates `yRest`. -/
private def reassembleRowOffDiag {N : ℕ} (i : Fin N)
    (yRow : {k : Fin N // k ≠ i} → ℝ) (yRest : {p : UpperTri N // ¬ rowOffDiag i p} → ℝ) :
    UpperTri N → ℝ :=
  fun p ↦ if h : rowOffDiag i p then yRow ((rowOffDiagEquiv i).symm ⟨p, h⟩) else yRest ⟨p, h⟩

/-- Product-measure equivalence splitting out the off-diagonal entries of row `i`. -/
private lemma measurePreserving_rowOffDiag_split {N : ℕ} (ν : UpperTri N → Measure ℝ)
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) :
    MeasurePreserving
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowOffDiag i)).trans
        ((MeasurableEquiv.piCongrLeft (fun _ : {p : UpperTri N // rowOffDiag i p} ↦ ℝ)
          (rowOffDiagEquiv i)).symm.prodCongr (MeasurableEquiv.refl _)))
      (Measure.pi ν)
      ((Measure.pi fun k : {k : Fin N // k ≠ i} ↦ ν (upperTriIdx i k.val)).prod
        (Measure.pi fun p : {p : UpperTri N // ¬ rowOffDiag i p} ↦ ν p.val)) := by
  let νRow : {k : Fin N // k ≠ i} → Measure ℝ := fun k ↦ ν (upperTriIdx i k.val)
  let νRest : {p : UpperTri N // ¬ rowOffDiag i p} → Measure ℝ := fun p ↦ ν p.val
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowOffDiag i)
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : {p : UpperTri N // rowOffDiag i p} ↦ ℝ)
    (rowOffDiagEquiv i)
  have hmp1_0 := measurePreserving_piEquivPiSubtypeProd ν (rowOffDiag i)
  let νSub : {p : UpperTri N // rowOffDiag i p} → Measure ℝ := fun p ↦ ν p.val
  have hmeas_eq1 : ((@Measure.pi _ _ (Subtype.fintype (rowOffDiag i)) _ fun p ↦ ν p.val).prod
        (Measure.pi fun p ↦ ν p.val)) = (Measure.pi νSub).prod (Measure.pi νRest) := by
    congr!
  have hmp1 : MeasurePreserving e₁ (Measure.pi ν) ((Measure.pi νSub).prod (Measure.pi νRest)) :=
    hmeas_eq1 ▸ hmp1_0
  have hmp2_fwd := measurePreserving_piCongrLeft
    (fun p : {p : UpperTri N // rowOffDiag i p} ↦ ν p.val)
    (rowOffDiagEquiv i)
  have hcomp_eq : (fun k : {k : Fin N // k ≠ i} ↦ ν (rowOffDiagEquiv i k).val) = νRow := rfl
  have hmp2 : MeasurePreserving e₂.symm (Measure.pi νSub) (Measure.pi νRow) := by
    have hsymm := hmp2_fwd.symm
    exact hcomp_eq ▸ hsymm
  exact (hmp2.prod (MeasurePreserving.id _)).comp hmp1

private lemma rowOffDiag_split_symm_eq {N : ℕ} (i : Fin N)
    (yRow : {k : Fin N // k ≠ i} → ℝ) (yRest : {p : UpperTri N // ¬ rowOffDiag i p} → ℝ) :
    ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowOffDiag i)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : {p : UpperTri N // rowOffDiag i p} ↦ ℝ)
        (rowOffDiagEquiv i)).symm.prodCongr (MeasurableEquiv.refl _))).symm (yRow, yRest) =
      reassembleRowOffDiag i yRow yRest := by
  funext p
  by_cases h : rowOffDiag i p <;>
    simp [reassembleRowOffDiag, h, MeasurableEquiv.piEquivPiSubtypeProd,
      MeasurableEquiv.piCongrLeft, MeasurableEquiv.prodCongr, Equiv.piCongrLeft]

private lemma reassembleRowOffDiag_apply_offDiag {N : ℕ} (i : Fin N)
    (yRow : {k : Fin N // k ≠ i} → ℝ) (yRest : {p : UpperTri N // ¬ rowOffDiag i p} → ℝ)
    (k : {k : Fin N // k ≠ i}) :
    reassembleRowOffDiag i yRow yRest (upperTriIdx i k.val) = yRow k := by
  dsimp only [reassembleRowOffDiag]
  have hmem : rowOffDiag i (upperTriIdx i k.val) := (rowOffDiagEquiv i k).property
  rw [dite_eq_left hmem]
  have hpair : (⟨upperTriIdx i k.val, hmem⟩ : {p : UpperTri N // rowOffDiag i p}) =
      rowOffDiagEquiv i k := rfl
  rw [hpair, Equiv.symm_apply_apply]

private lemma minorRes_reassembleRowOffDiag_eq {N : ℕ} {T : Finset (Fin N)} {i : Fin N}
    (hi : i ∈ T) (yRow₁ yRow₂ : {k : Fin N // k ≠ i} → ℝ)
    (yRest : {p : UpperTri N // ¬ rowOffDiag i p} → ℝ) (z : ℂ) :
    Matrix.jMinRes (symmMatrixOfUpper N (reassembleRowOffDiag i yRow₁ yRest)) T z =
      Matrix.jMinRes (symmMatrixOfUpper N (reassembleRowOffDiag i yRow₂ yRest)) T z := by
  ext a b
  by_cases ha : a ∈ T
  · rw [Matrix.minorRes_apply_of_mem_left _ ha, Matrix.minorRes_apply_of_mem_left _ ha]
  · by_cases hb : b ∈ T
    · rw [Matrix.minorRes_apply_of_mem_right _ _ hb, Matrix.minorRes_apply_of_mem_right _ _ hb]
    · rw [Matrix.minorRes_apply_of_notMem _ ha hb, Matrix.minorRes_apply_of_notMem _ ha hb]
      have hsub : (symmMatrixOfUpper N (reassembleRowOffDiag i yRow₁ yRest)).submatrix
          ((↑) : {c : Fin N // c ∉ T} → Fin N) ((↑) : {c : Fin N // c ∉ T} → Fin N) =
          (symmMatrixOfUpper N (reassembleRowOffDiag i yRow₂ yRest)).submatrix
            ((↑) : {c : Fin N // c ∉ T} → Fin N) ((↑) : {c : Fin N // c ∉ T} → Fin N) := by
        ext c d
        simp only [Matrix.submatrix_apply, symmMatrixOfUpper_def]
        congr 1
        have hnot : ¬ rowOffDiag i (upperTriIdx c.val d.val) := by
          intro h
          have hc : c.val ≠ i := fun hc' ↦ c.property (hc' ▸ hi)
          have hd : d.val ≠ i := fun hd' ↦ d.property (hd' ▸ hi)
          have hinc := h.1
          rw [upperTriIdx_def] at hinc
          split_ifs at hinc
          · rcases hinc with h1 | h2
            · exact hc h1
            · exact hd h2
          · rcases hinc with h1 | h2
            · exact hd h1
            · exact hc h2
        dsimp only [reassembleRowOffDiag]
        rw [dite_eq_right hnot, dite_eq_right hnot]
      rw [hsub]

/-- **Diagonal entry tail bound**: for any standard real Wigner family, `q ≥ 1`, `t > 0`,
`P(|H_{ii}| > t / √N) ≤ wignerMomentBound μ q / t^{2q}`. -/
theorem measureReal_diag_abs_gt_le {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) (i : Fin N) {q : ℕ} (hq : 1 ≤ q)
    {t : ℝ} (ht : 0 < t) :
    (Measure.pi ν).real {x : UpperTri N → ℝ | t / Real.sqrt N < |x (upperTriIdx i i)|} ≤
      wignerMomentBound μ q / t ^ (2 * q) := by
  rw [isStandardRealWignerFamily_def] at hW
  rcases hW with ⟨hprob, _, _, _, hmom⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  obtain ⟨hμpos, hmq⟩ := hmom (2 * q) (by omega)
  obtain ⟨hmem, hbd⟩ := hmq (upperTriIdx i i)
  have hmp : MeasurePreserving (Function.eval (upperTriIdx i i)) (Measure.pi ν)
      (ν (upperTriIdx i i)) := measurePreserving_eval ν (upperTriIdx i i)
  let f : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (|Real.sqrt N * s| ^ (2 * q))
  have hf_meas : Measurable f := by
    exact ENNReal.measurable_ofReal.comp
      (((continuous_abs.comp (continuous_const.mul continuous_id)).pow (2 * q)).measurable)
  have hmarkov := mul_meas_ge_le_lintegral (μ := ν (upperTriIdx i i)) hf_meas
    (ENNReal.ofReal (t ^ (2 * q)))
  have hsub : {s : ℝ | t / Real.sqrt N < |s|} ⊆ {s : ℝ | ENNReal.ofReal (t ^ (2 * q)) ≤ f s} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, f] at hs ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : t < |Real.sqrt N * s| := by
      rw [abs_mul, abs_of_pos hsqrt_pos]
      exact (div_lt_iff₀ hsqrt_pos).mp hs |>.trans_eq (mul_comm _ _)
    exact pow_le_pow_left₀ ht.le h1.le (2 * q)
  have hlint_le : ∫⁻ s, f s ∂(ν (upperTriIdx i i)) ≤ ENNReal.ofReal (wignerMomentBound μ q) := by
    have hint_pow : Integrable (fun s : ℝ ↦ |Real.sqrt N * s| ^ (2 * q)) (ν (upperTriIdx i i)) := by
      have hsc : MemLp (fun s : ℝ ↦ Real.sqrt N * s) (2 * q : ℕ) (ν (upperTriIdx i i)) :=
        hmem.const_mul (Real.sqrt N)
      have h1 := hsc.integrable_norm_pow (by positivity)
      simpa [Real.norm_eq_abs] using h1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pow (ae_of_all _ fun s ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal (hbd.trans ?_)
    exact le_wignerMomentBound (fun r hr ↦ (hmom r hr).1) (by omega) (le_refl _)
  have hpre : {x : UpperTri N → ℝ | t / Real.sqrt N < |x (upperTriIdx i i)|} =
      (Function.eval (upperTriIdx i i)) ⁻¹' {s : ℝ | t / Real.sqrt N < |s|} := rfl
  have hmeas_set : MeasurableSet {s : ℝ | t / Real.sqrt N < |s|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  rw [Measure.real, hpre, hmp.measure_preimage hmeas_set.nullMeasurableSet]
  have hle_enn : ENNReal.ofReal (t ^ (2 * q)) *
      (ν (upperTriIdx i i)) {s : ℝ | t / Real.sqrt N < |s|} ≤
      ENNReal.ofReal (wignerMomentBound μ q) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hlint_le)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (le_trans zero_le_one (one_le_wignerMomentBound μ q))] at htoReal
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- **Unconditional ratio Linear LDI tail bound**: for any standard real Wigner family,
`i ∉ T`, `k ∉ insert i T`, `0 < z.im`, `t > 0`, `q : ℕ`,
`P(‖rowLinearSum N x T z i k‖ > t √(Im G^{(iT)}_{kk} / (N Im z))) ≤ C_lin(q, B_q) / t^{2q}`. -/
theorem measureReal_rowLinear_ratio_gt_le {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i k : Fin N}
    (hk : k ∉ insert i T) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi ν).real {x : UpperTri N → ℝ |
        t * Real.sqrt ((Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k).im /
            ((N : ℝ) * z.im)) <
          ‖rowLinearSum N x T z i k‖} ≤
      linearComplexLDIConst q (wignerMomentBound μ q) / t ^ (2 * q) := by
  have hprob : ∀ p, IsProbabilityMeasure (ν p) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let S : (UpperTri N → ℝ) → ℝ := fun x ↦
    (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k).im / ((N : ℝ) * z.im)
  have hS_pos : ∀ x, 0 < S x := fun x ↦
    div_pos ((isHermitian_symmMatrixOfUpper N x).je_im_minorRes_diag_pos hz hk) (by positivity)
  let g : (UpperTri N → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (‖rowLinearSum N x T z i k‖ ^ (2 * q) / (S x) ^ q)
  have hlin_cont : Continuous (fun x : UpperTri N → ℝ ↦ rowLinearSum N x T z i k) := by
    simp_rw [rowLinearSum_def]
    refine continuous_finsetSum _ fun a _ ↦ ?_
    exact ((continuous_apply a).comp
      ((continuous_apply i).comp (continuous_symmMatrixOfUpper N))).mul
      (continuous_minorRes_apply (insert i T) hz.ne' a k)
  have hS_cont : Continuous S :=
    ((Complex.continuous_im.comp (continuous_minorRes_apply (insert i T) hz.ne' k k)).div_const _)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp
      (((hlin_cont.norm.pow (2 * q)).div (hS_cont.pow q)
        (fun x ↦ (pow_pos (hS_pos x) q).ne')).measurable)
  let νRow : {a : Fin N // a ≠ i} → Measure ℝ := fun a ↦ ν (upperTriIdx i a.val)
  let νRest : {p : UpperTri N // ¬ rowOffDiag i p} → Measure ℝ := fun p ↦ ν p.val
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowOffDiag i)
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : {p : UpperTri N // rowOffDiag i p} ↦ ℝ)
    (rowOffDiagEquiv i)
  let e := e₁.trans (e₂.symm.prodCongr (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving e (Measure.pi ν) ((Measure.pi νRow).prod (Measure.pi νRest)) :=
    measurePreserving_rowOffDiag_split ν i
  have hCnn : 0 ≤ linearComplexLDIConst q (wignerMomentBound μ q) :=
    (linearComplexLDIConst_pos q (lt_of_lt_of_le zero_lt_one (one_le_wignerMomentBound μ q))).le
  have hlint_le : ∫⁻ x, g x ∂(Measure.pi ν) ≤
      ENNReal.ofReal (linearComplexLDIConst q (wignerMomentBound μ q)) := by
    calc ∫⁻ x, g x ∂(Measure.pi ν)
        = ∫⁻ p, g (e.symm p) ∂((Measure.pi νRow).prod (Measure.pi νRest)) := by
          have := hmp.lintegral_comp (f := fun p ↦ g (e.symm p)) (hg_meas.comp e.symm.measurable)
          simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using this
      _ = ∫⁻ yRest, (∫⁻ yRow, g (reassembleRowOffDiag i yRow yRest) ∂(Measure.pi νRow))
            ∂(Measure.pi νRest) := by
          rw [lintegral_prod_symm' (f := fun p ↦ g (e.symm p)) (hg_meas.comp e.symm.measurable)]
          simp_rw [e, e₁, e₂, rowOffDiag_split_symm_eq]
      _ ≤ ∫⁻ _ : {p : UpperTri N // ¬ rowOffDiag i p} → ℝ,
            ENNReal.ofReal (linearComplexLDIConst q (wignerMomentBound μ q))
            ∂(Measure.pi νRest) := by
          refine lintegral_mono fun yRest ↦ ?_
          let x₀ : UpperTri N → ℝ := reassembleRowOffDiag i (fun _ ↦ 0) yRest
          let G0 : Matrix (Fin N) (Fin N) ℂ :=
            Matrix.jMinRes (symmMatrixOfUpper N x₀) (insert i T) z
          have hG_indep : ∀ yRow,
              Matrix.jMinRes (symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest))
                (insert i T) z = G0 :=
            fun yRow ↦ minorRes_reassembleRowOffDiag_eq (Finset.mem_insert_self i T) yRow _ yRest z
          have hS_indep : ∀ yRow, S (reassembleRowOffDiag i yRow yRest) = S x₀ := fun yRow ↦ by
            dsimp only [S]; rw [hG_indep yRow]
          have hS0_pos : 0 < S x₀ := hS_pos x₀
          let b : {a : Fin N // a ≠ i} → ℂ := fun a ↦ G0 a.val k
          have hrow_eq : ∀ yRow,
              rowLinearSum N (reassembleRowOffDiag i yRow yRest) T z i k =
                ∑ a : {a : Fin N // a ≠ i}, b a * (yRow a : ℂ) := fun yRow ↦ by
            rw [rowLinearSum_def]
            have hzero_i : symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest) i i *
                G0 i k = 0 := by
              dsimp only [G0]
              rw [Matrix.minorRes_apply_of_mem_left _ (Finset.mem_insert_self i T), mul_zero]
            calc ∑ a : Fin N, symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest) i a *
                    Matrix.jMinRes (symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest))
                      (insert i T) z a k
                = ∑ a : Fin N, symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest) i a *
                    G0 a k := by simp_rw [hG_indep yRow]
              _ = ∑ a ∈ Finset.univ.erase i,
                    symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest) i a * G0 a k := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero_i, zero_add]
              _ = ∑ a : {a : Fin N // a ≠ i}, b a * (yRow a : ℂ) := by
                  refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩)
                    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                    (fun a _ ↦ ⟨a.val, Finset.mem_erase.mpr ⟨a.property, Finset.mem_univ _⟩, rfl⟩)
                    fun a ha ↦ ?_
                  simp only [symmMatrixOfUpper_def, b]
                  rw [reassembleRowOffDiag_apply_offDiag i yRow yRest
                    ⟨a, (Finset.mem_erase.mp ha).1⟩,
                    mul_comm]
          have hward : (N : ℝ)⁻¹ * ∑ a : {a : Fin N // a ≠ i}, ‖b a‖ ^ 2 = S x₀ := by
            have hA0 := isHermitian_symmMatrixOfUpper N x₀
            have hsym0 : (symmMatrixOfUpper N x₀)ᵀ = symmMatrixOfUpper N x₀ := by
              ext u v; exact symmMatrixOfUpper_transpose N x₀ u v
            have hw := hA0.sum_norm_minorRes_apply_sq (T := insert i T) hz.ne' hk
            have hsum_eq : ∑ a : {a : Fin N // a ≠ i}, ‖b a‖ ^ 2 =
                ∑ a : Fin N, ‖G0 k a‖ ^ 2 := by
              have hzero_k : ‖G0 k i‖ ^ 2 = 0 := by
                dsimp only [G0]
                rw [Matrix.minorRes_apply_of_mem_right _ _ (Finset.mem_insert_self i T)]; simp
              calc ∑ a : {a : Fin N // a ≠ i}, ‖b a‖ ^ 2
                  = ∑ a ∈ Finset.univ.erase i, ‖G0 k a‖ ^ 2 := by
                    refine Finset.sum_bij (fun a _ ↦ a.val)
                      (fun a _ ↦ Finset.mem_erase.mpr ⟨a.property, Finset.mem_univ _⟩)
                      (fun _ _ _ _ h ↦ Subtype.ext h)
                      (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
                      fun a _ ↦ ?_
                    dsimp only [b, G0]
                    rw [Matrix.minorRes_apply_symm hsym0]
                _ = ∑ a : Fin N, ‖G0 k a‖ ^ 2 := by
                    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero_k, zero_add]
            rw [hsum_eq, hw]
            dsimp only [S, G0]
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
          obtain ⟨hint_lin, hbd_lin⟩ := integral_norm_pow_two_mul_row_linear_le hN hW i q b
          have hint_div : Integrable (fun yRow : {a : Fin N // a ≠ i} → ℝ ↦
              ‖∑ a : {a : Fin N // a ≠ i}, b a * (yRow a : ℂ)‖ ^ (2 * q) / (S x₀) ^ q)
              (Measure.pi νRow) := hint_lin.div_const ((S x₀) ^ q)
          have hrew_g : ∀ yRow, g (reassembleRowOffDiag i yRow yRest) =
              ENNReal.ofReal (‖∑ a : {a : Fin N // a ≠ i}, b a * (yRow a : ℂ)‖ ^ (2 * q) /
                (S x₀) ^ q) := fun yRow ↦ by
            dsimp only [g]; rw [hrow_eq yRow, hS_indep yRow]
          simp_rw [hrew_g]
          rw [← ofReal_integral_eq_lintegral_ofReal hint_div (ae_of_all _ fun _ ↦ by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_div]; rw [hward] at hbd_lin
          exact (div_le_iff₀ (pow_pos hS0_pos q)).mpr hbd_lin
      _ = ENNReal.ofReal (linearComplexLDIConst q (wignerMomentBound μ q)) := by
          simp
  have hmarkov := mul_meas_ge_le_lintegral (μ := Measure.pi ν) hg_meas
    (ENNReal.ofReal (t ^ (2 * q)))
  have hsub : {x : UpperTri N → ℝ | t * Real.sqrt (S x) < ‖rowLinearSum N x T z i k‖} ⊆
      {x : UpperTri N → ℝ | ENNReal.ofReal (t ^ (2 * q)) ≤ g x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, g] at hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq_pos : 0 < S x ^ q := pow_pos (hS_pos x) q
    rw [le_div_iff₀ hsq_pos]
    have hpow := pow_le_pow_left₀ (by positivity) hx.le (2 * q)
    rw [mul_pow, show Real.sqrt (S x) ^ (2 * q) = (Real.sqrt (S x) ^ 2) ^ q from pow_mul _ 2 q,
      Real.sq_sqrt (hS_pos x).le] at hpow
    exact hpow
  have hle_enn : ENNReal.ofReal (t ^ (2 * q)) *
      (Measure.pi ν) {x : UpperTri N → ℝ | t * Real.sqrt (S x) < ‖rowLinearSum N x T z i k‖} ≤
      ENNReal.ofReal (linearComplexLDIConst q (wignerMomentBound μ q)) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hlint_le)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hCnn] at htoReal
  rw [Measure.real]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

/-- **Unconditional ratio Schur LDI tail bound**: for any standard real Wigner family,
`T.card + 2 ≤ N`, `i ∉ T`, `0 < z.im`, `t > 0`, `q : ℕ`,
`P(‖schurQuadFluct N x T z i‖ > t √((N⁻¹ ∑_a Im G^{(iT)}_{aa}) / (N Im z))) ≤`
`schurLDIConst q (wignerMomentBound μ (2q)) / t^{2q}`. -/
theorem measureReal_rowSchur_ratio_gt_le {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ)
    {T : Finset (Fin N)} (hT : T.card + 2 ≤ N) {z : ℂ} (hz : 0 < z.im)
    {i : Fin N} (hi : i ∉ T) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi ν).real {x : UpperTri N → ℝ |
        t * Real.sqrt (((N : ℝ)⁻¹ *
              (∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im)) /
            ((N : ℝ) * z.im)) <
          ‖schurQuadFluct N x T z i‖} ≤
      schurLDIConst q (wignerMomentBound μ (2 * q)) / t ^ (2 * q) := by
  have hprob : ∀ p, IsProbabilityMeasure (ν p) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hex_k : ∃ k : Fin N, k ∉ insert i T := by
    have hlt : (insert i T).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_insert_of_notMem hi, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨k, hk⟩
  let S : (UpperTri N → ℝ) → ℝ := fun x ↦
    ((N : ℝ)⁻¹ * ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im) /
      ((N : ℝ) * z.im)
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    obtain ⟨k, hk⟩ := hex_k
    have hterm_nn : ∀ a : Fin N,
        0 ≤ (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im := fun a ↦ by
      by_cases ha : a ∈ insert i T
      · rw [Matrix.minorRes_apply_of_mem_left _ ha]; simp
      · exact ((isHermitian_symmMatrixOfUpper N x).je_im_minorRes_diag_pos hz ha).le
    have hsum_pos : 0 < ∑ a : Fin N,
        (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im :=
      lt_of_lt_of_le ((isHermitian_symmMatrixOfUpper N x).je_im_minorRes_diag_pos hz hk)
        (Finset.single_le_sum (fun a _ ↦ hterm_nn a) (Finset.mem_univ k))
    exact div_pos (mul_pos (inv_pos.mpr hNpos) hsum_pos) (by positivity)
  let g : (UpperTri N → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (‖schurQuadFluct N x T z i‖ ^ (2 * q) / (S x) ^ q)
  have hW_cont : Continuous (fun x : UpperTri N → ℝ ↦ schurQuadFluct N x T z i) := by
    simp_rw [schurQuadFluct_def]
    refine (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦ ?_).sub
      (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
        continuous_minorRes_apply (insert i T) hz.ne' a a))
    have h1 : Continuous (fun x ↦ symmMatrixOfUpper N x i a) :=
      (continuous_apply a).comp ((continuous_apply i).comp (continuous_symmMatrixOfUpper N))
    have h2 : Continuous (fun x ↦ symmMatrixOfUpper N x b i) :=
      (continuous_apply i).comp ((continuous_apply b).comp (continuous_symmMatrixOfUpper N))
    exact (h1.mul (continuous_minorRes_apply (insert i T) hz.ne' a b)).mul h2
  have hS_cont : Continuous S :=
    ((continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      Complex.continuous_im.comp (continuous_minorRes_apply (insert i T) hz.ne' a a))).div_const _)
  have hg_meas : Measurable g :=
    ENNReal.measurable_ofReal.comp
      (((hW_cont.norm.pow (2 * q)).div (hS_cont.pow q)
        (fun x ↦ (pow_pos (hS_pos x) q).ne')).measurable)
  let νRow : {a : Fin N // a ≠ i} → Measure ℝ := fun a ↦ ν (upperTriIdx i a.val)
  let νRest : {p : UpperTri N // ¬ rowOffDiag i p} → Measure ℝ := fun p ↦ ν p.val
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowOffDiag i)
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : {p : UpperTri N // rowOffDiag i p} ↦ ℝ)
    (rowOffDiagEquiv i)
  let e := e₁.trans (e₂.symm.prodCongr (MeasurableEquiv.refl _))
  have hmp : MeasurePreserving e (Measure.pi ν) ((Measure.pi νRow).prod (Measure.pi νRest)) :=
    measurePreserving_rowOffDiag_split ν i
  have hB2_pos : 0 < wignerMomentBound μ (2 * q) :=
    lt_of_lt_of_le zero_lt_one (one_le_wignerMomentBound μ (2 * q))
  have hCnn : 0 ≤ schurLDIConst q (wignerMomentBound μ (2 * q)) := by
    rw [schurLDIConst_def, diagQuadLDIConst_def]
    have h1 := (linearComplexLDIConst_pos q
      (by positivity : 0 < 2 ^ (2 * q + 1) * wignerMomentBound μ (2 * q) ^ (2 * q))).le
    have h2 := (offDiagQuadLDIConst_pos q hB2_pos).le
    positivity
  have hlint_le : ∫⁻ x, g x ∂(Measure.pi ν) ≤
      ENNReal.ofReal (schurLDIConst q (wignerMomentBound μ (2 * q))) := by
    calc ∫⁻ x, g x ∂(Measure.pi ν)
        = ∫⁻ p, g (e.symm p) ∂((Measure.pi νRow).prod (Measure.pi νRest)) := by
          have := hmp.lintegral_comp (f := fun p ↦ g (e.symm p)) (hg_meas.comp e.symm.measurable)
          simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using this
      _ = ∫⁻ yRest, (∫⁻ yRow, g (reassembleRowOffDiag i yRow yRest) ∂(Measure.pi νRow))
            ∂(Measure.pi νRest) := by
          rw [lintegral_prod_symm' (f := fun p ↦ g (e.symm p)) (hg_meas.comp e.symm.measurable)]
          simp_rw [e, e₁, e₂, rowOffDiag_split_symm_eq]
      _ ≤ ∫⁻ _ : {p : UpperTri N // ¬ rowOffDiag i p} → ℝ,
            ENNReal.ofReal (schurLDIConst q (wignerMomentBound μ (2 * q))) ∂(Measure.pi νRest) := by
          refine lintegral_mono fun yRest ↦ ?_
          let x₀ : UpperTri N → ℝ := reassembleRowOffDiag i (fun _ ↦ 0) yRest
          let G0 : Matrix (Fin N) (Fin N) ℂ :=
            Matrix.jMinRes (symmMatrixOfUpper N x₀) (insert i T) z
          have hG_indep : ∀ yRow,
              Matrix.jMinRes (symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest))
                (insert i T) z = G0 :=
            fun yRow ↦ minorRes_reassembleRowOffDiag_eq (Finset.mem_insert_self i T) yRow _ yRest z
          have hS_indep : ∀ yRow, S (reassembleRowOffDiag i yRow yRest) = S x₀ := fun yRow ↦ by
            dsimp only [S]; rw [hG_indep yRow]
          have hS0_pos : 0 < S x₀ := hS_pos x₀
          let R : {a : Fin N // a ≠ i} → {b : Fin N // b ≠ i} → ℂ := fun a b ↦ G0 a.val b.val
          have hW_eq : ∀ yRow,
              schurQuadFluct N (reassembleRowOffDiag i yRow yRest) T z i =
                (∑ a : {a : Fin N // a ≠ i}, ∑ b : {b : Fin N // b ≠ i},
                    R a b * (yRow a : ℂ) * (yRow b : ℂ)) -
                  ((N : ℝ)⁻¹ : ℂ) * ∑ a : {a : Fin N // a ≠ i}, R a a := fun yRow ↦ by
            rw [schurQuadFluct_def]
            simp_rw [hG_indep yRow]
            congr 1
            · have hzero_a : ∑ b : Fin N,
                  symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest) i i * G0 i b *
                    symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest) b i = 0 :=
                Finset.sum_eq_zero fun b _ ↦ by
                  dsimp only [G0]
                  rw [Matrix.minorRes_apply_of_mem_left _ (Finset.mem_insert_self i T)]; simp
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero_a, zero_add]
              refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun a _ ↦ ⟨a.val, Finset.mem_erase.mpr ⟨a.property, Finset.mem_univ _⟩, rfl⟩)
                fun a ha ↦ ?_
              have hzero_b : symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest) i a * G0 a i *
                  symmMatrixOfUpper N (reassembleRowOffDiag i yRow yRest) i i = 0 := by
                dsimp only [G0]
                rw [Matrix.minorRes_apply_of_mem_right _ _ (Finset.mem_insert_self i T)]; simp
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero_b, zero_add]
              refine Finset.sum_bij (fun b hb ↦ ⟨b, (Finset.mem_erase.mp hb).1⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun b _ ↦ ⟨b.val, Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩, rfl⟩)
                fun b hb ↦ ?_
              simp only [symmMatrixOfUpper_def, R]
              rw [upperTriIdx_comm b i,
                reassembleRowOffDiag_apply_offDiag i yRow yRest ⟨a, (Finset.mem_erase.mp ha).1⟩,
                reassembleRowOffDiag_apply_offDiag i yRow yRest ⟨b, (Finset.mem_erase.mp hb).1⟩]
              ring
            · refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
              have hzero_ii : G0 i i = 0 :=
                Matrix.minorRes_apply_of_mem_left _ (Finset.mem_insert_self i T) i
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero_ii, zero_add]
              exact Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩)
                (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
                (fun a _ ↦ ⟨a.val, Finset.mem_erase.mpr ⟨a.property, Finset.mem_univ _⟩, rfl⟩)
                fun _ _ ↦ rfl
          have hward : (N : ℝ)⁻¹ ^ 2 *
              ∑ a : {a : Fin N // a ≠ i}, ∑ b : {b : Fin N // b ≠ i}, ‖R a b‖ ^ 2 = S x₀ := by
            have hA0 := isHermitian_symmMatrixOfUpper N x₀
            have hinner : ∀ a : Fin N, ∑ b : {b : Fin N // b ≠ i}, ‖G0 a b.val‖ ^ 2 =
                ∑ b : Fin N, ‖G0 a b‖ ^ 2 := fun a ↦ by
              have hzero_b : ‖G0 a i‖ ^ 2 = 0 := by
                dsimp only [G0]
                rw [Matrix.minorRes_apply_of_mem_right _ _ (Finset.mem_insert_self i T)]; simp
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero_b, zero_add]
              exact Finset.sum_bij (fun b _ ↦ b.val)
                (fun b _ ↦ Finset.mem_erase.mpr ⟨b.property, Finset.mem_univ _⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
                fun _ _ ↦ rfl
            have houter : ∑ a : {a : Fin N // a ≠ i}, ∑ b : {b : Fin N // b ≠ i}, ‖R a b‖ ^ 2 =
                ∑ a : Fin N, (G0 a a).im / z.im := by
              have hzero_a : (G0 i i).im / z.im = 0 := by
                dsimp only [G0]
                rw [Matrix.minorRes_apply_of_mem_left _ (Finset.mem_insert_self i T)]; simp
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero_a, zero_add]
              refine Finset.sum_bij (fun a _ ↦ a.val)
                (fun a _ ↦ Finset.mem_erase.mpr ⟨a.property, Finset.mem_univ _⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun a ha ↦ ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
                fun a _ ↦ ?_
              dsimp only [R]
              rw [hinner a.val]
              by_cases ha : a.val ∈ insert i T
              · dsimp only [G0]
                simp [Matrix.minorRes_apply_of_mem_left _ ha]
              · exact hA0.sum_norm_minorRes_apply_sq (T := insert i T) hz.ne' ha
            rw [houter, ← Finset.sum_div]
            dsimp only [S, G0]
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
            ring
          obtain ⟨hint_sch, hbd_sch⟩ := integral_norm_pow_two_mul_row_schur_le hN hW i q R
          have hint_div : Integrable (fun yRow : {a : Fin N // a ≠ i} → ℝ ↦
              ‖(∑ a : {a : Fin N // a ≠ i}, ∑ b : {b : Fin N // b ≠ i},
                  R a b * (yRow a : ℂ) * (yRow b : ℂ)) -
                ((N : ℝ)⁻¹ : ℂ) * ∑ a : {a : Fin N // a ≠ i}, R a a‖ ^ (2 * q) / (S x₀) ^ q)
              (Measure.pi νRow) := hint_sch.div_const ((S x₀) ^ q)
          have hrew_g : ∀ yRow, g (reassembleRowOffDiag i yRow yRest) =
              ENNReal.ofReal (‖(∑ a : {a : Fin N // a ≠ i}, ∑ b : {b : Fin N // b ≠ i},
                  R a b * (yRow a : ℂ) * (yRow b : ℂ)) -
                ((N : ℝ)⁻¹ : ℂ) * ∑ a : {a : Fin N // a ≠ i}, R a a‖ ^ (2 * q) / (S x₀) ^ q) :=
            fun yRow ↦ by dsimp only [g]; rw [hW_eq yRow, hS_indep yRow]
          simp_rw [hrew_g]
          rw [← ofReal_integral_eq_lintegral_ofReal hint_div (ae_of_all _ fun _ ↦ by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_div]; rw [hward] at hbd_sch
          exact (div_le_iff₀ (pow_pos hS0_pos q)).mpr hbd_sch
      _ = ENNReal.ofReal (schurLDIConst q (wignerMomentBound μ (2 * q))) := by simp
  have hmarkov := mul_meas_ge_le_lintegral (μ := Measure.pi ν) hg_meas
    (ENNReal.ofReal (t ^ (2 * q)))
  have hsub : {x : UpperTri N → ℝ | t * Real.sqrt (S x) < ‖schurQuadFluct N x T z i‖} ⊆
      {x : UpperTri N → ℝ | ENNReal.ofReal (t ^ (2 * q)) ≤ g x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, g] at hx ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq_pos : 0 < S x ^ q := pow_pos (hS_pos x) q
    rw [le_div_iff₀ hsq_pos]
    have hpow := pow_le_pow_left₀ (by positivity) hx.le (2 * q)
    rw [mul_pow, show Real.sqrt (S x) ^ (2 * q) = (Real.sqrt (S x) ^ 2) ^ q from pow_mul _ 2 q,
      Real.sq_sqrt (hS_pos x).le] at hpow
    exact hpow
  have hle_enn : ENNReal.ofReal (t ^ (2 * q)) *
      (Measure.pi ν) {x : UpperTri N → ℝ | t * Real.sqrt (S x) < ‖schurQuadFluct N x T z i‖} ≤
      ENNReal.ofReal (schurLDIConst q (wignerMomentBound μ (2 * q))) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hlint_le)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal hCnn] at htoReal
  rw [Measure.real]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

end UnconditionalRatioLDI

/-! ### Section 3: Deterministic Minor Bounds and Weak Local Semicircle Law -/

section SinglePointUnionBound

/-- Pointwise LDI event at spectral parameter `z` up to minor size `K` with threshold `t`. -/
def IsLdiGood (N : ℕ) (x : UpperTri N → ℝ) (z : ℂ) (K : ℕ) (t : ℝ) : Prop :=
  (∀ i : Fin N, |x (upperTriIdx i i)| ≤ t / Real.sqrt N) ∧
  (∀ T : Finset (Fin N), T.card ≤ K → ∀ i : Fin N, i ∉ T → ∀ k : Fin N, k ∉ insert i T →
    ‖rowLinearSum N x T z i k‖ ≤
      t * Real.sqrt ((Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k).im /
        ((N : ℝ) * z.im))) ∧
  (∀ T : Finset (Fin N), T.card ≤ K → ∀ i : Fin N, i ∉ T →
    ‖schurQuadFluct N x T z i‖ ≤
      t * Real.sqrt (((N : ℝ)⁻¹ *
          ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im) /
        ((N : ℝ) * z.im)))

/-- Definitional expansion of `IsLdiGood`. -/
theorem isLdiGood_def (N : ℕ) (x : UpperTri N → ℝ) (z : ℂ) (K : ℕ) (t : ℝ) :
    IsLdiGood N x z K t ↔
      (∀ i : Fin N, |x (upperTriIdx i i)| ≤ t / Real.sqrt N) ∧
      (∀ T : Finset (Fin N), T.card ≤ K → ∀ i : Fin N, i ∉ T → ∀ k : Fin N, k ∉ insert i T →
        ‖rowLinearSum N x T z i k‖ ≤
          t * Real.sqrt ((Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k).im /
            ((N : ℝ) * z.im))) ∧
      (∀ T : Finset (Fin N), T.card ≤ K → ∀ i : Fin N, i ∉ T →
        ‖schurQuadFluct N x T z i‖ ≤
          t * Real.sqrt (((N : ℝ)⁻¹ *
              ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z a a).im) /
            ((N : ℝ) * z.im))) := by rfl

/-- Explicit constant for the single-`z` LDI union bound. -/
def ldiUnionConst (K q : ℕ) (μ : ℕ → ℝ) : ℝ :=
  (K + 2 : ℝ) * (wignerMomentBound μ q +
    linearComplexLDIConst q (wignerMomentBound μ q) +
    schurLDIConst q (wignerMomentBound μ (2 * q)))

/-- Definitional expansion of `ldiUnionConst`. -/
theorem ldiUnionConst_def (K q : ℕ) (μ : ℕ → ℝ) :
    ldiUnionConst K q μ =
      (K + 2 : ℝ) * (wignerMomentBound μ q +
        linearComplexLDIConst q (wignerMomentBound μ q) +
        schurLDIConst q (wignerMomentBound μ (2 * q))) := by rfl

private lemma card_finsets_le_le (N K : ℕ) (hN : 1 ≤ N) :
    (Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card ≤ K)).card ≤ (K + 1) * N ^ K := by
  have hsub : Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card ≤ K) ⊆
      (Finset.range (K + 1)).biUnion
        (fun r ↦ Finset.powersetCard r (Finset.univ : Finset (Fin N))) := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
    exact ⟨T.card, by omega, rfl⟩
  calc (Finset.univ.filter (fun T : Finset (Fin N) ↦ T.card ≤ K)).card
      ≤ ((Finset.range (K + 1)).biUnion
          (fun r ↦ Finset.powersetCard r (Finset.univ : Finset (Fin N)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ Finset.range (K + 1),
          (Finset.powersetCard r (Finset.univ : Finset (Fin N))).card :=
        Finset.card_biUnion_le
    _ = ∑ r ∈ Finset.range (K + 1), Nat.choose N r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ _r ∈ Finset.range (K + 1), N ^ K := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hrK : r ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        exact (Nat.choose_le_pow N r).trans (Nat.pow_le_pow_right hN hrK)
    _ = (K + 1) * N ^ K := by simp

/-- Finite union bound for `Measure.real`. -/
theorem measureReal_biUnion_le_sum {α ι : Type*} [MeasurableSpace α] (P : Measure α)
    [IsFiniteMeasure P] (S : Finset ι) (E : ι → Set α) :
    P.real (⋃ i ∈ S, E i) ≤ ∑ i ∈ S, P.real (E i) :=
  measureReal_biUnion_finset_le S E

/-- Single-`z` union bound for `IsLdiGood N x z K t`. -/
theorem measureReal_not_isLdiGood_le {N : ℕ} {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ) {K : ℕ} (hKN : K + 2 ≤ N)
    {z : ℂ} (hz : 0 < z.im) {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    (Measure.pi ν).real {x : UpperTri N → ℝ | ¬ IsLdiGood N x z K t} ≤
      ldiUnionConst K q μ * (N : ℝ) ^ (K + 2) / t ^ (2 * q) := by
  have hprob : ∀ p, IsProbabilityMeasure (ν p) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  have hN : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let Tset : Finset (Finset (Fin N)) := Finset.univ.filter (fun T ↦ T.card ≤ K)
  let E_diag : Fin N → Set (UpperTri N → ℝ) :=
    fun i ↦ {x | t / Real.sqrt N < |x (upperTriIdx i i)|}
  let E_lin : Finset (Fin N) × Fin N × Fin N → Set (UpperTri N → ℝ) := fun p ↦
    if h : p.1.card ≤ K ∧ p.2.1 ∉ p.1 ∧ p.2.2 ∉ insert p.2.1 p.1 then
      {x | t * Real.sqrt
          ((Matrix.jMinRes (symmMatrixOfUpper N x) (insert p.2.1 p.1) z p.2.2 p.2.2).im /
          ((N : ℝ) * z.im)) < ‖rowLinearSum N x p.1 z p.2.1 p.2.2‖}
    else ∅
  let E_sch : Finset (Fin N) × Fin N → Set (UpperTri N → ℝ) := fun p ↦
    if h : p.1.card ≤ K ∧ p.2 ∉ p.1 then
      {x | t * Real.sqrt (((N : ℝ)⁻¹ *
            ∑ a : Fin N, (Matrix.jMinRes (symmMatrixOfUpper N x) (insert p.2 p.1) z a a).im) /
          ((N : ℝ) * z.im)) < ‖schurQuadFluct N x p.1 z p.2‖}
    else ∅
  let Lset : Finset (Finset (Fin N) × Fin N × Fin N) :=
    Tset ×ˢ ((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)))
  let Sset : Finset (Finset (Fin N) × Fin N) := Tset ×ˢ (Finset.univ : Finset (Fin N))
  have hsub : {x : UpperTri N → ℝ | ¬ IsLdiGood N x z K t} ⊆
      (⋃ i ∈ (Finset.univ : Finset (Fin N)), E_diag i) ∪
      (⋃ p ∈ Lset, E_lin p) ∪ (⋃ p ∈ Sset, E_sch p) := by
    intro x hx
    rw [Set.mem_ofPred_eq, isLdiGood_def] at hx
    push Not at hx
    by_cases h1 : ∀ i : Fin N, |x (upperTriIdx i i)| ≤ t / Real.sqrt N
    · by_cases h2 : ∀ T : Finset (Fin N), T.card ≤ K → ∀ i, i ∉ T → ∀ k, k ∉ insert i T →
          ‖rowLinearSum N x T z i k‖ ≤
            t * Real.sqrt ((Matrix.jMinRes (symmMatrixOfUpper N x) (insert i T) z k k).im /
              ((N : ℝ) * z.im))
      · obtain ⟨T, hTK, i, hi, hfail⟩ := hx h1 h2
        refine Or.inr (Set.mem_biUnion (x := (T, i)) ?_ ?_)
        · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTK⟩,
            Finset.mem_univ _⟩
        · dsimp only [E_sch]; rw [dite_eq_left ⟨hTK, hi⟩]; exact hfail
      · push Not at h2
        obtain ⟨T, hTK, i, hi, k, hk, hfail⟩ := h2
        refine Or.inl (Or.inr (Set.mem_biUnion (x := (T, i, k)) ?_ ?_))
        · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTK⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
        · dsimp only [E_lin]; rw [dite_eq_left ⟨hTK, hi, hk⟩]; exact hfail
    · push Not at h1
      obtain ⟨i, hfail⟩ := h1
      exact Or.inl (Or.inl (Set.mem_biUnion (Finset.mem_univ i) hfail))
  have hcard_T : (Tset.card : ℝ) ≤ (K + 1 : ℝ) * (N : ℝ) ^ K := by
    exact_mod_cast card_finsets_le_le N K hN
  have hC1_nn : 0 ≤ wignerMomentBound μ q / t ^ (2 * q) := by
    have := one_le_wignerMomentBound μ q; positivity
  have hC2_nn : 0 ≤ linearComplexLDIConst q (wignerMomentBound μ q) / t ^ (2 * q) := by
    have := linearComplexLDIConst_pos q (lt_of_lt_of_le zero_lt_one (one_le_wignerMomentBound μ q))
    positivity
  have hC3_nn : 0 ≤ schurLDIConst q (wignerMomentBound μ (2 * q)) / t ^ (2 * q) := by
    rw [schurLDIConst_def, diagQuadLDIConst_def]
    have hB2 := lt_of_lt_of_le zero_lt_one (one_le_wignerMomentBound μ (2 * q))
    have h1 := (linearComplexLDIConst_pos q
      (by positivity : 0 < 2 ^ (2 * q + 1) * wignerMomentBound μ (2 * q) ^ (2 * q))).le
    have h2 := (offDiagQuadLDIConst_pos q hB2).le
    positivity
  have hbd1 : (Measure.pi ν).real (⋃ i ∈ (Finset.univ : Finset (Fin N)), E_diag i) ≤
      (N : ℝ) * (wignerMomentBound μ q / t ^ (2 * q)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ i : Fin N, (Measure.pi ν).real (E_diag i)
        ≤ ∑ _i : Fin N, (wignerMomentBound μ q / t ^ (2 * q)) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_diag_abs_gt_le hN hW i hq ht
      _ = (N : ℝ) * (wignerMomentBound μ q / t ^ (2 * q)) := by simp
  have hbd2 : (Measure.pi ν).real (⋃ p ∈ Lset, E_lin p) ≤
      (K + 1 : ℝ) * (N : ℝ) ^ (K + 2) *
        (linearComplexLDIConst q (wignerMomentBound μ q) / t ^ (2 * q)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ p ∈ Lset, (Measure.pi ν).real (E_lin p)
        ≤ ∑ _p ∈ Lset, (linearComplexLDIConst q (wignerMomentBound μ q) / t ^ (2 * q)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          dsimp only [E_lin]
          split_ifs with h
          · exact measureReal_rowLinear_ratio_gt_le hN hW p.1 hz h.2.2 q ht
          · simp [hC2_nn]
      _ = (Lset.card : ℝ) * (linearComplexLDIConst q (wignerMomentBound μ q) / t ^ (2 * q)) := by
          simp
      _ ≤ ((K + 1 : ℝ) * (N : ℝ) ^ (K + 2)) *
            (linearComplexLDIConst q (wignerMomentBound μ q) / t ^ (2 * q)) := by
          refine mul_le_mul_of_nonneg_right ?_ hC2_nn
          have hLcard : (Lset.card : ℝ) = (Tset.card : ℝ) * ((N : ℝ) * (N : ℝ)) := by
            simp [Lset, Finset.card_product]
          rw [hLcard, pow_add, pow_two]
          nlinarith [sq_nonneg (N : ℝ)]
  have hbd3 : (Measure.pi ν).real (⋃ p ∈ Sset, E_sch p) ≤
      (K + 1 : ℝ) * (N : ℝ) ^ (K + 1) *
        (schurLDIConst q (wignerMomentBound μ (2 * q)) / t ^ (2 * q)) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc ∑ p ∈ Sset, (Measure.pi ν).real (E_sch p)
        ≤ ∑ _p ∈ Sset, (schurLDIConst q (wignerMomentBound μ (2 * q)) / t ^ (2 * q)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          dsimp only [E_sch]
          split_ifs with h
          · exact measureReal_rowSchur_ratio_gt_le hN hW (by omega) hz h.2 q ht
          · simp [hC3_nn]
      _ = (Sset.card : ℝ) * (schurLDIConst q (wignerMomentBound μ (2 * q)) / t ^ (2 * q)) := by
          simp
      _ ≤ ((K + 1 : ℝ) * (N : ℝ) ^ (K + 1)) *
            (schurLDIConst q (wignerMomentBound μ (2 * q)) / t ^ (2 * q)) := by
          refine mul_le_mul_of_nonneg_right ?_ hC3_nn
          have hScard : (Sset.card : ℝ) = (Tset.card : ℝ) * (N : ℝ) := by
            simp [Sset, Finset.card_product]
          rw [hScard, pow_succ]
          nlinarith
  have hN_pow1 : (N : ℝ) ≤ (N : ℝ) ^ (K + 2) := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ (K + 2) := pow_le_pow_right₀ hN1 (by omega)
  have hN_pow2 : (N : ℝ) ^ (K + 1) ≤ (N : ℝ) ^ (K + 2) := pow_le_pow_right₀ hN1 (by omega)
  calc (Measure.pi ν).real {x : UpperTri N → ℝ | ¬ IsLdiGood N x z K t}
      ≤ (Measure.pi ν).real ((⋃ i ∈ (Finset.univ : Finset (Fin N)), E_diag i) ∪
          (⋃ p ∈ Lset, E_lin p) ∪ (⋃ p ∈ Sset, E_sch p)) := measureReal_mono hsub
    _ ≤ (Measure.pi ν).real ((⋃ i ∈ (Finset.univ : Finset (Fin N)), E_diag i) ∪
          (⋃ p ∈ Lset, E_lin p)) + (Measure.pi ν).real (⋃ p ∈ Sset, E_sch p) :=
        measureReal_union_le _ _
    _ ≤ (Measure.pi ν).real (⋃ i ∈ (Finset.univ : Finset (Fin N)), E_diag i) +
          (Measure.pi ν).real (⋃ p ∈ Lset, E_lin p) + (Measure.pi ν).real (⋃ p ∈ Sset, E_sch p) :=
        add_le_add_left (measureReal_union_le _ _) _
    _ ≤ (N : ℝ) * (wignerMomentBound μ q / t ^ (2 * q)) +
          (K + 1 : ℝ) * (N : ℝ) ^ (K + 2) *
            (linearComplexLDIConst q (wignerMomentBound μ q) / t ^ (2 * q)) +
          (K + 1 : ℝ) * (N : ℝ) ^ (K + 1) *
            (schurLDIConst q (wignerMomentBound μ (2 * q)) / t ^ (2 * q)) := by linarith
    _ ≤ (K + 2 : ℝ) * (N : ℝ) ^ (K + 2) * (wignerMomentBound μ q / t ^ (2 * q)) +
          (K + 2 : ℝ) * (N : ℝ) ^ (K + 2) *
            (linearComplexLDIConst q (wignerMomentBound μ q) / t ^ (2 * q)) +
          (K + 2 : ℝ) * (N : ℝ) ^ (K + 2) *
            (schurLDIConst q (wignerMomentBound μ (2 * q)) / t ^ (2 * q)) := by
        have h1 : (N : ℝ) ≤ (K + 2 : ℝ) * (N : ℝ) ^ (K + 2) := by
          nlinarith [pow_nonneg (le_trans zero_le_one hN1) (K + 2)]
        have h2 : (K + 1 : ℝ) * (N : ℝ) ^ (K + 2) ≤ (K + 2 : ℝ) * (N : ℝ) ^ (K + 2) := by
          nlinarith [pow_nonneg (le_trans zero_le_one hN1) (K + 2)]
        have h3 : (K + 1 : ℝ) * (N : ℝ) ^ (K + 1) ≤ (K + 2 : ℝ) * (N : ℝ) ^ (K + 2) := by
          nlinarith [pow_nonneg (le_trans zero_le_one hN1) (K + 1)]
        nlinarith [mul_le_mul_of_nonneg_right h1 hC1_nn,
          mul_le_mul_of_nonneg_right h2 hC2_nn, mul_le_mul_of_nonneg_right h3 hC3_nn]
    _ = ldiUnionConst K q μ * (N : ℝ) ^ (K + 2) / t ^ (2 * q) := by
        rw [ldiUnionConst_def]; ring

end SinglePointUnionBound

end ProbabilityTheory

end

module

public import PaperLib.Probability.RandomMatrixUniversality.StochasticDomination
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Product-Space Representation and Linear Large Deviation Inequalities for Real Wigner Ensembles

Under standard Lean axioms, product-space reduction for real symmetric standard Wigner matrices,
trigonometric
interpolation preserving `IsStandardRealWignerFamily`, and elementary `L^{2q}` linear large
deviation inequalities on finite product measures.

## Main declarations

* `UpperTri`, `upperTriIdx`, `symmMatrixOfUpper`, `isHermitian_symmMatrixOfUpper`,
  `isRealSymmetric_symmMatrixOfUpper`, `continuous_symmMatrixOfUpper`.
* `IsStandardRealWignerFamily`, `exists_standardRealWignerFamily_of_isStandardWignerMatrix`,
  `exists_standardRealWignerFamily_goe`, `interpEntryLaw`, `isStandardRealWignerFamily_interp`.
* `measure_pi_map_comp`, `linearLDIConst`, `linearComplexLDIConst`,
  `integral_pow_two_mul_sum_le_real`, `integral_norm_pow_two_mul_sum_le`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Matrix NNReal Topology
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Upper-Triangular Product Space and Standard Real Wigner Families -/

/-- Upper-triangular index set `{(i, j) : Fin N × Fin N // i ≤ j}` for `N × N` real symmetric
matrices. -/
abbrev UpperTri (N : ℕ) : Type := {p : Fin N × Fin N // p.1 ≤ p.2}

/-- Canonical upper-triangular index associated with an unordered pair `(i, j)`. -/
def upperTriIdx {N : ℕ} (i j : Fin N) : UpperTri N :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩

/-- Definitional expansion of `upperTriIdx`. -/
theorem upperTriIdx_def {N : ℕ} (i j : Fin N) :
    upperTriIdx i j = if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩ := by rfl

/-- Symmetry of `upperTriIdx`. -/
theorem upperTriIdx_comm {N : ℕ} (i j : Fin N) : upperTriIdx i j = upperTriIdx j i := by
  rw [upperTriIdx_def, upperTriIdx_def]
  split_ifs with h1 h2 h2
  · exact Subtype.ext (Prod.ext (le_antisymm h1 h2) (le_antisymm h2 h1))
  · rfl
  · rfl
  · exact absurd (le_total i j) (by tauto)

/-- `upperTriIdx` recovers a given upper-triangular index. -/
@[simp]
theorem upperTriIdx_self {N : ℕ} (p : UpperTri N) : upperTriIdx p.val.1 p.val.2 = p := by
  rw [upperTriIdx_def, dite_eq_left p.property]

/-- Real symmetric `N × N` complex matrix constructed from upper-triangular real coordinates. -/
def symmMatrixOfUpper (N : ℕ) (x : UpperTri N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (x (upperTriIdx i j) : ℂ)

/-- Definitional expansion of `symmMatrixOfUpper`. -/
theorem symmMatrixOfUpper_def (N : ℕ) (x : UpperTri N → ℝ) (i j : Fin N) :
    symmMatrixOfUpper N x i j = (x (upperTriIdx i j) : ℂ) := by rfl

/-- Symmetry of entries of `symmMatrixOfUpper`. -/
theorem symmMatrixOfUpper_transpose (N : ℕ) (x : UpperTri N → ℝ) (i j : Fin N) :
    symmMatrixOfUpper N x j i = symmMatrixOfUpper N x i j := by
  rw [symmMatrixOfUpper_def, symmMatrixOfUpper_def, upperTriIdx_comm]

/-- Every `symmMatrixOfUpper N x` is complex Hermitian. -/
theorem isHermitian_symmMatrixOfUpper (N : ℕ) (x : UpperTri N → ℝ) :
    (symmMatrixOfUpper N x).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, symmMatrixOfUpper_def, upperTriIdx_comm]

/-- `symmMatrixOfUpper N` is a real symmetric ensemble. -/
theorem isRealSymmetric_symmMatrixOfUpper (N : ℕ) :
    IsRealSymmetricEnsemble (symmMatrixOfUpper N) := by
  rw [isRealSymmetricEnsemble_def]
  intro x i j
  simp [symmMatrixOfUpper_def]

/-- `symmMatrixOfUpper N` is continuous. -/
theorem continuous_symmMatrixOfUpper (N : ℕ) : Continuous (symmMatrixOfUpper N) :=
  continuous_matrix fun i j ↦
    Complex.continuous_ofReal.comp (continuous_apply (upperTriIdx i j))

/-- `symmMatrixOfUpper N` is measurable. -/
theorem measurable_symmMatrixOfUpper (N : ℕ) : Measurable (symmMatrixOfUpper N) :=
  (continuous_symmMatrixOfUpper N).measurable

/-- `symmMatrixOfUpper N` is additive and real-linear. -/
theorem symmMatrixOfUpper_smul_add (N : ℕ) (a b : ℝ) (x y : UpperTri N → ℝ) :
    ((a : ℂ) • symmMatrixOfUpper N x) + ((b : ℂ) • symmMatrixOfUpper N y) =
      symmMatrixOfUpper N (fun p ↦ a * x p + b * y p) := by
  ext i j
  simp [symmMatrixOfUpper_def]

/-- Product family of 1D entry laws representing an `N × N` real symmetric standard Wigner matrix
with diagonal variance bound `c₂ / N` and uniform rescaled moment bounds `μ`. -/
def IsStandardRealWignerFamily (N : ℕ) (ν : UpperTri N → Measure ℝ) (c₂ : ℝ) (μ : ℕ → ℝ) : Prop :=
  (∀ p, IsProbabilityMeasure (ν p)) ∧
  (∀ p, ∫ t, t ∂(ν p) = 0) ∧
  (∀ p : UpperTri N, p.val.1 < p.val.2 → ∫ t, t ^ 2 ∂(ν p) = (N : ℝ)⁻¹) ∧
  (∀ p : UpperTri N, p.val.1 = p.val.2 → ∫ t, t ^ 2 ∂(ν p) ≤ c₂ / (N : ℝ)) ∧
  (∀ m : ℕ, 1 ≤ m → 0 < μ m ∧
    ∀ p : UpperTri N, MemLp id m (ν p) ∧ ∫ t, |Real.sqrt N * t| ^ m ∂(ν p) ≤ μ m)

/-- Definitional expansion of `IsStandardRealWignerFamily`. -/
theorem isStandardRealWignerFamily_def (N : ℕ) (ν : UpperTri N → Measure ℝ) (c₂ : ℝ)
    (μ : ℕ → ℝ) :
    IsStandardRealWignerFamily N ν c₂ μ ↔
      (∀ p, IsProbabilityMeasure (ν p)) ∧
      (∀ p, ∫ t, t ∂(ν p) = 0) ∧
      (∀ p : UpperTri N, p.val.1 < p.val.2 → ∫ t, t ^ 2 ∂(ν p) = (N : ℝ)⁻¹) ∧
      (∀ p : UpperTri N, p.val.1 = p.val.2 → ∫ t, t ^ 2 ∂(ν p) ≤ c₂ / (N : ℝ)) ∧
      (∀ m : ℕ, 1 ≤ m → 0 < μ m ∧
        ∀ p : UpperTri N, MemLp id m (ν p) ∧ ∫ t, |Real.sqrt N * t| ^ m ∂(ν p) ≤ μ m) := Iff.rfl

/-- Any real symmetric standard Wigner matrix `(P, H)` with uniform moments has the same matrix
law as `symmMatrixOfUpper N` under a product measure `Measure.pi ν` satisfying
`IsStandardRealWignerFamily`. -/
theorem exists_standardRealWignerFamily_of_isStandardWignerMatrix
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ)
    {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : ∀ N, 1 ≤ N → IsStandardWignerMatrix (H N) (P N) c₂)
    (hsym : ∀ N, 1 ≤ N → IsRealSymmetricEnsemble (H N))
    (hmom : HasUniformMoments H P μ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ ν : UpperTri N → Measure ℝ,
      IsStandardRealWignerFamily N ν c₂ μ ∧
      (P N).map (H N) = (Measure.pi ν).map (symmMatrixOfUpper N) := by
  rcases (isStandardWignerMatrix_def (H N) (P N) c₂).mp (hW N hN) with ⟨hA, hoff⟩
  rcases (isAsymptoticWignerMatrix_def (H N) (P N) 1 c₂ c₂).mp hA with
    ⟨_, _, _, hherm, hmeas, hindep, hlp2, hzero, _, _, hhi⟩
  have hsymN : ∀ ω i j, (H N ω i j).im = 0 :=
    (isRealSymmetricEnsemble_def (H N)).mp (hsym N hN)
  let coord : UpperTri N → Ω N → ℝ := fun p ω ↦ (H N ω p.val.1 p.val.2).re
  have hcoord_meas : ∀ p, Measurable (coord p) := fun p ↦
    Complex.continuous_re.measurable.comp (hmeas p.val.1 p.val.2)
  have hcoord_indep : iIndepFun coord (P N) :=
    hindep.comp (fun _ ↦ Complex.re) (fun _ ↦ Complex.continuous_re.measurable)
  let ν : UpperTri N → Measure ℝ := fun p ↦ (P N).map (coord p)
  have hprob : ∀ p, IsProbabilityMeasure (ν p) := fun _ ↦ inferInstance
  have hpi_eq : (P N).map (fun ω p ↦ coord p ω) = Measure.pi ν :=
    hcoord_indep.map_fun_eq_pi_map fun p ↦ (hcoord_meas p).aemeasurable
  have hH_eq : H N = symmMatrixOfUpper N ∘ (fun ω p ↦ coord p ω) := by
    ext ω i j
    simp only [Function.comp_apply, symmMatrixOfUpper_def, coord]
    by_cases hij : i ≤ j
    · rw [upperTriIdx_def, dite_eq_left hij]
      exact Complex.ext rfl (by simpa using hsymN ω i j)
    · rw [upperTriIdx_def, dite_eq_right hij]
      have hji := congrFun (congrFun (hherm ω) i) j
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hji
      have hre : (H N ω j i).re = (H N ω i j).re := by
        have := congrArg Complex.re hji; simpa using this
      exact Complex.ext hre.symm (by simpa using hsymN ω i j)
  have hmap_eq : (P N).map (H N) = (Measure.pi ν).map (symmMatrixOfUpper N) := by
    have hfun_meas : Measurable (fun ω p ↦ coord p ω) := Measurable.of_eval hcoord_meas
    rw [hH_eq, ← Measure.map_map (measurable_symmMatrixOfUpper N) hfun_meas, hpi_eq]
  refine ⟨ν, ⟨hprob, ?_, ?_, ?_, ?_⟩, hmap_eq⟩
  · intro p
    dsimp only [ν]
    rw [integral_map (f := fun t : ℝ ↦ t) (hcoord_meas p).aemeasurable aestronglyMeasurable_id]
    have h0 : ∫ ω, Complex.reCLM (H N ω p.val.1 p.val.2) ∂(P N) = 0 := by
      rw [Complex.reCLM.integral_comp_comm ((hlp2 p.val.1 p.val.2).integrable one_le_two),
        hzero p.val.1 p.val.2, map_zero]
    simpa [coord] using h0
  · intro p hlt
    dsimp only [ν]
    rw [integral_map (hcoord_meas p).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable]
    have hnorm : ∀ ω, coord p ω ^ 2 = ‖H N ω p.val.1 p.val.2‖ ^ 2 := fun ω ↦ by
      have him := hsymN ω p.val.1 p.val.2
      rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
    simp_rw [hnorm]
    exact hoff p.val.1 p.val.2 hlt.ne
  · intro p _
    dsimp only [ν]
    rw [integral_map (hcoord_meas p).aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable]
    have hnorm : ∀ ω, coord p ω ^ 2 = ‖H N ω p.val.1 p.val.2‖ ^ 2 := fun ω ↦ by
      have him := hsymN ω p.val.1 p.val.2
      rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, sq]
    simp_rw [hnorm]
    exact hhi p.val.1 p.val.2
  · intro m hm
    obtain ⟨hμpos, hμbd⟩ := (hasUniformMoments_def H P μ).mp hmom m hm
    refine ⟨hμpos, fun p ↦ ?_⟩
    obtain ⟨hmem_c, hint_c⟩ := hμbd N hN p.val.1 p.val.2
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    have hmem_coord : MemLp (coord p) m (P N) := by
      have hsc : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt N : ℝ) : ℂ) * H N ω p.val.1 p.val.2)) m (P N) := hmem_c.const_mul _
      have hsimp : (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ)⁻¹ *
          (((Real.sqrt N : ℝ) : ℂ) * H N ω p.val.1 p.val.2)) = fun ω ↦ H N ω p.val.1 p.val.2 := by
        ext ω
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'), one_mul]
      rw [hsimp] at hsc
      exact Complex.reCLM.comp_memLp' hsc
    refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id
        (hcoord_meas p).aemeasurable).mpr hmem_coord, ?_⟩
    dsimp only [ν]
    have hpow_meas : Measurable (fun t : ℝ ↦ |Real.sqrt N * t| ^ m) :=
      ((continuous_abs.comp (continuous_const.mul continuous_id)).pow m).measurable
    rw [integral_map (hcoord_meas p).aemeasurable hpow_meas.aestronglyMeasurable]
    have hnorm : ∀ ω, |Real.sqrt N * coord p ω| ^ m =
        ‖((Real.sqrt N : ℝ) : ℂ) * H N ω p.val.1 p.val.2‖ ^ m := fun ω ↦ by
      have him := hsymN ω p.val.1 p.val.2
      have hre : H N ω p.val.1 p.val.2 = (coord p ω : ℂ) := Complex.ext rfl (by simpa using him)
      rw [hre, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    simp_rw [hnorm]
    exact hint_c

/-- GOE (`β = 1`) admits a `IsStandardRealWignerFamily` representation on `UpperTri N → ℝ`. -/
theorem exists_standardRealWignerFamily_goe {N : ℕ} (hN : 1 ≤ N) :
    ∃ ν : UpperTri N → Measure ℝ,
      IsStandardRealWignerFamily N ν 2
        (fun p ↦ 2 * Real.exp 1 * Real.Gamma ((p : ℝ) + 1)) ∧
      (gaussianMatrixMeasure N).map (gaussianEnsemble 1 N) =
        (Measure.pi ν).map (symmMatrixOfUpper N) :=
  exists_standardRealWignerFamily_of_isStandardWignerMatrix
    gaussianMatrixMeasure (gaussianEnsemble 1)
    (fun M hM ↦ isStandardWignerMatrix_gaussianEnsemble_one M hM)
    (fun M _ ↦ isRealSymmetricEnsemble_gaussianEnsemble_one M)
    hasUniformMoments_gaussianEnsemble_one hN

/-- Componentwise trigonometric interpolation of two independent real Wigner entry-law families. -/
def interpEntryLaw {N : ℕ} (ν₁ ν₂ : UpperTri N → Measure ℝ) (θ : ℝ) (p : UpperTri N) :
    Measure ℝ :=
  ((ν₁ p).prod (ν₂ p)).map (fun xy : ℝ × ℝ ↦ Real.cos θ * xy.1 + Real.sin θ * xy.2)

/-- Definitional expansion of `interpEntryLaw`. -/
theorem interpEntryLaw_def {N : ℕ} (ν₁ ν₂ : UpperTri N → Measure ℝ) (θ : ℝ) (p : UpperTri N) :
    interpEntryLaw ν₁ ν₂ θ p =
      ((ν₁ p).prod (ν₂ p)).map (fun xy : ℝ × ℝ ↦ Real.cos θ * xy.1 + Real.sin θ * xy.2) := by rfl

/-- Real power convexity helper: `|a + b| ^ m ≤ 2 ^ m * (|a| ^ m + |b| ^ m)`. -/
theorem abs_add_pow_le_two_pow (a b : ℝ) (m : ℕ) :
    |a + b| ^ m ≤ 2 ^ m * (|a| ^ m + |b| ^ m) := by
  have hmax : |a + b| ≤ 2 * max |a| |b| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a| |b| := by ring
  calc |a + b| ^ m ≤ (2 * max |a| |b|) ^ m :=
        pow_le_pow_left₀ (abs_nonneg _) hmax m
    _ = 2 ^ m * (max |a| |b|) ^ m := mul_pow _ _ _
    _ ≤ 2 ^ m * (|a| ^ m + |b| ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg a) m]
        · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg b) m]

/-- Trigonometric interpolation `cos θ • H₁ + sin θ • H₂` preserves `IsStandardRealWignerFamily`
with parameters uniform in `θ`, and its matrix law is `(Measure.pi (interpEntryLaw ν₁ ν₂ θ))`
pushed forward by `symmMatrixOfUpper N`. -/
theorem isStandardRealWignerFamily_interp {N : ℕ}
    {ν₁ ν₂ : UpperTri N → Measure ℝ} {c₂₁ c₂₂ : ℝ} {μ₁ μ₂ : ℕ → ℝ}
    (h1 : IsStandardRealWignerFamily N ν₁ c₂₁ μ₁)
    (h2 : IsStandardRealWignerFamily N ν₂ c₂₂ μ₂) (θ : ℝ) :
    IsStandardRealWignerFamily N (interpEntryLaw ν₁ ν₂ θ) (max c₂₁ c₂₂)
      (fun m ↦ 2 ^ m * (μ₁ m + μ₂ m)) ∧
    ((Measure.pi ν₁).prod (Measure.pi ν₂)).map
        (fun xy ↦ (Real.cos θ : ℂ) • symmMatrixOfUpper N xy.1 +
          (Real.sin θ : ℂ) • symmMatrixOfUpper N xy.2) =
      (Measure.pi (interpEntryLaw ν₁ ν₂ θ)).map (symmMatrixOfUpper N) := by
  rcases h1 with ⟨hp1, h01, hoff1, hdiag1, hmom1⟩
  rcases h2 with ⟨hp2, h02, hoff2, hdiag2, hmom2⟩
  let φ : ℝ × ℝ → ℝ := fun xy ↦ Real.cos θ * xy.1 + Real.sin θ * xy.2
  have hφ_meas : Measurable φ :=
    (measurable_fst.const_mul _).add (measurable_snd.const_mul _)
  have hprob_interp : ∀ p, IsProbabilityMeasure (interpEntryLaw ν₁ ν₂ θ p) := fun p ↦ by
    rw [interpEntryLaw_def]; exact inferInstance
  have hvar_eq : ∀ p : UpperTri N, ∫ t, t ^ 2 ∂(interpEntryLaw ν₁ ν₂ θ p) =
      (Real.cos θ) ^ 2 * (∫ t, t ^ 2 ∂(ν₁ p)) + (Real.sin θ) ^ 2 * (∫ t, t ^ 2 ∂(ν₂ p)) := by
    intro p
    rw [interpEntryLaw_def, integral_map (f := fun t : ℝ ↦ t ^ 2) hφ_meas.aemeasurable
      (continuous_pow 2).measurable.aestronglyMeasurable]
    have hi1_sq : Integrable (fun t : ℝ ↦ t ^ 2) (ν₁ p) :=
      ((hmom1 2 (by decide)).2 p).1.integrable_sq
    have hi2_sq : Integrable (fun t : ℝ ↦ t ^ 2) (ν₂ p) :=
      ((hmom2 2 (by decide)).2 p).1.integrable_sq
    have hi1_1 : Integrable (fun t : ℝ ↦ t) (ν₁ p) :=
      ((hmom1 1 le_rfl).2 p).1.integrable (by simp)
    have hi2_1 : Integrable (fun t : ℝ ↦ t) (ν₂ p) :=
      ((hmom2 1 le_rfl).2 p).1.integrable (by simp)
    have hsq1 : Integrable (fun xy : ℝ × ℝ ↦ (Real.cos θ) ^ 2 * xy.1 ^ 2)
        ((ν₁ p).prod (ν₂ p)) :=
      (hi1_sq.comp_fst (ν₂ p)).const_mul ((Real.cos θ) ^ 2)
    have hsq2 : Integrable (fun xy : ℝ × ℝ ↦ (Real.sin θ) ^ 2 * xy.2 ^ 2)
        ((ν₁ p).prod (ν₂ p)) :=
      (hi2_sq.comp_snd (ν₁ p)).const_mul ((Real.sin θ) ^ 2)
    have hcr : Integrable (fun xy : ℝ × ℝ ↦ (2 * Real.cos θ * Real.sin θ) * (xy.1 * xy.2))
        ((ν₁ p).prod (ν₂ p)) :=
      (hi1_1.mul_prod hi2_1).const_mul (2 * Real.cos θ * Real.sin θ)
    have hexp : (fun xy : ℝ × ℝ ↦ (Real.cos θ * xy.1 + Real.sin θ * xy.2) ^ 2) = fun xy ↦
        ((Real.cos θ) ^ 2 * xy.1 ^ 2 + (Real.sin θ) ^ 2 * xy.2 ^ 2) +
          (2 * Real.cos θ * Real.sin θ) * (xy.1 * xy.2) := by
      ext xy; ring
    have hsq12 : Integrable (fun xy : ℝ × ℝ ↦
        (Real.cos θ) ^ 2 * xy.1 ^ 2 + (Real.sin θ) ^ 2 * xy.2 ^ 2) ((ν₁ p).prod (ν₂ p)) :=
      hsq1.add hsq2
    rw [hexp, integral_add hsq12 hcr, integral_add hsq1 hsq2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_fun_fst (f := fun t : ℝ ↦ t ^ 2), integral_fun_snd (f := fun t : ℝ ↦ t ^ 2),
      integral_prod_mul (f := fun t : ℝ ↦ t) (g := fun t : ℝ ↦ t), h01 p, h02 p, probReal_univ,
      probReal_univ]
    simp
  have hfam : IsStandardRealWignerFamily N (interpEntryLaw ν₁ ν₂ θ) (max c₂₁ c₂₂)
      (fun m ↦ 2 ^ m * (μ₁ m + μ₂ m)) := by
    refine ⟨hprob_interp, ?_, ?_, ?_, ?_⟩
    · intro p
      rw [interpEntryLaw_def,
        integral_map (f := fun t : ℝ ↦ t) hφ_meas.aemeasurable aestronglyMeasurable_id]
      have hi1_0 : Integrable (fun t : ℝ ↦ t) (ν₁ p) :=
        ((hmom1 1 le_rfl).2 p).1.integrable (by simp)
      have hi2_0 : Integrable (fun t : ℝ ↦ t) (ν₂ p) :=
        ((hmom2 1 le_rfl).2 p).1.integrable (by simp)
      have hi1 : Integrable (fun xy : ℝ × ℝ ↦ Real.cos θ * xy.1) ((ν₁ p).prod (ν₂ p)) :=
        (hi1_0.comp_fst (ν₂ p)).const_mul (Real.cos θ)
      have hi2 : Integrable (fun xy : ℝ × ℝ ↦ Real.sin θ * xy.2) ((ν₁ p).prod (ν₂ p)) :=
        (hi2_0.comp_snd (ν₁ p)).const_mul (Real.sin θ)
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_fun_fst (f := fun t : ℝ ↦ t), integral_fun_snd (f := fun t : ℝ ↦ t),
        h01 p, h02 p]
      simp
    · intro p hlt
      rw [hvar_eq p, hoff1 p hlt, hoff2 p hlt, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]
    · intro p heq
      rw [hvar_eq p]
      have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hb1 : ∫ t, t ^ 2 ∂(ν₁ p) ≤ max c₂₁ c₂₂ / (N : ℝ) :=
        (hdiag1 p heq).trans (div_le_div_of_nonneg_right (le_max_left _ _) hNpos)
      have hb2 : ∫ t, t ^ 2 ∂(ν₂ p) ≤ max c₂₁ c₂₂ / (N : ℝ) :=
        (hdiag2 p heq).trans (div_le_div_of_nonneg_right (le_max_right _ _) hNpos)
      calc (Real.cos θ) ^ 2 * ∫ t, t ^ 2 ∂(ν₁ p) + (Real.sin θ) ^ 2 * ∫ t, t ^ 2 ∂(ν₂ p)
          ≤ (Real.cos θ) ^ 2 * (max c₂₁ c₂₂ / (N : ℝ)) +
            (Real.sin θ) ^ 2 * (max c₂₁ c₂₂ / (N : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hb1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hb2 (sq_nonneg _))
        _ = ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) * (max c₂₁ c₂₂ / (N : ℝ)) := by ring
        _ = max c₂₁ c₂₂ / (N : ℝ) := by rw [Real.cos_sq_add_sin_sq, one_mul]
    · intro m hm
      obtain ⟨hμ1p, hμ1⟩ := hmom1 m hm
      obtain ⟨hμ2p, hμ2⟩ := hmom2 m hm
      refine ⟨by positivity, fun p ↦ ?_⟩
      have hmem1 : MemLp (fun xy : ℝ × ℝ ↦ Real.cos θ * xy.1) m ((ν₁ p).prod (ν₂ p)) :=
        ((hμ1 p).1.comp_fst (ν₂ p)).const_mul _
      have hmem2 : MemLp (fun xy : ℝ × ℝ ↦ Real.sin θ * xy.2) m ((ν₁ p).prod (ν₂ p)) :=
        ((hμ2 p).1.comp_snd (ν₁ p)).const_mul _
      have hmemφ : MemLp φ m ((ν₁ p).prod (ν₂ p)) := hmem1.add hmem2
      refine ⟨(memLp_map_measure_iff aestronglyMeasurable_id
          hφ_meas.aemeasurable).mpr hmemφ, ?_⟩
      have hpow_meas : Measurable (fun t : ℝ ↦ |Real.sqrt N * t| ^ m) :=
        ((continuous_abs.comp (continuous_const.mul continuous_id)).pow m).measurable
      rw [interpEntryLaw_def, integral_map (f := fun t : ℝ ↦ |Real.sqrt N * t| ^ m)
        hφ_meas.aemeasurable hpow_meas.aestronglyMeasurable]
      have hpt : ∀ xy : ℝ × ℝ, |Real.sqrt N * φ xy| ^ m ≤
          2 ^ m * (|Real.sqrt N * xy.1| ^ m + |Real.sqrt N * xy.2| ^ m) := fun xy ↦ by
        have hrew : Real.sqrt N * φ xy =
            Real.cos θ * (Real.sqrt N * xy.1) + Real.sin θ * (Real.sqrt N * xy.2) := by
          dsimp only [φ]; ring
        rw [hrew]
        refine (abs_add_pow_le_two_pow _ _ m).trans ?_
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · rw [abs_mul, mul_pow]
          exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _)
            (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
        · rw [abs_mul, mul_pow]
          exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg _) _)
            (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ))
      have hint_lhs : Integrable (fun xy : ℝ × ℝ ↦ |Real.sqrt N * φ xy| ^ m)
          ((ν₁ p).prod (ν₂ p)) := by
        simpa [Real.norm_eq_abs] using
          (hmemφ.const_mul (Real.sqrt N)).integrable_norm_pow (by omega)
      have hi_a : Integrable (fun xy : ℝ × ℝ ↦ |Real.sqrt N * xy.1| ^ m)
          ((ν₁ p).prod (ν₂ p)) := by
        simpa [Real.norm_eq_abs] using
          (((hμ1 p).1.comp_fst (ν₂ p)).const_mul (Real.sqrt N)).integrable_norm_pow (by omega)
      have hi_b : Integrable (fun xy : ℝ × ℝ ↦ |Real.sqrt N * xy.2| ^ m)
          ((ν₁ p).prod (ν₂ p)) := by
        simpa [Real.norm_eq_abs] using
          (((hμ2 p).1.comp_snd (ν₁ p)).const_mul (Real.sqrt N)).integrable_norm_pow (by omega)
      calc ∫ xy, |Real.sqrt N * φ xy| ^ m ∂((ν₁ p).prod (ν₂ p))
          ≤ ∫ xy, 2 ^ m * (|Real.sqrt N * xy.1| ^ m + |Real.sqrt N * xy.2| ^ m)
              ∂((ν₁ p).prod (ν₂ p)) :=
            integral_mono hint_lhs ((hi_a.add hi_b).const_mul _) hpt
        _ = 2 ^ m * ((∫ t, |Real.sqrt N * t| ^ m ∂(ν₁ p)) +
              (∫ t, |Real.sqrt N * t| ^ m ∂(ν₂ p))) := by
            rw [integral_const_mul, integral_add hi_a hi_b,
              integral_fun_fst (f := fun t : ℝ ↦ |Real.sqrt N * t| ^ m),
              integral_fun_snd (f := fun t : ℝ ↦ |Real.sqrt N * t| ^ m),
              probReal_univ, probReal_univ]
            simp
        _ ≤ 2 ^ m * (μ₁ m + μ₂ m) :=
            mul_le_mul_of_nonneg_left (add_le_add (hμ1 p).2 (hμ2 p).2) (by positivity)
  refine ⟨hfam, ?_⟩
  let combine : (UpperTri N → ℝ) × (UpperTri N → ℝ) → (UpperTri N → ℝ) :=
    fun xy p ↦ φ (xy.1 p, xy.2 p)
  have hcomb_meas : Measurable combine := Measurable.of_eval fun p ↦
    hφ_meas.comp (((measurable_pi_apply p).comp measurable_fst).prodMk
      ((measurable_pi_apply p).comp measurable_snd))
  have hcomp_eq : (fun xy : (UpperTri N → ℝ) × (UpperTri N → ℝ) ↦
      (Real.cos θ : ℂ) • symmMatrixOfUpper N xy.1 +
        (Real.sin θ : ℂ) • symmMatrixOfUpper N xy.2) =
      symmMatrixOfUpper N ∘ combine := by
    ext xy i j
    simp [combine, φ, symmMatrixOfUpper_def]
  rw [hcomp_eq, ← Measure.map_map (measurable_symmMatrixOfUpper N) hcomb_meas]
  congr 1
  let e : (UpperTri N → ℝ × ℝ) ≃ᵐ (UpperTri N → ℝ) × (UpperTri N → ℝ) :=
    { toFun := fun z ↦ (fun p ↦ (z p).1, fun p ↦ (z p).2)
      invFun := fun xy p ↦ (xy.1 p, xy.2 p)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      measurable_toFun :=
        (Measurable.of_eval fun p ↦ measurable_fst.comp (measurable_pi_apply p)).prodMk
          (Measurable.of_eval fun p ↦ measurable_snd.comp (measurable_pi_apply p))
      measurable_invFun := Measurable.of_eval fun p ↦
        ((measurable_pi_apply p).comp measurable_fst).prodMk
          ((measurable_pi_apply p).comp measurable_snd) }
  let Pprod : Measure (UpperTri N → ℝ × ℝ) := Measure.pi fun p ↦ (ν₁ p).prod (ν₂ p)
  let M : Measure ((UpperTri N → ℝ) × (UpperTri N → ℝ)) := Pprod.map e
  have hpi_scale : ∀ (ν : UpperTri N → Measure ℝ) [∀ p, IsProbabilityMeasure (ν p)]
      (Q : Measure (UpperTri N → ℝ)) (c : ℝ≥0∞), c ≠ ⊤ →
      (∀ s : UpperTri N → Set ℝ, (∀ p, MeasurableSet (s p)) →
        Q (Set.univ.pi s) = c * ∏ p, ν p (s p)) →
      ∀ A : Set (UpperTri N → ℝ), MeasurableSet A → Q A = c * Measure.pi ν A := by
    intro ν _ Q c hc_top hQ A _
    by_cases hc0 : c = 0
    · subst hc0
      have hQuniv : Q Set.univ = 0 := by
        have h := hQ (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
        simpa [Set.pi_univ] using h
      have hQA : Q A = 0 :=
        le_antisymm ((measure_mono (Set.subset_univ A)).trans hQuniv.le) zero_le
      simp [hQA]
    · have hsmul : c⁻¹ • Q = Measure.pi ν := by
        refine (Measure.pi_eq fun s hs ↦ ?_).symm
        rw [smul_apply, smul_eq_mul, hQ s hs, ← mul_assoc,
          ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
      have hQA := congrArg (fun μ : Measure (UpperTri N → ℝ) ↦ μ A) hsmul
      rw [smul_apply, smul_eq_mul] at hQA
      calc Q A = c * (c⁻¹ * Q A) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
        _ = c * Measure.pi ν A := by rw [hQA]
  have hM_rect : ∀ (s : UpperTri N → Set ℝ), (∀ p, MeasurableSet (s p)) →
      ∀ B : Set (UpperTri N → ℝ), MeasurableSet B →
        M (Set.univ.pi s ×ˢ B) = (∏ p, ν₁ p (s p)) * Measure.pi ν₂ B := by
    intro s hs B hB
    let Q₁ : Measure (UpperTri N → ℝ) := (M.restrict (Set.univ.pi s ×ˢ Set.univ)).map Prod.snd
    have hQ₁_apply : ∀ E : Set (UpperTri N → ℝ), MeasurableSet E →
        Q₁ E = M (Set.univ.pi s ×ˢ E) := fun E hE ↦ by
      rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE)]
      congr 1; ext ⟨x, y⟩; simp [and_comm]
    have hc_top : (∏ p, ν₁ p (s p)) ≠ ⊤ := by
      rw [← Measure.pi_pi ν₁ s]; exact measure_ne_top _ _
    rw [← hQ₁_apply B hB]
    refine hpi_scale ν₂ Q₁ (∏ p, ν₁ p (s p)) hc_top (fun t ht ↦ ?_) B hB
    rw [hQ₁_apply (Set.univ.pi t) (.univ_pi ht),
      Measure.map_apply e.measurable ((MeasurableSet.univ_pi hs).prod (.univ_pi ht))]
    have hpre : e ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) = Set.univ.pi fun p ↦ s p ×ˢ t p := by
      ext z; simp [e, Set.mem_pi, forall_and]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.prod_prod]
    exact Finset.prod_mul_distrib
  have hM_eq : M = (Measure.pi ν₁).prod (Measure.pi ν₂) := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    let Q₂ : Measure (UpperTri N → ℝ) := (M.restrict (Set.univ ×ˢ B)).map Prod.fst
    have hQ₂_apply : ∀ E : Set (UpperTri N → ℝ), MeasurableSet E →
        Q₂ E = M (E ×ˢ B) := fun E hE ↦ by
      rw [Measure.map_apply measurable_fst hE, Measure.restrict_apply (measurable_fst hE)]
      congr 1; ext ⟨x, y⟩; simp
    rw [← hQ₂_apply A hA, mul_comm]
    refine hpi_scale ν₁ Q₂ (Measure.pi ν₂ B) (measure_ne_top _ _) (fun s hs ↦ ?_) A hA
    rw [hQ₂_apply (Set.univ.pi s) (.univ_pi hs), hM_rect s hs B hB, mul_comm]
  rw [← hM_eq, Measure.map_map hcomb_meas e.measurable]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (hcomb_meas.comp e.measurable) (.univ_pi hs)]
  have hpre : (combine ∘ e) ⁻¹' Set.univ.pi s = Set.univ.pi fun p ↦ φ ⁻¹' s p := by
    ext z; simp [combine, e, Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [interpEntryLaw_def, Measure.map_apply hφ_meas (hs p)]

/-! ### Section 2: Elementary `L^{2q}` Linear Large Deviation Inequality -/

/-- Pushing forward a finite product measure by coordinatewise measurable maps gives the product of
the pushed-forward coordinate measures. -/
theorem measure_pi_map_comp {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ a, IsProbabilityMeasure (ν a)] (g : ι → ℝ → ℝ) (hg : ∀ a, Measurable (g a)) :
    (Measure.pi ν).map (fun x a ↦ g a (x a)) = Measure.pi (fun a ↦ (ν a).map (g a)) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun x : ι → ℝ ↦ fun a ↦ g a (x a)) :=
    Measurable.of_eval fun a ↦ (hg a).comp (measurable_pi_apply a)
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  have hpre : (fun x : ι → ℝ ↦ fun a ↦ g a (x a)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun a ↦ g a ⁻¹' s a := by
    ext x; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun a _ ↦ (Measure.map_apply (hg a) (hs a)).symm

/-- Elementary `ℓ^n ≤ ℓ^2` bound for `n ≥ 2`: `∑ a, |b a| ^ n ≤ (√(∑ a, b a ^ 2)) ^ n`. -/
private lemma sum_abs_pow_le_sqrt_sum_sq_pow {ι : Type*} [Fintype ι] (b : ι → ℝ)
    {n : ℕ} (hn : 2 ≤ n) :
    ∑ a : ι, |b a| ^ n ≤ (Real.sqrt (∑ a : ι, b a ^ 2)) ^ n := by
  set S₂ : ℝ := ∑ a : ι, b a ^ 2
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have habs_le : ∀ a : ι, |b a| ≤ Real.sqrt S₂ := fun a ↦ by
    have hsq : |b a| ^ 2 ≤ S₂ := by
      rw [sq_abs]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    exact (Real.sqrt_sq (abs_nonneg _)).symm ▸ Real.sqrt_le_sqrt hsq
  have hsplit : n = (n - 2) + 2 := (Nat.sub_add_cancel hn).symm
  calc ∑ a : ι, |b a| ^ n
      = ∑ a : ι, |b a| ^ (n - 2) * b a ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
          conv_lhs => rw [hsplit, pow_add, sq_abs]
    _ ≤ ∑ a : ι, (Real.sqrt S₂) ^ (n - 2) * b a ^ 2 := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (habs_le a) _) (sq_nonneg _)
    _ = (Real.sqrt S₂) ^ (n - 2) * S₂ := (Finset.mul_sum _ _ _).symm
    _ = (Real.sqrt S₂) ^ (n - 2) * (Real.sqrt S₂) ^ 2 := by rw [Real.sq_sqrt hS₂_nn]
    _ = (Real.sqrt S₂) ^ n := by rw [← pow_add, ← hsplit]

/-- Explicit constant for the real `L^{2q}` linear large deviation inequality. -/
def linearLDIConst (q : ℕ) (B : ℝ) : ℝ := ((q + 1 : ℕ) : ℝ) ^ (2 * q + 1) * B ^ q

/-- Definitional expansion of `linearLDIConst`. -/
theorem linearLDIConst_def (q : ℕ) (B : ℝ) :
    linearLDIConst q B = ((q + 1 : ℕ) : ℝ) ^ (2 * q + 1) * B ^ q := by rfl

/-- Positivity of `linearLDIConst`. -/
theorem linearLDIConst_pos (q : ℕ) {B : ℝ} (hB : 0 < B) : 0 < linearLDIConst q B := by
  rw [linearLDIConst_def]; positivity

/-- Explicit constant for the complex `L^{2q}` linear large deviation inequality. -/
def linearComplexLDIConst (q : ℕ) (B : ℝ) : ℝ := 2 ^ (q + 1) * linearLDIConst q B

/-- Definitional expansion of `linearComplexLDIConst`. -/
theorem linearComplexLDIConst_def (q : ℕ) (B : ℝ) :
    linearComplexLDIConst q B = 2 ^ (q + 1) * linearLDIConst q B := by rfl

/-- Positivity of `linearComplexLDIConst`. -/
theorem linearComplexLDIConst_pos (q : ℕ) {B : ℝ} (hB : 0 < B) :
    0 < linearComplexLDIConst q B := by
  rw [linearComplexLDIConst_def]; exact mul_pos (by positivity) (linearLDIConst_pos q hB)

/-- Helper: integrability of coordinate power `t ↦ t ^ m` from `MemLp id m ν`. -/
private lemma integrable_pow_of_memLp {ν : Measure ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hmem : MemLp id m ν) : Integrable (fun t : ℝ ↦ t ^ m) ν := by
  have hnorm : Integrable (fun t : ℝ ↦ ‖t‖ ^ m) ν := hmem.integrable_norm_pow (by omega)
  refine hnorm.mono' (continuous_pow m).measurable.aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_pow]

/-- **Real `L^{2q}` linear large deviation inequality** on a finite product space `Measure.pi ν`:
if each coordinate has mean `0` and `m`-th absolute moment at most `B ≥ 1` for `1 ≤ m ≤ 2q`, then
`∫ (∑ a, b a * x a)^(2q) ≤ linearLDIConst q B * (∑ a, b a ^ 2) ^ q`. -/
theorem integral_pow_two_mul_sum_le_real {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)] {q : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hzero : ∀ a, ∫ t, t ∂(ν a) = 0)
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * q → ∀ a : ι,
      MemLp id m (ν a) ∧ ∫ t, |t| ^ m ∂(ν a) ≤ B)
    (b : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ (∑ a : ι, b a * x a) ^ (2 * q)) (Measure.pi ν) ∧
    ∫ x : ι → ℝ, (∑ a : ι, b a * x a) ^ (2 * q) ∂(Measure.pi ν) ≤
      linearLDIConst q B * (∑ a : ι, b a ^ 2) ^ q := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨by simp, ?_⟩
    simp [linearLDIConst_def, probReal_univ]
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let cnt : (Fin (2 * q) → ι) → ι → ℕ := fun f a ↦ (Finset.univ.filter fun r ↦ f r = a).card
  have hcnt_sum : ∀ f : Fin (2 * q) → ι, ∑ a : ι, cnt f a = 2 * q := fun f ↦ by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    simpa [cnt] using hcard.symm
  have hcnt_le : ∀ (f : Fin (2 * q) → ι) (a : ι), cnt f a ≤ 2 * q := fun f a ↦ by
    rw [← hcnt_sum f]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  have hprod_fib : ∀ (f : Fin (2 * q) → ι) (g : ι → ℝ),
      ∏ r : Fin (2 * q), g (f r) = ∏ a : ι, g a ^ cnt f a := fun f g ↦ by
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hcongr : ∏ r ∈ Finset.univ.filter (fun r ↦ f r = a), g (f r) =
        ∏ _ ∈ Finset.univ.filter (fun r ↦ f r = a), g a :=
      Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
    rw [hcongr, Finset.prod_const]
  have hexpand : ∀ x : ι → ℝ, (∑ a : ι, b a * x a) ^ (2 * q) =
      ∑ f : Fin (2 * q) → ι, (∏ a : ι, b a ^ cnt f a) * (∏ a : ι, x a ^ cnt f a) := fun x ↦ by
    calc (∑ a : ι, b a * x a) ^ (2 * q)
        = ∏ _ : Fin (2 * q), ∑ a : ι, b a * x a := by simp
      _ = ∑ f : Fin (2 * q) → ι, ∏ r : Fin (2 * q), (b (f r) * x (f r)) := Fintype.prod_sum _
      _ = ∑ f : Fin (2 * q) → ι, (∏ r : Fin (2 * q), b (f r)) * (∏ r : Fin (2 * q), x (f r)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
      _ = ∑ f : Fin (2 * q) → ι, (∏ a : ι, b a ^ cnt f a) * (∏ a : ι, x a ^ cnt f a) :=
          Finset.sum_congr rfl fun f _ ↦ by rw [hprod_fib f b, hprod_fib f x]
  have hterm_int : ∀ f : Fin (2 * q) → ι,
      Integrable (fun x : ι → ℝ ↦ (∏ a : ι, b a ^ cnt f a) * (∏ a : ι, x a ^ cnt f a))
        (Measure.pi ν) := fun f ↦ by
    refine Integrable.const_mul
      (Integrable.fintype_prod (f := fun a (t : ℝ) ↦ t ^ cnt f a) fun a ↦ ?_) _
    rcases Nat.eq_zero_or_pos (cnt f a) with h0 | hpos
    · have hconst : (fun t : ℝ ↦ t ^ cnt f a) = fun _ ↦ (1 : ℝ) := by ext; simp [h0]
      rw [hconst]; exact integrable_const 1
    · exact integrable_pow_of_memLp hpos (hmom (cnt f a) hpos (hcnt_le f a) a).1
  have hint_all : Integrable (fun x : ι → ℝ ↦ (∑ a : ι, b a * x a) ^ (2 * q)) (Measure.pi ν) := by
    simp_rw [hexpand]
    exact integrable_finsetSum _ fun f _ ↦ hterm_int f
  refine ⟨hint_all, ?_⟩
  let Good : Finset (Fin (2 * q) → ι) := Finset.univ.filter fun f ↦ ∀ a : ι, cnt f a ≠ 1
  have hint_eq : ∫ x : ι → ℝ, (∑ a : ι, b a * x a) ^ (2 * q) ∂(Measure.pi ν) =
      ∑ f ∈ Good, (∏ a : ι, b a ^ cnt f a) * (∏ a : ι, ∫ t, t ^ cnt f a ∂(ν a)) := by
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun f _ ↦ hterm_int f]
    have hrewrite : ∀ f : Fin (2 * q) → ι,
        ∫ x : ι → ℝ, (∏ a : ι, b a ^ cnt f a) * (∏ a : ι, x a ^ cnt f a) ∂(Measure.pi ν) =
          (∏ a : ι, b a ^ cnt f a) * (∏ a : ι, ∫ t, t ^ cnt f a ∂(ν a)) := fun f ↦ by
      rw [integral_const_mul,
        integral_fintype_prod_eq_prod (f := fun a (t : ℝ) ↦ t ^ cnt f a)]
    simp_rw [hrewrite]
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun g : Fin (2 * q) → ι ↦ ∀ a : ι, cnt g a ≠ 1) Finset.univ)]
    intro f _ hfnot
    have h1 : ∃ a : ι, cnt f a = 1 := by
      have hfnot' : f ∉ Finset.univ.filter fun g : Fin (2 * q) → ι ↦ ∀ a : ι, cnt g a ≠ 1 := hfnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hfnot'
      exact hfnot'
    obtain ⟨a₀, ha₀⟩ := h1
    have hprod0 : ∏ a : ι, ∫ t, t ^ cnt f a ∂(ν a) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
      simpa [ha₀] using hzero a₀
    rw [hprod0, mul_zero]
  have hmom_good : ∀ f ∈ Good, |∏ a : ι, ∫ t, t ^ cnt f a ∂(ν a)| ≤ B ^ q := by
    intro f hf
    have hgood : ∀ a : ι, cnt f a ≠ 1 := (Finset.mem_filter.mp hf).2
    let S : Finset ι := Finset.univ.filter fun a : ι ↦ 0 < cnt f a
    have hge2 : ∀ a ∈ S, 2 ≤ cnt f a := fun a ha ↦ by
      have hpos := (Finset.mem_filter.mp ha).2
      have hne := hgood a
      omega
    have hScard : S.card ≤ q := by
      have h1 : 2 * S.card ≤ ∑ a ∈ S, cnt f a := by
        calc 2 * S.card = ∑ _ ∈ S, 2 := by simp [mul_comm]
          _ ≤ ∑ a ∈ S, cnt f a := Finset.sum_le_sum hge2
      have h2 : ∑ a ∈ S, cnt f a ≤ 2 * q := by
        rw [← hcnt_sum f]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega
    have hprod_S : ∏ a : ι, |∫ t, t ^ cnt f a ∂(ν a)| =
        ∏ a ∈ S, |∫ t, t ^ cnt f a ∂(ν a)| := by
      symm
      refine Finset.prod_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
      have h0 : cnt f a = 0 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Nat.le_zero] at haS
        exact haS
      simp [h0, probReal_univ]
    rw [Finset.abs_prod, hprod_S]
    calc ∏ a ∈ S, |∫ t, t ^ cnt f a ∂(ν a)|
        ≤ ∏ _ ∈ S, B := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a ha ↦ by
          have hpos := (Finset.mem_filter.mp ha).2
          have h1 : |∫ t, t ^ cnt f a ∂(ν a)| ≤ ∫ t, |t| ^ cnt f a ∂(ν a) := by
            have := norm_integral_le_integral_norm (f := fun t : ℝ ↦ t ^ cnt f a) (μ := ν a)
            simpa [Real.norm_eq_abs, abs_pow] using this
          exact h1.trans (hmom (cnt f a) hpos (hcnt_le f a) a).2
      _ = B ^ S.card := Finset.prod_const B
      _ ≤ B ^ q := pow_le_pow_right₀ hB hScard
  have hstep1 : ∫ x : ι → ℝ, (∑ a : ι, b a * x a) ^ (2 * q) ∂(Measure.pi ν) ≤
      B ^ q * ∑ f ∈ Good, ∏ r : Fin (2 * q), |b (f r)| := by
    rw [hint_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    have h1 := le_abs_self ((∏ a : ι, b a ^ cnt f a) * (∏ a : ι, ∫ t, t ^ cnt f a ∂(ν a)))
    rw [abs_mul, Finset.abs_prod] at h1
    have hprod_b : ∏ a : ι, |b a ^ cnt f a| = ∏ r : Fin (2 * q), |b (f r)| := by
      simp_rw [abs_pow]
      exact (hprod_fib f (fun a ↦ |b a|)).symm
    rw [hprod_b] at h1
    calc (∏ a : ι, b a ^ cnt f a) * (∏ a : ι, ∫ t, t ^ cnt f a ∂(ν a))
        ≤ (∏ r : Fin (2 * q), |b (f r)|) * |∏ a : ι, ∫ t, t ^ cnt f a ∂(ν a)| := h1
      _ ≤ (∏ r : Fin (2 * q), |b (f r)|) * B ^ q :=
          mul_le_mul_of_nonneg_left (hmom_good f hf)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      _ = B ^ q * ∏ r : Fin (2 * q), |b (f r)| := mul_comm _ _
  let SurjPat (k : ℕ) : Finset (Fin (2 * q) → Fin k) :=
    Finset.univ.filter fun π ↦ ∀ j : Fin k, 2 ≤ (Finset.univ.filter fun r ↦ π r = j).card
  have hcover : ∑ f ∈ Good, ∏ r : Fin (2 * q), |b (f r)| ≤
      ∑ k ∈ Finset.Icc 1 q, ∑ π ∈ SurjPat k,
        ∑ g : Fin k → ι, ∏ r : Fin (2 * q), |b (g (π r))| := by
    have hex_pat : ∀ f ∈ Good, ∃ k ∈ Finset.Icc 1 q, ∃ π ∈ SurjPat k,
        ∃ g : Fin k → ι, g ∘ π = f := by
      intro f hf
      have hgood : ∀ a : ι, cnt f a ≠ 1 := (Finset.mem_filter.mp hf).2
      let S : Finset ι := Finset.univ.filter fun a : ι ↦ 0 < cnt f a
      have hge2 : ∀ a ∈ S, 2 ≤ cnt f a := fun a ha ↦ by
        have hpos := (Finset.mem_filter.mp ha).2; have hne := hgood a; omega
      have hk_pos : 1 ≤ S.card := by
        have hmem : f ⟨0, by omega⟩ ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, cnt]
          exact Finset.card_pos.mpr ⟨⟨0, by omega⟩, by simp⟩
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      have hk_le : S.card ≤ q := by
        have h1 : 2 * S.card ≤ ∑ a ∈ S, cnt f a := by
          calc 2 * S.card = ∑ _ ∈ S, 2 := by simp [mul_comm]
            _ ≤ ∑ a ∈ S, cnt f a := Finset.sum_le_sum hge2
        have h2 : ∑ a ∈ S, cnt f a ≤ 2 * q := by
          rw [← hcnt_sum f]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        omega
      let e : {a // a ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      have hfS : ∀ r : Fin (2 * q), f r ∈ S := fun r ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, cnt]
        exact Finset.card_pos.mpr ⟨r, by simp⟩
      let π : Fin (2 * q) → Fin S.card := fun r ↦ e ⟨f r, hfS r⟩
      let g : Fin S.card → ι := fun j ↦ (e.symm j).val
      refine ⟨S.card, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, π, ?_, g, ?_⟩
      · simp only [SurjPat, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        have hfilt : (Finset.univ.filter fun r ↦ π r = j) =
            (Finset.univ.filter fun r ↦ f r = (e.symm j).val) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, π]
          constructor
          · intro h; have := congrArg (fun x ↦ (e.symm x).val) h; simpa using this
          · intro h
            have hsub : (⟨f r, hfS r⟩ : {a // a ∈ S}) = e.symm j := Subtype.ext h
            rw [hsub, Equiv.apply_symm_apply]
        rw [hfilt]
        exact hge2 (e.symm j).val (e.symm j).property
      · ext r; simp [g, π]
    let T := Σ k : Finset.Icc 1 q, {π // π ∈ SurjPat k.val} × (Fin k.val → ι)
    let evalT : T → (Fin (2 * q) → ι) := fun t ↦ t.2.2 ∘ t.2.1.val
    have hsurj : ∀ f ∈ Good, ∃ t : T, evalT t = f := fun f hf ↦ by
      obtain ⟨k, hk, π, hπ, g, hg⟩ := hex_pat f hf
      exact ⟨⟨⟨k, hk⟩, ⟨π, hπ⟩, g⟩, hg⟩
    have hsum_T : ∑ f ∈ Good, ∏ r : Fin (2 * q), |b (f r)| ≤
        ∑ t : T, ∏ r : Fin (2 * q), |b (evalT t r)| := by
      let pick : {f // f ∈ Good} → T := fun f ↦ (hsurj f.val f.property).choose
      have hpick_eq : ∀ f : {f // f ∈ Good}, evalT (pick f) = f.val :=
        fun f ↦ (hsurj f.val f.property).choose_spec
      have hpick_inj : Function.Injective pick := fun f₁ f₂ h ↦ Subtype.ext <| by
        rw [← hpick_eq f₁, ← hpick_eq f₂, h]
      calc ∑ f ∈ Good, ∏ r : Fin (2 * q), |b (f r)|
          = ∑ f : {f // f ∈ Good}, ∏ r : Fin (2 * q), |b (evalT (pick f) r)| := by
            rw [← Finset.sum_attach Good]; exact Finset.sum_congr rfl fun f _ ↦ by rw [hpick_eq f]
        _ = ∑ t ∈ Finset.univ.image pick, ∏ r : Fin (2 * q), |b (evalT t r)| :=
            (Finset.sum_image (f := fun t : T ↦ ∏ r : Fin (2 * q), |b (evalT t r)|)
              fun _ _ _ _ h ↦ hpick_inj h).symm
        _ ≤ ∑ t : T, ∏ r : Fin (2 * q), |b (evalT t r)| :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    refine hsum_T.trans (le_of_eq ?_)
    rw [Fintype.sum_sigma, ← Finset.sum_attach (Finset.Icc 1 q)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_attach (SurjPat k.val)]
    rfl
  have hinner : ∀ (k : ℕ) (π : Fin (2 * q) → Fin k), π ∈ SurjPat k →
      ∑ g : Fin k → ι, ∏ r : Fin (2 * q), |b (g (π r))| ≤ (∑ a : ι, b a ^ 2) ^ q := by
    intro k π hπ
    have hge2 : ∀ j : Fin k, 2 ≤ (Finset.univ.filter fun r ↦ π r = j).card :=
      (Finset.mem_filter.mp hπ).2
    let c : Fin k → ℕ := fun j ↦ (Finset.univ.filter fun r ↦ π r = j).card
    have hc_sum : ∑ j : Fin k, c j = 2 * q := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := π) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      simpa [c] using hcard.symm
    have hprod_g : ∀ g : Fin k → ι,
        ∏ r : Fin (2 * q), |b (g (π r))| = ∏ j : Fin k, |b (g j)| ^ c j := fun g ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (g := π) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hcongr : ∏ r ∈ Finset.univ.filter (fun r ↦ π r = j), |b (g (π r))| =
          ∏ _ ∈ Finset.univ.filter (fun r ↦ π r = j), |b (g j)| :=
        Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [hcongr, Finset.prod_const]
    have hS₂_nn : 0 ≤ ∑ a : ι, b a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ∑ g : Fin k → ι, ∏ r : Fin (2 * q), |b (g (π r))|
        = ∑ g : Fin k → ι, ∏ j : Fin k, |b (g j)| ^ c j :=
            Finset.sum_congr rfl fun g _ ↦ hprod_g g
      _ = ∏ j : Fin k, ∑ a : ι, |b a| ^ c j := (Fintype.prod_sum fun j a ↦ |b a| ^ c j).symm
      _ ≤ ∏ j : Fin k, (Real.sqrt (∑ a : ι, b a ^ 2)) ^ c j :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
              fun j _ ↦ sum_abs_pow_le_sqrt_sum_sq_pow b (hge2 j)
      _ = (Real.sqrt (∑ a : ι, b a ^ 2)) ^ (∑ j : Fin k, c j) :=
            Finset.prod_pow_eq_pow_sum _ _ _
      _ = (Real.sqrt (∑ a : ι, b a ^ 2)) ^ (2 * q) := by rw [hc_sum]
      _ = (∑ a : ι, b a ^ 2) ^ q := by rw [pow_mul, Real.sq_sqrt hS₂_nn]
  have hcount : ∑ k ∈ Finset.Icc 1 q, ((SurjPat k).card : ℝ) ≤
      ((q + 1 : ℕ) : ℝ) ^ (2 * q + 1) := by
    calc ∑ k ∈ Finset.Icc 1 q, ((SurjPat k).card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 q, ((k : ℝ) ^ (2 * q)) := Finset.sum_le_sum fun k _ ↦ by
            have hle : (SurjPat k).card ≤ Fintype.card (Fin (2 * q) → Fin k) :=
              Finset.card_le_univ _
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
            exact_mod_cast hle
      _ ≤ ∑ _ ∈ Finset.Icc 1 q, ((q + 1 : ℕ) : ℝ) ^ (2 * q) :=
            Finset.sum_le_sum fun k hk ↦ by
              have hkq : (k : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
                have := (Finset.mem_Icc.mp hk).2; exact_mod_cast (this.trans (Nat.le_succ q))
              exact pow_le_pow_left₀ (Nat.cast_nonneg k) hkq _
      _ = (q : ℝ) * ((q + 1 : ℕ) : ℝ) ^ (2 * q) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ^ (2 * q) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ q) (by positivity)
      _ = ((q + 1 : ℕ) : ℝ) ^ (2 * q + 1) := by rw [pow_succ']
  have hS₂_nn : 0 ≤ (∑ a : ι, b a ^ 2) ^ q :=
    pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q
  have hgood_bd : ∑ f ∈ Good, ∏ r : Fin (2 * q), |b (f r)| ≤
      ((q + 1 : ℕ) : ℝ) ^ (2 * q + 1) * (∑ a : ι, b a ^ 2) ^ q := by
    calc ∑ f ∈ Good, ∏ r : Fin (2 * q), |b (f r)|
        ≤ ∑ k ∈ Finset.Icc 1 q, ∑ π ∈ SurjPat k,
            ∑ g : Fin k → ι, ∏ r : Fin (2 * q), |b (g (π r))| := hcover
      _ ≤ ∑ k ∈ Finset.Icc 1 q, ∑ _ ∈ SurjPat k, (∑ a : ι, b a ^ 2) ^ q :=
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun π hπ ↦ hinner k π hπ
      _ = (∑ k ∈ Finset.Icc 1 q, ((SurjPat k).card : ℝ)) * (∑ a : ι, b a ^ 2) ^ q := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      _ ≤ ((q + 1 : ℕ) : ℝ) ^ (2 * q + 1) * (∑ a : ι, b a ^ 2) ^ q :=
            mul_le_mul_of_nonneg_right hcount hS₂_nn
  calc ∫ x : ι → ℝ, (∑ a : ι, b a * x a) ^ (2 * q) ∂(Measure.pi ν)
      ≤ B ^ q * ∑ f ∈ Good, ∏ r : Fin (2 * q), |b (f r)| := hstep1
    _ ≤ B ^ q * (((q + 1 : ℕ) : ℝ) ^ (2 * q + 1) * (∑ a : ι, b a ^ 2) ^ q) :=
          mul_le_mul_of_nonneg_left hgood_bd (by positivity)
    _ = linearLDIConst q B * (∑ a : ι, b a ^ 2) ^ q := by rw [linearLDIConst_def]; ring

/-- **Complex `L^{2q}` linear large deviation inequality** on a finite product space `Measure.pi ν`:
`∫ ‖∑ a, b a * (x a : ℂ)‖^(2q) ≤ linearComplexLDIConst q B * (∑ a, ‖b a‖ ^ 2) ^ q`. -/
theorem integral_norm_pow_two_mul_sum_le {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)] {q : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (hzero : ∀ a, ∫ t, t ∂(ν a) = 0)
    (hmom : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * q → ∀ a : ι,
      MemLp id m (ν a) ∧ ∫ t, |t| ^ m ∂(ν a) ≤ B)
    (b : ι → ℂ) :
    Integrable (fun x : ι → ℝ ↦ ‖∑ a : ι, b a * (x a : ℂ)‖ ^ (2 * q)) (Measure.pi ν) ∧
    ∫ x : ι → ℝ, ‖∑ a : ι, b a * (x a : ℂ)‖ ^ (2 * q) ∂(Measure.pi ν) ≤
      linearComplexLDIConst q B * (∑ a : ι, ‖b a‖ ^ 2) ^ q := by
  have hre := integral_pow_two_mul_sum_le_real hB hzero hmom (fun a ↦ (b a).re)
  have him := integral_pow_two_mul_sum_le_real hB hzero hmom (fun a ↦ (b a).im)
  have hpt : ∀ x : ι → ℝ, ‖∑ a : ι, b a * (x a : ℂ)‖ ^ (2 * q) ≤
      2 ^ q * ((∑ a : ι, (b a).re * x a) ^ (2 * q) + (∑ a : ι, (b a).im * x a) ^ (2 * q)) := by
    intro x
    set z : ℂ := ∑ a : ι, b a * (x a : ℂ)
    have hzr : z.re = ∑ a : ι, (b a).re * x a := by simp [z, Complex.re_sum]
    have hzi : z.im = ∑ a : ι, (b a).im * x a := by simp [z, Complex.im_sum]
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [pow_mul, hsq]
    have hle : z.re ^ 2 + z.im ^ 2 ≤ 2 * max (z.re ^ 2) (z.im ^ 2) := by
      linarith [le_max_left (z.re ^ 2) (z.im ^ 2), le_max_right (z.re ^ 2) (z.im ^ 2)]
    calc (z.re ^ 2 + z.im ^ 2) ^ q
        ≤ (2 * max (z.re ^ 2) (z.im ^ 2)) ^ q := pow_le_pow_left₀ (by positivity) hle q
      _ = 2 ^ q * (max (z.re ^ 2) (z.im ^ 2)) ^ q := mul_pow _ _ _
      _ ≤ 2 ^ q * ((z.re ^ 2) ^ q + (z.im ^ 2) ^ q) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total (z.re ^ 2) (z.im ^ 2) with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (sq_nonneg z.re) q]
          · rw [max_eq_left h]; linarith [pow_nonneg (sq_nonneg z.im) q]
      _ = 2 ^ q * ((∑ a : ι, (b a).re * x a) ^ (2 * q) +
            (∑ a : ι, (b a).im * x a) ^ (2 * q)) := by
          rw [← pow_mul, ← pow_mul, hzr, hzi]
  have hmeas : Measurable (fun x : ι → ℝ ↦ ‖∑ a : ι, b a * (x a : ℂ)‖ ^ (2 * q)) := by
    have hcont : Continuous (fun x : ι → ℝ ↦ ‖∑ a : ι, b a * (x a : ℂ)‖ ^ (2 * q)) := by
      fun_prop
    exact hcont.measurable
  have hint : Integrable (fun x : ι → ℝ ↦ ‖∑ a : ι, b a * (x a : ℂ)‖ ^ (2 * q)) (Measure.pi ν) := by
    refine ((hre.1.add him.1).const_mul (2 ^ q)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hpt x
  refine ⟨hint, ?_⟩
  have hre_le : ∑ a : ι, (b a).re ^ 2 ≤ ∑ a : ι, ‖b a‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, sq]; linarith [mul_self_nonneg (b a).im]
  have him_le : ∑ a : ι, (b a).im ^ 2 ≤ ∑ a : ι, ‖b a‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, sq]; linarith [mul_self_nonneg (b a).re]
  have hCnn : 0 ≤ linearLDIConst q B := (linearLDIConst_pos q (by linarith)).le
  calc ∫ x : ι → ℝ, ‖∑ a : ι, b a * (x a : ℂ)‖ ^ (2 * q) ∂(Measure.pi ν)
      ≤ ∫ x : ι → ℝ, 2 ^ q * ((∑ a : ι, (b a).re * x a) ^ (2 * q) +
          (∑ a : ι, (b a).im * x a) ^ (2 * q)) ∂(Measure.pi ν) :=
        integral_mono hint ((hre.1.add him.1).const_mul _) hpt
    _ = 2 ^ q * ((∫ x, (∑ a : ι, (b a).re * x a) ^ (2 * q) ∂(Measure.pi ν)) +
          (∫ x, (∑ a : ι, (b a).im * x a) ^ (2 * q) ∂(Measure.pi ν))) := by
        rw [integral_const_mul, integral_add hre.1 him.1]
    _ ≤ 2 ^ q * (linearLDIConst q B * (∑ a : ι, (b a).re ^ 2) ^ q +
          linearLDIConst q B * (∑ a : ι, (b a).im ^ 2) ^ q) :=
        mul_le_mul_of_nonneg_left (add_le_add hre.2 him.2) (by positivity)
    _ ≤ 2 ^ q * (linearLDIConst q B * (∑ a : ι, ‖b a‖ ^ 2) ^ q +
          linearLDIConst q B * (∑ a : ι, ‖b a‖ ^ 2) ^ q) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hre_le q) hCnn
        · exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) him_le q) hCnn
    _ = linearComplexLDIConst q B * (∑ a : ι, ‖b a‖ ^ 2) ^ q := by
        rw [linearComplexLDIConst_def]; ring

end ProbabilityTheory

end
end

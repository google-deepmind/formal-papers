module

public import PaperLib.Analysis.NormedSpace.AugmentedModule.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Product Cubes and Juxtaposition Operators on `Lp` Spaces

This module develops the multi-dimensional subdivision cubes $\mathbb{I}^n$ and
$\mathbb{I}_\Lambda \subseteq \Lambda$, the product subdivision measure $\mu^n$, the scaling
weights $w(\delta) = \prod_{i=1}^n w_{\delta_i}$, and the juxtaposition operator
$\gamma_\xi : L^p(\mu^n; E)^{2^n} \to L^p(\mu^n; E)$ for `1 ≤ p < ∞`, together with the
resulting integral Banach `(Λ, τ)`-module `NormedSpace.lpIntegralBanachModule`.

## Main declarations

* `MeasureTheory.SubdivisionMeasureSpace.Cube`,
  `MeasureTheory.SubdivisionMeasureSpace.algebraCube`,
  `MeasureTheory.SubdivisionMeasureSpace.cubeEquivAlgebraCube`: the coordinate cube
  `[c, d]^n` and its image in an `n`-dimensional `𝕜`-algebra `Λ` with basis `b`.
* `MeasureTheory.SubdivisionMeasureSpace.cubeMeasure`: the finite product measure `μ^n` on
  `Cube I n`.
* `MeasureTheory.SubdivisionMeasureSpace.subWeight`,
  `MeasureTheory.SubdivisionMeasureSpace.cubeWeight`,
  `MeasureTheory.SubdivisionMeasureSpace.sum_cubeWeight`: subcube measure weights summing to `1`.
* `MeasureTheory.SubdivisionMeasureSpace.subcubeMap`,
  `MeasureTheory.SubdivisionMeasureSpace.subcubeInv`,
  `MeasureTheory.SubdivisionMeasureSpace.comap_subcubeMap`: coordinatewise affine-order
  subcube maps and their exact measure scaling.
* `MeasureTheory.SubdivisionMeasureSpace.juxtaposeFun`,
  `MeasureTheory.SubdivisionMeasureSpace.juxtaposeLp`,
  `MeasureTheory.SubdivisionMeasureSpace.norm_juxtaposeLp`,
  `MeasureTheory.SubdivisionMeasureSpace.integral_juxtaposeLp`: the juxtaposition operator on
  functions and on `Lp`, its exact weighted $\ell^p$ norm formula, and its Bochner integral
  identity.
* `NormedSpace.lpIntegralBanachModule`: the canonical integral Banach `(Λ, τ)`-module
  `Lp 𝕜 p (I.cubeMeasure n)` in $\mathscr{A}^p_\Lambda$.

## References

* Hanpeng Gao, Shengda Liu, Yu-Zhe Liu, Yucheng Wang, *Normed modules and The Stieltjes
  integrations of functions defined on finite-dimensional algebras*, arXiv:2406.00161 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

namespace SubdivisionMeasureSpace

/-- The coordinate cube `[c, d]^n` associated with a `SubdivisionMeasureSpace`. -/
abbrev Cube (I : SubdivisionMeasureSpace) (n : ℕ) :=
  Fin n → Icc I.leftEnd I.rightEnd

section AlgebraCube

variable {𝕜 Λ : Type*} [Ring 𝕜] [Algebra ℝ 𝕜] [AddCommGroup Λ] [Module 𝕜 Λ]

/-- The basis cube $\mathbb{I}_\Lambda = \{ \sum_{i=1}^n k_i b_i \mid k_i \in [c, d] \}$ in `Λ`
determined by a basis `b : Module.Basis (Fin n) 𝕜 Λ`. -/
def algebraCube (I : SubdivisionMeasureSpace) {n : ℕ} (b : Module.Basis (Fin n) 𝕜 Λ) : Set Λ :=
  {a : Λ | ∃ x : I.Cube n, a = ∑ i : Fin n, algebraMap ℝ 𝕜 (x i : ℝ) • b i}

@[simp]
theorem mem_algebraCube (I : SubdivisionMeasureSpace) {n : ℕ} (b : Module.Basis (Fin n) 𝕜 Λ)
    (a : Λ) :
    a ∈ I.algebraCube b ↔ ∃ x : I.Cube n, a = ∑ i : Fin n, algebraMap ℝ 𝕜 (x i : ℝ) • b i :=
  Iff.rfl

/-- Canonical bijection between `Cube I n` and `I.algebraCube b`. -/
noncomputable def cubeEquivAlgebraCube [FaithfulSMul ℝ 𝕜] (I : SubdivisionMeasureSpace) {n : ℕ}
    (b : Module.Basis (Fin n) 𝕜 Λ) :
    I.Cube n ≃ I.algebraCube b := by
  refine Equiv.ofBijective
    (fun x : I.Cube n ↦ ⟨∑ i : Fin n, algebraMap ℝ 𝕜 (x i : ℝ) • b i, ⟨x, rfl⟩⟩) ⟨?_, ?_⟩
  · intro x₁ x₂ h
    have hsum : ∑ i : Fin n, algebraMap ℝ 𝕜 (x₁ i : ℝ) • b i =
        ∑ i : Fin n, algebraMap ℝ 𝕜 (x₂ i : ℝ) • b i :=
      congrArg Subtype.val h
    ext i
    have hi : algebraMap ℝ 𝕜 (x₁ i : ℝ) = algebraMap ℝ 𝕜 (x₂ i : ℝ) := by
      have hcoord := congrArg (fun v : Λ ↦ b.equivFun v i) hsum
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, b.equivFun_self,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] using hcoord
    exact (FaithfulSMul.algebraMap_injective ℝ 𝕜) hi
  · rintro ⟨a, x, rfl⟩
    exact ⟨x, rfl⟩

end AlgebraCube

/-- The product measure $\mu^n$ on `I.Cube n`. -/
noncomputable def cubeMeasure (I : SubdivisionMeasureSpace) (n : ℕ) : Measure (I.Cube n) :=
  Measure.pi fun _ : Fin n ↦ I.measure

instance instIsFiniteMeasureCubeMeasure (I : SubdivisionMeasureSpace) (n : ℕ) :
    IsFiniteMeasure (I.cubeMeasure n) := by
  unfold cubeMeasure
  infer_instance

theorem cubeMeasure_univ (I : SubdivisionMeasureSpace) (n : ℕ) :
    I.cubeMeasure n univ = (I.measure univ) ^ n := by
  simp [cubeMeasure, Measure.pi_univ]

theorem cubeMeasure_univ_pos (I : SubdivisionMeasureSpace) (n : ℕ) :
    0 < I.cubeMeasure n univ := by
  rw [cubeMeasure_univ]
  exact ENNReal.pow_pos I.measure_univ_pos n

theorem cubeMeasure_univ_ne_zero (I : SubdivisionMeasureSpace) (n : ℕ) :
    I.cubeMeasure n univ ≠ 0 :=
  (I.cubeMeasure_univ_pos n).ne'

theorem cubeMeasure_univ_ne_top (I : SubdivisionMeasureSpace) (n : ℕ) :
    I.cubeMeasure n univ ≠ ⊤ :=
  measure_ne_top (I.cubeMeasure n) univ

theorem cubeMeasure_real_univ_pos (I : SubdivisionMeasureSpace) (n : ℕ) :
    0 < (I.cubeMeasure n).real univ :=
  ENNReal.toReal_pos (I.cubeMeasure_univ_ne_zero n) (I.cubeMeasure_univ_ne_top n)

instance instNeZeroCubeMeasure (I : SubdivisionMeasureSpace) (n : ℕ) :
    NeZero (I.cubeMeasure n) :=
  ⟨fun h ↦ I.cubeMeasure_univ_ne_zero n (by simp [h])⟩

instance instWeaklyRegularCubeMeasure (I : SubdivisionMeasureSpace) (n : ℕ) :
    (I.cubeMeasure n).WeaklyRegular :=
  Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure (I.cubeMeasure n)

theorem cubeMeasure_coord_eq_zero (I : SubdivisionMeasureSpace) {n : ℕ} (i : Fin n)
    (pt : Icc I.leftEnd I.rightEnd) :
    I.cubeMeasure n {x : I.Cube n | x i = pt} = 0 := by
  have hset : {x : I.Cube n | x i = pt} =
      Set.univ.pi (Function.update (fun _ : Fin n ↦ (univ : Set (Icc I.leftEnd I.rightEnd))) i
        {pt}) := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro hxi j
      by_cases hj : j = i
      · subst hj
        simp [hxi]
      · simp [Function.update_of_ne hj]
    · intro h
      simpa using h i
  rw [hset, cubeMeasure, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

/-- One-dimensional subdivision weight: `weightLeft` for `false` and `weightRight` for `true`. -/
def subWeight (I : SubdivisionMeasureSpace) (b : Bool) : ℝ :=
  if b then I.weightRight else I.weightLeft

@[simp]
theorem subWeight_false (I : SubdivisionMeasureSpace) : I.subWeight false = I.weightLeft := rfl

@[simp]
theorem subWeight_true (I : SubdivisionMeasureSpace) : I.subWeight true = I.weightRight := rfl

theorem subWeight_pos (I : SubdivisionMeasureSpace) (b : Bool) : 0 < I.subWeight b := by
  cases b <;> simp [I.weightLeft_pos, I.weightRight_pos]

theorem subWeight_nonneg (I : SubdivisionMeasureSpace) (b : Bool) : 0 ≤ I.subWeight b :=
  (I.subWeight_pos b).le

theorem subWeight_le_one (I : SubdivisionMeasureSpace) (b : Bool) : I.subWeight b ≤ 1 := by
  cases b
  · simp only [subWeight_false]
    linarith [I.weightRight_pos, I.weightLeft_add_weightRight]
  · simp only [subWeight_true]
    linarith [I.weightLeft_pos, I.weightLeft_add_weightRight]

theorem subWeight_lt_one (I : SubdivisionMeasureSpace) (b : Bool) : I.subWeight b < 1 := by
  cases b
  · simp only [subWeight_false]
    linarith [I.weightRight_pos, I.weightLeft_add_weightRight]
  · simp only [subWeight_true]
    linarith [I.weightLeft_pos, I.weightLeft_add_weightRight]

/-- Product subdivision weight `∏ i, subWeight I (δ i)` for a binary orthant `δ : Fin n → Bool`. -/
def cubeWeight (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, I.subWeight (δ i)

theorem cubeWeight_apply (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    I.cubeWeight δ = ∏ i : Fin n, I.subWeight (δ i) := rfl

theorem cubeWeight_pos (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    0 < I.cubeWeight δ :=
  Finset.prod_pos fun i _ ↦ I.subWeight_pos (δ i)

theorem cubeWeight_nonneg (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    0 ≤ I.cubeWeight δ :=
  (I.cubeWeight_pos δ).le

@[simp]
theorem sum_cubeWeight (I : SubdivisionMeasureSpace) (n : ℕ) :
    ∑ δ : Fin n → Bool, I.cubeWeight δ = 1 := by
  have hpow := (Fintype.sum_pow (fun b : Bool ↦ I.subWeight b) n).symm
  simp only [cubeWeight, hpow, Fintype.sum_bool, subWeight_false, subWeight_true,
    add_comm I.weightRight I.weightLeft, I.weightLeft_add_weightRight, one_pow]

/-- Coordinatewise affine-order self-map of `I.Cube n` onto the `δ`-subcube. -/
def subcubeMap (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    I.Cube n → I.Cube n :=
  fun x i ↦ if δ i then I.rightSelfMap (x i) else I.leftSelfMap (x i)

/-- Coordinatewise evaluation of `I.subcubeMap δ`. -/
theorem subcubeMap_apply (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool)
    (x : I.Cube n) (i : Fin n) :
    I.subcubeMap δ x i = if δ i then I.rightSelfMap (x i) else I.leftSelfMap (x i) := rfl

/-- Coordinatewise continuous total left-inverse of `I.subcubeMap δ`. -/
def subcubeInv (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    I.Cube n → I.Cube n :=
  fun y i ↦ if δ i then I.rightInvSelf (y i) else I.leftInvSelf (y i)

/-- Coordinatewise evaluation of `I.subcubeInv δ`. -/
theorem subcubeInv_apply (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool)
    (y : I.Cube n) (i : Fin n) :
    I.subcubeInv δ y i = if δ i then I.rightInvSelf (y i) else I.leftInvSelf (y i) := rfl

/-- The `δ`-subcube of `I.Cube n`. -/
def subcubeSet (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) : Set (I.Cube n) :=
  Set.univ.pi fun i : Fin n ↦ if δ i then range I.rightSelfMap else range I.leftSelfMap

theorem continuous_subcubeMap (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    Continuous (I.subcubeMap δ) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : δ i
  · simp only [subcubeMap, h, ↓reduceIte]
    exact I.continuous_rightSelfMap.comp (continuous_apply i)
  · simp only [subcubeMap, h, Bool.false_eq_true, ↓reduceIte]
    exact I.continuous_leftSelfMap.comp (continuous_apply i)

theorem continuous_subcubeInv (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    Continuous (I.subcubeInv δ) := by
  refine continuous_pi fun i ↦ ?_
  by_cases h : δ i
  · simp only [subcubeInv, h, ↓reduceIte]
    exact I.continuous_rightInvSelf.comp (continuous_apply i)
  · simp only [subcubeInv, h, Bool.false_eq_true, ↓reduceIte]
    exact I.continuous_leftInvSelf.comp (continuous_apply i)

@[fun_prop]
theorem measurable_subcubeInv (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    Measurable (I.subcubeInv δ) :=
  (I.continuous_subcubeInv δ).measurable

theorem injective_subcubeMap (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    Function.Injective (I.subcubeMap δ) := by
  intro x y hxy
  ext i
  have hi := congrFun hxy i
  cases h : δ i <;> simp only [subcubeMap, h, ↓reduceIte] at hi
  · exact congrArg Subtype.val (I.injective_leftSelfMap hi)
  · exact congrArg Subtype.val (I.injective_rightSelfMap hi)

theorem measurableEmbedding_subcubeMap (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    MeasurableEmbedding (I.subcubeMap δ) :=
  ((I.continuous_subcubeMap δ).isClosedEmbedding
    (I.injective_subcubeMap δ)).measurableEmbedding

@[simp]
theorem subcubeInv_subcubeMap (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool)
    (x : I.Cube n) :
    I.subcubeInv δ (I.subcubeMap δ x) = x := by
  ext i
  cases h : δ i <;> simp [subcubeInv, subcubeMap, h]

theorem range_subcubeMap (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    range (I.subcubeMap δ) = I.subcubeSet δ := by
  ext y
  simp only [mem_range, subcubeSet, mem_univ_pi]
  constructor
  · rintro ⟨x, rfl⟩ i
    cases h : δ i <;> simp [subcubeMap, h]
  · intro hy
    refine ⟨I.subcubeInv δ y, funext fun i ↦ Subtype.ext ?_⟩
    have hyi := hy i
    cases h : δ i <;> simp only [subcubeMap, subcubeInv, h, Bool.false_eq_true, ↓reduceIte] at hyi ⊢
    · exact congrArg Subtype.val (I.leftSelfMap_leftInvSelf_of_mem hyi)
    · exact congrArg Subtype.val (I.rightSelfMap_rightInvSelf_of_mem hyi)

theorem subcubeMap_subcubeInv_of_mem (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool)
    {y : I.Cube n} (hy : y ∈ I.subcubeSet δ) :
    I.subcubeMap δ (I.subcubeInv δ y) = y := by
  rw [← I.range_subcubeMap δ] at hy
  rcases hy with ⟨x, rfl⟩
  rw [I.subcubeInv_subcubeMap]

@[simp]
theorem measurableSet_subcubeSet (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    MeasurableSet (I.subcubeSet δ) := by
  rw [← I.range_subcubeMap δ]
  exact (I.measurableEmbedding_subcubeMap δ).measurableSet_range

theorem comap_subcubeMap (I : SubdivisionMeasureSpace) {n : ℕ} (δ : Fin n → Bool) :
    Measure.comap (I.subcubeMap δ) (I.cubeMeasure n) =
      ENNReal.ofReal (I.cubeWeight δ) • I.cubeMeasure n := by
  have hEmb := I.measurableEmbedding_subcubeMap δ
  have hfin : IsFiniteMeasure (Measure.comap (I.subcubeMap δ) (I.cubeMeasure n)) := by
    refine ⟨?_⟩
    rw [hEmb.comap_apply (I.cubeMeasure n) univ]
    exact measure_lt_top (I.cubeMeasure n) _
  let μδ : Fin n → Measure (Icc I.leftEnd I.rightEnd) :=
    fun i ↦ ENNReal.ofReal (I.subWeight (δ i)) • I.measure
  have : ∀ i : Fin n, IsFiniteMeasure (μδ i) := fun i ↦
    ⟨by
      simp only [μδ, smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hcoord : ∀ (s : Fin n → Set (Icc I.leftEnd I.rightEnd)) (i : Fin n),
      I.measure ((if δ i then I.rightSelfMap else I.leftSelfMap) '' s i) = μδ i (s i) := by
    intro s i
    cases h : δ i
    · simp only [μδ, h, Bool.false_eq_true, ↓reduceIte, subWeight_false]
      rw [← I.measurableEmbedding_leftSelfMap.comap_apply I.measure (s i), I.comap_leftSelfMap]
    · simp only [μδ, h, ↓reduceIte, subWeight_true]
      rw [← I.measurableEmbedding_rightSelfMap.comap_apply I.measure (s i), I.comap_rightSelfMap]
  have h1 : Measure.pi μδ = Measure.comap (I.subcubeMap δ) (I.cubeMeasure n) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    have himg : (I.subcubeMap δ) '' (Set.univ.pi s) =
        Set.univ.pi (fun i : Fin n ↦
          (if δ i then I.rightSelfMap else I.leftSelfMap) '' s i) := by
      ext y
      simp only [mem_image, mem_univ_pi]
      constructor
      · rintro ⟨x, hx, rfl⟩ i
        exact ⟨x i, hx i, by cases h : δ i <;> simp [subcubeMap, h]⟩
      · intro hy
        refine ⟨I.subcubeInv δ y, fun i ↦ ?_, I.subcubeMap_subcubeInv_of_mem δ fun i ↦ ?_⟩
        · rcases hy i with ⟨xi, hxi, hxy⟩
          cases h : δ i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hxy
          · simp [subcubeInv, h, ← hxy, hxi]
          · simp [subcubeInv, h, ← hxy, hxi]
        · rcases hy i with ⟨xi, _, hxy⟩
          cases h : δ i <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hxy
          · simp [h, ← hxy]
          · simp [h, ← hxy]
    rw [hEmb.comap_apply (I.cubeMeasure n) (Set.univ.pi s), himg, cubeMeasure,
      Measure.pi_pi (fun _ : Fin n ↦ I.measure)]
    exact Finset.prod_congr rfl fun i _ ↦ hcoord s i
  have h2 : Measure.pi μδ = ENNReal.ofReal (I.cubeWeight δ) • I.cubeMeasure n := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul, cubeMeasure, Measure.pi_pi (fun _ : Fin n ↦ I.measure)]
    simp only [μδ, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ I.subWeight_nonneg (δ i))]
    rfl
  exact h1.symm.trans h2

/-- Points of `I.Cube n` whose coordinates all avoid the split point `ξ`. -/
def interiorCube (I : SubdivisionMeasureSpace) (n : ℕ) : Set (I.Cube n) :=
  {y : I.Cube n | ∀ i : Fin n, y i ≠ I.splitPtMem}

theorem measurableSet_interiorCube (I : SubdivisionMeasureSpace) (n : ℕ) :
    MeasurableSet (I.interiorCube n) := by
  have hcompl : (I.interiorCube n)ᶜ = ⋃ i : Fin n, {y : I.Cube n | y i = I.splitPtMem} := by
    ext y
    simp [interiorCube]
  rw [← MeasurableSet.compl_iff, hcompl]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_eq_fun (measurable_pi_apply i) measurable_const

theorem cubeMeasure_compl_interiorCube (I : SubdivisionMeasureSpace) (n : ℕ) :
    I.cubeMeasure n (I.interiorCube n)ᶜ = 0 := by
  have hcompl : (I.interiorCube n)ᶜ = ⋃ i : Fin n, {y : I.Cube n | y i = I.splitPtMem} := by
    ext y
    simp [interiorCube]
  rw [hcompl, measure_iUnion_null_iff]
  intro i
  exact I.cubeMeasure_coord_eq_zero i I.splitPtMem

theorem ae_mem_interiorCube (I : SubdivisionMeasureSpace) (n : ℕ) :
    ∀ᵐ y : I.Cube n ∂(I.cubeMeasure n), y ∈ I.interiorCube n := by
  rw [ae_iff]
  exact I.cubeMeasure_compl_interiorCube n

theorem union_subcubeSet (I : SubdivisionMeasureSpace) (n : ℕ) :
    (⋃ δ : Fin n → Bool, I.subcubeSet δ) = univ := by
  ext y
  simp only [mem_iUnion, subcubeSet, mem_univ_pi, mem_univ, iff_true]
  refine ⟨fun i ↦ decide (I.splitPtMem ≤ y i), fun i ↦ ?_⟩
  by_cases h : I.splitPtMem ≤ y i
  · simp [h, I.range_rightSelfMap]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, I.range_leftSelfMap, mem_Iic]
    exact (not_le.mp h).le

theorem disjoint_subcubeSet_inter_interiorCube (I : SubdivisionMeasureSpace) {n : ℕ}
    {δ₁ δ₂ : Fin n → Bool} (h : δ₁ ≠ δ₂) :
    Disjoint (I.subcubeSet δ₁ ∩ I.interiorCube n) (I.subcubeSet δ₂ ∩ I.interiorCube n) := by
  rw [Set.disjoint_left]
  rintro y ⟨hy1, hyInt⟩ ⟨hy2, _⟩
  simp only [subcubeSet, mem_univ_pi] at hy1 hy2
  have hex : ∃ i : Fin n, δ₁ i ≠ δ₂ i := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  rcases hex with ⟨i, hi⟩
  have h1 := hy1 i
  have h2 := hy2 i
  have hinter : y i ∈ range I.leftSelfMap ∩ range I.rightSelfMap := by
    cases hδ₁ : δ₁ i <;> cases hδ₂ : δ₂ i
    · exact False.elim (hi (hδ₁.trans hδ₂.symm))
    · simp only [hδ₁, Bool.false_eq_true, ↓reduceIte] at h1
      simp only [hδ₂, ↓reduceIte] at h2
      exact ⟨h1, h2⟩
    · simp only [hδ₁, ↓reduceIte] at h1
      simp only [hδ₂, Bool.false_eq_true, ↓reduceIte] at h2
      exact ⟨h2, h1⟩
    · exact False.elim (hi (hδ₁.trans hδ₂.symm))
  rw [I.inter_range_leftSelfMap_rightSelfMap, mem_singleton_iff] at hinter
  exact hyInt i hinter

theorem existsUnique_subcubeSet_of_mem_interiorCube (I : SubdivisionMeasureSpace) {n : ℕ}
    {y : I.Cube n} (hy : y ∈ I.interiorCube n) :
    ∃! δ : Fin n → Bool, y ∈ I.subcubeSet δ := by
  have huniv : y ∈ ⋃ δ : Fin n → Bool, I.subcubeSet δ := by
    rw [I.union_subcubeSet n]
    exact mem_univ y
  rcases mem_iUnion.mp huniv with ⟨δ, hδ⟩
  refine ⟨δ, hδ, fun δ' hδ' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (I.disjoint_subcubeSet_inter_interiorCube hne)
    ⟨hδ', hy⟩ ⟨hδ, hy⟩

section JuxtaposeFun

variable {E : Type*}

/-- Pointwise juxtaposition of a `2^n`-tuple of functions on `I.Cube n` across the dyadic
subcubes. -/
noncomputable def juxtaposeFun (I : SubdivisionMeasureSpace) {n : ℕ} [AddCommMonoid E]
    (g : (Fin n → Bool) → (I.Cube n → E)) : I.Cube n → E :=
  fun y ↦ ∑ δ : Fin n → Bool, (I.subcubeSet δ).indicator (fun z ↦ g δ (I.subcubeInv δ z)) y

@[simp]
theorem juxtaposeFun_apply [AddCommMonoid E] (I : SubdivisionMeasureSpace) {n : ℕ}
    (g : (Fin n → Bool) → (I.Cube n → E)) (y : I.Cube n) :
    I.juxtaposeFun g y =
      ∑ δ : Fin n → Bool, (I.subcubeSet δ).indicator (fun z ↦ g δ (I.subcubeInv δ z)) y := rfl

theorem juxtaposeFun_add [AddCommMonoid E] (I : SubdivisionMeasureSpace) {n : ℕ}
    (g₁ g₂ : (Fin n → Bool) → (I.Cube n → E)) :
    I.juxtaposeFun (g₁ + g₂) = I.juxtaposeFun g₁ + I.juxtaposeFun g₂ := by
  ext y
  simp [juxtaposeFun, indicator_add, Finset.sum_add_distrib]

theorem juxtaposeFun_smul {R : Type*} [Monoid R] [AddCommMonoid E] [DistribMulAction R E]
    (I : SubdivisionMeasureSpace) {n : ℕ} (r : R) (g : (Fin n → Bool) → (I.Cube n → E)) :
    I.juxtaposeFun (r • g) = r • I.juxtaposeFun g := by
  ext y
  simp [juxtaposeFun, indicator_smul, Finset.smul_sum]

theorem juxtaposeFun_eq_of_mem_interiorCube [AddCommMonoid E] (I : SubdivisionMeasureSpace) {n : ℕ}
    (g : (Fin n → Bool) → (I.Cube n → E)) {y : I.Cube n} (hy : y ∈ I.interiorCube n)
    {δ : Fin n → Bool} (hyδ : y ∈ I.subcubeSet δ) :
    I.juxtaposeFun g y = g δ (I.subcubeInv δ y) := by
  rw [juxtaposeFun_apply, Finset.sum_eq_single δ]
  · exact indicator_of_mem hyδ _
  · intro δ' _ hδ'
    have hnot : y ∉ I.subcubeSet δ' := fun h ↦
      Set.disjoint_left.mp (I.disjoint_subcubeSet_inter_interiorCube hδ') ⟨h, hy⟩ ⟨hyδ, hy⟩
    exact indicator_of_notMem hnot _
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ δ))

theorem juxtaposeFun_const_ae [AddCommMonoid E] (I : SubdivisionMeasureSpace) (n : ℕ) (c : E) :
    I.juxtaposeFun (fun (_ : Fin n → Bool) (_ : I.Cube n) ↦ c) =ᵐ[I.cubeMeasure n]
      fun _ ↦ c := by
  filter_upwards [I.ae_mem_interiorCube n] with y hyInt
  obtain ⟨δ, hyδ, _⟩ := I.existsUnique_subcubeSet_of_mem_interiorCube hyInt
  exact I.juxtaposeFun_eq_of_mem_interiorCube
    (fun (_ : Fin n → Bool) (_ : I.Cube n) ↦ c) hyInt hyδ

theorem stronglyMeasurable_juxtaposeFun [NormedAddCommGroup E] (I : SubdivisionMeasureSpace)
    {n : ℕ} {g : (Fin n → Bool) → (I.Cube n → E)}
    (hg : ∀ δ : Fin n → Bool, StronglyMeasurable (g δ)) :
    StronglyMeasurable (I.juxtaposeFun g) := by
  refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin n → Bool)) fun δ _ ↦ ?_
  exact ((hg δ).comp_measurable (I.measurable_subcubeInv δ)).indicator
    (I.measurableSet_subcubeSet δ)

theorem juxtaposeFun_ae_eq [NormedAddCommGroup E] (I : SubdivisionMeasureSpace) {n : ℕ}
    {g₁ g₂ : (Fin n → Bool) → (I.Cube n → E)}
    (h : ∀ δ : Fin n → Bool, g₁ δ =ᵐ[I.cubeMeasure n] g₂ δ) :
    I.juxtaposeFun g₁ =ᵐ[I.cubeMeasure n] I.juxtaposeFun g₂ := by
  have hterm : ∀ δ : Fin n → Bool,
      (I.subcubeSet δ).indicator (fun z ↦ g₁ δ (I.subcubeInv δ z)) =ᵐ[I.cubeMeasure n]
        (I.subcubeSet δ).indicator (fun z ↦ g₂ δ (I.subcubeInv δ z)) := by
    intro δ
    have hnull : I.cubeMeasure n
        {z : I.Cube n |
          (I.subcubeSet δ).indicator (fun w ↦ g₁ δ (I.subcubeInv δ w)) z ≠
            (I.subcubeSet δ).indicator (fun w ↦ g₂ δ (I.subcubeInv δ w)) z} = 0 := by
      have hsub : {z : I.Cube n |
          (I.subcubeSet δ).indicator (fun w ↦ g₁ δ (I.subcubeInv δ w)) z ≠
            (I.subcubeSet δ).indicator (fun w ↦ g₂ δ (I.subcubeInv δ w)) z} ⊆
          (I.subcubeMap δ) '' {x : I.Cube n | g₁ δ x ≠ g₂ δ x} := by
        intro z hz
        simp only [mem_ofPred_eq, ne_eq] at hz
        by_cases hzδ : z ∈ I.subcubeSet δ
        · simp only [indicator_of_mem hzδ] at hz
          exact ⟨I.subcubeInv δ z, hz, I.subcubeMap_subcubeInv_of_mem δ hzδ⟩
        · simp only [indicator_of_notMem hzδ, not_true_eq_false] at hz
      refine measure_mono_null hsub ?_
      rw [← (I.measurableEmbedding_subcubeMap δ).comap_apply (I.cubeMeasure n)
        {x : I.Cube n | g₁ δ x ≠ g₂ δ x}, I.comap_subcubeMap δ, smul_apply, smul_eq_mul,
        ae_iff.mp (h δ), mul_zero]
    exact ae_iff.mpr hnull
  filter_upwards [ae_all_iff.mpr hterm] with y hy
  simp only [juxtaposeFun_apply]
  exact Finset.sum_congr rfl fun δ _ ↦ hy δ

theorem eLpNorm_juxtaposeFun_rpow [NormedAddCommGroup E] (I : SubdivisionMeasureSpace) {n : ℕ}
    {g : (Fin n → Bool) → (I.Cube n → E)}
    (hg : ∀ δ : Fin n → Bool, StronglyMeasurable (g δ)) {q : ℝ} (_hq : 0 < q) :
    ∫⁻ y : I.Cube n, ‖I.juxtaposeFun g y‖ₑ ^ q ∂(I.cubeMeasure n) =
      ∑ δ : Fin n → Bool,
        ENNReal.ofReal (I.cubeWeight δ) * ∫⁻ x : I.Cube n, ‖g δ x‖ₑ ^ q ∂(I.cubeMeasure n) := by
  let μ := I.cubeMeasure n
  have hae : (fun y : I.Cube n ↦ ‖I.juxtaposeFun g y‖ₑ ^ q) =ᵐ[μ]
      fun y : I.Cube n ↦
        ∑ δ : Fin n → Bool,
          (I.subcubeSet δ).indicator (fun z ↦ ‖g δ (I.subcubeInv δ z)‖ₑ ^ q) y := by
    filter_upwards [I.ae_mem_interiorCube n] with y hyInt
    obtain ⟨δ, hyδ, _⟩ := I.existsUnique_subcubeSet_of_mem_interiorCube hyInt
    rw [I.juxtaposeFun_eq_of_mem_interiorCube g hyInt hyδ, Finset.sum_eq_single δ]
    · exact (indicator_of_mem hyδ (fun z ↦ ‖g δ (I.subcubeInv δ z)‖ₑ ^ q)).symm
    · intro δ' _ hδ'
      have hnot : y ∉ I.subcubeSet δ' := fun h ↦
        Set.disjoint_left.mp (I.disjoint_subcubeSet_inter_interiorCube hδ') ⟨h, hyInt⟩ ⟨hyδ, hyInt⟩
      exact indicator_of_notMem hnot _
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ δ))
  rw [lintegral_congr_ae hae, lintegral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [lintegral_indicator (I.measurableSet_subcubeSet δ), ← I.range_subcubeMap δ,
      ← (I.measurableEmbedding_subcubeMap δ).map_comap,
      (I.measurableEmbedding_subcubeMap δ).lintegral_map, I.comap_subcubeMap δ]
    simp only [I.subcubeInv_subcubeMap, lintegral_smul_measure, smul_eq_mul]
  · intro δ _
    exact (((hg δ).comp_measurable (I.measurable_subcubeInv δ)).eNorm.pow_const q).indicator
      (I.measurableSet_subcubeSet δ)

theorem memLp_juxtaposeFun [NormedAddCommGroup E] (I : SubdivisionMeasureSpace) {n : ℕ}
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ⊤) {g : (Fin n → Bool) → (I.Cube n → E)}
    (hg_meas : ∀ δ : Fin n → Bool, StronglyMeasurable (g δ))
    (hg_mem : ∀ δ : Fin n → Bool, MemLp (g δ) p (I.cubeMeasure n)) :
    MemLp (I.juxtaposeFun g) p (I.cubeMeasure n) := by
  rw [memLp_iff_eLpNorm_of_ne_zero hp0]
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (I.stronglyMeasurable_juxtaposeFun hg_meas).aestronglyMeasurable,
    I.eLpNorm_juxtaposeFun_rpow hg_meas hp_pos]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  refine ENNReal.sum_lt_top.mpr fun δ _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hlt := (hg_mem δ).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hg_mem δ).aestronglyMeasurable,
    one_div] at hlt
  exact (ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp_pos)).mp hlt

theorem integrable_juxtaposeFun [NormedAddCommGroup E]
    (I : SubdivisionMeasureSpace) {n : ℕ} {g : (Fin n → Bool) → (I.Cube n → E)}
    (hg_meas : ∀ δ : Fin n → Bool, StronglyMeasurable (g δ))
    (hg_int : ∀ δ : Fin n → Bool, Integrable (g δ) (I.cubeMeasure n)) :
    Integrable (I.juxtaposeFun g) (I.cubeMeasure n) := by
  rw [← memLp_one_iff_integrable]
  exact I.memLp_juxtaposeFun one_ne_zero ENNReal.one_ne_top hg_meas
    fun δ ↦ memLp_one_iff_integrable.mpr (hg_int δ)

theorem integral_juxtaposeFun [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : SubdivisionMeasureSpace) {n : ℕ} {g : (Fin n → Bool) → (I.Cube n → E)}
    (_hg_meas : ∀ δ : Fin n → Bool, StronglyMeasurable (g δ))
    (hg_int : ∀ δ : Fin n → Bool, Integrable (g δ) (I.cubeMeasure n)) :
    ∫ y : I.Cube n, I.juxtaposeFun g y ∂(I.cubeMeasure n) =
      ∑ δ : Fin n → Bool, I.cubeWeight δ • ∫ x : I.Cube n, g δ x ∂(I.cubeMeasure n) := by
  let μ := I.cubeMeasure n
  have hint_term : ∀ δ : Fin n → Bool,
      Integrable ((I.subcubeSet δ).indicator (fun z ↦ g δ (I.subcubeInv δ z))) μ := by
    intro δ
    rw [integrable_indicator_iff (I.measurableSet_subcubeSet δ), IntegrableOn,
      ← I.range_subcubeMap δ, ← (I.measurableEmbedding_subcubeMap δ).map_comap,
      (I.measurableEmbedding_subcubeMap δ).integrable_map_iff, I.comap_subcubeMap δ]
    have hcomp : (fun z ↦ g δ (I.subcubeInv δ z)) ∘ I.subcubeMap δ = g δ := by
      ext x
      simp
    rw [hcomp]
    exact (hg_int δ).smul_measure ENNReal.ofReal_ne_top
  simp_rw [juxtaposeFun_apply]
  rw [integral_finsetSum Finset.univ fun δ _ ↦ hint_term δ]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [integral_indicator (I.measurableSet_subcubeSet δ), ← I.range_subcubeMap δ,
    ← (I.measurableEmbedding_subcubeMap δ).map_comap,
    (I.measurableEmbedding_subcubeMap δ).integral_map, I.comap_subcubeMap δ]
  simp only [I.subcubeInv_subcubeMap, integral_smul_measure, ENNReal.toReal_ofReal
    (I.cubeWeight_nonneg δ)]

end JuxtaposeFun

section JuxtaposeLp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Raw juxtaposition map on `Lp` functions before packaging as a `ContinuousLinearMap`. -/
noncomputable def juxtaposeLpFun (I : SubdivisionMeasureSpace) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : (Fin n → Bool) → Lp E p (I.cubeMeasure n)) : Lp E p (I.cubeMeasure n) :=
  (I.memLp_juxtaposeFun (lt_of_lt_of_le zero_lt_one Fact.out).ne' hp
    (fun δ ↦ Lp.stronglyMeasurable (x δ)) (fun δ ↦ Lp.memLp (x δ))).toLp
    (I.juxtaposeFun fun δ ↦ (x δ : I.Cube n → E))

theorem coeFn_juxtaposeLpFun (I : SubdivisionMeasureSpace) {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (x : (Fin n → Bool) → Lp E p (I.cubeMeasure n)) :
    (I.juxtaposeLpFun n E p hp x : I.Cube n → E) =ᵐ[I.cubeMeasure n]
      I.juxtaposeFun fun δ ↦ (x δ : I.Cube n → E) :=
  MemLp.coeFn_toLp _

theorem norm_juxtaposeLpFun (I : SubdivisionMeasureSpace) {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (x : (Fin n → Bool) → Lp E p (I.cubeMeasure n)) :
    ‖I.juxtaposeLpFun n E p hp x‖ =
      (∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x δ‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [Lp.norm_def, eLpNorm_congr_ae (I.coeFn_juxtaposeLpFun p hp x),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp
      (I.stronglyMeasurable_juxtaposeFun fun δ ↦ Lp.stronglyMeasurable (x δ)).aestronglyMeasurable,
    I.eLpNorm_juxtaposeFun_rpow (fun δ ↦ Lp.stronglyMeasurable (x δ)) hp_pos,
    ← ENNReal.toReal_rpow]
  congr 1
  rw [ENNReal.toReal_sum (fun δ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
    have hlt := (Lp.memLp (x δ)).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable (x δ)),
      one_div] at hlt
    exact ((ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp_pos)).mp hlt).ne))]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (I.cubeWeight_nonneg δ)]
  congr 1
  have hnorm : ‖x δ‖ ^ p.toReal =
      (∫⁻ a : I.Cube n, ‖(x δ : I.Cube n → E) a‖ₑ ^ p.toReal ∂(I.cubeMeasure n)).toReal := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable (x δ)),
      ← ENNReal.toReal_rpow, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne',
      Real.rpow_one]
  exact hnorm.symm

/-- The continuous `𝕜`-linear juxtaposition operator
$\gamma_\xi : L^p(\mu^n; E)^{2^n} \to L^p(\mu^n; E)$ for `1 ≤ p < ∞`. -/
noncomputable def juxtaposeLp (I : SubdivisionMeasureSpace) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    ((Fin n → Bool) → Lp E p (I.cubeMeasure n)) →L[𝕜] Lp E p (I.cubeMeasure n) :=
  LinearMap.mkContinuous
    { toFun := I.juxtaposeLpFun n E p hp
      map_add' := fun x y ↦ by
        ext1
        refine (I.coeFn_juxtaposeLpFun p hp (x + y)).trans ?_
        refine (I.juxtaposeFun_ae_eq fun δ ↦ Lp.coeFn_add (x δ) (y δ)).trans ?_
        have hadd : (fun δ : Fin n → Bool ↦ (x δ : I.Cube n → E) + (y δ : I.Cube n → E)) =
            (fun δ ↦ (x δ : I.Cube n → E)) + (fun δ ↦ (y δ : I.Cube n → E)) := rfl
        rw [hadd, I.juxtaposeFun_add]
        filter_upwards [I.coeFn_juxtaposeLpFun p hp x, I.coeFn_juxtaposeLpFun p hp y,
          Lp.coeFn_add (I.juxtaposeLpFun n E p hp x) (I.juxtaposeLpFun n E p hp y)]
          with z hzx hzy hzadd
        simp only [Pi.add_apply] at hzx hzy hzadd ⊢
        rw [hzadd, hzx, hzy]
      map_smul' := fun k x ↦ by
        ext1
        refine (I.coeFn_juxtaposeLpFun p hp (k • x)).trans ?_
        refine (I.juxtaposeFun_ae_eq fun δ ↦ Lp.coeFn_smul k (x δ)).trans ?_
        have hsmul : (fun δ : Fin n → Bool ↦ k • (x δ : I.Cube n → E)) =
            k • (fun δ : Fin n → Bool ↦ (x δ : I.Cube n → E)) := rfl
        rw [hsmul, I.juxtaposeFun_smul]
        filter_upwards [I.coeFn_juxtaposeLpFun p hp x,
          Lp.coeFn_smul k (I.juxtaposeLpFun n E p hp x)] with z hzx hzsmul
        simp only [Pi.smul_apply, RingHom.id_apply] at hzx hzsmul ⊢
        rw [hzsmul, hzx] }
    1
    fun x ↦ by
      have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
      change ‖I.juxtaposeLpFun n E p hp x‖ ≤ 1 * ‖x‖
      rw [one_mul, I.norm_juxtaposeLpFun p hp x]
      calc
        (∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x δ‖ ^ p.toReal) ^ (1 / p.toReal)
            ≤ (∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x‖ ^ p.toReal) ^ (1 / p.toReal) := by
              refine Real.rpow_le_rpow
                (Finset.sum_nonneg fun δ _ ↦ mul_nonneg (I.cubeWeight_nonneg δ) (by positivity))
                (Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm x δ) hp_pos.le)
                  (I.cubeWeight_nonneg δ))
                (by positivity)
        _ = ((∑ δ : Fin n → Bool, I.cubeWeight δ) * ‖x‖ ^ p.toReal) ^ (1 / p.toReal) := by
              rw [← Finset.sum_mul]
        _ = (‖x‖ ^ p.toReal) ^ (1 / p.toReal) := by
              rw [I.sum_cubeWeight n, one_mul]
        _ = ‖x‖ := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

@[simp]
theorem juxtaposeLp_apply (I : SubdivisionMeasureSpace) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : (Fin n → Bool) → Lp E p (I.cubeMeasure n)) :
    I.juxtaposeLp (𝕜 := 𝕜) n E p hp x = I.juxtaposeLpFun n E p hp x := by
  simp [juxtaposeLp]

theorem coeFn_juxtaposeLp (I : SubdivisionMeasureSpace) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : (Fin n → Bool) → Lp E p (I.cubeMeasure n)) :
    (I.juxtaposeLp (𝕜 := 𝕜) n E p hp x : I.Cube n → E) =ᵐ[I.cubeMeasure n]
      I.juxtaposeFun fun δ ↦ (x δ : I.Cube n → E) := by
  rw [I.juxtaposeLp_apply]
  exact I.coeFn_juxtaposeLpFun p hp x

theorem norm_juxtaposeLp (I : SubdivisionMeasureSpace) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : (Fin n → Bool) → Lp E p (I.cubeMeasure n)) :
    ‖I.juxtaposeLp (𝕜 := 𝕜) n E p hp x‖ =
      (∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x δ‖ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [I.juxtaposeLp_apply]
  exact I.norm_juxtaposeLpFun p hp x

theorem juxtaposeLp_injective (I : SubdivisionMeasureSpace) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Function.Injective (I.juxtaposeLp (𝕜 := 𝕜) n E p hp) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one Fact.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hnorm : ‖I.juxtaposeLp (𝕜 := 𝕜) n E p hp x‖ = 0 := by simp [hx]
  rw [I.norm_juxtaposeLp (𝕜 := 𝕜) n E p hp x] at hnorm
  have hsum_nonneg : 0 ≤ ∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x δ‖ ^ p.toReal :=
    Finset.sum_nonneg fun δ _ ↦ mul_nonneg (I.cubeWeight_nonneg δ) (by positivity)
  have hsum : ∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x δ‖ ^ p.toReal = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne hsum_nonneg (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos (1 / p.toReal)).ne' hnorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun δ _ ↦
      mul_nonneg (I.cubeWeight_nonneg δ) (by positivity))] at hsum
  funext δ
  have hterm := hsum δ (Finset.mem_univ δ)
  rcases mul_eq_zero.mp hterm with hw | hrpow
  · exact False.elim ((I.cubeWeight_pos δ).ne' hw)
  · have hnx : ‖x δ‖ = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (norm_nonneg (x δ)) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p.toReal).ne' hrpow
    exact norm_eq_zero.mp hnx

theorem juxtaposeLp_const (I : SubdivisionMeasureSpace) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (c : E) :
    I.juxtaposeLp (𝕜 := 𝕜) n E p hp (fun _ ↦ Lp.const p (I.cubeMeasure n) c) =
      Lp.const p (I.cubeMeasure n) c := by
  ext1
  refine (I.coeFn_juxtaposeLp (𝕜 := 𝕜) n E p hp _).trans ?_
  have hconst : ∀ _δ : Fin n → Bool,
      (Lp.const p (I.cubeMeasure n) c : I.Cube n → E) =ᵐ[I.cubeMeasure n]
        fun _ : I.Cube n ↦ c :=
    fun _ ↦ Lp.coeFn_const (p := p) (μ := I.cubeMeasure n) (c := c)
  refine (I.juxtaposeFun_ae_eq hconst).trans ?_
  refine (I.juxtaposeFun_const_ae n c).trans ?_
  exact (Lp.coeFn_const (p := p) (μ := I.cubeMeasure n) (c := c)).symm

theorem integral_juxtaposeLp (I : SubdivisionMeasureSpace) (n : ℕ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (x : (Fin n → Bool) → Lp E p (I.cubeMeasure n)) :
    ∫ y : I.Cube n, (I.juxtaposeLp (𝕜 := 𝕜) n E p hp x) y ∂(I.cubeMeasure n) =
      ∑ δ : Fin n → Bool,
        I.cubeWeight δ • ∫ u : I.Cube n, (x δ) u ∂(I.cubeMeasure n) := by
  rw [integral_congr_ae (I.coeFn_juxtaposeLp (𝕜 := 𝕜) n E p hp x)]
  exact I.integral_juxtaposeFun (fun δ ↦ Lp.stronglyMeasurable (x δ))
    fun δ ↦ (Lp.memLp (x δ)).integrable Fact.out

end JuxtaposeLp

end SubdivisionMeasureSpace

end MeasureTheory

namespace NormedSpace

open MeasureTheory SubdivisionMeasureSpace

/-- The canonical integral Banach `(Λ, τ)`-module $L^p(\mu^n; \kk)$ in $\mathscr{A}^p_\Lambda$
for a `SubdivisionMeasureSpace` `I` and `1 ≤ p < ∞`. -/
noncomputable def lpIntegralBanachModule (I : SubdivisionMeasureSpace)
    {𝕜 Λ : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Ring Λ] [Algebra 𝕜 Λ]
    (τ : Λ →ₐ[𝕜] 𝕜) (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    IntegralBanachModule 𝕜 Λ τ n p.toReal I.cubeWeight where
  carrier := AugmentedModule τ (Lp 𝕜 p (I.cubeMeasure n))
  point := AugmentedModule.ofUnderlying (Lp.const p (I.cubeMeasure n) (1 : 𝕜))
  merge :=
    { toLinearMap :=
        { toFun := fun x ↦
            AugmentedModule.ofUnderlying
              (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ AugmentedModule.toUnderlying (x δ))
          map_add' := fun x y ↦ by
            have hadd : (fun δ : Fin n → Bool ↦ AugmentedModule.toUnderlying ((x + y) δ)) =
                (fun δ ↦ AugmentedModule.toUnderlying (x δ)) +
                  (fun δ ↦ AugmentedModule.toUnderlying (y δ)) := by
              ext1 δ
              exact AugmentedModule.toUnderlying_add (x δ) (y δ)
            rw [hadd, map_add, AugmentedModule.ofUnderlying_add]
          map_smul' := fun k x ↦ by
            have hsmul : (fun δ : Fin n → Bool ↦ AugmentedModule.toUnderlying ((k • x) δ)) =
                k • (fun δ ↦ AugmentedModule.toUnderlying (x δ)) := by
              ext1 δ
              exact AugmentedModule.toUnderlying_smul_𝕜 k (x δ)
            simp only [RingHom.id_apply]
            rw [hsmul, map_smul, AugmentedModule.ofUnderlying_smul_𝕜] }
      cont := by
        refine (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp).continuous.comp (continuous_pi fun δ ↦ ?_)
        exact continuous_apply δ }
  merge_smul := fun a x ↦ by
    have hsmul : (fun δ : Fin n → Bool ↦ AugmentedModule.toUnderlying (a • x δ)) =
        τ a • (fun δ ↦ AugmentedModule.toUnderlying (x δ)) := by
      ext1 δ
      exact AugmentedModule.toUnderlying_smul a (x δ)
    change AugmentedModule.ofUnderlying
        (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ AugmentedModule.toUnderlying (a • x δ)) =
      a • AugmentedModule.ofUnderlying
        (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ AugmentedModule.toUnderlying (x δ))
    rw [hsmul, map_smul, AugmentedModule.ofUnderlying_smul]
  merge_point := by
    change AugmentedModule.ofUnderlying
        (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun _ ↦ Lp.const p (I.cubeMeasure n) (1 : 𝕜)) =
      AugmentedModule.ofUnderlying (Lp.const p (I.cubeMeasure n) (1 : 𝕜))
    rw [I.juxtaposeLp_const (𝕜 := 𝕜)]
  merge_norm_le := fun x ↦ by
    change ‖AugmentedModule.ofUnderlying
        (I.juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ AugmentedModule.toUnderlying (x δ))‖ ≤
      (∑ δ : Fin n → Bool, I.cubeWeight δ * ‖x δ‖ ^ p.toReal) ^ (1 / p.toReal)
    rw [AugmentedModule.norm_ofUnderlying]
    simpa only [AugmentedModule.norm_toUnderlying] using
      (I.norm_juxtaposeLp (𝕜 := 𝕜) n 𝕜 p hp fun δ ↦ AugmentedModule.toUnderlying (x δ)).le

end NormedSpace

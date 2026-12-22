module

public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Centered Cubes, Lattice Congruences, and Non-Autonomous Matrix Towers

Geometric, linear-algebraic, and lattice-theoretic foundations for higher-dimensional spectral
measures and non-autonomous affine infinite convolutions on $\mathbb{R}^d$:

1. **Cubes and $\mathbb{Z}^d$-reduction (`MeasureTheory`)**: the centered half-open cube
   $[-\frac{1}{2}, \frac{1}{2})^d$ (`centeredCube`), nearest-integer quotient and fractional-part
   maps (`centeredCubeQuotient`, `centeredCubeFract`), the symmetric closed unit cube $[-1, 1]^d$
   (`symmetricUnitCube`), and the $\delta$-expanded cube
   $[-\frac{1}{2} - \delta, \frac{1}{2} + \delta]^d$ (`expandedUnitCube`), reusing `unitCubeIcc`,
   `unitCubeIco`, `zLatticeVec`, `zLattice`, and `isAddFundamentalDomain_vadd_unitCubeIco` from
   `PaperLib.MeasureTheory.Integral.PeriodicCube`.
2. **Euclidean matrix operators, spectral norms, and expansiveness (`Matrix`)**: reuses
   `Matrix.toEuclideanCLM` (Mathlib) and `Matrix.toEuclideanCLE`
   (`TauCeti.Analysis.Matrix.EuclideanLin`), adding real-transpose adjoint/inner-product identities,
   lattice-vector action, the Frobenius norm bound, `invSpectralNorm` ($\|(R_{\mathbb{R}})^{-1}\|$),
   and `IsExpansiveIntMatrix` with `isExpansiveIntMatrix_of_invSpectralNorm_lt_one`.
3. **Lattice congruences and canonical reduction (`Matrix`)**: `CongruentModIntMatrix` and
   `reduceModIntMatrix`.
4. **Scaled digit images and non-autonomous towers (`Matrix`)**: `invMatrixImage`, `towerMatrix`,
   `towerDigits`, and `towerDuals`.

## Main declarations

- `MeasureTheory.centeredCube`, `MeasureTheory.centeredCube_eq_vadd_unitCubeIco`,
  `MeasureTheory.isAddFundamentalDomain_centeredCube`,
  `MeasureTheory.norm_le_sqrt_div_two_of_mem_centeredCube`, `MeasureTheory.centeredCubeQuotient`,
  `MeasureTheory.centeredCubeFract`, `MeasureTheory.existsUnique_add_zLatticeVec_mem_centeredCube`.
- `MeasureTheory.symmetricUnitCube`, `MeasureTheory.isCompact_symmetricUnitCube`,
  `MeasureTheory.norm_le_sqrt_of_mem_symmetricUnitCube`, `MeasureTheory.expandedUnitCube`,
  `MeasureTheory.add_mem_expandedUnitCube`,
  `MeasureTheory.smul_two_div_mem_symmetricUnitCube_of_mem_expandedUnitCube`.
- `Matrix.toEuclideanCLM_adjoint`, `Matrix.inner_toEuclideanCLM_left`,
  `Matrix.inner_toEuclideanCLM_right`, `Matrix.norm_toEuclideanCLM_transpose`,
  `Matrix.toEuclideanCLM_inv_apply_toEuclideanCLM_apply`, `Matrix.toEuclideanCLM_zLatticeVec`,
  `Matrix.det_map_intCast_real_ne_zero`, `Matrix.norm_toEuclideanCLM_le_frobenius`.
- `Matrix.invSpectralNorm`, `Matrix.invSpectralNorm_transpose`, `Matrix.invSpectralNorm_mul_le`,
  `Matrix.IsExpansiveIntMatrix`, `Matrix.IsExpansiveIntMatrix.det_ne_zero`,
  `Matrix.isExpansiveIntMatrix_of_invSpectralNorm_lt_one`, `Matrix.IsExpansiveIntMatrix.transpose`,
  `Matrix.isExpansiveIntMatrix_two_smul_one`, `Matrix.not_isExpansiveIntMatrix_one`,
  `Matrix.invSpectralNorm_zero_and_not_expansive`.
- `Matrix.CongruentModIntMatrix`, `Matrix.reduceModIntMatrix`,
  `Matrix.toEuclideanCLM_inv_reduceModIntMatrix`,
  `Matrix.congruentModIntMatrix_image_reduceModIntMatrix`.
- `Matrix.invMatrixImage`, `Matrix.card_invMatrixImage`, `Matrix.towerMatrix`,
  `Matrix.invSpectralNorm_towerMatrix_le_prod`, `Matrix.invSpectralNorm_towerMatrix_le_pow`,
  `Matrix.towerDigits`, `Matrix.towerDigits_split`, `Matrix.towerDuals`, `Matrix.towerDuals_split`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix Pointwise

/-! ### 1. Cubes and $\mathbb{Z}^d$-Reduction -/

namespace MeasureTheory

section CubesAndReduction

private lemma norm_le_mul_sqrt_of_coord_abs_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hc : 0 ≤ c) (hx : ∀ i : Fin d, |x i| ≤ c) : ‖x‖ ≤ c * Real.sqrt d := by
  have hsq : ‖x‖ ^ 2 ≤ (c * Real.sqrt d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, c ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hc]; exact hx i
      _ = c ^ 2 * d := by simp [mul_comm]
  exact le_of_sq_le_sq hsq (by positivity)

/-- The centered half-open fundamental cube $[-\frac{1}{2}, \frac{1}{2})^d \subset \mathbb{R}^d$. -/
def centeredCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)}

lemma centeredCube_def (d : ℕ) :
    centeredCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2)} :=
  rfl

@[simp, grind =] lemma mem_centeredCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ centeredCube d ↔ ∀ i, x i ∈ Set.Ico (-(1 / 2 : ℝ)) (1 / 2) := Iff.rfl

/-- The origin belongs to `centeredCube d`. -/
theorem zero_mem_centeredCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ centeredCube d :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `centeredCube d` is nonempty. -/
theorem nonempty_centeredCube (d : ℕ) : (centeredCube d).Nonempty := ⟨0, zero_mem_centeredCube d⟩

/-- `centeredCube d` equals `unitCubeIco d` shifted by $(-\frac{1}{2}, \dots, -\frac{1}{2})$. -/
theorem centeredCube_eq_vadd_unitCubeIco (d : ℕ) :
    centeredCube d = (WithLp.toLp 2 (fun _ : Fin d ↦ -(1 / 2 : ℝ))) +ᵥ unitCubeIco d := by
  ext x
  simp only [mem_centeredCube_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_unitCubeIco_iff, PiLp.add_apply, PiLp.neg_apply, Set.mem_Ico]
  exact forall_congr' fun _ ↦
    ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- `centeredCube d` is Borel measurable. -/
theorem measurableSet_centeredCube (d : ℕ) : MeasurableSet (centeredCube d) := by
  rw [centeredCube_eq_vadd_unitCubeIco]; exact (measurableSet_unitCubeIco d).const_vadd _

/-- The centered half-open cube $[-\frac{1}{2}, \frac{1}{2})^d$ has Lebesgue measure $1$. -/
@[simp] theorem volume_centeredCube (d : ℕ) : volume (centeredCube d) = 1 := by
  rw [centeredCube_eq_vadd_unitCubeIco, measure_vadd, volume_unitCubeIco]

/-- Lebesgue measure restricted to `centeredCube d` is a probability measure. -/
instance instIsProbabilityMeasureRestrictCenteredCube (d : ℕ) :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (centeredCube d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_centeredCube]⟩

/-- `centeredCube d` is an additive fundamental domain for $\mathbb{Z}^d$. -/
theorem isAddFundamentalDomain_centeredCube (d : ℕ) :
    IsAddFundamentalDomain (zLattice d) (centeredCube d) volume := by
  rw [centeredCube_eq_vadd_unitCubeIco]; exact isAddFundamentalDomain_vadd_unitCubeIco _

/-- Every vector in $[-\frac{1}{2}, \frac{1}{2})^d$ has Euclidean norm at most $\sqrt{d}/2$. -/
theorem norm_le_sqrt_div_two_of_mem_centeredCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ centeredCube d) : ‖x‖ ≤ Real.sqrt d / 2 := by
  have h := norm_le_mul_sqrt_of_coord_abs_le (c := 1 / 2) (by norm_num) fun i ↦ by
    have hxi := mem_centeredCube_iff.mp hx i; exact abs_le.mpr ⟨by linarith [hxi.1], hxi.2.le⟩
  linarith

/-- Every vector in $[-\frac{1}{2}, \frac{1}{2})^d$ lies in $\overline{B}(0, \sqrt{d}/2)$. -/
theorem mem_closedBall_sqrt_div_two_of_mem_centeredCube {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ centeredCube d) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d / 2) := by
  rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_sqrt_div_two_of_mem_centeredCube hx

/-- Nearest-integer lattice quotient $z \mapsto (\lfloor z_i + \frac{1}{2} \rfloor)_i$. -/
noncomputable def centeredCubeQuotient {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊z i + 1 / 2⌋

lemma centeredCubeQuotient_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    centeredCubeQuotient z = fun i ↦ ⌊z i + 1 / 2⌋ := rfl

@[simp, grind =] lemma centeredCubeQuotient_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : centeredCubeQuotient z i = ⌊z i + 1 / 2⌋ := rfl

/-- Centered fractional part $z - \mathrm{zLatticeVec}(\mathrm{centeredCubeQuotient}(z))$. -/
noncomputable def centeredCubeFract {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := z - zLatticeVec (centeredCubeQuotient z)

lemma centeredCubeFract_def {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    centeredCubeFract z = z - zLatticeVec (centeredCubeQuotient z) := rfl

@[simp, grind =] lemma centeredCubeFract_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (i : Fin d) : centeredCubeFract z i = z i - (centeredCubeQuotient z i : ℝ) := rfl

@[simp] lemma centeredCubeQuotient_zero (d : ℕ) :
    centeredCubeQuotient (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i; simp only [centeredCubeQuotient_apply, PiLp.zero_apply, zero_add, Pi.zero_apply]
  exact Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩

@[simp] lemma centeredCubeFract_zero (d : ℕ) :
    centeredCubeFract (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [centeredCubeFract_def]

/-- The centered fractional part of any vector lies in $[-\frac{1}{2}, \frac{1}{2})^d$. -/
theorem centeredCubeFract_mem_centeredCube {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    centeredCubeFract z ∈ centeredCube d := fun i ↦ by
  simp only [centeredCubeFract_apply, centeredCubeQuotient_apply, Set.mem_Ico]
  exact ⟨by linarith [Int.floor_le (z i + 1 / 2)], by linarith [Int.lt_floor_add_one (z i + 1 / 2)]⟩

/-- Reconstruction identity: $z = \mathrm{centeredCubeFract}(z) + \mathrm{zLatticeVec}(q(z))$. -/
theorem centeredCubeFract_add_zLatticeVec_quotient {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    centeredCubeFract z + zLatticeVec (centeredCubeQuotient z) = z := by
  rw [centeredCubeFract_def, sub_add_cancel]

/-- Vectors already in $[-\frac{1}{2}, \frac{1}{2})^d$ have zero lattice quotient. -/
theorem centeredCubeQuotient_eq_zero_of_mem_centeredCube {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ centeredCube d) : centeredCubeQuotient z = 0 := by
  ext i; have hzi := mem_centeredCube_iff.mp hz i
  simp only [centeredCubeQuotient_apply, Pi.zero_apply]
  exact Int.floor_eq_zero_iff.mpr ⟨by linarith [hzi.1], by linarith [hzi.2]⟩

/-- Vectors already in $[-\frac{1}{2}, \frac{1}{2})^d$ equal their own centered fractional part. -/
theorem centeredCubeFract_eq_self_of_mem_centeredCube {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ centeredCube d) : centeredCubeFract z = z := by
  rw [centeredCubeFract_def, centeredCubeQuotient_eq_zero_of_mem_centeredCube hz,
    zLatticeVec_zero, sub_zero]

@[simp] theorem centeredCubeQuotient_add_zLatticeVec {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : centeredCubeQuotient (z + zLatticeVec k) = centeredCubeQuotient z + k := by
  ext i; simp only [centeredCubeQuotient_apply, PiLp.add_apply, zLatticeVec_apply, Pi.add_apply]
  rw [add_right_comm, Int.floor_add_intCast]

@[simp] theorem centeredCubeFract_add_zLatticeVec {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) : centeredCubeFract (z + zLatticeVec k) = centeredCubeFract z := by
  rw [centeredCubeFract_def, centeredCubeQuotient_add_zLatticeVec, zLatticeVec_add,
    centeredCubeFract_def]; abel

/-- Every vector $z \in \mathbb{R}^d$ has a unique $\mathbb{Z}^d$-translate in `centeredCube d`. -/
theorem existsUnique_add_zLatticeVec_mem_centeredCube {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    ∃! k : Fin d → ℤ, z + zLatticeVec k ∈ centeredCube d := by
  refine ⟨-centeredCubeQuotient z, ?_, fun k hk ↦ ?_⟩
  · dsimp only; rw [zLatticeVec_neg, ← sub_eq_add_neg]; exact centeredCubeFract_mem_centeredCube z
  · have hq := centeredCubeQuotient_eq_zero_of_mem_centeredCube hk
    rw [centeredCubeQuotient_add_zLatticeVec] at hq; exact eq_neg_of_add_eq_zero_right hq

/-- The symmetric closed unit cube $[-1, 1]^d \subset \mathbb{R}^d$. -/
def symmetricUnitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

lemma symmetricUnitCube_def (d : ℕ) :
    symmetricUnitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl

@[simp, grind =] lemma mem_symmetricUnitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ symmetricUnitCube d ↔ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

/-- The origin belongs to `symmetricUnitCube d`. -/
theorem zero_mem_symmetricUnitCube (d : ℕ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ symmetricUnitCube d := fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `symmetricUnitCube d` is closed under negation. -/
theorem neg_mem_symmetricUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ symmetricUnitCube d) : -x ∈ symmetricUnitCube d := fun i ↦ by
  obtain ⟨h₁, h₂⟩ := mem_symmetricUnitCube_iff.mp hx i
  simp only [PiLp.neg_apply, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩

/-- Every standard coordinate basis vector lies in `symmetricUnitCube d`. -/
theorem single_one_mem_symmetricUnitCube {d : ℕ} (i : Fin d) :
    EuclideanSpace.single i (1 : ℝ) ∈ symmetricUnitCube d := fun j ↦ by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The symmetric closed cube $[-1, 1]^d$ is compact. -/
theorem isCompact_symmetricUnitCube (d : ℕ) : IsCompact (symmetricUnitCube d) := by
  have heq : symmetricUnitCube d =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; simp only [mem_symmetricUnitCube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- The symmetric closed cube $[-1, 1]^d$ is Borel measurable. -/
theorem measurableSet_symmetricUnitCube (d : ℕ) : MeasurableSet (symmetricUnitCube d) :=
  (isCompact_symmetricUnitCube d).isClosed.measurableSet

/-- Every vector in $[-1, 1]^d$ has Euclidean norm at most $\sqrt{d}$. -/
theorem norm_le_sqrt_of_mem_symmetricUnitCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ symmetricUnitCube d) : ‖x‖ ≤ Real.sqrt d := by
  simpa using norm_le_mul_sqrt_of_coord_abs_le (c := 1) zero_le_one fun i ↦
    abs_le.mpr (mem_symmetricUnitCube_iff.mp hx i)

/-- The $\delta$-expanded closed cube $[-\frac{1}{2} - \delta, \frac{1}{2} + \delta]^d$. -/
def expandedUnitCube (d : ℕ) (δ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (-(1 / 2 + δ)) (1 / 2 + δ)}

lemma expandedUnitCube_def (d : ℕ) (δ : ℝ) :
    expandedUnitCube d δ =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (-(1 / 2 + δ)) (1 / 2 + δ)} := rfl

@[simp, grind =] lemma mem_expandedUnitCube_iff {d : ℕ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ expandedUnitCube d δ ↔ ∀ i, x i ∈ Set.Icc (-(1 / 2 + δ)) (1 / 2 + δ) := Iff.rfl

/-- `centeredCube d` is contained in `expandedUnitCube d 0`. -/
theorem centeredCube_subset_expandedUnitCube_zero (d : ℕ) :
    centeredCube d ⊆ expandedUnitCube d 0 := fun _ hx i ↦ by
  have hxi := mem_centeredCube_iff.mp hx i; exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- Every vector in `expandedUnitCube d δ` has norm at most $(\frac{1}{2} + \delta)\sqrt{d}$. -/
theorem norm_le_of_mem_expandedUnitCube {d : ℕ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ expandedUnitCube d δ) : ‖x‖ ≤ (1 / 2 + δ) * Real.sqrt d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hx0 : x = 0 := Subsingleton.elim _ _; simp [hx0]
  · have h0 : 0 ≤ 1 / 2 + δ := by
      have hi := mem_expandedUnitCube_iff.mp hx ⟨0, hd⟩; linarith [hi.1, hi.2]
    exact norm_le_mul_sqrt_of_coord_abs_le h0 fun i ↦ abs_le.mpr (mem_expandedUnitCube_iff.mp hx i)

/-- Adding `y` with `‖y‖ ≤ δ₂` maps `expandedUnitCube d δ₁` into `expandedUnitCube d (δ₁ + δ₂)`. -/
theorem add_mem_expandedUnitCube {d : ℕ} {δ₁ δ₂ : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ expandedUnitCube d δ₁) (hy : ‖y‖ ≤ δ₂) :
    x + y ∈ expandedUnitCube d (δ₁ + δ₂) := fun i ↦ by
  have hxi := mem_expandedUnitCube_iff.mp hx i
  have hyb := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y i).trans hy)
  simp only [PiLp.add_apply, Set.mem_Icc]
  exact ⟨by linarith [hxi.1, hyb.1], by linarith [hxi.2, hyb.2]⟩

/-- Adding `y` with `‖y‖ ≤ δ` maps `centeredCube d` into `expandedUnitCube d δ`. -/
theorem add_mem_expandedUnitCube_of_mem_centeredCube {d : ℕ} {δ : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ centeredCube d) (hy : ‖y‖ ≤ δ) :
    x + y ∈ expandedUnitCube d δ := by
  simpa using add_mem_expandedUnitCube (centeredCube_subset_expandedUnitCube_zero d hx) hy

/-- Rescaling by $\frac{2}{1 + 2\delta}$ maps `expandedUnitCube d δ` into `symmetricUnitCube d`. -/
theorem smul_two_div_mem_symmetricUnitCube_of_mem_expandedUnitCube {d : ℕ} {δ : ℝ}
    (hδ : 0 < 1 + 2 * δ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ expandedUnitCube d δ) :
    (2 / (1 + 2 * δ)) • x ∈ symmetricUnitCube d := fun i ↦ by
  have hxi := mem_expandedUnitCube_iff.mp hx i
  have hpos : 0 < 2 / (1 + 2 * δ) := div_pos zero_lt_two hδ
  have hmul : 2 / (1 + 2 * δ) * (1 / 2 + δ) = 1 := by field_simp [hδ.ne']
  simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  exact ⟨by nlinarith [hxi.1, hpos, hmul], by nlinarith [hxi.2, hpos, hmul]⟩

end CubesAndReduction

end MeasureTheory

/-! ### 2. Euclidean Matrix Operators, Spectral Norms, and Expansive Matrices -/

namespace Matrix

section EuclideanOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Over $\mathbb{R}$, the adjoint of `toEuclideanCLM A` is the operator of $A^{\mathsf{T}}$. -/
theorem toEuclideanCLM_adjoint (A : Matrix ι ι ℝ) :
    (toEuclideanCLM (𝕜 := ℝ) A).adjoint = toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
  simpa [conjTranspose_eq_transpose_of_trivial] using adjoint_toEuclideanCLM (𝕜 := ℝ) A

/-- Moving a real matrix operator across the left inner-product slot transposes the matrix. -/
theorem inner_toEuclideanCLM_left (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪toEuclideanCLM (𝕜 := ℝ) A x, y⟫_ℝ = ⟪x, toEuclideanCLM (𝕜 := ℝ) Aᵀ y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, toEuclideanCLM_adjoint]

/-- Moving a real matrix operator across the right inner-product slot transposes the matrix. -/
theorem inner_toEuclideanCLM_right (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, toEuclideanCLM (𝕜 := ℝ) A y⟫_ℝ = ⟪toEuclideanCLM (𝕜 := ℝ) Aᵀ x, y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, toEuclideanCLM_adjoint]

/-- The Euclidean operator norm of a real matrix equals that of its transpose. -/
theorem norm_toEuclideanCLM_transpose (A : Matrix ι ι ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) Aᵀ‖ = ‖toEuclideanCLM (𝕜 := ℝ) A‖ := by
  open scoped Matrix.Norms.L2Operator in
  simpa [conjTranspose_eq_transpose_of_trivial, l2_opNorm_toEuclideanCLM] using
    l2_opNorm_conjTranspose (𝕜 := ℝ) A

/-- For $\det A \ne 0$, the operator of $A^{-1}$ is a left inverse to `toEuclideanCLM A`. -/
theorem toEuclideanCLM_inv_apply_toEuclideanCLM_apply {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0) (x : EuclideanSpace 𝕜 ι) :
    toEuclideanCLM (𝕜 := 𝕜) A⁻¹ (toEuclideanCLM (𝕜 := 𝕜) A x) = x := by
  rw [← mul_apply_eq_comp, ← map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
    map_one, one_apply_eq_self]

/-- Casting a nonsingular integer matrix to $\mathbb{R}$ preserves nonzero determinant. -/
theorem det_map_intCast_real_ne_zero {R : Matrix ι ι ℤ} (hR : R.det ≠ 0) :
    (R.map (Int.castRingHom ℝ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hR

/-- The Euclidean operator of an integer matrix acts on `zLatticeVec` via `mulVec`. -/
theorem toEuclideanCLM_zLatticeVec {d : ℕ} (R : Matrix (Fin d) (Fin d) ℤ) (k : Fin d → ℤ) :
    toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ)) (MeasureTheory.zLatticeVec k) =
      MeasureTheory.zLatticeVec (R.mulVec k) := by
  ext i; rw [toEuclideanCLM_apply_apply]; simp [MeasureTheory.zLatticeVec_apply, mulVec, dotProduct]

/-- The Euclidean operator norm of a real matrix is bounded above by its Frobenius norm. -/
theorem norm_toEuclideanCLM_le_frobenius (A : Matrix ι ι ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsum : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖toEuclideanCLM (𝕜 := ℝ) A x‖ ^ 2 ≤ (Real.sqrt (∑ i, ∑ j, A i j ^ 2) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hsum, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [toEuclideanCLM_apply_apply, Real.norm_eq_abs, sq_abs]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)
  exact le_of_sq_le_sq hsq (by positivity)

end EuclideanOperators

section SpectralNormAndExpansive

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean spectral norm $\|(R_{\mathbb{R}})^{-1}\|$ of the inverse of an integer matrix $R$.
Under Mathlib's totalized inverse, `invSpectralNorm R = 0` when $\det R = 0$; eigenvalue bounds
therefore guard `R.det ≠ 0`. -/
noncomputable def invSpectralNorm (R : Matrix ι ι ℤ) : ℝ :=
  ‖toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹‖

lemma invSpectralNorm_def (R : Matrix ι ι ℤ) :
    invSpectralNorm R = ‖toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹‖ := rfl

/-- `invSpectralNorm` is nonnegative. -/
theorem invSpectralNorm_nonneg (R : Matrix ι ι ℤ) : 0 ≤ invSpectralNorm R := norm_nonneg _

/-- The inverse spectral norm of the identity matrix is at most $1$. -/
theorem invSpectralNorm_one_le : invSpectralNorm (1 : Matrix ι ι ℤ) ≤ 1 := by
  rw [invSpectralNorm_def]
  have hmap : ((1 : Matrix ι ι ℤ).map (Int.castRingHom ℝ)) = 1 := by
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [hmap, inv_one, map_one]; exact ContinuousLinearMap.norm_id_le

/-- The inverse spectral norm is invariant under matrix transposition. -/
theorem invSpectralNorm_transpose (R : Matrix ι ι ℤ) : invSpectralNorm Rᵀ = invSpectralNorm R := by
  rw [invSpectralNorm_def, invSpectralNorm_def, Matrix.transpose_map, ← transpose_nonsing_inv]
  exact norm_toEuclideanCLM_transpose _

/-- Submultiplicativity: $\|(R_2 R_1)^{-1}\| \le \|R_1^{-1}\| \|R_2^{-1}\|$ (unconditional under
Mathlib's totalized matrix inverse over $\mathbb{R}$). -/
theorem invSpectralNorm_mul_le (R₁ R₂ : Matrix ι ι ℤ) :
    invSpectralNorm (R₂ * R₁) ≤ invSpectralNorm R₁ * invSpectralNorm R₂ := by
  rw [invSpectralNorm_def, invSpectralNorm_def, invSpectralNorm_def,
    ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
    mul_inv_rev, map_mul]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- An integer matrix $R$ is *expansive* if every complex root of its characteristic polynomial
has modulus strictly greater than $1$. -/
def IsExpansiveIntMatrix (R : Matrix ι ι ℤ) : Prop :=
  ∀ μ : ℂ, (R.map (Int.castRingHom ℂ)).charpoly.IsRoot μ → 1 < ‖μ‖

@[simp, grind =] lemma isExpansiveIntMatrix_iff (R : Matrix ι ι ℤ) :
    IsExpansiveIntMatrix R ↔
      ∀ μ : ℂ, (R.map (Int.castRingHom ℂ)).charpoly.IsRoot μ → 1 < ‖μ‖ := Iff.rfl

/-- Every expansive integer matrix has nonzero determinant. -/
theorem IsExpansiveIntMatrix.det_ne_zero {R : Matrix ι ι ℤ} (hR : IsExpansiveIntMatrix R) :
    R.det ≠ 0 := by
  intro hdet
  have hroot : (R.map (Int.castRingHom ℂ)).charpoly.IsRoot 0 := by
    rw [Polynomial.IsRoot, eval_charpoly, map_zero, zero_sub, det_neg, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, hdet]; simp
  have hlt := hR 0 hroot; norm_num at hlt

/-- Strict contractivity ($\det R \ne 0$ and $\|(R_{\mathbb{R}})^{-1}\| < 1$) implies
`IsExpansiveIntMatrix R`. -/
theorem isExpansiveIntMatrix_of_invSpectralNorm_lt_one {R : Matrix ι ι ℤ}
    (hdet : R.det ≠ 0) (hnorm : invSpectralNorm R < 1) : IsExpansiveIntMatrix R := by
  intro μ hμ
  have hdet_C : ((μ • (1 : Matrix ι ι ℂ)) - R.map (Int.castRingHom ℂ)).det = 0 := by
    have hμ' : (scalar ι μ - R.map (Int.castRingHom ℂ)).det = 0 := by
      simpa [Polynomial.IsRoot, eval_charpoly] using hμ
    rwa [scalar_apply, ← smul_one_eq_diagonal] at hμ'
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_mulVec_eq_zero_iff.mpr hdet_C
  have hRv : (R.map (Int.castRingHom ℂ)).mulVec v = μ • v := by
    have hsub : (μ • (1 : Matrix ι ι ℂ)).mulVec v - (R.map (Int.castRingHom ℂ)).mulVec v = 0 := by
      simpa [sub_mulVec] using hv_eq
    simpa [smul_mulVec] using (sub_eq_zero.mp hsub).symm
  let M : Matrix ι ι ℝ := (R.map (Int.castRingHom ℝ))⁻¹
  have hMR : M * R.map (Int.castRingHom ℝ) = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_map_intCast_real_ne_zero hdet))
  have hMC : M.map Complex.ofRealHom * R.map (Int.castRingHom ℂ) = 1 := by
    have hcast : (R.map (Int.castRingHom ℝ)).map Complex.ofRealHom = R.map (Int.castRingHom ℂ) := by
      ext i j; simp
    rw [← hcast, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, hMR, map_one]
  have hMv : (M.map Complex.ofRealHom).mulVec (μ • v) = v := by
    rw [← hRv, mulVec_mulVec, hMC, one_mulVec]
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).re)
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).im)
  have hre : ∀ i, (toEuclideanCLM (𝕜 := ℝ) M x) i = ((M.map Complex.ofRealHom).mulVec v i).re :=
    fun i ↦ by rw [toEuclideanCLM_apply_apply]; simp [mulVec, dotProduct, x]
  have him : ∀ i, (toEuclideanCLM (𝕜 := ℝ) M y) i = ((M.map Complex.ofRealHom).mulVec v i).im :=
    fun i ↦ by rw [toEuclideanCLM_apply_apply]; simp [mulVec, dotProduct, y]
  have hnorm_sq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hS_eq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [x, y, Real.norm_eq_abs, sq_abs] using hnorm_sq (v i)
  have hS_pos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [hS_eq]; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hMS_eq : ‖μ‖ ^ 2 * (‖toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 +
      ‖toEuclideanCLM (𝕜 := ℝ) M y‖ ^ 2) = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib,
      Finset.mul_sum, hS_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hvi : μ * (M.map Complex.ofRealHom).mulVec v i = v i := by
      simpa [mulVec_smul] using congrFun hMv i
    rw [hre i, him i, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, hnorm_sq, ← mul_pow,
      ← norm_mul, hvi]
  have hMnorm : ‖toEuclideanCLM (𝕜 := ℝ) M‖ = invSpectralNorm R := rfl
  have hbound : ‖toEuclideanCLM (𝕜 := ℝ) M x‖ ^ 2 + ‖toEuclideanCLM (𝕜 := ℝ) M y‖ ^ 2 ≤
      invSpectralNorm R ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hx2 := pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x) 2
    have hy2 := pow_le_pow_left₀ (norm_nonneg _) ((toEuclideanCLM (𝕜 := ℝ) M).le_opNorm y) 2
    rw [hMnorm] at hx2 hy2
    linarith [mul_pow (invSpectralNorm R) ‖x‖ 2, mul_pow (invSpectralNorm R) ‖y‖ 2]
  have hmul_le : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ ‖μ‖ ^ 2 * (invSpectralNorm R ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) :=
    hMS_eq.symm.le.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg _))
  have h1_le : 1 ^ 2 ≤ (‖μ‖ * invSpectralNorm R) ^ 2 := by
    nlinarith [mul_pow ‖μ‖ (invSpectralNorm R) 2]
  have hprod : 1 ≤ ‖μ‖ * invSpectralNorm R :=
    le_of_sq_le_sq h1_le (mul_nonneg (norm_nonneg _) (invSpectralNorm_nonneg R))
  by_contra hle; push Not at hle
  have := mul_le_mul_of_nonneg_right hle (invSpectralNorm_nonneg R); linarith

/-- Expansiveness is invariant under transposition. -/
theorem IsExpansiveIntMatrix.transpose {R : Matrix ι ι ℤ} (hR : IsExpansiveIntMatrix R) :
    IsExpansiveIntMatrix Rᵀ := fun μ hμ ↦ by
  rw [Matrix.transpose_map, charpoly_transpose] at hμ; exact hR μ hμ

/-- Positive witness: $c I$ is expansive whenever $|c| > 1$. -/
theorem isExpansiveIntMatrix_smul_one {c : ℤ} (hc : 1 < |c|) :
    IsExpansiveIntMatrix (c • (1 : Matrix ι ι ℤ)) := fun μ hμ ↦ by
  have hmap : (c • (1 : Matrix ι ι ℤ)).map (Int.castRingHom ℂ) =
      Matrix.diagonal (fun _ : ι ↦ (c : ℂ)) := by
    rw [smul_one_eq_diagonal]; ext i j; by_cases h : i = j <;> simp [h]
  rw [hmap, charpoly_diagonal] at hμ
  simp only [Polynomial.IsRoot, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨_, _, hi⟩ := hμ
  rw [sub_eq_zero.mp hi, Complex.norm_intCast]; exact_mod_cast hc

/-- Positive witness: $2 I_d$ is an expansive integer matrix. -/
theorem isExpansiveIntMatrix_two_smul_one (d : ℕ) :
    IsExpansiveIntMatrix ((2 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ)) :=
  isExpansiveIntMatrix_smul_one (by norm_num)

/-- Negative witness: for $d \ge 1$, the identity matrix $I_d$ is not expansive. -/
theorem not_isExpansiveIntMatrix_one (d : ℕ) [NeZero d] :
    ¬ IsExpansiveIntMatrix (1 : Matrix (Fin d) (Fin d) ℤ) := fun h ↦ by
  have : Nonempty (Fin d) := ⟨0⟩
  have hmap : ((1 : Matrix (Fin d) (Fin d) ℤ).map (Int.castRingHom ℂ)) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hroot : ((1 : Matrix (Fin d) (Fin d) ℤ).map (Int.castRingHom ℂ)).charpoly.IsRoot 1 := by
    rw [Polynomial.IsRoot, hmap, eval_charpoly, map_one, sub_self, det_zero]
  have hlt := h 1 hroot; norm_num at hlt

/-- Sharpness witness: for $d \ge 1$, `invSpectralNorm 0 = 0 < 1` yet `0` is not expansive. -/
theorem invSpectralNorm_zero_and_not_expansive (d : ℕ) [NeZero d] :
    invSpectralNorm (0 : Matrix (Fin d) (Fin d) ℤ) = 0 ∧
      ¬ IsExpansiveIntMatrix (0 : Matrix (Fin d) (Fin d) ℤ) := by
  have : Nonempty (Fin d) := ⟨0⟩
  refine ⟨?_, fun h ↦ h.det_ne_zero det_zero⟩
  have hmap : ((0 : Matrix (Fin d) (Fin d) ℤ).map (Int.castRingHom ℝ)) = 0 := by ext i j; simp
  rw [invSpectralNorm_def, hmap, inv_zero, map_zero, norm_zero]

end SpectralNormAndExpansive

/-! ### 3. Lattice Congruences and Canonical Reduction -/

section LatticeCongruences

variable {d : ℕ}

/-- Finite integer digit sets $B, B' \subset \mathbb{Z}^d$ are *congruent modulo $R\mathbb{Z}^d$*
if there is a bijection $e : B \simeq B'$ with $e(b) - b \in R\mathbb{Z}^d$ for all $b \in B$. -/
def CongruentModIntMatrix (R : Matrix (Fin d) (Fin d) ℤ) (B B' : Finset (Fin d → ℤ)) : Prop :=
  ∃ e : B ≃ B', ∀ b : B, ∃ k : Fin d → ℤ, (e b : Fin d → ℤ) - b.val = R.mulVec k

@[simp, grind =] lemma congruentModIntMatrix_iff {R : Matrix (Fin d) (Fin d) ℤ}
    {B B' : Finset (Fin d → ℤ)} :
    CongruentModIntMatrix R B B' ↔
      ∃ e : B ≃ B', ∀ b : B, ∃ k : Fin d → ℤ, (e b : Fin d → ℤ) - b.val = R.mulVec k := Iff.rfl

/-- Congruent finite digit sets have equal cardinalities. -/
theorem CongruentModIntMatrix.card_eq {R : Matrix (Fin d) (Fin d) ℤ} {B B' : Finset (Fin d → ℤ)}
    (h : CongruentModIntMatrix R B B') : B.card = B'.card := by
  obtain ⟨e, _⟩ := h; simpa using Fintype.card_congr e

/-- Reflexivity of `CongruentModIntMatrix`. -/
theorem CongruentModIntMatrix.refl (R : Matrix (Fin d) (Fin d) ℤ) (B : Finset (Fin d → ℤ)) :
    CongruentModIntMatrix R B B := ⟨Equiv.refl _, fun _ ↦ ⟨0, by simp⟩⟩

/-- Symmetry of `CongruentModIntMatrix`. -/
theorem CongruentModIntMatrix.symm {R : Matrix (Fin d) (Fin d) ℤ} {B B' : Finset (Fin d → ℤ)}
    (h : CongruentModIntMatrix R B B') : CongruentModIntMatrix R B' B := by
  obtain ⟨e, he⟩ := h; refine ⟨e.symm, fun b' ↦ ?_⟩
  obtain ⟨k, hk⟩ := he (e.symm b'); rw [Equiv.apply_symm_apply] at hk
  exact ⟨-k, by rw [mulVec_neg, ← hk, neg_sub]⟩

/-- Transitivity of `CongruentModIntMatrix`. -/
theorem CongruentModIntMatrix.trans {R : Matrix (Fin d) (Fin d) ℤ}
    {B₁ B₂ B₃ : Finset (Fin d → ℤ)} (h₁₂ : CongruentModIntMatrix R B₁ B₂)
    (h₂₃ : CongruentModIntMatrix R B₂ B₃) : CongruentModIntMatrix R B₁ B₃ := by
  obtain ⟨e₁, he₁⟩ := h₁₂; obtain ⟨e₂, he₂⟩ := h₂₃
  refine ⟨e₁.trans e₂, fun b ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := he₁ b; obtain ⟨k₂, hk₂⟩ := he₂ (e₁ b)
  refine ⟨k₁ + k₂, ?_⟩; rw [mulVec_add, ← hk₁, ← hk₂]; simp only [Equiv.trans_apply]; abel

/-- Positive witness: $\{0\}$ and $\{R k\}$ are congruent modulo $R\mathbb{Z}^d$. -/
theorem congruentModIntMatrix_singleton_mulVec (R : Matrix (Fin d) (Fin d) ℤ) (k : Fin d → ℤ) :
    CongruentModIntMatrix R {0} {R.mulVec k} := by
  refine ⟨{ toFun := fun _ ↦ ⟨R.mulVec k, Finset.mem_singleton_self _⟩
            invFun := fun _ ↦ ⟨0, Finset.mem_singleton_self _⟩
            left_inv := fun b ↦ Subtype.ext (Finset.mem_singleton.mp b.property).symm
            right_inv := fun b ↦ Subtype.ext
                (Finset.mem_singleton.mp b.property).symm }, fun b ↦ ⟨k, ?_⟩⟩
  simp [Finset.mem_singleton.mp b.property]

/-- Negative witness: for $d \ge 1$, $\{0\}$ and $\{e_0\}$ are incongruent modulo $2 I_d$. -/
theorem not_congruentModIntMatrix_two_smul_one (d : ℕ) [NeZero d] :
    ¬ CongruentModIntMatrix ((2 : ℤ) • (1 : Matrix (Fin d) (Fin d) ℤ))
      {0} {Pi.single (0 : Fin d) (1 : ℤ)} := by
  rintro ⟨e, he⟩; obtain ⟨k, hk⟩ := he ⟨0, Finset.mem_singleton_self 0⟩
  have heb : (e ⟨0, Finset.mem_singleton_self 0⟩ : Fin d → ℤ) = Pi.single (0 : Fin d) (1 : ℤ) :=
    Finset.mem_singleton.mp (e ⟨0, Finset.mem_singleton_self 0⟩).property
  rw [heb, sub_zero, smul_mulVec, one_mulVec] at hk
  have h0 := congrFun hk 0; simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at h0; omega

/-- Canonical representative of $b \in \mathbb{Z}^d$ mod $R\mathbb{Z}^d$ in $R[-1/2, 1/2)^d$. -/
noncomputable def reduceModIntMatrix (R : Matrix (Fin d) (Fin d) ℤ) (b : Fin d → ℤ) : Fin d → ℤ :=
  b - R.mulVec (MeasureTheory.centeredCubeQuotient
    (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b)))

lemma reduceModIntMatrix_def (R : Matrix (Fin d) (Fin d) ℤ) (b : Fin d → ℤ) :
    reduceModIntMatrix R b = b - R.mulVec (MeasureTheory.centeredCubeQuotient
      (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b))) := rfl

/-- `reduceModIntMatrix R b` differs from $b$ by an element of $R\mathbb{Z}^d$. -/
theorem reduceModIntMatrix_sub_eq_mulVec (R : Matrix (Fin d) (Fin d) ℤ) (b : Fin d → ℤ) :
    reduceModIntMatrix R b - b = R.mulVec (-MeasureTheory.centeredCubeQuotient
      (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b))) := by
  rw [reduceModIntMatrix_def, mulVec_neg, sub_sub_cancel_left]
section ReduceModAPI
variable {R : Matrix (Fin d) (Fin d) ℤ}
/-- Applying $(R_{\mathbb{R}})^{-1}$ to `reduceModIntMatrix R b` yields `centeredCubeFract`. -/
theorem toEuclideanCLM_inv_reduceModIntMatrix (hR : R.det ≠ 0) (b : Fin d → ℤ) :
    toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹
        (MeasureTheory.zLatticeVec (reduceModIntMatrix R b)) =
      MeasureTheory.centeredCubeFract
        (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b)) := by
  set q := MeasureTheory.centeredCubeQuotient
    (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b))
  rw [reduceModIntMatrix_def, MeasureTheory.zLatticeVec_sub, map_sub,
    ← toEuclideanCLM_zLatticeVec R q,
    toEuclideanCLM_inv_apply_toEuclideanCLM_apply (det_map_intCast_real_ne_zero hR),
    MeasureTheory.centeredCubeFract_def]

/-- For $\det R \ne 0$, $(R_{\mathbb{R}})^{-1}$ maps `reduceModIntMatrix R b` into the cube. -/
theorem toEuclideanCLM_inv_reduceModIntMatrix_mem_centeredCube (hR : R.det ≠ 0) (b : Fin d → ℤ) :
    toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹
        (MeasureTheory.zLatticeVec (reduceModIntMatrix R b)) ∈ MeasureTheory.centeredCube d := by
  rw [toEuclideanCLM_inv_reduceModIntMatrix hR]
  exact MeasureTheory.centeredCubeFract_mem_centeredCube _

/-- For $\det R \ne 0$, `reduceModIntMatrix R` fixes $b$ iff $R^{-1} b \in$ `centeredCube d`. -/
theorem reduceModIntMatrix_eq_self_iff (hR : R.det ≠ 0) (b : Fin d → ℤ) :
    reduceModIntMatrix R b = b ↔
      toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b) ∈
        MeasureTheory.centeredCube d :=
  ⟨fun h ↦ h ▸ toEuclideanCLM_inv_reduceModIntMatrix_mem_centeredCube hR b, fun hmem ↦ by
    rw [reduceModIntMatrix_def,
      MeasureTheory.centeredCubeQuotient_eq_zero_of_mem_centeredCube hmem, mulVec_zero, sub_zero]⟩

@[simp] theorem reduceModIntMatrix_add_mulVec (hR : R.det ≠ 0) (b k : Fin d → ℤ) :
    reduceModIntMatrix R (b + R.mulVec k) = reduceModIntMatrix R b := by
  rw [reduceModIntMatrix_def, MeasureTheory.zLatticeVec_add, map_add,
    ← toEuclideanCLM_zLatticeVec R k,
    toEuclideanCLM_inv_apply_toEuclideanCLM_apply (det_map_intCast_real_ne_zero hR),
    MeasureTheory.centeredCubeQuotient_add_zLatticeVec, mulVec_add, reduceModIntMatrix_def]; abel

/-- Two vectors have the same reduction mod $R\mathbb{Z}^d$ iff $b_1 - b_2 \in R\mathbb{Z}^d$. -/
theorem reduceModIntMatrix_eq_iff (hR : R.det ≠ 0) (b₁ b₂ : Fin d → ℤ) :
    reduceModIntMatrix R b₁ = reduceModIntMatrix R b₂ ↔ ∃ k : Fin d → ℤ, b₁ - b₂ = R.mulVec k := by
  refine ⟨fun h ↦ ⟨MeasureTheory.centeredCubeQuotient
      (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b₁)) -
      MeasureTheory.centeredCubeQuotient
      (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b₂)), ?_⟩,
    fun ⟨k, hk⟩ ↦ by
      rw [show b₁ = b₂ + R.mulVec k by rw [← hk]; abel]
      exact reduceModIntMatrix_add_mulVec hR b₂ k⟩
  rw [mulVec_sub]; funext i
  have hi := congrFun h i; simp only [reduceModIntMatrix_def, Pi.sub_apply] at hi ⊢; linarith

/-- On a digit set pairwise distinct mod $R\mathbb{Z}^d$, `reduceModIntMatrix R` is injective. -/
theorem injOn_reduceModIntMatrix (hR : R.det ≠ 0) {B : Finset (Fin d → ℤ)}
    (hdist : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∃ k : Fin d → ℤ, b₁ - b₂ = R.mulVec k) → b₁ = b₂) :
    Set.InjOn (reduceModIntMatrix R) B := fun b₁ hb₁ b₂ hb₂ heq ↦
  hdist b₁ hb₁ b₂ hb₂ ((reduceModIntMatrix_eq_iff hR b₁ b₂).mp heq)

/-- For $\det R \ne 0$, a set distinct mod $R\mathbb{Z}^d$ is congruent to its reduced image. -/
theorem congruentModIntMatrix_image_reduceModIntMatrix (hR : R.det ≠ 0) {B : Finset (Fin d → ℤ)}
    (hdist : ∀ b₁ ∈ B, ∀ b₂ ∈ B, (∃ k : Fin d → ℤ, b₁ - b₂ = R.mulVec k) → b₁ = b₂) :
    CongruentModIntMatrix R B (B.image (reduceModIntMatrix R)) := by
  have hinj := injOn_reduceModIntMatrix hR hdist
  refine ⟨Equiv.ofBijective
    (fun b : B ↦ ⟨reduceModIntMatrix R b.val, Finset.mem_image_of_mem _ b.property⟩) ?_, fun b ↦ ?_⟩
  · refine ⟨fun b₁ b₂ h ↦ Subtype.ext (hinj b₁.property b₂.property (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy; exact ⟨⟨b, hb⟩, rfl⟩
  · exact ⟨_, reduceModIntMatrix_sub_eq_mulVec R b.val⟩
end ReduceModAPI

end LatticeCongruences

/-! ### 4. Scaled Digit Images and Non-Autonomous Towers -/

section ScaledImagesAndTowers

variable {d : ℕ}

/-- The scaled image $R^{-1} B \subset \mathbb{R}^d$ of $B \subset \mathbb{Z}^d$ under
$(R_{\mathbb{R}})^{-1}$. -/
noncomputable def invMatrixImage (R : Matrix (Fin d) (Fin d) ℤ) (B : Finset (Fin d → ℤ)) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact B.image fun b ↦
    toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b)

lemma invMatrixImage_def (R : Matrix (Fin d) (Fin d) ℤ) (B : Finset (Fin d → ℤ)) :
    invMatrixImage R B = by
      classical
      exact B.image fun b ↦
        toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b) := rfl

@[simp, grind =] lemma mem_invMatrixImage_iff {R : Matrix (Fin d) (Fin d) ℤ}
    {B : Finset (Fin d → ℤ)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ invMatrixImage R B ↔
      ∃ b ∈ B, toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹
        (MeasureTheory.zLatticeVec b) = x := by
  classical
  simp [invMatrixImage_def]

@[simp] lemma invMatrixImage_empty (R : Matrix (Fin d) (Fin d) ℤ) : invMatrixImage R ∅ = ∅ := by
  ext x; simp

@[simp] lemma invMatrixImage_singleton (R : Matrix (Fin d) (Fin d) ℤ) (b : Fin d → ℤ) :
    invMatrixImage R {b} =
      {toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))⁻¹ (MeasureTheory.zLatticeVec b)} := by
  ext x; simp [eq_comm]

@[simp] theorem nonempty_invMatrixImage_iff {R : Matrix (Fin d) (Fin d) ℤ}
    {B : Finset (Fin d → ℤ)} : (invMatrixImage R B).Nonempty ↔ B.Nonempty :=
  ⟨fun ⟨_, hx⟩ ↦ let ⟨b, hb, _⟩ := mem_invMatrixImage_iff.mp hx; ⟨b, hb⟩,
   fun ⟨b, hb⟩ ↦ ⟨_, mem_invMatrixImage_iff.mpr ⟨b, hb, rfl⟩⟩⟩

/-- When $\det R \ne 0$, the scaled image $R^{-1} B$ has the same cardinality as $B$. -/
theorem card_invMatrixImage {R : Matrix (Fin d) (Fin d) ℤ} (hR : R.det ≠ 0)
    (B : Finset (Fin d → ℤ)) : (invMatrixImage R B).card = B.card := by
  classical
  rw [invMatrixImage_def]
  refine Finset.card_image_of_injective B fun b₁ b₂ h ↦ ?_
  have hdetR := det_map_intCast_real_ne_zero hR
  have h' := congrArg (toEuclideanCLM (𝕜 := ℝ) (R.map (Int.castRingHom ℝ))) h
  rw [toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdetR,
    toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdetR] at h'
  exact MeasureTheory.zLatticeVec_injective d h'

/-- Interval matrix product $\mathbf{R}_{p, q} = R_{q - 1} \cdots R_p$ ($I_d$ when $q \le p$). -/
def towerMatrix (R : ℕ → Matrix (Fin d) (Fin d) ℤ) (p : ℕ) : ℕ → Matrix (Fin d) (Fin d) ℤ
  | 0 => 1
  | q + 1 => if p ≤ q then R q * towerMatrix R p q else 1
section TowerMatrixAPI
variable (R : ℕ → Matrix (Fin d) (Fin d) ℤ)
lemma towerMatrix_zero (p : ℕ) : towerMatrix R p 0 = 1 := rfl

lemma towerMatrix_succ (p q : ℕ) :
    towerMatrix R p (q + 1) = if p ≤ q then R q * towerMatrix R p q else 1 := rfl

@[simp] theorem towerMatrix_of_le {p q : ℕ} (hq : q ≤ p) : towerMatrix R p q = 1 := by
  cases q with | zero => rfl | succ q => simp [towerMatrix_succ, show ¬ p ≤ q by omega]

/-- On the diagonal, `towerMatrix R p p = 1`. -/
theorem towerMatrix_self (p : ℕ) : towerMatrix R p p = 1 := towerMatrix_of_le R le_rfl

/-- One-step recurrence for `towerMatrix` when $p \le q$. -/
theorem towerMatrix_succ_of_le {p q : ℕ} (hpq : p ≤ q) :
    towerMatrix R p (q + 1) = R q * towerMatrix R p q := by simp [towerMatrix_succ, hpq]

@[simp] theorem towerMatrix_succ_self (p : ℕ) : towerMatrix R p (p + 1) = R p := by
  rw [towerMatrix_succ_of_le R le_rfl, towerMatrix_self, mul_one]

/-- Cocycle multiplicativity: $\mathbf{R}_{q, r} \mathbf{R}_{p, q} = \mathbf{R}_{p, r}$. -/
theorem towerMatrix_mul_towerMatrix {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    towerMatrix R q r * towerMatrix R p q = towerMatrix R p r := by
  induction r with
  | zero => obtain rfl := Nat.le_zero.mp hqr; obtain rfl := Nat.le_zero.mp hpq; simp
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hqr with rfl | hlt
    · simp
    · have hqr' := Nat.lt_succ_iff.mp hlt
      rw [towerMatrix_succ_of_le R hqr', towerMatrix_succ_of_le R (hpq.trans hqr'),
        Matrix.mul_assoc, ih hqr']

/-- Shifting the sequence by $k$ shifts the interval indices of `towerMatrix` by $k$. -/
theorem towerMatrix_shift (k p q : ℕ) :
    towerMatrix (fun i ↦ R (k + i)) p q = towerMatrix R (k + p) (k + q) := by
  induction q with | zero => simp | succ q ih =>
    by_cases hpq : p ≤ q
    · rw [towerMatrix_succ_of_le _ hpq, ih, Nat.add_succ,
        towerMatrix_succ_of_le R (Nat.add_le_add_left hpq k)]
    · rw [towerMatrix_of_le _ (by omega), towerMatrix_of_le R (by omega)]

/-- Product bound: $\|\mathbf{R}_{p, q}^{-1}\| \le \prod_{j = p}^{q - 1} \|R_j^{-1}\|$. -/
theorem invSpectralNorm_towerMatrix_le_prod (p q : ℕ) :
    invSpectralNorm (towerMatrix R p q) ≤ ∏ j ∈ Finset.Ico p q, invSpectralNorm (R j) := by
  induction q with
  | zero =>
    rw [towerMatrix_zero, Finset.Ico_eq_empty_of_le (Nat.zero_le p), Finset.prod_empty]
    exact invSpectralNorm_one_le
  | succ q ih =>
    by_cases hpq : p ≤ q
    · rw [towerMatrix_succ_of_le R hpq, Finset.prod_Ico_succ_top hpq]
      exact (invSpectralNorm_mul_le (towerMatrix R p q) (R q)).trans
        (mul_le_mul_of_nonneg_right ih (invSpectralNorm_nonneg _))
    · rw [towerMatrix_of_le R (by omega), Finset.Ico_eq_empty_of_le (by omega), Finset.prod_empty]
      exact invSpectralNorm_one_le
end TowerMatrixAPI
section TowerMatrixBounds
variable {R : ℕ → Matrix (Fin d) (Fin d) ℤ} {p q : ℕ}
/-- `towerMatrix R p q` is nonsingular whenever every factor $R_j$ ($j \in [p, q)$) is. -/
theorem det_towerMatrix_ne_zero (hR : ∀ j ∈ Finset.Ico p q, (R j).det ≠ 0) :
    (towerMatrix R p q).det ≠ 0 := by
  induction q with | zero => simp | succ q ih =>
    by_cases hpq : p ≤ q
    · rw [towerMatrix_succ_of_le R hpq, det_mul]
      exact mul_ne_zero (hR q (Finset.mem_Ico.mpr ⟨hpq, Nat.lt_succ_self q⟩))
        (ih fun j hj ↦ hR j (Finset.Ico_subset_Ico_right (Nat.le_succ q) hj))
    · rw [towerMatrix_of_le R (by omega), det_one]; exact one_ne_zero

/-- Geometric bound: if $\|R_j^{-1}\| \le \rho$ on $[p, q)$, then
$\|\mathbf{R}_{p, q}^{-1}\| \le \rho^{q - p}$. -/
theorem invSpectralNorm_towerMatrix_le_pow {ρ : ℝ}
    (hρ : ∀ j ∈ Finset.Ico p q, invSpectralNorm (R j) ≤ ρ) :
    invSpectralNorm (towerMatrix R p q) ≤ ρ ^ (q - p) :=
  (invSpectralNorm_towerMatrix_le_prod R p q).trans <|
    (Finset.prod_le_prod₀ (fun j _ ↦ invSpectralNorm_nonneg (R j)) hρ).trans_eq
      (by rw [Finset.prod_const, Nat.card_Ico])
end TowerMatrixBounds

/-- Digit tower $\mathbf{B}_{p, q} = R_{q - 1} \cdots R_{p + 1} B_p + \dots + B_{q - 1}$
($\{0\}$ when $q \le p$). -/
def towerDigits (R : ℕ → Matrix (Fin d) (Fin d) ℤ) (B : ℕ → Finset (Fin d → ℤ)) (p : ℕ) :
    ℕ → Finset (Fin d → ℤ)
  | 0 => {0}
  | q + 1 => if p ≤ q then
      (towerDigits R B p q).biUnion fun x ↦ (B q).image fun b ↦ (R q).mulVec x + b else {0}
section TowerDigitsAPI
variable (R : ℕ → Matrix (Fin d) (Fin d) ℤ) (B : ℕ → Finset (Fin d → ℤ))
lemma towerDigits_zero (p : ℕ) : towerDigits R B p 0 = {0} := rfl

lemma towerDigits_succ (p q : ℕ) :
    towerDigits R B p (q + 1) = if p ≤ q then
      (towerDigits R B p q).biUnion fun x ↦ (B q).image fun b ↦ (R q).mulVec x + b else {0} := rfl

@[simp] theorem towerDigits_of_le {p q : ℕ} (hq : q ≤ p) : towerDigits R B p q = {0} := by
  cases q with | zero => rfl | succ q => simp [towerDigits_succ, show ¬ p ≤ q by omega]

/-- On the diagonal, `towerDigits R B p p = {0}`. -/
theorem towerDigits_self (p : ℕ) : towerDigits R B p p = {0} := towerDigits_of_le R B le_rfl

/-- One-step recurrence for `towerDigits` when $p \le q$. -/
theorem towerDigits_succ_of_le {p q : ℕ} (hpq : p ≤ q) :
    towerDigits R B p (q + 1) =
      (towerDigits R B p q).biUnion fun x ↦ (B q).image fun b ↦ (R q).mulVec x + b := by
  simp [towerDigits_succ, hpq]

@[simp] theorem towerDigits_succ_self (p : ℕ) : towerDigits R B p (p + 1) = B p := by
  ext y; rw [towerDigits_succ_of_le R B le_rfl, towerDigits_self]; simp

/-- Splitting formula: $\mathbf{B}_{p, r} = \mathbf{R}_{q, r} \mathbf{B}_{p, q} +
\mathbf{B}_{q, r}$ for $p \le q \le r$. -/
theorem towerDigits_split {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    towerDigits R B p r = (towerDigits R B p q).biUnion fun x ↦
      (towerDigits R B q r).image fun y ↦ (towerMatrix R q r).mulVec x + y := by
  induction r with
  | zero => obtain rfl := Nat.le_zero.mp hqr; obtain rfl := Nat.le_zero.mp hpq; ext z; simp
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hqr with rfl | hlt
    · ext z; simp
    · have hqr' := Nat.lt_succ_iff.mp hlt; ext z
      rw [towerDigits_succ_of_le R B (hpq.trans hqr'), ih hqr']
      simp only [Finset.mem_biUnion, Finset.mem_image, towerDigits_succ_of_le R B hqr']
      constructor
      · rintro ⟨_, ⟨x, hx, w, hw, rfl⟩, b, hb, rfl⟩
        refine ⟨x, hx, (R r).mulVec w + b, ⟨w, hw, b, hb, rfl⟩, ?_⟩
        rw [towerMatrix_succ_of_le R hqr', mulVec_add, mulVec_mulVec, add_assoc]
      · rintro ⟨x, hx, _, ⟨w, hw, b, hb, rfl⟩, rfl⟩
        refine ⟨(towerMatrix R q r).mulVec x + w, ⟨x, hx, w, hw, rfl⟩, b, hb, ?_⟩
        rw [towerMatrix_succ_of_le R hqr', mulVec_add, mulVec_mulVec, add_assoc]

/-- Shifting $(R, B)$ by $k$ shifts the interval indices of `towerDigits` by $k$. -/
theorem towerDigits_shift (k p q : ℕ) :
    towerDigits (fun i ↦ R (k + i)) (fun i ↦ B (k + i)) p q = towerDigits R B (k + p) (k + q) := by
  induction q with | zero => simp | succ q ih =>
    by_cases hpq : p ≤ q
    · rw [towerDigits_succ_of_le _ _ hpq, ih, Nat.add_succ,
        towerDigits_succ_of_le R B (Nat.add_le_add_left hpq k)]
    · rw [towerDigits_of_le _ _ (by omega), towerDigits_of_le R B (by omega)]
end TowerDigitsAPI
section TowerDigitsMem
variable {R : ℕ → Matrix (Fin d) (Fin d) ℤ} {B : ℕ → Finset (Fin d → ℤ)} {p q : ℕ}
/-- Membership characterization for one step of `towerDigits`. -/
theorem mem_towerDigits_succ_of_le (hpq : p ≤ q) {y : Fin d → ℤ} :
    y ∈ towerDigits R B p (q + 1) ↔
      ∃ x ∈ towerDigits R B p q, ∃ b ∈ B q, (R q).mulVec x + b = y := by
  rw [towerDigits_succ_of_le R B hpq]; simp only [Finset.mem_biUnion, Finset.mem_image]

/-- `towerDigits R B p q` is nonempty whenever every $B_j$ for $j \in [p, q)$ is nonempty. -/
theorem nonempty_towerDigits (hB : ∀ j ∈ Finset.Ico p q, (B j).Nonempty) :
    (towerDigits R B p q).Nonempty := by
  induction q with | zero => exact ⟨0, by simp⟩ | succ q ih =>
    by_cases hpq : p ≤ q
    · obtain ⟨x, hx⟩ := ih fun j hj ↦ hB j (Finset.Ico_subset_Ico_right (Nat.le_succ q) hj)
      obtain ⟨b, hb⟩ := hB q (Finset.mem_Ico.mpr ⟨hpq, Nat.lt_succ_self q⟩)
      exact ⟨(R q).mulVec x + b, (mem_towerDigits_succ_of_le hpq).mpr ⟨x, hx, b, hb, rfl⟩⟩
    · rw [towerDigits_of_le R B (by omega)]; exact Finset.singleton_nonempty 0
end TowerDigitsMem

/-- Dual frequency tower $\mathbf{L}_{p, q} = L_p + \mathbf{R}_{p, p+1}^{\mathsf{T}} L_{p+1} +
\dots + \mathbf{R}_{p, q-1}^{\mathsf{T}} L_{q-1}$ ($\{0\}$ when $q \le p$). -/
def towerDuals (R : ℕ → Matrix (Fin d) (Fin d) ℤ) (L : ℕ → Finset (Fin d → ℤ)) (p : ℕ) :
    ℕ → Finset (Fin d → ℤ)
  | 0 => {0}
  | q + 1 => if p ≤ q then (towerDuals R L p q).biUnion fun x ↦
      (L q).image fun l ↦ x + (towerMatrix R p q)ᵀ.mulVec l else {0}
section TowerDualsAPI
variable (R : ℕ → Matrix (Fin d) (Fin d) ℤ) (L : ℕ → Finset (Fin d → ℤ))
lemma towerDuals_zero (p : ℕ) : towerDuals R L p 0 = {0} := rfl

lemma towerDuals_succ (p q : ℕ) :
    towerDuals R L p (q + 1) = if p ≤ q then (towerDuals R L p q).biUnion fun x ↦
      (L q).image fun l ↦ x + (towerMatrix R p q)ᵀ.mulVec l else {0} := rfl

@[simp] theorem towerDuals_of_le {p q : ℕ} (hq : q ≤ p) : towerDuals R L p q = {0} := by
  cases q with | zero => rfl | succ q => simp [towerDuals_succ, show ¬ p ≤ q by omega]

/-- On the diagonal, `towerDuals R L p p = {0}`. -/
theorem towerDuals_self (p : ℕ) : towerDuals R L p p = {0} := towerDuals_of_le R L le_rfl

/-- One-step recurrence for `towerDuals` when $p \le q$. -/
theorem towerDuals_succ_of_le {p q : ℕ} (hpq : p ≤ q) :
    towerDuals R L p (q + 1) = (towerDuals R L p q).biUnion fun x ↦
      (L q).image fun l ↦ x + (towerMatrix R p q)ᵀ.mulVec l := by simp [towerDuals_succ, hpq]

@[simp] theorem towerDuals_succ_self (p : ℕ) : towerDuals R L p (p + 1) = L p := by
  ext y; rw [towerDuals_succ_of_le R L le_rfl, towerDuals_self, towerMatrix_self]; simp

/-- Splitting formula: $\mathbf{L}_{p, r} = \mathbf{L}_{p, q} +
\mathbf{R}_{p, q}^{\mathsf{T}} \mathbf{L}_{q, r}$ for $p \le q \le r$. -/
theorem towerDuals_split {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    towerDuals R L p r = (towerDuals R L p q).biUnion fun x ↦
      (towerDuals R L q r).image fun y ↦ x + (towerMatrix R p q)ᵀ.mulVec y := by
  induction r with
  | zero => obtain rfl := Nat.le_zero.mp hqr; obtain rfl := Nat.le_zero.mp hpq; ext z; simp
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hqr with rfl | hlt
    · ext z; simp
    · have hqr' := Nat.lt_succ_iff.mp hlt
      have htrans : (towerMatrix R p r)ᵀ = (towerMatrix R p q)ᵀ * (towerMatrix R q r)ᵀ := by
        rw [← transpose_mul, towerMatrix_mul_towerMatrix R hpq hqr']
      ext z; rw [towerDuals_succ_of_le R L (hpq.trans hqr'), ih hqr']
      simp only [Finset.mem_biUnion, Finset.mem_image, towerDuals_succ_of_le R L hqr']
      constructor
      · rintro ⟨_, ⟨x, hx, w, hw, rfl⟩, l, hl, rfl⟩
        refine ⟨x, hx, w + (towerMatrix R q r)ᵀ.mulVec l, ⟨w, hw, l, hl, rfl⟩, ?_⟩
        rw [htrans, mulVec_add, mulVec_mulVec, add_assoc]
      · rintro ⟨x, hx, _, ⟨w, hw, l, hl, rfl⟩, rfl⟩
        refine ⟨x + (towerMatrix R p q)ᵀ.mulVec w, ⟨x, hx, w, hw, rfl⟩, l, hl, ?_⟩
        rw [htrans, mulVec_add, mulVec_mulVec, add_assoc]

/-- Shifting $(R, L)$ by $k$ shifts the interval indices of `towerDuals` by $k$. -/
theorem towerDuals_shift (k p q : ℕ) :
    towerDuals (fun i ↦ R (k + i)) (fun i ↦ L (k + i)) p q = towerDuals R L (k + p) (k + q) := by
  induction q with | zero => simp | succ q ih =>
    by_cases hpq : p ≤ q
    · rw [towerDuals_succ_of_le _ _ hpq, ih, towerMatrix_shift R k p q, Nat.add_succ,
        towerDuals_succ_of_le R L (Nat.add_le_add_left hpq k)]
    · rw [towerDuals_of_le _ _ (by omega), towerDuals_of_le R L (by omega)]
end TowerDualsAPI
section TowerDualsMem
variable {R : ℕ → Matrix (Fin d) (Fin d) ℤ} {L : ℕ → Finset (Fin d → ℤ)} {p q : ℕ}
/-- Membership characterization for one step of `towerDuals`. -/
theorem mem_towerDuals_succ_of_le (hpq : p ≤ q) {y : Fin d → ℤ} :
    y ∈ towerDuals R L p (q + 1) ↔
      ∃ x ∈ towerDuals R L p q, ∃ l ∈ L q, x + (towerMatrix R p q)ᵀ.mulVec l = y := by
  rw [towerDuals_succ_of_le R L hpq]; simp only [Finset.mem_biUnion, Finset.mem_image]

/-- `towerDuals R L p q` is nonempty whenever every $L_j$ for $j \in [p, q)$ is nonempty. -/
theorem nonempty_towerDuals (hL : ∀ j ∈ Finset.Ico p q, (L j).Nonempty) :
    (towerDuals R L p q).Nonempty := by
  induction q with | zero => exact ⟨0, by simp⟩ | succ q ih =>
    by_cases hpq : p ≤ q
    · obtain ⟨x, hx⟩ := ih fun j hj ↦ hL j (Finset.Ico_subset_Ico_right (Nat.le_succ q) hj)
      obtain ⟨l, hl⟩ := hL q (Finset.mem_Ico.mpr ⟨hpq, Nat.lt_succ_self q⟩)
      exact ⟨x + (towerMatrix R p q)ᵀ.mulVec l,
        (mem_towerDuals_succ_of_le hpq).mpr ⟨x, hx, l, hl, rfl⟩⟩
    · rw [towerDuals_of_le R L (by omega)]; exact Finset.singleton_nonempty 0

/-- If $0 \in L_j$ for every $j \in [p, q)$, then $0 \in \mathbf{L}_{p, q}$. -/
theorem zero_mem_towerDuals (hL : ∀ j ∈ Finset.Ico p q, (0 : Fin d → ℤ) ∈ L j) :
    (0 : Fin d → ℤ) ∈ towerDuals R L p q := by
  induction q with | zero => simp | succ q ih =>
    by_cases hpq : p ≤ q
    · have h0x := ih fun j hj ↦ hL j (Finset.Ico_subset_Ico_right (Nat.le_succ q) hj)
      have h0l := hL q (Finset.mem_Ico.mpr ⟨hpq, Nat.lt_succ_self q⟩)
      exact (mem_towerDuals_succ_of_le hpq).mpr ⟨0, h0x, 0, h0l, by simp⟩
    · rw [towerDuals_of_le R L (by omega)]; exact Finset.mem_singleton_self 0

/-- If $p \le q$ and $0 \in L_q$, then $\mathbf{L}_{p, q} \subseteq \mathbf{L}_{p, q + 1}$. -/
theorem towerDuals_subset_succ (hpq : p ≤ q) (h0 : (0 : Fin d → ℤ) ∈ L q) :
    towerDuals R L p q ⊆ towerDuals R L p (q + 1) := fun x hx ↦
  (mem_towerDuals_succ_of_le hpq).mpr ⟨x, hx, 0, h0, by simp⟩

/-- Monotonicity of `towerDuals` in the upper endpoint when $0 \in L_j$ for $j \in [q, r)$. -/
theorem towerDuals_mono {r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r)
    (h0 : ∀ j ∈ Finset.Ico q r, (0 : Fin d → ℤ) ∈ L j) :
    towerDuals R L p q ⊆ towerDuals R L p r := fun x hx ↦ by
  rw [towerDuals_split R L hpq hqr]
  exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨0, zero_mem_towerDuals h0, by simp⟩⟩
end TowerDualsMem

end ScaledImagesAndTowers

end Matrix

module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Inhomogeneous
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.TorusLinearForm
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Inhomogeneous Diophantine Approximation of Affine Forms: Carriers and Basic Sets

This module develops the foundational carriers, norms, inhomogeneous well-approximable sets,
Khintchine–Groshev rate classes, Kurzweil covering sets, and badly approximable affine systems
under standard Lean axioms for systems of $m$ real affine forms in $n$ integer variables.

## Main declarations

- `DiophantineApproximation.unitCubeVec`, `DiophantineApproximation.unitCubeMat`,
  `DiophantineApproximation.hausdorffMeasure_matrix_real`,
  `DiophantineApproximation.mat11Equiv`, `DiophantineApproximation.vec1Equiv`: unit cubes,
  Hausdorff-to-Lebesgue identification on real matrices, and $1$-dimensional linear isometries.
- `DiophantineApproximation.intVecSupNorm`, `DiophantineApproximation.distIntVec`,
  `DiophantineApproximation.affineResidual`, `DiophantineApproximation.padFirstColSing`:
  supremum norm on $\mathbb{Z}^n$, nearest-integer supremum distance on $\mathbb{R}^m$,
  affine residual $A\bm{q} - \bm{\gamma}$, and horizontal matrix padding.
- `DiophantineApproximation.inhomWellApproxPairs`,
  `DiophantineApproximation.inhomWellApproxMat`,
  `DiophantineApproximation.inhomWellApproxVec`,
  `DiophantineApproximation.mem_inhomWellApproxMat_iff_mem_inhomApproximableSet`,
  `DiophantineApproximation.IsDivergentApproxRate`,
  `DiophantineApproximation.IsConvergentApproxRate`, `DiophantineApproximation.kurzweilSet`:
  inhomogeneously $\psi$-approximable sets, rate classes, and Kurzweil's universal covering set.
- `DiophantineApproximation.badlyApproxAffine`, `DiophantineApproximation.badlyApproxMat`,
  `DiophantineApproximation.badlyApproxVec`, `DiophantineApproximation.mem_badlyApproxAffine_iff`,
  `DiophantineApproximation.notMem_badlyApproxAffine_iff`,
  `DiophantineApproximation.mem_badlyApproxMat_zero_iff`: badly approximable systems of affine
  forms and explicit quantifier characterizations.

## References

* Bing Li, Bo Wang, *Ramírez's problems and fibers on well approximable set of systems of affine
  forms*, arXiv:2504.02583 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace DiophantineApproximation

/-! ### Unit Cubes, Matrix-Vector Isometries, Norms, and Affine Residuals -/

/-- Compatibility Borel-space instance on `Matrix (Fin m) (Fin n) ℝ` for the topology induced by
`Matrix.Norms.Elementwise`. -/
@[expose] scoped instance instBorelSpaceMatrixElementwise (m n : ℕ) :
    @BorelSpace (Matrix (Fin m) (Fin n) ℝ)
      PseudoEMetricSpace.toUniformSpace.toTopologicalSpace inferInstance :=
  inferInstanceAs (BorelSpace (Fin m → Fin n → ℝ))

/-- The coordinatewise half-open unit cube $[0, 1)^m \subseteq \mathbb{R}^m$. -/
@[expose] def unitCubeVec (m : ℕ) : Set (Fin m → ℝ) := unitCube (Fin m)

/-- Definitional equality for `DiophantineApproximation.unitCubeVec`. -/
theorem unitCubeVec_def (m : ℕ) : unitCubeVec m = Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 := by rfl

/-- Membership characterization for `DiophantineApproximation.unitCubeVec`: every coordinate
belongs to $[0, 1)$. -/
@[simp, grind =] theorem mem_unitCubeVec {m : ℕ} {γ : Fin m → ℝ} :
    γ ∈ unitCubeVec m ↔ ∀ i, γ i ∈ Set.Ico (0 : ℝ) 1 := by simp [unitCubeVec_def]

/-- The zero vector belongs to `DiophantineApproximation.unitCubeVec m`. -/
theorem zero_mem_unitCubeVec (m : ℕ) : (0 : Fin m → ℝ) ∈ unitCubeVec m := by
  simp [mem_unitCubeVec]

/-- Borel measurability of `DiophantineApproximation.unitCubeVec m`. -/
@[measurability] theorem measurableSet_unitCubeVec (m : ℕ) : MeasurableSet (unitCubeVec m) :=
  measurableSet_unitCube

/-- The $m$-dimensional Lebesgue volume of `DiophantineApproximation.unitCubeVec m` equals $1$. -/
@[simp] theorem volume_unitCubeVec (m : ℕ) : volume (unitCubeVec m) = 1 :=
  volume_unitCube (Fin m)

/-- The entrywise half-open unit cube $[0, 1)^{m \times n}$ of real $m \times n$ matrices. -/
@[expose] def unitCubeMat (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) := (Set.Ico (0 : ℝ) 1).matrix

/-- Definitional equality for `DiophantineApproximation.unitCubeMat`. -/
theorem unitCubeMat_def (m n : ℕ) : unitCubeMat m n = (Set.Ico (0 : ℝ) 1).matrix := by rfl

/-- Membership characterization for `DiophantineApproximation.unitCubeMat`: every entry belongs
to $[0, 1)$. -/
@[simp, grind =] theorem mem_unitCubeMat {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ unitCubeMat m n ↔ ∀ i j, A i j ∈ Set.Ico (0 : ℝ) 1 := by rfl

/-- The zero matrix belongs to `DiophantineApproximation.unitCubeMat m n`. -/
theorem zero_mem_unitCubeMat (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ unitCubeMat m n :=
  by simp [mem_unitCubeMat]

/-- Borel measurability of `DiophantineApproximation.unitCubeMat m n`. -/
@[measurability] theorem measurableSet_unitCubeMat (m n : ℕ) : MeasurableSet (unitCubeMat m n) := by
  have heq : unitCubeMat m n =
      ⋂ (i : Fin m) (j : Fin n), (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) ⁻¹' Set.Ico 0 1 := by
    ext A; simp
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_Ico.preimage Matrix.measurable_apply

/-- The $mn$-dimensional Lebesgue volume of `DiophantineApproximation.unitCubeMat m n` equals
$1$. -/
@[simp] theorem volume_unitCubeMat (m n : ℕ) : volume (unitCubeMat m n) = 1 := by
  have hmp := Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin n) ℝ
  rw [← hmp.measure_preimage (measurableSet_unitCubeMat m n).nullMeasurableSet]
  have hpre : Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ ⁻¹' unitCubeMat m n =
      Set.univ.pi fun _ : Fin m ↦ unitCubeVec n := by ext M; simp [mem_unitCubeMat, mem_unitCubeVec]
  rw [hpre, volume_pi, Measure.pi_pi]; simp [volume_unitCubeVec]

/-- Uncurrying linear isometry equivalence identifying `Matrix (Fin m) (Fin n) ℝ` (equipped with
the elementwise supremum norm) with `(Fin m × Fin n) → ℝ`. -/
@[expose] noncomputable def matEquivPi (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] (Fin m × Fin n → ℝ) where
  toFun A p := A p.1 p.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' A := by
    change ‖fun p : Fin m × Fin n ↦ A p.1 p.2‖ = ‖A‖
    rw [Matrix.norm_eq_sup_sup_nnNorm, Pi.norm_def]; congr 1
    rw [← Finset.univ_product_univ, Finset.sup_product_left]

/-- `DiophantineApproximation.matEquivPi` preserves product Lebesgue measure. -/
theorem volume_preserving_matEquivPi (m n : ℕ) :
    MeasurePreserving (matEquivPi m n) volume volume := by
  let e : Fin m × Fin n ≃ (Σ _ : Fin m, Fin n) := (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm
  have ho := (Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin n) ℝ).symm
    (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ)
  have hc := (TauCeti.measurePreserving_piCurry
    (fun _ : Fin m ↦ fun _ : Fin n ↦ (volume : Measure ℝ))).symm (MeasurableEquiv.piCurry _)
  have hr := (measurePreserving_piCongrLeft
    (fun _ : (Σ _ : Fin m, Fin n) ↦ (volume : Measure ℝ)) e).symm (MeasurableEquiv.piCongrLeft _ e)
  rw [volume_pi] at ho
  rw [show (volume : Measure (Fin m × Fin n → ℝ)) = Measure.pi fun _ ↦ volume from volume_pi]
  exact (hr.comp (hc.comp ho)).congr (matEquivPi m n).continuous.measurable
    (ae_of_all _ fun _ ↦ rfl)

/-- On `Matrix (Fin m) (Fin n) ℝ` equipped with the elementwise supremum metric, the
$mn$-dimensional Hausdorff measure coincides with Lebesgue `volume`. -/
theorem hausdorffMeasure_matrix_real (m n : ℕ) :
    (μH[(m * n : ℝ)] : Measure (Matrix (Fin m) (Fin n) ℝ)) = volume := by
  ext S hS
  have hcard : (m * n : ℝ) = (Fintype.card (Fin m × Fin n) : ℕ) := by simp
  rw [hcard, ← (matEquivPi m n).isometry.hausdorffMeasure_image
      (Or.inr (matEquivPi m n).surjective) S, hausdorffMeasure_pi_real]
  have hpre : (matEquivPi m n).symm ⁻¹' S = matEquivPi m n '' S :=
    ((matEquivPi m n).toEquiv.image_eq_preimage_symm S).symm
  have hmp := (volume_preserving_matEquivPi m n).symm
    (matEquivPi m n).toHomeomorph.toMeasurableEquiv
  rw [← hpre]; exact hmp.measure_preimage hS.nullMeasurableSet

/-- Canonical linear isometry equivalence identifying $1 \times 1$ real matrices with
$\mathbb{R}$. -/
@[expose] noncomputable def mat11Equiv : Matrix (Fin 1) (Fin 1) ℝ ≃ₗᵢ[ℝ] ℝ where
  toFun A := A 0 0
  invFun x := Matrix.of fun _ _ ↦ x
  left_inv A := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' A := by change ‖A 0 0‖ = ‖A‖; simp [Matrix.norm_eq_sup_sup_nnNorm]

@[simp] theorem mat11Equiv_apply (A : Matrix (Fin 1) (Fin 1) ℝ) : mat11Equiv A = A 0 0 := by rfl

@[simp] theorem mat11Equiv_symm_apply (x : ℝ) (i j : Fin 1) : mat11Equiv.symm x i j = x := by rfl

/-- `DiophantineApproximation.mat11Equiv` preserves $1$-dimensional Lebesgue measure. -/
theorem volume_preserving_mat11Equiv : MeasurePreserving mat11Equiv volume volume where
  measurable := mat11Equiv.continuous.measurable
  map_eq := by
    ext S hS
    rw [Measure.map_apply mat11Equiv.continuous.measurable hS, ← hausdorffMeasure_matrix_real 1 1]
    simp only [Nat.cast_one, mul_one]; rw [← hausdorffMeasure_real]
    have hpre : mat11Equiv ⁻¹' S = mat11Equiv.symm '' S :=
      (mat11Equiv.symm.toEquiv.image_eq_preimage_symm S).symm
    rw [hpre, mat11Equiv.symm.isometry.hausdorffMeasure_image (Or.inr mat11Equiv.symm.surjective)]

/-- Canonical linear isometry equivalence identifying `Fin 1 → ℝ` with $\mathbb{R}$. -/
@[expose] noncomputable def vec1Equiv : (Fin 1 → ℝ) ≃ₗᵢ[ℝ] ℝ where
  toFun v := v 0
  invFun x _ := x
  left_inv v := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by change ‖v 0‖ = ‖v‖; simp [Pi.norm_def]

@[simp] theorem vec1Equiv_apply (v : Fin 1 → ℝ) : vec1Equiv v = v 0 := by rfl

@[simp] theorem vec1Equiv_symm_apply (x : ℝ) (i : Fin 1) : vec1Equiv.symm x i = x := by rfl

/-- `DiophantineApproximation.vec1Equiv` preserves $1$-dimensional Lebesgue measure. -/
theorem volume_preserving_vec1Equiv : MeasurePreserving vec1Equiv volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).congr vec1Equiv.continuous.measurable
    (ae_of_all _ fun _ ↦ rfl)

/-! ### Integer Supremum Norm, Nearest-Integer Vector Distance, and Affine Residual -/

/-- Supremum norm $\|\bm{q}\| = \max_j |q_j| \in \mathbb{N}$ of an integer vector
$\bm{q} \in \mathbb{Z}^n$. -/
@[expose] def intVecSupNorm {n : ℕ} (q : Fin n → ℤ) : ℕ := Int.supNorm q

theorem intVecSupNorm_def {n : ℕ} (q : Fin n → ℤ) :
    intVecSupNorm q = Finset.univ.sup fun j ↦ (q j).natAbs := by rfl

theorem natAbs_le_intVecSupNorm {n : ℕ} (q : Fin n → ℤ) (j : Fin n) :
    (q j).natAbs ≤ intVecSupNorm q := Int.natAbs_le_supNorm q j

theorem intVecSupNorm_le_iff {n : ℕ} {q : Fin n → ℤ} {N : ℕ} :
    intVecSupNorm q ≤ N ↔ ∀ j : Fin n, (q j).natAbs ≤ N := by
  simp [intVecSupNorm, Int.supNorm_def, Finset.sup_le_iff]

@[simp, grind =] theorem intVecSupNorm_zero {n : ℕ} : intVecSupNorm (0 : Fin n → ℤ) = 0 :=
  Int.supNorm_zero

@[simp, grind =] theorem intVecSupNorm_eq_zero_iff {n : ℕ} {q : Fin n → ℤ} :
    intVecSupNorm q = 0 ↔ q = 0 := Int.supNorm_eq_zero_iff

theorem intVecSupNorm_pos_iff {n : ℕ} {q : Fin n → ℤ} : 1 ≤ intVecSupNorm q ↔ q ≠ 0 :=
  ⟨fun h hq ↦ by rw [hq, intVecSupNorm_zero] at h; omega, Int.supNorm_pos_of_ne_zero⟩

theorem exists_natAbs_eq_intVecSupNorm {n : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0) :
    ∃ j : Fin n, (q j).natAbs = intVecSupNorm q := by
  obtain ⟨j₀, _⟩ := Function.ne_iff.mp hq
  have : Nonempty (Fin n) := ⟨j₀⟩
  exact Int.exists_natAbs_eq_supNorm q

@[simp, grind =] theorem intVecSupNorm_neg {n : ℕ} (q : Fin n → ℤ) :
    intVecSupNorm (-q) = intVecSupNorm q := Int.supNorm_neg q

theorem intVecSupNorm_zsmul {n : ℕ} (k : ℤ) (q : Fin n → ℤ) :
    intVecSupNorm (k • q) = k.natAbs * intVecSupNorm q := Int.supNorm_smul k q

theorem intVecSupNorm_add_le {n : ℕ} (q₁ q₂ : Fin n → ℤ) :
    intVecSupNorm (q₁ + q₂) ≤ intVecSupNorm q₁ + intVecSupNorm q₂ := by
  rw [intVecSupNorm_le_iff]; intro j
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (natAbs_le_intVecSupNorm q₁ j) (natAbs_le_intVecSupNorm q₂ j))

theorem intVecSupNorm_sub_le {n : ℕ} (q₁ q₂ : Fin n → ℤ) :
    intVecSupNorm (q₁ - q₂) ≤ intVecSupNorm q₁ + intVecSupNorm q₂ := by
  simpa [sub_eq_add_neg] using intVecSupNorm_add_le q₁ (-q₂)

/-- The finite supremum-norm ball $\{\bm{q} \in \mathbb{Z}^n : \|\bm{q}\| \le N\}$. -/
@[expose] def intVecSupBallFinset (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

@[simp, grind =] theorem mem_intVecSupBallFinset {n N : ℕ} {q : Fin n → ℤ} :
    q ∈ intVecSupBallFinset n N ↔ intVecSupNorm q ≤ N := by
  rw [intVecSupBallFinset, Fintype.mem_piFinset, intVecSupNorm_le_iff]
  exact forall_congr' fun _ ↦ by rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]

@[simp] theorem card_intVecSupBallFinset (n N : ℕ) :
    (intVecSupBallFinset n N).card = (2 * N + 1) ^ n := by
  rw [intVecSupBallFinset, Fintype.card_piFinset_const, Int.card_Icc]; congr 1; omega

theorem finite_intVecSupNorm_le (n N : ℕ) : {q : Fin n → ℤ | intVecSupNorm q ≤ N}.Finite :=
  (intVecSupBallFinset n N).finite_toSet.subset fun _ hq ↦ mem_intVecSupBallFinset.mpr hq

theorem finite_intVecSupNorm_eq (n t : ℕ) : {q : Fin n → ℤ | intVecSupNorm q = t}.Finite :=
  (finite_intVecSupNorm_le n t).subset fun _ hq ↦ hq.le

/-- The finite supremum-norm shell $\{\bm{q} \in \mathbb{Z}^n : \|\bm{q}\| = t\}$. -/
@[expose] noncomputable def intVecSupShellFinset (n t : ℕ) : Finset (Fin n → ℤ) :=
  Int.shellFinset (Fin n) t

@[simp, grind =] theorem mem_intVecSupShellFinset {n t : ℕ} {q : Fin n → ℤ} :
    q ∈ intVecSupShellFinset n t ↔ intVecSupNorm q = t :=
  Int.mem_shellFinset

/-- Shell cardinality bound $|\{\bm{q} \in \mathbb{Z}^n : \|\bm{q}\| = t\}| \le 2n (3t)^{n-1}$
for $t \ge 1$. -/
theorem card_intVecSupShellFinset_le (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ((intVecSupShellFinset n t).card : ℝ) ≤
      2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (t : ℝ) ^ (n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : intVecSupShellFinset 0 t = ∅ := Finset.eq_empty_of_forall_notMem fun q hq ↦ by
      rw [mem_intVecSupShellFinset, Subsingleton.elim q 0, intVecSupNorm_zero] at hq; omega
    simp [hemp]
  · exact_mod_cast Int.card_shellFinset_le hn ht

/-- Characterization of infinite subsets of $\mathbb{Z}^n$ via unboundedness of
`DiophantineApproximation.intVecSupNorm`. -/
theorem infinite_intVec_iff_forall_exists_gt {n : ℕ} {P : (Fin n → ℤ) → Prop} :
    {q : Fin n → ℤ | P q}.Infinite ↔ ∀ N : ℕ, ∃ q : Fin n → ℤ, N < intVecSupNorm q ∧ P q := by
  refine ⟨fun hinf N ↦ ?_, fun hunb hfin ↦ ?_⟩
  · obtain ⟨q, hP, hN⟩ := (hinf.sdiff (finite_intVecSupNorm_le n N)).nonempty
    exact ⟨q, not_le.mp hN, hP⟩
  · obtain ⟨B, hB⟩ := (hfin.image intVecSupNorm).bddAbove
    obtain ⟨q, hgt, hP⟩ := hunb B; exact hgt.not_ge (hB ⟨q, hP, rfl⟩)

/-- Torus supremum distance $\langle \bm{y} \rangle = \max_{i} \|y_i\|_{\mathbb{Z}}$ from
$\bm{y} \in \mathbb{R}^m$ to the integer lattice $\mathbb{Z}^m$ (equal to $0$ when $m = 0$). -/
@[expose] noncomputable def distIntVec {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  NNReal.toReal (Finset.univ.sup (α := ℝ≥0) fun i : Fin m ↦ (Real.distInt (y i)).toNNReal)

theorem distIntVec_def {m : ℕ} (y : Fin m → ℝ) :
    distIntVec y =
      NNReal.toReal
        (Finset.univ.sup (α := ℝ≥0) fun i : Fin m ↦ (Real.distInt (y i)).toNNReal) := by rfl

theorem distIntVec_nonneg {m : ℕ} (y : Fin m → ℝ) : 0 ≤ distIntVec y := NNReal.coe_nonneg _

theorem distInt_le_distIntVec {m : ℕ} (y : Fin m → ℝ) (i : Fin m) :
    Real.distInt (y i) ≤ distIntVec y := by
  rw [← Real.coe_toNNReal (Real.distInt (y i)) (Real.distInt_nonneg (y i)), distIntVec_def,
    NNReal.coe_le_coe]
  exact Finset.le_sup (f := fun j : Fin m ↦ (Real.distInt (y j)).toNNReal) (Finset.mem_univ i)

theorem distIntVec_le_iff {m : ℕ} {y : Fin m → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    distIntVec y ≤ r ↔ ∀ i : Fin m, Real.distInt (y i) ≤ r := by
  conv_lhs => rw [distIntVec_def, ← Real.coe_toNNReal r hr]
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  exact ⟨fun h i ↦ (Real.toNNReal_le_toNNReal_iff hr).mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ (Real.toNNReal_le_toNNReal_iff hr).mpr (h i)⟩

theorem distIntVec_le_half {m : ℕ} (y : Fin m → ℝ) : distIntVec y ≤ 1 / 2 :=
  (distIntVec_le_iff (by positivity)).mpr fun i ↦ Real.distInt_le_half (y i)

theorem distIntVec_lt_iff {m : ℕ} (hm : 1 ≤ m) {y : Fin m → ℝ} {r : ℝ} :
    distIntVec y < r ↔ ∀ i : Fin m, Real.distInt (y i) < r := by
  refine ⟨fun h i ↦ (distInt_le_distIntVec y i).trans_lt h, fun h ↦ ?_⟩
  let i₀ : Fin m := ⟨0, hm⟩
  have hr : 0 < r := (Real.distInt_nonneg (y i₀)).trans_lt (h i₀)
  rw [distIntVec_def, ← Real.coe_toNNReal r hr.le, NNReal.coe_lt_coe,
    Finset.sup_lt_iff (Real.toNNReal_pos.mpr hr)]
  exact fun i _ ↦ (Real.toNNReal_lt_toNNReal_iff hr).mpr (h i)

@[simp, grind =] theorem distIntVec_zero {m : ℕ} : distIntVec (0 : Fin m → ℝ) = 0 := by
  simp [distIntVec]

@[simp, grind =] theorem distIntVec_neg {m : ℕ} (y : Fin m → ℝ) : distIntVec (-y) = distIntVec y :=
  by simp [distIntVec]

@[simp] theorem distIntVec_add_intCast {m : ℕ} (y : Fin m → ℝ) (p : Fin m → ℤ) :
    distIntVec (y + fun i ↦ (p i : ℝ)) = distIntVec y := by simp [distIntVec]

@[simp] theorem distIntVec_sub_intCast {m : ℕ} (y : Fin m → ℝ) (p : Fin m → ℤ) :
    distIntVec (y - fun i ↦ (p i : ℝ)) = distIntVec y := by simp [distIntVec]

theorem distIntVec_add_le {m : ℕ} (y₁ y₂ : Fin m → ℝ) :
    distIntVec (y₁ + y₂) ≤ distIntVec y₁ + distIntVec y₂ := by
  rw [distIntVec_le_iff (add_nonneg (distIntVec_nonneg _) (distIntVec_nonneg _))]; intro i
  exact (Real.distInt_add_le _ _).trans
    (add_le_add (distInt_le_distIntVec y₁ i) (distInt_le_distIntVec y₂ i))

theorem distIntVec_sub_le {m : ℕ} (y₁ y₂ : Fin m → ℝ) :
    distIntVec (y₁ - y₂) ≤ distIntVec y₁ + distIntVec y₂ := by
  simpa [sub_eq_add_neg] using distIntVec_add_le y₁ (-y₂)

theorem distIntVec_nsmul_le {m : ℕ} (k : ℕ) (y : Fin m → ℝ) :
    distIntVec (k • y) ≤ (k : ℝ) * distIntVec y := by
  induction k with
  | zero => simp
  | succ _ ih =>
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_one_mul]
    exact (distIntVec_add_le _ _).trans (add_le_add ih le_rfl)

theorem distIntVec_zsmul_le {m : ℕ} (k : ℤ) (y : Fin m → ℝ) :
    distIntVec (k • y) ≤ (k.natAbs : ℝ) * distIntVec y := by
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk; simpa using distIntVec_nsmul_le a y
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hk.le)
    obtain rfl : k = -(a : ℤ) := neg_eq_iff_eq_neg.mp ha
    simpa [neg_zsmul] using distIntVec_nsmul_le a y

theorem distIntVec_eq_zero_iff {m : ℕ} {y : Fin m → ℝ} :
    distIntVec y = 0 ↔ ∃ p : Fin m → ℤ, ∀ i, y i = p i := by
  have hle : distIntVec y = 0 ↔ distIntVec y ≤ 0 :=
    ⟨le_of_eq, fun h ↦ le_antisymm h (distIntVec_nonneg y)⟩
  rw [hle, distIntVec_le_iff le_rfl]
  have hcoord : ∀ i : Fin m, Real.distInt (y i) ≤ 0 ↔ ∃ k : ℤ, y i = k := fun i ↦ by
    rw [← Real.distInt_eq_zero_iff]
    exact ⟨fun h ↦ le_antisymm h (Real.distInt_nonneg _), le_of_eq⟩
  simp_rw [hcoord]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩, fun ⟨p, hp⟩ i ↦ ⟨p i, hp i⟩⟩

/-- Nearest-integer vector realization: every $\bm{y} \in \mathbb{R}^m$ admits
$\bm{p} \in \mathbb{Z}^m$ attaining $|y_i - p_i| = \|y_i\|_{\mathbb{Z}}$ coordinatewise and
$\|\bm{y} - \bm{p}\|_\infty = \langle \bm{y} \rangle$. -/
theorem exists_intVec_norm_sub_eq_distIntVec {m : ℕ} (y : Fin m → ℝ) :
    ∃ p : Fin m → ℤ, (∀ i, |y i - p i| = Real.distInt (y i)) ∧
      ‖y - fun i ↦ (p i : ℝ)‖ = distIntVec y := by
  refine ⟨fun i ↦ round (y i), fun i ↦ (Real.distInt_def (y i)).symm, ?_⟩
  rw [Pi.norm_def, distIntVec_def]
  exact congrArg NNReal.toReal (Finset.sup_congr rfl fun i _ ↦ by ext; simp [Real.distInt_def])

private lemma continuous_finset_sup_nnreal {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ≥0} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup fun i ↦ f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s _ ih =>
    simp only [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

@[fun_prop] theorem continuous_distIntVec {m : ℕ} : Continuous (distIntVec (m := m)) := by
  change Continuous (fun y : Fin m → ℝ ↦
    NNReal.toReal (Finset.univ.sup (α := ℝ≥0) fun i : Fin m ↦ (Real.distInt (y i)).toNNReal))
  exact NNReal.continuous_coe.comp <| continuous_finset_sup_nnreal Finset.univ fun i _ ↦
    continuous_real_toNNReal.comp (Real.continuous_distInt.comp (continuous_apply i))

@[fun_prop] theorem measurable_distIntVec {m : ℕ} : Measurable (distIntVec (m := m)) :=
  continuous_distIntVec.measurable

/-- The affine residual $A\bm{q} - \bm{\gamma} \in \mathbb{R}^m$ of a matrix
$A \in \mathbb{R}^{m \times n}$, shift $\bm{\gamma} \in \mathbb{R}^m$, and integer vector
$\bm{q} \in \mathbb{Z}^n$. -/
@[expose] def affineResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ)
    (q : Fin n → ℤ) : Fin m → ℝ := A.mulVec (fun j ↦ (q j : ℝ)) - γ

theorem affineResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ)
    (q : Fin n → ℤ) : affineResidual A γ q = A.mulVec (fun j ↦ (q j : ℝ)) - γ := by rfl

@[simp, grind =] theorem affineResidual_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) (q : Fin n → ℤ) (i : Fin m) :
    affineResidual A γ q i = (∑ j, A i j * (q j : ℝ)) - γ i := by
  simp [affineResidual, Matrix.mulVec, dotProduct]

@[simp, grind =] theorem affineResidual_zero_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) : affineResidual A γ 0 = -γ := by ext i; simp [affineResidual_apply]

@[simp, grind =] theorem affineResidual_zero_shift {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (q : Fin n → ℤ) : affineResidual A 0 q = A.mulVec (fun j ↦ (q j : ℝ)) := by
  ext i; simp [affineResidual, Matrix.mulVec, dotProduct]

theorem affineResidual_add_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : Fin m → ℝ)
    (q₁ q₂ : Fin n → ℤ) :
    affineResidual A γ (q₁ + q₂) = affineResidual A γ q₁ + affineResidual A 0 q₂ := by
  ext i
  simp only [affineResidual_apply, Pi.add_apply, Pi.zero_apply, sub_zero, Int.cast_add, mul_add,
    Finset.sum_add_distrib]
  ring

theorem affineResidual_zero_zsmul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℤ)
    (q : Fin n → ℤ) : affineResidual A 0 (k • q) = k • affineResidual A 0 q := by
  ext i
  simp only [affineResidual_apply, Pi.zero_apply, sub_zero, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_id, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[fun_prop] theorem continuous_affineResidual_pair {m n : ℕ} (q : Fin n → ℤ) :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ) ↦ affineResidual p.1 p.2 q) := by
  refine continuous_pi fun i ↦ ?_; simp only [affineResidual_apply]; fun_prop

/-- Horizontal block padding `(v | B)` placing `v : Matrix (Fin m) (Fin 1) ℝ` as column `0` and
`B : Matrix (Fin m) (Fin (n - 1)) ℝ` in the remaining columns of `Matrix (Fin m) (Fin n) ℝ`. -/
@[expose] def padFirstColSing {m n : ℕ} (v : Matrix (Fin m) (Fin 1) ℝ)
    (B : Matrix (Fin m) (Fin (n - 1)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hj : j.val = 0 then v i 0 else B i ⟨j.val - 1, by omega⟩

theorem padFirstColSing_def {m n : ℕ} (v : Matrix (Fin m) (Fin 1) ℝ)
    (B : Matrix (Fin m) (Fin (n - 1)) ℝ) :
    padFirstColSing v B =
      Matrix.of fun i j ↦ if hj : j.val = 0 then v i 0 else B i ⟨j.val - 1, by omega⟩ := by rfl

@[simp] theorem padFirstColSing_apply_zero {m n : ℕ} (hn : 1 ≤ n) (v : Matrix (Fin m) (Fin 1) ℝ)
    (B : Matrix (Fin m) (Fin (n - 1)) ℝ) (i : Fin m) :
    padFirstColSing v B i ⟨0, hn⟩ = v i 0 := by simp [padFirstColSing]

@[simp] theorem padFirstColSing_apply_succ {m n : ℕ} (v : Matrix (Fin m) (Fin 1) ℝ)
    (B : Matrix (Fin m) (Fin (n - 1)) ℝ) (i : Fin m) (k : Fin (n - 1)) :
    padFirstColSing v B i ⟨k.val + 1, by omega⟩ = B i k := by simp [padFirstColSing]

theorem padFirstColSing_mem_unitCubeMat {m n : ℕ} {v : Matrix (Fin m) (Fin 1) ℝ}
    {B : Matrix (Fin m) (Fin (n - 1)) ℝ} (hv : v ∈ unitCubeMat m 1)
    (hB : B ∈ unitCubeMat m (n - 1)) : padFirstColSing v B ∈ unitCubeMat m n := by
  intro i j; simp only [padFirstColSing, Matrix.of_apply]; split_ifs with hj
  · exact hv i 0
  · exact hB i ⟨j.val - 1, by omega⟩

/-! ### Inhomogeneous Well-Approximable Sets, Rate Classes, Badly Approximable Systems,
  Singular Matrices, Kim–Kim Series, and Uniform Rotations -/

/-- The set $W_{m,n}(\psi)$ of inhomogeneously $\psi$-approximable pairs
$(A, \bm{\gamma}) \in [0, 1)^{m \times n} \times [0, 1)^m$. -/
@[expose] def inhomWellApproxPairs (m n : ℕ) (ψ : ℕ → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :=
  {p | p.1 ∈ unitCubeMat m n ∧ p.2 ∈ unitCubeVec m ∧
    {q : Fin n → ℤ | distIntVec (affineResidual p.1 p.2 q) < ψ (intVecSupNorm q)}.Infinite}

theorem inhomWellApproxPairs_def (m n : ℕ) (ψ : ℕ → ℝ) :
    inhomWellApproxPairs m n ψ =
      {p | p.1 ∈ unitCubeMat m n ∧ p.2 ∈ unitCubeVec m ∧
        {q : Fin n → ℤ | distIntVec (affineResidual p.1 p.2 q) < ψ (intVecSupNorm q)}.Infinite} :=
  by rfl

@[simp, grind =] theorem mem_inhomWellApproxPairs {m n : ℕ} {ψ : ℕ → ℝ}
    {p : Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)} :
    p ∈ inhomWellApproxPairs m n ψ ↔
      p.1 ∈ unitCubeMat m n ∧ p.2 ∈ unitCubeVec m ∧
        {q : Fin n → ℤ | distIntVec (affineResidual p.1 p.2 q) < ψ (intVecSupNorm q)}.Infinite :=
  by rfl

/-- Matrix fiber $W_{m,n}^{\bm{\gamma}}(\psi) = \{A \in [0, 1)^{m \times n} :
(A, \bm{\gamma}) \in W_{m,n}(\psi)\}$. -/
@[expose] def inhomWellApproxMat (m n : ℕ) (γ : Fin m → ℝ) (ψ : ℕ → ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | (A, γ) ∈ inhomWellApproxPairs m n ψ}

theorem inhomWellApproxMat_def (m n : ℕ) (γ : Fin m → ℝ) (ψ : ℕ → ℝ) :
    inhomWellApproxMat m n γ ψ = {A | (A, γ) ∈ inhomWellApproxPairs m n ψ} := by rfl

@[simp, grind =] theorem mem_inhomWellApproxMat {m n : ℕ} {γ : Fin m → ℝ} {ψ : ℕ → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ inhomWellApproxMat m n γ ψ ↔ (A, γ) ∈ inhomWellApproxPairs m n ψ := by rfl

/-- Shift fiber $W_{m,n,A}(\psi) = \{\bm{\gamma} \in [0, 1)^m :
(A, \bm{\gamma}) \in W_{m,n}(\psi)\}$. -/
@[expose] def inhomWellApproxVec (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℕ → ℝ) :
    Set (Fin m → ℝ) :=
  {γ | (A, γ) ∈ inhomWellApproxPairs m n ψ}

theorem inhomWellApproxVec_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (ψ : ℕ → ℝ) :
    inhomWellApproxVec m n A ψ = {γ | (A, γ) ∈ inhomWellApproxPairs m n ψ} := by rfl

@[simp, grind =] theorem mem_inhomWellApproxVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {ψ : ℕ → ℝ} {γ : Fin m → ℝ} :
    γ ∈ inhomWellApproxVec m n A ψ ↔ (A, γ) ∈ inhomWellApproxPairs m n ψ := by rfl

/-- Excluding $\bm{q} = \bm{0}$ (`1 ≤ intVecSupNorm q`) does not alter infinitude of solutions,
so $\psi(0)$ plays no role in `DiophantineApproximation.inhomWellApproxPairs`. -/
theorem infinite_affineResidual_lt_iff_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (γ : Fin m → ℝ) (ψ : ℕ → ℝ) :
    {q : Fin n → ℤ | distIntVec (affineResidual A γ q) < ψ (intVecSupNorm q)}.Infinite ↔
      {q : Fin n → ℤ | q ≠ 0 ∧
        distIntVec (affineResidual A γ q) < ψ (intVecSupNorm q)}.Infinite := by
  refine ⟨fun h ↦ (h.sdiff (Set.finite_singleton 0)).mono ?_, fun h ↦ h.mono ?_⟩
  · exact fun _ ⟨hq, hne⟩ ↦ ⟨Set.notMem_singleton_iff.mp hne, hq⟩
  · exact fun _ ⟨_, hq⟩ ↦ hq

theorem mem_inhomWellApproxPairs_iff_ne_zero {m n : ℕ} {ψ : ℕ → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ} :
    (A, γ) ∈ inhomWellApproxPairs m n ψ ↔
      A ∈ unitCubeMat m n ∧ γ ∈ unitCubeVec m ∧
        {q : Fin n → ℤ | q ≠ 0 ∧
          distIntVec (affineResidual A γ q) < ψ (intVecSupNorm q)}.Infinite := by
  rw [mem_inhomWellApproxPairs, infinite_affineResidual_lt_iff_ne_zero]

/-- Equivalence identifying the matrix fiber `DiophantineApproximation.inhomWellApproxMat m n γ ψ`
(for `m ≥ 1` and `γ ∈ unitCube (Fin m)`) with the canonical transposed target-set `limsup`
`DiophantineApproximation.inhomApproximableSet n m γ ψ`. -/
theorem mem_inhomWellApproxMat_iff_mem_inhomApproximableSet {m n : ℕ} (hm : 1 ≤ m)
    {γ : Fin m → ℝ} (hγ : γ ∈ unitCube (Fin m)) {ψ : ℕ → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ inhomWellApproxMat m n γ ψ ↔
      (fun p : Fin n × Fin m ↦ A p.2 p.1) ∈ inhomApproximableSet n m γ ψ := by
  let x : Fin n × Fin m → ℝ := fun p ↦ A p.2 p.1
  have hA : A ∈ unitCubeMat m n ↔ x ∈ unitCube (Fin n × Fin m) := by
    simp only [mem_unitCubeMat, mem_unitCube, Prod.forall, x]
    exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩
  have hres : ∀ q : Fin n → ℤ,
      distIntVec (affineResidual A γ q) < ψ (intVecSupNorm q) ↔
        ∃ p : Fin m → ℤ, ∀ j : Fin m,
          |realLinearForm q x j - (p j : ℝ) - γ j| < ψ (Int.supNorm q) := fun q ↦ by
    rw [distIntVec_lt_iff hm]
    have hcoord : ∀ j : Fin m,
        Real.distInt (affineResidual A γ q j) < ψ (Int.supNorm q) ↔
          ∃ pk : ℤ, |realLinearForm q x j - (pk : ℝ) - γ j| < ψ (Int.supNorm q) := fun j ↦ by
      have heq : ∀ pk : ℤ,
          realLinearForm q x j - (pk : ℝ) - γ j = affineResidual A γ q j - (pk : ℝ) := fun pk ↦ by
        simp only [realLinearForm_apply, affineResidual_apply, x]
        rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (q i : ℝ) (A j i)]; ring
      simp_rw [heq]
      refine ⟨fun h ↦ ⟨round (affineResidual A γ q j),
          (Real.distInt_def (affineResidual A γ q j)) ▸ h⟩,
        fun ⟨pk, hpk⟩ ↦ (Real.distInt_le_abs_sub_int _ pk).trans_lt hpk⟩
    simp only [intVecSupNorm, hcoord]
    exact ⟨Classical.skolem.mp, fun ⟨p, hp⟩ j ↦ ⟨p j, hp j⟩⟩
  rw [mem_inhomWellApproxMat, mem_inhomWellApproxPairs_iff_ne_zero, hA,
    show γ ∈ unitCubeVec m ↔ True from iff_true_intro hγ, true_and,
    inhomApproximableSet_eq_shellLimsup, ProbabilityTheory.mem_shellLimsup]
  constructor
  · rintro ⟨hx, hinf⟩ K
    let B : Finset (Fin n → ℤ) := (Finset.range (K + 1)).biUnion (Int.shellFinset (Fin n))
    obtain ⟨q, ⟨_, hq⟩, hqnot⟩ := (hinf.sdiff B.finite_toSet).nonempty
    have hgt : K + 1 ≤ Int.supNorm q := by
      by_contra hlt
      exact hqnot (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨Int.supNorm q, Finset.mem_range.mpr (by omega), Int.mem_shellFinset.mpr rfl⟩))
    exact ⟨Int.supNorm q, hgt, q, Int.mem_shellFinset.mpr rfl,
      mem_inhomLinearFormSet.mpr ⟨hx, (hres q).mp hq⟩⟩
  · intro h
    obtain ⟨_, _, _, _, hmem0⟩ := h 0
    obtain ⟨hx, -⟩ := mem_inhomLinearFormSet.mp hmem0
    refine ⟨hx, fun hfin ↦ ?_⟩
    let M : ℕ := hfin.toFinset.sup intVecSupNorm
    obtain ⟨k, hk, q, hqsh, hmemq⟩ := h M
    obtain ⟨-, hqp⟩ := mem_inhomLinearFormSet.mp hmemq
    have hsup : Int.supNorm q = k := Int.mem_shellFinset.mp hqsh
    have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Int.supNorm_zero] at hsup; omega
    have hle := Finset.le_sup (f := intVecSupNorm) (hfin.mem_toFinset.mpr ⟨hq0, (hres q).mpr hqp⟩)
    change Int.supNorm q ≤ M at hle
    omega

@[measurability] theorem measurableSet_inhomWellApproxPairs (m n : ℕ) (ψ : ℕ → ℝ) :
    MeasurableSet (inhomWellApproxPairs m n ψ) := by
  have heq : inhomWellApproxPairs m n ψ =
      (unitCubeMat m n ×ˢ unitCubeVec m) ∩
        ⋂ N : ℕ, ⋃ (q : Fin n → ℤ) (_ : N < intVecSupNorm q),
          {p | distIntVec (affineResidual p.1 p.2 q) < ψ (intVecSupNorm q)} := by
    ext ⟨A, γ⟩
    simp only [mem_inhomWellApproxPairs, infinite_intVec_iff_forall_exists_gt, mem_inter_iff,
      mem_prod, mem_iInter, mem_iUnion, exists_prop, mem_ofPred_eq, and_assoc]
  rw [heq]; refine ((measurableSet_unitCubeMat m n).prod (measurableSet_unitCubeVec m)).inter ?_
  refine MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact (isOpen_lt (continuous_distIntVec.comp (continuous_affineResidual_pair q))
    continuous_const).measurableSet

@[measurability] theorem measurableSet_inhomWellApproxMat (m n : ℕ) (γ : Fin m → ℝ) (ψ : ℕ → ℝ) :
    MeasurableSet (inhomWellApproxMat m n γ ψ) :=
  (measurableSet_inhomWellApproxPairs m n ψ).preimage
    (continuous_id.prodMk continuous_const).measurable

@[measurability] theorem measurableSet_inhomWellApproxVec (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (ψ : ℕ → ℝ) : MeasurableSet (inhomWellApproxVec m n A ψ) :=
  (measurableSet_inhomWellApproxPairs m n ψ).preimage
    (continuous_const.prodMk continuous_id).measurable

/-- Divergent Khintchine–Groshev approximation rate class $\mathcal{D}_{m,n}$: $\psi$ is
nonnegative and non-increasing on $\mathbb{N}_+$ with
$\sum_{q=1}^\infty q^{n-1} \psi(q)^m = \infty$. -/
@[expose] def IsDivergentApproxRate (m n : ℕ) (ψ : ℕ → ℝ) : Prop :=
  (∀ q, 1 ≤ q → 0 ≤ ψ q) ∧
    (∀ ⦃q₁ q₂⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ q₂ ≤ ψ q₁) ∧
    ¬ Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0)

theorem isDivergentApproxRate_def (m n : ℕ) (ψ : ℕ → ℝ) :
    IsDivergentApproxRate m n ψ ↔
      (∀ q, 1 ≤ q → 0 ≤ ψ q) ∧
        (∀ ⦃q₁ q₂⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ q₂ ≤ ψ q₁) ∧
        ¬ Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0) := by rfl

/-- Convergent Khintchine–Groshev approximation rate class $\mathcal{C}_{m,n}$: $\psi$ is
nonnegative and non-increasing on $\mathbb{N}_+$ with
$\sum_{q=1}^\infty q^{n-1} \psi(q)^m < \infty$. -/
@[expose] def IsConvergentApproxRate (m n : ℕ) (ψ : ℕ → ℝ) : Prop :=
  (∀ q, 1 ≤ q → 0 ≤ ψ q) ∧
    (∀ ⦃q₁ q₂⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ q₂ ≤ ψ q₁) ∧
    Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0)

theorem isConvergentApproxRate_def (m n : ℕ) (ψ : ℕ → ℝ) :
    IsConvergentApproxRate m n ψ ↔
      (∀ q, 1 ≤ q → 0 ≤ ψ q) ∧
        (∀ ⦃q₁ q₂⦄, 1 ≤ q₁ → q₁ ≤ q₂ → ψ q₂ ≤ ψ q₁) ∧
        Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0) := by rfl

/-- Equivalence between `1 ≤ q`-guarded summability and `q + 1`-shifted summability. -/
theorem summable_approxRate_iff_succ {m n : ℕ} {ψ : ℕ → ℝ} :
    Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0) ↔
      Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) := by
  rw [← summable_nat_add_iff 1]
  simp

/-- Equivalence between non-summability in `ℝ` and `ℝ≥0∞`-series divergence for nonnegative
rates. -/
theorem not_summable_approxRate_iff_tsum_eq_top {m n : ℕ} {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    ¬ Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0) ↔
      (∑' q : ℕ, ENNReal.ofReal (if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0)) = ⊤ := by
  let f : ℕ → ℝ := fun q ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0
  have hnn : ∀ q : ℕ, 0 ≤ f q := fun q ↦ by
    dsimp [f]
    split_ifs with hq
    · exact mul_nonneg (by positivity) (pow_nonneg (hψ q hq) m)
    · exact le_rfl
  let g : ℕ → ℝ≥0 := fun q ↦ (f q).toNNReal
  have hfg : f = fun q ↦ (g q : ℝ) := funext fun q ↦ (Real.coe_toNNReal (f q) (hnn q)).symm
  change ¬ Summable f ↔ (∑' q : ℕ, ENNReal.ofReal (f q)) = ⊤
  rw [hfg]
  simp only [ENNReal.ofReal_coe_nnreal, NNReal.summable_coe, ← not_ne_iff,
    ENNReal.tsum_coe_ne_top_iff_summable]

/-- Kurzweil's universal covering matrix set
$V_{m,n}(\psi) = \{A \in [0, 1)^{m \times n} : \mu_m(W_{m,n,A}(\psi)) = 1\}$. -/
@[expose] def kurzweilSet (m n : ℕ) (ψ : ℕ → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A ∈ unitCubeMat m n | volume (inhomWellApproxVec m n A ψ) = 1}

theorem kurzweilSet_def (m n : ℕ) (ψ : ℕ → ℝ) :
    kurzweilSet m n ψ = {A ∈ unitCubeMat m n | volume (inhomWellApproxVec m n A ψ) = 1} := by rfl

@[simp, grind =]
theorem mem_kurzweilSet {m n : ℕ} {ψ : ℕ → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ kurzweilSet m n ψ ↔
      A ∈ unitCubeMat m n ∧ volume (inhomWellApproxVec m n A ψ) = 1 := by rfl

/-- The set $\mathbf{Bad}(m, n)$ of badly approximable systems of $m$ affine forms in $n$
variables, defined via the `ℝ≥0∞` limit inferior along $\|\bm{q}\| \to \infty$. -/
@[expose] def badlyApproxAffine (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ × (Fin m → ℝ)) :=
  {p | p.1 ∈ unitCubeMat m n ∧ p.2 ∈ unitCubeVec m ∧
    0 < Filter.liminf
      (fun q : Fin n → ℤ ↦
        ENNReal.ofReal ((intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual p.1 p.2 q) ^ m))
      (Filter.comap intVecSupNorm Filter.atTop)}

theorem badlyApproxAffine_def (m n : ℕ) :
    badlyApproxAffine m n =
      {p | p.1 ∈ unitCubeMat m n ∧ p.2 ∈ unitCubeVec m ∧
        0 < Filter.liminf
          (fun q : Fin n → ℤ ↦
            ENNReal.ofReal ((intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual p.1 p.2 q) ^ m))
          (Filter.comap intVecSupNorm Filter.atTop)} := by rfl

/-- Matrix fiber $\mathbf{Bad}^{\bm{\gamma}}(m, n)$ of badly approximable affine systems. -/
@[expose] def badlyApproxMat (m n : ℕ) (γ : Fin m → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | (A, γ) ∈ badlyApproxAffine m n}

theorem badlyApproxMat_def (m n : ℕ) (γ : Fin m → ℝ) :
    badlyApproxMat m n γ = {A | (A, γ) ∈ badlyApproxAffine m n} := by rfl

@[simp, grind =]
theorem mem_badlyApproxMat {m n : ℕ} {γ : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ badlyApproxMat m n γ ↔ (A, γ) ∈ badlyApproxAffine m n := by rfl

/-- Shift fiber $\mathbf{Bad}_A(m, n)$ of badly approximable affine systems. -/
@[expose] def badlyApproxVec (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  {γ | (A, γ) ∈ badlyApproxAffine m n}

theorem badlyApproxVec_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
    badlyApproxVec m n A = {γ | (A, γ) ∈ badlyApproxAffine m n} := by rfl

@[simp, grind =]
theorem mem_badlyApproxVec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ} :
    γ ∈ badlyApproxVec m n A ↔ (A, γ) ∈ badlyApproxAffine m n := by rfl

private lemma surjective_intVecSupNorm {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (intVecSupNorm (n := n)) := fun N ↦ by
  refine ⟨fun _ ↦ (N : ℤ), le_antisymm ?_ ?_⟩
  · rw [intVecSupNorm_le_iff]; simp
  · simpa using natAbs_le_intVecSupNorm (fun _ : Fin n ↦ (N : ℤ)) ⟨0, hn⟩

private lemma eventually_comap_intVecSupNorm {n : ℕ} {P : (Fin n → ℤ) → Prop} :
    (∀ᶠ q in Filter.comap intVecSupNorm Filter.atTop, P q) ↔
      ∃ Q₀ : ℕ, ∀ q : Fin n → ℤ, Q₀ ≤ intVecSupNorm q → P q := by
  rw [(Filter.atTop_basis.comap intVecSupNorm).eventually_iff]
  simp only [Set.mem_Ici, Set.mem_preimage, true_and]

/-- Explicit quantifier characterization of `DiophantineApproximation.badlyApproxAffine m n`
for $n \ge 1$. -/
theorem mem_badlyApproxAffine_iff {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ} :
    (A, γ) ∈ badlyApproxAffine m n ↔
      A ∈ unitCubeMat m n ∧ γ ∈ unitCubeVec m ∧
        ∃ c > (0 : ℝ), ∃ Q₀ : ℕ, ∀ q : Fin n → ℤ, Q₀ ≤ intVecSupNorm q →
          c ≤ (intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual A γ q) ^ m := by
  have _ : Filter.NeBot (Filter.comap (intVecSupNorm (n := n)) Filter.atTop) :=
    Filter.comap_neBot fun t ht ↦ by
      obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp ht
      obtain ⟨q, hq⟩ := surjective_intVecSupNorm hn N
      exact ⟨q, hq.symm ▸ hN N le_rfl⟩
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Filter.liminf_eq, lt_sSup_iff]
  constructor
  · rintro ⟨a, ha_mem, ha_pos⟩
    let b : ℝ≥0∞ := min a 1
    have hb_pos : 0 < b := lt_min ha_pos zero_lt_one
    have hb_top : b ≠ ⊤ := ((min_le_right a 1).trans_lt ENNReal.one_lt_top).ne
    have hc_pos : 0 < b.toReal := ENNReal.toReal_pos hb_pos.ne' hb_top
    rw [Set.mem_ofPred_eq, eventually_comap_intVecSupNorm] at ha_mem
    obtain ⟨Q₀, hQ₀⟩ := ha_mem
    refine ⟨b.toReal, hc_pos, Q₀, fun q hq ↦ ?_⟩
    have hle : ENNReal.ofReal b.toReal ≤
        ENNReal.ofReal ((intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual A γ q) ^ m) := by
      rw [ENNReal.ofReal_toReal hb_top]
      exact (min_le_left a 1).trans (hQ₀ q hq)
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) (pow_nonneg (distIntVec_nonneg _) m))).mp hle
  · rintro ⟨c, hc_pos, Q₀, hQ₀⟩
    refine ⟨ENNReal.ofReal c, ?_, ENNReal.ofReal_pos.mpr hc_pos⟩
    rw [Set.mem_ofPred_eq, eventually_comap_intVecSupNorm]
    exact ⟨Q₀, fun q hq ↦ ENNReal.ofReal_le_ofReal (hQ₀ q hq)⟩

/-- Negation characterization for `(A, γ) ∉ badlyApproxAffine m n` on the unit cubes
($n \ge 1$). -/
theorem notMem_badlyApproxAffine_iff {m n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} {γ : Fin m → ℝ}
    (hA : A ∈ unitCubeMat m n) (hγ : γ ∈ unitCubeVec m) :
    (A, γ) ∉ badlyApproxAffine m n ↔
      ∀ ε > (0 : ℝ), ∀ Q₀ : ℕ, ∃ q : Fin n → ℤ, Q₀ ≤ intVecSupNorm q ∧
        (intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual A γ q) ^ m < ε := by
  rw [mem_badlyApproxAffine_iff hn]
  simp only [hA, hγ, true_and]
  push Not
  rfl

/-- Homogeneous characterization of `DiophantineApproximation.badlyApproxMat m n 0` ($m, n \ge 1$):
$A \in \mathbf{Bad}^{\bm{0}}(m, n)$ if and only if $A \in [0, 1)^{m \times n}$ and there exists
$c > 0$ such that $\|\bm{q}\|^n \langle A\bm{q} \rangle^m \ge c$ for all $\bm{q} \neq \bm{0}$. -/
theorem mem_badlyApproxMat_zero_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ badlyApproxMat m n 0 ↔
      A ∈ unitCubeMat m n ∧ ∃ c > (0 : ℝ), ∀ q : Fin n → ℤ, q ≠ 0 →
        c ≤ (intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual A 0 q) ^ m := by
  rw [mem_badlyApproxMat, mem_badlyApproxAffine_iff hn]
  simp only [zero_mem_unitCubeVec, true_and]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨c, hc, hq⟩ ↦ ⟨c, hc, 1,
    fun q hq1 ↦ hq q (intVecSupNorm_pos_iff.mp hq1)⟩⟩
  rintro ⟨c₀, hc₀, Q₀, hQ₀⟩
  let g : (Fin n → ℤ) → ℝ := fun q ↦
    (intVecSupNorm q : ℝ) ^ n * distIntVec (affineResidual A 0 q) ^ m
  have hg_pos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < g q := fun q hq0 ↦ by
    have hnorm_pos : 1 ≤ intVecSupNorm q := intVecSupNorm_pos_iff.mpr hq0
    have hd_ne : distIntVec (affineResidual A 0 q) ≠ 0 := fun hd0 ↦ by
      obtain ⟨p, hp⟩ := distIntVec_eq_zero_iff.mp hd0
      let k : ℤ := (Q₀ + 1 : ℕ)
      have hk_norm : Q₀ ≤ intVecSupNorm (k • q) := by
        rw [intVecSupNorm_zsmul]
        have hkabs : k.natAbs = Q₀ + 1 := rfl
        rw [hkabs]; nlinarith
      have hk_zero : distIntVec (affineResidual A 0 (k • q)) = 0 := by
        rw [affineResidual_zero_zsmul, distIntVec_eq_zero_iff]
        refine ⟨k • p, fun i ↦ ?_⟩
        rw [Pi.smul_apply, hp i, zsmul_eq_mul, ← Int.cast_mul]
        rfl
      have hbad := hQ₀ (k • q) hk_norm
      rw [hk_zero, zero_pow (by omega), mul_zero] at hbad
      linarith
    have hd_pos : 0 < distIntVec (affineResidual A 0 q) :=
      (distIntVec_nonneg _).lt_of_ne' hd_ne
    positivity
  let F : Finset (Fin n → ℤ) := (intVecSupBallFinset n Q₀).filter (· ≠ 0)
  by_cases hF : F.Nonempty
  · refine ⟨min c₀ (F.inf' hF g), lt_min hc₀ ((Finset.lt_inf'_iff hF).mpr fun q hq ↦
      hg_pos q (Finset.mem_filter.mp hq).2), fun q hq0 ↦ ?_⟩
    by_cases hle : Q₀ ≤ intVecSupNorm q
    · exact (min_le_left _ _).trans (hQ₀ q hle)
    · have hqF : q ∈ F := Finset.mem_filter.mpr
        ⟨mem_intVecSupBallFinset.mpr (le_of_not_ge hle), hq0⟩
      exact (min_le_right _ _).trans (Finset.inf'_le g hqF)
  · refine ⟨c₀, hc₀, fun q hq0 ↦ hQ₀ q ?_⟩
    by_contra hlt
    exact hF ⟨q, Finset.mem_filter.mpr ⟨mem_intVecSupBallFinset.mpr (le_of_not_ge hlt), hq0⟩⟩


end DiophantineApproximation

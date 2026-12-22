module

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.GroupTheory.Index
import TauCeti.Algebra.AddCircle
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multidimensional Discrete Periodic Schrödinger Operators and Bloch–Floquet Theory

Bounded discrete Schrödinger operators $H_V = \Delta + V$ on $\ell^2(\mathbb{Z}^d; \mathbb{C})$ with
periodic real potentials $V \colon \mathbb{Z}^d \to \mathbb{R}$, the $d = 1$ bridge to
`JacobiOperator.discreteSchrodinger`, finite-index periodicity stabilizers, boundary-twisted and
gauge-equivalent Bloch–Floquet fiber matrices, eigenvalue Lipschitz and band-width bounds, the
Bloch–Floquet spectral theorem and band decomposition via direct-integral Fourier equivalence on
`UnitAddTorus (Fin d)`, and concrete $d = 1$ and $d = 2$ spectral-gap witnesses (Reed–Simon IV, Ch.
XIII; Kuchment 2016; Fillman 2021).

## Main declarations

- `coordUnit`, `latticeShift`, `adjoint_latticeShift`, `discreteLaplacian`,
  `discreteLaplacian_apply_eq_sum_l1Dist`, `diagonalPotential`, `discreteSchrodinger`,
  `isSelfAdjoint_discreteSchrodinger`, `norm_discreteSchrodinger_le`,
  `l2FinOneEquiv_conj_discreteSchrodinger`, `spectrum_real_discreteSchrodinger_finOne_eq_jacobi`.
- `potentialStabilizer`, `IsPeriodicWith`, `Cell`, `cellToInt`, `latticeEquiv`,
  `periodicPotentialLp`, `finiteIndex_potentialStabilizer`.
- `blochTwistMatrix`, `blochFloquetMatrix`, `blochGaugeMatrix`, `blochGaugeUnitary`,
  `blochGaugeUnitary_conj_blochFloquetMatrix`, `blochFloquetMatrix_add_invPeriod`,
  `norm_blochGaugeMatrix_sub_le`, `blochFloquetEigenvalue`, `abs_blochFloquetEigenvalue_sub_le`,
  `bandMin`, `bandMax`, `image_blochFloquetEigenvalue_unitCubeIco_eq_Icc`, `bandMax_sub_bandMin_le`.
- `blochTransform`, `fiberMatrixOp`, `blochTransform_conj_discreteSchrodinger`,
  `spectrum_real_discreteSchrodinger_eq_iUnion_blochFloquet`,
  `spectrum_real_discreteSchrodinger_eq_iUnion_bands`,
  `spectrum_real_discreteSchrodinger_finOne_zero`, `spectrum_real_jacobi_discreteSchrodinger_zero`,
  `checkerboardPotential`, `zero_notMem_spectrum_checkerboard_and_pm_one_mem`.

## References

* Lior Tenenbaum, *On measure estimates arising from Hausdorff distance convergence*,
  arXiv:2511.23039 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix
namespace PeriodicSchrodinger

/-! ### 1. Multidimensional Discrete Schrödinger Operators on $\ell^2(\mathbb{Z}^d; \mathbb{C})$ -/
/-- The `j`-th standard coordinate unit vector $e_j \in \mathbb{Z}^d$. -/
def coordUnit (d : ℕ) (j : Fin d) : Fin d → ℤ := Pi.single j 1
/-- Coordinate evaluation of `coordUnit d j`. -/
@[simp, grind =] lemma coordUnit_apply (d : ℕ) (j k : Fin d) :
    coordUnit d j k = if k = j then 1 else 0 := by simp [coordUnit, Pi.single_apply]
/-- Unitary lattice translation $(S_m \psi)_n = \psi_{n + m}$ on $\ell^2(\mathbb{Z}^d)$. -/
def latticeShift (d : ℕ) (m : Fin d → ℤ) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ (Equiv.subRight m)
/-- Coordinate evaluation `(latticeShift d m ψ) n = ψ (n + m)`. -/
@[simp, grind =] lemma latticeShift_apply (d : ℕ) (m : Fin d → ℤ)
    (ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    latticeShift d m ψ n = ψ (n + m) := by
  simp [latticeShift, LinearIsometryEquiv.lpCongrLeft_apply]
/-- Coordinate evaluation `(latticeShift d m).symm ψ n = ψ (n - m)`. -/
@[simp, grind =] lemma latticeShift_symm_apply (d : ℕ) (m : Fin d → ℤ)
    (ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    (latticeShift d m).symm ψ n = ψ (n - m) := by
  simp [latticeShift, LinearIsometryEquiv.lpCongrLeft_symm, LinearIsometryEquiv.lpCongrLeft_apply]
/-- Action of `latticeShift d m` on a single-site basis vector. -/
@[simp] lemma latticeShift_single (d : ℕ) (m n : Fin d → ℤ) (c : ℂ) :
    latticeShift d m (lp.single 2 n c) = lp.single 2 (n - m) c := by
  ext k; by_cases hk : k + m = n
  · obtain rfl : k = n - m := eq_sub_of_add_eq hk; simp
  · rw [latticeShift_apply, lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 n c hk,
      lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (n - m) c fun h ↦ hk (by subst h; simp)]
/-- Action of `(latticeShift d m).symm` on a single-site basis vector. -/
@[simp] lemma latticeShift_symm_single (d : ℕ) (m n : Fin d → ℤ) (c : ℂ) :
    (latticeShift d m).symm (lp.single 2 n c) = lp.single 2 (n + m) c := by
  ext k; by_cases hk : k - m = n
  · obtain rfl : k = n + m := eq_add_of_sub_eq hk; simp
  · rw [latticeShift_symm_apply, lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 n c hk,
      lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (n + m) c fun h ↦ hk (by subst h; simp)]
/-- The Hilbert-space adjoint of `latticeShift d m` is `(latticeShift d m).symm`. -/
@[simp] theorem adjoint_latticeShift (d : ℕ) (m : Fin d → ℤ) :
    ContinuousLinearMap.adjoint (latticeShift d m).toLinearIsometry.toContinuousLinearMap =
      (latticeShift d m).symm.toLinearIsometry.toContinuousLinearMap := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ϕ ψ ↦ ?_).symm
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← inner_conj_symm, ← (latticeShift d m).inner_map_eq_flip ψ ϕ, inner_conj_symm]
/-- Multidimensional discrete Laplacian $\Delta = \sum_{j=0}^{d-1} (S_{e_j} + S_{e_j}^{-1})$. -/
def discreteLaplacian (d : ℕ) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  ∑ j : Fin d, ((latticeShift d (coordUnit d j)).toLinearIsometry.toContinuousLinearMap +
    (latticeShift d (coordUnit d j)).symm.toLinearIsometry.toContinuousLinearMap)
/-- Coordinate evaluation `(discreteLaplacian d ψ) n`. -/
@[simp, grind =] lemma discreteLaplacian_apply (d : ℕ) (ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (n : Fin d → ℤ) : discreteLaplacian d ψ n =
      ∑ j : Fin d, (ψ (n + coordUnit d j) + ψ (n - coordUnit d j)) := by
  rw [discreteLaplacian, sum_apply, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp
/-- The $\ell^1$ unit sphere $\{h \in \mathbb{Z}^d : \|h\|_1 = 1\}$. -/
def l1Sphere (d : ℕ) : Finset (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d)).image (coordUnit d) ∪
    (Finset.univ : Finset (Fin d)).image (fun j ↦ -coordUnit d j)
/-- Membership in `l1Sphere d` characterizes integer vectors of $\ell^1$ norm $1$. -/
lemma mem_l1Sphere_iff (d : ℕ) (h : Fin d → ℤ) :
    h ∈ l1Sphere d ↔ ∑ j : Fin d, (h j).natAbs = 1 := by
  refine ⟨fun hh ↦ ?_, fun hsum ↦ ?_⟩
  · rw [l1Sphere, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hh
    rcases hh with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;>
      · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]; simp
  · obtain ⟨j, hj⟩ : ∃ j : Fin d, (h j).natAbs ≠ 0 := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ hall j; omega
    have := Finset.add_sum_erase Finset.univ (fun k ↦ (h k).natAbs) (Finset.mem_univ j)
    have hrest : ∀ k ≠ j, h k = 0 := fun k hkj ↦ Int.natAbs_eq_zero.mp <| by
      have := Finset.single_le_sum (f := fun i ↦ (h i).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩); omega
    rcases Int.natAbs_eq_iff.mp (by omega : (h j).natAbs = 1) with hpos | hneg
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by
        ext k; by_cases hkj : k = j <;> simp [hkj, hpos, hrest]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by
        ext k; by_cases hkj : k = j <;> simp [hkj, hneg, hrest]⟩)
/-- The $\ell^1$ unit sphere centered at $n \in \mathbb{Z}^d$. -/
def l1SphereAt (d : ℕ) (n : Fin d → ℤ) : Finset (Fin d → ℤ) := (l1Sphere d).image (fun h ↦ n + h)
/-- Membership in `l1SphereAt d n` is equivalent to $\sum_j |m_j - n_j| = 1$. -/
lemma mem_l1SphereAt_iff (d : ℕ) (n m : Fin d → ℤ) :
    m ∈ l1SphereAt d n ↔ ∑ j : Fin d, (m j - n j).natAbs = 1 := by
  rw [l1SphereAt, Finset.mem_image]
  exact ⟨fun ⟨h, hh, hm⟩ ↦ by simpa [← hm] using (mem_l1Sphere_iff d h).mp hh,
    fun hm ↦ ⟨m - n, (mem_l1Sphere_iff d (m - n)).mpr (by simpa using hm), add_sub_cancel n m⟩⟩
/-- The discrete Laplacian sums over all $\ell^1$-nearest neighbors $\{m : \|m - n\|_1 = 1\}$. -/
theorem discreteLaplacian_apply_eq_sum_l1Dist (d : ℕ) (ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (n : Fin d → ℤ) : discreteLaplacian d ψ n = ∑ m ∈ l1SphereAt d n, ψ m := by
  have hinj : Function.Injective (coordUnit d) := fun j _ h ↦ by
    simpa [coordUnit_apply] using congrFun h j
  have hdisj : Disjoint ((Finset.univ : Finset (Fin d)).image (coordUnit d))
      ((Finset.univ : Finset (Fin d)).image (fun j ↦ -coordUnit d j)) := by
    rw [Finset.disjoint_left]; rintro _ hx1 hx2
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx2
    have hj := congrFun hk j; simp only [Pi.neg_apply, coordUnit_apply, ↓reduceIte] at hj
    split_ifs at hj; omega
  rw [l1SphereAt, Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h), l1Sphere,
    Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hinj h),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj (neg_inj.mp h)), discreteLaplacian_apply,
    Finset.sum_add_distrib]
  simp only [← sub_eq_add_neg]
/-- `discreteLaplacian d` is self-adjoint on $\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
theorem isSelfAdjoint_discreteLaplacian (d : ℕ) : IsSelfAdjoint (discreteLaplacian d) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', discreteLaplacian, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_add, adjoint_latticeShift, ← adjoint_latticeShift, ContinuousLinearMap.adjoint_adjoint,
    add_comm]
/-- Operator-norm bound $\|\Delta\| \le 2d$ for `discreteLaplacian d`. -/
theorem norm_discreteLaplacian_le (d : ℕ) : ‖discreteLaplacian d‖ ≤ 2 * (d : ℝ) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin d ↦ (2 : ℝ)) fun j _ ↦
    (norm_add_le _ _).trans ?_).trans (by simp [mul_comm]))
  have h1 := (latticeShift d (coordUnit d j)).toLinearIsometry.norm_toContinuousLinearMap_le
  have h2 := (latticeShift d (coordUnit d j)).symm.toLinearIsometry.norm_toContinuousLinearMap_le
  linarith
private def realToComplexLpInfty {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) ⊤ :=
  ⟨fun n ↦ (V n : ℂ), memℓp_infty ⟨‖V‖, by
    rintro _ ⟨n, rfl⟩; simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero V n⟩⟩

/-- Multiplication operator by $V \in \ell^\infty(\mathbb{Z}^d; \mathbb{R})$ on
$\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
def diagonalPotential {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  lp.diagonalCLM (p := 2) (realToComplexLpInfty V)
/-- Coordinate evaluation `(diagonalPotential V ψ) n = (V n : ℂ) * ψ n`. -/
@[simp, grind =] lemma diagonalPotential_apply {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤)
    (ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    diagonalPotential V ψ n = (V n : ℂ) * ψ n := by simp [diagonalPotential, realToComplexLpInfty]
/-- The multiplication operator `diagonalPotential V` is self-adjoint. -/
lemma isSelfAdjoint_diagonalPotential {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    IsSelfAdjoint (diagonalPotential V) :=
  (lp.isSelfAdjoint_diagonalCLM_iff _).2 fun _ ↦ by simp [realToComplexLpInfty]
/-- The operator norm of `diagonalPotential V` equals `‖V‖`. -/
@[simp] lemma norm_diagonalPotential {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    ‖diagonalPotential V‖ = ‖V‖ := by
  rw [diagonalPotential, lp.norm_diagonalCLM]
  exact le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg V) fun n ↦ by
      simpa [realToComplexLpInfty] using lp.norm_apply_le_norm ENNReal.top_ne_zero V n)
    (lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ by
      simpa [realToComplexLpInfty] using
        lp.norm_apply_le_norm ENNReal.top_ne_zero (realToComplexLpInfty V) n)
/-- Multidimensional discrete Schrödinger operator $H_V = \Delta + V$. -/
def discreteSchrodinger {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  discreteLaplacian d + diagonalPotential V
/-- Coordinate evaluation `(discreteSchrodinger V ψ) n`. -/
@[simp, grind =] lemma discreteSchrodinger_apply {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤)
    (ψ : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (n : Fin d → ℤ) :
    discreteSchrodinger V ψ n =
      (∑ j : Fin d, (ψ (n + coordUnit d j) + ψ (n - coordUnit d j))) + (V n : ℂ) * ψ n := by
  simp [discreteSchrodinger]
/-- `discreteSchrodinger V` is self-adjoint on $\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
theorem isSelfAdjoint_discreteSchrodinger {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    IsSelfAdjoint (discreteSchrodinger V) :=
  (isSelfAdjoint_discreteLaplacian d).add (isSelfAdjoint_diagonalPotential V)
/-- Operator-norm bound $\|H_V\| \le \|V\|_\infty + 2d$. -/
theorem norm_discreteSchrodinger_le {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    ‖discreteSchrodinger V‖ ≤ ‖V‖ + 2 * (d : ℝ) :=
  (norm_add_le _ _).trans (by linarith [norm_discreteLaplacian_le d, norm_diagonalPotential V])
private lemma nontrivial_l2_lattice (d : ℕ) : Nontrivial (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :=
  ⟨⟨lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (0 : Fin d → ℤ) (1 : ℂ), 0, fun h ↦ by
    simpa using congr($h 0)⟩⟩
/-- The real spectrum of `discreteSchrodinger V` is compact. -/
theorem isCompact_spectrum_real_discreteSchrodinger {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    IsCompact (spectrum ℝ (discreteSchrodinger V)) :=
  ContinuousFunctionalCalculus.isCompact_spectrum (discreteSchrodinger V)
/-- The real spectrum of `discreteSchrodinger V` is nonempty. -/
theorem spectrum_real_discreteSchrodinger_nonempty {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    (spectrum ℝ (discreteSchrodinger V)).Nonempty := by
  have : Nontrivial (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) := nontrivial_l2_lattice d
  exact ContinuousFunctionalCalculus.spectrum_nonempty _ (isSelfAdjoint_discreteSchrodinger V)

/-- The real spectrum of `discreteSchrodinger V` lies in
$[-\|V\|_\infty - 2d,\, \|V\|_\infty + 2d]$. -/
theorem spectrum_real_discreteSchrodinger_subset_Icc {d : ℕ} (V : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤) :
    spectrum ℝ (discreteSchrodinger V) ⊆ Set.Icc (-‖V‖ - 2 * (d : ℝ)) (‖V‖ + 2 * (d : ℝ)) := by
  have : Nontrivial (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) := nontrivial_l2_lattice d
  intro x hx
  have hxC : (x : ℂ) ∈ spectrum ℂ (discreteSchrodinger V) :=
    (isSelfAdjoint_discreteSchrodinger V).spectrumRestricts.algebraMap_image ▸ ⟨x, hx, rfl⟩
  have hle : |x| ≤ ‖V‖ + 2 * (d : ℝ) := by
    simpa [Complex.norm_real] using
      (spectrum.norm_le_norm_of_mem hxC).trans (norm_discreteSchrodinger_le V)
  rcases abs_le.mp hle with ⟨hl, hu⟩; exact ⟨by linarith, hu⟩
/-- Canonical equivalence `(Fin 1 → ℤ) ≃ ℤ`. -/
def finOneIntEquiv : (Fin 1 → ℤ) ≃ ℤ :=
  ⟨(· 0), fun n _ ↦ n, fun f ↦ by ext i; fin_cases i; rfl, fun _ ↦ rfl⟩
/-- Linear isometry equivalence $\ell^2(\mathbb{Z}^1) \simeq \ell^2(\mathbb{Z})$. -/
def l2FinOneEquiv : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearIsometryEquiv.lpCongrLeft 2 ℂ ℂ finOneIntEquiv
/-- Coordinate evaluation of `l2FinOneEquiv`. -/
@[simp, grind =] lemma l2FinOneEquiv_apply (ψ : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (n : ℤ) :
    l2FinOneEquiv ψ n = ψ (finOneIntEquiv.symm n) := by
  simp [l2FinOneEquiv, LinearIsometryEquiv.lpCongrLeft_apply]
/-- Coordinate evaluation of `l2FinOneEquiv.symm`. -/
@[simp, grind =] lemma l2FinOneEquiv_symm_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : Fin 1 → ℤ) :
    l2FinOneEquiv.symm ψ n = ψ (finOneIntEquiv n) := by
  simp [l2FinOneEquiv, LinearIsometryEquiv.lpCongrLeft_symm, LinearIsometryEquiv.lpCongrLeft_apply]
/-- Reindexing of $V \in \ell^\infty(\mathbb{Z}^1)$ to $\ell^\infty(\mathbb{Z})$. -/
def reindexPotentialFinOne (V : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤) : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ V (finOneIntEquiv.symm n), (lp.memℓp V).comp_equiv finOneIntEquiv.symm⟩
/-- Coordinate evaluation of `reindexPotentialFinOne`. -/
@[simp, grind =] lemma reindexPotentialFinOne_apply (V : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤) (n : ℤ) :
    reindexPotentialFinOne V n = V (finOneIntEquiv.symm n) := by rfl

/-- At $d = 1$, `l2FinOneEquiv` conjugates `discreteSchrodinger V` to
`JacobiOperator.discreteSchrodinger (reindexPotentialFinOne V)`. -/
theorem l2FinOneEquiv_conj_discreteSchrodinger (V : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤) :
    l2FinOneEquiv.conjStarAlgEquiv (discreteSchrodinger V) =
      JacobiOperator.discreteSchrodinger (reindexPotentialFinOne V) := by
  ext ψ n; rw [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  change l2FinOneEquiv (discreteSchrodinger V (l2FinOneEquiv.symm ψ)) n = _
  simp only [l2FinOneEquiv_apply, discreteSchrodinger_apply, Fin.sum_univ_one,
    l2FinOneEquiv_symm_apply, JacobiOperator.discreteSchrodinger_apply,
    reindexPotentialFinOne_apply]
  have h0 : finOneIntEquiv (finOneIntEquiv.symm n) = n := finOneIntEquiv.right_inv n
  rw [show finOneIntEquiv (finOneIntEquiv.symm n + coordUnit 1 0) = n + 1 by simp [finOneIntEquiv],
    show finOneIntEquiv (finOneIntEquiv.symm n - coordUnit 1 0) = n - 1 by simp [finOneIntEquiv],
    h0]; ring

/-- At $d = 1$, the real spectrum of `discreteSchrodinger V` equals that of
`JacobiOperator.discreteSchrodinger (reindexPotentialFinOne V)`. -/
theorem spectrum_real_discreteSchrodinger_finOne_eq_jacobi (V : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤) :
    spectrum ℝ (discreteSchrodinger V) =
      spectrum ℝ (JacobiOperator.discreteSchrodinger (reindexPotentialFinOne V)) := by
  rw [← l2FinOneEquiv_conj_discreteSchrodinger V]
  exact (AlgEquiv.spectrum_eq (l2FinOneEquiv.conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) _).symm

/-! ### 2. Periodicity and Stabilizer -/
/-- Translational stabilizer $\{m \in \mathbb{Z}^d : \forall n,\, V(n + m) = V(n)\}$ of $V$. -/
def potentialStabilizer {d : ℕ} (V : (Fin d → ℤ) → ℝ) : AddSubgroup (Fin d → ℤ) where
  carrier := {m | ∀ n, V (n + m) = V n}
  zero_mem' n := by simp
  add_mem' ha hb n := by rw [← add_assoc, hb, ha]
  neg_mem' {a} ha n := by rw [← ha (n + -a), add_assoc, neg_add_cancel, add_zero]
/-- Membership characterization for `potentialStabilizer`. -/
@[simp, grind =] lemma mem_potentialStabilizer_iff {d : ℕ} (V : (Fin d → ℤ) → ℝ) (m : Fin d → ℤ) :
    m ∈ potentialStabilizer V ↔ ∀ n, V (n + m) = V n := by rfl

/-- Periodicity of $V \colon \mathbb{Z}^d \to \mathbb{R}$ with positive period vector $p$. -/
@[expose] def IsPeriodicWith {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) : Prop :=
  (∀ j, 0 < p j) ∧ ∀ n j, V (n + (p j : ℤ) • coordUnit d j) = V n
/-- Characterization of `IsPeriodicWith` via `potentialStabilizer`. -/
lemma isPeriodicWith_iff_mem_potentialStabilizer {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) :
    IsPeriodicWith V p ↔
      (∀ j, 0 < p j) ∧ ∀ j, (p j : ℤ) • coordUnit d j ∈ potentialStabilizer V :=
  ⟨fun ⟨hp, hV⟩ ↦ ⟨hp, fun j n ↦ hV n j⟩, fun ⟨hp, hV⟩ ↦ ⟨hp, fun n j ↦ hV j n⟩⟩
/-- Shift invariance of a $p$-periodic potential under integer multiples of the period vector. -/
lemma IsPeriodicWith.add_period_mul {d : ℕ} {V : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ}
    (hV : IsPeriodicWith V p) (n k : Fin d → ℤ) : V (n + fun j ↦ (p j : ℤ) * k j) = V n := by
  have heq : (fun j ↦ (p j : ℤ) * k j) = ∑ j : Fin d, (k j) • ((p j : ℤ) • coordUnit d j) := by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordUnit_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ i (fun j ↦ k j * (p j : ℤ))]; simp [mul_comm]
  exact (mem_potentialStabilizer_iff V _).mp (heq ▸ (potentialStabilizer V).sum_mem fun j _ ↦
    (potentialStabilizer V).zsmul_mem
      ((isPeriodicWith_iff_mem_potentialStabilizer V p).mp hV |>.2 j) (k j)) n
/-- Fundamental period cell $\prod_{j=0}^{d-1} \{0, \dots, p_j - 1\}$. -/
abbrev Cell {d : ℕ} (p : Fin d → ℕ) : Type := Π j : Fin d, Fin (p j)
/-- Canonical embedding of the fundamental cell into $\mathbb{Z}^d$. -/
def cellToInt {d : ℕ} {p : Fin d → ℕ} (r : Cell p) : Fin d → ℤ := fun j ↦ (r j : ℤ)
/-- Coordinate evaluation of `cellToInt`. -/
@[simp, grind =] lemma cellToInt_apply {d : ℕ} {p : Fin d → ℕ} (r : Cell p) (j : Fin d) :
    cellToInt r j = (r j : ℤ) := by rfl

/-- Euclidean decomposition $\mathbb{Z}^d \simeq \mathbb{Z}^d \times \mathrm{Cell}(p)$ via
$n_j = p_j k_j + r_j$ with $0 \le r_j < p_j$. -/
def latticeEquiv {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, 0 < p j) :
    (Fin d → ℤ) ≃ (Fin d → ℤ) × Cell p where
  toFun n :=
    (fun j ↦ n j / (p j : ℤ), fun j ↦ ⟨(n j % (p j : ℤ)).toNat, Int.ofNat_lt.mp <| by
      have hpj : (0 : ℤ) < (p j : ℤ) := Int.natCast_pos.mpr (hp j)
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpj.ne')]; exact Int.emod_lt_of_pos _ hpj⟩)
  invFun kr := fun j ↦ (p j : ℤ) * kr.1 j + (kr.2 j : ℤ)
  left_inv n := by
    ext j; have hpj : (0 : ℤ) < (p j : ℤ) := Int.natCast_pos.mpr (hp j)
    dsimp only; rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hpj.ne'), Int.mul_ediv_add_emod]
  right_inv kr := by
    ext j
    · have hpj : (0 : ℤ) < (p j : ℤ) := Int.natCast_pos.mpr (hp j)
      dsimp only; rw [Int.mul_add_ediv_left _ _ hpj.ne',
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (kr.2 j).isLt), add_zero]
    · dsimp only [Fin.val_mk]; rw [Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (kr.2 j).isLt),
        Int.toNat_natCast]
/-- Evaluation of `(latticeEquiv p hp).symm (k, r)` at coordinate `j`. -/
@[simp] lemma latticeEquiv_symm_apply {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, 0 < p j)
    (k : Fin d → ℤ) (r : Cell p) (j : Fin d) :
    (latticeEquiv p hp).symm (k, r) j = (p j : ℤ) * k j + (r j : ℤ) := by rfl
private lemma latticeEquiv_eq_add {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, 0 < p j) (n : Fin d → ℤ) :
    n = cellToInt (latticeEquiv p hp n).2 + fun j ↦ (p j : ℤ) * (latticeEquiv p hp n).1 j := by
  have hb : (latticeEquiv p hp).symm (latticeEquiv p hp n) = n := (latticeEquiv p hp).left_inv n
  ext j; have h := congrFun hb j; rw [latticeEquiv_symm_apply] at h
  simp only [Pi.add_apply, cellToInt_apply] at *; linarith
/-- Any $p$-periodic real potential on $\mathbb{Z}^d$ is bounded ($\in \ell^\infty$). -/
theorem periodic_potential_memℓp_top {d : ℕ} {V : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ}
    (hV : IsPeriodicWith V p) : Memℓp V ⊤ := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun r : Cell p ↦ ‖V (cellToInt r)‖).bddAbove
  refine memℓp_infty ⟨C, ?_⟩; rintro _ ⟨n, rfl⟩
  have hVn : V n = V (cellToInt (latticeEquiv p hV.1 n).2) := by
    conv_lhs => rw [latticeEquiv_eq_add p hV.1 n]; exact hV.add_period_mul _ _
  exact show ‖V n‖ ≤ C by rw [hVn]; exact hC ⟨(latticeEquiv p hV.1 n).2, rfl⟩
/-- Canonical lift of a $p$-periodic potential to $\ell^\infty(\mathbb{Z}^d; \mathbb{R})$. -/
def periodicPotentialLp {d : ℕ} (V : (Fin d → ℤ) → ℝ) {p : Fin d → ℕ}
    (hV : IsPeriodicWith V p) : lp (fun _ : Fin d → ℤ ↦ ℝ) ⊤ :=
  ⟨V, periodic_potential_memℓp_top hV⟩
/-- Coordinate evaluation of `periodicPotentialLp`. -/
@[simp, grind =] lemma periodicPotentialLp_apply {d : ℕ} (V : (Fin d → ℤ) → ℝ) {p : Fin d → ℕ}
    (hV : IsPeriodicWith V p) (n : Fin d → ℤ) : periodicPotentialLp V hV n = V n := by rfl
/-- The translational stabilizer of a $p$-periodic potential has finite index in $\mathbb{Z}^d$. -/
theorem finiteIndex_potentialStabilizer {d : ℕ} {V : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ}
    (hV : IsPeriodicWith V p) : (potentialStabilizer V).FiniteIndex := by
  have hsurj : Function.Surjective (fun r : Cell p ↦
      (QuotientAddGroup.mk (cellToInt r) : (Fin d → ℤ) ⧸ potentialStabilizer V)) := fun q ↦ by
    induction q using QuotientAddGroup.induction_on with | H n =>
      let kr := latticeEquiv p hV.1 n; refine ⟨kr.2, QuotientAddGroup.eq.mpr ?_⟩
      have hdiff : -cellToInt kr.2 + n = fun j ↦ (p j : ℤ) * kr.1 j := by
        ext j; have hj := congrFun (latticeEquiv_eq_add p hV.1 n) j
        simp only [Pi.add_apply, Pi.neg_apply] at *; linarith
      exact hdiff ▸ (mem_potentialStabilizer_iff V _).mpr fun m ↦ hV.add_period_mul m kr.1
  have : Finite ((Fin d → ℤ) ⧸ potentialStabilizer V) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-! ### 3. Bloch–Floquet Fundamental Cell, Gauge Equivalence, and Twist Matrices -/
/-- Cyclic forward step $r \mapsto r + e_j \pmod p$ in `Cell p`. -/
def stepPlus {d : ℕ} {p : Fin d → ℕ} (r : Cell p) (j : Fin d) : Cell p :=
  Function.update r j ⟨((r j).val + 1) % p j, Nat.mod_lt _ (Fin.pos (r j))⟩
/-- Cyclic backward step $r \mapsto r - e_j \pmod p$ in `Cell p`. -/
def stepMinus {d : ℕ} {p : Fin d → ℕ} (r : Cell p) (j : Fin d) : Cell p :=
  Function.update r j ⟨((r j).val + p j - 1) % p j, Nat.mod_lt _ (Fin.pos (r j))⟩
/-- Backward-after-forward step cancellation in `Cell p`. -/
@[simp] lemma stepMinus_stepPlus {d : ℕ} {p : Fin d → ℕ} (r : Cell p) (j : Fin d) :
    stepMinus (stepPlus r j) j = r := by
  ext k; by_cases hkj : k = j
  · subst hkj; simp only [stepMinus, stepPlus, Function.update_self, Fin.val_mk]
    have hlt := (r k).isLt
    by_cases hw : (r k).val + 1 = p k
    · rw [hw, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : p k - 1 < p k)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : (r k).val + 1 < p k),
        show (r k).val + 1 + p k - 1 = (r k).val + p k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt]
  · simp [stepMinus, stepPlus, Function.update_of_ne hkj]
/-- Forward-after-backward step cancellation in `Cell p`. -/
@[simp] lemma stepPlus_stepMinus {d : ℕ} {p : Fin d → ℕ} (r : Cell p) (j : Fin d) :
    stepPlus (stepMinus r j) j = r := by
  ext k; by_cases hkj : k = j
  · subst hkj; simp only [stepPlus, stepMinus, Function.update_self, Fin.val_mk]
    have hlt := (r k).isLt
    by_cases hz : (r k).val = 0
    · rw [hz, zero_add, Nat.mod_eq_of_lt (by omega : p k - 1 < p k),
        show p k - 1 + 1 = p k by omega, Nat.mod_self]
    · rw [show (r k).val + p k - 1 = (r k).val - 1 + p k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (r k).val - 1 < p k),
        show (r k).val - 1 + 1 = (r k).val by omega, Nat.mod_eq_of_lt hlt]
  · simp [stepPlus, stepMinus, Function.update_of_ne hkj]
/-- Equivalence between `stepPlus r j = r'` and `r = stepMinus r' j`. -/
lemma stepPlus_eq_iff {d : ℕ} {p : Fin d → ℕ} (r r' : Cell p) (j : Fin d) :
    stepPlus r j = r' ↔ r = stepMinus r' j :=
  ⟨fun h ↦ by rw [← h, stepMinus_stepPlus], fun h ↦ by rw [h, stepPlus_stepMinus]⟩
/-- Wrap-around characterization: `(r j).val + 1 = p j ↔ (stepPlus r j j).val = 0`. -/
lemma wrapPlus_iff_stepPlus_zero {d : ℕ} {p : Fin d → ℕ} (r : Cell p) (j : Fin d) :
    (r j).val + 1 = p j ↔ (stepPlus r j j).val = 0 := by
  simp only [stepPlus, Function.update_self, Fin.val_mk]; have hlt := (r j).isLt
  refine ⟨fun h ↦ by rw [h, Nat.mod_self], fun h ↦ ?_⟩
  by_contra hne; rw [Nat.mod_eq_of_lt (by omega : (r j).val + 1 < p j)] at h; omega
/-- Boundary-twisted Bloch matrix parametrized by $\alpha \in (\mathbb{R} / \mathbb{Z})^d$. -/
def blochTwistMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (α : UnitAddTorus (Fin d)) : Matrix (Cell p) (Cell p) ℂ :=
  fun r r' ↦ (if r = r' then (V (cellToInt r) : ℂ) else 0) +
    ∑ j : Fin d,
      ((if stepPlus r j = r' then (if (r j).val + 1 =
          p j then AddCircle.fourier 1 (α j) else 1) else 0) +
       (if stepMinus r j = r' then (if (r j).val =
           0 then AddCircle.fourier (-1) (α j) else 1) else 0))
/-- Boundary-twisted Bloch–Floquet matrix $H_V(\theta)$ on $\mathbb{C}^{\mathrm{Cell}(p)}$. -/
def blochFloquetMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) (θ : Fin d → ℝ) :
    Matrix (Cell p) (Cell p) ℂ :=
  blochTwistMatrix V p fun j ↦ (((p j : ℝ) * θ j : ℝ) : UnitAddCircle)
/-- Explicit entry formula for `blochFloquetMatrix V p θ` using complex exponentials. -/
lemma blochFloquetMatrix_apply {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) (θ : Fin d → ℝ)
    (r r' : Cell p) :
    blochFloquetMatrix V p θ r r' =
      (if r = r' then (V (cellToInt r) : ℂ) else 0) +
        ∑ j : Fin d,
          ((if stepPlus r j = r' then
              (if (r j).val + 1 = p j then
                Complex.exp (2 * Real.pi * Complex.I * (p j : ℂ) * (θ j : ℂ)) else 1) else 0) +
           (if stepMinus r j = r' then
              (if (r j).val = 0 then
                Complex.exp (-2 * Real.pi * Complex.I * (p j : ℂ) * (θ j : ℂ)) else 1)
            else 0)) := by
  simp only [blochFloquetMatrix, blochTwistMatrix]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show AddCircle.fourier (1 : ℤ) ((((p j : ℝ) * θ j : ℝ) : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * (p j : ℂ) * (θ j : ℂ)) by
        rw [AddCircle.fourier_coe_apply]; push_cast; ring_nf,
    show AddCircle.fourier (-1 : ℤ) ((((p j : ℝ) * θ j : ℝ) : UnitAddCircle)) =
      Complex.exp (-2 * Real.pi * Complex.I * (p j : ℂ) * (θ j : ℂ)) by
        rw [AddCircle.fourier_coe_apply]; push_cast; ring_nf]

/-- Gauge-equivalent Bloch matrix $\widetilde{H}_V(\theta)$ with hop phases
$e^{\pm 2\pi i \theta_j}$. -/
def blochGaugeMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) (θ : Fin d → ℝ) :
    Matrix (Cell p) (Cell p) ℂ :=
  fun r r' ↦ (if r = r' then (V (cellToInt r) : ℂ) else 0) +
    ∑ j : Fin d,
      ((if stepPlus r j = r' then Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ)) else 0) +
       (if stepMinus r j = r' then Complex.exp (-2 * Real.pi * Complex.I * (θ j : ℂ)) else 0))

/-- Entrywise Hermiticity of `blochTwistMatrix V p α`. -/
theorem isHermitian_blochTwistMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (α : UnitAddTorus (Fin d)) : (blochTwistMatrix V p α).IsHermitian := by
  ext r r'
  simp only [Matrix.conjTranspose_apply, blochTwistMatrix, star_add, star_sum, Complex.star_def]
  congr 1
  · by_cases h : r = r' <;> simp [h, Ne.symm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [add_comm]; congr 1
    · by_cases hsp : stepPlus r j = r'
      · subst hsp; simp only [stepMinus_stepPlus, ↓reduceIte, ← wrapPlus_iff_stepPlus_zero,
          apply_ite (starRingEnd ℂ), map_one]
        split_ifs
        · simpa [Complex.star_def] using congrArg star (AddCircle.fourier_neg (n :=
            (1 : ℤ)) (x := α j))
        · rfl
      · simp [hsp, show stepMinus r' j ≠ r from fun h ↦ hsp ((stepPlus_eq_iff r r' j).mpr h.symm)]
    · by_cases hsm : stepMinus r j = r'
      · subst hsm; simp only [stepPlus_stepMinus, ↓reduceIte, wrapPlus_iff_stepPlus_zero,
          apply_ite (starRingEnd ℂ), map_one]
        split_ifs
        · simpa [Complex.star_def] using (AddCircle.fourier_neg (n := (1 : ℤ)) (x := α j)).symm
        · rfl
      · simp [hsm, show stepPlus r' j ≠ r from fun h ↦ hsm (((stepPlus_eq_iff r' r j).mp h).symm)]
/-- The Bloch–Floquet matrix `blochFloquetMatrix V p θ` is Hermitian for every $\theta$. -/
theorem isHermitian_blochFloquetMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (θ : Fin d → ℝ) : (blochFloquetMatrix V p θ).IsHermitian :=
  isHermitian_blochTwistMatrix V p _

/-- Diagonal gauge unitary $U_\theta(r, r) = \exp\bigl(2\pi i \sum_j \theta_j r_j\bigr)$. -/
def blochGaugeUnitary {d : ℕ} (p : Fin d → ℕ) (θ : Fin d → ℝ) :
    Matrix.unitaryGroup (Cell p) ℂ :=
  ⟨Matrix.diagonal fun r : Cell p ↦
      Complex.exp (2 * Real.pi * Complex.I * ∑ j : Fin d, (θ j : ℂ) * ((r j).val : ℂ)), by
    rw [Matrix.mem_unitaryGroup_iff']; ext r r'
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hrr' : r = r'
    · subst hrr'; rw [Finset.sum_eq_single r (fun _ _ hx ↦ by simp [hx]) (by simp)]
      simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
        Complex.conj_ofReal, map_ofNat, Complex.conj_I, map_sum, map_natCast, mul_neg, neg_mul,
        neg_add_cancel, Complex.exp_zero]
    · rw [Finset.sum_eq_zero fun x _ ↦ by by_cases hxr : x = r <;> simp [hxr, hrr']]; simp [hrr']⟩

/-- Gauge equivalence $U_\theta^* H_V(\theta) U_\theta = \widetilde{H}_V(\theta)$. -/
theorem blochGaugeUnitary_conj_blochFloquetMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ)
    (p : Fin d → ℕ) (θ : Fin d → ℝ) :
    (blochGaugeUnitary p θ : Matrix (Cell p) (Cell p) ℂ)ᴴ *
      blochFloquetMatrix V p θ * (blochGaugeUnitary p θ : Matrix (Cell p) (Cell p) ℂ) =
      blochGaugeMatrix V p θ := by
  let c : ℂ := 2 * Real.pi * Complex.I
  let φ : Cell p → ℂ := fun r ↦ ∑ k : Fin d, (θ k : ℂ) * ((r k).val : ℂ)
  ext r r'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blochGaugeUnitary, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single r' (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single r (fun _ _ h ↦ by simp [h]) (by simp)]
  simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj]
  rw [show starRingEnd ℂ (2 * Real.pi * Complex.I * φ r) = -(c * φ r) by
        simp only [c, φ, map_mul, Complex.conj_ofReal, map_ofNat, Complex.conj_I, map_sum,
          map_natCast]; ring,
    blochFloquetMatrix_apply, blochGaugeMatrix, mul_add, add_mul]; congr 1
  · by_cases hrr' : r = r'
    · subst hrr'; simp only [↓reduceIte, c, φ]
      rw [mul_right_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    · simp [hrr']
  · rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_add, add_mul]; congr 1
    · by_cases hsp : stepPlus r j = r'
      · subst hsp; have hlt := (r j).isLt
        have hd : c * (φ (stepPlus r j) - φ r) =
            c * ((θ j : ℂ) - (if (r j).val + 1 = p j then (p j : ℂ) * (θ j : ℂ) else 0)) := by
          congr 1; dsimp only [φ]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
            (fun k _ hkj ↦ by simp [stepPlus, Function.update_of_ne hkj]) (by simp)]
          simp only [stepPlus, Function.update_self, Fin.val_mk]
          by_cases hw : (r j).val + 1 = p j
          · simp only [hw, ↓reduceIte, Nat.mod_self, Nat.cast_zero, mul_zero, zero_sub]
            rw [← show ((r j).val : ℂ) + 1 = (p j : ℂ) by exact_mod_cast hw]; ring
          · simp only [hw, ↓reduceIte, sub_zero, Nat.mod_eq_of_lt (by omega : (r j).val + 1 < p j),
              Nat.cast_add, Nat.cast_one]; ring
        by_cases hw : (r j).val + 1 = p j <;> simp only [↓reduceIte, hw, c, φ] at hd ⊢
        · rw [mul_right_comm, ← Complex.exp_add, mul_right_comm, ← Complex.exp_add]
          congr 1; linear_combination hd
        · rw [sub_zero] at hd; rw [mul_one, ← Complex.exp_add]; congr 1; linear_combination hd
      · simp [hsp]
    · by_cases hsm : stepMinus r j = r'
      · subst hsm; have hlt := (r j).isLt
        have hd : c * (φ (stepMinus r j) - φ r) =
            c * (-(θ j : ℂ) + (if (r j).val = 0 then (p j : ℂ) * (θ j : ℂ) else 0)) := by
          congr 1; dsimp only [φ]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
            (fun k _ hkj ↦ by simp [stepMinus, Function.update_of_ne hkj]) (by simp)]
          simp only [stepMinus, Function.update_self, Fin.val_mk]
          by_cases hz : (r j).val = 0
          · simp only [hz, ↓reduceIte, zero_add, Nat.mod_eq_of_lt (by omega : p j - 1 < p j),
              Nat.cast_zero, mul_zero, sub_zero, Nat.cast_sub (by omega : 1 ≤ p j), Nat.cast_one]
            ring
          · simp only [hz, ↓reduceIte, add_zero, show (r j).val + p j - 1 = (r j).val - 1 + p j by
              omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (r j).val - 1 < p j),
              Nat.cast_sub (by omega : 1 ≤ (r j).val), Nat.cast_one]; ring
        by_cases hz : (r j).val = 0 <;> simp only [↓reduceIte, hz, c, φ] at hd ⊢
        · rw [mul_right_comm, ← Complex.exp_add, mul_right_comm, ← Complex.exp_add]
          congr 1; linear_combination hd
        · rw [add_zero] at hd; rw [mul_one, ← Complex.exp_add]; congr 1; linear_combination hd
      · simp [hsm]
/-- The gauge-equivalent Bloch matrix `blochGaugeMatrix V p θ` is Hermitian for every $\theta$. -/
theorem isHermitian_blochGaugeMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (θ : Fin d → ℝ) : (blochGaugeMatrix V p θ).IsHermitian :=
  blochGaugeUnitary_conj_blochFloquetMatrix V p θ ▸
    Matrix.isHermitian_conjTranspose_mul_mul _ (isHermitian_blochFloquetMatrix V p θ)
/-- The real spectra of `blochFloquetMatrix V p θ` and `blochGaugeMatrix V p θ` coincide. -/
theorem spectrum_real_blochFloquetMatrix_eq_blochGaugeMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ)
    (p : Fin d → ℕ) (θ : Fin d → ℝ) :
    spectrum ℝ (blochFloquetMatrix V p θ) = spectrum ℝ (blochGaugeMatrix V p θ) := by
  let U := blochGaugeUnitary p θ
  rw [← blochGaugeUnitary_conj_blochFloquetMatrix V p θ, show (U : Matrix (Cell p) (Cell p) ℂ)ᴴ *
      blochFloquetMatrix V p θ * U = Unitary.conjStarAlgAut ℂ _ (star U) (blochFloquetMatrix V p θ)
      by simp [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]]
  exact (AlgEquiv.spectrum_eq ((Unitary.conjStarAlgAut ℂ _ (star U)).toAlgEquiv.restrictScalars ℝ)
    (blochFloquetMatrix V p θ)).symm
/-- Ascending eigenvalues of `blochFloquetMatrix V p θ` and `blochGaugeMatrix V p θ` coincide. -/
theorem eigenvaluesInc_blochFloquetMatrix_eq_blochGaugeMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ)
    (p : Fin d → ℕ) (θ : Fin d → ℝ) (i : Fin (Fintype.card (Cell p))) :
    (isHermitian_blochFloquetMatrix V p θ).eigenvaluesInc i =
      (isHermitian_blochGaugeMatrix V p θ).eigenvaluesInc i :=
  ((isHermitian_blochFloquetMatrix V p θ).eigenvaluesInc_conjTranspose_mul_mul_of_unitary
    (U := (blochGaugeUnitary p θ : Matrix (Cell p) (Cell p) ℂ))
    (Unitary.coe_star_mul_self (blochGaugeUnitary p θ)) i).symm.trans
    (congrFun (Matrix.IsHermitian.eigenvaluesInc_congr
      (blochGaugeUnitary_conj_blochFloquetMatrix V p θ) _ _) i)
/-- Dual-lattice periodicity: shifting $\theta_j$ by $k_j / p_j$ preserves $H_V(\theta)$. -/
theorem blochFloquetMatrix_add_invPeriod {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (hp : ∀ j, 0 < p j) (θ : Fin d → ℝ) (k : Fin d → ℤ) :
    blochFloquetMatrix V p (fun j ↦ θ j + (k j : ℝ) / (p j : ℝ)) = blochFloquetMatrix V p θ := by
  simp only [blochFloquetMatrix]; congr 1; ext j
  have hpj : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp j).ne'
  rw [show (p j : ℝ) * (θ j + (k j : ℝ) / (p j : ℝ)) = (p j : ℝ) * θ j + (k j : ℝ) by
    field_simp [hpj]]
  exact AddCircle.coe_add_intCast ((p j : ℝ) * θ j) (k j)
/-- Integer periodicity: shifting $\theta$ by $k \in \mathbb{Z}^d$ preserves $H_V(\theta)$. -/
theorem blochFloquetMatrix_add_int {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (θ : Fin d → ℝ) (k : Fin d → ℤ) :
    blochFloquetMatrix V p (fun j ↦ θ j + (k j : ℝ)) = blochFloquetMatrix V p θ := by
  simp only [blochFloquetMatrix]; congr 1; ext j
  rw [show (p j : ℝ) * (θ j + (k j : ℝ)) = (p j : ℝ) * θ j + ((p j * k j : ℤ) : ℝ) by
    push_cast; ring]
  exact AddCircle.coe_add_intCast ((p j : ℝ) * θ j) (p j * k j)
/-- Operator-norm Lipschitz bound for `blochGaugeMatrix`. -/
theorem norm_blochGaugeMatrix_sub_le {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (θ θ' : Fin d → ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (blochGaugeMatrix V p θ - blochGaugeMatrix V p θ')‖ ≤
      ∑ j : Fin d, 4 * Real.pi * |θ j - θ' j| := by
  have hperm : ∀ e : Cell p ≃ Cell p,
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (fun r r' : Cell p ↦ if e r = r' then (1 : ℂ) else 0)‖ ≤ 1 :=
    fun e ↦ by
      let M : Matrix (Cell p) (Cell p) ℂ := fun r r' ↦ if e r = r' then 1 else 0
      refine (Matrix.toEuclideanCLM (𝕜 := ℂ) M).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp_rw [show ∀ r : Cell p, Matrix.toEuclideanCLM (𝕜 := ℂ) M x r = x (e r) from fun r ↦ by
        change (M *ᵥ x.ofLp) r = x (e r); simp [M, Matrix.mulVec, dotProduct]]
      exact le_of_eq (Fintype.sum_equiv e _ (fun r ↦ ‖x r‖ ^ 2) fun _ ↦ rfl)
  have hexp : ∀ (s a b : ℝ), |s| = 1 →
      ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (a : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (b : ℂ))‖ ≤ 2 * Real.pi * |a - b| := by
    intro s a b hs
    rw [show Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (a : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (b : ℂ)) =
        Complex.exp (((2 * Real.pi * s * b : ℝ) : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((2 * Real.pi * s * (a - b) : ℝ) : ℂ)) - 1) by
            rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2 <;> push_cast <;> ring,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq <| by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, hs, mul_one,
        abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  let P : Fin d → Matrix (Cell p) (Cell p) ℂ := fun j r r' ↦ if stepPlus r j = r' then 1 else 0
  let Q : Fin d → Matrix (Cell p) (Cell p) ℂ := fun j r r' ↦ if stepMinus r j = r' then 1 else 0
  let cP : Fin d → ℂ := fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (θ j : ℂ)) -
      Complex.exp (2 * Real.pi * Complex.I * (θ' j : ℂ))
  let cM : Fin d → ℂ := fun j ↦ Complex.exp (-2 * Real.pi * Complex.I * (θ j : ℂ)) -
      Complex.exp (-2 * Real.pi * Complex.I * (θ' j : ℂ))
  rw [show blochGaugeMatrix V p θ - blochGaugeMatrix V p θ' =
      ∑ j : Fin d, (cP j • P j + cM j • Q j) by
        ext r r'; simp only [Matrix.sub_apply, blochGaugeMatrix, Matrix.sum_apply, Matrix.add_apply]
        rw [add_sub_add_comm, sub_self, zero_add, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul]; dsimp only [cP, cM, P, Q]; split_ifs <;> ring,
    map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [map_add, map_smul, map_smul]
  have hcP : ‖cP j‖ ≤ 2 * Real.pi * |θ j - θ' j| := by
    simpa [cP] using hexp 1 (θ j) (θ' j) (by simp)
  have hcM : ‖cM j‖ ≤ 2 * Real.pi * |θ j - θ' j| := by
    simpa [cM] using hexp (-1) (θ j) (θ' j) (by simp)
  let ej : Cell p ≃ Cell p := ⟨(stepPlus · j), (stepMinus · j), (stepMinus_stepPlus · j),
    (stepPlus_stepMinus · j)⟩
  have hP : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P j)‖ ≤ 1 := hperm ej
  have hQ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Q j)‖ ≤ 1 := hperm ej.symm
  have htri := (norm_add_le (cP j • Matrix.toEuclideanCLM (𝕜 := ℂ) (P j))
    (cM j • Matrix.toEuclideanCLM (𝕜 := ℂ) (Q j))).trans (by rw [norm_smul, norm_smul])
  nlinarith [norm_nonneg (cP j), norm_nonneg (cM j)]

/-! ### 4. Floquet Eigenvalues, Spectral Bands, and Bloch–Floquet Spectral Theorem -/
/-- The `i`-th ascending Floquet eigenvalue $\lambda_i(\theta)$ of `blochFloquetMatrix V p θ`. -/
def blochFloquetEigenvalue {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) (θ : Fin d → ℝ)
    (i : Fin (Fintype.card (Cell p))) : ℝ :=
  (isHermitian_blochFloquetMatrix V p θ).eigenvaluesInc i
/-- Definitional equality for `blochFloquetEigenvalue`. -/
lemma blochFloquetEigenvalue_def {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) (θ : Fin d → ℝ)
    (i : Fin (Fintype.card (Cell p))) :
    blochFloquetEigenvalue V p θ i = (isHermitian_blochFloquetMatrix V p θ).eigenvaluesInc i := by
  rfl
/-- The real spectrum of `blochFloquetMatrix V p θ` is the range of `blochFloquetEigenvalue`. -/
theorem spectrum_real_blochFloquetMatrix_eq_range_blochFloquetEigenvalue {d : ℕ}
    (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) (θ : Fin d → ℝ) :
    spectrum ℝ (blochFloquetMatrix V p θ) = Set.range (blochFloquetEigenvalue V p θ) := by
  have hH := isHermitian_blochFloquetMatrix V p θ
  rw [hH.spectrum_real_eq_range_eigenvalues]; ext lam; simp only [Set.mem_range]; constructor
  · rintro ⟨r, rfl⟩
    refine ⟨((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Cell p)))).symm r).rev, ?_⟩
    change hH.eigenvaluesInc _ = _; rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]; rfl
  · rintro ⟨i, rfl⟩
    refine ⟨Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Cell p))) i.rev, ?_⟩
    rw [hH.eigenvalues_apply_equivOfCardEq, ← hH.eigenvaluesInc_def]; rfl
/-- Ascending monotonicity of the Floquet eigenvalues $\lambda_i(\theta)$. -/
lemma monotone_blochFloquetEigenvalue {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (θ : Fin d → ℝ) : Monotone (blochFloquetEigenvalue V p θ) :=
  (isHermitian_blochFloquetMatrix V p θ).eigenvaluesInc_mono

section L2OpNorm
open scoped Matrix.Norms.L2Operator
/-- Spectral Lipschitz bound for `blochFloquetEigenvalue`. -/
theorem abs_blochFloquetEigenvalue_sub_le {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (θ θ' : Fin d → ℝ) (i : Fin (Fintype.card (Cell p))) :
    |blochFloquetEigenvalue V p θ i - blochFloquetEigenvalue V p θ' i| ≤
      ∑ j : Fin d, 4 * Real.pi * |θ j - θ' j| := by
  classical
  rw [blochFloquetEigenvalue, blochFloquetEigenvalue,
    eigenvaluesInc_blochFloquetMatrix_eq_blochGaugeMatrix V p θ i,
    eigenvaluesInc_blochFloquetMatrix_eq_blochGaugeMatrix V p θ' i,
    Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
  refine ((isHermitian_blochGaugeMatrix V p θ).abs_eigenvalues₀_sub_le_norm
    (isHermitian_blochGaugeMatrix V p θ') i.rev).trans ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact norm_blochGaugeMatrix_sub_le V p θ θ'
end L2OpNorm
/-- Continuity of the `i`-th Floquet band function $\theta \mapsto \lambda_i(\theta)$. -/
theorem continuous_blochFloquetEigenvalue {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (i : Fin (Fintype.card (Cell p))) :
    Continuous (fun θ : Fin d → ℝ ↦ blochFloquetEigenvalue V p θ i) := by
  rw [Metric.continuous_iff]; intro θ ε hε
  refine ⟨ε / (4 * Real.pi * (d : ℝ) + 1), by positivity, fun θ' hθ' ↦ ?_⟩
  have h1 : ∑ j : Fin d, 4 * Real.pi * |θ' j - θ j| ≤ 4 * Real.pi * (d : ℝ) * dist θ' θ := by
    rw [dist_eq_norm]; exact (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (θ' - θ) j)
      (by positivity)).trans (by simp [mul_assoc, mul_comm])
  calc dist (blochFloquetEigenvalue V p θ' i) (blochFloquetEigenvalue V p θ i)
      ≤ 4 * Real.pi * (d : ℝ) * dist θ' θ := by
        rw [Real.dist_eq]; exact (abs_blochFloquetEigenvalue_sub_le V p θ' θ i).trans h1
    _ ≤ 4 * Real.pi * (d : ℝ) * (ε / (4 * Real.pi * (d : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hθ'.le (by positivity)
    _ < (4 * Real.pi * (d : ℝ) + 1) * (ε / (4 * Real.pi * (d : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)
/-- Dual-lattice periodicity of ordered Floquet eigenvalues. -/
theorem blochFloquetEigenvalue_add_invPeriod {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (hp : ∀ j, 0 < p j) (θ : Fin d → ℝ) (k : Fin d → ℤ) (i : Fin (Fintype.card (Cell p))) :
    blochFloquetEigenvalue V p (fun j ↦ θ j + (k j : ℝ) / (p j : ℝ)) i =
      blochFloquetEigenvalue V p θ i :=
  congrFun (Matrix.IsHermitian.eigenvaluesInc_congr
    (blochFloquetMatrix_add_invPeriod V p hp θ k) _ _) i
/-- Integer periodicity of ordered Floquet eigenvalues. -/
theorem blochFloquetEigenvalue_add_int {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (θ : Fin d → ℝ) (k : Fin d → ℤ) (i : Fin (Fintype.card (Cell p))) :
    blochFloquetEigenvalue V p (fun j ↦ θ j + (k j : ℝ)) i =
      blochFloquetEigenvalue V p θ i :=
  congrFun (Matrix.IsHermitian.eigenvaluesInc_congr
    (blochFloquetMatrix_add_int V p θ k) _ _) i
/-- Half-open unit fundamental domain $[0, 1)^d \subset \mathbb{R}^d$. -/
def unitCubeIco (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (0 : ℝ) 1
/-- Lower endpoint of the `i`-th spectral band. -/
def bandMin {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) (i : Fin (Fintype.card (Cell p))) : ℝ :=
  sInf ((fun θ ↦ blochFloquetEigenvalue V p θ i) '' unitCubeIco d)
/-- Upper endpoint of the `i`-th spectral band. -/
def bandMax {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) (i : Fin (Fintype.card (Cell p))) : ℝ :=
  sSup ((fun θ ↦ blochFloquetEigenvalue V p θ i) '' unitCubeIco d)
/-- The image of $\lambda_i$ on $[0, 1)^d$ equals $[\mathrm{bandMin}_i, \mathrm{bandMax}_i]$. -/
theorem image_blochFloquetEigenvalue_unitCubeIco_eq_Icc {d : ℕ} (V : (Fin d → ℤ) → ℝ)
    (p : Fin d → ℕ) (i : Fin (Fintype.card (Cell p))) :
    (fun θ ↦ blochFloquetEigenvalue V p θ i) '' unitCubeIco d =
      Set.Icc (bandMin V p i) (bandMax V p i) := by
  let f : (Fin d → ℝ) → ℝ := fun θ ↦ blochFloquetEigenvalue V p θ i
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have heq : f '' unitCubeIco d = f '' K := Set.Subset.antisymm
    (Set.image_mono fun _ hθ j hj ↦ Set.Ico_subset_Icc_self (hθ j hj)) fun _ ⟨θ, hθ, h⟩ ↦ by
      subst h; let k : Fin d → ℤ := fun j ↦ if θ j = 1 then -1 else 0
      refine ⟨fun j ↦ θ j + (k j : ℝ), fun j hj ↦ ?_, blochFloquetEigenvalue_add_int V p θ k i⟩
      rcases eq_or_lt_of_le (hθ j hj).2 with h1 | hlt
      · simp [k, h1]
      · simp [k, hlt.ne, (hθ j hj).1, hlt]
  have hS : IsCompact (f '' K) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_blochFloquetEigenvalue V p i)
  have hSne : (f '' K).Nonempty := ⟨f 0, 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hSconn : IsPreconnected (f '' K) :=
    ((convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1).isPreconnected).image f
      (continuous_blochFloquetEigenvalue V p i).continuousOn
  change f '' unitCubeIco d = Set.Icc (sInf (f '' unitCubeIco d)) (sSup (f '' unitCubeIco d))
  rw [heq]
  exact Set.Subset.antisymm (fun y hy ↦ ⟨csInf_le hS.bddBelow hy, le_csSup hS.bddAbove hy⟩)
    (hSconn.Icc_subset (hS.sInf_mem hSne) (hS.sSup_mem hSne))
/-- Each spectral band interval $[a_i, b_i]$ is nonempty ($a_i \le b_i$). -/
theorem bandMin_le_bandMax {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (i : Fin (Fintype.card (Cell p))) : bandMin V p i ≤ bandMax V p i := by
  have h0 : blochFloquetEigenvalue V p 0 i ∈ Set.Icc (bandMin V p i) (bandMax V p i) :=
    image_blochFloquetEigenvalue_unitCubeIco_eq_Icc V p i ▸
      ⟨0, fun _ _ ↦ ⟨le_rfl, zero_lt_one⟩, rfl⟩
  exact h0.1.trans h0.2
/-- Periodic band-width bound $\mathrm{bandMax}_i - \mathrm{bandMin}_i \le \sum_j 2\pi / p_j$. -/
theorem bandMax_sub_bandMin_le {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ)
    (hp : ∀ j, 0 < p j) (i : Fin (Fintype.card (Cell p))) :
    bandMax V p i - bandMin V p i ≤ ∑ j : Fin d, 2 * Real.pi / (p j : ℝ) := by
  obtain ⟨θ₁, _, hθ₁⟩ :
      bandMin V p i ∈ (fun θ ↦ blochFloquetEigenvalue V p θ i) '' unitCubeIco d := by
    rw [image_blochFloquetEigenvalue_unitCubeIco_eq_Icc]; exact ⟨le_rfl, bandMin_le_bandMax V p i⟩
  obtain ⟨θ₂, _, hθ₂⟩ :
      bandMax V p i ∈ (fun θ ↦ blochFloquetEigenvalue V p θ i) '' unitCubeIco d := by
    rw [image_blochFloquetEigenvalue_unitCubeIco_eq_Icc]; exact ⟨bandMin_le_bandMax V p i, le_rfl⟩
  let k : Fin d → ℤ := fun j ↦ ⌊(θ₁ j - θ₂ j) * (p j : ℝ) + 1 / 2⌋
  let θ' : Fin d → ℝ := fun j ↦ θ₂ j + (k j : ℝ) / (p j : ℝ)
  have hdist : ∀ j : Fin d, |θ' j - θ₁ j| ≤ 1 / (2 * (p j : ℝ)) := fun j ↦ by
    have hpj : (0 : ℝ) < (p j : ℝ) := Nat.cast_pos.mpr (hp j)
    have hhalf : |(k j : ℝ) - (θ₁ j - θ₂ j) * (p j : ℝ)| ≤ 1 / 2 := abs_le.mpr
      ⟨by linarith [Int.lt_floor_add_one ((θ₁ j - θ₂ j) * (p j : ℝ) + 1 / 2)],
       by linarith [Int.floor_le ((θ₁ j - θ₂ j) * (p j : ℝ) + 1 / 2)]⟩
    rw [show θ' j - θ₁ j = ((k j : ℝ) - (θ₁ j - θ₂ j) * (p j : ℝ)) / (p j : ℝ) by
        dsimp only [θ']; field_simp [hpj.ne']; ring, abs_div, abs_of_pos hpj]
    exact (div_le_div_of_nonneg_right hhalf hpj.le).trans_eq (by ring)
  calc bandMax V p i - bandMin V p i
      ≤ |blochFloquetEigenvalue V p θ' i - blochFloquetEigenvalue V p θ₁ i| := by
        rw [(blochFloquetEigenvalue_add_invPeriod V p hp θ₂ k i).trans hθ₂,
          show blochFloquetEigenvalue V p θ₁ i = bandMin V p i from hθ₁]; exact le_abs_self _
    _ ≤ ∑ j : Fin d, 4 * Real.pi * |θ' j - θ₁ j| := abs_blochFloquetEigenvalue_sub_le V p θ' θ₁ i
    _ ≤ ∑ j : Fin d, 4 * Real.pi * (1 / (2 * (p j : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdist j) (by positivity)
    _ = ∑ j : Fin d, 2 * Real.pi / (p j : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
        have hpj : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp j).ne'; field_simp [hpj]; ring
/-- Haar probability measure on the `d`-dimensional unit torus $(\mathbb{R} / \mathbb{Z})^d$. -/
abbrev torusMeasure (d : ℕ) : MeasureTheory.Measure (UnitAddTorus (Fin d)) :=
  MeasureTheory.Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle
private abbrev L2Cell {d : ℕ} (p : Fin d → ℕ) :=
  PiLp 2 (fun _ : Cell p ↦ MeasureTheory.Lp ℂ 2 (torusMeasure d))
private def cellSliceEquiv {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, 0 < p j) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Cell p ↦ lp (fun _ : Fin d → ℤ ↦ ℂ) 2) :=
  let e := latticeEquiv p hp
  have hslice : ∀ f : PiLp 2 (fun _ : Cell p ↦ lp (fun _ : Fin d → ℤ ↦ ℂ) 2),
      Summable (fun n ↦ ‖f (e n).2 (-(e n).1)‖ ^ (2 : ℝ)) ∧
      ∑' n, ‖f (e n).2 (-(e n).1)‖ ^ (2 : ℝ) = ‖f‖ ^ (2 : ℝ) := fun f ↦ by
    let Φ : (Fin d → ℤ) ≃ (Σ _ : Cell p, Fin d → ℤ) :=
      e.trans ⟨fun kr ↦ ⟨kr.2, -kr.1⟩, fun rk ↦ (-rk.2, rk.1),
        fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
    have hsig : Summable fun x : Σ _ : Cell p, Fin d → ℤ ↦ ‖f x.1 x.2‖ ^ (2 : ℝ) :=
      (summable_sigma_of_nonneg (fun _ ↦ by positivity)).2
        ⟨fun r ↦ by simpa using (lp.memℓp (f r)).summable (by norm_num), Summable.of_finite⟩
    refine ⟨(Φ.summable_iff (f := fun x : Σ _ : Cell p, Fin d → ℤ ↦ ‖f x.1 x.2‖ ^ (2 : ℝ))).mpr
      hsig, ?_⟩
    calc ∑' n : Fin d → ℤ, ‖f (e n).2 (-(e n).1)‖ ^ (2 : ℝ)
        = ∑' x : Σ _ : Cell p, Fin d → ℤ, ‖f x.1 x.2‖ ^ (2 : ℝ) :=
          Φ.tsum_eq fun x : Σ _ : Cell p, Fin d → ℤ ↦ ‖f x.1 x.2‖ ^ (2 : ℝ)
      _ = ∑ r : Cell p, ∑' k : Fin d → ℤ, ‖f r k‖ ^ (2 : ℝ) := by rw [hsig.tsum_sigma, tsum_fintype]
      _ = ∑ r : Cell p, ‖f r‖ ^ (2 : ℝ) := Finset.sum_congr rfl fun r _ ↦ by
          simpa using (lp.norm_rpow_eq_tsum (by norm_num) (f r)).symm
      _ = ‖f‖ ^ (2 : ℝ) := by rw [Real.rpow_two, PiLp.norm_sq_eq_of_L2]; simp
  let toFun : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →
      PiLp 2 (fun _ : Cell p ↦ lp (fun _ : Fin d → ℤ ↦ ℂ) 2) := fun ψ ↦
    WithLp.toLp 2 fun r ↦ ⟨fun k ↦ ψ (e.symm (-k, r)), by
      have h := (lp.memℓp ψ).indicator_comp (s := Set.univ) (g := fun k ↦ e.symm (-k, r))
        fun _ _ _ _ heq ↦ by simpa using congrArg (fun n ↦ (e n).1) heq
      rwa [Set.indicator_univ] at h⟩
  let invFun : PiLp 2 (fun _ : Cell p ↦ lp (fun _ : Fin d → ℤ ↦ ℂ) 2) →
      lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := fun f ↦
    ⟨fun n ↦ f (e n).2 (-(e n).1), memℓp_gen (by simpa using (hslice f).1)⟩
  have hinv_norm : ∀ f, ‖invFun f‖ = ‖f‖ := fun f ↦ by
    have h1 : ‖invFun f‖ ^ (2 : ℝ) = ∑' i : Fin d → ℤ, ‖invFun f i‖ ^ (2 : ℝ) := by
      simpa [ENNReal.toReal_ofNat] using
        lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (invFun f)
    exact Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg _) (norm_nonneg _)
      (h1.trans (hslice f).2)
  LinearIsometryEquiv.ofBounds
    { toFun := toFun, invFun := invFun, left_inv := fun _ ↦ by ext; simp [toFun, invFun]
      right_inv := fun _ ↦ by ext; simp [toFun, invFun]
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }
    (fun ψ ↦ le_of_eq ((hinv_norm (toFun ψ)).symm.trans
      (congrArg norm (by ext; simp [toFun, invFun]))))
    (fun f ↦ le_of_eq (hinv_norm f))
/-- Unitary Bloch–Floquet Fourier transform on $\ell^2(\mathbb{Z}^d; \mathbb{C})$. -/
def blochTransform {d : ℕ} (p : Fin d → ℕ) (hp : ∀ j, 0 < p j) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Cell p ↦ MeasureTheory.Lp ℂ 2 (torusMeasure d)) :=
  (cellSliceEquiv p hp).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦
      (UnitAddTorus.mFourierBasis (d := Fin d)).repr.symm)
/-- Continuity of the boundary-twisted Bloch matrix $\alpha \mapsto M_V(\alpha)$. -/
theorem continuous_blochTwistMatrix {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) :
    Continuous (blochTwistMatrix V p) := by
  refine continuous_matrix fun r r' ↦ Continuous.add continuous_const
    (continuous_finsetSum _ fun j _ ↦ Continuous.add ?_ ?_)
  · split_ifs <;> first | exact (AddCircle.fourier (1 : ℤ)).continuous.comp (continuous_apply j) |
      exact continuous_const
  · split_ifs <;> first | exact (AddCircle.fourier (-1 : ℤ)).continuous.comp (continuous_apply j) |
      exact continuous_const
/-- Continuous family of Bloch–Floquet matrices on `UnitAddTorus (Fin d)`. -/
def blochTwistContinuousMap {d : ℕ} (V : (Fin d → ℤ) → ℝ) (p : Fin d → ℕ) :
    C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ) :=
  ⟨blochTwistMatrix V p, continuous_blochTwistMatrix V p⟩
private abbrev matEntry {d : ℕ} {p : Fin d → ℕ}
    (A : C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ)) (r r' : Cell p) :
    MeasureTheory.Lp ℂ ⊤ (torusMeasure d) :=
  ContinuousMap.toLp ⊤ (torusMeasure d) ℂ ⟨fun α ↦ A α r r', A.continuous.matrix_elem r r'⟩
/-- Fiberwise matrix multiplication operator on $L^2((\mathbb{R}/\mathbb{Z})^d)^{\mathrm{Cell}}$. -/
def fiberMatrixOp {d : ℕ} {p : Fin d → ℕ}
    (A : C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ)) :
    PiLp 2 (fun _ : Cell p ↦ MeasureTheory.Lp ℂ 2 (torusMeasure d)) →L[ℂ]
      PiLp 2 (fun _ : Cell p ↦ MeasureTheory.Lp ℂ 2 (torusMeasure d)) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun r : Cell p ↦ ∑ r' : Cell p,
      (MeasureTheory.Lp.multiplicationOperator (matEntry A r r')) ∘L
        (PiLp.proj 2 (fun _ : Cell p ↦ MeasureTheory.Lp ℂ 2 (torusMeasure d)) r'))
private lemma fiberMatrixOp_apply_ae {d : ℕ} {p : Fin d → ℕ}
    (A : C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ)) (f : L2Cell p) (r : Cell p) :
    ⇑(fiberMatrixOp A f r) =ᵐ[torusMeasure d] fun α ↦ ∑ r' : Cell p, A α r r' * f r' α := by
  classical
  have hsum : ∀ (t : Finset (Cell p)) (g : Cell p → MeasureTheory.Lp ℂ 2 (torusMeasure d)),
      ⇑(∑ i ∈ t, g i) =ᵐ[torusMeasure d] fun α ↦ ∑ i ∈ t, g i α := fun t g ↦ by
    induction t using Finset.induction_on with
    | empty =>
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 (torusMeasure d)] with α h
      rw [Finset.sum_empty, h, Pi.zero_apply, Finset.sum_empty]
    | insert a b ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (g a) (∑ x ∈ b, g x), ih] with α h1 h2
      rw [h1, Pi.add_apply, h2]
  have hmul : ∀ r' : Cell p,
      ⇑(MeasureTheory.Lp.multiplicationOperator (matEntry A r r') (f r')) =ᵐ[torusMeasure d]
        fun α ↦ A α r r' * f r' α := fun r' ↦ by
    filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (matEntry A r r') (f r'),
      ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (torusMeasure d)
        ⟨fun α ↦ A α r r', A.continuous.matrix_elem r r'⟩] with α h1 h2
    rw [h1, smul_eq_mul, h2]; rfl
  rw [show fiberMatrixOp A f r = ∑ r' : Cell p,
      MeasureTheory.Lp.multiplicationOperator (matEntry A r r') (f r') by simp [fiberMatrixOp]]
  filter_upwards [hsum Finset.univ _, MeasureTheory.ae_all_iff.mpr hmul] with α h1 h2
  rw [h1]; exact Finset.sum_congr rfl fun r' _ ↦ h2 r'
/-- **Bloch–Floquet unitary conjugation**: `blochTransform` conjugates `discreteSchrodinger` to
fiberwise multiplication by `blochTwistContinuousMap V p`. -/
theorem blochTransform_conj_discreteSchrodinger {d : ℕ} {V : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ}
    (hV : IsPeriodicWith V p) :
    (blochTransform p hV.1).conjStarAlgEquiv (discreteSchrodinger (periodicPotentialLp V hV)) =
      fiberMatrixOp (blochTwistContinuousMap V p) := by
  let e := latticeEquiv p hV.1
  let mF : (Fin d → ℤ) → MeasureTheory.Lp ℂ 2 (torusMeasure d) :=
    UnitAddTorus.mFourierLp (d := Fin d) 2
  have hsingle_bt : ∀ (k : Fin d → ℤ) (r' : Cell p),
      blochTransform p hV.1 (lp.single 2 (e.symm (k, r')) (1 : ℂ)) =
        PiLp.single 2 r' (mF (-k)) := fun k r' ↦ by
    have hs : cellSliceEquiv p hV.1 (lp.single 2 (e.symm (k, r')) (1 : ℂ)) =
        PiLp.single 2 r' (lp.single 2 (-k) (1 : ℂ)) := by
      ext r m
      change lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 (e.symm (k, r')) (1 : ℂ) (e.symm (-m, r)) = _
      by_cases hrr' : r = r'
      · subst hrr'; rw [PiLp.single_eq_same]
        by_cases hmk : m = -k
        · subst hmk; simp
        · rw [lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 _ _ fun h ↦
              hmk (neg_eq_iff_eq_neg.mp (congrArg Prod.fst (e.symm.injective h))),
            lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 _ _ hmk]
      · rw [PiLp.single_eq_of_ne (p := 2) hrr', lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ)
          2 _ _ fun h ↦ hrr' (congrArg Prod.snd (e.symm.injective h))]; rfl
    rw [blochTransform, LinearIsometryEquiv.trans_apply, hs,
      LinearIsometryEquiv.piLpCongrRight_single, HilbertBasis.repr_symm_single,
      UnitAddTorus.coe_mFourierBasis]
  have hadd : ∀ (k : Fin d → ℤ) (r : Cell p) (j : Fin d), e.symm (k, r) + coordUnit d j =
      e.symm (if (r j).val + 1 = p j then k + coordUnit d j else k, stepPlus r j) := fun k r j ↦ by
    ext i; by_cases hij : i = j
    · subst hij; simp only [e, Pi.add_apply, latticeEquiv_symm_apply, coordUnit_apply, ↓reduceIte,
        stepPlus, Function.update_self, Fin.val_mk]
      by_cases hw : (r i).val + 1 = p i
      · simp only [hw, ↓reduceIte, Pi.add_apply, coordUnit_apply, Nat.mod_self, Nat.cast_zero,
          add_zero]
        have h' : ((r i).val : ℤ) + 1 = (p i : ℤ) := by exact_mod_cast hw
        linear_combination h'
      · simp only [hw, ↓reduceIte, Nat.mod_eq_of_lt (by omega : (r i).val + 1 < p i), Nat.cast_add,
          Nat.cast_one]; ring
    · simp only [e, Pi.add_apply, latticeEquiv_symm_apply, coordUnit_apply, hij, ↓reduceIte,
        add_zero, stepPlus, Function.update_of_ne hij]; split_ifs <;> simp [hij]
  have hsub : ∀ (k : Fin d → ℤ) (r : Cell p) (j : Fin d), e.symm (k, r) - coordUnit d j =
      e.symm (if (r j).val = 0 then k - coordUnit d j else k, stepMinus r j) := fun k r j ↦ by
    ext i; by_cases hij : i = j
    · subst hij; simp only [e, Pi.sub_apply, latticeEquiv_symm_apply, coordUnit_apply, ↓reduceIte,
        stepMinus, Function.update_self, Fin.val_mk]; have hlt := (r i).isLt
      by_cases hz : (r i).val = 0
      · simp only [hz, ↓reduceIte, Pi.sub_apply, coordUnit_apply, zero_add,
          Nat.mod_eq_of_lt (by omega : p i - 1 < p i), Nat.cast_zero]
        have h' : ((p i - 1 : ℕ) : ℤ) = (p i : ℤ) - 1 := by omega
        linear_combination -h'
      · simp only [hz, ↓reduceIte, show (r i).val + p i - 1 = (r i).val - 1 + p i by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (r i).val - 1 < p i)]
        have h' : (((r i).val - 1 : ℕ) : ℤ) = ((r i).val : ℤ) - 1 := by omega
        linear_combination -h'
    · simp only [e, Pi.sub_apply, latticeEquiv_symm_apply, coordUnit_apply, hij, ↓reduceIte,
        sub_zero, stepMinus, Function.update_of_ne hij]; split_ifs <;> simp [hij]
  have hclm : ((blochTransform p hV.1).toLinearIsometry.toContinuousLinearMap ∘L
        discreteSchrodinger (periodicPotentialLp V hV)) =
      (fiberMatrixOp (blochTwistContinuousMap V p) ∘L
        (blochTransform p hV.1).toLinearIsometry.toContinuousLinearMap) := by
    refine lp.ext_continuousLinearMap (ENNReal.ofNat_ne_top (n := 2)) fun n ↦
      ContinuousLinearMap.ext_ring ?_
    obtain ⟨⟨k, r'⟩, rfl⟩ := e.symm.surjective n
    let a : Fin d → Fin d → ℤ := fun j ↦ if (r' j).val = 0 then k - coordUnit d j else k
    let b : Fin d → Fin d → ℤ := fun j ↦ if (r' j).val + 1 = p j then k + coordUnit d j else k
    change blochTransform p hV.1
        (discreteSchrodinger (periodicPotentialLp V hV) (lp.single 2 (e.symm (k, r')) (1 : ℂ))) =
      fiberMatrixOp (blochTwistContinuousMap V p)
        (blochTransform p hV.1 (lp.single 2 (e.symm (k, r')) (1 : ℂ)))
    have hHsingle : discreteSchrodinger (periodicPotentialLp V hV)
          (lp.single 2 (e.symm (k, r')) (1 : ℂ)) =
        (V (cellToInt r') : ℂ) • lp.single 2 (e.symm (k, r')) (1 : ℂ) +
        ∑ j : Fin d, (lp.single 2 (e.symm (a j, stepMinus r' j)) (1 : ℂ) +
          lp.single 2 (e.symm (b j, stepPlus r' j)) (1 : ℂ)) := by
      rw [discreteSchrodinger, FunLike.coe_add, Pi.add_apply, add_comm,
        discreteLaplacian, sum_apply]; congr 1
      · ext m; rw [diagonalPotential_apply, periodicPotentialLp_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        by_cases hm : m = e.symm (k, r')
        · subst hm; rw [show e.symm (k, r') = cellToInt r' + fun j ↦ (p j : ℤ) * k j by
            ext j; simp [e, add_comm], hV.add_period_mul]
        · rw [lp.single_apply_ne (E := fun _ : Fin d → ℤ ↦ ℂ) 2 _ _ hm, mul_zero, mul_zero]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [FunLike.coe_add, Pi.add_apply, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, latticeShift_single, latticeShift_symm_single,
          hsub, hadd, a, b]
    rw [hHsingle, map_add, map_smul, map_sum, hsingle_bt]; refine PiLp.ext fun r ↦ ?_
    simp only [PiLp.add_apply, PiLp.smul_apply]
    have hcoe : ∀ (t : Finset (Fin d)) (g : Fin d → L2Cell p), (∑ j ∈ t, g j) r = ∑ j ∈ t, g j r :=
      fun t g ↦ Finset.induction_on t rfl fun x s hx ih ↦ by
        rw [Finset.sum_insert hx, Finset.sum_insert hx, PiLp.add_apply, ih]
    have hmF : ∀ m : Fin d → ℤ,
        mF m = ContinuousMap.toLp 2 (torusMeasure d) ℂ (UnitAddTorus.mFourier m) := fun _ ↦ rfl
    rw [hcoe, show (∑ j : Fin d, blochTransform p hV.1
          (lp.single 2 (e.symm (a j, stepMinus r' j)) (1 : ℂ) +
           lp.single 2 (e.symm (b j, stepPlus r' j)) (1 : ℂ)) r) =
        ∑ j : Fin d, ((if r = stepMinus r' j then mF (-(a j)) else 0) +
          (if r = stepPlus r' j then mF (-(b j)) else 0)) from Finset.sum_congr rfl fun j _ ↦ by
      rw [map_add, hsingle_bt, hsingle_bt, PiLp.add_apply]; congr 1
      · by_cases h : r = stepMinus r' j <;> simp [h, mF]
      · by_cases h : r = stepPlus r' j <;> simp [h, mF],
      show (V (cellToInt r') : ℂ) • (PiLp.single 2 r' (mF (-k)) : L2Cell p) r +
        ∑ j : Fin d, ((if r = stepMinus r' j then mF (-(a j)) else 0) +
          (if r = stepPlus r' j then mF (-(b j)) else 0)) =
        ContinuousMap.toLp 2 (torusMeasure d) ℂ
          ((if r = r' then (V (cellToInt r') : ℂ) • UnitAddTorus.mFourier (-k) else 0) +
            ∑ j : Fin d, ((if r = stepMinus r' j then UnitAddTorus.mFourier (-(a j)) else 0) +
              (if r = stepPlus r' j then UnitAddTorus.mFourier (-(b j)) else 0))) by
      simp only [map_add, map_sum, apply_ite (ContinuousMap.toLp 2 (torusMeasure d) ℂ),
        map_zero, map_smul, hmF]; congr 1; by_cases hrr' : r = r' <;> simp [hrr']]
    let cM : C(UnitAddTorus (Fin d), ℂ) := ⟨fun α ↦ blochTwistContinuousMap V p α r r',
      (blochTwistContinuousMap V p).continuous.matrix_elem r r'⟩
    have hrhs_eq : fiberMatrixOp (blochTwistContinuousMap V p) (PiLp.single 2 r' (mF (-k))) r =
        ContinuousMap.toLp 2 (torusMeasure d) ℂ (cM * UnitAddTorus.mFourier (-k)) := by
      rw [show fiberMatrixOp (blochTwistContinuousMap V p) (PiLp.single 2 r' (mF (-k))) r =
          MeasureTheory.Lp.multiplicationOperator (ContinuousMap.toLp ⊤ (torusMeasure d) ℂ cM)
            (mF (-k)) by
        simp only [fiberMatrixOp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, sum_apply,
          PiLp.proj_apply]
        rw [Finset.sum_eq_single r' (fun x _ hx ↦ by
            rw [PiLp.single_eq_of_ne (p := 2) hx, map_zero]) (by simp), PiLp.single_eq_same]]
      apply MeasureTheory.Lp.ext
      filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae
          (ContinuousMap.toLp ⊤ (torusMeasure d) ℂ cM) (mF (-k)),
        ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) (torusMeasure d) cM,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torusMeasure d) (UnitAddTorus.mFourier (-k)),
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (torusMeasure d)
          (cM * UnitAddTorus.mFourier (-k))] with α h1 h2 h3 h4
      rw [h1, smul_eq_mul, h2, h4]; exact congrArg (cM α * ·) h3
    rw [hrhs_eq]
    refine congrArg (ContinuousMap.toLp 2 (torusMeasure d) ℂ) (ContinuousMap.ext fun α ↦ ?_)
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      mul_apply, cM, ContinuousMap.coe_mk, blochTwistContinuousMap, blochTwistMatrix,
      add_mul, Finset.sum_mul]; congr 1
    · by_cases hrr' : r = r' <;> simp [hrr', smul_apply, zero_apply]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      · by_cases hsp : stepPlus r j = r'
        · subst hsp; simp only [a, stepMinus_stepPlus, ↓reduceIte, ← wrapPlus_iff_stepPlus_zero]
          by_cases hw : (r j).val + 1 = p j
          · simp only [hw, ↓reduceIte]; rw [show -(k - coordUnit d j) = coordUnit d j + -k by abel,
              UnitAddTorus.mFourier_add, coordUnit, UnitAddTorus.mFourier_single]
          · simp [hw]
        · simp [hsp, show r ≠ stepMinus r' j from fun h ↦ hsp ((stepPlus_eq_iff r r' j).mpr h)]
      · by_cases hsm : stepMinus r j = r'
        · subst hsm; simp only [b, stepPlus_stepMinus, ↓reduceIte, wrapPlus_iff_stepPlus_zero]
          by_cases hz : (r j).val = 0
          · simp only [hz, ↓reduceIte]; rw [show -(k + coordUnit d j) = -coordUnit d j + -k by abel,
              UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_neg, coordUnit,
              UnitAddTorus.mFourier_single]
            congr 1; simpa [Complex.star_def] using (AddCircle.fourier_neg (n := (1 : ℤ)) (x :=
                α j)).symm
          · simp [hz]
        · simp [hsm, show r ≠ stepPlus r' j from fun h ↦
            hsm (((stepPlus_eq_iff r' r j).mp h.symm).symm)]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply] using
    congrArg (fun T ↦ T ((blochTransform p hV.1).symm f)) hclm

/-- **Bloch–Floquet Spectral Theorem**: for every $p$-periodic real potential $V$ on
$\mathbb{Z}^d$, $\sigma_{\mathbb{R}}(H_V) = \bigcup_{\theta \in [0, 1)^d}
\sigma_{\mathbb{R}}(H_V(\theta))$. -/
theorem spectrum_real_discreteSchrodinger_eq_iUnion_blochFloquet {d : ℕ}
    {V : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ} (hV : IsPeriodicWith V p) :
    spectrum ℝ (discreteSchrodinger (periodicPotentialLp V hV)) =
      ⋃ θ ∈ unitCubeIco d, spectrum ℝ (blochFloquetMatrix V p θ) := by
  classical
  have hspec_conj : spectrum ℝ (discreteSchrodinger (periodicPotentialLp V hV)) =
      spectrum ℝ (fiberMatrixOp (blochTwistContinuousMap V p)) := by
    rw [← blochTransform_conj_discreteSchrodinger hV]
    exact (AlgEquiv.spectrum_eq
      ((blochTransform p hV.1).conjStarAlgEquiv.toAlgEquiv.restrictScalars ℝ) _).symm
  have hsub_id : ∀ (A : C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ)) (c : ℂ),
      fiberMatrixOp A - c • ContinuousLinearMap.id ℂ _ =
        fiberMatrixOp ⟨fun α ↦ A α - c • 1, A.continuous.sub continuous_const⟩ := fun A c ↦ by
    refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun r ↦ MeasureTheory.Lp.ext ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, PiLp.sub_apply, PiLp.smul_apply]
    filter_upwards [MeasureTheory.Lp.coeFn_sub (fiberMatrixOp A f r) (c • f r),
      MeasureTheory.Lp.coeFn_smul c (f r), fiberMatrixOp_apply_ae A f r,
      fiberMatrixOp_apply_ae ⟨fun α ↦ A α - c • 1, A.continuous.sub continuous_const⟩ f r]
      with α hsub hsmul hA hAc
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hA, hAc]
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hspec_conj]; refine Set.Subset.antisymm ?_ ?_
  · intro lam hlam; by_contra hnot
    let A : C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ) :=
      ⟨fun α ↦ blochTwistMatrix V p α - (lam : ℂ) • 1,
        (continuous_blochTwistMatrix V p).sub continuous_const⟩
    have hdet : ∀ α, (A α).det ≠ 0 := fun α h0 ↦ hnot <| by
      let θ : Fin d → ℝ := fun j ↦ ((AddCircle.equivIco (1 : ℝ) 0 (α j) : ℝ)) / (p j : ℝ)
      refine Set.mem_iUnion₂.mpr ⟨θ, fun j _ ↦ ?_, ?_⟩
      · have hm : (AddCircle.equivIco (1 : ℝ) 0 (α j) : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
          simpa using (AddCircle.equivIco (1 : ℝ) 0 (α j)).property
        have hpj : (1 : ℝ) ≤ (p j : ℝ) := by exact_mod_cast hV.1 j
        exact ⟨div_nonneg hm.1 (by positivity),
          (div_lt_one (by positivity)).mpr (hm.2.trans_le hpj)⟩
      · have hαeq : blochFloquetMatrix V p θ = blochTwistMatrix V p α := by
          simp only [blochFloquetMatrix]; congr 1; ext j
          have hpj : (p j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hV.1 j).ne'
          rw [show (p j : ℝ) * θ j = (AddCircle.equivIco (1 : ℝ) 0 (α j) : ℝ) by
            dsimp only [θ]; field_simp [hpj], AddCircle.coe_equivIco]
        rw [hαeq, ← spectrum.algebraMap_mem_iff ℂ, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
          Matrix.isUnit_iff_isUnit_det]
        change ¬ IsUnit ((lam : ℂ) • (1 : Matrix (Cell p) (Cell p) ℂ) - blochTwistMatrix V p α).det
        rw [← neg_sub, Matrix.det_neg, show blochTwistMatrix V p α - (lam : ℂ) • 1 = A α from rfl,
          h0, mul_zero]; exact not_isUnit_zero
    let B : C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ) := ⟨fun α ↦ (A α)⁻¹, by
      rw [show (fun α ↦ (A α)⁻¹) = fun α ↦ ((A α).det)⁻¹ • (A α).adjugate by
        ext α r r'; rw [Matrix.inv_def, Ring.inverse_eq_inv]]
      exact (A.continuous.matrix_det.inv₀ hdet).smul A.continuous.matrix_adjugate⟩
    have hmul : ∀ (X Y : C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ)),
        (∀ α, X α * Y α = 1) → fiberMatrixOp X ∘L fiberMatrixOp Y = ContinuousLinearMap.id ℂ _ := by
      intro X Y hXY; refine ContinuousLinearMap.ext fun f ↦ PiLp.ext fun r ↦ MeasureTheory.Lp.ext ?_
      filter_upwards [fiberMatrixOp_apply_ae X (fiberMatrixOp Y f) r,
        MeasureTheory.ae_all_iff.mpr fun r' ↦ fiberMatrixOp_apply_ae Y f r'] with α h1 h2
      rw [ContinuousLinearMap.comp_apply, h1]; simp_rw [h2]
      calc ∑ r' : Cell p, X α r r' * ∑ r'' : Cell p, Y α r' r'' * f r'' α
          = ∑ r'' : Cell p, (∑ r' : Cell p, X α r r' * Y α r' r'') * f r'' α := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
        _ = ∑ r'' : Cell p, (1 : Matrix (Cell p) (Cell p) ℂ) r r'' * f r'' α :=
            Finset.sum_congr rfl fun r'' _ ↦ by rw [← Matrix.mul_apply, hXY α]
        _ = f r α := by simp [Matrix.one_apply]
    rw [← spectrum.algebraMap_mem_iff ℂ, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam
    apply hlam
    have hneg : algebraMap ℝ ℂ lam • (1 : _ →L[ℂ] _) - fiberMatrixOp (blochTwistContinuousMap V p) =
        -(fiberMatrixOp A) := by
      change (lam : ℂ) • ContinuousLinearMap.id ℂ _ - _ = _; rw [← neg_sub, hsub_id]; rfl
    rw [hneg, IsUnit.neg_iff]
    exact isUnit_iff_exists.mpr ⟨fiberMatrixOp B,
      hmul A B fun α ↦ Matrix.mul_nonsing_inv (A α) (isUnit_iff_ne_zero.mpr (hdet α)),
      hmul B A fun α ↦ Matrix.nonsing_inv_mul (A α) (isUnit_iff_ne_zero.mpr (hdet α))⟩
  · simp only [Set.iUnion_subset_iff]; intro θ _ lam hlam
    let α₀ : UnitAddTorus (Fin d) := fun j ↦ (((p j : ℝ) * θ j : ℝ) : UnitAddCircle)
    have hH := isHermitian_blochTwistMatrix V p α₀
    rw [blochFloquetMatrix, hH.spectrum_real_eq_range_eigenvalues] at hlam; obtain ⟨r₀, hr₀⟩ := hlam
    let v : Cell p → ℂ := ⇑(hH.eigenvectorBasis r₀)
    have hv_norm : ∑ r : Cell p, ‖v r‖ ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis r₀)
      rw [hH.eigenvectorBasis.orthonormal.1 r₀, one_pow] at h1; simpa [v] using h1.symm
    let A : C(UnitAddTorus (Fin d), Matrix (Cell p) (Cell p) ℂ) :=
      ⟨fun α ↦ blochTwistMatrix V p α - (lam : ℂ) • 1,
        (continuous_blochTwistMatrix V p).sub continuous_const⟩
    have hv_eig : A α₀ *ᵥ v = 0 := by
      rw [show A α₀ = blochTwistMatrix V p α₀ - (lam : ℂ) • 1 from rfl, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec,
        show blochTwistMatrix V p α₀ *ᵥ v = (lam : ℂ) • v by
          simpa [v, hr₀, Complex.real_smul] using hH.mulVec_eigenvectorBasis r₀, sub_self]
    by_contra hnot
    rw [← spectrum.algebraMap_mem_iff ℂ, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
      not_not] at hnot; obtain ⟨U, hU⟩ := hnot
    have hneg : (↑U : _ →L[ℂ] _) = -(fiberMatrixOp A) := by
      rw [hU]; change (lam : ℂ) • ContinuousLinearMap.id ℂ _ - _ = _; rw [← neg_sub, hsub_id]; rfl
    let R : L2Cell p →L[ℂ] L2Cell p := -(↑(U⁻¹) : _ →L[ℂ] _)
    have hRA : R ∘L fiberMatrixOp A = ContinuousLinearMap.id ℂ _ := by
      change (-(↑(U⁻¹) : _ →L[ℂ] _)) * fiberMatrixOp A = 1
      rw [neg_mul, ← mul_neg, ← hneg, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    let N : ℝ := (Fintype.card (Cell p) : ℝ).sqrt
    let ε : ℝ := 1 / (2 * (‖R‖ + 1) * (N + 1))
    have hε_pos : 0 < ε := by positivity
    let s : Set (UnitAddTorus (Fin d)) := {α | ∀ r : Cell p, ‖(A α *ᵥ v) r‖ < ε}
    have hs_open : IsOpen s := by
      simpa [s, Set.ofPred_forall] using isOpen_iInter_of_finite fun r : Cell p ↦
        isOpen_lt (((continuous_apply r).comp (A.continuous.matrix_mulVec continuous_const)).norm)
          continuous_const
    have hfin := MeasureTheory.measure_ne_top (torusMeasure d) s
    let μs : ℝ := (torusMeasure d).real s
    have hμs_pos : 0 < μs := by
      have hvol : torusMeasure d = MeasureTheory.volume :=
        (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)).symm
      exact ENNReal.toReal_pos (by rw [hvol]; exact hs_open.measure_ne_zero _ ⟨α₀, fun r ↦ by
        simpa [show (A α₀ *ᵥ v) r = 0 from congrFun hv_eig r] using hε_pos⟩) hfin
    let f : L2Cell p := WithLp.toLp 2 fun r : Cell p ↦
      MeasureTheory.indicatorConstLp 2 hs_open.measurableSet hfin (v r)
    have hf_norm : ‖f‖ = μs.sqrt := by
      rw [← Real.sqrt_sq (norm_nonneg f)]; congr 1; rw [PiLp.norm_sq_eq_of_L2]
      have hterm : ∀ r : Cell p, ‖f r‖ ^ 2 = ‖v r‖ ^ 2 * μs := fun r ↦ by
        change ‖MeasureTheory.indicatorConstLp 2 hs_open.measurableSet hfin (v r)‖ ^ 2 = _
        rw [MeasureTheory.norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, mul_pow,
          show (1 : ℝ) / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          Real.sq_sqrt MeasureTheory.measureReal_nonneg]
      simp_rw [hterm, ← Finset.sum_mul, hv_norm, one_mul]
    have hAf_le : ‖fiberMatrixOp A f‖ ≤ N * ε * μs.sqrt := by
      have hcomp : ∀ r : Cell p, ‖fiberMatrixOp A f r‖ ^ 2 ≤ ε ^ 2 * μs := fun r ↦ by
        have hae : ∀ᵐ α ∂(torusMeasure d), ‖fiberMatrixOp A f r α‖ ≤
            ‖MeasureTheory.indicatorConstLp 2 hs_open.measurableSet hfin (ε : ℂ) α‖ := by
          filter_upwards [fiberMatrixOp_apply_ae A f r,
            MeasureTheory.ae_all_iff.mpr fun r' : Cell p ↦
              MeasureTheory.indicatorConstLp_coeFn (p := 2) (μ := torusMeasure d)
                (hs := hs_open.measurableSet) (hμs := hfin) (c := v r'),
            MeasureTheory.indicatorConstLp_coeFn (p := 2) (μ := torusMeasure d)
              (hs := hs_open.measurableSet) (hμs := hfin) (c := (ε : ℂ))] with α hA hv hεind
          rw [hA, Finset.sum_congr rfl fun r' _ ↦ congrArg (A α r r' * ·) (hv r'), hεind]
          by_cases hα : α ∈ s
          · rw [Set.indicator_of_mem hα, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hε_pos.le, show ∑ r' : Cell p,
                A α r r' * s.indicator (fun _ ↦ v r') α = (A α *ᵥ v) r by
                simp [Set.indicator_of_mem hα, Matrix.mulVec, dotProduct]]; exact (hα r).le
          · rw [Set.indicator_of_notMem hα, norm_zero, Finset.sum_eq_zero fun r' _ ↦ by
              rw [Set.indicator_of_notMem hα, mul_zero], norm_zero]
        have hle : ‖fiberMatrixOp A f r‖ ≤ ε * μs.sqrt :=
          (MeasureTheory.Lp.norm_le_norm_of_ae_le hae).trans_eq <| by
            dsimp only [μs]
            rw [MeasureTheory.norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε_pos.le, Real.sqrt_eq_rpow]
            norm_num
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq
          (by rw [mul_pow, Real.sq_sqrt MeasureTheory.measureReal_nonneg])
      refine le_of_sq_le_sq ?_ (by positivity); rw [PiLp.norm_sq_eq_of_L2]
      exact (Finset.sum_le_sum fun r _ ↦ hcomp r).trans_eq <| by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, N, μs,
          Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt MeasureTheory.measureReal_nonneg]; ring
    have h1 : μs.sqrt ≤ ‖R‖ * (N * ε * μs.sqrt) := by
      have hRf : R (fiberMatrixOp A f) = f := by simpa using congrArg (fun T ↦ T f) hRA
      calc μs.sqrt = ‖R (fiberMatrixOp A f)‖ := by rw [hRf, hf_norm]
        _ ≤ ‖R‖ * ‖fiberMatrixOp A f‖ := R.le_opNorm _
        _ ≤ ‖R‖ * (N * ε * μs.sqrt) := mul_le_mul_of_nonneg_left hAf_le (norm_nonneg R)
    have hsqrt_pos : 0 < μs.sqrt := Real.sqrt_pos.mpr hμs_pos
    have hle1 : 1 ≤ ‖R‖ * (N * ε) := by nlinarith
    have hlt1 : ‖R‖ * (N * ε) < 1 := by
      have hden : 0 < 2 * (‖R‖ + 1) * (N + 1) := by positivity
      rw [show ‖R‖ * (N * ε) = (‖R‖ * N) / (2 * (‖R‖ + 1) * (N + 1)) by dsimp only [ε]; ring,
        div_lt_one hden]; nlinarith [norm_nonneg R, Real.sqrt_nonneg (Fintype.card (Cell p) : ℝ)]
    linarith

/-- **Spectral Band Decomposition**: the real spectrum of a periodic discrete Schrödinger operator
is the finite union of closed spectral bands $[\mathrm{bandMin}_i, \mathrm{bandMax}_i]$. -/
theorem spectrum_real_discreteSchrodinger_eq_iUnion_bands {d : ℕ}
    {V : (Fin d → ℤ) → ℝ} {p : Fin d → ℕ} (hV : IsPeriodicWith V p) :
    spectrum ℝ (discreteSchrodinger (periodicPotentialLp V hV)) =
      ⋃ i : Fin (Fintype.card (Cell p)), Set.Icc (bandMin V p i) (bandMax V p i) := by
  rw [spectrum_real_discreteSchrodinger_eq_iUnion_blochFloquet hV]
  ext lam; simp only [Set.mem_iUnion, exists_prop,
    spectrum_real_blochFloquetMatrix_eq_range_blochFloquetEigenvalue, Set.mem_range,
    ← image_blochFloquetEigenvalue_unitCubeIco_eq_Icc, Set.mem_image]
  exact ⟨fun ⟨θ, hθ, i, h⟩ ↦ ⟨i, θ, hθ, h⟩, fun ⟨i, θ, hθ, h⟩ ↦ ⟨θ, hθ, i, h⟩⟩

/-! ### 5. Concrete $d = 1$ and $d = 2$ Spectral Witnesses -/
private lemma mem_spectrum_real_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (lam : ℝ) :
    lam ∈ spectrum ℝ (Matrix.diagonal fun r : ι ↦ (d r : ℂ)) ↔ ∃ r : ι, d r = lam := by
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det,
    show algebraMap ℝ ℂ lam • (1 : Matrix ι ι ℂ) - Matrix.diagonal (fun r ↦ (d r : ℂ)) =
      Matrix.diagonal fun r ↦ ((lam - d r : ℝ) : ℂ) by ext r r'; by_cases h : r = r' <;> simp [h],
    Matrix.det_diagonal, isUnit_iff_ne_zero, not_not, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Complex.ofReal_eq_zero, sub_eq_zero, eq_comm]

/-- The free 1D discrete Laplacian on $\ell^2(\mathbb{Z}^1; \mathbb{C})$ has real spectrum
$[-2, 2]$. -/
theorem spectrum_real_discreteSchrodinger_finOne_zero :
    spectrum ℝ (discreteSchrodinger (0 : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤)) = Set.Icc (-2) 2 := by
  have hper : IsPeriodicWith (fun _ : Fin 1 → ℤ ↦ (0 : ℝ)) (fun _ ↦ 1) :=
    ⟨fun _ ↦ Nat.zero_lt_one, fun _ _ ↦ rfl⟩
  rw [show (0 : lp (fun _ : Fin 1 → ℤ ↦ ℝ) ⊤) = periodicPotentialLp _ hper by ext _; rfl,
    spectrum_real_discreteSchrodinger_eq_iUnion_blochFloquet hper]
  have hmat : ∀ θ : Fin 1 → ℝ, blochFloquetMatrix (fun _ : Fin 1 → ℤ ↦ (0 : ℝ)) (fun _ ↦ 1) θ =
      Matrix.diagonal (fun _ : Cell (fun _ : Fin 1 ↦ 1) ↦
        ((2 * Real.cos (2 * Real.pi * θ 0) : ℝ) : ℂ)) := fun θ ↦ by
    ext r r'; obtain rfl : r = r' := Subsingleton.elim r r'
    rw [blochFloquetMatrix_apply]
    simp only [Matrix.diagonal_apply_eq, Fin.sum_univ_one, ↓reduceIte, Complex.ofReal_zero,
      zero_add, Subsingleton.elim (stepPlus r 0) r, Subsingleton.elim (stepMinus r 0) r,
      Nat.cast_one, mul_one, Nat.lt_one_iff.mp (r 0).isLt]
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos,
      show (2 : ℂ) * Real.pi * Complex.I * (θ 0 : ℂ) = ((2 * Real.pi * θ 0 : ℝ) : ℂ) * Complex.I
        by push_cast; ring,
      show -(2 : ℂ) * Real.pi * Complex.I * (θ 0 : ℂ) = -(((2 * Real.pi * θ 0 : ℝ) : ℂ)) * Complex.I
        by push_cast; ring]; ring
  ext lam; simp only [Set.mem_iUnion, exists_prop, Set.mem_Icc]
  have hspec_θ : ∀ θ : Fin 1 → ℝ,
      lam ∈ spectrum ℝ (blochFloquetMatrix (fun _ : Fin 1 → ℤ ↦ (0 : ℝ)) (fun _ ↦ 1) θ) ↔
        2 * Real.cos (2 * Real.pi * θ 0) = lam := fun θ ↦ by
    rw [hmat θ, mem_spectrum_real_diagonal_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun _ ↦ ⟨0, Nat.zero_lt_one⟩, h⟩⟩
  simp_rw [hspec_θ]; constructor
  · rintro ⟨θ, _, rfl⟩; exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * θ 0)],
      by linarith [Real.cos_le_one (2 * Real.pi * θ 0)]⟩
  · rintro ⟨hl, hu⟩; let t : ℝ := Real.arccos (lam / 2) / (2 * Real.pi)
    refine ⟨fun _ ↦ t, fun _ _ ↦ ⟨div_nonneg (Real.arccos_nonneg _) (by positivity),
      (div_lt_one (by positivity)).mpr (by linarith [Real.arccos_le_pi (lam / 2), Real.pi_pos])⟩,
      ?_⟩
    have ht : 2 * Real.pi * t = Real.arccos (lam / 2) := by
      dsimp only [t]; field_simp [Real.pi_pos.ne']
    rw [ht, Real.cos_arccos (by linarith) (by linarith)]; ring

/-- Corollary via the $d = 1$ bridge: `JacobiOperator.discreteSchrodinger 0` has real spectrum
$[-2, 2]$. -/
theorem spectrum_real_jacobi_discreteSchrodinger_zero :
    spectrum ℝ (JacobiOperator.discreteSchrodinger (0 : lp (fun _ : ℤ ↦ ℝ) ⊤)) =
      Set.Icc (-2) 2 := by
  rw [show (0 : lp (fun _ : ℤ ↦ ℝ) ⊤) = reindexPotentialFinOne 0 by ext _; rfl,
    ← spectrum_real_discreteSchrodinger_finOne_eq_jacobi 0]
  exact spectrum_real_discreteSchrodinger_finOne_zero
/-- The 2D checkerboard potential $V(n_0, n_1) = (-1)^{n_0 + n_1}$ of period $(2, 2)$. -/
def checkerboardPotential (n : Fin 2 → ℤ) : ℝ := if Even (n 0 + n 1) then 1 else -1
/-- The checkerboard potential is $(2, 2)$-periodic on $\mathbb{Z}^2$. -/
theorem isPeriodicWith_checkerboardPotential : IsPeriodicWith checkerboardPotential ![2, 2] := by
  refine ⟨fun j ↦ by fin_cases j <;> decide, fun n j ↦ ?_⟩; fin_cases j
  · simp [checkerboardPotential, show Even (n 0 + 2 + n 1) ↔ Even (n 0 + n 1) by
      rw [show n 0 + 2 + n 1 = n 0 + n 1 + 2 by ring]; exact Int.even_add.trans (by simp)]
  · simp [checkerboardPotential, show Even (n 0 + (n 1 + 2)) ↔ Even (n 0 + n 1) by
      rw [show n 0 + (n 1 + 2) = n 0 + n 1 + 2 by ring]; exact Int.even_add.trans (by simp)]
/-- The 2D checkerboard potential is nonconstant ($V(0, 0) = 1 \ne -1 = V(1, 0)$). -/
theorem checkerboardPotential_nonconst :
    checkerboardPotential ![0, 0] ≠ checkerboardPotential ![1, 0] := by
  norm_num [checkerboardPotential]

/-- The 2D checkerboard operator has a spectral gap at $0$: $0$ does not lie in its spectrum,
while $\pm 1$ do. -/
theorem zero_notMem_spectrum_checkerboard_and_pm_one_mem :
    (0 : ℝ) ∉ spectrum ℝ (discreteSchrodinger (periodicPotentialLp checkerboardPotential
      isPeriodicWith_checkerboardPotential)) ∧
    (1 : ℝ) ∈ spectrum ℝ (discreteSchrodinger (periodicPotentialLp checkerboardPotential
      isPeriodicWith_checkerboardPotential)) ∧
    (-1 : ℝ) ∈ spectrum ℝ (discreteSchrodinger (periodicPotentialLp checkerboardPotential
      isPeriodicWith_checkerboardPotential)) := by
  let p : Fin 2 → ℕ := ![2, 2]
  rw [spectrum_real_discreteSchrodinger_eq_iUnion_blochFloquet isPeriodicWith_checkerboardPotential]
  have hp2 : ∀ j : Fin 2, p j = 2 := fun j ↦ by fin_cases j <;> rfl
  have hstep_eq : ∀ (r : Cell p) (j : Fin 2), stepPlus r j = stepMinus r j := fun r j ↦ by
    ext k; by_cases hkj : k = j
    · subst hkj; simp only [stepPlus, stepMinus, Function.update_self, Fin.val_mk, hp2]
      have := (r k).isLt; omega
    · simp [stepPlus, stepMinus, Function.update_of_ne hkj]
  have hdiag : blochFloquetMatrix checkerboardPotential p (fun _ ↦ 1 / 4) =
      Matrix.diagonal (fun r : Cell p ↦ (checkerboardPotential (cellToInt r) : ℂ)) := by
    ext r r'; rw [blochFloquetMatrix_apply, Matrix.diagonal_apply]
    have h0 : ∀ j : Fin 2,
        ((if stepPlus r j = r' then (if (r j).val + 1 = p j then
            Complex.exp (2 * Real.pi * Complex.I * (p j : ℂ) * ((1 / 4 : ℝ) : ℂ)) else 1) else 0) +
         (if stepMinus r j = r' then (if (r j).val = 0 then
            Complex.exp (-2 * Real.pi * Complex.I * (p j : ℂ) * ((1 / 4 : ℝ) : ℂ)) else 1)
          else 0)) = 0 := fun j ↦ by
      have hexp_p : Complex.exp (2 * Real.pi * Complex.I * (p j : ℂ) * ((1 / 4 : ℝ) : ℂ)) = -1 := by
        rw [hp2 j]; push_cast
        rw [show (2 : ℂ) * Real.pi * Complex.I * 2 * (1 / 4) = Real.pi * Complex.I by ring,
          Complex.exp_pi_mul_I]
      have hexp_m :
          Complex.exp (-2 * Real.pi * Complex.I * (p j : ℂ) * ((1 / 4 : ℝ) : ℂ)) = -1 := by
        rw [hp2 j]; push_cast
        rw [show -(2 : ℂ) * Real.pi * Complex.I * 2 * (1 / 4) = -(Real.pi * Complex.I) by ring,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hstep_eq r j, hexp_p, hexp_m]
      by_cases hsm : stepMinus r j = r'
      · simp only [hsm, ↓reduceIte]; have hlt : (r j).val < 2 := hp2 j ▸ (r j).isLt
        rcases (by omega : (r j).val = 0 ∨ (r j).val = 1) with hz | ho <;> simp [*, hp2 j]
      · simp [hsm]
    rw [Fin.sum_univ_two, h0 0, h0 1, add_zero, add_zero]
  have hmem_diag : ∀ r : Cell p, checkerboardPotential (cellToInt r) ∈
      ⋃ θ ∈ unitCubeIco 2, spectrum ℝ (blochFloquetMatrix checkerboardPotential p θ) := fun r ↦
    Set.mem_iUnion₂.mpr ⟨fun _ ↦ 1 / 4, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, by
      rw [hdiag, mem_spectrum_real_diagonal_iff]; exact ⟨r, rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]; intro θ _ h0
    have hH := isHermitian_blochFloquetMatrix checkerboardPotential p θ
    rw [hH.spectrum_real_eq_range_eigenvalues] at h0; obtain ⟨r₀, hr₀⟩ := h0
    let v : Cell p → ℂ := ⇑(hH.eigenvectorBasis r₀)
    have hv_ne : v ≠ 0 := fun h ↦
      hH.eigenvectorBasis.orthonormal.ne_zero r₀ (PiLp.ext fun r ↦ congrFun h r)
    have hv0 : blochFloquetMatrix checkerboardPotential p θ *ᵥ v = 0 := by
      simpa [v, hr₀] using hH.mulVec_eigenvectorBasis r₀
    let D : Matrix (Cell p) (Cell p) ℂ :=
      Matrix.diagonal fun r ↦ (checkerboardPotential (cellToInt r) : ℂ)
    let T : Matrix (Cell p) (Cell p) ℂ := blochFloquetMatrix checkerboardPotential p θ - D
    have hD2 : D * D = 1 := by
      ext r r'; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · subst h; simp only [checkerboardPotential]; split_ifs <;> norm_num
      · rfl
    have hT_herm : T.IsHermitian := hH.sub <| by
      ext r r'; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : r = r' <;> simp [h, Ne.symm]
    have hDT : D * T = -(T * D) := by
      ext r r'
      simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, T, Matrix.sub_apply,
        blochFloquetMatrix_apply, Matrix.diagonal_apply, add_sub_cancel_left, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← hstep_eq r j]
      by_cases hsp : stepPlus r j = r'
      · subst hsp
        have hsum_mod : ((stepPlus r j 0).val + (stepPlus r j 1).val) % 2 ≠
            ((r 0).val + (r 1).val) % 2 := by
          have := (r 0).isLt; have := (r 1).isLt; fin_cases j
          · change (((r 0).val + 1) % 2 + (r 1).val) % 2 ≠ _; omega
          · change ((r 0).val + ((r 1).val + 1) % 2) % 2 ≠ _; omega
        have hfl : checkerboardPotential (cellToInt (stepPlus r j)) =
            -checkerboardPotential (cellToInt r) := by
          have he : ∀ x : Cell p,
              Even (cellToInt x 0 + cellToInt x 1) ↔ ((x 0).val + (x 1).val) % 2 = 0 := fun x ↦ by
            rw [cellToInt_apply, cellToInt_apply, ← Nat.cast_add, Int.even_natCast, Nat.even_iff]
          simp only [checkerboardPotential, he]
          by_cases h1 : ((r 0).val + (r 1).val) % 2 = 0
          · simp [h1, show ((stepPlus r j 0).val + (stepPlus r j 1).val) % 2 ≠ 0 by omega]
          · simp [h1, show ((stepPlus r j 0).val + (stepPlus r j 1).val) % 2 = 0 by omega]
        simp only [↓reduceIte, hfl, Complex.ofReal_neg]; ring
      · simp [hsp]
    have hH2 : blochFloquetMatrix checkerboardPotential p θ *
        blochFloquetMatrix checkerboardPotential p θ = 1 + Tᴴ * T := by
      rw [show blochFloquetMatrix checkerboardPotential p θ = D + T from (add_sub_cancel D _).symm,
        mul_add, add_mul, add_mul, hD2, hDT, hT_herm.eq]; abel
    have hre := congrArg Complex.re <| show (star v ⬝ᵥ v) + (star (T *ᵥ v) ⬝ᵥ (T *ᵥ v)) = 0 by
      have h1 : star v ⬝ᵥ ((1 + Tᴴ * T) *ᵥ v) = 0 := by
        rw [← hH2, ← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero, dotProduct_zero]
      simpa [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose] using h1
    simp only [Complex.add_re, Complex.zero_re, dotProduct, Pi.star_apply, Complex.star_def,
      Complex.re_sum, show ∀ z : ℂ, (starRingEnd ℂ z * z).re = ‖z‖ ^ 2 from fun z ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]] at hre
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hv_ne
    have hv_pos : 0 < ∑ x : Cell p, ‖v x‖ ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hr))
        (Finset.single_le_sum (f := fun x : Cell p ↦ ‖v x‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ r))
    linarith [Finset.sum_nonneg (s := Finset.univ) fun r _ ↦ sq_nonneg ‖(T *ᵥ v) r‖]
  · simpa [checkerboardPotential, cellToInt] using hmem_diag fun j ↦ ⟨0, by fin_cases j <;> decide⟩
  · simpa [checkerboardPotential, cellToInt] using hmem_diag fun j ↦
      if j = 0 then ⟨1, by fin_cases j <;> decide⟩ else ⟨0, by fin_cases j <;> decide⟩
end PeriodicSchrodinger

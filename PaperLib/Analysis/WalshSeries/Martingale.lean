module

public import PaperLib.Analysis.WalshSeries.Kernels
public import Mathlib.Probability.Martingale.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Dyadic Martingales, Hardy Quasinorms, Stopping Times, and Conjugate Transforms on the Cantor Group

Dyadic martingale and Hardy-space infrastructure on $G = (\mathbb{Z}/2\mathbb{Z})^{\mathbb{N}}$:
1. **Dyadic filtration $\mathcal{F}_n$ and conditional expectation $E_n$**:
   `MeasureTheory.dyadicMeasurableSpace`, `MeasureTheory.dyadicFiltration`, cylinder constancy, and
   `MeasureTheory.dyadicCondExp` ($E_n f = S_{2^n} f$) with averaging, tower law, and `condExp`.
2. **Dyadic martingales, stopping times, maximal functions, and $H_p(G)$ / weak-$L^p$ quasinorms**:
   `MeasureTheory.DyadicMartingale`, `MeasureTheory.IsDyadicStoppingTime`, `stoppedAt`, maximal
   functions, `hardyENNorm` / `MemHardy` / `hardyNorm`, and `weakLpENNorm` / `weakLpNorm`.
3. **Martingale Walsh–Fourier series, commutation, and Abel identity**:
   `DyadicMartingale.fourierCoeff`, `DyadicMartingale.partialSum`, `DyadicMartingale.fejerMean`,
   commutation $E_N(\sigma_m F) = \sigma_m(F_N)$, and `walshPartialSum_two_pow_walshFejerMean`.
4. **Martingale differences, predictability, Doob $(2, 2)$, quadratic variation, and conjugate
   transforms**: `DyadicMartingale.diff`, predictability, $L^2$ orthogonality, Doob's weak-$(2, 2)$
   bound, `quadVarN` / `quadVar`, and `DyadicMartingale.conjTransform`.

## Main declarations

* `MeasureTheory.dyadicMeasurableSpace`, `MeasureTheory.dyadicFiltration`,
  `MeasureTheory.dyadicCondExp`, `MeasureTheory.ae_eq_condexp_dyadicFiltration`.
* `MeasureTheory.DyadicMartingale`, `MeasureTheory.IsDyadicStoppingTime`,
  `MeasureTheory.DyadicMartingale.stoppedAt`, `MeasureTheory.DyadicMartingale.maximalFun`,
  `MeasureTheory.dyadicMaximalFun`, `MeasureTheory.DyadicMartingale.hardyENNorm`,
  `MeasureTheory.DyadicMartingale.MemHardy`, `MeasureTheory.DyadicMartingale.hardyNorm`,
  `MeasureTheory.weakLpENNorm`, `MeasureTheory.weakLpNorm`.
* `MeasureTheory.DyadicMartingale.fourierCoeff`, `MeasureTheory.DyadicMartingale.partialSum`,
  `MeasureTheory.DyadicMartingale.fejerMean`,
  `MeasureTheory.DyadicMartingale.dyadicCondExp_fejerMean`,
  `MeasureTheory.walshPartialSum_two_pow_walshFejerMean`.
* `MeasureTheory.DyadicMartingale.diff`,
  `MeasureTheory.DyadicMartingale.mul_cantorMeasure_lt_maximalFunN_le_integral_sq`,
  `MeasureTheory.DyadicMartingale.quadVarN`, `MeasureTheory.DyadicMartingale.quadVar`,
  `MeasureTheory.DyadicMartingale.conjTransform`,
  `MeasureTheory.DyadicMartingale.conjTransform_regular_fejerMean`.

## References

* George Tephnadze, *Strong convergence theorems of Walsh-Fej\'er means*, arXiv:1410.7636 (2014)
  (source licensed under CC-PDDC).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Dyadic Filtration $\mathcal{F}_n$ and Conditional Expectation $E_n$ -/

/-- The $n$-th dyadic $\sigma$-algebra $\mathcal{F}_n$ on `CantorGroup`. -/
@[instance_reducible] def dyadicMeasurableSpace (n : ℕ) : MeasurableSpace CantorGroup :=
  MeasurableSpace.comap (fun (x : CantorGroup) (j : Fin n) ↦ x j)
    (⊤ : MeasurableSpace (Fin n → ZMod 2))
/-- Definitional formula for `dyadicMeasurableSpace`. -/
theorem dyadicMeasurableSpace_def (n : ℕ) : dyadicMeasurableSpace n =
    MeasurableSpace.comap (fun (x : CantorGroup) (j : Fin n) ↦ x j)
      (⊤ : MeasurableSpace (Fin n → ZMod 2)) := by rfl
private def dyadicRep (n : ℕ) (p : Fin n → ZMod 2) : CantorGroup :=
  fun j ↦ if hj : j < n then p ⟨j, hj⟩ else 0
private lemma mem_dyadicCylinder_dyadicRep (n : ℕ) (x : CantorGroup) :
    x ∈ dyadicCylinder n (dyadicRep n fun i ↦ x i) :=
  mem_dyadicCylinder.mpr fun j hj ↦ by simp [dyadicRep, hj]
private lemma pairwiseDisjoint_dyadicCylinder_dyadicRep (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n → ZMod 2))
      (fun p ↦ dyadicCylinder n (dyadicRep n p)) := fun p₁ _ p₂ _ hp ↦
  (dyadicCylinder_eq_or_disjoint n (dyadicRep n p₁) (dyadicRep n p₂)).resolve_left fun heq ↦ hp <|
    funext fun i ↦ by simpa [dyadicRep, i.isLt] using dyadicCylinder_eq_iff.mp heq i i.isLt
/-- $s \subseteq G$ is $\mathcal{F}_n$-measurable iff $\forall x \in s, I_n(x) \subseteq s$. -/
theorem measurableSet_dyadicMeasurableSpace_iff {n : ℕ} {s : Set CantorGroup} :
    MeasurableSet[dyadicMeasurableSpace n] s ↔ ∀ x ∈ s, dyadicCylinder n x ⊆ s := by
  rw [dyadicMeasurableSpace_def]
  refine ⟨?_, fun hs ↦ ⟨(fun (x : CantorGroup) (j : Fin n) ↦ x j) '' s, trivial, ?_⟩⟩
  · rintro ⟨A, -, rfl⟩ x hx y hy
    simpa [Set.mem_preimage, funext fun j : Fin n ↦ mem_dyadicCylinder.mp hy j j.isLt] using hx
  · ext y; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hs x hx
      (mem_dyadicCylinder.mpr fun j hj ↦ (congrFun hxy ⟨j, hj⟩).symm), fun hy ↦ ⟨y, hy, rfl⟩⟩
private lemma eq_biUnion_dyadicRep_of_measurableSet {n : ℕ} {s : Set CantorGroup}
    (hs : MeasurableSet[dyadicMeasurableSpace n] s) :
    s = ⋃ (p : Fin n → ZMod 2) (_ : dyadicRep n p ∈ s), dyadicCylinder n (dyadicRep n p) := by
  have hsub := measurableSet_dyadicMeasurableSpace_iff.mp hs; ext x; simp only [Set.mem_iUnion]
  refine ⟨fun hx ↦ ⟨fun i ↦ x i, hsub x hx ?_, mem_dyadicCylinder_dyadicRep n x⟩,
    fun ⟨p, hp, hxp⟩ ↦ hsub (dyadicRep n p) hp hxp⟩
  rw [dyadicCylinder_eq_of_mem (mem_dyadicCylinder_dyadicRep n x)]
  exact self_mem_dyadicCylinder n _
/-- The $n$-th dyadic $\sigma$-algebra is generated by the range of order-$n$ dyadic cylinders. -/
theorem dyadicMeasurableSpace_eq_generateFrom (n : ℕ) :
    dyadicMeasurableSpace n = MeasurableSpace.generateFrom (Set.range (dyadicCylinder n)) := by
  refine le_antisymm (fun s hs ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [eq_biUnion_dyadicRep_of_measurableSet hs]
    exact MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨dyadicRep n p, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact measurableSet_dyadicMeasurableSpace_iff.mpr fun _ hy ↦ (dyadicCylinder_eq_of_mem hy).le
/-- The $0$-th dyadic $\sigma$-algebra $\mathcal{F}_0$ is $\bot$. -/
theorem dyadicMeasurableSpace_zero : dyadicMeasurableSpace 0 = ⊥ := by
  ext s; rw [measurableSet_dyadicMeasurableSpace_iff, MeasurableSpace.measurableSet_bot_iff]
  simp only [dyadicCylinder_zero, Set.univ_subset_iff]
  exact ⟨fun h ↦ (Set.eq_empty_or_nonempty s).imp id fun ⟨x, hx⟩ ↦ h x hx,
    by rintro (rfl | rfl) <;> simp⟩
/-- Every dyadic $\sigma$-algebra $\mathcal{F}_n$ is a sub-$\sigma$-algebra on `CantorGroup`. -/
theorem dyadicMeasurableSpace_le (n : ℕ) :
    dyadicMeasurableSpace n ≤ (inferInstance : MeasurableSpace CantorGroup) := by
  rw [dyadicMeasurableSpace_eq_generateFrom]; refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨x, rfl⟩; exact measurableSet_dyadicCylinder n x
/-- The dyadic $\sigma$-algebras $(\mathcal{F}_n)_{n \in \mathbb{N}}$ form a monotone family. -/
theorem dyadicMeasurableSpace_mono : Monotone dyadicMeasurableSpace := fun _ _ hmn _ hs ↦
  measurableSet_dyadicMeasurableSpace_iff.mpr fun x hx ↦
    (dyadicCylinder_anti x hmn).trans (measurableSet_dyadicMeasurableSpace_iff.mp hs x hx)
/-- Every dyadic cylinder $I_m(x)$ with $m \le n$ is $\mathcal{F}_n$-measurable. -/
theorem measurableSet_dyadicMeasurableSpace_dyadicCylinder {m n : ℕ} (hmn : m ≤ n)
    (x : CantorGroup) : MeasurableSet[dyadicMeasurableSpace n] (dyadicCylinder m x) :=
  dyadicMeasurableSpace_mono hmn _ <| measurableSet_dyadicMeasurableSpace_iff.mpr fun _ hy ↦
    (dyadicCylinder_eq_of_mem hy).le
/-- The dyadic filtration $(\mathcal{F}_n)_{n \in \mathbb{N}}$ on `CantorGroup`. -/
def dyadicFiltration : Filtration ℕ (inferInstance : MeasurableSpace CantorGroup) :=
  ⟨dyadicMeasurableSpace, dyadicMeasurableSpace_mono, dyadicMeasurableSpace_le⟩
/-- Evaluating `dyadicFiltration` at $n$ returns `dyadicMeasurableSpace n`. -/
@[simp, grind =] theorem dyadicFiltration_apply (n : ℕ) :
    dyadicFiltration n = dyadicMeasurableSpace n := by rfl
/-- A function $g : G \to \mathbb{R}$ is $\mathcal{F}_n$-measurable iff constant on $I_n(x)$. -/
theorem measurable_dyadicMeasurableSpace_iff {n : ℕ} {g : CantorGroup → ℝ} :
    Measurable[dyadicMeasurableSpace n] g ↔ ∀ x y, y ∈ dyadicCylinder n x → g y = g x :=
  ⟨fun hg x y hy ↦ measurableSet_dyadicMeasurableSpace_iff.mp
      (hg (measurableSet_singleton (g x))) x rfl hy,
    fun hg _ _ ↦ measurableSet_dyadicMeasurableSpace_iff.mpr fun x hx y hy ↦ by
      simpa [Set.mem_preimage, hg x y hy] using hx⟩
/-- Every $\mathcal{F}_n$-measurable function $g : G \to \mathbb{R}$ is continuous on $G$. -/
theorem continuous_of_measurable_dyadicMeasurableSpace {n : ℕ} {g : CantorGroup → ℝ}
    (hg : Measurable[dyadicMeasurableSpace n] g) : Continuous g :=
  continuous_iff_continuousAt.mpr fun x ↦ ContinuousAt.congr continuousAt_const <| by
    filter_upwards [(isOpen_dyadicCylinder n x).mem_nhds (self_mem_dyadicCylinder n x)] with y hy
    exact (measurable_dyadicMeasurableSpace_iff.mp hg x y hy).symm
/-- Every $\mathcal{F}_n$-measurable function $g : G \to \mathbb{R}$ is Borel measurable. -/
theorem measurable_of_measurable_dyadicMeasurableSpace {n : ℕ} {g : CantorGroup → ℝ}
    (hg : Measurable[dyadicMeasurableSpace n] g) : Measurable g :=
  hg.mono (dyadicMeasurableSpace_le n) le_rfl
/-- Every $\mathcal{F}_n$-measurable function $g : G \to \mathbb{R}$ is uniformly bounded. -/
theorem exists_abs_le_of_measurable_dyadicMeasurableSpace {n : ℕ} {g : CantorGroup → ℝ}
    (hg : Measurable[dyadicMeasurableSpace n] g) : ∃ M ≥ 0, ∀ x, |g x| ≤ M := by
  let fn : (Fin n → ZMod 2) → ℝ := fun p ↦ |g (dyadicRep n p)|
  refine ⟨Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fn,
    (abs_nonneg _).trans (Finset.le_sup' fn (Finset.mem_univ 0)), fun x ↦ ?_⟩
  rw [measurable_dyadicMeasurableSpace_iff.mp hg _ x (mem_dyadicCylinder_dyadicRep n x)]
  exact Finset.le_sup' fn (Finset.mem_univ _)
/-- Every $\mathcal{F}_n$-measurable function belongs to $L^p(G, \mu)$ for all $p$. -/
theorem memLp_of_measurable_dyadicMeasurableSpace {n : ℕ} {g : CantorGroup → ℝ}
    (hg : Measurable[dyadicMeasurableSpace n] g) (p : ℝ≥0∞) : MemLp g p cantorMeasure := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_measurable_dyadicMeasurableSpace hg
  exact MemLp.of_bound (measurable_of_measurable_dyadicMeasurableSpace hg).aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
/-- Every $\mathcal{F}_n$-measurable function is Bochner integrable under `cantorMeasure`. -/
theorem integrable_of_measurable_dyadicMeasurableSpace {n : ℕ} {g : CantorGroup → ℝ}
    (hg : Measurable[dyadicMeasurableSpace n] g) : Integrable g cantorMeasure :=
  memLp_one_iff_integrable.mp (memLp_of_measurable_dyadicMeasurableSpace hg 1)
/-- Two $\mathcal{F}_n$-measurable functions agreeing $\mu$-a.e. are equal everywhere on $G$. -/
theorem eq_of_ae_eq_of_measurable_dyadicMeasurableSpace {n : ℕ} {f g : CantorGroup → ℝ}
    (hf : Measurable[dyadicMeasurableSpace n] f) (hg : Measurable[dyadicMeasurableSpace n] g)
    (h : f =ᵐ[cantorMeasure] g) : f = g := by
  ext x; by_contra hne
  have hsub : dyadicCylinder n x ⊆ {y | f y ≠ g y} := fun y hy ↦ by
    change f y ≠ g y
    rwa [measurable_dyadicMeasurableSpace_iff.mp hf x y hy,
      measurable_dyadicMeasurableSpace_iff.mp hg x y hy]
  have hzero := le_antisymm ((measure_mono hsub).trans (ae_iff.mp h).le) zero_le
  rw [cantorMeasure_dyadicCylinder] at hzero
  exact pow_ne_zero n (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) hzero
/-- Every Walsh–Paley character $w_k$ with $k < 2^n$ is $\mathcal{F}_n$-measurable. -/
theorem measurable_dyadicMeasurableSpace_walshPaley {k n : ℕ} (h : k < 2 ^ n) :
    Measurable[dyadicMeasurableSpace n] (walshPaley k) :=
  measurable_dyadicMeasurableSpace_iff.mpr fun _ _ hy ↦ walshPaley_const_on_dyadicCylinder h hy
/-- The $n$-th dyadic conditional expectation operator $(E_n f)(x) = (S_{2^n} f)(x)$. -/
noncomputable def dyadicCondExp (n : ℕ) (f : CantorGroup → ℝ) : CantorGroup → ℝ :=
  walshPartialSum (2 ^ n) f
/-- Definitional formula for `dyadicCondExp`. -/
theorem dyadicCondExp_def (n : ℕ) (f : CantorGroup → ℝ) :
    dyadicCondExp n f = walshPartialSum (2 ^ n) f := by rfl
/-- Dyadic scaling formula $(E_n f)(x) = 2^n \int_{I_n(x)} f \, d\mu$ ($f \in L^1$). -/
theorem dyadicCondExp_eq_two_pow_mul_setIntegral (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) (x : CantorGroup) :
    dyadicCondExp n f x = (2 : ℝ) ^ n * ∫ u in dyadicCylinder n x, f u ∂cantorMeasure :=
  walshPartialSum_two_pow_eq_average n hf x
/-- Cylinder average $(E_n f)(x) = \mu(I_n(x))^{-1} \int_{I_n(x)} f \, d\mu$ ($f \in L^1$). -/
theorem dyadicCondExp_eq_average (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) (x : CantorGroup) :
    dyadicCondExp n f x = (cantorMeasure.real (dyadicCylinder n x))⁻¹ *
      ∫ u in dyadicCylinder n x, f u ∂cantorMeasure := by
  rw [dyadicCondExp_eq_two_pow_mul_setIntegral n hf x, cantorMeasure_real_dyadicCylinder,
    inv_pow, inv_inv]
/-- `dyadicCondExp n f` is constant on every order-$n$ dyadic cylinder $I_n(x)$. -/
theorem dyadicCondExp_const_on_dyadicCylinder (n : ℕ) (f : CantorGroup → ℝ) {x y : CantorGroup}
    (hy : y ∈ dyadicCylinder n x) : dyadicCondExp n f y = dyadicCondExp n f x := by
  rw [dyadicCondExp_def, walshPartialSum_def, walshPartialSum_def]
  exact Finset.sum_congr rfl fun _ hk ↦
    congrArg (_ * ·) (walshPaley_const_on_dyadicCylinder (Finset.mem_range.mp hk) hy)
/-- `dyadicCondExp n f` is measurable with respect to `dyadicMeasurableSpace n`. -/
theorem measurable_dyadicMeasurableSpace_dyadicCondExp (n : ℕ) (f : CantorGroup → ℝ) :
    Measurable[dyadicMeasurableSpace n] (dyadicCondExp n f) :=
  measurable_dyadicMeasurableSpace_iff.mpr fun _ _ hy ↦
    dyadicCondExp_const_on_dyadicCylinder n f hy
private lemma setIntegral_dyadicCondExp_of_measurableSet {n : ℕ} {s : Set CantorGroup}
    (hs : MeasurableSet[dyadicMeasurableSpace n] s) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) :
    ∫ u in s, dyadicCondExp n f u ∂cantorMeasure = ∫ u in s, f u ∂cantorMeasure := by
  classical
  have hcell : ∀ x, ∫ u in dyadicCylinder n x, dyadicCondExp n f u ∂cantorMeasure =
      ∫ u in dyadicCylinder n x, f u ∂cantorMeasure := fun x ↦ by
    rw [setIntegral_congr_fun (measurableSet_dyadicCylinder n x)
      (fun u hu ↦ dyadicCondExp_const_on_dyadicCylinder n f hu), setIntegral_const, smul_eq_mul,
      cantorMeasure_real_dyadicCylinder, dyadicCondExp_eq_two_pow_mul_setIntegral n hf x,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  let P := (Finset.univ : Finset (Fin n → ZMod 2)).filter fun p ↦ dyadicRep n p ∈ s
  have hdisj := (pairwiseDisjoint_dyadicCylinder_dyadicRep n).subset (Set.subset_univ (P : Set _))
  have hint_ce := integrable_of_measurable_dyadicMeasurableSpace
    (measurable_dyadicMeasurableSpace_dyadicCondExp n f)
  rw [show s = ⋃ p ∈ P, dyadicCylinder n (dyadicRep n p) by
      rw [eq_biUnion_dyadicRep_of_measurableSet hs]; ext x; simp [P],
    integral_biUnion_finset P (fun _ _ ↦ measurableSet_dyadicCylinder n _) hdisj
      (fun _ _ ↦ hint_ce.integrableOn),
    integral_biUnion_finset P (fun _ _ ↦ measurableSet_dyadicCylinder n _) hdisj
      (fun _ _ ↦ hf.integrableOn)]
  exact Finset.sum_congr rfl fun p _ ↦ hcell (dyadicRep n p)
/-- Set integral of `dyadicCondExp n f` over $I_m(x)$ ($m \le n$) recovers $\int_{I_m(x)} f$. -/
theorem setIntegral_dyadicCylinder_dyadicCondExp {m n : ℕ} (hmn : m ≤ n) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) (x : CantorGroup) :
    ∫ u in dyadicCylinder m x, dyadicCondExp n f u ∂cantorMeasure =
      ∫ u in dyadicCylinder m x, f u ∂cantorMeasure :=
  setIntegral_dyadicCondExp_of_measurableSet
    (measurableSet_dyadicMeasurableSpace_dyadicCylinder hmn x) hf
/-- Identification `cantorMeasure[f | dyadicFiltration n] =ᵐ[cantorMeasure] dyadicCondExp n f`. -/
theorem ae_eq_condexp_dyadicFiltration (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) :
    cantorMeasure[f | dyadicFiltration n] =ᵐ[cantorMeasure] dyadicCondExp n f := by
  have hmeas := measurable_dyadicMeasurableSpace_dyadicCondExp n f
  exact (ae_eq_condExp_of_forall_setIntegral_eq (dyadicFiltration.le n) hf
    (fun _ _ _ ↦ (integrable_of_measurable_dyadicMeasurableSpace hmeas).integrableOn)
    (fun _ hs _ ↦ setIntegral_dyadicCondExp_of_measurableSet hs hf)
    hmeas.stronglyMeasurable.aestronglyMeasurable).symm
/-- `dyadicCondExp n` acts as the identity on every $\mathcal{F}_n$-measurable function. -/
theorem dyadicCondExp_eq_self_of_measurable {n : ℕ} {g : CantorGroup → ℝ}
    (hg : Measurable[dyadicMeasurableSpace n] g) : dyadicCondExp n g = g := by
  ext x
  rw [dyadicCondExp_eq_two_pow_mul_setIntegral n
      (integrable_of_measurable_dyadicMeasurableSpace hg) x,
    setIntegral_congr_fun (measurableSet_dyadicCylinder n x)
      (fun u hu ↦ measurable_dyadicMeasurableSpace_iff.mp hg x u hu),
    setIntegral_const, smul_eq_mul, cantorMeasure_real_dyadicCylinder, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
/-- `dyadicCondExp n` maps the zero function to zero. -/
@[simp, grind =] theorem dyadicCondExp_zero_left (n : ℕ) :
    dyadicCondExp n (0 : CantorGroup → ℝ) = 0 :=
  dyadicCondExp_eq_self_of_measurable measurable_const
/-- `dyadicCondExp n` fixes every constant function on `CantorGroup`. -/
@[simp] theorem dyadicCondExp_const (n : ℕ) (c : ℝ) :
    dyadicCondExp n (fun _ ↦ c) = fun _ ↦ c := dyadicCondExp_eq_self_of_measurable measurable_const
private lemma integrable_mul_walshPaley' {f : CantorGroup → ℝ} (hf : Integrable f cantorMeasure)
    (k : ℕ) : Integrable (fun x ↦ f x * walshPaley k x) cantorMeasure :=
  Integrable.mono' hf.norm
    (hf.aestronglyMeasurable.mul (measurable_walshPaley k).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs])
private lemma walshFourierCoeff_add {f g : CantorGroup → ℝ} (hf : Integrable f cantorMeasure)
    (hg : Integrable g cantorMeasure) (k : ℕ) :
    walshFourierCoeff (f + g) k = walshFourierCoeff f k + walshFourierCoeff g k := by
  rw [walshFourierCoeff_def, walshFourierCoeff_def, walshFourierCoeff_def,
    ← integral_add (integrable_mul_walshPaley' hf k) (integrable_mul_walshPaley' hg k)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
private lemma walshFourierCoeff_smul (c : ℝ) (f : CantorGroup → ℝ) (k : ℕ) :
    walshFourierCoeff (c • f) k = c * walshFourierCoeff f k := by
  rw [walshFourierCoeff_def, walshFourierCoeff_def, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul]; ring)
/-- Additivity of `dyadicCondExp n` on $L^1(G, \mu)$. -/
theorem dyadicCondExp_add (n : ℕ) {f g : CantorGroup → ℝ} (hf : Integrable f cantorMeasure)
    (hg : Integrable g cantorMeasure) :
    dyadicCondExp n (f + g) = dyadicCondExp n f + dyadicCondExp n g := by
  ext x; simp [dyadicCondExp_def, walshPartialSum_def, walshFourierCoeff_add hf hg, add_mul,
    Finset.sum_add_distrib]
/-- Scalar homogeneity of `dyadicCondExp n`. -/
theorem dyadicCondExp_smul (n : ℕ) (c : ℝ) (f : CantorGroup → ℝ) :
    dyadicCondExp n (c • f) = c • dyadicCondExp n f := by
  ext x; simp [dyadicCondExp_def, walshPartialSum_def, walshFourierCoeff_smul, mul_assoc,
    Finset.mul_sum]
/-- Negation commutation for `dyadicCondExp n`. -/
theorem dyadicCondExp_neg (n : ℕ) (f : CantorGroup → ℝ) :
    dyadicCondExp n (-f) = -dyadicCondExp n f := by simpa using dyadicCondExp_smul n (-1 : ℝ) f
/-- Subtraction linearity of `dyadicCondExp n` on $L^1(G, \mu)$. -/
theorem dyadicCondExp_sub (n : ℕ) {f g : CantorGroup → ℝ} (hf : Integrable f cantorMeasure)
    (hg : Integrable g cantorMeasure) :
    dyadicCondExp n (f - g) = dyadicCondExp n f - dyadicCondExp n g := by
  rw [sub_eq_add_neg, dyadicCondExp_add n hf hg.neg, dyadicCondExp_neg, sub_eq_add_neg]
/-- Tower projection law $E_m(E_n f) = E_{\min(m, n)} f$ for dyadic conditional expectations. -/
@[simp, grind =] theorem dyadicCondExp_dyadicCondExp (m n : ℕ) (f : CantorGroup → ℝ) :
    dyadicCondExp m (dyadicCondExp n f) = dyadicCondExp (min m n) f := by
  ext x; simp only [dyadicCondExp_def, walshPartialSum_walshPartialSum]
  rcases le_total m n with h | h <;> simp [h, Nat.pow_le_pow_right two_pos]
/-- Indicator pull-out $E_n(\mathbf{1}_s f) = \mathbf{1}_s E_n f$ ($s \in \mathcal{F}_n$). -/
theorem dyadicCondExp_indicator_of_measurableSet {n : ℕ} {s : Set CantorGroup}
    (hs : MeasurableSet[dyadicMeasurableSpace n] s) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) :
    dyadicCondExp n (s.indicator f) = s.indicator (dyadicCondExp n f) := by
  ext x
  rw [dyadicCondExp_eq_two_pow_mul_setIntegral n (hf.indicator (dyadicMeasurableSpace_le n s hs)) x]
  by_cases hx : x ∈ s
  · have hsub := measurableSet_dyadicMeasurableSpace_iff.mp hs x hx
    rw [Set.indicator_of_mem hx, setIntegral_congr_fun (measurableSet_dyadicCylinder n x)
      (fun u hu ↦ Set.indicator_of_mem (hsub hu) f),
      dyadicCondExp_eq_two_pow_mul_setIntegral n hf x]
  · rw [Set.indicator_of_notMem hx, setIntegral_congr_fun (measurableSet_dyadicCylinder n x)
      (g := 0) (fun u hu ↦ Set.indicator_of_notMem (fun hus ↦ hx <|
        measurableSet_dyadicMeasurableSpace_iff.mp hs u hus
          (dyadicCylinder_eq_of_mem hu ▸ self_mem_dyadicCylinder n x)) f)]; simp
/-- Uniform $L^\infty$ contraction $|(E_n f)(x)| \le M$ when $|f| \le M$ ($f \in L^1$). -/
theorem abs_dyadicCondExp_le_of_bound (n : ℕ) {f : CantorGroup → ℝ}
    (hf : Integrable f cantorMeasure) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (x : CantorGroup) :
    |dyadicCondExp n f x| ≤ M := by
  rw [dyadicCondExp_eq_two_pow_mul_setIntegral n hf x, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : |∫ u in dyadicCylinder n x, f u ∂cantorMeasure| ≤
      ∫ u in dyadicCylinder n x, |f u| ∂cantorMeasure := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hint_le := h1.trans <| (setIntegral_mono_on hf.abs.integrableOn
    (integrableOn_const (hs := measure_ne_top _ _)) (measurableSet_dyadicCylinder n x)
    fun u _ ↦ hM u).trans_eq
    (by rw [setIntegral_const, smul_eq_mul, cantorMeasure_real_dyadicCylinder])
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul])

/-! ### 2. Dyadic Martingales, Stopping Times, Maximal Functions, and $H_p(G)$ Quasinorms -/

/-- A dyadic martingale $F = (F_n)_{n \in \mathbb{N}}$ on `CantorGroup`. -/
@[ext] structure DyadicMartingale where
  /-- Underlying sequence of level functions $F_n : G \to \mathbb{R}$. -/
  toSeq : ℕ → CantorGroup → ℝ
  /-- Levelwise $\mathcal{F}_n$-measurability of $F_n$. -/
  measurable_level : ∀ n, Measurable[dyadicMeasurableSpace n] (toSeq n)
  /-- Martingale projection consistency $E_n F_m = F_n$ for $n \le m$. -/
  condExp_eq : ∀ ⦃n m : ℕ⦄, n ≤ m → dyadicCondExp n (toSeq m) = toSeq n
/-- Coercion of a `DyadicMartingale` to its sequence of level functions `ℕ → CantorGroup → ℝ`. -/
instance instCoeFunDyadicMartingale : CoeFun DyadicMartingale (fun _ ↦ ℕ → CantorGroup → ℝ) :=
  ⟨DyadicMartingale.toSeq⟩

namespace DyadicMartingale

/-- Levelwise $\mathcal{F}_n$-measurability of $F_n$. -/
theorem measurable_dyadic (F : DyadicMartingale) (n : ℕ) :
    Measurable[dyadicMeasurableSpace n] (F n) := F.measurable_level n
/-- Levelwise Borel measurability of $F_n : G \to \mathbb{R}$. -/
@[fun_prop] theorem measurable (F : DyadicMartingale) (n : ℕ) : Measurable (F n) :=
  measurable_of_measurable_dyadicMeasurableSpace (F.measurable_dyadic n)
/-- Levelwise continuity of $F_n : G \to \mathbb{R}$. -/
@[fun_prop] theorem continuous (F : DyadicMartingale) (n : ℕ) : Continuous (F n) :=
  continuous_of_measurable_dyadicMeasurableSpace (F.measurable_dyadic n)
/-- Levelwise Bochner integrability of $F_n$ under `cantorMeasure`. -/
theorem integrable (F : DyadicMartingale) (n : ℕ) : Integrable (F n) cantorMeasure :=
  integrable_of_measurable_dyadicMeasurableSpace (F.measurable_dyadic n)
/-- Levelwise $L^p(G, \mu)$ membership of $F_n$ for all $p \in [0, \infty]$. -/
theorem memLp (F : DyadicMartingale) (n : ℕ) (p : ℝ≥0∞) : MemLp (F n) p cantorMeasure :=
  memLp_of_measurable_dyadicMeasurableSpace (F.measurable_dyadic n) p
/-- Each level $F_n$ is constant on every order-$n$ dyadic cylinder $I_n(x)$. -/
theorem const_on_dyadicCylinder (F : DyadicMartingale) (n : ℕ) {x y : CantorGroup}
    (hy : y ∈ dyadicCylinder n x) : F n y = F n x :=
  measurable_dyadicMeasurableSpace_iff.mp (F.measurable_dyadic n) x y hy
/-- Zero dyadic martingale. -/
instance instZero : Zero DyadicMartingale :=
  ⟨⟨0, fun _ ↦ measurable_const, fun _ _ _ ↦ dyadicCondExp_zero_left _⟩⟩
/-- Pointwise addition of dyadic martingales. -/
instance instAdd : Add DyadicMartingale := ⟨fun F G ↦
  ⟨F + G, fun n ↦ (F.measurable_dyadic n).add (G.measurable_dyadic n), fun n m hnm ↦ by
    change dyadicCondExp n (F m + G m) = F n + G n
    rw [dyadicCondExp_add n (F.integrable m) (G.integrable m), F.condExp_eq hnm, G.condExp_eq hnm]⟩⟩
/-- Pointwise negation of a dyadic martingale. -/
instance instNeg : Neg DyadicMartingale := ⟨fun F ↦
  ⟨-F, fun n ↦ (F.measurable_dyadic n).neg, fun n m hnm ↦ by
    change dyadicCondExp n (-F m) = -F n; rw [dyadicCondExp_neg, F.condExp_eq hnm]⟩⟩
/-- Pointwise subtraction of dyadic martingales. -/
instance instSub : Sub DyadicMartingale := ⟨fun F G ↦
  ⟨F - G, fun n ↦ (F.measurable_dyadic n).sub (G.measurable_dyadic n), fun n m hnm ↦ by
    change dyadicCondExp n (F m - G m) = F n - G n
    rw [dyadicCondExp_sub n (F.integrable m) (G.integrable m), F.condExp_eq hnm, G.condExp_eq hnm]⟩⟩
/-- Scalar multiplication of a dyadic martingale by $c \in \mathbb{R}$. -/
instance instSMulReal : SMul ℝ DyadicMartingale := ⟨fun c F ↦
  ⟨c • ⇑F, fun n ↦ (F.measurable_dyadic n).const_smul c, fun n m hnm ↦ by
    change dyadicCondExp n (c • F m) = c • F n; rw [dyadicCondExp_smul, F.condExp_eq hnm]⟩⟩
/-- Evaluation of the zero dyadic martingale. -/
@[simp, grind =] theorem zero_apply (n : ℕ) (x : CantorGroup) :
    (0 : DyadicMartingale) n x = 0 := by rfl
/-- Evaluation of the sum of two dyadic martingales. -/
@[simp, grind =] theorem add_apply (F G : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    (F + G) n x = F n x + G n x := by rfl
/-- Evaluation of the negation of a dyadic martingale. -/
@[simp, grind =] theorem neg_apply (F : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    (-F) n x = -F n x := by rfl
/-- Evaluation of the difference of two dyadic martingales. -/
@[simp, grind =] theorem sub_apply (F G : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    (F - G) n x = F n x - G n x := by rfl
/-- Evaluation of a real scalar multiple of a dyadic martingale. -/
@[simp, grind =] theorem smul_apply (c : ℝ) (F : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    (c • F) n x = c * F n x := by rfl
/-- Additive commutative group structure on `DyadicMartingale`. -/
instance instAddCommGroup : AddCommGroup DyadicMartingale where
  add_assoc _ _ _ := by ext; apply add_assoc
  zero_add _ := by ext; apply zero_add
  add_zero _ := by ext; apply add_zero
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; apply neg_add_cancel
  sub_eq_add_neg _ _ := by ext; apply sub_eq_add_neg
  add_comm _ _ := by ext; apply add_comm
/-- Real vector space structure on `DyadicMartingale`. -/
instance instModuleReal : Module ℝ DyadicMartingale where
  one_smul _ := by ext; apply one_mul
  mul_smul _ _ _ := by ext; apply mul_assoc
  smul_zero _ := by ext; apply mul_zero
  smul_add _ _ _ := by ext; apply mul_add
  add_smul _ _ _ := by ext; apply add_mul
  zero_smul _ := by ext; apply zero_mul
/-- For every $n \in \mathbb{N}$ and $x \in G$, $F_0(x) = \int_G F_n \, d\mu$. -/
theorem apply_zero_eq_integral (F : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    F 0 x = ∫ u, F n u ∂cantorMeasure := by
  rw [← congrFun (F.condExp_eq (Nat.zero_le n)) x,
    dyadicCondExp_eq_two_pow_mul_setIntegral 0 (F.integrable n) x, dyadicCylinder_zero,
    setIntegral_univ, pow_zero, one_mul]
/-- Set integral of $F_m$ ($n \le m$) over $I_n(x)$ equals $\mu(I_n(x)) F_n(x)$. -/
theorem setIntegral_dyadicCylinder_eq (F : DyadicMartingale) {n m : ℕ} (hnm : n ≤ m)
    (x : CantorGroup) : ∫ u in dyadicCylinder n x, F m u ∂cantorMeasure =
      cantorMeasure.real (dyadicCylinder n x) * F n x := by
  have h := congrFun (F.condExp_eq hnm) x; rw [dyadicCondExp_eq_average n (F.integrable m) x] at h
  have hne : cantorMeasure.real (dyadicCylinder n x) ≠ 0 := by
    rw [cantorMeasure_real_dyadicCylinder]; positivity
  rw [← h, mul_inv_cancel_left₀ hne]
/-- Every `DyadicMartingale` is a Mathlib `Martingale` on `dyadicFiltration` and `cantorMeasure`. -/
theorem martingale (F : DyadicMartingale) :
    Martingale (fun n ↦ F n) dyadicFiltration cantorMeasure :=
  ⟨fun n ↦ (F.measurable_dyadic n).stronglyMeasurable, fun {i j} hij ↦
    (ae_eq_condexp_dyadicFiltration i (F.integrable j)).trans
      (Eventually.of_forall (congrFun (F.condExp_eq hij)))⟩
/-- Construct a `DyadicMartingale` from a `dyadicFiltration`-measurable Mathlib `Martingale`. -/
def ofMartingale (u : ℕ → CantorGroup → ℝ) (hmeas : ∀ n, Measurable[dyadicFiltration n] (u n))
    (hmart : Martingale u dyadicFiltration cantorMeasure) : DyadicMartingale :=
  ⟨u, hmeas, fun n m hnm ↦ eq_of_ae_eq_of_measurable_dyadicMeasurableSpace
    (measurable_dyadicMeasurableSpace_dyadicCondExp n (u m)) (hmeas n)
    ((ae_eq_condexp_dyadicFiltration n (hmart.integrable m)).symm.trans (hmart.condExp_ae_eq hnm))⟩
/-- Evaluation of `DyadicMartingale.ofMartingale`. -/
@[simp, grind =] theorem ofMartingale_apply (u : ℕ → CantorGroup → ℝ)
    (hmeas : ∀ n, Measurable[dyadicFiltration n] (u n))
    (hmart : Martingale u dyadicFiltration cantorMeasure) (n : ℕ) (x : CantorGroup) :
    ofMartingale u hmeas hmart n x = u n x := by rfl
/-- Constant dyadic martingale equal to $c$ at every level and point. -/
def const (c : ℝ) : DyadicMartingale :=
  ⟨fun _ _ ↦ c, fun _ ↦ measurable_const, fun _ _ _ ↦ dyadicCondExp_const _ c⟩
/-- Evaluation of `DyadicMartingale.const`. -/
@[simp, grind =] theorem const_apply (c : ℝ) (n : ℕ) (x : CantorGroup) : const c n x = c := by rfl
/-- Regular dyadic martingale $(E_n f)_{n \in \mathbb{N}} = (S_{2^n} f)_{n \in \mathbb{N}}$. -/
noncomputable def regular (f : CantorGroup → ℝ) : DyadicMartingale :=
  ⟨fun n ↦ dyadicCondExp n f, fun n ↦ measurable_dyadicMeasurableSpace_dyadicCondExp n f,
    fun _ _ hnm ↦ by rw [dyadicCondExp_dyadicCondExp, min_eq_left hnm]⟩
/-- Evaluation of `DyadicMartingale.regular`. -/
@[simp, grind =] theorem regular_apply (f : CantorGroup → ℝ) (n : ℕ) (x : CantorGroup) :
    regular f n x = dyadicCondExp n f x := by rfl
/-- Finite-horizon stopped dyadic martingale $F^{(N)}_n = F_{\min(n, N)}$. -/
def stopped (N : ℕ) (F : DyadicMartingale) : DyadicMartingale where
  toSeq n := F (min n N)
  measurable_level n :=
    (F.measurable_dyadic (min n N)).mono (dyadicMeasurableSpace_mono (min_le_left n N)) le_rfl
  condExp_eq n m hnm := by
    rcases le_or_gt n N with hnN | hNn
    · rw [min_eq_left hnN]; exact F.condExp_eq (le_min hnm hnN)
    · rw [min_eq_right hNn.le, min_eq_right (hNn.le.trans hnm)]
      exact dyadicCondExp_eq_self_of_measurable
        ((F.measurable_dyadic N).mono (dyadicMeasurableSpace_mono hNn.le) le_rfl)
/-- Evaluation of `DyadicMartingale.stopped`. -/
@[simp, grind =] theorem stopped_apply (N : ℕ) (F : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    F.stopped N n x = F (min n N) x := by rfl
private lemma condExp_eq_of_succ {u : ℕ → CantorGroup → ℝ}
    (hmeas : ∀ n, Measurable[dyadicMeasurableSpace n] (u n))
    (hstep : ∀ n, dyadicCondExp n (u (n + 1)) = u n) :
    ∀ ⦃n m : ℕ⦄, n ≤ m → dyadicCondExp n (u m) = u n := by
  intro n m hnm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => exact dyadicCondExp_eq_self_of_measurable (hmeas n)
  | succ d ih =>
    calc dyadicCondExp n (u (n + (d + 1)))
        = dyadicCondExp (min n (n + d)) (u (n + d + 1)) := by
          rw [min_eq_left (Nat.le_add_right n d), Nat.add_assoc]
      _ = dyadicCondExp n (dyadicCondExp (n + d) (u (n + d + 1))) := by
          rw [dyadicCondExp_dyadicCondExp]
      _ = u n := by rw [hstep (n + d), ih (Nat.le_add_right n d)]

end DyadicMartingale

/-- Predicate stating that $\tau : G \to \mathbb{N} \cup \{\infty\}$ is a dyadic stopping time. -/
def IsDyadicStoppingTime (τ : CantorGroup → ℕ∞) : Prop :=
  ∀ n : ℕ, MeasurableSet[dyadicMeasurableSpace n] {x | τ x = n}
/-- Definitional characterization of `IsDyadicStoppingTime`. -/
theorem isDyadicStoppingTime_def (τ : CantorGroup → ℕ∞) :
    IsDyadicStoppingTime τ ↔ ∀ n : ℕ, MeasurableSet[dyadicMeasurableSpace n] {x | τ x = n} := by
  rfl
/-- Sublevel sets $\{\tau \le n\}$ of a dyadic stopping time are $\mathcal{F}_n$-measurable. -/
theorem measurableSet_le_of_isDyadicStoppingTime {τ : CantorGroup → ℕ∞}
    (hτ : IsDyadicStoppingTime τ) (n : ℕ) :
    MeasurableSet[dyadicMeasurableSpace n] {x | τ x ≤ n} := by
  have hunion : {x | τ x ≤ (n : ℕ∞)} = ⋃ k ∈ Finset.range (n + 1), {x | τ x = (k : ℕ∞)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hk, hxk⟩ ↦ hxk ▸ ENat.natCast_le_natCast.mpr (by omega)⟩
    have hne : τ x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) hx
    exact ⟨(τ x).toNat, Nat.lt_succ_iff.mpr (ENat.natCast_le_natCast.mp
      (by rwa [ENat.natCast_toNat hne])), (ENat.natCast_toNat hne).symm⟩
  rw [hunion]; exact Finset.measurableSet_biUnion _ fun k hk ↦
    dyadicMeasurableSpace_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _ (hτ k)
/-- Superlevel sets $\{n < \tau\}$ of a dyadic stopping time are $\mathcal{F}_n$-measurable. -/
theorem measurableSet_gt_of_isDyadicStoppingTime {τ : CantorGroup → ℕ∞}
    (hτ : IsDyadicStoppingTime τ) (n : ℕ) :
    MeasurableSet[dyadicMeasurableSpace n] {x | (n : ℕ∞) < τ x} := by
  rw [show {x | (n : ℕ∞) < τ x} = {x | τ x ≤ (n : ℕ∞)}ᶜ by ext x; simp [not_le]]
  exact (measurableSet_le_of_isDyadicStoppingTime hτ n).compl
/-- If $\tau$ is a dyadic stopping time and $\tau(x) = n$, then $\tau = n$ throughout $I_n(x)$. -/
theorem const_on_dyadicCylinder_of_eq {τ : CantorGroup → ℕ∞} (hτ : IsDyadicStoppingTime τ)
    {n : ℕ} {x y : CantorGroup} (hx : τ x = n) (hy : y ∈ dyadicCylinder n x) : τ y = n :=
  measurableSet_dyadicMeasurableSpace_iff.mp (hτ n) x hx hy

namespace DyadicMartingale

private lemma stoppedAt_succ_sub_eq_indicator (τ : CantorGroup → ℕ∞) (F : DyadicMartingale)
    (n : ℕ) (x : CantorGroup) :
    F (min ((n + 1 : ℕ) : ℕ∞) (τ x)).toNat x - F (min (n : ℕ∞) (τ x)).toNat x =
      {y | (n : ℕ∞) < τ y}.indicator (F (n + 1) - F n) x := by
  by_cases hlt : (n : ℕ∞) < τ x
  · have hle : ((n + 1 : ℕ) : ℕ∞) ≤ τ x := by
      rcases eq_or_ne (τ x) ⊤ with htop | hne
      · simp [htop]
      · rw [← ENat.natCast_toNat hne] at hlt ⊢
        exact ENat.natCast_le_natCast.mpr (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hlt))
    rw [Set.indicator_of_mem hlt, Pi.sub_apply, min_eq_left hle, min_eq_left hlt.le,
      ENat.toNat_natCast, ENat.toNat_natCast]
  · have hle : τ x ≤ (n : ℕ∞) := not_lt.mp hlt
    have hle' : τ x ≤ ((n + 1 : ℕ) : ℕ∞) := hle.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ n))
    rw [Set.indicator_of_notMem hlt, min_eq_right hle', min_eq_right hle, sub_self]
private lemma stoppedAt_succ_eq (τ : CantorGroup → ℕ∞) (F : DyadicMartingale) (n : ℕ) :
    (fun x ↦ F (min ((n + 1 : ℕ) : ℕ∞) (τ x)).toNat x) =
      (fun x ↦ F (min (n : ℕ∞) (τ x)).toNat x) +
        {x | (n : ℕ∞) < τ x}.indicator (F (n + 1) - F n) :=
  funext fun x ↦ by dsimp only [Pi.add_apply]; linarith [stoppedAt_succ_sub_eq_indicator τ F n x]
private lemma measurable_stoppedAt_aux (τ : CantorGroup → ℕ∞) (hτ : IsDyadicStoppingTime τ)
    (F : DyadicMartingale) :
    ∀ n, Measurable[dyadicMeasurableSpace n] (fun x ↦ F (min (n : ℕ∞) (τ x)).toNat x)
  | 0 => by
    simpa [show (fun x ↦ F (min (0 : ℕ∞) (τ x)).toNat x) = F 0 by ext x; simp] using
      F.measurable_dyadic 0
  | n + 1 => by
    rw [stoppedAt_succ_eq τ F n]
    exact ((measurable_stoppedAt_aux τ hτ F n).mono
      (dyadicMeasurableSpace_mono (Nat.le_succ n)) le_rfl).add
      (((F.measurable_dyadic (n + 1)).sub ((F.measurable_dyadic n).mono
        (dyadicMeasurableSpace_mono (Nat.le_succ n)) le_rfl)).indicator
        (dyadicMeasurableSpace_mono (Nat.le_succ n) _
          (measurableSet_gt_of_isDyadicStoppingTime hτ n)))
/-- Stopped dyadic martingale $F^\tau_n(x) = F_{\min(n, \tau(x))}(x)$ at a dyadic stopping time. -/
noncomputable def stoppedAt (τ : CantorGroup → ℕ∞) (hτ : IsDyadicStoppingTime τ)
    (F : DyadicMartingale) : DyadicMartingale where
  toSeq n x := F (min (n : ℕ∞) (τ x)).toNat x
  measurable_level := measurable_stoppedAt_aux τ hτ F
  condExp_eq := condExp_eq_of_succ (measurable_stoppedAt_aux τ hτ F) fun n ↦ by
    have hs_n := measurableSet_gt_of_isDyadicStoppingTime hτ n
    have hint_diff := (F.integrable (n + 1)).sub (F.integrable n)
    have hmeas_n := measurable_stoppedAt_aux τ hτ F n
    rw [stoppedAt_succ_eq τ F n,
      dyadicCondExp_add n (integrable_of_measurable_dyadicMeasurableSpace hmeas_n)
        (hint_diff.indicator (dyadicMeasurableSpace_le n _ hs_n)),
      dyadicCondExp_eq_self_of_measurable hmeas_n,
      dyadicCondExp_indicator_of_measurableSet hs_n hint_diff,
      dyadicCondExp_sub n (F.integrable (n + 1)) (F.integrable n),
      F.condExp_eq (Nat.le_succ n), F.condExp_eq le_rfl, sub_self]; simp
/-- Evaluation of `DyadicMartingale.stoppedAt`. -/
@[simp, grind =] theorem stoppedAt_apply (τ : CantorGroup → ℕ∞) (hτ : IsDyadicStoppingTime τ)
    (F : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    F.stoppedAt τ hτ n x = F (min (n : ℕ∞) (τ x)).toNat x := by rfl

/-- Martingale maximal function $F^*(x) = \sup_{n \in \mathbb{N}} \|F_n(x)\|_e \in [0, \infty]$. -/
noncomputable def maximalFun (F : DyadicMartingale) (x : CantorGroup) : ℝ≥0∞ := ⨆ n : ℕ, ‖F n x‖ₑ
/-- Definitional formula for `DyadicMartingale.maximalFun`. -/
theorem maximalFun_def (F : DyadicMartingale) (x : CantorGroup) :
    F.maximalFun x = ⨆ n : ℕ, ‖F n x‖ₑ := by rfl
/-- Measurability of the martingale maximal function $F^* : G \to [0, \infty]$. -/
@[fun_prop] theorem measurable_maximalFun (F : DyadicMartingale) : Measurable F.maximalFun :=
  Measurable.iSup fun n ↦ (F.measurable n).eNorm
/-- Pointwise domination $\|F_n(x)\|_e \le F^*(x)$. -/
theorem le_maximalFun (F : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    ‖F n x‖ₑ ≤ F.maximalFun x := le_iSup (fun m ↦ ‖F m x‖ₑ) n
/-- Pointwise subadditivity $(F + G)^*(x) \le F^*(x) + G^*(x)$. -/
theorem maximalFun_add_le (F G : DyadicMartingale) (x : CantorGroup) :
    (F + G).maximalFun x ≤ F.maximalFun x + G.maximalFun x :=
  iSup_le fun n ↦
    (eNorm_add_le (F n x) (G n x)).trans (add_le_add (F.le_maximalFun n x) (G.le_maximalFun n x))
/-- Pointwise positive homogeneity $(c \cdot F)^*(x) = \|c\|_e F^*(x)$. -/
theorem maximalFun_smul (c : ℝ) (F : DyadicMartingale) (x : CantorGroup) :
    (c • F).maximalFun x = ‖c‖ₑ * F.maximalFun x := by
  simp_rw [maximalFun_def, smul_apply, eNorm_mul, ENNReal.mul_iSup]
/-- Truncated finite-horizon maximal function $F^{(N)*}(x) = \max_{0 \le n \le N} |F_n(x)|$. -/
noncomputable def maximalFunN (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) : ℝ :=
  (Finset.range (N + 1)).sup' nonempty_range_add_one fun n ↦ |F n x|
/-- Definitional formula for `DyadicMartingale.maximalFunN`. -/
theorem maximalFunN_def (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    F.maximalFunN N x = (Finset.range (N + 1)).sup' nonempty_range_add_one fun n ↦ |F n x| := by
  rfl
/-- Nonnegativity of `maximalFunN`. -/
theorem maximalFunN_nonneg (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    0 ≤ F.maximalFunN N x := (abs_nonneg (F 0 x)).trans <|
  Finset.le_sup' (fun n ↦ |F n x|) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
/-- Pointwise bound $|F_n(x)| \le F^{(N)*}(x)$ for $n \le N$. -/
theorem abs_le_maximalFunN {n N : ℕ} (hn : n ≤ N) (F : DyadicMartingale) (x : CantorGroup) :
    |F n x| ≤ F.maximalFunN N x :=
  Finset.le_sup' (fun m ↦ |F m x|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
/-- Measurability of `maximalFunN N F` on `CantorGroup`. -/
@[fun_prop] theorem measurable_maximalFunN (N : ℕ) (F : DyadicMartingale) :
    Measurable (F.maximalFunN N) := by
  induction N with
  | zero =>
    rw [show F.maximalFunN 0 = fun x ↦ |F 0 x| by ext x; simp [maximalFunN_def]]
    exact (F.measurable 0).norm
  | succ N ih =>
    rw [show F.maximalFunN (N + 1) = fun x ↦ max (F.maximalFunN N x) |F (N + 1) x| by
      ext x; simp [maximalFunN_def, Finset.range_add_one (n := N + 1),
        Finset.sup'_insert nonempty_range_add_one, max_comm]]
    exact ih.max (F.measurable (N + 1)).norm
/-- Monotonicity of `N ↦ F.maximalFunN N x`. -/
theorem maximalFunN_mono (F : DyadicMartingale) (x : CantorGroup) :
    Monotone (fun N ↦ F.maximalFunN N x) := fun _ _ hMN ↦
  Finset.sup'_le nonempty_range_add_one _ fun _ hn ↦
    F.abs_le_maximalFunN ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hMN) x
/-- `ENNReal.ofReal (F.maximalFunN N x)` coincides with `(F.stopped N).maximalFun x`. -/
theorem ofReal_maximalFunN_eq_stopped_maximalFun (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    ENNReal.ofReal (F.maximalFunN N x) = (F.stopped N).maximalFun x := by
  refine le_antisymm ?_ (iSup_le fun n ↦ ?_)
  · obtain ⟨k, hk, hsup⟩ := Finset.exists_mem_eq_sup' nonempty_range_add_one (fun n ↦ |F n x|)
    rw [maximalFunN_def, hsup, ← Real.eNorm_eq_ofReal_abs]
    simpa [stopped_apply, min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))] using
      (F.stopped N).le_maximalFun k x
  · rw [stopped_apply, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (F.abs_le_maximalFunN (min_le_right n N) x)
/-- Monotone supremum $\sup_N F^{(N)*}(x) = F^*(x)$ in `ℝ≥0∞`. -/
theorem iSup_ofReal_maximalFunN_eq_maximalFun (F : DyadicMartingale) (x : CantorGroup) :
    (⨆ N : ℕ, ENNReal.ofReal (F.maximalFunN N x)) = F.maximalFun x := by
  refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun n ↦ ?_)
  · rw [ofReal_maximalFunN_eq_stopped_maximalFun]
    exact iSup_le fun n ↦ F.le_maximalFun (min n N) x
  · rw [Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal (F.abs_le_maximalFunN le_rfl x)).trans
      (le_iSup (fun N ↦ ENNReal.ofReal (F.maximalFunN N x)) n)

end DyadicMartingale

/-- The dyadic maximal function $f^*(x) = \sup_{n \in \mathbb{N}} |(E_n f)(x)| \in [0, \infty]$. -/
noncomputable def dyadicMaximalFun (f : CantorGroup → ℝ) (x : CantorGroup) : ℝ≥0∞ :=
  (DyadicMartingale.regular f).maximalFun x
/-- Definitional formula for `dyadicMaximalFun`. -/
theorem dyadicMaximalFun_def (f : CantorGroup → ℝ) (x : CantorGroup) :
    dyadicMaximalFun f x = (DyadicMartingale.regular f).maximalFun x := by rfl
/-- Cylinder-average supremum formula for `dyadicMaximalFun f` when $f \in L^1(G, \mu)$. -/
theorem dyadicMaximalFun_eq_iSup_average {f : CantorGroup → ℝ} (hf : Integrable f cantorMeasure)
    (x : CantorGroup) : dyadicMaximalFun f x = ⨆ n : ℕ, ENNReal.ofReal
      ((cantorMeasure.real (dyadicCylinder n x))⁻¹ *
        |∫ u in dyadicCylinder n x, f u ∂cantorMeasure|) := by
  rw [dyadicMaximalFun_def, DyadicMartingale.maximalFun_def]; refine iSup_congr fun n ↦ ?_
  have hnn : 0 ≤ (cantorMeasure.real (dyadicCylinder n x))⁻¹ := by
    rw [cantorMeasure_real_dyadicCylinder]; positivity
  rw [DyadicMartingale.regular_apply, Real.eNorm_eq_ofReal_abs, dyadicCondExp_eq_average n hf x,
    abs_mul, abs_of_nonneg hnn]

namespace DyadicMartingale

/-- Extended `ℝ≥0∞`-valued Hardy quasinorm $\|F\|_{H_p} = \|F^*\|_{L^p(G, \mu)}$. -/
noncomputable def hardyENNorm (p : ℝ) (F : DyadicMartingale) : ℝ≥0∞ :=
  eLpNorm F.maximalFun (ENNReal.ofReal p) cantorMeasure
/-- Predicate stating that a dyadic martingale $F$ belongs to the Hardy space $H_p(G)$. -/
def MemHardy (p : ℝ) (F : DyadicMartingale) : Prop := F.hardyENNorm p < ⊤
/-- Real-valued dyadic martingale Hardy quasinorm $\|F\|_{H_p} \in \mathbb{R}$. -/
noncomputable def hardyNorm (p : ℝ) (F : DyadicMartingale) : ℝ := (F.hardyENNorm p).toReal
/-- Definitional formula for `DyadicMartingale.hardyENNorm`. -/
theorem hardyENNorm_def (p : ℝ) (F : DyadicMartingale) :
    F.hardyENNorm p = eLpNorm F.maximalFun (ENNReal.ofReal p) cantorMeasure := by rfl
/-- Definitional characterization of `DyadicMartingale.MemHardy`. -/
theorem memHardy_iff (p : ℝ) (F : DyadicMartingale) :
    F.MemHardy p ↔ F.hardyENNorm p < ⊤ := by rfl
/-- Definitional formula for `DyadicMartingale.hardyNorm`. -/
theorem hardyNorm_def (p : ℝ) (F : DyadicMartingale) :
    F.hardyNorm p = (F.hardyENNorm p).toReal := by rfl
/-- Exact $p$-th power formula $\|F\|_{H_p}^p = \int_G (F^*)^p \, d\mu$ for $0 < p < \infty$. -/
theorem hardyENNorm_rpow_eq_lintegral {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) :
    F.hardyENNorm p ^ p = ∫⁻ x, F.maximalFun x ^ p ∂cantorMeasure := by
  rw [hardyENNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top F.measurable_maximalFun.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  rfl
/-- Coercing `F.hardyNorm p` via `ENNReal.ofReal` recovers `F.hardyENNorm p` for $F \in H_p$. -/
theorem ofReal_hardyNorm {p : ℝ} {F : DyadicMartingale} (hF : F.MemHardy p) :
    ENNReal.ofReal (F.hardyNorm p) = F.hardyENNorm p := ENNReal.ofReal_toReal hF.ne
/-- Positive homogeneity $\|c \cdot F\|_{H_p} = \|c\|_e \|F\|_{H_p}$. -/
theorem hardyENNorm_smul (p : ℝ) (c : ℝ) (F : DyadicMartingale) :
    (c • F).hardyENNorm p = ‖c‖ₑ * F.hardyENNorm p := by
  rcases le_or_gt p 0 with hp0 | hp
  · simp [hardyENNorm_def, ENNReal.ofReal_eq_zero.mpr hp0,
      (c • F).measurable_maximalFun.aestronglyMeasurable,
      F.measurable_maximalFun.aestronglyMeasurable]
  · have hr : (c • F).hardyENNorm p ^ p = (‖c‖ₑ * F.hardyENNorm p) ^ p := by
      rw [hardyENNorm_rpow_eq_lintegral hp, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        hardyENNorm_rpow_eq_lintegral hp,
        ← lintegral_const_mul _ (F.measurable_maximalFun.pow_const p)]
      exact lintegral_congr fun x ↦ by rw [maximalFun_smul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    have h1 := congrArg (· ^ (1 / p)) hr
    rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.rpow_one] at h1
/-- Stopping at horizon $N$ contracts the $H_p$ quasinorm: $\|F^{(N)}\|_{H_p} \le \|F\|_{H_p}$. -/
theorem hardyENNorm_stopped_le (p : ℝ) (N : ℕ) (F : DyadicMartingale) :
    (F.stopped N).hardyENNorm p ≤ F.hardyENNorm p :=
  eLpNorm_mono_eNorm (F.stopped N).measurable_maximalFun.aestronglyMeasurable
    fun x ↦ iSup_le fun n ↦ F.le_maximalFun (min n N) x
/-- Monotone horizon convergence $\sup_N \|F^{(N)}\|_{H_p} = \|F\|_{H_p}$ ($0 < p < \infty$). -/
theorem iSup_hardyENNorm_stopped_eq {p : ℝ} (hp : 0 < p) (F : DyadicMartingale) :
    (⨆ N : ℕ, (F.stopped N).hardyENNorm p) = F.hardyENNorm p := by
  have hr : (⨆ N : ℕ, (F.stopped N).hardyENNorm p) ^ p = F.hardyENNorm p ^ p := by
    rw [ENNReal.iSup_rpow_of_pos hp]
    simp_rw [hardyENNorm_rpow_eq_lintegral hp, ← ofReal_maximalFunN_eq_stopped_maximalFun]
    have hmono : Monotone (fun N x ↦ ENNReal.ofReal (F.maximalFunN N x) ^ p) := fun _ _ hMN x ↦
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (F.maximalFunN_mono x hMN)) hp.le
    rw [← lintegral_iSup (fun N ↦ (F.measurable_maximalFunN N).ennreal_ofReal.pow_const p) hmono]
    exact lintegral_congr fun x ↦ by
      rw [← ENNReal.iSup_rpow_of_pos hp, iSup_ofReal_maximalFunN_eq_maximalFun]
  have h1 := congrArg (· ^ (1 / p)) hr
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at h1
/-- Every finite-horizon stopped dyadic martingale $F^{(N)}$ belongs to $H_p(G)$ ($0 < p$). -/
theorem memHardy_stopped {p : ℝ} (hp : 0 < p) (N : ℕ) (F : DyadicMartingale) :
    (F.stopped N).MemHardy p := by
  have hmeas_N : Measurable[dyadicMeasurableSpace N] (F.maximalFunN N) :=
    measurable_dyadicMeasurableSpace_iff.mpr fun x y hy ↦
      Finset.sup'_congr nonempty_range_add_one rfl fun n hn ↦ by
        rw [F.const_on_dyadicCylinder n
          (dyadicCylinder_anti x (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hy)]
  obtain ⟨M, -, hM⟩ := exists_abs_le_of_measurable_dyadicMeasurableSpace hmeas_N
  refine (eLpNorm_mono_eNorm (F.stopped N).measurable_maximalFun.aestronglyMeasurable
    (g := fun _ ↦ ENNReal.ofReal M) fun x ↦ ?_).trans_lt ?_
  · change (F.stopped N).maximalFun x ≤ ENNReal.ofReal M
    rw [← ofReal_maximalFunN_eq_stopped_maximalFun]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x))
  · rw [eLpNorm_const' _ (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
    simp [ENNReal.ofReal_lt_top]
/-- $p$-subadditivity $\|F + G\|_{H_p}^p \le \|F\|_{H_p}^p + \|G\|_{H_p}^p$ for $0 < p \le 1$. -/
theorem hardyENNorm_add_rpow_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (F G : DyadicMartingale) :
    (F + G).hardyENNorm p ^ p ≤ F.hardyENNorm p ^ p + G.hardyENNorm p ^ p := by
  rw [hardyENNorm_rpow_eq_lintegral hp, hardyENNorm_rpow_eq_lintegral hp,
    hardyENNorm_rpow_eq_lintegral hp, ← lintegral_add_left (F.measurable_maximalFun.pow_const p)]
  exact lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (maximalFun_add_le F G x) hp.le).trans
    (ENNReal.rpow_add_le_add_rpow (F.maximalFun x) (G.maximalFun x) hp.le hp1)
/-- Closure of `MemHardy p` under addition for all $p \in \mathbb{R}$. -/
theorem MemHardy.add {p : ℝ} {F G : DyadicMartingale} (hF : F.MemHardy p) (hG : G.MemHardy p) :
    (F + G).MemHardy p := by
  rcases le_or_gt p 0 with hp0 | hp
  · simp [memHardy_iff, hardyENNorm_def, ENNReal.ofReal_eq_zero.mpr hp0,
      (F + G).measurable_maximalFun.aestronglyMeasurable]
  · rw [memHardy_iff] at hF hG ⊢
    have hm_sum : Measurable (fun x ↦ F.maximalFun x ^ p + G.maximalFun x ^ p) :=
      (F.measurable_maximalFun.pow_const p).add (G.measurable_maximalFun.pow_const p)
    have hsum_p : (F + G).hardyENNorm p ^ p < ⊤ := by
      rw [hardyENNorm_rpow_eq_lintegral hp]
      refine (lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (maximalFun_add_le F G x) hp.le).trans
        (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp.le)).trans_lt ?_
      rw [lintegral_const_mul _ hm_sum, lintegral_add_left (F.measurable_maximalFun.pow_const p),
        ← hardyENNorm_rpow_eq_lintegral hp, ← hardyENNorm_rpow_eq_lintegral hp]
      exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofNat_ne_top)
        (ENNReal.add_lt_top.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hp.le hF.ne,
          ENNReal.rpow_lt_top_of_nonneg hp.le hG.ne⟩)
    exact lt_top_iff_ne_top.mpr fun htop ↦ (htop ▸ ENNReal.top_rpow_of_pos hp ▸ hsum_p).false
/-- Closure of `MemHardy p` under real scalar multiplication. -/
theorem MemHardy.smul {p : ℝ} (c : ℝ) {F : DyadicMartingale} (hF : F.MemHardy p) :
    (c • F).MemHardy p := by
  rw [memHardy_iff, hardyENNorm_smul]; exact ENNReal.mul_lt_top (by simp) hF
/-- Every martingale level $F_n$ satisfies $\|F_n\|_{L^p(G, \mu)} \le \|F\|_{H_p}$. -/
theorem eLpNorm_level_le_hardyENNorm (p : ℝ) (n : ℕ) (F : DyadicMartingale) :
    eLpNorm (F n) (ENNReal.ofReal p) cantorMeasure ≤ F.hardyENNorm p :=
  eLpNorm_mono_eNorm (F.measurable n).aestronglyMeasurable fun x ↦ F.le_maximalFun n x

end DyadicMartingale

/-- Weak-$L^p$ quasinorm $\|g\|_{L^{p, \infty}} = \sup_{t > 0} t \, \mu(\{|g| > t\})^{1/p}$. -/
noncomputable def weakLpENNorm (p : ℝ) (g : CantorGroup → ℝ) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞) * cantorMeasure {x | (t : ℝ) < |g x|} ^ (1 / p)
/-- Real-valued weak-$L^p$ quasinorm $\|g\|_{L^{p, \infty}} \in \mathbb{R}$ on `CantorGroup`. -/
noncomputable def weakLpNorm (p : ℝ) (g : CantorGroup → ℝ) : ℝ := (weakLpENNorm p g).toReal
/-- Definitional formula for `weakLpENNorm`. -/
theorem weakLpENNorm_def (p : ℝ) (g : CantorGroup → ℝ) : weakLpENNorm p g =
    ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞) * cantorMeasure {x | (t : ℝ) < |g x|} ^ (1 / p) := by rfl
/-- Definitional formula for `weakLpNorm`. -/
theorem weakLpNorm_def (p : ℝ) (g : CantorGroup → ℝ) :
    weakLpNorm p g = (weakLpENNorm p g).toReal := by rfl
/-- Exact $p$-th power formula $\|g\|_{L^{p, \infty}}^p = \sup_{t > 0} t^p \mu(\{|g| > t\})$. -/
theorem weakLpENNorm_rpow_eq_iSup {p : ℝ} (hp : 0 < p) (g : CantorGroup → ℝ) :
    weakLpENNorm p g ^ p =
      ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞) ^ p * cantorMeasure {x | (t : ℝ) < |g x|} := by
  rw [weakLpENNorm_def, ENNReal.iSup_rpow_of_pos hp]; refine iSup_congr fun t ↦ ?_
  rw [ENNReal.iSup_rpow_of_pos hp]; exact iSup_congr fun _ ↦ by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
      ENNReal.rpow_one]
/-- Pointwise tail-measure bound $t^p \mu(\{|g| > t\}) \le \|g\|_{L^{p, \infty}}^p$ ($p, t > 0$). -/
theorem mul_cantorMeasure_lt_le_weakLpENNorm_rpow {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : 0 < t)
    (g : CantorGroup → ℝ) :
    ENNReal.ofReal (t ^ p) * cantorMeasure {x | t < |g x|} ≤ weakLpENNorm p g ^ p := by
  let t₀ : ℝ≥0 := ⟨t, ht.le⟩
  rw [weakLpENNorm_rpow_eq_iSup hp g, ← ENNReal.ofReal_rpow_of_pos ht,
    show ENNReal.ofReal t = (t₀ : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := t₀)]
  exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : 0 < s) ↦
    (s : ℝ≥0∞) ^ p * cantorMeasure {x | (s : ℝ) < |g x|}) t₀ ht
/-- Chebyshev–Markov embedding $\|g\|_{L^{p, \infty}} \le \|g\|_{L^p(G, \mu)}$ ($0 < p$). -/
theorem weakLpENNorm_le_eLpNorm {p : ℝ} (hp : 0 < p) {g : CantorGroup → ℝ}
    (hg : AEMeasurable g cantorMeasure) :
    weakLpENNorm p g ≤ eLpNorm g (ENNReal.ofReal p) cantorMeasure := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, weakLpENNorm_def]
  refine iSup₂_le fun t _ ↦ ?_
  have hsub : {x | (t : ℝ) < |g x|} ⊆ {x | (t : ℝ≥0∞) ^ p ≤ ‖g x‖ₑ ^ p} := fun x hx ↦ by
    change (t : ℝ≥0∞) ^ p ≤ ‖g x‖ₑ ^ p; rw [← ENNReal.ofReal_coe_nnreal, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (Set.mem_ofPred.mp hx).le) hp.le
  have hmarkov := (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
    (mul_meas_ge_le_lintegral₀ (hg.eNorm.pow_const p) ((t : ℝ≥0∞) ^ p))
  have hinv_nn : 0 ≤ 1 / p := one_div_nonneg.mpr hp.le
  exact (by rw [ENNReal.mul_rpow_of_nonneg _ _ hinv_nn, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] :
    (t : ℝ≥0∞) * _ = ((t : ℝ≥0∞) ^ p * _) ^ (1 / p)).trans_le (ENNReal.rpow_le_rpow hmarkov hinv_nn)
/-- Any bounded measurable function on $G$ has finite weak-$L^p$ quasinorm ($0 < p < \infty$). -/
theorem weakLpENNorm_lt_top_of_bdd {p : ℝ} (hp : 0 < p) {g : CantorGroup → ℝ} (hg : Measurable g)
    (hbdd : ∃ M, ∀ x, |g x| ≤ M) : weakLpENNorm p g < ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  exact (weakLpENNorm_le_eLpNorm hp hg.aemeasurable).trans_lt <|
    (MemLp.of_bound hg.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)).eLpNorm_lt_top

/-! ### 3. Martingale Walsh–Fourier Series, Commutation, and Abel Identity -/

namespace DyadicMartingale

/-- The $k$-th Walsh–Fourier coefficient $\widehat{F}(k) = \widehat{F_{|k| + 1}}(k)$ of $F$. -/
noncomputable def fourierCoeff (F : DyadicMartingale) (k : ℕ) : ℝ :=
  walshFourierCoeff (F (natHighBit k + 1)) k
/-- Definitional formula for `DyadicMartingale.fourierCoeff`. -/
theorem fourierCoeff_def (F : DyadicMartingale) (k : ℕ) :
    F.fourierCoeff k = walshFourierCoeff (F (natHighBit k + 1)) k := by rfl
private lemma walshFourierCoeff_level_eq_of_lt (F : DyadicMartingale) {k n m : ℕ}
    (hk : k < 2 ^ n) (hnm : n ≤ m) :
    walshFourierCoeff (F m) k = walshFourierCoeff (F n) k := by
  have heq := F.condExp_eq hnm; rw [dyadicCondExp_def] at heq
  rw [← heq, walshFourierCoeff_walshPartialSum, ite_eq_left hk]
/-- For every $n$ with $k < 2^n$, $\widehat{F}(k) = \widehat{F_n}(k)$. -/
theorem fourierCoeff_eq_of_lt (F : DyadicMartingale) {k n : ℕ} (h : k < 2 ^ n) :
    F.fourierCoeff k = walshFourierCoeff (F n) k := by
  rw [fourierCoeff_def, ← F.walshFourierCoeff_level_eq_of_lt (lt_two_pow_natHighBit_succ k)
    (le_max_right n (natHighBit k + 1)),
    F.walshFourierCoeff_level_eq_of_lt h (le_max_left n (natHighBit k + 1))]
/-- Stabilization limit $\widehat{F}(k) = \lim_{n \to \infty} \int_G F_n(x) w_k(x) \, d\mu(x)$. -/
theorem tendsto_integral_mul_walshPaley (F : DyadicMartingale) (k : ℕ) :
    Tendsto (fun n ↦ ∫ x, F n x * walshPaley k x ∂cantorMeasure) atTop
      (nhds (F.fourierCoeff k)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (natHighBit k + 1)] with n hn
  rw [← walshFourierCoeff_def]; exact F.fourierCoeff_eq_of_lt
    (lt_of_lt_of_le (lt_two_pow_natHighBit_succ k) (Nat.pow_le_pow_right two_pos hn))
/-- The Walsh–Fourier coefficients of `regular f` coincide with `walshFourierCoeff f`. -/
@[simp, grind =] theorem fourierCoeff_regular (f : CantorGroup → ℝ) (k : ℕ) :
    (regular f).fourierCoeff k = walshFourierCoeff f k := by
  rw [fourierCoeff_def, show (regular f) (natHighBit k + 1) =
      walshPartialSum (2 ^ (natHighBit k + 1)) f from rfl,
    walshFourierCoeff_walshPartialSum, ite_eq_left (lt_two_pow_natHighBit_succ k)]
/-- Additivity of `DyadicMartingale.fourierCoeff`. -/
theorem fourierCoeff_add (F G : DyadicMartingale) (k : ℕ) :
    (F + G).fourierCoeff k = F.fourierCoeff k + G.fourierCoeff k :=
  walshFourierCoeff_add (F.integrable _) (G.integrable _) k
/-- Scalar homogeneity of `DyadicMartingale.fourierCoeff`. -/
theorem fourierCoeff_smul (c : ℝ) (F : DyadicMartingale) (k : ℕ) :
    (c • F).fourierCoeff k = c * F.fourierCoeff k := walshFourierCoeff_smul c (F _) k
/-- Subtraction linearity of `DyadicMartingale.fourierCoeff`. -/
theorem fourierCoeff_sub (F G : DyadicMartingale) (k : ℕ) :
    (F - G).fourierCoeff k = F.fourierCoeff k - G.fourierCoeff k := by
  rw [sub_eq_add_neg, fourierCoeff_add, show -G = (-1 : ℝ) • G by ext; simp, fourierCoeff_smul]
  ring
/-- Walsh–Fourier coefficients of the constant martingale `const c`. -/
@[simp, grind =] theorem fourierCoeff_const (c : ℝ) (k : ℕ) :
    (const c).fourierCoeff k = if k = 0 then c else 0 := by
  rw [fourierCoeff_def, show (const c) (natHighBit k + 1) = fun _ ↦ c from rfl,
    walshFourierCoeff_def, integral_const_mul, integral_walshPaley]; split_ifs <;> ring

/-- The $m$-th Walsh–Fourier partial sum $(S_m F)(x) = \sum_{k=0}^{m-1} \widehat{F}(k) w_k(x)$. -/
noncomputable def partialSum (m : ℕ) (F : DyadicMartingale) (x : CantorGroup) : ℝ :=
  ∑ k ∈ Finset.range m, F.fourierCoeff k * walshPaley k x
/-- The $m$-th Walsh–Fejér mean $(\sigma_m F)(x) = m^{-1} \sum_{j=1}^m (S_j F)(x)$. -/
noncomputable def fejerMean (m : ℕ) (F : DyadicMartingale) (x : CantorGroup) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, F.partialSum j x
/-- Definitional formula for `DyadicMartingale.partialSum`. -/
theorem partialSum_def (m : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    F.partialSum m x = ∑ k ∈ Finset.range m, F.fourierCoeff k * walshPaley k x := by rfl
/-- Definitional formula for `DyadicMartingale.fejerMean`. -/
theorem fejerMean_def (m : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    F.fejerMean m x = (m : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 m, F.partialSum j x := by rfl
/-- The $0$-th partial sum $S_0 F$ vanishes identically. -/
@[simp, grind =] theorem partialSum_zero (F : DyadicMartingale) (x : CantorGroup) :
    F.partialSum 0 x = 0 := by simp [partialSum_def]
/-- The $0$-th Fejér mean $\sigma_0 F$ vanishes identically. -/
@[simp, grind =] theorem fejerMean_zero (F : DyadicMartingale) (x : CantorGroup) :
    F.fejerMean 0 x = 0 := by simp [fejerMean_def]
/-- For $m \le 2^N$, $S_m F$ coincides with the function partial sum $S_m(F_N)$. -/
theorem partialSum_eq_walshPartialSum_of_le {m N : ℕ} (hm : m ≤ 2 ^ N) (F : DyadicMartingale) :
    F.partialSum m = walshPartialSum m (F N) := by
  ext x; rw [partialSum_def, walshPartialSum_def]; exact Finset.sum_congr rfl fun _ hk ↦
    congrArg (· * _) (F.fourierCoeff_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hm))
/-- For $m \le 2^N$, $\sigma_m F$ coincides with the function Fejér mean $\sigma_m(F_N)$. -/
theorem fejerMean_eq_walshFejerMean_of_le {m N : ℕ} (hm : m ≤ 2 ^ N) (F : DyadicMartingale) :
    F.fejerMean m = walshFejerMean m (F N) := by
  ext x; rw [fejerMean_def, walshFejerMean_def]; exact congrArg (_ * ·)
    (Finset.sum_congr rfl fun _ hj ↦
      congrFun (F.partialSum_eq_walshPartialSum_of_le ((Finset.mem_Icc.mp hj).2.trans hm)) x)
/-- Partial sums of `regular f` coincide with `walshPartialSum m f`. -/
@[simp, grind =] theorem partialSum_regular (m : ℕ) (f : CantorGroup → ℝ) :
    (regular f).partialSum m = walshPartialSum m f := by
  ext x; simp [partialSum_def, walshPartialSum_def]
/-- Fejér means of `regular f` coincide with `walshFejerMean m f`. -/
@[simp, grind =] theorem fejerMean_regular (m : ℕ) (f : CantorGroup → ℝ) :
    (regular f).fejerMean m = walshFejerMean m f := by
  ext x; simp [fejerMean_def, walshFejerMean_def]
/-- Dyadic partial sums recover the martingale levels: $S_{2^N} F = F_N$. -/
@[simp, grind =] theorem partialSum_two_pow (N : ℕ) (F : DyadicMartingale) :
    F.partialSum (2 ^ N) = F N := by
  rw [F.partialSum_eq_walshPartialSum_of_le le_rfl, ← dyadicCondExp_def, F.condExp_eq le_rfl]
/-- Uniqueness of dyadic martingales from their Walsh–Fourier coefficients. -/
theorem ext_fourierCoeff {F G : DyadicMartingale}
    (h : ∀ k : ℕ, F.fourierCoeff k = G.fourierCoeff k) : F = G := by
  ext N x; rw [← F.partialSum_two_pow N, ← G.partialSum_two_pow N, partialSum_def, partialSum_def]
  simp_rw [h]
/-- For $m \le 2^N$, `F.partialSum m` is $\mathcal{F}_N$-measurable. -/
theorem measurable_dyadicMeasurableSpace_partialSum {m N : ℕ} (hm : m ≤ 2 ^ N)
    (F : DyadicMartingale) : Measurable[dyadicMeasurableSpace N] (F.partialSum m) :=
  Finset.measurable_sum _ fun _ hk ↦ measurable_const.mul
    (measurable_dyadicMeasurableSpace_walshPaley (lt_of_lt_of_le (Finset.mem_range.mp hk) hm))
/-- For $m \le 2^N$, `F.fejerMean m` is $\mathcal{F}_N$-measurable. -/
theorem measurable_dyadicMeasurableSpace_fejerMean {m N : ℕ} (hm : m ≤ 2 ^ N)
    (F : DyadicMartingale) : Measurable[dyadicMeasurableSpace N] (F.fejerMean m) :=
  measurable_const.mul <| Finset.measurable_sum _ fun _ hj ↦
    F.measurable_dyadicMeasurableSpace_partialSum ((Finset.mem_Icc.mp hj).2.trans hm)
/-- Borel measurability of `F.partialSum m` on `CantorGroup`. -/
@[fun_prop] theorem measurable_partialSum (m : ℕ) (F : DyadicMartingale) :
    Measurable (F.partialSum m) := measurable_of_measurable_dyadicMeasurableSpace
  (F.measurable_dyadicMeasurableSpace_partialSum Nat.lt_two_pow_self.le)
/-- Borel measurability of `F.fejerMean m` on `CantorGroup`. -/
@[fun_prop] theorem measurable_fejerMean (m : ℕ) (F : DyadicMartingale) :
    Measurable (F.fejerMean m) := measurable_of_measurable_dyadicMeasurableSpace
  (F.measurable_dyadicMeasurableSpace_fejerMean Nat.lt_two_pow_self.le)
/-- Bochner integrability of `F.partialSum m` under `cantorMeasure`. -/
theorem integrable_partialSum (m : ℕ) (F : DyadicMartingale) :
    Integrable (F.partialSum m) cantorMeasure := integrable_of_measurable_dyadicMeasurableSpace
  (F.measurable_dyadicMeasurableSpace_partialSum Nat.lt_two_pow_self.le)
/-- Bochner integrability of `F.fejerMean m` under `cantorMeasure`. -/
theorem integrable_fejerMean (m : ℕ) (F : DyadicMartingale) :
    Integrable (F.fejerMean m) cantorMeasure := integrable_of_measurable_dyadicMeasurableSpace
  (F.measurable_dyadicMeasurableSpace_fejerMean Nat.lt_two_pow_self.le)
/-- Additivity of `DyadicMartingale.partialSum`. -/
theorem partialSum_add (m : ℕ) (F G : DyadicMartingale) :
    (F + G).partialSum m = F.partialSum m + G.partialSum m := by
  ext x; simp [partialSum_def, fourierCoeff_add, add_mul, Finset.sum_add_distrib]
/-- Scalar homogeneity of `DyadicMartingale.partialSum`. -/
theorem partialSum_smul (m : ℕ) (c : ℝ) (F : DyadicMartingale) :
    (c • F).partialSum m = c • F.partialSum m := by
  ext x; simp [partialSum_def, fourierCoeff_smul, mul_assoc, Finset.mul_sum]
/-- Additivity of `DyadicMartingale.fejerMean`. -/
theorem fejerMean_add (m : ℕ) (F G : DyadicMartingale) :
    (F + G).fejerMean m = F.fejerMean m + G.fejerMean m := by
  ext x; simp [fejerMean_def, partialSum_add, Finset.sum_add_distrib, mul_add]
/-- Scalar homogeneity of `DyadicMartingale.fejerMean`. -/
theorem fejerMean_smul (m : ℕ) (c : ℝ) (F : DyadicMartingale) :
    (c • F).fejerMean m = c • F.fejerMean m := by
  ext x; simp only [fejerMean_def, Pi.smul_apply, smul_eq_mul, partialSum_smul, ← Finset.mul_sum]
  ring
/-- Conditional expectation commutation $E_N(S_m F) = S_{\min(m, 2^N)} F$. -/
theorem dyadicCondExp_partialSum_eq_min (N m : ℕ) (F : DyadicMartingale) :
    dyadicCondExp N (F.partialSum m) = F.partialSum (min m (2 ^ N)) := by
  have hmM : m ≤ 2 ^ max N m :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (le_max_right N m))
  ext x
  rw [F.partialSum_eq_walshPartialSum_of_le hmM, dyadicCondExp_def, walshPartialSum_walshPartialSum,
    min_comm, ← F.partialSum_eq_walshPartialSum_of_le ((min_le_left m (2 ^ N)).trans hmM)]
/-- Conditional expectation commutation $E_N(S_m F) = S_m(F_N)$. -/
theorem dyadicCondExp_partialSum (N m : ℕ) (F : DyadicMartingale) :
    dyadicCondExp N (F.partialSum m) = walshPartialSum m (F N) := by
  ext x; rw [dyadicCondExp_partialSum_eq_min,
    F.partialSum_eq_walshPartialSum_of_le (min_le_right m (2 ^ N))]
  conv_rhs => rw [← F.condExp_eq (le_rfl : N ≤ N), dyadicCondExp_def]
  rw [walshPartialSum_walshPartialSum]
/-- Conditional expectation commutation $E_N(\sigma_m F) = \sigma_m(F_N)$ for Fejér means. -/
theorem dyadicCondExp_fejerMean (N m : ℕ) (F : DyadicMartingale) :
    dyadicCondExp N (F.fejerMean m) = walshFejerMean m (F N) := by
  have hsum : ∀ s : Finset ℕ, dyadicCondExp N (fun x ↦ ∑ j ∈ s, F.partialSum j x) =
      fun x ↦ ∑ j ∈ s, dyadicCondExp N (F.partialSum j) x := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => exact dyadicCondExp_zero_left N
    | insert a s has ih =>
      rw [show (fun x ↦ ∑ j ∈ insert a s, F.partialSum j x) =
          F.partialSum a + fun x ↦ ∑ j ∈ s, F.partialSum j x by ext x; simp [Finset.sum_insert has],
        dyadicCondExp_add N (F.integrable_partialSum a)
          (integrable_finsetSum s fun j _ ↦ F.integrable_partialSum j), ih]
      ext x; simp [Finset.sum_insert has]
  rw [show F.fejerMean m = (m : ℝ)⁻¹ • fun x ↦ ∑ j ∈ Finset.Icc 1 m, F.partialSum j x from rfl,
    dyadicCondExp_smul, hsum]
  ext x; simp [walshFejerMean_def, F.dyadicCondExp_partialSum N]

end DyadicMartingale

/-- Dyadic Abel identity for $S_{2^N}(\sigma_m f)$ when $2^N < m$. -/
theorem walshPartialSum_two_pow_walshFejerMean {N m : ℕ} (hNm : 2 ^ N < m)
    (f : CantorGroup → ℝ) (x : CantorGroup) :
    walshPartialSum (2 ^ N) (walshFejerMean m f) x =
      (1 - (2 : ℝ) ^ N / m) * walshPartialSum (2 ^ N) f x +
        ((2 : ℝ) ^ N / m) * walshFejerMean (2 ^ N) f x := by
  simpa using walshPartialSum_walshFejerMean_of_le hNm.le f x

/-! ### 4. Differences, Predictability, Doob $(2, 2)$, Quadratic Variation, and Transforms -/

namespace DyadicMartingale

/-- The $n$-th martingale difference $d_n F$: $d_0 F = F_0$ and $d_{n+1} F = F_{n+1} - F_n$. -/
def diff (n : ℕ) (F : DyadicMartingale) (x : CantorGroup) : ℝ :=
  match n with | 0 => F 0 x | n + 1 => F (n + 1) x - F n x
/-- Definitional formula for `DyadicMartingale.diff`. -/
theorem diff_def (n : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    F.diff n x = match n with | 0 => F 0 x | n + 1 => F (n + 1) x - F n x := by rfl
/-- Initial martingale difference $d_0 F = F_0$. -/
@[simp, grind =] theorem diff_zero (F : DyadicMartingale) (x : CantorGroup) :
    F.diff 0 x = F 0 x := by rfl
/-- Step martingale difference $d_{n+1} F = F_{n+1} - F_n$. -/
@[simp, grind =] theorem diff_succ (n : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    F.diff (n + 1) x = F (n + 1) x - F n x := by rfl
/-- Each martingale difference $d_n F$ is $\mathcal{F}_n$-measurable. -/
theorem measurable_dyadicMeasurableSpace_diff (n : ℕ) (F : DyadicMartingale) :
    Measurable[dyadicMeasurableSpace n] (F.diff n) := by
  cases n with
  | zero => exact F.measurable_dyadic 0
  | succ n =>
    exact (F.measurable_dyadic (n + 1)).sub
      ((F.measurable_dyadic n).mono (dyadicMeasurableSpace_mono (Nat.le_succ n)) le_rfl)
/-- Borel measurability of `F.diff n` on `CantorGroup`. -/
@[fun_prop] theorem measurable_diff (n : ℕ) (F : DyadicMartingale) : Measurable (F.diff n) :=
  measurable_of_measurable_dyadicMeasurableSpace (F.measurable_dyadicMeasurableSpace_diff n)
/-- Bochner integrability of `F.diff n` under `cantorMeasure`. -/
theorem integrable_diff (n : ℕ) (F : DyadicMartingale) : Integrable (F.diff n) cantorMeasure :=
  integrable_of_measurable_dyadicMeasurableSpace (F.measurable_dyadicMeasurableSpace_diff n)
/-- Martingale difference property $E_n(d_{n+1} F) = 0$. -/
theorem dyadicCondExp_diff_succ (n : ℕ) (F : DyadicMartingale) :
    dyadicCondExp n (F.diff (n + 1)) = 0 := by
  change dyadicCondExp n (F (n + 1) - F n) = 0
  rw [dyadicCondExp_sub n (F.integrable (n + 1)) (F.integrable n),
    F.condExp_eq (Nat.le_succ n), F.condExp_eq le_rfl, sub_self]
/-- Telescoping sum $\sum_{n=0}^N d_n F(x) = F_N(x)$. -/
theorem sum_range_diff (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    ∑ n ∈ Finset.range (N + 1), F.diff n x = F N x := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, diff_succ, add_sub_cancel]
/-- Differences of the horizon-stopped martingale $F^{(N)}$. -/
theorem diff_stopped (N n : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    (F.stopped N).diff n x = if n ≤ N then F.diff n x else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    by_cases hle : n + 1 ≤ N
    · simp [hle, Nat.le_of_succ_le hle]
    · have hN : N ≤ n := by omega
      simp [hle, min_eq_right hN, min_eq_right (hN.trans (Nat.le_succ n))]
/-- Step differences of the stopping-time-stopped martingale $F^\tau$. -/
theorem diff_stoppedAt (τ : CantorGroup → ℕ∞) (hτ : IsDyadicStoppingTime τ)
    (F : DyadicMartingale) (n : ℕ) (x : CantorGroup) :
    (F.stoppedAt τ hτ).diff (n + 1) x = if (n : ℕ∞) < τ x then F.diff (n + 1) x else 0 := by
  rw [diff_succ, stoppedAt_apply, stoppedAt_apply, stoppedAt_succ_sub_eq_indicator]
  by_cases hlt : (n : ℕ∞) < τ x <;> simp [hlt]
private lemma add_cantorBitVec_mem_dyadicCylinder (n : ℕ) (x : CantorGroup) :
    x + cantorBitVec n ∈ dyadicCylinder n x :=
  mem_dyadicCylinder.mpr fun _ hj ↦ by simp [cantorBitVec_apply_of_ne hj.ne]
/-- Bit-flip antisymmetry $d_{n+1} F(x + e_n) = -d_{n+1} F(x)$ across dyadic sibling cylinders. -/
theorem diff_succ_add_cantorBitVec (n : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    F.diff (n + 1) (x + cantorBitVec n) = -F.diff (n + 1) x := by
  have hFn := F.const_on_dyadicCylinder n (add_cantorBitVec_mem_dyadicCylinder n x)
  have havg := F.setIntegral_dyadicCylinder_eq (Nat.le_succ n) x
  rw [cantorMeasure_real_dyadicCylinder, dyadicCylinder_succ_eq_union n x,
    setIntegral_union (disjoint_dyadicCylinder_succ n x)
      (measurableSet_dyadicCylinder (n + 1) (x + cantorBitVec n))
      (F.integrable (n + 1)).integrableOn (F.integrable (n + 1)).integrableOn,
    F.setIntegral_dyadicCylinder_eq le_rfl x,
    F.setIntegral_dyadicCylinder_eq le_rfl (x + cantorBitVec n),
    cantorMeasure_real_dyadicCylinder, cantorMeasure_real_dyadicCylinder, pow_succ] at havg
  have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ n := by positivity
  have htwo : F (n + 1) x + F (n + 1) (x + cantorBitVec n) = 2 * F n x :=
    mul_left_cancel₀ hpow_pos.ne' (by linarith)
  rw [diff_succ, diff_succ, hFn]; linarith
/-- Dyadic predictability: $|d_{n+1} F|$ is $\mathcal{F}_n$-measurable for all $n$. -/
theorem measurable_dyadicMeasurableSpace_abs_diff_succ (n : ℕ) (F : DyadicMartingale) :
    Measurable[dyadicMeasurableSpace n] (fun x ↦ |F.diff (n + 1) x|) :=
  measurable_dyadicMeasurableSpace_iff.mpr fun x y hy ↦ by
    rcases dyadicCylinder_succ_eq_union n x ▸ hy with hy1 | hy2
    · rw [measurable_dyadicMeasurableSpace_iff.mp
        (F.measurable_dyadicMeasurableSpace_diff (n + 1)) x y hy1]
    · rw [measurable_dyadicMeasurableSpace_iff.mp
        (F.measurable_dyadicMeasurableSpace_diff (n + 1)) (x + cantorBitVec n) y hy2,
        F.diff_succ_add_cantorBitVec n x, abs_neg]
private lemma integral_mul_diff_succ_of_measurable {k : ℕ} {g : CantorGroup → ℝ}
    (hg : Measurable[dyadicMeasurableSpace k] g) (F : DyadicMartingale) :
    ∫ x, g x * F.diff (k + 1) x ∂cantorMeasure = 0 := by
  have hshift := integral_add_right_cantorMeasure (cantorBitVec k) (fun x ↦ g x * F.diff (k + 1) x)
  have hcongr : (fun x ↦ g (x + cantorBitVec k) * F.diff (k + 1) (x + cantorBitVec k)) =
      fun x ↦ -(g x * F.diff (k + 1) x) := funext fun x ↦ by
    rw [measurable_dyadicMeasurableSpace_iff.mp hg x (x + cantorBitVec k)
      (add_cantorBitVec_mem_dyadicCylinder k x), F.diff_succ_add_cantorBitVec k x, mul_neg]
  rw [hcongr, integral_neg] at hshift; linarith
/-- Pairwise $L^2(G, \mu)$ orthogonality $\int_G d_m F \cdot d_n F \, d\mu = 0$ ($m \ne n$). -/
theorem integral_diff_mul_diff_of_ne (F : DyadicMartingale) {m n : ℕ} (hmn : m ≠ n) :
    ∫ x, F.diff m x * F.diff n x ∂cantorMeasure = 0 := by
  wlog hlt : m < n generalizing m n
  · simp_rw [mul_comm (F.diff m _)]; exact this hmn.symm (by omega)
  · cases n with
    | zero => omega
    | succ k =>
      exact integral_mul_diff_succ_of_measurable ((F.measurable_dyadicMeasurableSpace_diff m).mono
        (dyadicMeasurableSpace_mono (Nat.lt_succ_iff.mp hlt)) le_rfl) F
private lemma integrable_sq_of_measurable_dyadic {n : ℕ} {f : CantorGroup → ℝ}
    (hf : Measurable[dyadicMeasurableSpace n] f) :
    Integrable (fun x ↦ (f x) ^ 2) cantorMeasure :=
  integrable_of_measurable_dyadicMeasurableSpace (hf.pow_const 2)
/-- Pythagorean $L^2$ identity $\int_G F_N^2 \, d\mu = \sum_{n=0}^N \int_G (d_n F)^2 \, d\mu$. -/
theorem integral_sq_eq_sum_integral_diff_sq (N : ℕ) (F : DyadicMartingale) :
    ∫ x, (F N x) ^ 2 ∂cantorMeasure =
      ∑ n ∈ Finset.range (N + 1), ∫ x, (F.diff n x) ^ 2 ∂cantorMeasure := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hpt : (fun x ↦ (F (N + 1) x) ^ 2) = fun x ↦
        ((F N x) ^ 2 + 2 * (F N x * F.diff (N + 1) x)) + (F.diff (N + 1) x) ^ 2 := by
      ext x; rw [diff_succ]; ring
    have hint_FN2 := integrable_sq_of_measurable_dyadic (F.measurable_dyadic N)
    have hint_cross : Integrable (fun x ↦ 2 * (F N x * F.diff (N + 1) x)) cantorMeasure :=
      (integrable_of_measurable_dyadicMeasurableSpace (((F.measurable_dyadic N).mono
        (dyadicMeasurableSpace_mono (Nat.le_succ N)) le_rfl).mul
        (F.measurable_dyadicMeasurableSpace_diff (N + 1)))).const_mul 2
    have hint_d2 := integrable_sq_of_measurable_dyadic
      (F.measurable_dyadicMeasurableSpace_diff (N + 1))
    rw [hpt, integral_add (hint_FN2.fun_add hint_cross) hint_d2, integral_add hint_FN2 hint_cross,
      integral_const_mul, integral_mul_diff_succ_of_measurable (F.measurable_dyadic N) F,
      mul_zero, add_zero, ih, ← Finset.sum_range_succ]
/-- Doob's weak-$(2, 2)$ maximal inequality $t^2 \mu(\{F^{(N)*} > t\}) \le \int_G F_N^2 \, d\mu$. -/
theorem mul_cantorMeasure_lt_maximalFunN_le_integral_sq (N : ℕ) (F : DyadicMartingale)
    {t : ℝ} (ht : 0 < t) :
    t ^ 2 * cantorMeasure.real {x | t < F.maximalFunN N x} ≤
      ∫ x, (F N x) ^ 2 ∂cantorMeasure := by
  classical
  let κ : CantorGroup → ℕ∞ := fun x ↦
    if h : ∃ n ≤ N, t < |F n x| then (Nat.find h : ℕ∞) else ⊤
  have hκ : IsDyadicStoppingTime κ := fun n ↦
    measurableSet_dyadicMeasurableSpace_iff.mpr fun x hx y hy ↦ by
      have hFn_eq : ∀ m ≤ n, F m y = F m x := fun m hm ↦
        F.const_on_dyadicCylinder m (dyadicCylinder_anti x hm hy)
      by_cases hex : ∃ m ≤ N, t < |F m x|
      · have hfind_eq : Nat.find hex = n := ENat.natCast_inj.mp (by simpa [κ, hex] using hx)
        obtain ⟨hnN, htn⟩ := hfind_eq ▸ Nat.find_spec hex
        have hexy : ∃ m ≤ N, t < |F m y| := ⟨n, hnN, by rwa [hFn_eq n le_rfl]⟩
        have hle_n : Nat.find hexy ≤ n := Nat.find_min' hexy ⟨hnN, by rwa [hFn_eq n le_rfl]⟩
        have hge_n : n ≤ Nat.find hexy := by
          by_contra! hlt
          have hspec := Nat.find_spec hexy; rw [hFn_eq _ hlt.le] at hspec
          exact Nat.find_min hex (hfind_eq.symm ▸ hlt) hspec
        simp [κ, hexy, le_antisymm hle_n hge_n]
      · simp [κ, hex] at hx
  let M := F.stoppedAt κ hκ
  let E : Set CantorGroup := {x | t < F.maximalFunN N x}
  have hpt_E : ∀ x ∈ E, t ^ 2 ≤ (M N x) ^ 2 := fun x hx ↦ by
    have hx' : t < (Finset.range (N + 1)).sup' nonempty_range_add_one (fun n ↦ |F n x|) := by
      simpa [E, maximalFunN_def] using hx
    obtain ⟨n₀, hn₀, htn₀⟩ := (Finset.lt_sup'_iff nonempty_range_add_one).mp hx'
    have hex : ∃ n ≤ N, t < |F n x| := ⟨n₀, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₀), htn₀⟩
    obtain ⟨hkN, htk⟩ := Nat.find_spec hex
    have hMN : M N x = F (Nat.find hex) x := by simp [M, κ, hex]
    exact sq_le_sq.mpr (by rw [abs_of_pos ht, hMN]; exact htk.le)
  have hint_M2 := integrable_sq_of_measurable_dyadic (M.measurable_dyadic N)
  calc t ^ 2 * cantorMeasure.real E
      = ∫ _ in E, t ^ 2 ∂cantorMeasure := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in E, (M N x) ^ 2 ∂cantorMeasure :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _)) hint_M2.integrableOn
          (measurableSet_lt measurable_const (F.measurable_maximalFunN N)) hpt_E
    _ ≤ ∫ x, (M N x) ^ 2 ∂cantorMeasure := by
        conv_rhs => rw [← setIntegral_univ]
        exact setIntegral_mono_set hint_M2.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
    _ = ∑ n ∈ Finset.range (N + 1), ∫ x, (M.diff n x) ^ 2 ∂cantorMeasure :=
        M.integral_sq_eq_sum_integral_diff_sq N
    _ ≤ ∑ n ∈ Finset.range (N + 1), ∫ x, (F.diff n x) ^ 2 ∂cantorMeasure :=
        Finset.sum_le_sum fun n _ ↦ integral_mono
          (integrable_sq_of_measurable_dyadic (M.measurable_dyadicMeasurableSpace_diff n))
          (integrable_sq_of_measurable_dyadic (F.measurable_dyadicMeasurableSpace_diff n))
          fun x ↦ by
            cases n with
            | zero => simp [M]
            | succ n => rw [diff_stoppedAt]; split_ifs <;> simp [sq_nonneg]
    _ = ∫ x, (F N x) ^ 2 ∂cantorMeasure := (F.integral_sq_eq_sum_integral_diff_sq N).symm

/-- Truncated quadratic variation $S_N(F)(x) = \bigl(\sum_{n=0}^N (d_n F(x))^2\bigr)^{1/2}$. -/
noncomputable def quadVarN (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) : ℝ :=
  Real.sqrt (∑ n ∈ Finset.range (N + 1), (F.diff n x) ^ 2)
/-- Full quadratic variation $S(F)(x) = \bigl(\sum_{n=0}^\infty (d_n F(x))^2\bigr)^{1/2}$. -/
noncomputable def quadVar (F : DyadicMartingale) (x : CantorGroup) : ℝ≥0∞ :=
  (∑' n : ℕ, ENNReal.ofReal ((F.diff n x) ^ 2)) ^ (1 / 2 : ℝ)
/-- Definitional formula for `DyadicMartingale.quadVarN`. -/
theorem quadVarN_def (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    F.quadVarN N x = Real.sqrt (∑ n ∈ Finset.range (N + 1), (F.diff n x) ^ 2) := by rfl
/-- Definitional formula for `DyadicMartingale.quadVar`. -/
theorem quadVar_def (F : DyadicMartingale) (x : CantorGroup) :
    F.quadVar x = (∑' n : ℕ, ENNReal.ofReal ((F.diff n x) ^ 2)) ^ (1 / 2 : ℝ) := by rfl
/-- Pointwise nonnegativity of `quadVarN`. -/
theorem quadVarN_nonneg (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    0 ≤ F.quadVarN N x := Real.sqrt_nonneg _
/-- Squaring `F.quadVarN N x` recovers $\sum_{n=0}^N (d_n F(x))^2$. -/
theorem quadVarN_sq (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    (F.quadVarN N x) ^ 2 = ∑ n ∈ Finset.range (N + 1), (F.diff n x) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- Dyadic predictability: $S_{n+1}(F)$ is $\mathcal{F}_n$-measurable for all $n \in \mathbb{N}$. -/
theorem measurable_dyadicMeasurableSpace_quadVarN_succ (n : ℕ) (F : DyadicMartingale) :
    Measurable[dyadicMeasurableSpace n] (F.quadVarN (n + 1)) := by
  rw [show F.quadVarN (n + 1) = fun x ↦ Real.sqrt
      ((∑ k ∈ Finset.range (n + 1), (F.diff k x) ^ 2) + |F.diff (n + 1) x| ^ 2) by
    ext x; rw [quadVarN_def, Finset.sum_range_succ, sq_abs]]
  refine Real.continuous_sqrt.measurable.comp ((Finset.measurable_sum _ fun k hk ↦ ?_).add
    ((F.measurable_dyadicMeasurableSpace_abs_diff_succ n).pow_const 2))
  exact ((F.measurable_dyadicMeasurableSpace_diff k).mono
    (dyadicMeasurableSpace_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) le_rfl).pow_const 2
/-- Borel measurability of `F.quadVarN N` on `CantorGroup`. -/
@[fun_prop] theorem measurable_quadVarN (N : ℕ) (F : DyadicMartingale) :
    Measurable (F.quadVarN N) := Real.continuous_sqrt.measurable.comp <|
  Finset.measurable_sum _ fun n _ ↦ (F.measurable_diff n).pow_const 2
/-- `ENNReal.ofReal (F.quadVarN N x)` coincides with `(F.stopped N).quadVar x`. -/
theorem ofReal_quadVarN_eq_stopped_quadVar (N : ℕ) (F : DyadicMartingale) (x : CantorGroup) :
    ENNReal.ofReal (F.quadVarN N x) = (F.stopped N).quadVar x := by
  have hsum : ∑' n : ℕ, ENNReal.ofReal (((F.stopped N).diff n x) ^ 2) =
      ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal ((F.diff n x) ^ 2) := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · exact Finset.sum_congr rfl fun n hn ↦ by
        rw [diff_stopped, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    · intro n hn
      simp [diff_stopped, show ¬ n ≤ N from fun hle ↦ hn (Finset.mem_range.mpr (by omega))]
  rw [quadVar_def, hsum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), quadVarN_def,
    Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)]
/-- Monotone supremum $\sup_{N \in \mathbb{N}} S_N(F)(x) = S(F)(x)$ in `ℝ≥0∞`. -/
theorem iSup_ofReal_quadVarN_eq_quadVar (F : DyadicMartingale) (x : CantorGroup) :
    (⨆ N : ℕ, ENNReal.ofReal (F.quadVarN N x)) = F.quadVar x := by
  have htsum : ∑' n : ℕ, ENNReal.ofReal ((F.diff n x) ^ 2) =
      ⨆ N : ℕ, ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal ((F.diff n x) ^ 2) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun N ↦ le_iSup
      (fun k ↦ ∑ n ∈ Finset.range k, ENNReal.ofReal ((F.diff n x) ^ 2)) (N + 1))
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ k))).trans
      (le_iSup (fun N ↦ ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal ((F.diff n x) ^ 2)) k)
  rw [quadVar_def, htsum, ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine iSup_congr fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _), quadVarN_def, Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)]
/-- Borel measurability of `F.quadVar` on `CantorGroup`. -/
@[fun_prop] theorem measurable_quadVar (F : DyadicMartingale) : Measurable F.quadVar := by
  rw [show F.quadVar = fun x ↦ ⨆ N : ℕ, ENNReal.ofReal (F.quadVarN N x) from
    funext (fun x ↦ (F.iSup_ofReal_quadVarN_eq_quadVar x).symm)]
  exact Measurable.iSup fun N ↦ (F.measurable_quadVarN N).ennreal_ofReal
/-- Isometric $L^2(G, \mu)$ identity $\int_G S_N(F)^2 \, d\mu = \int_G F_N^2 \, d\mu$. -/
theorem integral_quadVarN_sq_eq_integral_sq (N : ℕ) (F : DyadicMartingale) :
    ∫ x, (F.quadVarN N x) ^ 2 ∂cantorMeasure = ∫ x, (F N x) ^ 2 ∂cantorMeasure := by
  simp_rw [quadVarN_sq]
  rw [integral_finsetSum _ (fun n _ ↦
      integrable_sq_of_measurable_dyadic (F.measurable_dyadicMeasurableSpace_diff n)),
    ← F.integral_sq_eq_sum_integral_diff_sq N]

private lemma measurable_conjTransform_aux (t : CantorGroup) (F : DyadicMartingale) (N : ℕ) :
    Measurable[dyadicMeasurableSpace N]
      (fun x ↦ ∑ n ∈ Finset.range (N + 1), walshRademacher n t * F.diff n x) :=
  Finset.measurable_sum _ fun n hn ↦ measurable_const.mul <|
    (F.measurable_dyadicMeasurableSpace_diff n).mono
      (dyadicMeasurableSpace_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))) le_rfl
/-- Conjugate martingale transform $\widetilde{F^{(t)}}_N(x) = \sum_{n=0}^N r_n(t) d_n F(x)$. -/
noncomputable def conjTransform (t : CantorGroup) (F : DyadicMartingale) : DyadicMartingale where
  toSeq N x := ∑ n ∈ Finset.range (N + 1), walshRademacher n t * F.diff n x
  measurable_level := measurable_conjTransform_aux t F
  condExp_eq := condExp_eq_of_succ (measurable_conjTransform_aux t F) fun N ↦ by
    have hstep : (fun x ↦ ∑ n ∈ Finset.range (N + 2), walshRademacher n t * F.diff n x) =
        (fun x ↦ ∑ n ∈ Finset.range (N + 1), walshRademacher n t * F.diff n x) +
          walshRademacher (N + 1) t • F.diff (N + 1) := by ext x; simp [Finset.sum_range_succ]
    have hmeas_N := measurable_conjTransform_aux t F N
    rw [hstep, dyadicCondExp_add N (integrable_of_measurable_dyadicMeasurableSpace hmeas_N)
        ((F.integrable_diff (N + 1)).smul _),
      dyadicCondExp_eq_self_of_measurable hmeas_N, dyadicCondExp_smul,
      F.dyadicCondExp_diff_succ N, smul_zero, add_zero]
/-- Evaluation of `DyadicMartingale.conjTransform`. -/
@[simp, grind =] theorem conjTransform_apply (t : CantorGroup) (F : DyadicMartingale) (N : ℕ)
    (x : CantorGroup) :
    F.conjTransform t N x = ∑ n ∈ Finset.range (N + 1), walshRademacher n t * F.diff n x := by rfl
/-- Martingale differences $d_n(\widetilde{F^{(t)}})(x) = r_n(t) \, d_n F(x)$. -/
@[simp, grind =] theorem diff_conjTransform (t : CantorGroup) (F : DyadicMartingale) (n : ℕ)
    (x : CantorGroup) : (F.conjTransform t).diff n x = walshRademacher n t * F.diff n x := by
  cases n with | zero => simp | succ n => simp [Finset.sum_range_succ]
/-- At $t = 0 \in G$, the conjugate transform is the identity $\widetilde{F^{(0)}} = F$. -/
@[simp, grind =] theorem conjTransform_zero (F : DyadicMartingale) : F.conjTransform 0 = F := by
  ext N x; simp [F.sum_range_diff N x]
/-- Pointwise invariance of truncated quadratic variation under `conjTransform`. -/
@[simp, grind =] theorem quadVarN_conjTransform (t : CantorGroup) (N : ℕ) (F : DyadicMartingale)
    (x : CantorGroup) : (F.conjTransform t).quadVarN N x = F.quadVarN N x := by
  simp only [quadVarN_def, diff_conjTransform, mul_pow, walshRademacher_sq, one_mul]
/-- Pointwise invariance of full quadratic variation under `conjTransform`. -/
@[simp, grind =] theorem quadVar_conjTransform (t : CantorGroup) (F : DyadicMartingale)
    (x : CantorGroup) : (F.conjTransform t).quadVar x = F.quadVar x := by
  simp only [quadVar_def, diff_conjTransform, mul_pow, walshRademacher_sq, one_mul]
/-- $0$-th Walsh–Fourier coefficient of `F.conjTransform t`. -/
theorem fourierCoeff_conjTransform_zero (t : CantorGroup) (F : DyadicMartingale) :
    (F.conjTransform t).fourierCoeff 0 = walshRademacher 0 t * F.fourierCoeff 0 := by
  rw [(F.conjTransform t).fourierCoeff_eq_of_lt (n := 0) one_pos,
    F.fourierCoeff_eq_of_lt (n := 0) one_pos,
    show (F.conjTransform t) 0 = walshRademacher 0 t • F 0 by ext x; simp, walshFourierCoeff_smul]
private lemma walshFourierCoeff_eq_zero_of_measurable_dyadic {s k : ℕ} (hsk : 2 ^ s ≤ k)
    {g : CantorGroup → ℝ} (hg : Measurable[dyadicMeasurableSpace s] g) :
    walshFourierCoeff g k = 0 := by
  have heq := dyadicCondExp_eq_self_of_measurable hg; rw [dyadicCondExp_def] at heq
  rw [← heq, walshFourierCoeff_walshPartialSum, ite_eq_right (not_lt.mpr hsk)]
/-- Positive-frequency multiplier formula $\widehat{\widetilde{F^{(t)}}}(k) = r_{|k| + 1}(t)
\widehat{F}(k)$ ($k > 0$). -/
theorem fourierCoeff_conjTransform_of_pos (t : CantorGroup) (F : DyadicMartingale) {k : ℕ}
    (hk : 0 < k) :
    (F.conjTransform t).fourierCoeff k = walshRademacher (natHighBit k + 1) t * F.fourierCoeff k :=
  by
  let s := natHighBit k; have hsk : 2 ^ s ≤ k := two_pow_natHighBit_le hk
  have hstep : (F.conjTransform t) (s + 1) =
      (F.conjTransform t) s + walshRademacher (s + 1) t • (F (s + 1) - F s) := by
    ext x; simp [conjTransform_apply, Finset.sum_range_succ, s]
  rw [fourierCoeff_def, fourierCoeff_def, show natHighBit k = s from rfl, hstep,
    walshFourierCoeff_add ((F.conjTransform t).integrable s)
      (((F.integrable (s + 1)).sub (F.integrable s)).smul _),
    walshFourierCoeff_eq_zero_of_measurable_dyadic hsk ((F.conjTransform t).measurable_dyadic s),
    zero_add, walshFourierCoeff_smul, sub_eq_add_neg,
    walshFourierCoeff_add (F.integrable (s + 1)) (F.integrable s).neg,
    show -F s = (-1 : ℝ) • F s by ext; simp, walshFourierCoeff_smul,
    walshFourierCoeff_eq_zero_of_measurable_dyadic hsk (F.measurable_dyadic s)]; ring
private lemma walshFourierCoeff_fejerMean (m : ℕ) (M : DyadicMartingale) (k : ℕ) :
    walshFourierCoeff (M.fejerMean m) k =
      if k < m then (1 - (k : ℝ) / m) * M.fourierCoeff k else 0 := by
  have hm : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  rw [M.fejerMean_eq_walshFejerMean_of_le hm, walshFourierCoeff_walshFejerMean]
  by_cases hkm : k < m
  · rw [ite_eq_left hkm, ite_eq_left hkm, M.fourierCoeff_eq_of_lt (lt_of_lt_of_le hkm hm)]
  · simp [hkm]
/-- Commutation $\widetilde{(\mathrm{regular}(\sigma_m F))^{(t)}} =
\mathrm{regular}(\sigma_m(\widetilde{F^{(t)}}))$. -/
theorem conjTransform_regular_fejerMean (t : CantorGroup) (m : ℕ) (F : DyadicMartingale) :
    (regular (F.fejerMean m)).conjTransform t = regular ((F.conjTransform t).fejerMean m) := by
  refine ext_fourierCoeff fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [fourierCoeff_conjTransform_zero, fourierCoeff_regular, fourierCoeff_regular,
      walshFourierCoeff_fejerMean, walshFourierCoeff_fejerMean, fourierCoeff_conjTransform_zero]
    split_ifs <;> ring
  · rw [fourierCoeff_conjTransform_of_pos t _ (Nat.pos_of_ne_zero hk0), fourierCoeff_regular,
      fourierCoeff_regular, walshFourierCoeff_fejerMean, walshFourierCoeff_fejerMean,
      fourierCoeff_conjTransform_of_pos t F (Nat.pos_of_ne_zero hk0)]
    split_ifs <;> ring
/-- For $m \le 2^N$, level $N$ of $\widetilde{(\mathrm{regular}(\sigma_m F))^{(t)}}$ equals
$\sigma_m(\widetilde{F^{(t)}})$. -/
theorem conjTransform_regular_fejerMean_apply_of_le (t : CantorGroup) {m N : ℕ} (hm : m ≤ 2 ^ N)
    (F : DyadicMartingale) :
    (regular (F.fejerMean m)).conjTransform t N = (F.conjTransform t).fejerMean m := by
  rw [conjTransform_regular_fejerMean]
  exact dyadicCondExp_eq_self_of_measurable
    ((F.conjTransform t).measurable_dyadicMeasurableSpace_fejerMean hm)

end DyadicMartingale

end MeasureTheory

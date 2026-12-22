module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Three-Dimensional Incompressible Navier–Stokes Weak Solutions, Regular Points, and Scaling

Foundational geometric, differential-operator, variational, regularity, and parabolic-scaling
definitions and core properties for $\partial_t u - \Delta u + (u \cdot \nabla) u + \nabla \pi = 0$,
$\mathrm{div}\, u = 0$ on $\mathbb{R}^3$, bridged to `TauCeti.HasWeakFDerivOn` and `TauCeti.W1p`.

## Main declarations
* `euclidBall`, `parabolicCyl`, `closedTopParabolicCyl`, `parabolicPointScale`, `translateSpacetime`
* `spatialDiv`, `vecCurl`, `spatialConvection`, `couetteSpacetimeVel`, `sliceDirichletIntegral`
* `HasWeakVelGradOn`, `hasWeakVelGradOn_iff_hasWeakFDerivOn`, `exists_w1p_of_hasWeakVelGradOn`
* `IsDistributionalDivFreeOn`, `IsDistributionalCurlFreeOn`, `IsLerayHopfWeakSolution`,
  `IsSuitableWeakSolutionOn`, `IsAncientSuitableWeakSolution`, `IsRegularPointAt`, `IsSmoothOnSlab`
* `rescaleVel`, `rescalePress`, `scaledEnergyA`, `scaledL3VelC`, `scaledPressureD`,
  `scaledDirichletE`

## Source correspondence
* `sec:ins-defs` — module overview and conventions.
* `def:ins-parabolic-cylinders` — `Vec3`, `Spacetime3`, `VelGrad3`, `euclidBall`, `parabolicCyl`,
  `closedTopParabolicCyl`, `closedTopSlab`, `parabolicPointScale`, `translateSpacetime`, rescalings.
* `lem:ins-cylinder-inclusion` — cylinder openness, measurability, finite volume, monotonicity,
  containment, translation/dilation preimages and images, and rescaling semigroup laws.
* `def:ins-differential-operators` — `velGradNormSq`, `velGradPairing`, `convPairing`,
  `spatialVelGrad`, `timeDerivSpacetime`, `spatialDiv`, `vecCurl`, `spatialConvection`, Couette.
* `def:ins-suitable-weak-solution` — `HasWeakVelGradOn`, `TauCeti` bridges,
  `sliceDirichletIntegral`, `IsDistributionalDivFreeOn`, `IsDistributionalCurlFreeOn`, suitability.
* `def:ins-regular-point` — `IsRegularPointAt`, `HasSpatialSmoothRepOnSlab`, `IsSmoothOnSlab`.
* `def:ins-scaled-functionals` — `HasSliceL2BoundOn`, `scaledEnergyA`, `scaledL3VelC`,
  `scaledPressureD`, `scaledDirichletE`, and origin specializations.
* `prop:ins-scaled-functional-api` — `scaledEnergyA_nonneg`, `scaledEnergyA_le_iff`,
  `ae_setIntegral_ball_norm_sq_le_scaledEnergyA`, `scaledDirichletE_eq_of_hasWeakVelGradOn`.

## References

* Yuhang Wang, Guiyu Cao, Liang Pan, *Multiple-GPU accelerated high-order gas-kinetic scheme for
  direct numerical simulation of compressible turbulence*, arXiv:2207.01173 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
namespace IncompressibleNavierStokes
open EuclideanSpace MeasureTheory Metric Set Filter TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Laplacian RealInnerProductSpace Topology
/-! ### Parabolic cylinders and space-time transformations -/
/-- Three-dimensional Euclidean space $\mathbb{R}^3$ equipped with the $L^2$ inner-product norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Three-dimensional Euclidean space-time $\mathbb{R}^3 \times \mathbb{R}$ of pairs $(x, t)$. -/
abbrev Spacetime3 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- Spatial $3 \times 3$ velocity-gradient array. -/
abbrev VelGrad3 : Type := Fin 3 → Fin 3 → ℝ
section Cylinders
variable (z₀ z₁ z₂ : Spacetime3) (r lam mu : ℝ) (z : Spacetime3)
/-- Open Euclidean ball $B(x_0, r) = \{x \in \mathbb{R}^3 \mid \|x - x_0\| < r\}$. -/
def euclidBall (x₀ : Vec3) (r : ℝ) : Set Vec3 := ball x₀ r

@[simp, grind =] lemma mem_euclidBall_iff {x₀ x : Vec3} {r : ℝ} :
    x ∈ euclidBall x₀ r ↔ dist x x₀ < r := Iff.rfl

lemma euclidBall_def (x₀ : Vec3) (r : ℝ) : euclidBall x₀ r = ball x₀ r := rfl

/-- Open Euclidean ball $B_r = B(0, r)$ centered at the spatial origin in $\mathbb{R}^3$. -/
def unitBall : Set Vec3 := euclidBall 0 r

@[simp, grind =] lemma mem_unitBall_iff {x : Vec3} {r : ℝ} : x ∈ unitBall r ↔ ‖x‖ < r := by
  simp [unitBall, euclidBall]

lemma unitBall_def : unitBall r = euclidBall 0 r := rfl

/-- Open backward parabolic cylinder $Q(z_0, r) = B(x_0, r) \times (t_0 - r^2, t_0)$. -/
def parabolicCyl : Set Spacetime3 := ball z₀.1 r ×ˢ Ioo (z₀.2 - r ^ 2) z₀.2

@[simp, grind =] lemma mem_parabolicCyl_iff {z₀ z : Spacetime3} {r : ℝ} :
    z ∈ parabolicCyl z₀ r ↔ dist z.1 z₀.1 < r ∧ z₀.2 - r ^ 2 < z.2 ∧ z.2 < z₀.2 := by
  simp [parabolicCyl]

lemma parabolicCyl_def : parabolicCyl z₀ r = ball z₀.1 r ×ˢ Ioo (z₀.2 - r ^ 2) z₀.2 := rfl

/-- Open backward parabolic cylinder $Q_r = B(0, r) \times (-r^2, 0)$ at the space-time origin. -/
def unitParabolicCyl : Set Spacetime3 := parabolicCyl (0, 0) r

@[simp, grind =] lemma mem_unitParabolicCyl_iff {z : Spacetime3} {r : ℝ} :
    z ∈ unitParabolicCyl r ↔ ‖z.1‖ < r ∧ -(r ^ 2) < z.2 ∧ z.2 < 0 := by
  simp [unitParabolicCyl, parabolicCyl]

lemma unitParabolicCyl_def : unitParabolicCyl r = parabolicCyl (0, 0) r := rfl

/-- Top-closed backward cylinder $\widehat{Q}(z_0, r) = B(x_0, r) \times (t_0 - r^2, t_0]$. -/
def closedTopParabolicCyl : Set Spacetime3 := ball z₀.1 r ×ˢ Ioc (z₀.2 - r ^ 2) z₀.2

@[simp, grind =] lemma mem_closedTopParabolicCyl_iff {z₀ z : Spacetime3} {r : ℝ} :
    z ∈ closedTopParabolicCyl z₀ r ↔ dist z.1 z₀.1 < r ∧ z₀.2 - r ^ 2 < z.2 ∧ z.2 ≤ z₀.2 := by
  simp [closedTopParabolicCyl]

lemma closedTopParabolicCyl_def :
    closedTopParabolicCyl z₀ r = ball z₀.1 r ×ˢ Ioc (z₀.2 - r ^ 2) z₀.2 := rfl

/-- Top-closed space-time slab $\mathbb{R}^3 \times (0, T]$ including the terminal slice $t = T$. -/
def closedTopSlab (T : ℝ) : Set Spacetime3 := univ ×ˢ Ioc 0 T

@[simp, grind =] lemma mem_closedTopSlab_iff {z : Spacetime3} {T : ℝ} :
    z ∈ closedTopSlab T ↔ 0 < z.2 ∧ z.2 ≤ T := by simp [closedTopSlab]

lemma closedTopSlab_def (T : ℝ) : closedTopSlab T = univ ×ˢ Ioc 0 T := rfl

/-- Anisotropic parabolic space-time dilation $(x, t) \mapsto (\lambda x, \lambda^2 t)$. -/
def parabolicPointScale : Spacetime3 := (lam • z.1, lam ^ 2 * z.2)

@[simp, grind =] lemma fst_parabolicPointScale : (parabolicPointScale lam z).1 = lam • z.1 := rfl

@[simp, grind =] lemma snd_parabolicPointScale :
    (parabolicPointScale lam z).2 = lam ^ 2 * z.2 := rfl

lemma parabolicPointScale_def : parabolicPointScale lam z = (lam • z.1, lam ^ 2 * z.2) := rfl

@[simp, grind =] lemma parabolicPointScale_one : parabolicPointScale 1 z = z := by
  ext <;> simp [parabolicPointScale]

@[simp, grind =] lemma parabolicPointScale_parabolicPointScale :
    parabolicPointScale mu (parabolicPointScale lam z) = parabolicPointScale (lam * mu) z := by
  ext; · simp [parabolicPointScale, smul_smul, mul_comm]
  · simp only [snd_parabolicPointScale]; ring

/-- Space-time translation $z \mapsto (x + x_0, t + t_0)$ on $\mathbb{R}^3 \times \mathbb{R}$. -/
def translateSpacetime : Spacetime3 := (z.1 + z₀.1, z.2 + z₀.2)

@[simp, grind =] lemma fst_translateSpacetime : (translateSpacetime z₀ z).1 = z.1 + z₀.1 := rfl

@[simp, grind =] lemma snd_translateSpacetime : (translateSpacetime z₀ z).2 = z.2 + z₀.2 := rfl

lemma translateSpacetime_def : translateSpacetime z₀ z = (z.1 + z₀.1, z.2 + z₀.2) := rfl

@[simp, grind =] lemma translateSpacetime_zero : translateSpacetime 0 z = z := by
  ext <;> simp [translateSpacetime]

@[simp, grind =] lemma translateSpacetime_translateSpacetime :
    translateSpacetime z₁ (translateSpacetime z₂ z) = translateSpacetime (z₂ + z₁) z := by
  ext <;> simp [translateSpacetime, add_assoc]

/-- Openness of the Euclidean ball $B(x_0, r)$ in $\mathbb{R}^3$. -/
theorem isOpen_euclidBall (x₀ : Vec3) (r : ℝ) : IsOpen (euclidBall x₀ r) := isOpen_ball

/-- Openness of the backward parabolic cylinder $Q(z_0, r)$ in $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem isOpen_parabolicCyl : IsOpen (parabolicCyl z₀ r) := isOpen_ball.prod isOpen_Ioo

/-- Borel measurability of the open backward parabolic cylinder $Q(z_0, r)$. -/
@[measurability] theorem measurableSet_parabolicCyl : MeasurableSet (parabolicCyl z₀ r) :=
  (isOpen_parabolicCyl z₀ r).measurableSet

/-- Borel measurability of the top-closed backward parabolic cylinder $\widehat{Q}(z_0, r)$. -/
@[measurability] theorem measurableSet_closedTopParabolicCyl :
    MeasurableSet (closedTopParabolicCyl z₀ r) := isOpen_ball.measurableSet.prod measurableSet_Ioc

/-- Finite product Lebesgue measure of the open backward parabolic cylinder $Q(z_0, r)$. -/
theorem volume_parabolicCyl_lt_top : volume (parabolicCyl z₀ r) < ⊤ := by
  rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioo_lt_top

/-- Finite product Lebesgue measure of the top-closed cylinder $\widehat{Q}(z_0, r)$. -/
theorem volume_closedTopParabolicCyl_lt_top : volume (closedTopParabolicCyl z₀ r) < ⊤ := by
  rw [closedTopParabolicCyl_def, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioc_lt_top

/-- Radius monotonicity $Q(z_0, r_1) \subseteq Q(z_0, r_2)$ for $0 \le r_1 \le r_2$. -/
theorem parabolicCyl_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    parabolicCyl z₀ r₁ ⊆ parabolicCyl z₀ r₂ := prod_mono (ball_subset_ball h)
  (Ioo_subset_Ioo (sub_le_sub_left (pow_le_pow_left₀ hr₁ h 2) _) le_rfl)

/-- Radius monotonicity of $\widehat{Q}(z_0, r)$ for $0 \le r_1 \le r_2$. -/
theorem closedTopParabolicCyl_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    closedTopParabolicCyl z₀ r₁ ⊆ closedTopParabolicCyl z₀ r₂ := prod_mono (ball_subset_ball h)
  (Ioc_subset_Ioc (sub_le_sub_left (pow_le_pow_left₀ hr₁ h 2) _) le_rfl)

/-- Inclusion $Q(z_0, r) \subseteq \widehat{Q}(z_0, r)$. -/
theorem parabolicCyl_subset_closedTopParabolicCyl :
    parabolicCyl z₀ r ⊆ closedTopParabolicCyl z₀ r := prod_mono Subset.rfl Ioo_subset_Ioc_self
end Cylinders
/-- Inclusion $Q(z_1, r_1) \subseteq Q(z_2, r_2)$ from center distance and time-endpoint bounds. -/
theorem parabolicCyl_subset_parabolicCyl {z₁ z₂ : Spacetime3} {r₁ r₂ : ℝ}
    (hx : dist z₁.1 z₂.1 + r₁ ≤ r₂) (ht_low : z₂.2 - r₂ ^ 2 ≤ z₁.2 - r₁ ^ 2)
    (ht_high : z₁.2 ≤ z₂.2) : parabolicCyl z₁ r₁ ⊆ parabolicCyl z₂ r₂ := fun z hz ↦ by
  rw [mem_parabolicCyl_iff] at hz ⊢
  exact ⟨(dist_triangle z.1 z₁.1 z₂.1).trans_lt (by linarith [hz.1]), by linarith [hz.2.1],
    hz.2.2.trans_le ht_high⟩

/-- For $z_0 \in B_{1/2}(0) \times [-1/4, 0]$ and $0 \le r \le 1/2$, $Q(z_0, r) \subseteq Q_1$. -/
theorem parabolicCyl_subset_unitParabolicCyl_one {z₀ : Spacetime3} {r : ℝ}
    (hx₀ : z₀.1 ∈ unitBall (1 / 2)) (ht₀_low : -(1 / 4 : ℝ) ≤ z₀.2) (ht₀_high : z₀.2 ≤ 0)
    (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 2) : parabolicCyl z₀ r ⊆ unitParabolicCyl 1 := by
  have hr2 : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hr₀ hr 2
  refine parabolicCyl_subset_parabolicCyl ?_ (by linarith) ht₀_high
  simpa [dist_zero_right] using (add_le_add (mem_unitBall_iff.mp hx₀).le hr).trans_eq (by norm_num)

/-- Preimage identity $\tau_{z_0}^{-1}(Q(\tau_{z_0}(w_0), r)) = Q(w_0, r)$ under translation. -/
theorem preimage_translateSpacetime_parabolicCyl (z₀ w₀ : Spacetime3) (r : ℝ) :
    translateSpacetime z₀ ⁻¹' parabolicCyl (translateSpacetime z₀ w₀) r = parabolicCyl w₀ r := by
  ext z; simp only [mem_preimage, mem_parabolicCyl_iff, fst_translateSpacetime,
    snd_translateSpacetime, dist_add_right]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- Preimage identity $S_\lambda^{-1}(Q(S_\lambda(z_0), \lambda r)) = Q(z_0, r)$ ($\lambda > 0$). -/
theorem preimage_parabolicPointScale_parabolicCyl {lam : ℝ} (hlam : 0 < lam)
    (z₀ : Spacetime3) (r : ℝ) :
    parabolicPointScale lam ⁻¹' parabolicCyl (parabolicPointScale lam z₀) (lam * r) =
      parabolicCyl z₀ r := by
  ext z; have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  simp only [mem_preimage, mem_parabolicCyl_iff, fst_parabolicPointScale, snd_parabolicPointScale,
    dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨lt_of_mul_lt_mul_left h1 hlam.le, by nlinarith,
      lt_of_mul_lt_mul_left h3 hlam2.le⟩, fun ⟨h1, h2, h3⟩ ↦
    ⟨mul_lt_mul_of_pos_left h1 hlam, by nlinarith, mul_lt_mul_of_pos_left h3 hlam2⟩⟩

/-- Image identity $S_\lambda(Q(z_0, r)) = Q(S_\lambda(z_0), \lambda r)$ for $\lambda > 0$. -/
theorem image_parabolicPointScale_parabolicCyl {lam : ℝ} (hlam : 0 < lam)
    (z₀ : Spacetime3) (r : ℝ) : parabolicPointScale lam '' parabolicCyl z₀ r =
      parabolicCyl (parabolicPointScale lam z₀) (lam * r) := by
  ext w; refine ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ mem_preimage.mp
    ((preimage_parabolicPointScale_parabolicCyl hlam z₀ r).symm ▸ hz), fun hw ↦
    ⟨parabolicPointScale lam⁻¹ w, ?_, by simp [hlam.ne']⟩⟩
  have hpre := preimage_parabolicPointScale_parabolicCyl (inv_pos.mpr hlam)
    (parabolicPointScale lam z₀) (lam * r)
  simp only [parabolicPointScale_parabolicPointScale, mul_inv_cancel₀ hlam.ne',
    parabolicPointScale_one, inv_mul_cancel_left₀ hlam.ne'] at hpre
  exact mem_preimage.mp (hpre.symm ▸ hw)
/-! ### Classical 3D differential operators, pairings, and Couette shear flow -/
section Operators
variable (G H : VelGrad3) (ψ : Spacetime3 → Vec3) (c : ℝ) (z : Spacetime3) (a b w : Vec3 → Vec3)
  (x : Vec3)
/-- Squared Hilbert–Schmidt norm $\sum_{i,j=0}^2 G_{i,j}^2$ of a $3 \times 3$ gradient array $G$. -/
def velGradNormSq : ℝ := ∑ i, ∑ j, G i j ^ 2

@[simp, grind =] lemma velGradNormSq_apply : velGradNormSq G = ∑ i, ∑ j, G i j ^ 2 := rfl

/-- Nonnegativity of the squared Hilbert–Schmidt norm $\mathrm{velGradNormSq}(G) \ge 0$. -/
lemma velGradNormSq_nonneg : 0 ≤ velGradNormSq G :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The zero velocity-gradient array has zero squared Hilbert–Schmidt norm. -/
lemma velGradNormSq_zero : velGradNormSq 0 = 0 := by simp [velGradNormSq]

/-- Frobenius inner product $G : H = \sum_{i,j=0}^2 G_{i,j} H_{i,j}$ of $3 \times 3$ arrays. -/
def velGradPairing : ℝ := ∑ i, ∑ j, G i j * H i j

@[simp, grind =] lemma velGradPairing_apply : velGradPairing G H = ∑ i, ∑ j, G i j * H i j := rfl

/-- Convective tensor contraction $(v \otimes v) : H = \sum_{i,j=0}^2 v_i v_j H_{i,j}$. -/
def convPairing (v : Vec3) (H : VelGrad3) : ℝ := ∑ i, ∑ j, v i * v j * H i j

@[simp, grind =] lemma convPairing_apply (v : Vec3) (H : VelGrad3) :
    convPairing v H = ∑ i, ∑ j, v i * v j * H i j := rfl

/-- Classical spatial Jacobian $(\partial_{x_j} \psi_i)_{i,j}$ of $\psi$ at $z = (x, t)$. -/
def spatialVelGrad : VelGrad3 := fun i j ↦ ∇ (fun x ↦ ψ (x, z.2) i) z.1 j

@[simp, grind =] lemma spatialVelGrad_apply (i j : Fin 3) :
    spatialVelGrad ψ z i j = ∇ (fun x ↦ ψ (x, z.2) i) z.1 j := rfl

lemma spatialVelGrad_def : spatialVelGrad ψ z = fun i j ↦ ∇ (fun x ↦ ψ (x, z.2) i) z.1 j := rfl

/-- Classical temporal partial derivative $\partial_t \psi(x, t)$ at $z = (x, t)$. -/
def timeDerivSpacetime : Vec3 := deriv (fun s ↦ ψ (z.1, s)) z.2

@[simp, grind =] lemma timeDerivSpacetime_apply :
    timeDerivSpacetime ψ z = deriv (fun s ↦ ψ (z.1, s)) z.2 := rfl

/-- Classical spatial divergence $\mathrm{div}\, w(x) = \sum_{i=0}^2 \partial_{x_i} w_i(x)$. -/
def spatialDiv : ℝ := ∑ i : Fin 3, fderiv ℝ (fun y ↦ w y i) x (single i 1)

@[simp, grind =] lemma spatialDiv_apply :
    spatialDiv w x = ∑ i : Fin 3, fderiv ℝ (fun y ↦ w y i) x (single i 1) := rfl

/-- Cyclic index pairs $(1, 2), (2, 0), (0, 1)$ defining the three components of the 3D curl. -/
def curlIndexPair : Fin 3 → Fin 3 × Fin 3 | 0 => (1, 2) | 1 => (2, 0) | 2 => (0, 1)

@[simp, grind =] lemma curlIndexPair_zero : curlIndexPair 0 = (1, 2) := rfl

@[simp, grind =] lemma curlIndexPair_one : curlIndexPair 1 = (2, 0) := rfl

@[simp, grind =] lemma curlIndexPair_two : curlIndexPair 2 = (0, 1) := rfl

/-- Classical 3D curl $(\nabla \times w)(x)$ of $w : \mathbb{R}^3 \to \mathbb{R}^3$. -/
def vecCurl : Vec3 := WithLp.toLp 2 fun m ↦
  fderiv ℝ (fun y ↦ w y (curlIndexPair m).2) x (single (curlIndexPair m).1 1) -
  fderiv ℝ (fun y ↦ w y (curlIndexPair m).1) x (single (curlIndexPair m).2 1)

@[simp, grind =] lemma vecCurl_apply (m : Fin 3) : vecCurl w x m =
    fderiv ℝ (fun y ↦ w y (curlIndexPair m).2) x (single (curlIndexPair m).1 1) -
    fderiv ℝ (fun y ↦ w y (curlIndexPair m).1) x (single (curlIndexPair m).2 1) := rfl

lemma vecCurl_def : vecCurl w x = WithLp.toLp 2 fun m ↦
    fderiv ℝ (fun y ↦ w y (curlIndexPair m).2) x (single (curlIndexPair m).1 1) -
    fderiv ℝ (fun y ↦ w y (curlIndexPair m).1) x (single (curlIndexPair m).2 1) := rfl

/-- Classical convective directional derivative $((a \cdot \nabla) b)(x)$ on $\mathbb{R}^3$. -/
def spatialConvection : Vec3 := WithLp.toLp 2 fun i ↦ ⟪a x, ∇ (fun y ↦ b y i) x⟫

@[simp, grind =] lemma spatialConvection_apply (i : Fin 3) :
    spatialConvection a b x i = ⟪a x, ∇ (fun y ↦ b y i) x⟫ := rfl

lemma spatialConvection_def :
    spatialConvection a b x = WithLp.toLp 2 fun i ↦ ⟪a x, ∇ (fun y ↦ b y i) x⟫ := rfl

/-- Stationary planar Couette shear velocity field $u(x, t) = (0, c x_0, 0)$. -/
def couetteSpacetimeVel : Vec3 := WithLp.toLp 2 ![0, c * z.1 0, 0]

@[simp, grind =] lemma couetteSpacetimeVel_apply_zero : couetteSpacetimeVel c z 0 = 0 := rfl

@[simp, grind =] lemma couetteSpacetimeVel_apply_one : couetteSpacetimeVel c z 1 = c * z.1 0 := rfl

@[simp, grind =] lemma couetteSpacetimeVel_apply_two : couetteSpacetimeVel c z 2 = 0 := rfl

lemma couetteSpacetimeVel_def : couetteSpacetimeVel c z = WithLp.toLp 2 ![0, c * z.1 0, 0] := rfl
end Operators
/-- The spatial divergence of a $C^n$ vector field is $C^m$ whenever $m + 1 \le n$. -/
theorem _root_.ContDiff.spatialDiv {m n : WithTop ℕ∞} {w : Vec3 → Vec3}
    (hw : ContDiff ℝ n w) (hmn : m + 1 ≤ n) : ContDiff ℝ m (spatialDiv w) :=
  ContDiff.sum fun i _ ↦ (((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hw).fderiv_right hmn).clm_apply
    contDiff_const

/-- `spatialDiv w` vanishes outside the topological support of `w`. -/
theorem spatialDiv_of_notMem_tsupport {w : Vec3 → Vec3} {x : Vec3} (hx : x ∉ tsupport w) :
    spatialDiv w x = 0 := by
  have hi : ∀ i, (fun y ↦ w y i) =ᶠ[𝓝 x] 0 := fun i ↦
    (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun _ hy ↦ congr_arg (fun v : Vec3 ↦ v i) hy
  rw [spatialDiv_apply]; exact Finset.sum_eq_zero fun i _ ↦ by rw [(hi i).fderiv_eq]; simp

/-- Compact support is preserved by `spatialDiv`. -/
theorem _root_.HasCompactSupport.spatialDiv {w : Vec3 → Vec3} (hw : HasCompactSupport w) :
    HasCompactSupport (spatialDiv w) :=
  hw.mono' fun _ hx ↦ by_contra fun h ↦ hx (spatialDiv_of_notMem_tsupport h)

/-- The curl of a $C^n$ vector field on $\mathbb{R}^3$ is $C^m$ whenever $m + 1 \le n$. -/
theorem _root_.ContDiff.vecCurl {m n : WithTop ℕ∞} {w : Vec3 → Vec3}
    (hw : ContDiff ℝ n w) (hmn : m + 1 ≤ n) : ContDiff ℝ m (vecCurl w) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦
    ((((proj (curlIndexPair j).2 : Vec3 →L[ℝ] ℝ).contDiff.comp hw).fderiv_right hmn).clm_apply
      contDiff_const).sub
    ((((proj (curlIndexPair j).1 : Vec3 →L[ℝ] ℝ).contDiff.comp hw).fderiv_right hmn).clm_apply
      contDiff_const))

/-- `vecCurl w` vanishes outside the topological support of `w`. -/
theorem vecCurl_of_notMem_tsupport {w : Vec3 → Vec3} {x : Vec3} (hx : x ∉ tsupport w) :
    vecCurl w x = 0 := by
  have hi : ∀ k, (fun y ↦ w y k) =ᶠ[𝓝 x] 0 := fun k ↦
    (notMem_tsupport_iff_eventuallyEq.mp hx).mono fun _ hy ↦ congr_arg (fun v : Vec3 ↦ v k) hy
  ext m; rw [vecCurl_apply, PiLp.zero_apply, (hi _).fderiv_eq, (hi _).fderiv_eq]; simp

/-- Compact support is preserved by `vecCurl`. -/
theorem _root_.HasCompactSupport.vecCurl {w : Vec3 → Vec3} (hw : HasCompactSupport w) :
    HasCompactSupport (vecCurl w) :=
  hw.mono' fun _ hx ↦ by_contra fun h ↦ hx (vecCurl_of_notMem_tsupport h)

/-- Joint space-time smoothness of the Couette shear velocity field `couetteSpacetimeVel c`. -/
theorem contDiff_couetteSpacetimeVel {n : WithTop ℕ∞} (c : ℝ) :
    ContDiff ℝ n (couetteSpacetimeVel c) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr fun j ↦ by
    fin_cases j; exacts [contDiff_const,
      contDiff_const.mul ((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.comp contDiff_fst), contDiff_const])

/-- Every spatial slice of `couetteSpacetimeVel c` has constant curl $(0, 0, c)$. -/
theorem vecCurl_couetteSpacetimeVel (c t : ℝ) (x : Vec3) :
    vecCurl (fun y ↦ couetteSpacetimeVel c (y, t)) x = single 2 c := by
  have hd0 : fderiv ℝ (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  have hd1 : fderiv ℝ (fun y : Vec3 ↦ c * y 0) x = c • (proj 0 : Vec3 →L[ℝ] ℝ) :=
    ((proj 0 : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul c).fderiv
  ext m; fin_cases m <;> simp [vecCurl, curlIndexPair, couetteSpacetimeVel, hd0, hd1]

/-! ### Weak spatial velocity gradients and `TauCeti` Sobolev bridges -/

private lemma setIntegral_eq_of_compl_zero {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {s t : Set α} (hst : s ⊆ t)
    {f : α → E} (hf : ∀ x ∉ s, f x = 0) : ∫ x in s, f x ∂μ = ∫ x in t, f x ∂μ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hf x fun hm ↦ hx (hst hm)]
section WeakVelGrad
variable {Ω : Set Vec3}
/-- Guarded componentwise weak spatial velocity gradient on $\Omega \subseteq \mathbb{R}^3$. -/
def HasWeakVelGradOn (Ω : Set Vec3) (w : Vec3 → Vec3) (G : Vec3 → VelGrad3) : Prop :=
  LocallyIntegrableOn w Ω volume ∧ (∀ i j, LocallyIntegrableOn (fun x ↦ G x i j) Ω volume) ∧
    ∀ (i : Fin 3) (φ : Vec3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x in Ω, w x i • ∇ φ x = -∫ x in Ω, φ x • WithLp.toLp 2 (G x i)

lemma hasWeakVelGradOn_def (Ω : Set Vec3) (w : Vec3 → Vec3) (G : Vec3 → VelGrad3) :
    HasWeakVelGradOn Ω w G = (LocallyIntegrableOn w Ω volume ∧
      (∀ i j, LocallyIntegrableOn (fun x ↦ G x i j) Ω volume) ∧
      ∀ (i : Fin 3) (φ : Vec3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, w x i • ∇ φ x = -∫ x in Ω, φ x • WithLp.toLp 2 (G x i)) := rfl

@[simp, grind =] lemma hasWeakVelGradOn_iff {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} :
    HasWeakVelGradOn Ω w G ↔ LocallyIntegrableOn w Ω volume ∧
      (∀ i j, LocallyIntegrableOn (fun x ↦ G x i j) Ω volume) ∧
      ∀ (i : Fin 3) (φ : Vec3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, w x i • ∇ φ x = -∫ x in Ω, φ x • WithLp.toLp 2 (G x i) := Iff.rfl

/-- Restriction of a weak spatial velocity gradient from $\Omega_2$ to any subset
$\Omega_1 \subseteq \Omega_2$. -/
lemma HasWeakVelGradOn.mono {Ω₁ Ω₂ : Set Vec3} (hsub : Ω₁ ⊆ Ω₂)
    {w : Vec3 → Vec3} {G : Vec3 → VelGrad3} (hw : HasWeakVelGradOn Ω₂ w G) :
    HasWeakVelGradOn Ω₁ w G :=
  ⟨hw.1.mono_set hsub, fun i j ↦ (hw.2.1 i j).mono_set hsub, fun i φ hφ hφ_cs hφ_sub ↦ by
    rw [setIntegral_eq_of_compl_zero hsub fun x hx ↦ by
        rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm), smul_zero],
      setIntegral_eq_of_compl_zero hsub fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm), zero_smul]]
    exact hw.2.2 i φ hφ hφ_cs (hφ_sub.trans hsub)⟩

/-- Almost-everywhere congruence of `HasWeakVelGradOn` in both the velocity and weak gradient. -/
lemma HasWeakVelGradOn.congr_ae {w₁ w₂ : Vec3 → Vec3} {G₁ G₂ : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn Ω w₁ G₁) (hu : w₁ =ᵐ[volume.restrict Ω] w₂)
    (hG : G₁ =ᵐ[volume.restrict Ω] G₂) : HasWeakVelGradOn Ω w₂ G₂ :=
  ⟨hw.1.congr hu, fun i j ↦ (hw.2.1 i j).congr (hG.mono fun _ hx ↦ by rw [hx]),
    fun i φ hφ hφ_cs hφ_sub ↦
      (integral_congr_ae (hu.symm.mono fun x hx ↦ congr_arg (fun v : Vec3 ↦ v i • ∇ φ x) hx)).trans
        ((hw.2.2 i φ hφ hφ_cs hφ_sub).trans (congr_arg Neg.neg (integral_congr_ae
          (hG.mono fun x hx ↦ congr_arg (fun H : VelGrad3 ↦ φ x • WithLp.toLp 2 (H i)) hx))))⟩

/-- The zero velocity field has zero weak spatial velocity gradient on any $\Omega$. -/
lemma hasWeakVelGradOn_zero (Ω : Set Vec3) : HasWeakVelGradOn Ω 0 0 :=
  ⟨locallyIntegrableOn_zero, fun _ _ ↦ locallyIntegrableOn_zero, fun _ _ _ _ _ ↦ by simp⟩

private lemma locallyIntegrableOn_vec3_iff {f : Vec3 → Vec3} :
    LocallyIntegrableOn f Ω volume ↔ ∀ j, LocallyIntegrableOn (fun x ↦ f x j) Ω volume :=
  ⟨fun hf j x hx ↦ let ⟨t, ht, hi⟩ := hf x hx; ⟨t, ht, (integrable_piLp_iff.mp hi) j⟩,
    fun hf x hx ↦ by
      choose t ht hint using fun j ↦ hf j x hx
      exact ⟨⋂ j, t j, Filter.iInter_mem.mpr ht,
        integrable_piLp_iff.mpr fun j ↦ (hint j).mono_set (iInter_subset t j)⟩⟩

private lemma setIntegral_smul_gradient_eq_neg_iff (hΩ : IsOpen Ω) {u : Vec3 → ℝ}
    {G : Vec3 → Fin 3 → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    (hG : ∀ j, LocallyIntegrableOn (fun x ↦ G x j) Ω volume)
    {φ : Vec3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x • ∇ φ x = -∫ x in Ω, φ x • WithLp.toLp 2 (G x)) ↔
      ∀ j, ∫ x, lineDeriv ℝ φ x (single j 1) • u x = -∫ x, φ x • G x j := by
  let φ_tf : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨φ, hφ, hφ_cs, hφ_sub⟩
  have hpoint : ∀ j, (fun x ↦ lineDeriv ℝ φ x (single j 1) • u x) = fun x ↦ (u x • ∇ φ x) j :=
    fun j ↦ funext fun x ↦ by
      change lineDeriv ℝ φ x (single j 1) * u x = u x * ∇ φ x j
      rw [((hφ.differentiable (by simp)) x).lineDeriv_eq_fderiv, ← inner_gradient_left,
        PiLp.inner_apply]; simp [mul_comm]
  have hint_l : ∀ j, Integrable (fun x ↦ (u x • ∇ φ x) j) volume := fun j ↦ hpoint j ▸
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn (Ω := ⟨Ω, hΩ⟩) hu φ_tf (single j 1)
  have hGi : LocallyIntegrableOn (fun x ↦ WithLp.toLp 2 (G x)) Ω volume :=
    locallyIntegrableOn_vec3_iff.mpr hG
  have hint_r : ∀ j, Integrable (fun x ↦ (φ x • WithLp.toLp 2 (G x)) j) volume :=
    integrable_piLp_iff.mp (φ_tf.integrable_smul hGi)
  simp_rw [hpoint, setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x ↦ u x • ∇ φ x)
      fun x hx ↦ by rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm), smul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x ↦ φ x • WithLp.toLp 2 (G x))
      fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm), zero_smul]]
  exact ⟨fun h j ↦ by simpa [PiLp.neg_apply, eval_integral_piLp hint_l j,
      eval_integral_piLp hint_r j] using congr_arg (fun v : Vec3 ↦ v j) h, fun h ↦ by
    ext j; simpa [PiLp.neg_apply, eval_integral_piLp hint_l j, eval_integral_piLp hint_r j]
      using h j⟩

/-- Equivalence on an open $\Omega$ between `HasWeakVelGradOn` and `TauCeti.HasWeakFDerivOn`. -/
theorem hasWeakVelGradOn_iff_hasWeakFDerivOn (hΩ : IsOpen Ω) {w : Vec3 → Vec3}
    {G : Vec3 → VelGrad3} : HasWeakVelGradOn Ω w G ↔
      ∀ i, TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ (fun x ↦ w x i)
        (fun x ↦ innerSL ℝ (WithLp.toLp 2 (G x i))) := by
  let b := basisFun (Fin 3) ℝ
  have hinner : ∀ i j x, innerSL ℝ (WithLp.toLp 2 (G x i)) (single j 1) = G x i j :=
    fun i j x ↦ by rw [innerSL_apply_apply, PiLp.inner_apply]; simp
  refine ⟨fun ⟨hw_loc, hG_loc, hibp⟩ i ↦ ?_, fun hF ↦ ?_⟩
  · have hwi : LocallyIntegrableOn (fun x ↦ w x i) (⟨Ω, hΩ⟩ : Opens Vec3) volume :=
      locallyIntegrableOn_vec3_iff.mp hw_loc i
    refine b.toBasis.hasWeakFDerivOn_of_forall hwi fun j ↦ ?_
    rw [show b.toBasis j = single j 1 by simp [b]]
    have hGj : LocallyIntegrableOn (fun x ↦ innerSL ℝ (WithLp.toLp 2 (G x i)) (single j 1))
        (⟨Ω, hΩ⟩ : Opens Vec3) volume := by
      change LocallyIntegrableOn _ Ω volume; simpa only [hinner i j] using hG_loc i j
    rw [TauCeti.hasWeakLineDerivOn_iff hwi hGj]; intro φ hφ hφ_cs hφ_sub
    simpa only [hinner i j] using (setIntegral_smul_gradient_eq_neg_iff hΩ hwi (hG_loc i) hφ
      hφ_cs hφ_sub).mp (hibp i φ hφ hφ_cs hφ_sub) j
  · have hG_loc : ∀ i j, LocallyIntegrableOn (fun x ↦ G x i j) Ω volume := fun i j ↦
      locallyIntegrableOn_vec3_iff.mp (hF i).locallyIntegrableOn_gradient j
    refine ⟨locallyIntegrableOn_vec3_iff.mpr fun i ↦ (hF i).locallyIntegrableOn, hG_loc,
      fun i φ hφ hφ_cs hφ_sub ↦ (setIntegral_smul_gradient_eq_neg_iff hΩ (hF i).locallyIntegrableOn
        (hG_loc i) hφ hφ_cs hφ_sub).mpr fun j ↦ ?_⟩
    have hld := (hF i).hasWeakLineDerivOn (single j 1)
    simpa only [hinner i j] using (TauCeti.hasWeakLineDerivOn_iff hld.locallyIntegrableOn
      hld.locallyIntegrableOn_deriv).mp hld φ hφ hφ_cs hφ_sub

/-- Almost-everywhere uniqueness of weak spatial velocity gradients on an open $\Omega$. -/
theorem HasWeakVelGradOn.ae_eq (hΩ : IsOpen Ω) {w : Vec3 → Vec3} {G₁ G₂ : Vec3 → VelGrad3}
    (h₁ : HasWeakVelGradOn Ω w G₁) (h₂ : HasWeakVelGradOn Ω w G₂) :
    G₁ =ᵐ[volume.restrict Ω] G₂ :=
  (ae_all_iff.mpr fun i ↦ (((hasWeakVelGradOn_iff_hasWeakFDerivOn hΩ).mp h₁ i).ae_eq
    ((hasWeakVelGradOn_iff_hasWeakFDerivOn hΩ).mp h₂ i)).mono fun _ hx ↦
      congr_arg WithLp.ofLp (innerSL_inj.mp hx)).mono fun _ hx ↦ funext hx

/-- Every $C^1$ vector field on an open $\Omega$ admits its classical gradient as weak gradient. -/
theorem hasWeakVelGradOn_of_contDiffOn (hΩ : IsOpen Ω) {w : Vec3 → Vec3}
    (hw : ContDiffOn ℝ 1 w Ω) : HasWeakVelGradOn Ω w (fun x i j ↦ ∇ (fun y ↦ w y i) x j) :=
  (hasWeakVelGradOn_iff_hasWeakFDerivOn hΩ).mpr fun i ↦
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
      ((proj i : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hw)

/-- Componentwise embedding of an $L^2(\Omega)$ velocity field and weak gradient into `W1p`. -/
theorem exists_w1p_of_hasWeakVelGradOn (hΩ : IsOpen Ω) {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn Ω w G) (hw_lp : MemLp w 2 (volume.restrict Ω))
    (hG_lp : ∀ i j, MemLp (fun x ↦ G x i j) 2 (volume.restrict Ω)) (i : Fin 3) :
    ∃ v : TauCeti.W1p volume ⟨Ω, hΩ⟩ 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict Ω] (fun x ↦ w x i) ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict Ω] (fun x ↦ WithLp.toLp 2 (G x i)) := by
  obtain ⟨v, hv, hg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    ((memLp_piLp_iff.mp hw_lp) i)
    ((innerSL ℝ (E := Vec3)).comp_memLp' (memLp_piLp_iff.mpr (hG_lp i)))
    ((hasWeakVelGradOn_iff_hasWeakFDerivOn hΩ).mp hw i)
  exact ⟨v, hv, hg.mono fun x hx ↦
    hx.trans ((InnerProductSpace.toDual ℝ Vec3).symm_apply_apply (WithLp.toLp 2 (G x i)))⟩

/-- Entries of a weak spatial velocity gradient with integrable `velGradNormSq` belong to $L^2$. -/
theorem memLp_velGrad_of_hasWeakVelGradOn {w : Vec3 → Vec3} {G : Vec3 → VelGrad3}
    (hw : HasWeakVelGradOn Ω w G)
    (hint : Integrable (fun x ↦ velGradNormSq (G x)) (volume.restrict Ω)) (i j : Fin 3) :
    MemLp (fun x ↦ G x i j) 2 (volume.restrict Ω) := by
  have hm := (hw.2.1 i j).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr (hint.mono' (hm.pow 2) ?_)
  filter_upwards with x; rw [Real.norm_of_nonneg (sq_nonneg _), velGradNormSq_apply]
  exact (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- Canonical spatial Dirichlet integral $\int_\Omega \|\nabla w(x)\|_{\mathrm{HS}}^2\,dx$. -/
def sliceDirichletIntegral (Ω : Set Vec3) (w : Vec3 → Vec3) : ℝ := by
  classical exact if h : ∃ G, (∀ i j, MemLp (fun x ↦ G x i j) 2 (volume.restrict Ω)) ∧
      HasWeakVelGradOn Ω w G then ∫ x in Ω, velGradNormSq (Classical.choose h x) else 0

lemma sliceDirichletIntegral_def (Ω : Set Vec3) (w : Vec3 → Vec3) : sliceDirichletIntegral Ω w = by
    classical exact if h : ∃ G, (∀ i j, MemLp (fun x ↦ G x i j) 2 (volume.restrict Ω)) ∧
        HasWeakVelGradOn Ω w G then ∫ x in Ω, velGradNormSq (Classical.choose h x) else 0 := rfl

@[simp] lemma sliceDirichletIntegral_empty (w : Vec3 → Vec3) : sliceDirichletIntegral ∅ w = 0 := by
  rw [sliceDirichletIntegral_def]; split_ifs <;> simp

/-- Nonnegativity of the spatial Dirichlet integral `sliceDirichletIntegral Ω w ≥ 0`. -/
lemma sliceDirichletIntegral_nonneg (Ω : Set Vec3) (w : Vec3 → Vec3) :
    0 ≤ sliceDirichletIntegral Ω w := by
  rw [sliceDirichletIntegral_def]; split_ifs
  exacts [integral_nonneg fun _ ↦ velGradNormSq_nonneg _, le_rfl]

/-- Agreement of `sliceDirichletIntegral` with $\int_\Omega \mathrm{velGradNormSq}(G)$. -/
theorem sliceDirichletIntegral_eq_of_hasWeakVelGradOn (hΩ : IsOpen Ω) {w : Vec3 → Vec3}
    {G : Vec3 → VelGrad3} (hG_lp : ∀ i j, MemLp (fun x ↦ G x i j) 2 (volume.restrict Ω))
    (hw : HasWeakVelGradOn Ω w G) : sliceDirichletIntegral Ω w = ∫ x in Ω, velGradNormSq (G x) := by
  rw [sliceDirichletIntegral_def]; split_ifs with hex
  exacts [integral_congr_ae (((Classical.choose_spec hex).2.ae_eq hΩ hw).mono fun _ hx ↦
    congr_arg velGradNormSq hx), (hex ⟨G, hG_lp, hw⟩).elim]
end WeakVelGrad
/-! ### Weak solution, suitability, and regularity predicates -/
section PredDefs
variable (Ω : Set Vec3) (t₁ t₂ : ℝ) (w : Vec3 → Vec3) (u : Spacetime3 → Vec3)
  (G : Spacetime3 → VelGrad3) (π : Spacetime3 → ℝ) (z₀ : Spacetime3) (T : ℝ)
/-- Distributional divergence-free condition $\mathrm{div}\, w = 0$ on $\Omega$. -/
def IsDistributionalDivFreeOn : Prop := LocallyIntegrableOn w Ω volume ∧
  ∀ φ : Vec3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ x in Ω, ⟪w x, ∇ φ x⟫ = 0

lemma isDistributionalDivFreeOn_def : IsDistributionalDivFreeOn Ω w =
    (LocallyIntegrableOn w Ω volume ∧ ∀ φ : Vec3 → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ x in Ω, ⟪w x, ∇ φ x⟫ = 0) := rfl

/-- Distributional curl-free condition $\mathrm{curl}\, w = 0$ on $\Omega$. -/
def IsDistributionalCurlFreeOn : Prop := LocallyIntegrableOn w Ω volume ∧
  ∀ Φ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ Ω → ∫ x in Ω, ⟪w x, vecCurl Φ x⟫ = 0

lemma isDistributionalCurlFreeOn_def : IsDistributionalCurlFreeOn Ω w =
    (LocallyIntegrableOn w Ω volume ∧ ∀ Φ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Ω → ∫ x in Ω, ⟪w x, vecCurl Φ x⟫ = 0) := rfl

/-- Smooth compactly supported solenoidal test vector field on $\mathbb{R}^3 \times (t_1, t_2)$. -/
def IsSolenoidalTestOnSlab (t₁ t₂ : ℝ) (ψ : Spacetime3 → Vec3) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ univ ×ˢ Ioo t₁ t₂ ∧
    ∀ z : Spacetime3, spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0

lemma isSolenoidalTestOnSlab_def (t₁ t₂ : ℝ) (ψ : Spacetime3 → Vec3) :
    IsSolenoidalTestOnSlab t₁ t₂ ψ = (ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ univ ×ˢ Ioo t₁ t₂ ∧
      ∀ z : Spacetime3, spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0) := rfl

/-- Leray–Hopf weak solution $u$ on $\mathbb{R}^3 \times (0, T)$ with initial data $u_0$. -/
def IsLerayHopfWeakSolution (T : ℝ) (u₀ : Vec3 → Vec3) (u : Spacetime3 → Vec3) : Prop :=
  0 < T ∧ MemLp u₀ 2 volume ∧ IsDistributionalDivFreeOn univ u₀ ∧
    AEStronglyMeasurable u (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
    (∀ t ∈ Icc 0 T, LocallyIntegrable (fun x ↦ u (x, t)) volume) ∧
    (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ContinuousOn (fun t ↦ ∫ x, ⟪u (x, t), ψ x⟫) (Icc 0 T) ∧
        ∫ x, ⟪u (x, 0), ψ x⟫ = ∫ x, ⟪u₀ x, ψ x⟫) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), IsDistributionalDivFreeOn univ (fun x ↦ u (x, t))) ∧
    ∃ (E₀ : ℝ) (G : Spacetime3 → VelGrad3), 0 ≤ E₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x ↦ u (x, t)) 2 volume ∧
        (∫ x, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧ HasWeakVelGradOn univ (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) ∧
      AEStronglyMeasurable G (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      IntegrableOn (fun z ↦ velGradNormSq (G z)) (univ ×ˢ Ioo 0 T) volume ∧
      (∀ ψ, IsSolenoidalTestOnSlab 0 T ψ →
        IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
          velGradPairing (G z) (spatialVelGrad ψ z) -
          convPairing (u z) (spatialVelGrad ψ z)) (univ ×ˢ Ioo 0 T) volume ∧
        ∫ z in univ ×ˢ Ioo 0 T,
          (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
            convPairing (u z) (spatialVelGrad ψ z)) = 0) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        (∫ x, ‖u (x, t)‖ ^ 2) + 2 * ∫ z in univ ×ˢ Ioo 0 t, velGradNormSq (G z) ≤ ∫ x, ‖u₀ x‖ ^ 2

lemma isLerayHopfWeakSolution_def (T : ℝ) (u₀ : Vec3 → Vec3) (u : Spacetime3 → Vec3) :
    IsLerayHopfWeakSolution T u₀ u = (0 < T ∧ MemLp u₀ 2 volume ∧
      IsDistributionalDivFreeOn univ u₀ ∧
      AEStronglyMeasurable u (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, LocallyIntegrable (fun x ↦ u (x, t)) volume) ∧
      (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ContinuousOn (fun t ↦ ∫ x, ⟪u (x, t), ψ x⟫) (Icc 0 T) ∧
          ∫ x, ⟪u (x, 0), ψ x⟫ = ∫ x, ⟪u₀ x, ψ x⟫) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), IsDistributionalDivFreeOn univ (fun x ↦ u (x, t))) ∧
      ∃ (E₀ : ℝ) (G : Spacetime3 → VelGrad3), 0 ≤ E₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x ↦ u (x, t)) 2 volume ∧
          (∫ x, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
          HasWeakVelGradOn univ (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) ∧
        AEStronglyMeasurable G (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G z)) (univ ×ˢ Ioo 0 T) volume ∧
        (∀ ψ, IsSolenoidalTestOnSlab 0 T ψ →
          IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
            velGradPairing (G z) (spatialVelGrad ψ z) -
            convPairing (u z) (spatialVelGrad ψ z)) (univ ×ˢ Ioo 0 T) volume ∧
          ∫ z in univ ×ˢ Ioo 0 T,
            (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
              convPairing (u z) (spatialVelGrad ψ z)) = 0) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ x, ‖u (x, t)‖ ^ 2) +
          2 * ∫ z in univ ×ˢ Ioo 0 t, velGradNormSq (G z) ≤ ∫ x, ‖u₀ x‖ ^ 2) := rfl

/-- Distributional Navier–Stokes momentum equation on $\Omega \times (t_1, t_2)$. -/
def IsDistributionalMomentumOn : Prop :=
  ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω ×ˢ Ioo t₁ t₂ →
    IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
      velGradPairing (G z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
      π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) (Ω ×ˢ Ioo t₁ t₂) volume ∧
    ∫ z in Ω ×ˢ Ioo t₁ t₂, (-⟪u z, timeDerivSpacetime ψ z⟫ +
      velGradPairing (G z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
      π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) = 0

lemma isDistributionalMomentumOn_def : IsDistributionalMomentumOn Ω t₁ t₂ u G π =
    (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω ×ˢ Ioo t₁ t₂ →
      IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
        π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) (Ω ×ˢ Ioo t₁ t₂) volume ∧
      ∫ z in Ω ×ˢ Ioo t₁ t₂, (-⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
        π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) = 0) := rfl

/-- Admissible Caffarelli–Kohn–Nirenberg local energy cutoff on $\Omega \times (t_1, \infty)$. -/
def IsLocalEnergyCutoffOn (Ω : Set Vec3) (t₁ : ℝ) (φ : Spacetime3 → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ×ˢ Ioi t₁ ∧ ∀ z, 0 ≤ φ z

lemma isLocalEnergyCutoffOn_def (Ω : Set Vec3) (t₁ : ℝ) (φ : Spacetime3 → ℝ) :
    IsLocalEnergyCutoffOn Ω t₁ φ = (ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ω ×ˢ Ioi t₁ ∧ ∀ z, 0 ≤ φ z) := rfl

/-- Caffarelli–Kohn–Nirenberg suitable weak solution $(u, \pi)$ on $\Omega \times (t_1, t_2)$. -/
def IsSuitableWeakSolutionOn : Prop :=
  IsOpen Ω ∧ t₁ < t₂ ∧ AEStronglyMeasurable u (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
    AEStronglyMeasurable π (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
    IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (Ω ×ˢ Ioo t₁ t₂) volume ∧
    (∀ t ∈ Ioc t₁ t₂, LocallyIntegrableOn (fun x ↦ u (x, t)) Ω volume) ∧
    (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ContinuousOn (fun t ↦ ∫ x in Ω, ⟪u (x, t), ψ x⟫) (Ioc t₁ t₂)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), IsDistributionalDivFreeOn Ω (fun x ↦ u (x, t))) ∧
    ∃ (E₀ : ℝ) (H : Spacetime3 → VelGrad3), 0 ≤ E₀ ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), MemLp (fun x ↦ u (x, t)) 2 (volume.restrict Ω) ∧
        (∫ x in Ω, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
        HasWeakVelGradOn Ω (fun x ↦ u (x, t)) (fun x ↦ H (x, t))) ∧
      AEStronglyMeasurable H (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
      IntegrableOn (fun z ↦ velGradNormSq (H z)) (Ω ×ˢ Ioo t₁ t₂) volume ∧
      IsDistributionalMomentumOn Ω t₁ t₂ u H π ∧
      ∀ φ, IsLocalEnergyCutoffOn Ω t₁ φ → ∀ᵐ t ∂volume.restrict (Ioc t₁ t₂),
        (∫ x in Ω, ‖u (x, t)‖ ^ 2 * φ (x, t)) +
          2 * (∫ z in Ω ×ˢ Ioo t₁ t, velGradNormSq (H z) * φ z) ≤ ∫ z in Ω ×ˢ Ioo t₁ t,
            (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
              ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z))

lemma isSuitableWeakSolutionOn_def : IsSuitableWeakSolutionOn Ω t₁ t₂ u π =
    (IsOpen Ω ∧ t₁ < t₂ ∧ AEStronglyMeasurable u (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
      AEStronglyMeasurable π (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
      IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (Ω ×ˢ Ioo t₁ t₂) volume ∧
      (∀ t ∈ Ioc t₁ t₂, LocallyIntegrableOn (fun x ↦ u (x, t)) Ω volume) ∧
      (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        ContinuousOn (fun t ↦ ∫ x in Ω, ⟪u (x, t), ψ x⟫) (Ioc t₁ t₂)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), IsDistributionalDivFreeOn Ω (fun x ↦ u (x, t))) ∧
      ∃ (E₀ : ℝ) (H : Spacetime3 → VelGrad3), 0 ≤ E₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), MemLp (fun x ↦ u (x, t)) 2 (volume.restrict Ω) ∧
          (∫ x in Ω, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
          HasWeakVelGradOn Ω (fun x ↦ u (x, t)) (fun x ↦ H (x, t))) ∧
        AEStronglyMeasurable H (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
        IntegrableOn (fun z ↦ velGradNormSq (H z)) (Ω ×ˢ Ioo t₁ t₂) volume ∧
        IsDistributionalMomentumOn Ω t₁ t₂ u H π ∧
        ∀ φ, IsLocalEnergyCutoffOn Ω t₁ φ → ∀ᵐ t ∂volume.restrict (Ioc t₁ t₂),
          (∫ x in Ω, ‖u (x, t)‖ ^ 2 * φ (x, t)) +
            2 * (∫ z in Ω ×ˢ Ioo t₁ t, velGradNormSq (H z) * φ z) ≤ ∫ z in Ω ×ˢ Ioo t₁ t,
              (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
                ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z))) := rfl

/-- Locally suitable weak solution on a slab $\mathbb{R}^3 \times (t_1, t_2)$ ($t_1 < t_2$). -/
def IsLocallySuitableWeakSolutionOnSlab : Prop :=
  t₁ < t₂ ∧ ∀ R : ℝ, 0 < R → IsSuitableWeakSolutionOn (unitBall R) t₁ t₂ u π

lemma isLocallySuitableWeakSolutionOnSlab_def : IsLocallySuitableWeakSolutionOnSlab t₁ t₂ u π =
    (t₁ < t₂ ∧ ∀ R : ℝ, 0 < R → IsSuitableWeakSolutionOn (unitBall R) t₁ t₂ u π) := rfl

/-- Ancient suitable weak solution $(u, \pi)$ on $\mathbb{R}^3 \times (-\infty, 0]$. -/
def IsAncientSuitableWeakSolution : Prop :=
  ∀ T : ℝ, 0 < T → ∀ R : ℝ, 0 < R → IsSuitableWeakSolutionOn (unitBall R) (-T) 0 u π

lemma isAncientSuitableWeakSolution_def : IsAncientSuitableWeakSolution u π =
    (∀ T : ℝ, 0 < T → ∀ R : ℝ, 0 < R → IsSuitableWeakSolutionOn (unitBall R) (-T) 0 u π) := rfl

/-- Regularity of $u$ at $z_0 = (x_0, t_0)$ on a top-closed cylinder $\widehat{Q}(z_0, \delta)$. -/
def IsRegularPointAt : Prop :=
  ∃ δ U, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z₀ δ) ∧
    (∀ t ∈ Ioc (z₀.2 - δ ^ 2) z₀.2, ContDiffOn ℝ ∞ (fun x ↦ U (x, t)) (euclidBall z₀.1 δ)) ∧
    (∀ k, ContinuousOn (fun z ↦ iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1)
        (closedTopParabolicCyl z₀ δ) ∧
      ∃ B, ∀ z ∈ closedTopParabolicCyl z₀ δ, ‖iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1‖ ≤ B) ∧
    u =ᵐ[volume.restrict (closedTopParabolicCyl z₀ δ)] U ∧ ∀ t ∈ Ioc (z₀.2 - δ ^ 2) z₀.2,
      (fun x ↦ u (x, t)) =ᵐ[volume.restrict (euclidBall z₀.1 δ)] (fun x ↦ U (x, t))

lemma isRegularPointAt_def : IsRegularPointAt u z₀ =
    (∃ δ U, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z₀ δ) ∧
      (∀ t ∈ Ioc (z₀.2 - δ ^ 2) z₀.2, ContDiffOn ℝ ∞ (fun x ↦ U (x, t)) (euclidBall z₀.1 δ)) ∧
      (∀ k, ContinuousOn (fun z ↦ iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1)
          (closedTopParabolicCyl z₀ δ) ∧
        ∃ B, ∀ z ∈ closedTopParabolicCyl z₀ δ, ‖iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1‖ ≤ B) ∧
      u =ᵐ[volume.restrict (closedTopParabolicCyl z₀ δ)] U ∧ ∀ t ∈ Ioc (z₀.2 - δ ^ 2) z₀.2,
        (fun x ↦ u (x, t)) =ᵐ[volume.restrict (euclidBall z₀.1 δ)] (fun x ↦ U (x, t))) := rfl

/-- Global backward-cylinder spatial-$C^\infty$ representative on $\mathbb{R}^3 \times (0, T]$. -/
def HasSpatialSmoothRepOnSlab : Prop :=
  0 < T ∧ ∃ U, (∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (fun x ↦ U (x, t))) ∧
    (∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ) ∧
      ∀ k, ContinuousOn (fun q ↦ iteratedFDeriv ℝ k (fun x ↦ U (x, q.2)) q.1)
          (closedTopParabolicCyl z δ) ∧
        ∃ B, ∀ q ∈ closedTopParabolicCyl z δ, ‖iteratedFDeriv ℝ k (fun x ↦ U (x, q.2)) q.1‖ ≤ B) ∧
    u =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] U ∧
    ∀ t ∈ Ioc 0 T, (fun x ↦ u (x, t)) =ᵐ[volume] (fun x ↦ U (x, t))

lemma hasSpatialSmoothRepOnSlab_def : HasSpatialSmoothRepOnSlab u T =
    (0 < T ∧ ∃ U, (∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (fun x ↦ U (x, t))) ∧
      (∀ z ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z δ) ∧
        ∀ k, ContinuousOn (fun q ↦ iteratedFDeriv ℝ k (fun x ↦ U (x, q.2)) q.1)
            (closedTopParabolicCyl z δ) ∧
          ∃ B, ∀ q ∈ closedTopParabolicCyl z δ,
            ‖iteratedFDeriv ℝ k (fun x ↦ U (x, q.2)) q.1‖ ≤ B) ∧
      u =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] U ∧
      ∀ t ∈ Ioc 0 T, (fun x ↦ u (x, t)) =ᵐ[volume] (fun x ↦ U (x, t))) := rfl

/-- Genuine joint space-time smoothness on $\mathbb{R}^3 \times (0, T]$. -/
def IsSmoothOnSlab : Prop :=
  0 < T ∧ ∃ U, ContDiffOn ℝ ∞ U (closedTopSlab T) ∧ u =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] U ∧
    ∀ t ∈ Ioc 0 T, (fun x ↦ u (x, t)) =ᵐ[volume] (fun x ↦ U (x, t))

lemma isSmoothOnSlab_def : IsSmoothOnSlab u T =
    (0 < T ∧ ∃ U, ContDiffOn ℝ ∞ U (closedTopSlab T) ∧ u =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] U ∧
      ∀ t ∈ Ioc 0 T, (fun x ↦ u (x, t)) =ᵐ[volume] (fun x ↦ U (x, t))) := rfl
end PredDefs
section PredicatesAPI
variable {Ω' Ω : Set Vec3} {s₁ s₂ t₁ t₂ T : ℝ} {u₀ w w₁ w₂ : Vec3 → Vec3}
  {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {π : Spacetime3 → ℝ}
@[simp, grind =] lemma isDistributionalDivFreeOn_iff : IsDistributionalDivFreeOn Ω w ↔
    LocallyIntegrableOn w Ω volume ∧ ∀ φ : Vec3 → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ x in Ω, ⟪w x, ∇ φ x⟫ = 0 := Iff.rfl

/-- Restriction of `IsDistributionalDivFreeOn` from $\Omega_2$ to any subset
$\Omega_1 \subseteq \Omega_2$. -/
lemma IsDistributionalDivFreeOn.mono {Ω₁ Ω₂ : Set Vec3} (hsub : Ω₁ ⊆ Ω₂)
    {w : Vec3 → Vec3} (hw : IsDistributionalDivFreeOn Ω₂ w) : IsDistributionalDivFreeOn Ω₁ w :=
  ⟨hw.1.mono_set hsub, fun φ hφ hφ_cs hφ_sub ↦
    (setIntegral_eq_of_compl_zero hsub fun x hx ↦ by
      rw [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hφ_sub hm), inner_zero_right]).trans
      (hw.2 φ hφ hφ_cs (hφ_sub.trans hsub))⟩

/-- Almost-everywhere congruence of `IsDistributionalDivFreeOn` on $\Omega$. -/
lemma IsDistributionalDivFreeOn.congr_ae (hw : IsDistributionalDivFreeOn Ω w₁)
    (hae : w₁ =ᵐ[volume.restrict Ω] w₂) : IsDistributionalDivFreeOn Ω w₂ :=
  ⟨hw.1.congr hae, fun φ hφ hφ_cs hφ_sub ↦
    (integral_congr_ae (hae.symm.mono fun _ hx ↦ congr_arg (fun v ↦ ⟪v, ∇ φ _⟫) hx)).trans
      (hw.2 φ hφ hφ_cs hφ_sub)⟩

@[simp, grind =] lemma isDistributionalCurlFreeOn_iff : IsDistributionalCurlFreeOn Ω w ↔
    LocallyIntegrableOn w Ω volume ∧ ∀ Φ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Ω → ∫ x in Ω, ⟪w x, vecCurl Φ x⟫ = 0 := Iff.rfl

/-- Restriction of `IsDistributionalCurlFreeOn` from $\Omega_2$ to any subset
$\Omega_1 \subseteq \Omega_2$. -/
lemma IsDistributionalCurlFreeOn.mono {Ω₁ Ω₂ : Set Vec3} (hsub : Ω₁ ⊆ Ω₂)
    {w : Vec3 → Vec3} (hw : IsDistributionalCurlFreeOn Ω₂ w) : IsDistributionalCurlFreeOn Ω₁ w :=
  ⟨hw.1.mono_set hsub, fun Φ hΦ hΦ_cs hΦ_sub ↦
    (setIntegral_eq_of_compl_zero hsub fun x hx ↦ by
      rw [vecCurl_of_notMem_tsupport fun hm ↦ hx (hΦ_sub hm), inner_zero_right]).trans
      (hw.2 Φ hΦ hΦ_cs (hΦ_sub.trans hsub))⟩

/-- Almost-everywhere congruence of `IsDistributionalCurlFreeOn` on $\Omega$. -/
lemma IsDistributionalCurlFreeOn.congr_ae (hw : IsDistributionalCurlFreeOn Ω w₁)
    (hae : w₁ =ᵐ[volume.restrict Ω] w₂) : IsDistributionalCurlFreeOn Ω w₂ :=
  ⟨hw.1.congr hae, fun Φ hΦ hΦ_cs hΦ_sub ↦
    (integral_congr_ae (hae.symm.mono fun _ hx ↦ congr_arg (fun v ↦ ⟪v, vecCurl Φ _⟫) hx)).trans
      (hw.2 Φ hΦ hΦ_cs hΦ_sub)⟩

@[simp, grind =] lemma isSolenoidalTestOnSlab_iff {ψ : Spacetime3 → Vec3} :
    IsSolenoidalTestOnSlab t₁ t₂ ψ ↔ ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ univ ×ˢ Ioo t₁ t₂ ∧
      ∀ z : Spacetime3, spatialDiv (fun x ↦ ψ (x, z.2)) z.1 = 0 := Iff.rfl

@[simp, grind =] lemma isLerayHopfWeakSolution_iff :
    IsLerayHopfWeakSolution T u₀ u ↔ 0 < T ∧ MemLp u₀ 2 volume ∧ IsDistributionalDivFreeOn univ u₀ ∧
      AEStronglyMeasurable u (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
      (∀ t ∈ Icc 0 T, LocallyIntegrable (fun x ↦ u (x, t)) volume) ∧
      (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ContinuousOn (fun t ↦ ∫ x, ⟪u (x, t), ψ x⟫) (Icc 0 T) ∧
          ∫ x, ⟪u (x, 0), ψ x⟫ = ∫ x, ⟪u₀ x, ψ x⟫) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), IsDistributionalDivFreeOn univ (fun x ↦ u (x, t))) ∧
      ∃ (E₀ : ℝ) (G : Spacetime3 → VelGrad3), 0 ≤ E₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T), MemLp (fun x ↦ u (x, t)) 2 volume ∧
          (∫ x, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
          HasWeakVelGradOn univ (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) ∧
        AEStronglyMeasurable G (volume.restrict (univ ×ˢ Ioo 0 T)) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G z)) (univ ×ˢ Ioo 0 T) volume ∧
        (∀ ψ, IsSolenoidalTestOnSlab 0 T ψ →
          IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
            velGradPairing (G z) (spatialVelGrad ψ z) -
            convPairing (u z) (spatialVelGrad ψ z)) (univ ×ˢ Ioo 0 T) volume ∧
          ∫ z in univ ×ˢ Ioo 0 T,
            (-⟪u z, timeDerivSpacetime ψ z⟫ + velGradPairing (G z) (spatialVelGrad ψ z) -
              convPairing (u z) (spatialVelGrad ψ z)) = 0) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), (∫ x, ‖u (x, t)‖ ^ 2) +
          2 * ∫ z in univ ×ˢ Ioo 0 t, velGradNormSq (G z) ≤ ∫ x, ‖u₀ x‖ ^ 2 := Iff.rfl

@[simp, grind =] lemma isDistributionalMomentumOn_iff : IsDistributionalMomentumOn Ω t₁ t₂ u G π ↔
    ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω ×ˢ Ioo t₁ t₂ →
      IntegrableOn (fun z ↦ -⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
        π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) (Ω ×ˢ Ioo t₁ t₂) volume ∧
      ∫ z in Ω ×ˢ Ioo t₁ t₂, (-⟪u z, timeDerivSpacetime ψ z⟫ +
        velGradPairing (G z) (spatialVelGrad ψ z) - convPairing (u z) (spatialVelGrad ψ z) -
        π z * spatialDiv (fun x ↦ ψ (x, z.2)) z.1) = 0 := Iff.rfl

private lemma eventuallyEq_zero_slices_of_notMem_tsupport {E : Type*} [Zero E]
    {f : Spacetime3 → E} {z : Spacetime3} (hz : z ∉ tsupport f) :
    (fun x ↦ f (x, z.2)) =ᶠ[𝓝 z.1] 0 ∧ (fun s ↦ f (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
  let hev : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  ⟨hev.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt,
    hev.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt⟩

/-- Restriction of `IsDistributionalMomentumOn` to a smaller space-time cylinder
$\Omega' \times (s_1, s_2) \subseteq \Omega \times (t_1, t_2)$. -/
lemma IsDistributionalMomentumOn.mono (hmom : IsDistributionalMomentumOn Ω t₁ t₂ u G π)
    (hsubΩ : Ω' ⊆ Ω) (ht₁ : t₁ ≤ s₁) (ht₂ : s₂ ≤ t₂) :
    IsDistributionalMomentumOn Ω' s₁ s₂ u G π := by
  have hsubQ : Ω' ×ˢ Ioo s₁ s₂ ⊆ Ω ×ˢ Ioo t₁ t₂ := prod_mono hsubΩ (Ioo_subset_Ioo ht₁ ht₂)
  intro ψ hψ hψ_cs hψ_sub
  obtain ⟨hint, heq⟩ := hmom ψ hψ hψ_cs (hψ_sub.trans hsubQ)
  refine ⟨hint.mono_set hsubQ, (setIntegral_eq_of_compl_zero hsubQ fun z hz ↦ ?_).trans heq⟩
  obtain ⟨hev_x, hev_s⟩ := eventuallyEq_zero_slices_of_notMem_tsupport fun hm ↦ hz (hψ_sub hm)
  have ht0 : timeDerivSpacetime ψ z = 0 := by rw [timeDerivSpacetime_apply, hev_s.deriv_eq]; simp
  have hg0 : spatialVelGrad ψ z = 0 := by
    ext i j; have hi : (fun x ↦ ψ (x, z.2) i) =ᶠ[𝓝 z.1] 0 :=
      hev_x.mono fun _ hx ↦ congr_arg (fun v : Vec3 ↦ v i) hx
    rw [spatialVelGrad_apply, gradient, hi.fderiv_eq]; simp
  rw [ht0, hg0, spatialDiv_of_notMem_tsupport (notMem_tsupport_iff_eventuallyEq.mpr hev_x)]
  simp [velGradPairing, convPairing]

@[simp, grind =] lemma isLocalEnergyCutoffOn_iff {φ : Spacetime3 → ℝ} :
    IsLocalEnergyCutoffOn Ω t₁ φ ↔ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ω ×ˢ Ioi t₁ ∧ ∀ z, 0 ≤ φ z := Iff.rfl

@[simp, grind =] lemma isSuitableWeakSolutionOn_iff : IsSuitableWeakSolutionOn Ω t₁ t₂ u π ↔
    IsOpen Ω ∧ t₁ < t₂ ∧ AEStronglyMeasurable u (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
      AEStronglyMeasurable π (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
      IntegrableOn (fun z ↦ |π z| ^ (3 / 2 : ℝ)) (Ω ×ˢ Ioo t₁ t₂) volume ∧
      (∀ t ∈ Ioc t₁ t₂, LocallyIntegrableOn (fun x ↦ u (x, t)) Ω volume) ∧
      (∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        ContinuousOn (fun t ↦ ∫ x in Ω, ⟪u (x, t), ψ x⟫) (Ioc t₁ t₂)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), IsDistributionalDivFreeOn Ω (fun x ↦ u (x, t))) ∧
      ∃ (E₀ : ℝ) (G : Spacetime3 → VelGrad3), 0 ≤ E₀ ∧
        (∀ᵐ t ∂volume.restrict (Ioo t₁ t₂), MemLp (fun x ↦ u (x, t)) 2 (volume.restrict Ω) ∧
          (∫ x in Ω, ‖u (x, t)‖ ^ 2) ≤ E₀ ∧
          HasWeakVelGradOn Ω (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) ∧
        AEStronglyMeasurable G (volume.restrict (Ω ×ˢ Ioo t₁ t₂)) ∧
        IntegrableOn (fun z ↦ velGradNormSq (G z)) (Ω ×ˢ Ioo t₁ t₂) volume ∧
        IsDistributionalMomentumOn Ω t₁ t₂ u G π ∧
        ∀ φ, IsLocalEnergyCutoffOn Ω t₁ φ → ∀ᵐ t ∂volume.restrict (Ioc t₁ t₂),
          (∫ x in Ω, ‖u (x, t)‖ ^ 2 * φ (x, t)) +
            2 * (∫ z in Ω ×ˢ Ioo t₁ t, velGradNormSq (G z) * φ z) ≤ ∫ z in Ω ×ˢ Ioo t₁ t,
              (‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
                ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)) := Iff.rfl

/-- Restriction monotonicity of `IsSuitableWeakSolutionOn` to $\Omega' \times (s_1, s_2]$. -/
theorem IsSuitableWeakSolutionOn.mono (h : IsSuitableWeakSolutionOn Ω t₁ t₂ u π) (hΩ' : IsOpen Ω')
    (hsubΩ : Ω' ⊆ Ω) (hs : s₁ < s₂) (ht₁ : t₁ ≤ s₁) (ht₂ : s₂ ≤ t₂) :
    IsSuitableWeakSolutionOn Ω' s₁ s₂ u π := by
  obtain ⟨hΩ, _, hu_m, hπ_m, hπ_int, hu_loc, hu_cont, hdiv, E₀, G, hE₀, hslice, hG_m, hG_int, hmom,
    hlocE⟩ := h
  have hsubIoo : Ioo s₁ s₂ ⊆ Ioo t₁ t₂ := Ioo_subset_Ioo ht₁ ht₂
  have hsubIoc : Ioc s₁ s₂ ⊆ Ioc t₁ t₂ := Ioc_subset_Ioc ht₁ ht₂
  have hsubQ : Ω' ×ˢ Ioo s₁ s₂ ⊆ Ω ×ˢ Ioo t₁ t₂ := prod_mono hsubΩ hsubIoo
  refine ⟨hΩ', hs, hu_m.mono_measure (Measure.restrict_mono hsubQ le_rfl),
    hπ_m.mono_measure (Measure.restrict_mono hsubQ le_rfl), hπ_int.mono_set hsubQ,
    fun t ht ↦ (hu_loc t (hsubIoc ht)).mono_set hsubΩ, fun ψ hψ hψ_cs hψ_sub ↦ ?_,
    (ae_restrict_of_ae_restrict_of_subset hsubIoo hdiv).mono fun _ hd ↦ hd.mono hsubΩ,
    E₀, G, hE₀, ?_, hG_m.mono_measure (Measure.restrict_mono hsubQ le_rfl), hG_int.mono_set hsubQ,
    hmom.mono hsubΩ ht₁ ht₂, ?_⟩
  · rw [show (fun t ↦ ∫ x in Ω', ⟪u (x, t), ψ x⟫) = fun t ↦ ∫ x in Ω, ⟪u (x, t), ψ x⟫ from
      funext fun t ↦ setIntegral_eq_of_compl_zero hsubΩ fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_sub hm), inner_zero_right]]
    exact (hu_cont ψ hψ hψ_cs (hψ_sub.trans hsubΩ)).mono hsubIoc
  · refine (ae_restrict_of_ae_restrict_of_subset hsubIoo hslice).mono fun t ⟨hlp, hle, hw⟩ ↦
      ⟨hlp.mono_measure (Measure.restrict_mono hsubΩ le_rfl),
        (setIntegral_mono_set hlp.norm.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hsubΩ.eventuallySubset).trans hle, hw.mono hsubΩ⟩
  · intro φ hφ
    have hφ_big : IsLocalEnergyCutoffOn Ω t₁ φ :=
      ⟨hφ.1, hφ.2.1, hφ.2.2.1.trans (prod_mono hsubΩ (Ioi_subset_Ioi ht₁)), hφ.2.2.2⟩
    refine (ae_restrict_of_ae_restrict_of_subset hsubIoc (hlocE φ hφ_big)).mono fun t hineq ↦ ?_
    have hsdiff : ∀ g : Spacetime3 → ℝ, (∀ z, z ∉ tsupport φ → g z = 0) →
        ∫ z in Ω' ×ˢ Ioo s₁ t, g z = ∫ z in Ω ×ˢ Ioo t₁ t, g z := fun g hg ↦
      (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (hΩ.measurableSet.prod measurableSet_Ioo).nullMeasurableSet
        (prod_mono hsubΩ (Ioo_subset_Ioo ht₁ le_rfl)) (Eventually.of_forall fun z ⟨hb, hnb⟩ ↦
          hg z fun hm ↦ hnb ⟨(hφ.2.2.1 hm).1, (hφ.2.2.1 hm).2, hb.2.2⟩)).symm
    have h1 := setIntegral_eq_of_compl_zero (μ := volume) (f := fun x ↦ ‖u (x, t)‖ ^ 2 * φ (x, t))
      hsubΩ fun x hx' ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ hx' (hφ.2.2.1 hm).1), mul_zero]
    have h2 := hsdiff (fun z ↦ velGradNormSq (G z) * φ z) fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have h3 := hsdiff (fun z ↦
      ‖u z‖ ^ 2 * (deriv (fun s ↦ φ (z.1, s)) z.2 + Δ (fun x ↦ φ (x, z.2)) z.1) +
        ⟪u z, ∇ (fun x ↦ φ (x, z.2)) z.1⟫ * (‖u z‖ ^ 2 + 2 * π z)) fun z hz ↦ by
      obtain ⟨hev_x, hev_s⟩ := eventuallyEq_zero_slices_of_notMem_tsupport hz
      have hx_not := notMem_tsupport_iff_eventuallyEq.mpr hev_x
      have hdt0 : deriv (fun s ↦ φ (z.1, s)) z.2 = 0 := by rw [hev_s.deriv_eq]; simp
      have hlap0 : Δ (fun x ↦ φ (x, z.2)) z.1 = 0 := image_eq_zero_of_notMem_tsupport
        fun hm ↦ hx_not (TauCeti.tsupport_laplacian_subset _ hm)
      simp [hdt0, hlap0, TauCeti.gradient_of_notMem_tsupport hx_not]
    rwa [h1, h2, h3]

@[simp, grind =] lemma isLocallySuitableWeakSolutionOnSlab_iff :
    IsLocallySuitableWeakSolutionOnSlab t₁ t₂ u π ↔
      t₁ < t₂ ∧ ∀ R : ℝ, 0 < R → IsSuitableWeakSolutionOn (unitBall R) t₁ t₂ u π := Iff.rfl

/-- Every global suitable weak solution on $\mathbb{R}^3 \times (t_1, t_2)$ is locally suitable. -/
theorem IsSuitableWeakSolutionOn.isLocallySuitableWeakSolutionOnSlab
    (h : IsSuitableWeakSolutionOn univ t₁ t₂ u π) :
    IsLocallySuitableWeakSolutionOnSlab t₁ t₂ u π :=
  ⟨h.2.1, fun _ _ ↦ h.mono isOpen_ball (subset_univ _) h.2.1 le_rfl le_rfl⟩

@[simp, grind =] lemma isAncientSuitableWeakSolution_iff : IsAncientSuitableWeakSolution u π ↔
    ∀ T : ℝ, 0 < T → ∀ R : ℝ, 0 < R → IsSuitableWeakSolutionOn (unitBall R) (-T) 0 u π := Iff.rfl

/-- Every ancient suitable weak solution is suitable on $Q(z_0, r)$ ($z_0.2 \le 0$, $r > 0$). -/
theorem IsAncientSuitableWeakSolution.suitableOn_parabolicCyl
    (h : IsAncientSuitableWeakSolution u π) {z₀ : Spacetime3} (hz₀ : z₀.2 ≤ 0) {r : ℝ}
    (hr : 0 < r) : IsSuitableWeakSolutionOn (euclidBall z₀.1 r) (z₀.2 - r ^ 2) z₀.2 u π :=
  (h (-z₀.2 + r ^ 2 + 1) (by nlinarith [sq_pos_of_pos hr]) (‖z₀.1‖ + r + 1) (by positivity)).mono
    isOpen_ball (fun x hx ↦ mem_unitBall_iff.mpr <| by
      have htri := norm_le_insert' x z₀.1
      rw [mem_euclidBall_iff, dist_eq_norm] at hx; linarith)
    (by nlinarith [sq_pos_of_pos hr]) (by linarith) hz₀

@[simp, grind =] lemma isRegularPointAt_iff {z₀ : Spacetime3} :
    IsRegularPointAt u z₀ ↔ ∃ δ U, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z₀ δ) ∧
      (∀ t ∈ Ioc (z₀.2 - δ ^ 2) z₀.2, ContDiffOn ℝ ∞ (fun x ↦ U (x, t)) (euclidBall z₀.1 δ)) ∧
      (∀ k, ContinuousOn (fun z ↦ iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1)
          (closedTopParabolicCyl z₀ δ) ∧
        ∃ B, ∀ z ∈ closedTopParabolicCyl z₀ δ, ‖iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1‖ ≤ B) ∧
      u =ᵐ[volume.restrict (closedTopParabolicCyl z₀ δ)] U ∧ ∀ t ∈ Ioc (z₀.2 - δ ^ 2) z₀.2,
        (fun x ↦ u (x, t)) =ᵐ[volume.restrict (euclidBall z₀.1 δ)] (fun x ↦ U (x, t)) := Iff.rfl

@[simp, grind =] lemma hasSpatialSmoothRepOnSlab_iff :
    HasSpatialSmoothRepOnSlab u T ↔ 0 < T ∧ ∃ U, (∀ t ∈ Ioc 0 T, ContDiff ℝ ∞ (fun x ↦ U (x, t))) ∧
      (∀ z₀ ∈ closedTopSlab T, ∃ δ, 0 < δ ∧ ContinuousOn U (closedTopParabolicCyl z₀ δ) ∧
        ∀ k, ContinuousOn (fun z ↦ iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1)
            (closedTopParabolicCyl z₀ δ) ∧
          ∃ B, ∀ z ∈ closedTopParabolicCyl z₀ δ,
            ‖iteratedFDeriv ℝ k (fun x ↦ U (x, z.2)) z.1‖ ≤ B) ∧
      u =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] U ∧
      ∀ t ∈ Ioc 0 T, (fun x ↦ u (x, t)) =ᵐ[volume] (fun x ↦ U (x, t)) := Iff.rfl

@[simp, grind =] lemma isSmoothOnSlab_iff :
    IsSmoothOnSlab u T ↔ 0 < T ∧ ∃ U, ContDiffOn ℝ ∞ U (closedTopSlab T) ∧
      u =ᵐ[volume.restrict (univ ×ˢ Ioo 0 T)] U ∧
      ∀ t ∈ Ioc 0 T, (fun x ↦ u (x, t)) =ᵐ[volume] (fun x ↦ U (x, t)) := Iff.rfl
end PredicatesAPI
/-! ### Parabolic rescaling and scaled functionals $A, C, D, E$ -/
section Scaling
variable (lam mu : ℝ) (u : Spacetime3 → Vec3) (G : Spacetime3 → VelGrad3) (π : Spacetime3 → ℝ)
  (z₀ z : Spacetime3) (r : ℝ)
/-- Parabolic velocity rescaling $u_\lambda(x, t) = \lambda u(\lambda x, \lambda^2 t)$. -/
def rescaleVel : Vec3 := lam • u (parabolicPointScale lam z)

@[simp, grind =] lemma rescaleVel_apply :
    rescaleVel lam u z = lam • u (parabolicPointScale lam z) := rfl

lemma rescaleVel_def : rescaleVel lam u = fun z ↦ lam • u (parabolicPointScale lam z) := rfl

@[simp, grind =] theorem rescaleVel_one : rescaleVel 1 u = u := by ext z i; simp [rescaleVel]

/-- Semigroup composition law for parabolic velocity rescaling. -/
theorem rescaleVel_rescaleVel : rescaleVel mu (rescaleVel lam u) = rescaleVel (lam * mu) u := by
  ext z; simp [rescaleVel_apply, smul_smul, mul_comm]

/-- Parabolic gradient rescaling $G_\lambda(x, t) = \lambda^2 G(\lambda x, \lambda^2 t)$. -/
def rescaleVelGrad : VelGrad3 := fun i j ↦ lam ^ 2 * G (parabolicPointScale lam z) i j

@[simp, grind =] lemma rescaleVelGrad_apply (i j : Fin 3) :
    rescaleVelGrad lam G z i j = lam ^ 2 * G (parabolicPointScale lam z) i j := rfl

lemma rescaleVelGrad_def :
    rescaleVelGrad lam G = fun z i j ↦ lam ^ 2 * G (parabolicPointScale lam z) i j := rfl

@[simp, grind =] theorem rescaleVelGrad_one : rescaleVelGrad 1 G = G := by
  ext z i j; simp [rescaleVelGrad]

/-- Semigroup composition law for parabolic velocity-gradient rescaling. -/
theorem rescaleVelGrad_rescaleVelGrad :
    rescaleVelGrad mu (rescaleVelGrad lam G) = rescaleVelGrad (lam * mu) G := by
  ext z i j; rw [rescaleVelGrad_apply, rescaleVelGrad_apply, rescaleVelGrad_apply,
    parabolicPointScale_parabolicPointScale, mul_comm mu lam]; ring

/-- Parabolic pressure rescaling $\pi_\lambda(x, t) = \lambda^2 \pi(\lambda x, \lambda^2 t)$. -/
def rescalePress : ℝ := lam ^ 2 * π (parabolicPointScale lam z)

@[simp, grind =] lemma rescalePress_apply :
    rescalePress lam π z = lam ^ 2 * π (parabolicPointScale lam z) := rfl

lemma rescalePress_def : rescalePress lam π = fun z ↦ lam ^ 2 * π (parabolicPointScale lam z) := rfl

@[simp, grind =] theorem rescalePress_one : rescalePress 1 π = π := by ext z; simp [rescalePress]

/-- Semigroup composition law for parabolic pressure rescaling. -/
theorem rescalePress_rescalePress :
    rescalePress mu (rescalePress lam π) = rescalePress (lam * mu) π := by
  ext z; rw [rescalePress_apply, rescalePress_apply, rescalePress_apply,
    parabolicPointScale_parabolicPointScale, mul_comm mu lam]; ring

/-- Guarded essential-supremum slice $L^2$ finiteness predicate on $Q(z_0, r)$. -/
def HasSliceL2BoundOn : Prop := ∃ B, 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
  MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
    (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ B

lemma hasSliceL2BoundOn_def : HasSliceL2BoundOn u z₀ r = (∃ B, 0 ≤ B ∧
    ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
        (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ B) := rfl

@[simp, grind =] lemma hasSliceL2BoundOn_iff {u : Spacetime3 → Vec3} {z₀ : Spacetime3} {r : ℝ} :
    HasSliceL2BoundOn u z₀ r ↔ ∃ B, 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
        (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ B := Iff.rfl

/-- Scale-invariant kinetic-energy functional $A(u; z_0, r)$ via `sInf` of upper bounds. -/
def scaledEnergyA : ℝ :=
  r⁻¹ * sInf {B : ℝ | 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
    MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
      (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ B}

lemma scaledEnergyA_def : scaledEnergyA u z₀ r = r⁻¹ * sInf {B : ℝ | 0 ≤ B ∧
    ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
        (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ B} := rfl

@[simp] lemma scaledEnergyA_zero_right : scaledEnergyA u z₀ 0 = 0 := by simp [scaledEnergyA_def]

/-- Origin-centered kinetic-energy functional $A(u; r) = A(u; (0, 0), r)$. -/
def scaledEnergyAOrigin : ℝ := scaledEnergyA u (0, 0) r

@[simp, grind =] lemma scaledEnergyAOrigin_apply :
    scaledEnergyAOrigin u r = scaledEnergyA u (0, 0) r := rfl

/-- Scale-invariant $L^3$ velocity functional $C(u; z_0, r) = r^{-2} \iint_{Q(z_0, r)} \|u\|^3$. -/
def scaledL3VelC : ℝ := (r ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ r, ‖u z‖ ^ 3

@[simp, grind =] lemma scaledL3VelC_apply :
    scaledL3VelC u z₀ r = (r ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ r, ‖u z‖ ^ 3 := rfl

/-- Origin-centered $L^3$ velocity functional $C(u; r) = C(u; (0, 0), r)$. -/
def scaledL3VelCOrigin : ℝ := scaledL3VelC u (0, 0) r

@[simp, grind =] lemma scaledL3VelCOrigin_apply :
    scaledL3VelCOrigin u r = scaledL3VelC u (0, 0) r := rfl

/-- Scale-invariant $L^{3/2}$ pressure functional $D(\pi; z_0, r)$. -/
def scaledPressureD : ℝ := (r ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ r, |π z| ^ (3 / 2 : ℝ)

@[simp, grind =] lemma scaledPressureD_apply :
    scaledPressureD π z₀ r = (r ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ r, |π z| ^ (3 / 2 : ℝ) := rfl

/-- Origin-centered $L^{3/2}$ pressure functional $D(\pi; r) = D(\pi; (0, 0), r)$. -/
def scaledPressureDOrigin : ℝ := scaledPressureD π (0, 0) r

@[simp, grind =] lemma scaledPressureDOrigin_apply :
    scaledPressureDOrigin π r = scaledPressureD π (0, 0) r := rfl

/-- Scale-invariant Dirichlet dissipation functional $E(u; z_0, r)$. -/
def scaledDirichletE : ℝ := r⁻¹ *
  ∫ t in Ioo (z₀.2 - r ^ 2) z₀.2, sliceDirichletIntegral (euclidBall z₀.1 r) (fun x ↦ u (x, t))

@[simp, grind =] lemma scaledDirichletE_apply : scaledDirichletE u z₀ r = r⁻¹ *
    ∫ t in Ioo (z₀.2 - r ^ 2) z₀.2,
      sliceDirichletIntegral (euclidBall z₀.1 r) (fun x ↦ u (x, t)) := rfl

/-- Origin-centered Dirichlet dissipation functional $E(u; r) = E(u; (0, 0), r)$. -/
def scaledDirichletEOrigin : ℝ := scaledDirichletE u (0, 0) r

@[simp, grind =] lemma scaledDirichletEOrigin_apply :
    scaledDirichletEOrigin u r = scaledDirichletE u (0, 0) r := rfl
end Scaling
/-! ### Scaled energy and Dirichlet dissipation API -/
/-- Nonnegativity $A(u; z_0, r) \ge 0$ of the scaled kinetic-energy functional for $r \ge 0$. -/
theorem scaledEnergyA_nonneg (u : Spacetime3 → Vec3) (z₀ : Spacetime3) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ scaledEnergyA u z₀ r := by
  rw [scaledEnergyA_def]; refine mul_nonneg (inv_nonneg.mpr hr) ?_
  by_cases hne : {B : ℝ | 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
        (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ B}.Nonempty
  exacts [le_csInf hne fun _ hB ↦ hB.1, by rw [not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]]

/-- Essential slice $L^2$ upper bound $\int_{B(x_0, r)} \|u(x, t)\|^2 \le r \, A(u; z_0, r)$. -/
theorem ae_setIntegral_ball_norm_sq_le_scaledEnergyA {u : Spacetime3 → Vec3}
    {z₀ : Spacetime3} {r : ℝ} (hr : 0 < r) (hbdd : HasSliceL2BoundOn u z₀ r) :
    ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
        (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ r * scaledEnergyA u z₀ r := by
  let S : Set ℝ := {B : ℝ | 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
    MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
      (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ B}
  obtain ⟨B₀, hB₀_nn, hB₀_ae⟩ := hbdd
  have hS_ne : S.Nonempty := ⟨B₀, hB₀_nn, hB₀_ae⟩
  rw [show r * scaledEnergyA u z₀ r = sInf S by
    dsimp only [S]; rw [scaledEnergyA_def, mul_inv_cancel_left₀ hr.ne']]
  have hall : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ sInf S + ((n : ℝ) + 1)⁻¹ := fun n ↦
    let ⟨Bn, hBn_S, hBn_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (lt_add_of_pos_right (sInf S) (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
    hBn_S.2.mono fun _ ht ↦ ht.2.trans hBn_lt.le
  refine (hB₀_ae.and (ae_all_iff.mpr hall)).mono fun t ⟨⟨hlp, _⟩, hseq⟩ ↦
    ⟨hlp, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hle : ((n : ℝ) + 1)⁻¹ ≤ ε := (inv_le_comm₀ hε (by positivity)).mp (hn.le.trans (by linarith))
  linarith [hseq n]

/-- Characterization of $A(u; z_0, r) \le M$ under `HasSliceL2BoundOn u z₀ r` ($r > 0$). -/
theorem scaledEnergyA_le_iff {u : Spacetime3 → Vec3} {z₀ : Spacetime3} {r M : ℝ}
    (hr : 0 < r) (hbdd : HasSliceL2BoundOn u z₀ r) : scaledEnergyA u z₀ r ≤ M ↔
      0 ≤ M ∧ ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
        r⁻¹ * (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ M := by
  let S : Set ℝ := {B : ℝ | 0 ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
    MemLp (fun x ↦ u (x, t)) 2 (volume.restrict (euclidBall z₀.1 r)) ∧
      (∫ x in euclidBall z₀.1 r, ‖u (x, t)‖ ^ 2) ≤ B}
  refine ⟨fun hle ↦ ⟨(scaledEnergyA_nonneg u z₀ hr.le).trans hle,
    (ae_setIntegral_ball_norm_sq_le_scaledEnergyA hr hbdd).mono fun t ht ↦
      (inv_mul_le_iff₀ hr).mpr (ht.2.trans (mul_le_mul_of_nonneg_left hle hr.le))⟩, ?_⟩
  rintro ⟨hM_nn, hae⟩; obtain ⟨_, _, hB₀_ae⟩ := hbdd
  have hmem : r * M ∈ S := ⟨mul_nonneg hr.le hM_nn,
    (hB₀_ae.and hae).mono fun t ⟨⟨hlp, _⟩, ht⟩ ↦ ⟨hlp, (inv_mul_le_iff₀ hr).mp ht⟩⟩
  rw [scaledEnergyA_def]; exact (inv_mul_le_iff₀ hr).mpr (csInf_le ⟨0, fun _ hB ↦ hB.1⟩ hmem)

/-- Space-time Bochner integral formula for `scaledDirichletE u z₀ r` from `HasWeakVelGradOn`. -/
theorem scaledDirichletE_eq_of_hasWeakVelGradOn {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {r : ℝ}
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ r) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 r) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    scaledDirichletE u z₀ r = r⁻¹ * ∫ z in parabolicCyl z₀ r, velGradNormSq (G z) := by
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ r) =
      (volume.restrict (euclidBall z₀.1 r)).prod (volume.restrict (Ioo (z₀.2 - r ^ 2) z₀.2)) := by
    rw [parabolicCyl_def, euclidBall_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hG_prod := hprod ▸ hG_int.integrable
  have hslice_int := ((integrable_prod_iff' hG_prod.aestronglyMeasurable).mp hG_prod).1
  rw [scaledDirichletE_apply, show (∫ z in parabolicCyl z₀ r, velGradNormSq (G z)) = _ from
    hprod ▸ integral_prod_symm _ hG_prod]
  congr 1; exact integral_congr_ae ((hw.and hslice_int).mono fun t ⟨hwt, hint_t⟩ ↦
    sliceDirichletIntegral_eq_of_hasWeakVelGradOn isOpen_ball
      (memLp_velGrad_of_hasWeakVelGradOn hwt hint_t) hwt)
end IncompressibleNavierStokes
end

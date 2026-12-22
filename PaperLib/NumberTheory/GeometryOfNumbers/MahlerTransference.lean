module

public import PaperLib.Geometry.Convex.Polar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima

import TauCeti.Algebra.Module.ZLattice.Covolume
import TauCeti.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.L1Ball
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Box
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Crosspolytope
import TauCeti.NumberTheory.GeometryOfNumbers.BoxMinima
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond

/-!
# Auerbach Bases, Polar Volume Products, and Mahler's Transference Theorems

This module develops the polar convex-body and dual-lattice geometry of numbers on
finite-dimensional real inner product spaces, building on `PaperLib.Geometry.Convex.Polar`,
`TauCeti.Algebra.Module.ZLattice.Dual`, `TauCeti.Algebra.Module.ZLattice.Covolume`,
`TauCeti.Algebra.Module.ZLattice.SuccessiveMinima`, and
`TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond`:

- **Polar gauge Cauchy–Schwarz and Mahler volume (`ConvexBody.mahlerVolume`)**: polar gauge bounds
  $\langle x, y \rangle \le g_K(x) \, g_{K^\circ}(y)$ and $|\langle x, y \rangle| \le g_K(x) \,
  g_{K^\circ}(y)$, symmetry of $K^\circ$, and $\mathcal{M}(K) = \mathrm{vol}(K) \,
  \mathrm{vol}(K^\circ)$ with positivity and bipolar/homothety/isometric invariance.
- **Auerbach's biorthogonal basis theorem (`ConvexBody.exists_polar_auerbach_basis`)**: dual
  $\mathbb{R}$-bases $u, v$ with $\langle v_i, u_j \rangle = \delta_{ij}$, $u_i \in K$, and
  $\pm v_i \in K^\circ$ for any convex body $K$ with $0 \in \mathrm{int}(K)$.
- **Blaschke–Santaló–Mahler volume bounds and transference**:
  $1 \le \lambda_i(L, K) \, \lambda_j(L^\vee, K^\circ)$ for $\dim_{\mathbb{R}} E \le i + j + 1$,
  $4^n / (n!)^2 \le \mathcal{M}(K) \le 4^n$, and
  $1 \le \lambda_i(L, K) \, \lambda_{n - 1 - i}(L^\vee, K^\circ) \le (n!)^2$.
- **Cube–cross-polytope sharpness (`ConvexBody.euclideanUnitCube`,
  `ConvexBody.euclideanUnitCrosspolytope`)**: $Q_n^\circ = C_n$, $\mathcal{M}(Q_n) = 4^n / n!$, and
  $\lambda_i(\mathbb{Z}^n, Q_n) \, \lambda_{n - 1 - i}((\mathbb{Z}^n)^\vee, C_n) = 1$.

## Main declarations

- `ConvexBody.mahlerVolume`: Mahler polar volume product $\mathrm{vol}(K) \, \mathrm{vol}(K^\circ)$.
- `ConvexBody.inner_le_gauge_mul_gauge_polarBody`, `ConvexBody.neg_mem_polarBody`,
  `ConvexBody.abs_inner_le_gauge_mul_gauge_polarBody`: polar gauge Cauchy–Schwarz inequalities.
- `ConvexBody.mahlerVolume_pos`, `ConvexBody.mahlerVolume_polarBody`,
  `ConvexBody.mahlerVolume_smul`, `ConvexBody.mahlerVolume_map_linearIsometryEquiv`: Mahler volume
  positivity and invariance.
- `ConvexBody.exists_polar_auerbach_basis`: Auerbach's biorthogonal basis theorem for convex bodies.
- `ZLattice.one_le_successiveMin_mul_successiveMin_dual_of_finrank_le`,
  `ZLattice.one_le_successiveMin_mul_successiveMin_dual_rev`,
  `ZLattice.one_le_prod_successiveMin_mul_prod_successiveMin_dual`: Mahler's lower transference.
- `ConvexBody.four_pow_div_factorial_sq_le_mahlerVolume`, `ConvexBody.mahlerVolume_le_four_pow`,
  `ConvexBody.mahlerVolume_bounds`: universal Blaschke–Santaló–Mahler volume bounds.
- `ZLattice.prod_successiveMin_mul_prod_successiveMin_dual_le_factorial_sq`,
  `ZLattice.successiveMin_mul_successiveMin_dual_rev_le_factorial_sq`,
  `ZLattice.mahler_transference_bounds`: Mahler's upper and two-sided transference theorems.
- `ConvexBody.euclideanUnitCube`, `ConvexBody.euclideanUnitCrosspolytope`,
  `ConvexBody.polarBody_euclideanUnitCube`, `ConvexBody.mahlerVolume_euclideanUnitCube`,
  `ZLattice.successiveMin_mul_successiveMin_dual_rev_euclideanUnitCube`: cube–cross-polytope
  polarity, Mahler volume, and lower transference sharpness.

## References

* Youjiang Lin, Gangsong Leng, *Convex Bodies With Minimal Volume Product in R^2 --- A New
  Proof*, arXiv:1005.3739 (2010) (source licensed under CC BY 3.0).
-/

public section

open MeasureTheory Module Set Submodule
open LinearMap (BilinForm)
open scoped Pointwise RealInnerProductSpace Topology

/-! ### Polar Gauge Inequalities and Transformations of Polar Convex Bodies -/

namespace ConvexBody

section PolarGauge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One-Sided Polar Gauge Cauchy–Schwarz**: for $0 \in \mathrm{int}(K)$ and all $x, y \in E$,
$\langle x, y \rangle \le g_K(x) \, g_{K^\circ}(y)$. -/
theorem inner_le_gauge_mul_gauge_polarBody {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (x y : E) :
    ⟪x, y⟫ ≤ gauge (K : Set E) x * gauge (K.polarBody hK : Set E) y := by
  by_cases hy : y = 0
  · simp [hy]
  have hgy : 0 < gauge (K.polarBody hK : Set E) y :=
    (ConvexBody.gauge_pos_iff (K.zero_mem_interior_polarBody hK)).mpr hy
  have hyP : (gauge (K.polarBody hK : Set E) y)⁻¹ • y ∈ K.polarBody hK :=
    (Set.mem_smul_set_iff_inv_smul_mem₀ hgy.ne' _ _).mp
      ((ConvexBody.gauge_le_iff_mem_smul (K.zero_mem_interior_polarBody hK) hgy).mp le_rfl)
  have hle := (K.polarBody hK).inner_le_innerSupportFun x hyP
  rw [← K.gauge_eq_innerSupportFun_polarBody hK x, real_inner_smul_left] at hle
  calc ⟪x, y⟫ = ((gauge (K.polarBody hK : Set E) y)⁻¹ * ⟪y, x⟫) *
          gauge (K.polarBody hK : Set E) y := by rw [real_inner_comm]; field_simp [hgy.ne']
    _ ≤ gauge (K : Set E) x * gauge (K.polarBody hK : Set E) y :=
        mul_le_mul_of_nonneg_right hle hgy.le

/-- If a convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$ is origin-symmetric
($x \in K \implies -x \in K$), then its polar body $K^\circ$ is also origin-symmetric. -/
theorem neg_mem_polarBody {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ K, -x ∈ K) {y : E} (hy : y ∈ K.polarBody hK) :
    -y ∈ K.polarBody hK := by
  rw [mem_polarBody] at hy ⊢
  exact fun x hx ↦ by rw [inner_neg_right, ← inner_neg_left]; exact hy (-x) (hsymm x hx)

/-- Symmetric membership `-y ∈ K.polarBody hK ↔ y ∈ K.polarBody hK` for origin-symmetric $K$. -/
theorem neg_mem_polarBody_iff {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    (hsymm : ∀ x ∈ K, -x ∈ K) {y : E} :
    -y ∈ K.polarBody hK ↔ y ∈ K.polarBody hK :=
  ⟨fun h ↦ neg_neg y ▸ K.neg_mem_polarBody hK hsymm h, K.neg_mem_polarBody hK hsymm⟩

/-- **Symmetric Polar Gauge Cauchy–Schwarz**: for origin-symmetric $K$ with $0 \in \mathrm{int}(K)$
and all $x, y \in E$, $|\langle x, y \rangle| \le g_K(x) \, g_{K^\circ}(y)$. -/
theorem abs_inner_le_gauge_mul_gauge_polarBody {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) (x y : E) :
    |⟪x, y⟫| ≤ gauge (K : Set E) x * gauge (K.polarBody hK : Set E) y := by
  refine abs_le.mpr ⟨?_, K.inner_le_gauge_mul_gauge_polarBody hK x y⟩
  have h := K.inner_le_gauge_mul_gauge_polarBody hK (-x) y
  rw [inner_neg_left, gauge_neg hsymm] at h; linarith

/-- Positive scalar dilation $c > 0$ preserves $0 \in \mathrm{int}(K)$ for any convex body $K$. -/
theorem zero_mem_interior_smul {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {c : ℝ} (hc : 0 < c) : (0 : E) ∈ interior ((c • K : ConvexBody E) : Set E) := by
  rw [coe_smul]
  exact mem_interior.mpr ⟨c • interior (K : Set E), Set.smul_set_mono interior_subset,
    isOpen_interior.smul₀ hc.ne', ⟨0, hK, smul_zero c⟩⟩

/-- Under positive scalar dilation $c > 0$, $(c K)^\circ = c^{-1} K^\circ$ as convex bodies. -/
@[simp, grind =]
theorem polarBody_smul {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {c : ℝ} (hc : 0 < c) :
    (c • K).polarBody (K.zero_mem_interior_smul hK hc) = c⁻¹ • K.polarBody hK := by
  exact ConvexBody.ext (by
    rw [coe_polarBody, coe_smul, coe_smul, coe_polarBody, InnerProductSpace.oneSidedPolar_smul hc])

/-- Applying a linear isometric equivalence $U \colon E \xrightarrow{\sim} F$ between real inner
product spaces preserves $0 \in \mathrm{int}(K)$. -/
theorem zero_mem_interior_map_linearIsometryEquiv' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (0 : F) ∈ interior (K.map U.toContinuousLinearEquiv.toContinuousLinearMap : Set F) := by
  rw [coe_map]
  change (0 : F) ∈ interior (U.toHomeomorph '' (K : Set E))
  rw [← U.toHomeomorph.image_interior]
  exact ⟨0, hK, map_zero U⟩

/-- Equivariance of `ConvexBody.polarBody` under linear isometric equivalences $U \colon E
\xrightarrow{\sim} F$ between real inner product spaces: $(U(K))^\circ = U(K^\circ)$. -/
@[simp, grind =]
theorem polarBody_map_linearIsometryEquiv' {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).polarBody
        (K.zero_mem_interior_map_linearIsometryEquiv' U hK) =
      (K.polarBody hK).map U.toContinuousLinearEquiv.toContinuousLinearMap := by
  exact ConvexBody.ext (by
    rw [coe_polarBody, coe_map, coe_map, coe_polarBody]
    exact InnerProductSpace.oneSidedPolar_image_linearIsometryEquiv U (K : Set E))

end PolarGauge

/-! ### Mahler Volume Product and Invariance Laws -/

section MahlerVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The **Mahler volume** (or **polar volume product**) $\mathcal{M}(K) = \mathrm{vol}(K) \cdot
\mathrm{vol}(K^\circ)$ of a convex body $K \subseteq E$ containing $0$ in its interior. -/
noncomputable def mahlerVolume (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) : ℝ :=
  volume.real (K : Set E) * volume.real (K.polarBody hK : Set E)

/-- Definitional unfolding of `ConvexBody.mahlerVolume`. -/
theorem mahlerVolume_def (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    K.mahlerVolume hK = volume.real (K : Set E) * volume.real (K.polarBody hK : Set E) :=
  (rfl)

/-- Every convex body $K \subseteq E$ containing $0$ in its interior has strictly positive
canonical Euclidean volume $\mathrm{vol}(K) > 0$. -/
theorem volume_real_pos_of_zero_mem_interior {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) : 0 < volume.real (K : Set E) :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume ⟨0, hK⟩).trans_le (measure_mono interior_subset)).ne'
    K.isCompact.measure_lt_top.ne

/-- For any convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$, the Mahler volume is
strictly positive: $\mathcal{M}(K) > 0$. -/
theorem mahlerVolume_pos {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) :
    0 < K.mahlerVolume hK :=
  mul_pos (K.volume_real_pos_of_zero_mem_interior hK)
    ((K.polarBody hK).volume_real_pos_of_zero_mem_interior (K.zero_mem_interior_polarBody hK))

/-- Bipolar symmetry of Mahler volume: $\mathcal{M}(K^\circ) = \mathcal{M}(K)$. -/
@[simp, grind =]
theorem mahlerVolume_polarBody (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.polarBody hK).mahlerVolume (K.zero_mem_interior_polarBody hK) = K.mahlerVolume hK := by
  rw [mahlerVolume_def, K.polarBody_polarBody hK, mul_comm, ← mahlerVolume_def]

/-- Positive homothety invariance of Mahler volume: $\mathcal{M}(c K) = \mathcal{M}(K)$ for every
real scalar $c > 0$. -/
@[simp, grind =]
theorem mahlerVolume_smul (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    {c : ℝ} (hc : 0 < c) :
    (c • K).mahlerVolume (K.zero_mem_interior_smul hK hc) = K.mahlerVolume hK := by
  rw [mahlerVolume_def, K.polarBody_smul hK hc, coe_smul, coe_smul, measureReal_def,
    measureReal_def, Measure.addHaar_smul_of_nonneg volume hc.le,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hc.le),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _),
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hc.le) _),
    ← measureReal_def, ← measureReal_def, inv_pow]
  have hpow : c ^ finrank ℝ E ≠ 0 := pow_ne_zero _ hc.ne'
  calc c ^ finrank ℝ E * volume.real (K : Set E) *
        ((c ^ finrank ℝ E)⁻¹ * volume.real (K.polarBody hK : Set E))
      = c ^ finrank ℝ E * (c ^ finrank ℝ E)⁻¹ * K.mahlerVolume hK := by rw [mahlerVolume_def]; ring
    _ = K.mahlerVolume hK := by rw [mul_inv_cancel₀ hpow, one_mul]

/-- Linear isometric invariance of Mahler volume: $\mathcal{M}(U(K)) = \mathcal{M}(K)$ for every
linear isometry equivalence $U \colon E \xrightarrow{\sim} F$ onto a finite-dimensional real inner
product space $F$. -/
@[simp, grind =]
theorem mahlerVolume_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).mahlerVolume
        (K.zero_mem_interior_map_linearIsometryEquiv' U hK) = K.mahlerVolume hK := by
  have himg (S : Set E) : volume.real (U '' S) = volume.real S := by
    rw [U.image_eq_preimage_symm S, measureReal_def, measureReal_def,
      U.symm.measurePreserving.measure_preimage_emb U.symm.toHomeomorph.measurableEmbedding]
  rw [mahlerVolume_def, K.polarBody_map_linearIsometryEquiv' U hK, coe_map, coe_map]
  change volume.real (U '' (K : Set E)) * volume.real (U '' (K.polarBody hK : Set E)) = _
  rw [himg, himg, ← mahlerVolume_def]

end MahlerVolume

/-! ### Auerbach's Biorthogonal Basis Theorem for Convex Bodies -/

section Auerbach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Auerbach's Biorthogonal Basis Theorem** (absolute-pairing form): any convex body $K \subseteq
E$ with $0 \in \mathrm{int}(K)$ admits dual $\mathbb{R}$-bases $u, v$ satisfying
$\langle v_i, u_j \rangle = \delta_{ij}$, $u_i \in K$, and $|\langle v_i, x \rangle| \le 1$
for all $x \in K$. -/
theorem exists_auerbach_basis_abs_inner_le_one (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ u v : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ i j, ⟪v i, u j⟫ = if i = j then 1 else 0) ∧
      (∀ i, u i ∈ K) ∧
      (∀ i, ∀ x ∈ K, |⟪v i, x⟫| ≤ 1) := by
  classical
  set n := finrank ℝ E
  let o : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let b₀ : Basis (Fin n) ℝ E := o.toBasis
  let P : Set (Fin n → E) := Set.pi Set.univ fun _ ↦ (K : Set E)
  have hP_cpt : IsCompact P := isCompact_univ_pi fun _ ↦ K.isCompact
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let u₀ : Fin n → E := fun i ↦ r • b₀ i
  have hu₀_mem : u₀ ∈ P := fun i _ ↦ hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
      OrthonormalBasis.coe_toBasis, o.norm_eq_one, mul_one]
    exact half_lt_self hε
  have hF_cont : Continuous (fun w : Fin n → E ↦ |b₀.det w|) := by
    simpa only [Basis.continuousDet_apply, Real.norm_eq_abs] using
      (map_continuous b₀.continuousDet).norm
  obtain ⟨u_vec, huP, hu_max⟩ := hP_cpt.exists_isMaxOn ⟨u₀, hu₀_mem⟩ hF_cont.continuousOn
  have hu₀_det : |b₀.det u₀| = r ^ n := by
    have hsmul : b₀.det u₀ = (∏ _ : Fin n, r) * b₀.det b₀ := by
      simpa [u₀] using b₀.det.map_smul_univ (fun _ : Fin n ↦ r) b₀
    rw [hsmul, b₀.det_self, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      abs_of_pos (pow_pos hr n)]
  have hdet_pos : 0 < |b₀.det u_vec| :=
    (pow_pos hr n).trans_le (hu₀_det.symm.trans_le (isMaxOn_iff.mp hu_max u₀ hu₀_mem))
  have hu_basis_prop : LinearIndependent ℝ u_vec ∧ span ℝ (Set.range u_vec) = ⊤ :=
    b₀.is_basis_iff_det.mpr (IsUnit.mk0 (b₀.det u_vec) (abs_pos.mp hdet_pos))
  let u : Basis (Fin n) ℝ E := Basis.mk hu_basis_prop.1 hu_basis_prop.2.ge
  have hu_eq : ⇑u = u_vec := funext fun i ↦ Basis.mk_apply hu_basis_prop.1 _ i
  let v : Basis (Fin n) ℝ E := BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner u
  have hv_pair (i j : Fin n) : ⟪v i, u j⟫ = if i = j then 1 else 0 := by
    simpa [v, innerₗ_apply_apply, eq_comm] using
      BilinForm.apply_dualBasis_left TauCeti.nondegenerate_inner u i j
  have hu_repr (x : E) (j : Fin n) : u.repr x j = ⟪v j, x⟫ := by
    conv_rhs => rw [← u.sum_repr x]
    rw [inner_sum]
    simp only [real_inner_smul_right, hv_pair, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨u, v, hv_pair, fun i ↦ hu_eq ▸ huP i (Set.mem_univ i), fun i x hx ↦ ?_⟩
  have hupd_mem : Function.update u_vec i x ∈ P := fun j _ ↦ by
    rcases eq_or_ne j i with rfl | hji <;> simp [*, huP _ (Set.mem_univ _)]
  have hupd_det : b₀.det (Function.update u_vec i x) = ⟪v i, x⟫ * b₀.det u_vec := by
    conv_lhs => rw [← hu_eq, ← u.sum_repr x]
    rw [b₀.det.map_update_sum, Finset.sum_eq_single i]
    · simp [b₀.det.map_update_smul, hu_repr, hu_eq]
    · intro j _ hji
      rw [b₀.det.map_update_smul]
      have hdup : b₀.det (Function.update (⇑u) i (u j)) = 0 :=
        b₀.det.map_eq_zero_of_eq _
          (by rw [Function.update_self, Function.update_of_ne hji]) hji.symm
      simp [hdup]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hle : |⟪v i, x⟫| * |b₀.det u_vec| ≤ 1 * |b₀.det u_vec| := by
    rw [← abs_mul, ← hupd_det, one_mul]
    exact isMaxOn_iff.mp hu_max _ hupd_mem
  exact le_of_mul_le_mul_right hle hdet_pos

/-- **Auerbach's Biorthogonal Basis Theorem**: any convex body $K \subseteq E$ with
$0 \in \mathrm{int}(K)$ (not assumed origin-symmetric) admits dual $\mathbb{R}$-bases $u, v$ with
$\langle v_i, u_j \rangle = \delta_{ij}$, $u_i \in K$, and $\pm v_i \in K^\circ$. -/
theorem exists_polar_auerbach_basis (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    ∃ u v : Basis (Fin (finrank ℝ E)) ℝ E,
      (∀ i j, ⟪v i, u j⟫ = if i = j then 1 else 0) ∧
      (∀ i, u i ∈ K) ∧
      (∀ i, v i ∈ K.polarBody hK ∧ -v i ∈ K.polarBody hK) := by
  obtain ⟨u, v, huv, huK, habs⟩ := K.exists_auerbach_basis_abs_inner_le_one hK
  refine ⟨u, v, huv, huK, fun i ↦ ⟨mem_polarBody.mpr fun x hx ↦ ?_,
    mem_polarBody.mpr fun x hx ↦ ?_⟩⟩
  · rw [real_inner_comm]
    exact (le_abs_self _).trans (habs i x hx)
  · rw [inner_neg_right, real_inner_comm]
    exact (neg_le_abs _).trans (habs i x hx)

end Auerbach

end ConvexBody

/-! ### Mahler's Lower Transference Inequalities -/

namespace ZLattice

section LowerTransference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Mahler's Lower Transference Inequality** (general index-pair form): let $L \subseteq E$ be a
full discrete $\mathbb{Z}$-lattice and $K \subseteq E$ an origin-symmetric convex body with
$0 \in \mathrm{int}(K)$. For all indices $i, j$ satisfying $\dim_{\mathbb{R}} E \le i + j + 1$,
$1 \le \lambda_i(L, K) \, \lambda_j(L^\vee, K^\circ)$. -/
theorem one_le_successiveMin_mul_successiveMin_dual_of_finrank_le
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    {i j : Fin (finrank ℝ E)} (hij : finrank ℝ E ≤ (i : ℕ) + (j : ℕ) + 1) :
    1 ≤ successiveMin L K i * successiveMin (dual L) (K.polarBody hK) j := by
  have hKP : (0 : E) ∈ interior (K.polarBody hK : Set E) := K.zero_mem_interior_polarBody hK
  obtain ⟨a, ha, haL⟩ := exists_linearIndependent_gauge_eq_successiveMin L hK
  obtain ⟨b, hb, hbL⟩ := exists_linearIndependent_gauge_eq_successiveMin (dual L) hKP
  let a' : Fin ((i : ℕ) + 1) → E := fun r ↦ a (Fin.castLE i.isLt r)
  let b' : Fin ((j : ℕ) + 1) → E := fun s ↦ b (Fin.castLE j.isLt s)
  have ha'_ind : LinearIndependent ℝ a' := ha.comp _ (Fin.castLE_injective _)
  have hb'_ind : LinearIndependent ℝ b' := hb.comp _ (Fin.castLE_injective _)
  set U : Submodule ℝ E := span ℝ (Set.range a')
  set W : Submodule ℝ E := span ℝ (Set.range b')
  have hU_dim : finrank ℝ U = (i : ℕ) + 1 :=
    (finrank_span_eq_card ha'_ind).trans (Fintype.card_fin _)
  have hW_dim : finrank ℝ W = (j : ℕ) + 1 :=
    (finrank_span_eq_card hb'_ind).trans (Fintype.card_fin _)
  have horth_dim := Submodule.finrank_add_finrank_orthogonal U
  have hW_not_le : ¬ W ≤ Uᗮ := fun hle ↦ by have := Submodule.finrank_mono hle; omega
  have hex : ∃ s : Fin ((j : ℕ) + 1), ∃ r : Fin ((i : ℕ) + 1), ⟪b' s, a' r⟫ ≠ 0 := by
    by_contra! hall
    refine hW_not_le (span_le.mpr ?_)
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨r, rfl⟩
    rw [real_inner_comm]
    exact hall s r
  obtain ⟨s, r, hne⟩ := hex
  set r₀ : Fin (finrank ℝ E) := Fin.castLE i.isLt r
  set s₀ : Fin (finrank ℝ E) := Fin.castLE j.isLt s
  obtain ⟨m, hm⟩ := mem_dual.mp (hbL s₀).1 (a r₀) (haL r₀).1
  have hm_ne : m ≠ 0 := by rintro rfl; exact hne (by simpa using hm)
  have hm_ge : (1 : ℝ) ≤ |⟪a r₀, b s₀⟫| := by
    rw [real_inner_comm, hm, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm_ne
  calc (1 : ℝ) ≤ |⟪a r₀, b s₀⟫| := hm_ge
    _ ≤ gauge (K : Set E) (a r₀) * gauge (K.polarBody hK : Set E) (b s₀) :=
        K.abs_inner_le_gauge_mul_gauge_polarBody hK hsymm (a r₀) (b s₀)
    _ = successiveMin L K r₀ * successiveMin (dual L) (K.polarBody hK) s₀ := by
        rw [(haL r₀).2, (hbL s₀).2]
    _ ≤ successiveMin L K i * successiveMin (dual L) (K.polarBody hK) j :=
        mul_le_mul (monotone_successiveMin L hK (Fin.le_def.mpr (Nat.lt_succ_iff.mp r.isLt)))
          (monotone_successiveMin (dual L) hKP (Fin.le_def.mpr (Nat.lt_succ_iff.mp s.isLt)))
          (successiveMin_nonneg _ _ _) (successiveMin_nonneg _ _ _)

/-- **Mahler's Lower Transference Inequality** (complementary index `i.rev` form): for every index
$i \in \{0, \dots, n - 1\}$, $1 \le \lambda_i(L, K) \, \lambda_{n - 1 - i}(L^\vee, K^\circ)$. -/
theorem one_le_successiveMin_mul_successiveMin_dual_rev
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    (i : Fin (finrank ℝ E)) :
    1 ≤ successiveMin L K i * successiveMin (dual L) (K.polarBody hK) i.rev := by
  refine one_le_successiveMin_mul_successiveMin_dual_of_finrank_le L hK hsymm ?_
  have hi := i.isLt
  rw [Fin.val_rev]
  omega

/-- **Mahler's Lower Product Transference Inequality**: for any full discrete lattice $L \subseteq
E$ and origin-symmetric convex body $K$ with $0 \in \mathrm{int}(K)$,
$1 \le (\prod_i \lambda_i(L, K)) (\prod_j \lambda_j(L^\vee, K^\circ))$. -/
theorem one_le_prod_successiveMin_mul_prod_successiveMin_dual
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    1 ≤ (∏ i, successiveMin L K i) * (∏ j, successiveMin (dual L) (K.polarBody hK) j) := by
  have hrev : (∏ j, successiveMin (dual L) (K.polarBody hK) j) =
      ∏ i : Fin (finrank ℝ E), successiveMin (dual L) (K.polarBody hK) i.rev :=
    (Equiv.prod_comp Fin.revPerm _).symm
  rw [hrev, ← Finset.prod_mul_distrib]
  exact Finset.one_le_prod₀ fun i _ ↦
    one_le_successiveMin_mul_successiveMin_dual_rev L hK hsymm i

end LowerTransference

end ZLattice

/-! ### Universal Blaschke–Santaló–Mahler Volume Bounds -/

namespace ConvexBody

section VolumeBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Mahler's Lower Volume Bound** (via Auerbach cross-polytopes): for every origin-symmetric
convex body $K \subseteq E$ of dimension $n = \dim_{\mathbb{R}} E$ with $0 \in \mathrm{int}(K)$,
$4^n / (n!)^2 \le \mathcal{M}(K)$. -/
theorem four_pow_div_factorial_sq_le_mahlerVolume {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    (4 : ℝ) ^ finrank ℝ E / ((finrank ℝ E).factorial : ℝ) ^ 2 ≤ K.mahlerVolume hK := by
  classical
  set n := finrank ℝ E
  let o : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  obtain ⟨u, v, huv, huK, hvK⟩ := K.exists_polar_auerbach_basis hK
  have hv_dual : BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner u = ⇑v := by
    rw [BilinForm.dualBasis_eq_iff]; intro i j
    simpa only [innerₗ_apply_apply, eq_comm] using huv i j
  have hv_eq : v = BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner u := by
    ext i; exact (congrFun hv_dual i).symm
  have hgram (w : Basis (Fin n) ℝ E) : Matrix.gram ℝ ⇑w = BilinForm.toMatrix w (innerₗ E) := by
    ext i j; simp [BilinForm.toMatrix_apply, Matrix.gram_apply]
  have hdet_u : ‖o.toBasis.det ⇑u‖ ^ 2 = (Matrix.gram ℝ ⇑u).det := by
    simpa using (o.det_gram_eq_norm_det_sq u).symm
  have hdet_v : ‖o.toBasis.det ⇑v‖ ^ 2 = (Matrix.gram ℝ ⇑v).det := by
    simpa using (o.det_gram_eq_norm_det_sq v).symm
  have hdet_sq : (|o.toBasis.det ⇑u| * |o.toBasis.det ⇑v|) ^ 2 = 1 := by
    rw [mul_pow, ← Real.norm_eq_abs, ← Real.norm_eq_abs, hdet_u, hdet_v, hgram u, hgram v,
      hv_eq, mul_comm]
    exact BilinForm.det_toMatrix_dualBasis_mul_det_toMatrix (innerₗ E)
      TauCeti.nondegenerate_inner u
  have hdet_prod : |o.toBasis.det ⇑u| * |o.toBasis.det ⇑v| = 1 :=
    (pow_eq_one_iff_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) two_ne_zero).mp hdet_sq
  have hCu_sub : {x : E | ∑ i, (1 : ℝ) * |u.repr x i| ≤ 1} ⊆ (K : Set E) :=
    K.convex.weighted_crosspolytope_subset (interior_subset hK) hsymm u (fun _ ↦ one_pos)
      fun i ↦ by simpa using huK i
  have hCv_sub : {y : E | ∑ i, (1 : ℝ) * |v.repr y i| ≤ 1} ⊆ (K.polarBody hK : Set E) :=
    (K.polarBody hK).convex.weighted_crosspolytope_subset (K.zero_mem_polarBody hK)
      (fun _ hy ↦ K.neg_mem_polarBody hK hsymm hy) v (fun _ ↦ one_pos)
      fun i ↦ by simpa using (hvK i).1
  have hCu_vol : (2 : ℝ) ^ n / n.factorial * |o.toBasis.det ⇑u| ≤ volume.real (K : Set E) := by
    have hvol := o.volume_weighted_crosspolytope u (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    simp only [Fintype.card_fin, Finset.prod_const_one, div_one] at hvol
    have hmono := ENNReal.toReal_mono (K.isCompact.measure_lt_top (μ := volume)).ne
      (measure_mono hCu_sub)
    rwa [hvol, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hmono
  have hCv_vol : (2 : ℝ) ^ n / n.factorial * |o.toBasis.det ⇑v| ≤
      volume.real (K.polarBody hK : Set E) := by
    have hvol := o.volume_weighted_crosspolytope v (fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)
    simp only [Fintype.card_fin, Finset.prod_const_one, div_one] at hvol
    have hmono := ENNReal.toReal_mono
      ((K.polarBody hK).isCompact.measure_lt_top (μ := volume)).ne (measure_mono hCv_sub)
    rwa [hvol, ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hmono
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [mahlerVolume_def]
  calc (4 : ℝ) ^ n / (n.factorial : ℝ) ^ 2
      = ((2 : ℝ) ^ n / n.factorial) * ((2 : ℝ) ^ n / n.factorial) *
          (|o.toBasis.det ⇑u| * |o.toBasis.det ⇑v|) := by
        rw [hdet_prod, mul_one, h4, sq, div_mul_div_comm]
    _ = ((2 : ℝ) ^ n / n.factorial * |o.toBasis.det ⇑u|) *
          ((2 : ℝ) ^ n / n.factorial * |o.toBasis.det ⇑v|) := by ring
    _ ≤ volume.real (K : Set E) * volume.real (K.polarBody hK : Set E) :=
        mul_le_mul hCu_vol hCv_vol (by positivity) measureReal_nonneg

/-- **Universal Upper Mahler Volume Bound**: every origin-symmetric convex body $K \subseteq E$
with $0 \in \mathrm{int}(K)$ satisfies $\mathcal{M}(K) \le 4^{\dim_{\mathbb{R}} E}$. -/
theorem mahlerVolume_le_four_pow {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    K.mahlerVolume hK ≤ (4 : ℝ) ^ finrank ℝ E := by
  set n := finrank ℝ E
  let o : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let L₀ : Submodule ℤ E := span ℤ (Set.range o)
  have hcov : ZLattice.covolume L₀ volume = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L₀ volume
      (ZLattice.isAddFundamentalDomain (ZLattice.basisSpanOrthonormalBasis o) volume)]
    have hbasis : (ZLattice.basisSpanOrthonormalBasis o).ofZLatticeBasis ℝ L₀ = o.toBasis := by
      ext i
      rw [Basis.ofZLatticeBasis_apply, ZLattice.coe_basisSpanOrthonormalBasis_apply,
        OrthonormalBasis.coe_toBasis]
    rw [hbasis, o.volume_real_fundamentalDomain]
  have hM1 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L₀ volume hsymm
  have hM2 := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    (ZLattice.dual L₀) volume (fun _ hy ↦ K.neg_mem_polarBody hK hsymm hy)
  rw [hcov, mul_one] at hM1
  rw [ZLattice.covolume_dual, hcov, inv_one, mul_one] at hM2
  have hprod_ge := ZLattice.one_le_prod_successiveMin_mul_prod_successiveMin_dual L₀ hK hsymm
  rw [mahlerVolume_def]
  calc volume.real (K : Set E) * volume.real (K.polarBody hK : Set E)
      ≤ ((∏ i, ZLattice.successiveMin L₀ K i) *
          (∏ j, ZLattice.successiveMin (ZLattice.dual L₀) (K.polarBody hK) j)) *
          (volume.real (K : Set E) * volume.real (K.polarBody hK : Set E)) :=
        le_mul_of_one_le_left (mul_nonneg measureReal_nonneg measureReal_nonneg) hprod_ge
    _ = ((∏ i, ZLattice.successiveMin L₀ K i) * volume.real (K : Set E)) *
          ((∏ j, ZLattice.successiveMin (ZLattice.dual L₀) (K.polarBody hK) j) *
            volume.real (K.polarBody hK : Set E)) := by ring
    _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := mul_le_mul hM1 hM2
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ ZLattice.successiveMin_nonneg _ _ _)
          measureReal_nonneg) (by positivity)
    _ = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num

/-- **Universal Blaschke–Santaló–Mahler Volume Sandwich**: for every origin-symmetric convex body
$K \subseteq E$ of dimension $n = \dim_{\mathbb{R}} E$ with $0 \in \mathrm{int}(K)$,
$4^n / (n!)^2 \le \mathcal{M}(K) \le 4^n$. -/
theorem mahlerVolume_bounds {K : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    (4 : ℝ) ^ finrank ℝ E / ((finrank ℝ E).factorial : ℝ) ^ 2 ≤ K.mahlerVolume hK ∧
      K.mahlerVolume hK ≤ (4 : ℝ) ^ finrank ℝ E :=
  ⟨K.four_pow_div_factorial_sq_le_mahlerVolume hK hsymm, K.mahlerVolume_le_four_pow hK hsymm⟩

end VolumeBounds

end ConvexBody

/-! ### Mahler's Upper and Two-Sided Transference Theorems -/

namespace ZLattice

section UpperTransference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Mahler's Upper Product Transference Theorem**: for any full discrete $\mathbb{Z}$-lattice
$L \subseteq E$ and origin-symmetric convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$,
$(\prod_i \lambda_i(L, K)) (\prod_j \lambda_j(L^\vee, K^\circ)) \le ((\dim_{\mathbb{R}} E)!)^2$. -/
theorem prod_successiveMin_mul_prod_successiveMin_dual_le_factorial_sq
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K) :
    (∏ i, successiveMin L K i) * (∏ j, successiveMin (dual L) (K.polarBody hK) j) ≤
      ((finrank ℝ E).factorial : ℝ) ^ 2 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set n := finrank ℝ E
  have hM1 := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume L volume hsymm
  have hM2 := prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume (dual L) volume
    (fun _ hy ↦ K.neg_mem_polarBody hK hsymm hy)
  have hcov_pos : 0 < covolume L volume := covolume_pos L volume
  have hprod_nonneg : 0 ≤ (∏ i, successiveMin L K i) *
      (∏ j, successiveMin (dual L) (K.polarBody hK) j) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ successiveMin_nonneg _ _ _)
      (Finset.prod_nonneg fun _ _ ↦ successiveMin_nonneg _ _ _)
  have hmul : ((∏ i, successiveMin L K i) *
      (∏ j, successiveMin (dual L) (K.polarBody hK) j)) * K.mahlerVolume hK ≤ (4 : ℝ) ^ n := by
    rw [ConvexBody.mahlerVolume_def]
    have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    calc ((∏ i, successiveMin L K i) * (∏ j, successiveMin (dual L) (K.polarBody hK) j)) *
            (volume.real (K : Set E) * volume.real (K.polarBody hK : Set E))
        = ((∏ i, successiveMin L K i) * volume.real (K : Set E)) *
            ((∏ j, successiveMin (dual L) (K.polarBody hK) j) *
              volume.real (K.polarBody hK : Set E)) := by ring
      _ ≤ ((2 : ℝ) ^ n * covolume L volume) * ((2 : ℝ) ^ n * covolume (dual L) volume) :=
          mul_le_mul hM1 hM2 (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ successiveMin_nonneg _ _ _)
            measureReal_nonneg) (by positivity)
      _ = (4 : ℝ) ^ n := by
          rw [covolume_dual]; field_simp [hcov_pos.ne']; rw [sq]; exact h4
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := by positivity
  have hineq : ((∏ i, successiveMin L K i) * (∏ j, successiveMin (dual L) (K.polarBody hK) j)) *
      ((4 : ℝ) ^ n / (n.factorial : ℝ) ^ 2) ≤
      ((n.factorial : ℝ) ^ 2) * ((4 : ℝ) ^ n / (n.factorial : ℝ) ^ 2) :=
    (mul_le_mul_of_nonneg_left (K.four_pow_div_factorial_sq_le_mahlerVolume hK hsymm)
      hprod_nonneg).trans (hmul.trans_eq (mul_div_cancel₀ _ hfac_pos.ne').symm)
  exact le_of_mul_le_mul_right hineq (div_pos (by positivity) hfac_pos)

/-- **Mahler's Individual Upper Transference Inequality**: for every index
$i \in \{0, \dots, n - 1\}$,
$\lambda_i(L, K) \, \lambda_{n - 1 - i}(L^\vee, K^\circ) \le ((\dim_{\mathbb{R}} E)!)^2$. -/
theorem successiveMin_mul_successiveMin_dual_rev_le_factorial_sq
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    (i : Fin (finrank ℝ E)) :
    successiveMin L K i * successiveMin (dual L) (K.polarBody hK) i.rev ≤
      ((finrank ℝ E).factorial : ℝ) ^ 2 := by
  classical
  let p : Fin (finrank ℝ E) → ℝ :=
    fun r ↦ successiveMin L K r * successiveMin (dual L) (K.polarBody hK) r.rev
  have hp_ge : ∀ r, 1 ≤ p r :=
    fun r ↦ one_le_successiveMin_mul_successiveMin_dual_rev L hK hsymm r
  calc p i ≤ ∏ r, p r := by
        rw [← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i)]
        exact le_mul_of_one_le_right (zero_le_one.trans (hp_ge i))
          (Finset.one_le_prod₀ fun r _ ↦ hp_ge r)
    _ = (∏ r, successiveMin L K r) * (∏ j, successiveMin (dual L) (K.polarBody hK) j) := by
        have hrev : (∏ j, successiveMin (dual L) (K.polarBody hK) j) =
            ∏ r : Fin (finrank ℝ E), successiveMin (dual L) (K.polarBody hK) r.rev :=
          (Equiv.prod_comp Fin.revPerm _).symm
        rw [hrev, Finset.prod_mul_distrib]
    _ ≤ ((finrank ℝ E).factorial : ℝ) ^ 2 :=
        prod_successiveMin_mul_prod_successiveMin_dual_le_factorial_sq L hK hsymm

/-- **Mahler's Two-Sided Transference Sandwich**: for any full discrete $\mathbb{Z}$-lattice
$L \subseteq E$, origin-symmetric convex body $K \subseteq E$ with $0 \in \mathrm{int}(K)$, and
index $i \in \{0, \dots, n - 1\}$,
$1 \le \lambda_i(L, K) \, \lambda_{n - 1 - i}(L^\vee, K^\circ) \le (n!)^2$. -/
theorem mahler_transference_bounds
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) (hsymm : ∀ x ∈ K, -x ∈ K)
    (i : Fin (finrank ℝ E)) :
    1 ≤ successiveMin L K i * successiveMin (dual L) (K.polarBody hK) i.rev ∧
      successiveMin L K i * successiveMin (dual L) (K.polarBody hK) i.rev ≤
        ((finrank ℝ E).factorial : ℝ) ^ 2 :=
  ⟨one_le_successiveMin_mul_successiveMin_dual_rev L hK hsymm i,
    successiveMin_mul_successiveMin_dual_rev_le_factorial_sq L hK hsymm i⟩

end UpperTransference

end ZLattice

/-! ### Cube–Cross-Polytope Polarity, Exact Mahler Volume, and Lower Transference Sharpness -/

namespace ConvexBody

section CubeCrosspolytope

private lemma euclideanUnitCube_carrier_eq_preimage_closedBall (n : ℕ) :
    {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' Metric.closedBall (0 : Fin n → ℝ) 1 := by
  ext x; simp [pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]

private lemma euclideanUnitCrosspolytope_carrier_eq_preimage_l1Ball (n : ℕ) :
    {y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |y i| ≤ 1} =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹' TauCeti.l1Ball (Fin n) := by
  ext y; simp

/-- Convexity of the unit $L^\infty$-cube carrier in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_euclideanUnitCube_set (n : ℕ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ⁻¹' Metric.closedBall (0 : Fin n → ℝ) 1 := by
    ext x; simp [pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]
  exact heq ▸ (convex_closedBall _ _).linear_preimage _

/-- Compactness of the unit $L^\infty$-cube carrier in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_euclideanUnitCube_set (n : ℕ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} := by
  rw [euclideanUnitCube_carrier_eq_preimage_closedBall n]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_closedBall _ _)

/-- Convexity of the unit $L^1$-cross-polytope carrier in `EuclideanSpace ℝ (Fin n)`. -/
theorem convex_euclideanUnitCrosspolytope_set (n : ℕ) :
    Convex ℝ {y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |y i| ≤ 1} := by
  have heq : {y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |y i| ≤ 1} =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ⁻¹' TauCeti.l1Ball (Fin n) := by ext y; simp
  exact heq ▸ (TauCeti.convex_l1Ball (Fin n)).linear_preimage _

/-- Compactness of the unit $L^1$-cross-polytope carrier in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_euclideanUnitCrosspolytope_set (n : ℕ) :
    IsCompact {y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |y i| ≤ 1} := by
  rw [euclideanUnitCrosspolytope_carrier_eq_preimage_l1Ball n]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr
    (TauCeti.isCompact_l1Ball (Fin n))

/-- The unit $L^\infty$-cube $Q_n = \{ x \in \mathbb{R}^n \mid \forall i,\; |x_i| \le 1 \}$ in
`EuclideanSpace ℝ (Fin n)`, bundled as a convex body. -/
def euclideanUnitCube (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1}
  convex' := convex_euclideanUnitCube_set n
  isCompact' := isCompact_euclideanUnitCube_set n
  nonempty' := ⟨0, by simp⟩

/-- Definitional unfolding of `ConvexBody.euclideanUnitCube`. -/
theorem euclideanUnitCube_def (n : ℕ) :
    euclideanUnitCube n = ⟨{x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1},
      convex_euclideanUnitCube_set n, isCompact_euclideanUnitCube_set n, ⟨0, by simp⟩⟩ := (rfl)

/-- The underlying set of `ConvexBody.euclideanUnitCube n` is
`{x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1}`. -/
@[simp, grind =]
theorem coe_euclideanUnitCube (n : ℕ) :
    (euclideanUnitCube n : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ i, |x i| ≤ 1} := (rfl)

/-- Membership in `ConvexBody.euclideanUnitCube n`: `x` lies in the unit $L^\infty$-cube if and
only if $|x_i| \le 1$ for every coordinate `i : Fin n`. -/
@[simp, grind =]
theorem mem_euclideanUnitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ euclideanUnitCube n ↔ ∀ i, |x i| ≤ 1 := Iff.rfl

/-- The unit $L^1$-cross-polytope $C_n = \{ y \in \mathbb{R}^n \mid \sum_i |y_i| \le 1 \}$ in
`EuclideanSpace ℝ (Fin n)`, bundled as a convex body. -/
def euclideanUnitCrosspolytope (n : ℕ) : ConvexBody (EuclideanSpace ℝ (Fin n)) where
  carrier := {y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |y i| ≤ 1}
  convex' := convex_euclideanUnitCrosspolytope_set n
  isCompact' := isCompact_euclideanUnitCrosspolytope_set n
  nonempty' := ⟨0, by simp⟩

/-- Definitional unfolding of `ConvexBody.euclideanUnitCrosspolytope`. -/
theorem euclideanUnitCrosspolytope_def (n : ℕ) :
    euclideanUnitCrosspolytope n = ⟨{y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |y i| ≤ 1},
      convex_euclideanUnitCrosspolytope_set n, isCompact_euclideanUnitCrosspolytope_set n,
      ⟨0, by simp⟩⟩ := (rfl)

/-- The underlying set of `ConvexBody.euclideanUnitCrosspolytope n` is
`{y : EuclideanSpace ℝ (Fin n) | ∑ i, |y i| ≤ 1}`. -/
@[simp, grind =]
theorem coe_euclideanUnitCrosspolytope (n : ℕ) :
    (euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) = {y | ∑ i, |y i| ≤ 1} := (rfl)

/-- Membership in `ConvexBody.euclideanUnitCrosspolytope n`: `y` lies in the unit
$L^1$-cross-polytope if and only if $\sum_i |y_i| \le 1$. -/
@[simp, grind =]
theorem mem_euclideanUnitCrosspolytope {n : ℕ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ euclideanUnitCrosspolytope n ↔ ∑ i, |y i| ≤ 1 := Iff.rfl

/-- The origin `0` lies in the interior of the unit cube `euclideanUnitCube n`. -/
theorem zero_mem_interior_euclideanUnitCube (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (euclideanUnitCube n : Set _) := by
  rw [coe_euclideanUnitCube, euclideanUnitCube_carrier_eq_preimage_closedBall n,
    ← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_interior]
  exact mem_preimage.mpr (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 one_pos))

/-- The origin `0` lies in the interior of `euclideanUnitCrosspolytope n`. -/
theorem zero_mem_interior_euclideanUnitCrosspolytope (n : ℕ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (euclideanUnitCrosspolytope n : Set _) := by
  rw [coe_euclideanUnitCrosspolytope, euclideanUnitCrosspolytope_carrier_eq_preimage_l1Ball n,
    ← (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.preimage_interior]
  exact mem_preimage.mpr (TauCeti.zero_mem_interior_l1Ball (Fin n))

/-- The unit cube `euclideanUnitCube n` is origin-symmetric. -/
theorem neg_mem_euclideanUnitCube {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ euclideanUnitCube n) : -x ∈ euclideanUnitCube n := by simpa using hx

/-- The unit cross-polytope `euclideanUnitCrosspolytope n` is origin-symmetric. -/
theorem neg_mem_euclideanUnitCrosspolytope {n : ℕ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ euclideanUnitCrosspolytope n) : -y ∈ euclideanUnitCrosspolytope n := by simpa using hy

/-- **Cube–Cross-Polytope Polarity**: the polar convex body of the unit $L^\infty$-cube $Q_n$ in
`EuclideanSpace ℝ (Fin n)` is the unit $L^1$-cross-polytope $C_n$. -/
@[simp, grind =]
theorem polarBody_euclideanUnitCube (n : ℕ) :
    (euclideanUnitCube n).polarBody (zero_mem_interior_euclideanUnitCube n) =
      euclideanUnitCrosspolytope n := by
  classical
  apply ConvexBody.ext; ext y
  rw [coe_polarBody, InnerProductSpace.mem_oneSidedPolar, coe_euclideanUnitCrosspolytope,
    mem_ofPred_eq]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · let x : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ if 0 ≤ y i then (1 : ℝ) else -1
    have hx : x ∈ (euclideanUnitCube n : Set _) := by
      rw [coe_euclideanUnitCube, mem_ofPred_eq]; intro i; dsimp [x]; split_ifs <;> simp
    have hxy := hy x hx
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct] at hxy
    have hsum : WithLp.ofLp x ⬝ᵥ star (WithLp.ofLp y) = ∑ i : Fin n, |y i| := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [x]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    linarith
  · rw [coe_euclideanUnitCube, mem_ofPred_eq] at hx
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    calc WithLp.ofLp x ⬝ᵥ star (WithLp.ofLp y)
        = ∑ i : Fin n, x i * y i := by simp [dotProduct]
      _ ≤ ∑ i : Fin n, |x i| * |y i| :=
          Finset.sum_le_sum fun i _ ↦ abs_mul (x i) (y i) ▸ le_abs_self _
      _ ≤ ∑ i : Fin n, 1 * |y i| := by gcongr with i; exact hx i
      _ = ∑ i : Fin n, |y i| := by simp
      _ ≤ 1 := hy

/-- Dual polarity $(C_n)^\circ = Q_n$ for the unit cross-polytope in `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem polarBody_euclideanUnitCrosspolytope (n : ℕ) :
    (euclideanUnitCrosspolytope n).polarBody (zero_mem_interior_euclideanUnitCrosspolytope n) =
      euclideanUnitCube n := by
  have h := (euclideanUnitCube n).polarBody_polarBody (zero_mem_interior_euclideanUnitCube n)
  simpa only [polarBody_euclideanUnitCube] using h

/-- Exact Euclidean volume of the unit cube $Q_n$: $\mathrm{vol}(Q_n) = 2^n$. -/
@[grind =]
theorem volume_real_euclideanUnitCube (n : ℕ) :
    volume.real (euclideanUnitCube n : Set (EuclideanSpace ℝ (Fin n))) = (2 : ℝ) ^ n := by
  let o : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have hset : (euclideanUnitCube n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, (1 : ℝ) * |o.toBasis.repr x i| ≤ 1} := by
    ext x; simp [o, EuclideanSpace.basisFun_repr]
  rw [measureReal_def, hset, o.toBasis.addHaar_weighted_box volume (fun _ ↦ one_pos),
    o.volume_fundamentalDomain, mul_one, Fintype.card_fin, Finset.prod_const_one, div_one,
    ENNReal.toReal_ofReal (by positivity)]

/-- Exact Euclidean volume of the unit cross-polytope $C_n$: $\mathrm{vol}(C_n) = 2^n / n!$. -/
@[grind =]
theorem volume_real_euclideanUnitCrosspolytope (n : ℕ) :
    volume.real (euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      (2 : ℝ) ^ n / n.factorial := by
  let o : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℝ
  have hset : (euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      {y : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, (1 : ℝ) * |o.toBasis.repr y i| ≤ 1} := by
    ext y; simp [o, EuclideanSpace.basisFun_repr]
  rw [measureReal_def, hset, o.toBasis.addHaar_weighted_crosspolytope volume (fun _ ↦ one_pos),
    o.volume_fundamentalDomain, mul_one, Fintype.card_fin, Finset.prod_const_one, div_one,
    ENNReal.toReal_ofReal (by positivity)]

/-- Exact Mahler volume of the unit cube $Q_n$: $\mathcal{M}(Q_n) = 4^n / n!$. -/
@[simp, grind =]
theorem mahlerVolume_euclideanUnitCube (n : ℕ) :
    (euclideanUnitCube n).mahlerVolume (zero_mem_interior_euclideanUnitCube n) =
      (4 : ℝ) ^ n / n.factorial := by
  rw [mahlerVolume_def, polarBody_euclideanUnitCube, volume_real_euclideanUnitCube,
    volume_real_euclideanUnitCrosspolytope, ← mul_div_assoc, ← mul_pow]
  norm_num

/-- Exact Mahler volume of the unit cross-polytope $C_n$: $\mathcal{M}(C_n) = 4^n / n!$. -/
@[simp, grind =]
theorem mahlerVolume_euclideanUnitCrosspolytope (n : ℕ) :
    (euclideanUnitCrosspolytope n).mahlerVolume (zero_mem_interior_euclideanUnitCrosspolytope n) =
      (4 : ℝ) ^ n / n.factorial := by
  have h := (euclideanUnitCube n).mahlerVolume_polarBody (zero_mem_interior_euclideanUnitCube n)
  simpa only [polarBody_euclideanUnitCube, mahlerVolume_euclideanUnitCube] using h

private lemma one_lt_cast_factorial_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) < n.factorial := by
  have h2 : 2 ≤ n.factorial := by simpa using Nat.factorial_le hn
  exact_mod_cast Nat.one_lt_two.trans_le h2

/-- For every dimension $n \ge 2$, the Mahler volume $\mathcal{M}(Q_n) = 4^n / n!$ strictly exceeds
the universal lower bound $4^n / (n!)^2$. -/
theorem four_pow_div_factorial_sq_lt_mahlerVolume_euclideanUnitCube {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℝ) ^ n / (n.factorial : ℝ) ^ 2 <
      (euclideanUnitCube n).mahlerVolume (zero_mem_interior_euclideanUnitCube n) := by
  rw [mahlerVolume_euclideanUnitCube]
  have hfac_gt_one : (1 : ℝ) < n.factorial := one_lt_cast_factorial_of_two_le hn
  exact div_lt_div_of_pos_left (by positivity) (by linarith) (by nlinarith)

/-- For every dimension $n \ge 2$, the Mahler volume $\mathcal{M}(Q_n) = 4^n / n!$ is strictly
less than the universal upper bound $4^n$. -/
theorem mahlerVolume_euclideanUnitCube_lt_four_pow {n : ℕ} (hn : 2 ≤ n) :
    (euclideanUnitCube n).mahlerVolume (zero_mem_interior_euclideanUnitCube n) < (4 : ℝ) ^ n := by
  rw [mahlerVolume_euclideanUnitCube]
  exact div_lt_self (by positivity) (one_lt_cast_factorial_of_two_le hn)

end CubeCrosspolytope

end ConvexBody

namespace ZLattice

section CubeSharpness

private noncomputable def euclideanBasisFinrank (n : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))).symm

private lemma range_euclideanBasisFinrank (n : ℕ) :
    Set.range (⇑(EuclideanSpace.basisFun (Fin n) ℝ)) = Set.range (⇑(euclideanBasisFinrank n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).coe_toBasis ▸
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.range_reindex _).symm

/-- Every successive minimum of `ConvexBody.euclideanUnitCube n` with respect to the standard
integer lattice $\mathbb{Z}^n \subseteq \mathbb{R}^n$ equals `1`. -/
@[simp, grind =]
theorem successiveMin_euclideanUnitCube (n : ℕ)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    successiveMin (span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)))
      (ConvexBody.euclideanUnitCube n) i = 1 := by
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hbox : (ConvexBody.euclideanUnitCube n : Set (EuclideanSpace ℝ (Fin n))) =
      {x | ∀ j, (1 : ℝ) * |(euclideanBasisFinrank n).repr x j| ≤ 1} := by
    ext x
    simp only [ConvexBody.coe_euclideanUnitCube, euclideanBasisFinrank, Basis.repr_reindex_apply,
      Equiv.symm_symm, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      one_mul, Set.mem_ofPred_eq]
    exact ⟨fun hx j ↦ hx (e j), fun hx j ↦ by simpa [e] using hx (e.symm j)⟩
  rw [range_euclideanBasisFinrank n]
  exact successiveMin_box (a := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) monotone_const hbox i

/-- Every successive minimum of `ConvexBody.euclideanUnitCrosspolytope n` with respect to the
standard integer lattice $\mathbb{Z}^n \subseteq \mathbb{R}^n$ equals `1`. -/
@[simp, grind =]
theorem successiveMin_euclideanUnitCrosspolytope (n : ℕ)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    successiveMin (span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)))
      (ConvexBody.euclideanUnitCrosspolytope n) i = 1 := by
  rw [range_euclideanBasisFinrank n]
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n :=
    finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))
  have hcross : (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) =
      {y | ∑ j, (1 : ℝ) * |(euclideanBasisFinrank n).repr y j| ≤ 1} := by
    ext y
    simp only [ConvexBody.coe_euclideanUnitCrosspolytope, euclideanBasisFinrank,
      Basis.repr_reindex_apply, Equiv.symm_symm, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, one_mul, Set.mem_ofPred_eq]
    exact (e.sum_comp fun j ↦ |y j|).symm ▸ Iff.rfl
  exact successiveMin_crosspolytope (a := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) monotone_const hcross i

/-- Every successive minimum of `ConvexBody.euclideanUnitCrosspolytope n` with respect to the dual
standard integer lattice $(\mathbb{Z}^n)^\vee$ equals `1`. -/
@[grind =]
theorem successiveMin_dual_euclideanUnitCrosspolytope (n : ℕ)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    successiveMin (dual (span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))))
      (ConvexBody.euclideanUnitCrosspolytope n) i = 1 := by
  rw [dual_span_orthonormalBasis, successiveMin_euclideanUnitCrosspolytope]

/-- **Sharpness of Mahler's Lower Transference Inequality**: for every dimension $n$ and every index
$i$ (forcing $n \ge 1$ since $i \in \mathrm{Fin}\,n$), the standard integer lattice
$L = \mathbb{Z}^n$ and the unit cube $Q_n$ attain exact equality
$\lambda_i(\mathbb{Z}^n, Q_n) \, \lambda_{n - 1 - i}((\mathbb{Z}^n)^\vee, Q_n^\circ) = 1$. -/
theorem successiveMin_mul_successiveMin_dual_rev_euclideanUnitCube (n : ℕ)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    successiveMin (span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)))
        (ConvexBody.euclideanUnitCube n) i *
      successiveMin (dual (span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))))
        ((ConvexBody.euclideanUnitCube n).polarBody
          (ConvexBody.zero_mem_interior_euclideanUnitCube n)) i.rev = 1 := by
  rw [ConvexBody.polarBody_euclideanUnitCube, successiveMin_euclideanUnitCube,
    successiveMin_dual_euclideanUnitCrosspolytope, mul_one]

/-- Nontrivial witness in `EuclideanSpace ℝ (Fin 2)` (a `[Nontrivial]` space of dimension $2$):
every index $0 \le i < 2$ attains $\lambda_i(\mathbb{Z}^2, Q_2) \,
\lambda_{1 - i}((\mathbb{Z}^2)^\vee, Q_2^\circ) = 1 < (2!)^2$. -/
theorem exists_index_mahler_lower_transference_eq_one_fin_two :
    ∃ (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (hK : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))),
      (∀ x ∈ K, -x ∈ K) ∧
        ∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))),
          successiveMin (span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))) K i *
            successiveMin (dual (span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))))
              (K.polarBody hK) i.rev = 1 :=
  ⟨ConvexBody.euclideanUnitCube 2, ConvexBody.zero_mem_interior_euclideanUnitCube 2,
    fun _ hx ↦ ConvexBody.neg_mem_euclideanUnitCube hx,
    fun i ↦ successiveMin_mul_successiveMin_dual_rev_euclideanUnitCube 2 i⟩

end CubeSharpness

end ZLattice

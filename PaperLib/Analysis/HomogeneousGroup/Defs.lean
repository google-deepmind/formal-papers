module

public import PaperLib.Dynamics.Homogeneous.Nilmanifold
public import PaperLib.Geometry.SubRiemannian.KoranyiGauge
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin

/-!
# Homogeneous Groups, Canonical Quasi-Norms, Doubling, and Rapid Decay

This module introduces homogeneous groups `HomogeneousGroup` and smooth homogeneous Lie groups
`SmoothHomogeneousGroup` in the sense of Folland–Stein: locally compact topological groups
identified globally with $\mathbb{R}^n$ via a coordinate homeomorphism sending $1 \mapsto 0$,
equipped with a one-parameter family of anisotropic coordinatewise dilations
$\delta_r(x_1, \dots, x_n) = (r^{d_1} x_1, \dots, r^{d_n} x_n)$ ($d_i > 0$) that are group
automorphisms for $r > 0$, together with a bi-invariant Lebesgue Haar measure.

## Main declarations

- `HomogeneousGroup`, `SmoothHomogeneousGroup`: homogeneous and smooth homogeneous group classes.
- `HomogeneousGroup.homDim`, `HomogeneousGroup.dilation`, `HomogeneousGroup.dilationHomeomorph`,
  `HomogeneousGroup.dilationMulAut`: homogeneous dimension and anisotropic dilation automorphisms.
- `HomogeneousGroup.haarMeasure`, `HomogeneousGroup.isUnimodularGroup`,
  `HomogeneousGroup.map_dilation_haarMeasure`, `HomogeneousGroup.haarMeasure_image_dilation`,
  `HomogeneousGroup.lintegral_comp_dilation`, `HomogeneousGroup.integral_comp_dilation`:
  bi-invariant Haar measure, unimodularity, inversion invariance, and dilation scaling.
- `HomogeneousGroup.rawHomNorm`, `HomogeneousGroup.homNorm`,
  `HomogeneousGroup.isCompact_closedHomBall`, `HomogeneousGroup.quasiTriangleConst`,
  `HomogeneousGroup.homNorm_mul_le`: canonical symmetric homogeneous quasi-norm and automatic
  quasi-triangle inequality.
- `HomogeneousGroup.homDist`, `HomogeneousGroup.homBall`,
  `HomogeneousGroup.exists_homBall_subset_nhds`, `HomogeneousGroup.unitBallVol`,
  `HomogeneousGroup.haarMeasure_homBall`, `HomogeneousGroup.haarMeasure_homBall_two_mul`:
  left-invariant quasi-metric, neighborhood basis of quasi-balls, exact ball volume scaling, and
  doubling.
- `HomogeneousGroup.tailConst`, `HomogeneousGroup.lintegral_one_add_homNorm_rpow_tail_le`,
  `HomogeneousGroup.lintegral_one_add_homNorm_rpow_lt_top_iff`: outer tail estimate and sharp
  integrability threshold at $L = Q$.
- `HomogeneousGroup.instSmoothHomogeneousGroupMultiplicativePi`,
  `HomogeneousGroup.instSmoothHomogeneousGroupHeisenberg`,
  `HomogeneousGroup.heisenberg_dilation_eq_koranyi`,
  `HomogeneousGroup.heisenberg_homNorm_equiv_koranyiNorm`: Euclidean and Heisenberg witnesses.

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *A note on best constants for
  Weighted Integral Hardy inequalities on homogeneous groups*, arXiv:2202.05873 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Core Typeclasses: `HomogeneousGroup` and `SmoothHomogeneousGroup` -/

/-- A **homogeneous group** in the sense of Folland–Stein: a topological group $G$ equipped with a
global coordinate homeomorphism `coords : G ≃ₜ (Fin dim → ℝ)` sending `1 ↦ 0`, positive dilation
weights `weights : Fin dim → ℝ` whose coordinatewise dilations $x_i \mapsto r^{d_i} x_i$ ($r > 0$)
are group automorphisms, and a bi-invariant Lebesgue pushforward Haar measure. -/
class HomogeneousGroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] where
  /-- Topological dimension $n$ of $G \simeq_t \mathbb{R}^n$. -/
  dim : ℕ
  /-- Global coordinate homeomorphism identifying $G$ with $\mathbb{R}^n$. -/
  coords : G ≃ₜ (Fin dim → ℝ)
  /-- The group identity maps to the origin in global coordinates. -/
  coords_one : coords 1 = 0
  /-- Positive anisotropic dilation weights $d_1, \dots, d_n > 0$. -/
  weights : Fin dim → ℝ
  /-- Positivity of every dilation weight. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Coordinatewise anisotropic dilation by $r > 0$ respects group multiplication. -/
  dilation_mul_raw : ∀ {r : ℝ}, 0 < r → ∀ x y : G,
    coords.symm (fun i ↦ r ^ weights i * coords x i) *
      coords.symm (fun i ↦ r ^ weights i * coords y i) =
    coords.symm (fun i ↦ r ^ weights i * coords (x * y) i)
  /-- The pushforward of Lebesgue measure under `coords.symm` is left-invariant. -/
  isLeftInvariant_haarMeasure : (Measure.map coords.symm volume).IsMulLeftInvariant
  /-- The pushforward of Lebesgue measure under `coords.symm` is right-invariant. -/
  isRightInvariant_haarMeasure : (Measure.map coords.symm volume).IsMulRightInvariant

/-- A **smooth homogeneous group** is a homogeneous group whose group multiplication and inversion
are $C^\infty$ in global coordinates `coords`. -/
class SmoothHomogeneousGroup (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] extends HomogeneousGroup G where
  /-- Group multiplication is $C^\infty$ in global coordinates. -/
  contDiff_mul_coords :
    ContDiff ℝ ⊤ (fun p : (Fin dim → ℝ) × (Fin dim → ℝ) ↦
      coords (coords.symm p.1 * coords.symm p.2))
  /-- Group inversion is $C^\infty$ in global coordinates. -/
  contDiff_inv_coords :
    ContDiff ℝ ⊤ (fun u : Fin dim → ℝ ↦ coords (coords.symm u)⁻¹)

namespace HomogeneousGroup

section CoreAPI

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]

@[simp, grind =]
theorem coords_symm_zero : (coords (G := G)).symm 0 = 1 :=
  coords.injective (by simp [coords_one])

@[simp, grind =]
theorem coords_apply_one (i : Fin (dim G)) : coords (1 : G) i = 0 := by rw [coords_one]; rfl

@[simp, grind =]
theorem coords_eq_zero_iff {x : G} : coords x = 0 ↔ x = 1 :=
  ⟨fun h ↦ coords.injective (h.trans coords_one.symm), fun hx ↦ hx ▸ coords_one⟩

variable (G) in
/-- The **homogeneous dimension** $Q = \sum_{i = 1}^n d_i$ of a homogeneous group $G$. -/
def homDim : ℝ := ∑ i : Fin (dim G), weights (G := G) i

/-- Definitional unfolding of `HomogeneousGroup.homDim`. -/
theorem homDim_def : homDim G = ∑ i : Fin (dim G), weights (G := G) i := rfl

/-- The homogeneous dimension is always nonnegative. -/
theorem homDim_nonneg : 0 ≤ homDim G := Finset.sum_nonneg fun i _ ↦ (weights_pos (G := G) i).le

/-- Positive topological dimension implies positive homogeneous dimension. -/
theorem homDim_pos_of_pos (hdim : 0 < dim G) : 0 < homDim G :=
  Finset.sum_pos (fun i _ ↦ weights_pos (G := G) i) ⟨⟨0, hdim⟩, Finset.mem_univ _⟩

/-- Positive topological dimension is equivalent to nontriviality of $G$. -/
theorem dim_pos_iff_nontrivial : 0 < dim G ↔ Nontrivial G := by
  constructor
  · intro hdim
    refine ⟨1, coords.symm (fun _ ↦ 1), fun h ↦ ?_⟩
    have h0 := congrFun (congrArg coords h) ⟨0, hdim⟩; simp at h0
  · intro hnt; by_contra h0
    obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
    apply hxy; apply coords.injective; ext i; exact absurd i.isLt (by omega)

/-- A nontrivial homogeneous group has strictly positive topological dimension. -/
theorem dim_pos [Nontrivial G] : 0 < dim G := dim_pos_iff_nontrivial.mpr ‹Nontrivial G›

/-- A nontrivial homogeneous group has strictly positive homogeneous dimension. -/
theorem homDim_pos [Nontrivial G] : 0 < homDim G := homDim_pos_of_pos (dim_pos (G := G))

/-- The **anisotropic dilation** $\delta_r(x)$ on $G$, defined in coordinates by
$(\delta_r(x))_i = r^{d_i} x_i$. -/
noncomputable def dilation (r : ℝ) (x : G) : G :=
  coords.symm (fun i ↦ r ^ weights (G := G) i * coords x i)

/-- Definitional unfolding of `HomogeneousGroup.dilation`. -/
theorem dilation_def (r : ℝ) (x : G) :
    dilation r x = coords.symm (fun i ↦ r ^ weights (G := G) i * coords x i) := rfl

@[simp, grind =]
theorem coords_dilation (r : ℝ) (x : G) (i : Fin (dim G)) :
    coords (dilation r x) i = r ^ weights (G := G) i * coords x i := by simp [dilation_def]

@[simp, grind =]
theorem dilation_one (x : G) : dilation (1 : ℝ) x = x := by apply coords.injective; ext i; simp

@[simp, grind =]
theorem dilation_zero (x : G) : dilation (0 : ℝ) x = 1 := by
  apply coords.injective; ext i; simp [Real.zero_rpow (weights_pos (G := G) i).ne']

@[simp, grind =]
theorem dilation_apply_one (r : ℝ) : dilation r (1 : G) = 1 := by
  apply coords.injective; ext i; simp

/-- For $r > 0$, dilation $\delta_r$ is multiplicative: $\delta_r(x y) = \delta_r(x)\delta_r(y)$. -/
theorem dilation_mul {r : ℝ} (hr : 0 < r) (x y : G) :
    dilation r (x * y) = dilation r x * dilation r y := (dilation_mul_raw hr x y).symm

/-- For $r > 0$, dilation $\delta_r$ commutes with inversion. -/
theorem dilation_inv {r : ℝ} (hr : 0 < r) (x : G) : dilation r x⁻¹ = (dilation r x)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← dilation_mul hr, inv_mul_cancel, dilation_apply_one]

/-- Composition of positive dilations: $\delta_r(\delta_s(x)) = \delta_{r s}(x)$. -/
theorem dilation_dilation {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : G) :
    dilation r (dilation s x) = dilation (r * s) x := by
  apply coords.injective; ext i; simp [Real.mul_rpow hr.le hs.le, mul_assoc]

/-- Left cancellation of positive dilations: $\delta_{r^{-1}}(\delta_r(x)) = x$. -/
theorem dilation_inv_dilation {r : ℝ} (hr : 0 < r) (x : G) :
    dilation r⁻¹ (dilation r x) = x := by
  rw [dilation_dilation (inv_pos.mpr hr) hr, inv_mul_cancel₀ hr.ne', dilation_one]

/-- Right cancellation of positive dilations: $\delta_r(\delta_{r^{-1}}(x)) = x$. -/
theorem dilation_dilation_inv {r : ℝ} (hr : 0 < r) (x : G) :
    dilation r (dilation r⁻¹ x) = x := by
  rw [dilation_dilation hr (inv_pos.mpr hr), mul_inv_cancel₀ hr.ne', dilation_one]

/-- For every $r \in \mathbb{R}$, the dilation map $\delta_r : G \to G$ is continuous. -/
theorem continuous_dilation (r : ℝ) : Continuous (dilation r : G → G) := by
  unfold dilation
  exact coords.symm.continuous.comp (continuous_pi fun i ↦
    continuous_const.mul ((continuous_apply i).comp coords.continuous))

/-- For $r > 0$, dilation $\delta_r$ as a self-homeomorphism of $G$. -/
noncomputable def dilationHomeomorph (r : ℝ) (hr : 0 < r) : G ≃ₜ G where
  toFun := dilation r; invFun := dilation r⁻¹
  left_inv := dilation_inv_dilation hr; right_inv := dilation_dilation_inv hr
  continuous_toFun := continuous_dilation r; continuous_invFun := continuous_dilation r⁻¹

@[simp, grind =]
theorem dilationHomeomorph_apply (r : ℝ) (hr : 0 < r) (x : G) :
    dilationHomeomorph r hr x = dilation r x := rfl

@[simp, grind =]
theorem dilationHomeomorph_symm_apply (r : ℝ) (hr : 0 < r) (x : G) :
    (dilationHomeomorph r hr).symm x = dilation r⁻¹ x := rfl

/-- For $r > 0$, dilation $\delta_r$ as a group automorphism of $G$. -/
noncomputable def dilationMulAut (r : ℝ) (hr : 0 < r) : MulAut G where
  toFun := dilation r; invFun := dilation r⁻¹
  left_inv := dilation_inv_dilation hr; right_inv := dilation_dilation_inv hr
  map_mul' := dilation_mul hr

@[simp, grind =]
theorem dilationMulAut_apply (r : ℝ) (hr : 0 < r) (x : G) :
    dilationMulAut r hr x = dilation r x := rfl

@[simp, grind =]
theorem dilationMulAut_symm_apply (r : ℝ) (hr : 0 < r) (x : G) :
    (dilationMulAut r hr).symm x = dilation r⁻¹ x := rfl

/-! ### Topological Regularity, Haar Measure, Unimodularity, and Dilation Scaling -/

variable (G) in
/-- Every homogeneous group is locally compact via `coords : G ≃ₜ (Fin (dim G) → ℝ)`. -/
theorem locallyCompactSpace : LocallyCompactSpace G := coords.isClosedEmbedding.locallyCompactSpace

variable (G) in
/-- Every homogeneous group is second countable via `coords : G ≃ₜ (Fin (dim G) → ℝ)`. -/
theorem secondCountableTopology : SecondCountableTopology G :=
  coords.isInducing.secondCountableTopology

variable (G) in
/-- Every homogeneous group is Hausdorff via `coords : G ≃ₜ (Fin (dim G) → ℝ)`. -/
theorem t2Space : T2Space G := coords.isEmbedding.t2Space

variable (G) in
/-- The canonical bi-invariant **Haar measure** on $G$, pushing forward Lebesgue measure along
`coords.symm`. -/
noncomputable def haarMeasure : Measure G := Measure.map (coords (G := G)).symm volume

/-- Definitional unfolding of `HomogeneousGroup.haarMeasure`. -/
theorem haarMeasure_def : haarMeasure G = Measure.map (coords (G := G)).symm volume := rfl

/-- `haarMeasure G` is left-invariant. -/
instance instIsMulLeftInvariantHaarMeasure : (haarMeasure G).IsMulLeftInvariant :=
  isLeftInvariant_haarMeasure

/-- `haarMeasure G` is right-invariant. -/
instance instIsMulRightInvariantHaarMeasure : (haarMeasure G).IsMulRightInvariant :=
  isRightInvariant_haarMeasure

/-- `haarMeasure G` is a regular Borel measure. -/
instance instRegularHaarMeasure : (haarMeasure G).Regular := by
  have : SecondCountableTopology G := secondCountableTopology G
  have : T2Space G := t2Space G
  rw [haarMeasure_def]; exact Measure.Regular.map coords.symm

/-- `haarMeasure G` is a Haar measure on $G$. -/
instance instIsHaarMeasureHaarMeasure : (haarMeasure G).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    have : T2Space G := t2Space G
    rw [haarMeasure_def, Measure.map_apply coords.symm.continuous.measurable
      hK.isClosed.measurableSet]
    have hpre : coords.symm ⁻¹' K = coords '' K := by
      ext u; exact ⟨fun h ↦ ⟨coords.symm u, h, by simp⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [hpre]; exact (hK.image coords.continuous).measure_lt_top
  open_pos := by
    rw [haarMeasure_def]
    exact (coords.symm.continuous.isOpenPosMeasure_map coords.symm.surjective).open_pos

/-- `haarMeasure G` is $\sigma$-finite. -/
instance instSigmaFiniteHaarMeasure : SigmaFinite (haarMeasure G) := by
  have : LocallyCompactSpace G := locallyCompactSpace G
  have : SecondCountableTopology G := secondCountableTopology G
  infer_instance

variable (G) in
/-- Every homogeneous group is unimodular. -/
theorem isUnimodularGroup :
    @MeasureTheory.IsUnimodularGroup G _ _ _ (locallyCompactSpace G) := by
  have : LocallyCompactSpace G := locallyCompactSpace G
  intro g; change Measure.modularCharacterFun g = 1
  rw [Measure.modularCharacterFun_eq_haarScalarFactor (haarMeasure G) g]
  have hrm : Measure.map (· * g) (haarMeasure G) = haarMeasure G :=
    Measure.IsMulRightInvariant.map_mul_right_eq_self g
  simp only [hrm, Measure.haarScalarFactor_self]

/-- The bi-invariant Haar measure `haarMeasure G` is inversion-invariant. -/
instance instIsInvInvariantHaarMeasure : (haarMeasure G).IsInvInvariant := by
  have : LocallyCompactSpace G := locallyCompactSpace G
  have : SecondCountableTopology G := secondCountableTopology G
  have : T2Space G := t2Space G
  let μ : Measure G := haarMeasure G
  have hinv_left : μ.inv.IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.inv_def, Measure.map_map (continuous_const_mul g).measurable
        continuous_inv.measurable,
      show (fun x : G ↦ g * x) ∘ Inv.inv = Inv.inv ∘ (fun x : G ↦ x * g⁻¹) by
        ext x; simp [mul_inv_rev],
      ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self]⟩
  have hinv_reg : μ.inv.Regular := Measure.Regular.map (Homeomorph.inv G)
  have hinv_haar : μ.inv.IsHaarMeasure :=
    { toIsMulLeftInvariant := hinv_left
      lt_top_of_isCompact K hK := by
        rw [Measure.inv_def, Measure.map_apply continuous_inv.measurable hK.isClosed.measurableSet]
        have hpre : Inv.inv ⁻¹' K = Inv.inv '' K := by
          ext x; exact ⟨fun h ↦ ⟨x⁻¹, h, inv_inv x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
        rw [hpre]; exact (hK.image continuous_inv).measure_lt_top
      open_pos := (continuous_inv.isOpenPosMeasure_map inv_surjective).open_pos }
  constructor
  let c : ℝ≥0∞ := Measure.haarScalarFactor μ.inv μ
  have hc : μ.inv = c • μ := Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have hsq : Measure.map Inv.inv (Measure.map Inv.inv μ) = c ^ 2 • μ := by
    rw [← Measure.inv_def μ, hc, Measure.map_smul _ (by fun_prop), ← Measure.inv_def μ, hc,
      smul_smul, pow_two]
  have hμeq : μ = c ^ 2 • μ := by
    rw [Measure.map_map continuous_inv.measurable continuous_inv.measurable] at hsq
    simpa only [inv_involutive, Involutive.comp_self, Measure.map_id] using hsq
  have K : PositiveCompacts G := Classical.arbitrary _
  have hK : c ^ 2 * μ K = 1 ^ 2 * μ K := by conv_rhs => rw [hμeq]; simp
  have hc2 : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj (IsOpen.measure_pos μ isOpen_interior K.interior_nonempty
      |>.trans_le (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne).1 hK
  rw [hc, (ENNReal.pow_right_strictMono two_ne_zero).injective hc2, one_smul]

private noncomputable def dilationLinearMap (r : ℝ) :
    (Fin (dim G) → ℝ) →ₗ[ℝ] (Fin (dim G) → ℝ) where
  toFun u i := r ^ weights (G := G) i * u i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' c u := by ext i; simp [mul_left_comm]

private theorem det_dilationLinearMap {r : ℝ} (hr : 0 < r) :
    LinearMap.det (dilationLinearMap (G := G) r) = r ^ homDim G := by
  have hmat : LinearMap.toMatrix' (dilationLinearMap (G := G) r) =
      Matrix.diagonal (fun i ↦ r ^ weights (G := G) i) := by
    ext i j; simp [LinearMap.toMatrix'_apply, dilationLinearMap, Matrix.diagonal, Pi.single_apply]
  rw [← LinearMap.det_toMatrix', hmat, Matrix.det_diagonal, homDim_def, Real.rpow_sum_of_pos hr]

/-- Pushforward of `haarMeasure G` under a positive dilation $\delta_r$ scales by $r^{-Q}$. -/
theorem map_dilation_haarMeasure {r : ℝ} (hr : 0 < r) :
    Measure.map (dilation r) (haarMeasure G) =
      ENNReal.ofReal (r ^ (-homDim G)) • haarMeasure G := by
  have hdet : LinearMap.det (dilationLinearMap (G := G) r) ≠ 0 := by
    rw [det_dilationLinearMap hr]; exact (Real.rpow_pos_of_pos hr _).ne'
  have hcomp : dilation r ∘ (coords (G := G)).symm =
      (coords (G := G)).symm ∘ dilationLinearMap (G := G) r := by
    ext u; apply coords.injective; ext i; simp [dilationLinearMap]
  have hlin : Measure.map (dilationLinearMap (G := G) r) volume =
      ENNReal.ofReal (r ^ (-homDim G)) • (volume : Measure (Fin (dim G) → ℝ)) := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet, det_dilationLinearMap hr,
      ← Real.rpow_neg hr.le, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  rw [haarMeasure_def, Measure.map_map (continuous_dilation r).measurable
      coords.symm.continuous.measurable,
    hcomp, ← Measure.map_map coords.symm.continuous.measurable
      (LinearMap.continuous_on_pi _).measurable,
    hlin, Measure.map_smul _ coords.symm.continuous.aemeasurable]

/-- Image of any set $s \subseteq G$ under a positive dilation $\delta_r$ has Haar measure
$r^Q \cdot \mu(s)$. -/
theorem haarMeasure_image_dilation {r : ℝ} (hr : 0 < r) (s : Set G) :
    haarMeasure G (dilation r '' s) = ENNReal.ofReal (r ^ homDim G) * haarMeasure G s := by
  let e : G ≃ᵐ G := (dilationHomeomorph r⁻¹ (inv_pos.mpr hr)).toMeasurableEquiv
  have himg : dilation r '' s = e ⁻¹' s := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [e, dilation_inv_dilation hr] using hx,
      fun hy ↦ ⟨e y, hy, dilation_dilation_inv hr y⟩⟩
  rw [himg, ← MeasurableEquiv.map_apply e, show (e : G → G) = dilation r⁻¹ from rfl,
    map_dilation_haarMeasure (inv_pos.mpr hr), smul_apply, smul_eq_mul,
    Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

/-- Change of variables in the Lebesgue integral under a positive dilation $\delta_r$. -/
theorem lintegral_comp_dilation {r : ℝ} (hr : 0 < r) (f : G → ℝ≥0∞) :
    ∫⁻ x : G, f (dilation r x) ∂haarMeasure G =
      ENNReal.ofReal (r ^ (-homDim G)) * ∫⁻ x : G, f x ∂haarMeasure G := by
  let e : G ≃ᵐ G := (dilationHomeomorph r hr).toMeasurableEquiv
  calc ∫⁻ x : G, f (dilation r x) ∂haarMeasure G
    _ = ∫⁻ x : G, f x ∂Measure.map e (haarMeasure G) := (lintegral_map_equiv f e).symm
    _ = ∫⁻ x : G, f x ∂(ENNReal.ofReal (r ^ (-homDim G)) • haarMeasure G) := by
        rw [show (e : G → G) = dilation r from rfl, map_dilation_haarMeasure hr]
    _ = ENNReal.ofReal (r ^ (-homDim G)) * ∫⁻ x : G, f x ∂haarMeasure G := by
        rw [lintegral_smul_measure, smul_eq_mul]

/-- Change of variables in the Bochner integral under a positive dilation $\delta_r$. -/
theorem integral_comp_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 < r) (f : G → E) :
    ∫ x : G, f (dilation r x) ∂haarMeasure G =
      r ^ (-homDim G) • ∫ x : G, f x ∂haarMeasure G := by
  let e : G ≃ᵐ G := (dilationHomeomorph r hr).toMeasurableEquiv
  calc ∫ x : G, f (dilation r x) ∂haarMeasure G
    _ = ∫ x : G, f x ∂Measure.map e (haarMeasure G) := (integral_map_equiv e f).symm
    _ = ∫ x : G, f x ∂(ENNReal.ofReal (r ^ (-homDim G)) • haarMeasure G) := by
        rw [show (e : G → G) = dilation r from rfl, map_dilation_haarMeasure hr]
    _ = r ^ (-homDim G) • ∫ x : G, f x ∂haarMeasure G := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-! ### Canonical Symmetric Homogeneous Quasi-Norm and Automatic Quasi-Triangle Inequality -/

/-- Unsymmetrized coordinatewise homogeneous gauge $\rho_0(x) = \sum_{i = 1}^n |x_i|^{1 / d_i}$. -/
noncomputable def rawHomNorm (x : G) : ℝ :=
  ∑ i : Fin (dim G), |coords x i| ^ (weights (G := G) i)⁻¹

/-- Definitional unfolding of `HomogeneousGroup.rawHomNorm`. -/
theorem rawHomNorm_def (x : G) :
    rawHomNorm x = ∑ i : Fin (dim G), |coords x i| ^ (weights (G := G) i)⁻¹ := rfl

/-- Nonnegativity of `rawHomNorm`. -/
theorem rawHomNorm_nonneg (x : G) : 0 ≤ rawHomNorm x :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

@[simp, grind =]
theorem rawHomNorm_one : rawHomNorm (1 : G) = 0 := by
  simp [rawHomNorm_def, Real.zero_rpow (inv_pos.mpr (weights_pos (G := G) _)).ne']

@[simp, grind =]
theorem rawHomNorm_eq_zero_iff {x : G} : rawHomNorm x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ rawHomNorm_one⟩
  rw [rawHomNorm_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at h
  apply coords.injective; ext i
  have hi := h i (Finset.mem_univ i)
  have habs : |coords x i| = 0 := by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) _).ne' hi
  simpa using abs_eq_zero.mp habs

/-- Degree-one homogeneity of `rawHomNorm` under nonnegative dilations. -/
theorem rawHomNorm_dilation {r : ℝ} (hr : 0 ≤ r) (x : G) :
    rawHomNorm (dilation r x) = r * rawHomNorm x := by
  rw [rawHomNorm_def, rawHomNorm_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coords_dilation, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr _),
    Real.mul_rpow (Real.rpow_nonneg hr _) (abs_nonneg _), ← Real.rpow_mul hr,
    mul_inv_cancel₀ (weights_pos (G := G) i).ne', Real.rpow_one]

/-- Continuity of `rawHomNorm`. -/
theorem continuous_rawHomNorm : Continuous (rawHomNorm : G → ℝ) := by
  unfold rawHomNorm
  have hterm : ∀ i : Fin (dim G),
      Continuous (fun x : G ↦ |coords x i| ^ (weights (G := G) i)⁻¹) := fun i ↦
    (((continuous_apply i).comp coords.continuous).abs).rpow_const
      fun _ ↦ Or.inr (inv_pos.mpr (weights_pos (G := G) i)).le
  fun_prop

private theorem abs_coord_rpow_le_rawHomNorm (x : G) (i : Fin (dim G)) :
    |coords x i| ^ (weights (G := G) i)⁻¹ ≤ rawHomNorm x := by
  rw [rawHomNorm_def]
  exact Finset.single_le_sum (f := fun j ↦ |coords x j| ^ (weights (G := G) j)⁻¹)
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)

/-- The canonical symmetric **homogeneous quasi-norm**
$|x| := \frac{1}{2}(\rho_0(x) + \rho_0(x^{-1}))$ on $G$. -/
noncomputable def homNorm (x : G) : ℝ := (rawHomNorm x + rawHomNorm x⁻¹) / 2

/-- Definitional unfolding of `HomogeneousGroup.homNorm`. -/
theorem homNorm_def (x : G) : homNorm x = (rawHomNorm x + rawHomNorm x⁻¹) / 2 := rfl

/-- Nonnegativity of `homNorm`. -/
theorem homNorm_nonneg (x : G) : 0 ≤ homNorm x :=
  div_nonneg (add_nonneg (rawHomNorm_nonneg x) (rawHomNorm_nonneg x⁻¹)) zero_le_two

@[simp, grind =]
theorem homNorm_one : homNorm (1 : G) = 0 := by simp [homNorm_def]

@[simp, grind =]
theorem homNorm_eq_zero_iff {x : G} : homNorm x = 0 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ homNorm_one⟩
  have hsum : rawHomNorm x + rawHomNorm x⁻¹ = 0 := by linarith [homNorm_def x]
  exact rawHomNorm_eq_zero_iff.mp (by linarith [rawHomNorm_nonneg x, rawHomNorm_nonneg x⁻¹])

@[simp, grind =]
theorem homNorm_inv (x : G) : homNorm x⁻¹ = homNorm x := by simp [homNorm_def, add_comm]

/-- Degree-one homogeneity of `homNorm` under nonnegative dilations. -/
theorem homNorm_dilation {r : ℝ} (hr : 0 ≤ r) (x : G) :
    homNorm (dilation r x) = r * homNorm x := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · simp only [homNorm_def, ← dilation_inv hpos, rawHomNorm_dilation hr]; ring

/-- Continuity of `homNorm`. -/
theorem continuous_homNorm : Continuous (homNorm : G → ℝ) :=
  (continuous_rawHomNorm.add (continuous_rawHomNorm.comp continuous_inv)).div_const 2

/-- Coordinate bound `rawHomNorm x ≤ 2 * homNorm x`. -/
theorem rawHomNorm_le_two_mul_homNorm (x : G) : rawHomNorm x ≤ 2 * homNorm x := by
  linarith [homNorm_def x, rawHomNorm_nonneg x⁻¹]

/-- Closed sublevel sets `{x : G | homNorm x ≤ R}` are compact for every $R \in \mathbb{R}$. -/
theorem isCompact_closedHomBall (R : ℝ) : IsCompact {x : G | homNorm x ≤ R} := by
  by_cases hR : R < 0
  · have hempty : {x : G | homNorm x ≤ R} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_lt.mpr hx (hR.trans_le (homNorm_nonneg x))
    rw [hempty]; exact isCompact_empty
  · push Not at hR
    let B : Set (Fin (dim G) → ℝ) :=
      Set.pi Set.univ fun i ↦ Icc (-((2 * R) ^ weights (G := G) i)) ((2 * R) ^ weights (G := G) i)
    have hB : IsCompact (coords.symm '' B) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).image coords.symm.continuous
    refine hB.of_isClosed_subset (isClosed_le continuous_homNorm continuous_const) fun x hx ↦ ?_
    refine ⟨coords x, fun i _ ↦ ?_, coords.symm_apply_apply x⟩
    have hx' : homNorm x ≤ R := hx
    have h1 : |coords x i| ^ (weights (G := G) i)⁻¹ ≤ 2 * R :=
      (abs_coord_rpow_le_rawHomNorm x i).trans
        ((rawHomNorm_le_two_mul_homNorm x).trans (by linarith))
    have hw : 0 < weights (G := G) i := weights_pos i
    exact abs_le.mp <| calc |coords x i|
      _ = (|coords x i| ^ (weights (G := G) i)⁻¹) ^ weights (G := G) i := by
          rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hw.ne', Real.rpow_one]
      _ ≤ (2 * R) ^ weights (G := G) i :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 hw.le

/-- Existence of a uniform **quasi-triangle constant** $C \ge 1$ for `homNorm`, proved
automatically from compactness of the closed unit ball `{x | homNorm x ≤ 1}`. -/
theorem exists_quasiTriangleConst :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : G, homNorm (x * y) ≤ C * (homNorm x + homNorm y) := by
  let K : Set G := {x : G | homNorm x ≤ 1}
  have hK : IsCompact (K ×ˢ K) := (isCompact_closedHomBall 1).prod (isCompact_closedHomBall 1)
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_homNorm.comp continuous_mul).continuousOn
  refine ⟨max 1 M, le_max_left 1 M, fun x y ↦ ?_⟩
  let s : ℝ := homNorm x + homNorm y
  rcases (add_nonneg (homNorm_nonneg x) (homNorm_nonneg y)).eq_or_lt with hs0 | hs
  · have hx : x = 1 := homNorm_eq_zero_iff.mp (by linarith [homNorm_nonneg x, homNorm_nonneg y])
    have hy : y = 1 := homNorm_eq_zero_iff.mp (by linarith [homNorm_nonneg x, homNorm_nonneg y])
    simp [hx, hy]
  · have hxK : dilation s⁻¹ x ∈ K := by
      change homNorm (dilation s⁻¹ x) ≤ 1
      rw [homNorm_dilation (inv_pos.mpr hs).le, inv_mul_le_iff₀ hs, mul_one]
      linarith [homNorm_nonneg y]
    have hyK : dilation s⁻¹ y ∈ K := by
      change homNorm (dilation s⁻¹ y) ≤ 1
      rw [homNorm_dilation (inv_pos.mpr hs).le, inv_mul_le_iff₀ hs, mul_one]
      linarith [homNorm_nonneg x]
    have hbound : homNorm (dilation s⁻¹ x * dilation s⁻¹ y) ≤ max 1 M :=
      (hM ⟨(dilation s⁻¹ x, dilation s⁻¹ y), ⟨hxK, hyK⟩, rfl⟩).trans (le_max_right 1 M)
    have hxy : x * y = dilation s (dilation s⁻¹ x * dilation s⁻¹ y) := by
      rw [← dilation_mul (inv_pos.mpr hs), dilation_dilation_inv hs]
    rw [hxy, homNorm_dilation hs.le]; nlinarith

variable (G) in
/-- Chosen uniform quasi-triangle constant $C \ge 1$ for `homNorm` on $G$. -/
noncomputable def quasiTriangleConst : ℝ := (exists_quasiTriangleConst (G := G)).choose

/-- `quasiTriangleConst G` is at least $1$. -/
theorem one_le_quasiTriangleConst : 1 ≤ quasiTriangleConst G :=
  (exists_quasiTriangleConst (G := G)).choose_spec.1

/-- `quasiTriangleConst G` is strictly positive. -/
theorem quasiTriangleConst_pos : 0 < quasiTriangleConst G :=
  zero_lt_one.trans_le (one_le_quasiTriangleConst (G := G))

/-- **Quasi-triangle inequality** for `homNorm`. -/
theorem homNorm_mul_le (x y : G) :
    homNorm (x * y) ≤ quasiTriangleConst G * (homNorm x + homNorm y) :=
  (exists_quasiTriangleConst (G := G)).choose_spec.2 x y

/-! ### Left-Invariant Quasi-Metric, Open Quasi-Balls, and Exact Volume Scaling -/

/-- The canonical left-invariant **homogeneous quasi-metric** $d(x, y) := |x^{-1} y|$ on $G$. -/
noncomputable def homDist (x y : G) : ℝ := homNorm (x⁻¹ * y)

/-- Definitional unfolding of `HomogeneousGroup.homDist`. -/
theorem homDist_def (x y : G) : homDist x y = homNorm (x⁻¹ * y) := rfl

/-- Nonnegativity of `homDist`. -/
theorem homDist_nonneg (x y : G) : 0 ≤ homDist x y := homNorm_nonneg _

@[simp, grind =]
theorem homDist_self (x : G) : homDist x x = 0 := by simp [homDist_def]

@[simp, grind =]
theorem homDist_eq_zero_iff {x y : G} : homDist x y = 0 ↔ x = y := by
  rw [homDist_def, homNorm_eq_zero_iff, inv_mul_eq_one, eq_comm]

/-- Symmetry of `homDist`. -/
theorem homDist_symm (x y : G) : homDist x y = homDist y x := by
  rw [homDist_def, homDist_def, ← homNorm_inv (x⁻¹ * y), mul_inv_rev, inv_inv]

@[simp, grind =]
theorem homDist_mul_left (g x y : G) : homDist (g * x) (g * y) = homDist x y := by
  simp [homDist_def, mul_assoc]

@[simp, grind =]
theorem homDist_one_left (x : G) : homDist 1 x = homNorm x := by simp [homDist_def]

@[simp, grind =]
theorem homDist_one_right (x : G) : homDist x 1 = homNorm x := by simp [homDist_def]

/-- Degree-one homogeneity of `homDist` under nonnegative dilations. -/
theorem homDist_dilation {r : ℝ} (hr : 0 ≤ r) (x y : G) :
    homDist (dilation r x) (dilation r y) = r * homDist x y := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · rw [homDist_def, homDist_def, ← dilation_inv hpos, ← dilation_mul hpos, homNorm_dilation hr]

/-- Quasi-triangle inequality for `homDist`. -/
theorem homDist_triangle (x y z : G) :
    homDist x z ≤ quasiTriangleConst G * (homDist x y + homDist y z) := by
  have h : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by group
  rw [homDist_def, homDist_def, homDist_def, h]; exact homNorm_mul_le _ _

/-- Open **homogeneous quasi-ball** $B(x, r) := \{y \in G : d(x, y) < r\}$. -/
def homBall (x : G) (r : ℝ) : Set G := {y : G | homDist x y < r}

/-- Definitional unfolding of `HomogeneousGroup.homBall`. -/
theorem homBall_def (x : G) (r : ℝ) : homBall x r = {y : G | homDist x y < r} := rfl

@[simp, grind =]
theorem mem_homBall_iff {x y : G} {r : ℝ} : y ∈ homBall x r ↔ homDist x y < r := Iff.rfl

/-- Every open quasi-ball `homBall x r` is open. -/
theorem isOpen_homBall (x : G) (r : ℝ) : IsOpen (homBall x r) :=
  isOpen_lt (continuous_homNorm.comp (continuous_const.mul continuous_id)) continuous_const

/-- Every open quasi-ball `homBall x r` is Borel measurable. -/
theorem measurableSet_homBall (x : G) (r : ℝ) : MeasurableSet (homBall x r) :=
  (isOpen_homBall x r).measurableSet

/-- Every open quasi-ball of positive radius contains its center. -/
theorem mem_homBall_self (x : G) {r : ℝ} (hr : 0 < r) : x ∈ homBall x r := by simpa using hr

/-- Every open quasi-ball $B(x, r)$ ($r > 0$) is the left-translate by $x$ of
$\delta_r(B(1, 1))$. -/
theorem homBall_eq_left_mul_dilation (x : G) {r : ℝ} (hr : 0 < r) :
    homBall x r = (fun y ↦ x * dilation r y) '' homBall 1 1 := by
  ext y; constructor
  · intro hy
    refine ⟨dilation r⁻¹ (x⁻¹ * y), ?_, by dsimp only; rw [dilation_dilation_inv hr,
      mul_inv_cancel_left]⟩
    rw [mem_homBall_iff, homDist_one_left, homNorm_dilation (inv_pos.mpr hr).le,
      inv_mul_lt_iff₀ hr, mul_one]; exact hy
  · rintro ⟨z, hz, rfl⟩
    rw [mem_homBall_iff, homDist_def, inv_mul_cancel_left, homNorm_dilation hr.le]
    have hz' : homNorm z < 1 := by simpa using hz
    nlinarith

/-- The open quasi-balls `homBall x r` ($r > 0$) form a neighborhood basis at every point $x$. -/
theorem exists_homBall_subset_nhds {x : G} {U : Set G} (hU : U ∈ 𝓝 x) :
    ∃ r > 0, homBall x r ⊆ U := by
  let V : Set G := (fun y ↦ x * y) ⁻¹' U
  have hV : V ∈ 𝓝 (1 : G) := by
    simpa [V] using (continuous_const_mul x).continuousAt.preimage_mem_nhds (by simpa using hU)
  suffices ∃ r > 0, homBall (1 : G) r ⊆ V by
    obtain ⟨r, hr, hsub⟩ := this
    exact ⟨r, hr, fun y hy ↦ by
      have hmem : x * (x⁻¹ * y) ∈ U := hsub (by simpa [homDist_def] using hy)
      simpa using hmem⟩
  rcases Nat.eq_zero_or_pos (dim G) with hdim0 | hdim
  · refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    have hy1 : y = 1 := coords.injective (by ext i; exact absurd i.isLt (by omega))
    rw [hy1]; exact mem_of_mem_nhds hV
  · have hV' : coords.symm ⁻¹' V ∈ 𝓝 (0 : Fin (dim G) → ℝ) :=
      coords.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV'
    let hne : (Finset.univ : Finset (Fin (dim G))).Nonempty := ⟨⟨0, hdim⟩, Finset.mem_univ _⟩
    let m : ℝ := Finset.univ.inf' hne fun i ↦ δ ^ (weights (G := G) i)⁻¹
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hne).mpr fun i _ ↦ Real.rpow_pos_of_pos hδ _
    refine ⟨m / 4, by positivity, fun y hy ↦ ?_⟩
    have hcoord : coords y ∈ Metric.ball (0 : Fin (dim G) → ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hδ]
      intro i
      have hmi : m ≤ δ ^ (weights (G := G) i)⁻¹ :=
        Finset.inf'_le (fun j ↦ δ ^ (weights (G := G) j)⁻¹) (Finset.mem_univ i)
      have h1 : |coords y i| ^ (weights (G := G) i)⁻¹ < δ ^ (weights (G := G) i)⁻¹ := by
        have hy' : homNorm y < m / 4 := by simpa using hy
        calc |coords y i| ^ (weights (G := G) i)⁻¹
          _ ≤ rawHomNorm y := abs_coord_rpow_le_rawHomNorm y i
          _ ≤ 2 * homNorm y := rawHomNorm_le_two_mul_homNorm y
          _ < m := by linarith
          _ ≤ δ ^ (weights (G := G) i)⁻¹ := hmi
      have hw : 0 < weights (G := G) i := weights_pos i
      calc ‖coords y i‖
        _ = (|coords y i| ^ (weights (G := G) i)⁻¹) ^ weights (G := G) i := by
          rw [Real.norm_eq_abs, ← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hw.ne',
            Real.rpow_one]
        _ < (δ ^ (weights (G := G) i)⁻¹) ^ weights (G := G) i :=
          Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 hw
        _ = δ := by rw [← Real.rpow_mul hδ.le, inv_mul_cancel₀ hw.ne', Real.rpow_one]
    simpa using hball hcoord

variable (G) in
/-- Haar volume of the open unit quasi-ball `homBall 1 1`. -/
noncomputable def unitBallVol : ℝ≥0∞ := haarMeasure G (homBall (1 : G) 1)

/-- Definitional unfolding of `HomogeneousGroup.unitBallVol`. -/
theorem unitBallVol_def : unitBallVol G = haarMeasure G (homBall (1 : G) 1) := rfl

/-- The open unit quasi-ball has strictly positive Haar measure. -/
theorem unitBallVol_pos : 0 < unitBallVol G :=
  (isOpen_homBall 1 1).measure_pos (haarMeasure G) ⟨1, mem_homBall_self 1 zero_lt_one⟩

/-- The open unit quasi-ball has finite Haar measure. -/
theorem unitBallVol_ne_top : unitBallVol G ≠ ⊤ := by
  have hsub : homBall (1 : G) 1 ⊆ {x : G | homNorm x ≤ 1} := fun x hx ↦
    (show homNorm x < 1 by simpa using hx).le
  exact ((measure_mono hsub).trans_lt (isCompact_closedHomBall 1).measure_lt_top).ne

/-- **Exact ball volume scaling**: $\mu(B(x, r)) = r^Q \cdot \mu(B(1, 1))$ for all $x \in G$ and
$r > 0$. -/
theorem haarMeasure_homBall (x : G) {r : ℝ} (hr : 0 < r) :
    haarMeasure G (homBall x r) = ENNReal.ofReal (r ^ homDim G) * unitBallVol G := by
  have himg : homBall x r = (fun y ↦ x * y) '' (dilation r '' homBall 1 1) := by
    rw [homBall_eq_left_mul_dilation x hr, ← Set.image_comp]; rfl
  have hpre : (fun y : G ↦ x * y) '' (dilation r '' homBall 1 1) =
      (fun y : G ↦ x⁻¹ * y) ⁻¹' (dilation r '' homBall 1 1) := by
    ext y; simp [Set.mem_image, eq_inv_mul_iff_mul_eq]
  rw [himg, hpre, measure_preimage_mul, haarMeasure_image_dilation hr, unitBallVol_def]

/-- **Exact doubling property**: $\mu(B(x, 2 r)) = 2^Q \cdot \mu(B(x, r))$ for all $x \in G$ and
$r > 0$. -/
theorem haarMeasure_homBall_two_mul (x : G) {r : ℝ} (hr : 0 < r) :
    haarMeasure G (homBall x (2 * r)) =
      ENNReal.ofReal ((2 : ℝ) ^ homDim G) * haarMeasure G (homBall x r) := by
  rw [haarMeasure_homBall x (by positivity), haarMeasure_homBall x hr,
    Real.mul_rpow zero_le_two hr.le, ENNReal.ofReal_mul (by positivity), mul_assoc]

/-! ### Outer Tail Decay and Sharp Rapid-Decay Integrability -/

variable (G) in
/-- Explicit outer tail constant $2^Q (1 - 2^{Q - L})^{-1}$ for rapid-decay integration on $G$. -/
noncomputable def tailConst (L : ℝ) : ℝ := (2 : ℝ) ^ homDim G / (1 - (2 : ℝ) ^ (homDim G - L))

/-- Definitional unfolding of `HomogeneousGroup.tailConst`. -/
theorem tailConst_def (L : ℝ) :
    tailConst G L = (2 : ℝ) ^ homDim G / (1 - (2 : ℝ) ^ (homDim G - L)) := rfl

/-- Positivity of `tailConst G L` whenever `homDim G < L`. -/
theorem tailConst_pos {L : ℝ} (hL : homDim G < L) : 0 < tailConst G L := by
  rw [tailConst_def]
  have hlt : (2 : ℝ) ^ (homDim G - L) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hL)
  exact div_pos (Real.rpow_pos_of_pos zero_lt_two _) (sub_pos.mpr hlt)

private theorem pairwise_disjoint_dyadicShell {R : ℝ} (hR : 0 < R) :
    Pairwise (Disjoint on fun k : ℕ ↦
      {x : G | (2 : ℝ) ^ k * R ≤ homNorm x ∧ homNorm x < (2 : ℝ) ^ (k + 1) * R}) := by
  have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint
      {x : G | (2 : ℝ) ^ i * R ≤ homNorm x ∧ homNorm x < (2 : ℝ) ^ (i + 1) * R}
      {x : G | (2 : ℝ) ^ j * R ≤ homNorm x ∧ homNorm x < (2 : ℝ) ^ (j + 1) * R} := by
    intro i j hlt; rw [Set.disjoint_left]; intro x hxi hxj
    have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
    have hmul : (2 : ℝ) ^ (i + 1) * R ≤ (2 : ℝ) ^ j * R := mul_le_mul_of_nonneg_right hpow hR.le
    linarith [hxi.2, hxj.1]
  intro i j hij; rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- **Outer tail estimate**: for every $L > Q$ and $R > 0$,
$\int_{|x| \ge R} (1 + |x|)^{-L}\,d\mu(x) \le C_{G, L} R^{Q - L} \mu(B(1, 1))$. -/
theorem lintegral_one_add_homNorm_rpow_tail_le {L R : ℝ} (hL : homDim G < L) (hR : 0 < R) :
    ∫⁻ x in {x : G | R ≤ homNorm x}, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G ≤
      ENNReal.ofReal (tailConst G L * R ^ (homDim G - L)) * unitBallVol G := by
  have hL_pos : 0 < L := homDim_nonneg.trans_lt hL
  let A : ℕ → Set G := fun k ↦
    {x : G | (2 : ℝ) ^ k * R ≤ homNorm x ∧ homNorm x < (2 : ℝ) ^ (k + 1) * R}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_le measurable_const continuous_homNorm.measurable).inter
      (measurableSet_lt continuous_homNorm.measurable measurable_const)
  have hA_union : {x : G | R ≤ homNorm x} = ⋃ k : ℕ, A k := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]; constructor
    · intro hx
      have hratio : 1 ≤ homNorm x / R := (one_le_div hR).mpr hx
      have hex : ∃ n : ℕ, homNorm x / R < (2 : ℝ) ^ n :=
        pow_unbounded_of_one_lt (homNorm x / R) one_lt_two
      classical
      let n := Nat.find hex
      have hn : homNorm x / R < (2 : ℝ) ^ n := Nat.find_spec hex
      have hn_pos : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        rw [hn0, pow_zero] at hn; linarith
      refine ⟨n - 1, ?_, by rw [Nat.sub_add_cancel hn_pos]; exact (div_lt_iff₀ hR).mp hn⟩
      have hprev : ¬ (homNorm x / R < (2 : ℝ) ^ (n - 1)) :=
        Nat.find_min hex (Nat.sub_lt hn_pos zero_lt_one)
      push Not at hprev; exact (le_div_iff₀ hR).mp hprev
    · rintro ⟨k, hlo, _⟩; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two; nlinarith
  let q : ℝ := (2 : ℝ) ^ (homDim G - L)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt : q < 1 := by
    simpa [q] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (sub_neg.mpr hL)
  have hshell : ∀ k : ℕ,
      ∫⁻ x in A k, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G ≤
        ENNReal.ofReal ((2 : ℝ) ^ homDim G * R ^ (homDim G - L)) *
          unitBallVol G * (ENNReal.ofReal q) ^ k := fun k ↦ by
    have h2kR : 0 < (2 : ℝ) ^ k * R := by positivity
    have h2k1R : 0 < (2 : ℝ) ^ (k + 1) * R := by positivity
    have hpt : ∀ x ∈ A k,
        ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ≤ ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-L)) :=
      fun x hx ↦ ENNReal.ofReal_le_ofReal <|
        Real.rpow_le_rpow_of_nonpos h2kR (by linarith [hx.1]) (neg_nonpos.mpr hL_pos.le)
    have hmeas_le : haarMeasure G (A k) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * R) ^ homDim G) * unitBallVol G :=
      (measure_mono fun x hx ↦ by simpa using hx.2).trans_eq (haarMeasure_homBall 1 h2k1R)
    calc ∫⁻ x in A k, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G
      _ ≤ ∫⁻ _ in A k, ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-L)) ∂haarMeasure G :=
          setLIntegral_mono' (hA_meas k) hpt
      _ = ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-L)) * haarMeasure G (A k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * R) ^ (-L)) *
            (ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * R) ^ homDim G) * unitBallVol G) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ homDim G * R ^ (homDim G - L)) *
            unitBallVol G * (ENNReal.ofReal q) ^ k := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg h2kR.le _),
            ← ENNReal.ofReal_pow hq_pos.le, mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [Real.mul_rpow (by positivity) hR.le, Real.mul_rpow (by positivity) hR.le,
            pow_succ, Real.mul_rpow (by positivity) zero_le_two,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast q k, ← Real.rpow_mul zero_le_two]
          have hRpow : R ^ (-L) * R ^ homDim G = R ^ (homDim G - L) := by
            rw [← Real.rpow_add hR, neg_add_eq_sub]
          have h2pow : (2 : ℝ) ^ ((k : ℝ) * -L) * (2 : ℝ) ^ ((k : ℝ) * homDim G) =
              (2 : ℝ) ^ ((homDim G - L) * (k : ℝ)) := by
            rw [← Real.rpow_add zero_lt_two]; congr 1; ring
          calc (2 : ℝ) ^ ((k : ℝ) * -L) * R ^ (-L) *
                ((2 : ℝ) ^ ((k : ℝ) * homDim G) * (2 : ℝ) ^ homDim G * R ^ homDim G)
            _ = (2 : ℝ) ^ homDim G * (R ^ (-L) * R ^ homDim G) *
                  ((2 : ℝ) ^ ((k : ℝ) * -L) * (2 : ℝ) ^ ((k : ℝ) * homDim G)) := by ring
            _ = (2 : ℝ) ^ homDim G * R ^ (homDim G - L) *
                  (2 : ℝ) ^ ((homDim G - L) * (k : ℝ)) := by rw [hRpow, h2pow]
  rw [hA_union, lintegral_iUnion hA_meas (pairwise_disjoint_dyadicShell hR)]
  calc ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ homDim G * R ^ (homDim G - L)) *
          unitBallVol G * (ENNReal.ofReal q) ^ k := tsum_le_tsum hshell
    _ = ENNReal.ofReal ((2 : ℝ) ^ homDim G * R ^ (homDim G - L)) *
          unitBallVol G * ∑' k : ℕ, (ENNReal.ofReal q) ^ k := by rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (tailConst G L * R ^ (homDim G - L)) * unitBallVol G := by
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hq_pos.le,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt), mul_right_comm,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; rw [tailConst_def, div_eq_mul_inv]; ring

/-- **Sharp rapid-decay integrability threshold**: on any nontrivial homogeneous group $G$,
$(1 + |x|)^{-L}$ is Haar-integrable if and only if $L > Q$. -/
theorem lintegral_one_add_homNorm_rpow_lt_top_iff [Nontrivial G] {L : ℝ} :
    (∫⁻ x : G, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G) < ⊤ ↔ homDim G < L := by
  have hQ_pos : 0 < homDim G := homDim_pos (G := G)
  constructor
  · intro hlt; by_contra hle; push Not at hle
    let S : ℕ → Set G := fun k ↦
      {x : G | (2 : ℝ) ^ k * 1 ≤ homNorm x ∧ homNorm x < (2 : ℝ) ^ (k + 1) * 1}
    have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
      (measurableSet_le measurable_const continuous_homNorm.measurable).inter
        (measurableSet_lt continuous_homNorm.measurable measurable_const)
    have hS_vol : ∀ k : ℕ,
        haarMeasure G (S k) =
          ENNReal.ofReal (((2 : ℝ) ^ homDim G - 1) * ((2 : ℝ) ^ k) ^ homDim G) *
            unitBallVol G := fun k ↦ by
      have hdiff : S k = homBall (1 : G) ((2 : ℝ) ^ (k + 1)) \ homBall (1 : G) ((2 : ℝ) ^ k) := by
        ext x; simp [S, and_comm]
      have hsub : homBall (1 : G) ((2 : ℝ) ^ k) ⊆ homBall (1 : G) ((2 : ℝ) ^ (k + 1)) :=
        fun x hx ↦ by
          have hx' : homNorm x < (2 : ℝ) ^ k := by simpa using hx
          simpa using lt_of_lt_of_le hx' (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
      have hfin : haarMeasure G (homBall (1 : G) ((2 : ℝ) ^ k)) ≠ ⊤ := by
        rw [haarMeasure_homBall 1 (by positivity)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top unitBallVol_ne_top
      rw [hdiff, measure_sdiff hsub (measurableSet_homBall 1 _).nullMeasurableSet hfin,
        haarMeasure_homBall 1 (by positivity), haarMeasure_homBall 1 (by positivity),
        ← ENNReal.sub_mul (fun _ _ ↦ unitBallVol_ne_top), ← ENNReal.ofReal_sub _ (by positivity)]
      congr 2; rw [pow_succ, Real.mul_rpow (by positivity) zero_le_two]; ring
    have h2Q_gt : (1 : ℝ) < (2 : ℝ) ^ homDim G := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hQ_pos
    let c₀ : ℝ := min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ homDim G - 1)
    have hc₀_pos : 0 < c₀ :=
      mul_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)) (sub_pos.mpr h2Q_gt)
    have hlower : ∀ k : ℕ, ENNReal.ofReal c₀ * unitBallVol G ≤
        ∫⁻ x in S k, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G := fun k ↦ by
      have hpt : ∀ x ∈ S k,
          ENNReal.ofReal (min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ k) ^ (-homDim G)) ≤
            ENNReal.ofReal ((1 + homNorm x) ^ (-L)) := fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1x : 1 ≤ 1 + homNorm x := by linarith [homNorm_nonneg x]
        have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
        have h2k_neg : ((2 : ℝ) ^ k) ^ (-homDim G) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h2k_ge (neg_nonpos.mpr hQ_pos.le)
        by_cases hL0 : L ≤ 0
        · have hge1 : 1 ≤ (1 + homNorm x) ^ (-L) := Real.one_le_rpow h1x (neg_nonneg.mpr hL0)
          calc min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ k) ^ (-homDim G)
            _ ≤ 1 * 1 := mul_le_mul (min_le_left _ _) h2k_neg (by positivity) zero_le_one
            _ ≤ (1 + homNorm x) ^ (-L) := by linarith
        · push Not at hL0
          have hup : 1 + homNorm x ≤ (2 : ℝ) ^ 2 * (2 : ℝ) ^ k := by
            have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
            linarith [hx.2, show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by rw [pow_succ]; ring]
          have hpow2 : ((2 : ℝ) ^ 2 : ℝ) ^ (-L) = (2 : ℝ) ^ (-2 * L) := by
            rw [show ((2 : ℝ) ^ 2 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
              ← Real.rpow_mul zero_le_two]; ring_nf
          calc min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ k) ^ (-homDim G)
            _ ≤ (2 : ℝ) ^ (-2 * L) * ((2 : ℝ) ^ k) ^ (-L) := mul_le_mul (min_le_right _ _)
                (Real.rpow_le_rpow_of_exponent_le h2k_ge (neg_le_neg hle))
                (by positivity) (by positivity)
            _ = ((2 : ℝ) ^ 2 * (2 : ℝ) ^ k) ^ (-L) := by
                rw [Real.mul_rpow (by positivity) (by positivity), hpow2]
            _ ≤ (1 + homNorm x) ^ (-L) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hup (neg_nonpos.mpr hL0.le)
      calc ENNReal.ofReal c₀ * unitBallVol G
        _ = ENNReal.ofReal (min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ k) ^ (-homDim G)) *
              haarMeasure G (S k) := by
            rw [hS_vol k, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have hcancel : ((2 : ℝ) ^ k) ^ (-homDim G) * ((2 : ℝ) ^ k) ^ homDim G = 1 := by
              rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
            dsimp [c₀]
            calc min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ homDim G - 1)
              _ = min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ homDim G - 1) *
                    (((2 : ℝ) ^ k) ^ (-homDim G) * ((2 : ℝ) ^ k) ^ homDim G) := by
                  rw [hcancel, mul_one]
              _ = min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ k) ^ (-homDim G) *
                    (((2 : ℝ) ^ homDim G - 1) * ((2 : ℝ) ^ k) ^ homDim G) := by ring
        _ = ∫⁻ _ in S k,
              ENNReal.ofReal (min 1 ((2 : ℝ) ^ (-2 * L)) * ((2 : ℝ) ^ k) ^ (-homDim G))
              ∂haarMeasure G := (setLIntegral_const (S k) _).symm
        _ ≤ ∫⁻ x in S k, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G :=
            setLIntegral_mono' (hS_meas k) hpt
    have hpos : ENNReal.ofReal c₀ * unitBallVol G ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hc₀_pos).ne' unitBallVol_pos.ne'
    have htop : ∫⁻ x : G, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G = ⊤ :=
      top_unique <| calc ⊤
        _ = ∑' _ : ℕ, (ENNReal.ofReal c₀ * unitBallVol G) :=
            (ENNReal.tsum_const_eq_top_of_ne_zero hpos).symm
        _ ≤ ∑' k : ℕ, ∫⁻ x in S k, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G :=
            tsum_le_tsum hlower
        _ = ∫⁻ x in ⋃ k : ℕ, S k, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G :=
            (lintegral_iUnion hS_meas (pairwise_disjoint_dyadicShell zero_lt_one) _).symm
        _ ≤ ∫⁻ x : G, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G :=
            setLIntegral_le_lintegral _ _
    exact hlt.ne htop
  · intro hL
    have hL_pos : 0 < L := hQ_pos.trans hL
    have hunion : (Set.univ : Set G) = homBall (1 : G) 1 ∪ {x : G | 1 ≤ homNorm x} := by
      ext x; simp [lt_or_ge]
    have hball_le :
        ∫⁻ x in homBall (1 : G) 1, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G ≤
          unitBallVol G := by
      calc ∫⁻ x in homBall (1 : G) 1, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G
        _ ≤ ∫⁻ _ in homBall (1 : G) 1, (1 : ℝ≥0∞) ∂haarMeasure G := by
            refine setLIntegral_mono' (measurableSet_homBall 1 1) fun x _ ↦ ?_
            rw [← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one
              (by linarith [homNorm_nonneg x]) (neg_nonpos.mpr hL_pos.le)
        _ = unitBallVol G := by rw [setLIntegral_const, one_mul, unitBallVol_def]
    calc ∫⁻ x : G, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G
      _ = ∫⁻ x in Set.univ, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G := by
          rw [setLIntegral_univ]
      _ ≤ (∫⁻ x in homBall (1 : G) 1, ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G) +
            ∫⁻ x in {x : G | 1 ≤ homNorm x},
              ENNReal.ofReal ((1 + homNorm x) ^ (-L)) ∂haarMeasure G := by
          rw [hunion]; exact lintegral_union_le _ _ _
      _ ≤ unitBallVol G +
            ENNReal.ofReal (tailConst G L * (1 : ℝ) ^ (homDim G - L)) * unitBallVol G :=
          add_le_add hball_le (lintegral_one_add_homNorm_rpow_tail_le (G := G) hL zero_lt_one)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨unitBallVol_ne_top.lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top unitBallVol_ne_top.lt_top⟩

end CoreAPI

/-! ### Concrete `[Nontrivial]` Witnesses: Euclidean Space and the Heisenberg Group -/

section EuclideanWitness

/-- Coordinate homeomorphism `Multiplicative (Fin d → ℝ) ≃ₜ (Fin d → ℝ)`. -/
def multiplicativePiCoords (d : ℕ) : Multiplicative (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun := Multiplicative.toAdd; invFun := Multiplicative.ofAdd
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_id; continuous_invFun := continuous_id

@[simp, grind =]
theorem multiplicativePiCoords_apply {d : ℕ} (x : Multiplicative (Fin d → ℝ)) :
    multiplicativePiCoords d x = Multiplicative.toAdd x := rfl

@[simp, grind =]
theorem multiplicativePiCoords_symm_apply {d : ℕ} (u : Fin d → ℝ) :
    (multiplicativePiCoords d).symm u = Multiplicative.ofAdd u := rfl

/-- Euclidean space `Multiplicative (Fin d → ℝ)` is a smooth homogeneous group with isotropic
weights `fun _ ↦ 1` and homogeneous dimension `d`. -/
instance instSmoothHomogeneousGroupMultiplicativePi (d : ℕ) :
    SmoothHomogeneousGroup (Multiplicative (Fin d → ℝ)) where
  dim := d; coords := multiplicativePiCoords d; coords_one := rfl
  weights := fun _ ↦ 1; weights_pos := fun _ ↦ zero_lt_one
  dilation_mul_raw {r} _ x y := by apply Multiplicative.toAdd.injective; ext i; simp [mul_add]
  isLeftInvariant_haarMeasure := by
    have hmap : Measure.map (multiplicativePiCoords d).symm (volume : Measure (Fin d → ℝ)) =
        (volume : Measure (Fin d → ℝ)) := Measure.map_id
    rw [hmap]; exact TauCeti.instIsMulLeftInvariantMultiplicative (volume : Measure (Fin d → ℝ))
  isRightInvariant_haarMeasure := by
    have hmap : Measure.map (multiplicativePiCoords d).symm (volume : Measure (Fin d → ℝ)) =
        (volume : Measure (Fin d → ℝ)) := Measure.map_id
    rw [hmap]
    exact ⟨fun g ↦
      (inferInstance : (volume : Measure (Fin d → ℝ)).IsAddRightInvariant).map_add_right_eq_self g⟩
  contDiff_mul_coords := contDiff_fst.add contDiff_snd
  contDiff_inv_coords := contDiff_id.neg

@[simp]
theorem dim_multiplicative_pi (d : ℕ) : dim (Multiplicative (Fin d → ℝ)) = d := rfl

@[simp]
theorem homDim_multiplicative_pi (d : ℕ) : homDim (Multiplicative (Fin d → ℝ)) = d := by
  simp [homDim_def, HomogeneousGroup.weights]

/-- For $d > 0$, the Euclidean homogeneous group `Multiplicative (Fin d → ℝ)` is nontrivial. -/
theorem nontrivial_multiplicative_pi {d : ℕ} (hd : 0 < d) :
    Nontrivial (Multiplicative (Fin d → ℝ)) := dim_pos_iff_nontrivial.mp hd

end EuclideanWitness

section HeisenbergWitness

/-- Coordinate homeomorphism `TauCeti.HeisenbergGroup ℝ ≃ₜ (Fin 3 → ℝ)` sending
`⟨x, y, z⟩ ↦ ![x, y, z]`. -/
def heisenbergCoords : TauCeti.HeisenbergGroup ℝ ≃ₜ (Fin 3 → ℝ) where
  toFun g := ![g.x, g.y, g.z]
  invFun u := ⟨u 0, u 1, u 2⟩
  left_inv g := by ext <;> rfl
  right_inv u := by ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i
    · exact TauCeti.HeisenbergGroup.continuous_x
    · exact TauCeti.HeisenbergGroup.continuous_y
    · exact TauCeti.HeisenbergGroup.continuous_z
  continuous_invFun := TauCeti.HeisenbergGroup.continuous_iff.mpr
    ⟨continuous_apply 0, continuous_apply 1, continuous_apply 2⟩

@[simp, grind =]
theorem heisenbergCoords_apply (g : TauCeti.HeisenbergGroup ℝ) :
    heisenbergCoords g = ![g.x, g.y, g.z] := rfl

@[simp, grind =]
theorem heisenbergCoords_symm_apply (u : Fin 3 → ℝ) :
    heisenbergCoords.symm u = ⟨u 0, u 1, u 2⟩ := rfl

private theorem map_heisenbergCoords_symm_volume :
    Measure.map heisenbergCoords.symm volume = TauCeti.HeisenbergGroup.haarMeasure := by
  let e₁ : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0
  let e₂ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ := e₁.trans (MeasurableEquiv.prodCongr (.refl ℝ) e₂)
  have he_mp : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)))
  have hcomp : (heisenbergCoords.symm : (Fin 3 → ℝ) → TauCeti.HeisenbergGroup ℝ) =
      (TauCeti.HeisenbergGroup.homeomorphProd (R := ℝ)).symm ∘ e := by
    ext u <;> simp only [Function.comp_apply, TauCeti.HeisenbergGroup.homeomorphProd_symm_apply] <;>
      rfl
  rw [TauCeti.HeisenbergGroup.haarMeasure_def, hcomp,
    ← Measure.map_map (TauCeti.HeisenbergGroup.homeomorphProd (R := ℝ)).symm.continuous.measurable
      e.measurable, he_mp.map_eq]

/-- The real Heisenberg group `TauCeti.HeisenbergGroup ℝ` is a smooth homogeneous group of
topological dimension $3$, weights $(1, 1, 2)$, and homogeneous dimension $4$. -/
instance instSmoothHomogeneousGroupHeisenberg :
    SmoothHomogeneousGroup (TauCeti.HeisenbergGroup ℝ) where
  dim := 3; coords := heisenbergCoords
  coords_one := by ext i; fin_cases i <;> rfl
  weights := ![1, 1, 2]; weights_pos i := by fin_cases i <;> norm_num
  dilation_mul_raw {r} _ p q := by
    ext
    · simp [mul_add]
    · simp [mul_add]
    · simp only [heisenbergCoords_symm_apply, heisenbergCoords_apply, TauCeti.HeisenbergGroup.mul_z,
        TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        Real.rpow_one, Real.rpow_two]
      ring
  isLeftInvariant_haarMeasure := by
    rw [map_heisenbergCoords_symm_volume]
    exact TauCeti.HeisenbergGroup.instIsMulLeftInvariantHaarMeasure
  isRightInvariant_haarMeasure := by
    rw [map_heisenbergCoords_symm_volume]
    exact TauCeti.HeisenbergGroup.instIsMulRightInvariantHaarMeasure
  contDiff_mul_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have h01 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 0) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).comp contDiff_fst
    have h02 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 0) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).comp contDiff_snd
    have h11 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 1) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).comp contDiff_fst
    have h12 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 1) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).comp contDiff_snd
    have h21 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.1 2) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).comp contDiff_fst
    have h22 : ContDiff ℝ ⊤ (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ p.2 2) :=
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)).comp contDiff_snd
    fin_cases i
    · exact h01.add h02
    · exact h11.add h12
    · exact (h21.add h22).add (h01.mul h12)
  contDiff_inv_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have h0 : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ u 0) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)
    have h1 : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ u 1) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)
    have h2 : ContDiff ℝ ⊤ (fun u : Fin 3 → ℝ ↦ u 2) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
    fin_cases i
    · exact h0.neg
    · exact h1.neg
    · exact h2.neg.add (h0.mul h1)

@[simp]
theorem dim_heisenberg : dim (TauCeti.HeisenbergGroup ℝ) = 3 := rfl

@[simp]
theorem homDim_heisenberg : homDim (TauCeti.HeisenbergGroup ℝ) = 4 := by
  change ∑ i : Fin 3, (![1, 1, 2] : Fin 3 → ℝ) i = 4
  simp [Fin.sum_univ_three]; norm_num

/-- `TauCeti.HeisenbergGroup ℝ` is nontrivial. -/
theorem nontrivial_heisenberg : Nontrivial (TauCeti.HeisenbergGroup ℝ) :=
  dim_pos_iff_nontrivial.mp (by norm_num)

/-- The homogeneous-group Haar measure on `TauCeti.HeisenbergGroup ℝ` agrees with
`TauCeti.HeisenbergGroup.haarMeasure`. -/
theorem heisenberg_haarMeasure_eq :
    haarMeasure (TauCeti.HeisenbergGroup ℝ) = TauCeti.HeisenbergGroup.haarMeasure :=
  map_heisenbergCoords_symm_volume

/-- For every $r \in \mathbb{R}$, the homogeneous-group dilation on `TauCeti.HeisenbergGroup ℝ`
coincides with `TauCeti.HeisenbergGroup.dilation`. -/
theorem heisenberg_dilation_eq_koranyi (r : ℝ) (p : TauCeti.HeisenbergGroup ℝ) :
    dilation r p = TauCeti.HeisenbergGroup.dilation r p := by
  change (⟨r ^ (1 : ℝ) * p.x, r ^ (1 : ℝ) * p.y, r ^ (2 : ℝ) * p.z⟩ : TauCeti.HeisenbergGroup ℝ) =
    ⟨r * p.x, r * p.y, r ^ 2 * p.z⟩
  simp [Real.rpow_one]

private theorem heisenberg_rawHomNorm_eq (p : TauCeti.HeisenbergGroup ℝ) :
    rawHomNorm p = |p.x| + |p.y| + √|p.z| := by
  change ∑ i : Fin 3, |![p.x, p.y, p.z] i| ^ ((![1, 1, 2] : Fin 3 → ℝ) i)⁻¹ = |p.x| + |p.y| + √|p.z|
  simp [Fin.sum_univ_three, Real.sqrt_eq_rpow]

/-- Explicit bi-Lipschitz equivalence between `HomogeneousGroup.homNorm` and
`TauCeti.HeisenbergGroup.koranyiNorm` on `TauCeti.HeisenbergGroup ℝ`:
$\frac{1}{3} |p|_{\mathrm{K}} \le |p| \le 3 |p|_{\mathrm{K}}$ for all $p$. -/
theorem heisenberg_homNorm_equiv_koranyiNorm (p : TauCeti.HeisenbergGroup ℝ) :
    (1 / 3 : ℝ) * TauCeti.HeisenbergGroup.koranyiNorm p ≤ homNorm p ∧
      homNorm p ≤ 3 * TauCeti.HeisenbergGroup.koranyiNorm p := by
  have hnorm : homNorm p = |p.x| + |p.y| + (√|p.z| + √|p.x * p.y - p.z|) / 2 := by
    rw [homNorm_def, heisenberg_rawHomNorm_eq, heisenberg_rawHomNorm_eq]
    simp only [TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
      TauCeti.HeisenbergGroup.inv_z, abs_neg]
    rw [show -p.z + p.x * p.y = p.x * p.y - p.z by ring]; ring
  have hK_nn : 0 ≤ TauCeti.HeisenbergGroup.koranyiNorm p :=
    TauCeti.HeisenbergGroup.koranyiNorm_nonneg p
  have hH_nn : 0 ≤ homNorm p := homNorm_nonneg p
  constructor
  · have hxy_le : |p.x| + |p.y| ≤ homNorm p := by
      rw [hnorm]; linarith [Real.sqrt_nonneg |p.z|, Real.sqrt_nonneg |p.x * p.y - p.z|]
    have hrad_le : (√|p.z| + √|p.x * p.y - p.z|) / 2 ≤ homNorm p := by
      rw [hnorm]; linarith [abs_nonneg p.x, abs_nonneg p.y]
    have hxy_sq : p.x ^ 2 + p.y ^ 2 ≤ homNorm p ^ 2 := by
      have h1 : p.x ^ 2 + p.y ^ 2 ≤ (|p.x| + |p.y|) ^ 2 := by
        nlinarith [sq_abs p.x, sq_abs p.y, abs_nonneg p.x, abs_nonneg p.y]
      nlinarith [abs_nonneg p.x, abs_nonneg p.y]
    have hbz_le : |TauCeti.HeisenbergGroup.balancedZ p| ≤ 2 * homNorm p ^ 2 := by
      have h2bz : 2 * TauCeti.HeisenbergGroup.balancedZ p = p.z - (p.x * p.y - p.z) := by
        rw [TauCeti.HeisenbergGroup.balancedZ_def]; ring
      have habs2 : 2 * |TauCeti.HeisenbergGroup.balancedZ p| ≤ |p.z| + |p.x * p.y - p.z| := by
        have htri := abs_sub p.z (p.x * p.y - p.z)
        rw [← h2bz, abs_mul, abs_of_pos (zero_lt_two' ℝ)] at htri; exact htri
      have hsq : |p.z| + |p.x * p.y - p.z| ≤ (√|p.z| + √|p.x * p.y - p.z|) ^ 2 := by
        have hs1 := Real.sq_sqrt (abs_nonneg p.z)
        have hs2 := Real.sq_sqrt (abs_nonneg (p.x * p.y - p.z))
        nlinarith [Real.sqrt_nonneg |p.z|, Real.sqrt_nonneg |p.x * p.y - p.z|]
      have hrad_sq : ((√|p.z| + √|p.x * p.y - p.z|) / 2) ^ 2 ≤ homNorm p ^ 2 := by
        nlinarith [Real.sqrt_nonneg |p.z|, Real.sqrt_nonneg |p.x * p.y - p.z|]
      linarith
    have hbz_sq : TauCeti.HeisenbergGroup.balancedZ p ^ 2 ≤ 4 * homNorm p ^ 4 := by
      have hsq : |TauCeti.HeisenbergGroup.balancedZ p| ^ 2 ≤ (2 * homNorm p ^ 2) ^ 2 := by
        nlinarith [abs_nonneg (TauCeti.HeisenbergGroup.balancedZ p)]
      rw [sq_abs] at hsq; linarith
    have h4 : (p.x ^ 2 + p.y ^ 2) ^ 2 + 16 * TauCeti.HeisenbergGroup.balancedZ p ^ 2 ≤
        (3 * homNorm p) ^ 4 := by
      have hxy4 : (p.x ^ 2 + p.y ^ 2) ^ 2 ≤ homNorm p ^ 4 := by
        nlinarith [sq_nonneg p.x, sq_nonneg p.y]
      have h81 : (3 * homNorm p) ^ 4 = 81 * homNorm p ^ 4 := by ring
      nlinarith [pow_nonneg hH_nn 4]
    have hK_le : TauCeti.HeisenbergGroup.koranyiNorm p ≤ 3 * homNorm p := by
      rw [TauCeti.HeisenbergGroup.koranyiNorm_def]
      exact Real.sqrt_le_iff.mpr ⟨by positivity,
        Real.sqrt_le_iff.mpr ⟨by positivity, by linarith⟩⟩
    linarith
  · have hx := TauCeti.HeisenbergGroup.abs_x_le_koranyiNorm p
    have hy := TauCeti.HeisenbergGroup.abs_y_le_koranyiNorm p
    have hbz := TauCeti.HeisenbergGroup.four_mul_abs_balancedZ_le_sq_koranyiNorm p
    have hxy_half : |p.x * p.y / 2| ≤ TauCeti.HeisenbergGroup.koranyiNorm p ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (zero_lt_two' ℝ)]; nlinarith [abs_nonneg p.x, abs_nonneg p.y]
    have hz_le : |p.z| ≤ TauCeti.HeisenbergGroup.koranyiNorm p ^ 2 := by
      have htri := abs_add_le (TauCeti.HeisenbergGroup.balancedZ p) (p.x * p.y / 2)
      rw [show TauCeti.HeisenbergGroup.balancedZ p + p.x * p.y / 2 = p.z by
        rw [TauCeti.HeisenbergGroup.balancedZ_def]; ring] at htri
      linarith [sq_nonneg (TauCeti.HeisenbergGroup.koranyiNorm p)]
    have hz'_le : |p.x * p.y - p.z| ≤ TauCeti.HeisenbergGroup.koranyiNorm p ^ 2 := by
      have htri := abs_sub (p.x * p.y / 2) (TauCeti.HeisenbergGroup.balancedZ p)
      rw [show p.x * p.y / 2 - TauCeti.HeisenbergGroup.balancedZ p = p.x * p.y - p.z by
        rw [TauCeti.HeisenbergGroup.balancedZ_def]; ring] at htri
      linarith [sq_nonneg (TauCeti.HeisenbergGroup.koranyiNorm p)]
    have hsz : √|p.z| ≤ TauCeti.HeisenbergGroup.koranyiNorm p :=
      Real.sqrt_le_iff.mpr ⟨hK_nn, hz_le⟩
    have hsz' : √|p.x * p.y - p.z| ≤ TauCeti.HeisenbergGroup.koranyiNorm p :=
      Real.sqrt_le_iff.mpr ⟨hK_nn, hz'_le⟩
    linarith

end HeisenbergWitness

end HomogeneousGroup

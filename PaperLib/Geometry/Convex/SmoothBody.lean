module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Strict
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.BanachLocalTheory.Auerbach
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Central Symmetrization, Auerbach Bases, Smoothness, and Strict Convexity of Convex Bodies

This module develops central symmetrization (difference bodies), Minkowski-gauge Birkhoff
orthogonality, Auerbach bases for origin-symmetric convex bodies, and the geometry of smooth and
strictly convex bodies over `Mathlib`, `TauCeti`, and `PaperLib`:

- **Origin symmetry and central symmetral**: `ConvexBody.IsOriginSymmetric` and the difference-body
  halving `ConvexBody.centralSymmetral` representing $K_{\mathrm{o}} = \frac{1}{2}(K - K)$,
  together with translation invariance, continuous linear equivariance, interior preservation,
  Minkowski's packing and touching equivalences for translates
  (`ConvexBody.disjoint_interior_translate_iff_centralSymmetral`,
  `ConvexBody.touching_translate_iff_centralSymmetral`,
  `ConvexBody.touching_iff_mem_frontier_smul_two`), and support/separating-hyperplane equivalences
  (`ConvexBody.supportFun_centralSymmetral`,
  `ConvexBody.separating_hyperplane_translate_iff_centralSymmetral`).
- **Minkowski gauge Birkhoff orthogonality and Auerbach bases**:
  `ConvexBody.IsBirkhoffOrthogonal` with respect to `gauge (K : Set E)` and the existence of an
  Auerbach basis (`ConvexBody.exists_auerbach_basis`) for every origin-symmetric convex body with
  $0 \in \mathrm{int}(K)$ in a finite-dimensional real normed space, bridged directly to
  `TauCeti.exists_isAuerbach_basis` via the gauge norm structure.
- **Outer unit normals, smoothness, and strict convexity**: `ConvexBody.IsOuterNormal`,
  `ConvexBody.exists_isOuterNormal`, `ConvexBody.IsSmooth`, the Gauss map `ConvexBody.outerNormal`,
  continuity of the Gauss map on the boundary (`ConvexBody.continuousOn_outerNormal`), preservation
  of smoothness and strict convexity under linear equivalences and central symmetrization
  (`ConvexBody.isSmooth_map_continuousLinearEquiv`, `ConvexBody.isSmooth_map_linearEquiv`,
  `ConvexBody.isSmooth_centralSymmetral`, `ConvexBody.strictConvex_centralSymmetral`), strict
  convexity boundary characterizations (`ConvexBody.eq_of_isOuterNormal_of_strictConvex`,
  `ConvexBody.strictConvex_iff_no_segment_frontier`), and the smooth Birkhoff orthogonality
  characterization (`ConvexBody.isBirkhoffOrthogonal_iff_inner_outerNormal_eq_zero`).
- **Nontrivial Euclidean witnesses**: positive witnesses on closed balls
  `ConvexBody.closedBall (0 : E) hr` (origin-symmetric, smooth, strictly convex, with
  `outerNormal = id` on the unit sphere) and negative witnesses on the unit square
  `ConvexBody.unitSquareEuclideanFinTwo` in `EuclideanSpace ℝ (Fin 2)` (origin-symmetric, neither
  smooth nor strictly convex).

## Main declarations

- `ConvexBody.IsOriginSymmetric`, `ConvexBody.centralSymmetral`: origin-symmetry predicate and
  central symmetral $K_{\mathrm{o}} = \frac{1}{2}(K - K)$.
- `ConvexBody.disjoint_interior_translate_iff_centralSymmetral`,
  `ConvexBody.touching_translate_iff_centralSymmetral`,
  `ConvexBody.touching_iff_mem_frontier_smul_two`,
  `ConvexBody.separating_hyperplane_translate_iff_centralSymmetral`: Minkowski packing, touching,
  and hyperplane-separation equivalences under central symmetrization.
- `ConvexBody.IsBirkhoffOrthogonal`, `ConvexBody.exists_auerbach_basis`: Minkowski-gauge Birkhoff
  orthogonality and Auerbach bases for origin-symmetric full-dimensional convex bodies.
- `ConvexBody.IsOuterNormal`, `ConvexBody.exists_isOuterNormal`, `ConvexBody.IsSmooth`,
  `ConvexBody.outerNormal`, `ConvexBody.continuousOn_outerNormal`: supporting outer normals,
  smoothness, and continuity of the Gauss map.
- `ConvexBody.isSmooth_map_continuousLinearEquiv`, `ConvexBody.isSmooth_map_linearEquiv`,
  `ConvexBody.isSmooth_centralSymmetral`, `ConvexBody.strictConvex_centralSymmetral`:
  invariance of smoothness and strict convexity under linear equivalences and symmetrization.
- `ConvexBody.eq_of_isOuterNormal_of_strictConvex`,
  `ConvexBody.strictConvex_iff_no_segment_frontier`,
  `ConvexBody.isBirkhoffOrthogonal_iff_inner_outerNormal_eq_zero`: strict-convexity boundary
  criteria and smooth Birkhoff orthogonality characterization.
- `ConvexBody.isSmooth_closedBall_zero`, `ConvexBody.outerNormal_closedBall_zero`,
  `ConvexBody.unitSquareEuclideanFinTwo`, `ConvexBody.not_isSmooth_unitSquareEuclideanFinTwo`,
  `ConvexBody.not_strictConvex_unitSquareEuclideanFinTwo`: positive and negative witnesses.
-/

public section

open Filter Set
open scoped Pointwise RealInnerProductSpace Topology

namespace ConvexBody

/-! ### Origin symmetry and central symmetral -/

section OriginSymmetric

variable {V W : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]

/-- A convex body $K$ in a real topological vector space $V$ is *origin-symmetric* (centrally
symmetric about $0$) if $x \in K$ implies $-x \in K$. -/
def IsOriginSymmetric (K : ConvexBody V) : Prop :=
  ∀ x : V, x ∈ (K : Set V) → -x ∈ (K : Set V)

/-- Definitional unfolding of `ConvexBody.IsOriginSymmetric`. -/
theorem isOriginSymmetric_def (K : ConvexBody V) :
    K.IsOriginSymmetric ↔ ∀ x : V, x ∈ (K : Set V) → -x ∈ (K : Set V) :=
  Iff.rfl

@[simp, grind =]
theorem isOriginSymmetric_iff {K : ConvexBody V} :
    K.IsOriginSymmetric ↔ ∀ x : V, x ∈ K → -x ∈ K :=
  Iff.rfl

/-- Origin symmetry implies membership is preserved by negation. -/
theorem IsOriginSymmetric.neg_mem {K : ConvexBody V} (hK : K.IsOriginSymmetric) {x : V}
    (hx : x ∈ K) : -x ∈ K :=
  hK x hx

/-- For an origin-symmetric convex body, $-x \in K$ if and only if $x \in K$. -/
theorem IsOriginSymmetric.neg_mem_iff {K : ConvexBody V} (hK : K.IsOriginSymmetric) {x : V} :
    -x ∈ K ↔ x ∈ K :=
  ⟨fun hx ↦ neg_neg x ▸ hK (-x) hx, hK x⟩

/-- Every origin-symmetric convex body contains the origin $0$. -/
theorem IsOriginSymmetric.zero_mem {K : ConvexBody V} (hK : K.IsOriginSymmetric) :
    (0 : V) ∈ K :=
  K.zero_mem_of_symmetric hK

/-- The carrier set of an origin-symmetric convex body satisfies $-K = K$. -/
theorem IsOriginSymmetric.neg_coe {K : ConvexBody V} (hK : K.IsOriginSymmetric) :
    -(K : Set V) = (K : Set V) := by
  ext x
  exact hK.neg_mem_iff

/-- Every origin-symmetric convex body is balanced over $\mathbb{R}$. -/
theorem IsOriginSymmetric.balanced {K : ConvexBody V} (hK : K.IsOriginSymmetric) :
    Balanced ℝ (K : Set V) := by
  intro a ha
  rw [Real.norm_eq_abs, abs_le] at ha
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hcomb : a • x = ((1 + a) / 2) • x + ((1 - a) / 2) • (-x) := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
    congr 1
    ring
  rw [hcomb]
  exact K.convex hx (hK.neg_mem hx) (by linarith) (by linarith) (by ring)

/-- Continuous linear images preserve origin symmetry of convex bodies. -/
theorem IsOriginSymmetric.map {K : ConvexBody V} (hK : K.IsOriginSymmetric) (T : V →L[ℝ] W) :
    (K.map T).IsOriginSymmetric := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact mem_map.mpr ⟨-x, hK.neg_mem hx, map_neg T x⟩

end OriginSymmetric

section CentralSymmetral

variable {V W : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [ContinuousAdd V] [ContinuousSMul ℝ V]
  [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
  [ContinuousAdd W] [ContinuousSMul ℝ W]

/-- The *central symmetral* (halved difference body) $K_{\mathrm{o}} = \frac{1}{2}(K - K)$ of a
convex body $K$ in a real topological vector space $V$. -/
noncomputable def centralSymmetral (K : ConvexBody V) : ConvexBody V :=
  (1 / 2 : ℝ) • (K + (-1 : ℝ) • K)

/-- Definitional unfolding of `ConvexBody.centralSymmetral`. -/
theorem centralSymmetral_def (K : ConvexBody V) :
    K.centralSymmetral = (1 / 2 : ℝ) • (K + (-1 : ℝ) • K) :=
  (rfl)

/-- The underlying set of `K.centralSymmetral` is `(1 / 2 : ℝ) • ((K : Set V) - (K : Set V))`. -/
theorem coe_centralSymmetral (K : ConvexBody V) :
    (K.centralSymmetral : Set V) = (1 / 2 : ℝ) • ((K : Set V) - (K : Set V)) := by
  rw [centralSymmetral_def, coe_smul, coe_add, coe_smul, sub_eq_add_neg]
  congr 2
  ext x
  simp only [mem_smul_set, neg_one_smul, Set.mem_neg]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, neg_neg], fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩

@[simp, grind =]
theorem mem_centralSymmetral_iff {K : ConvexBody V} {z : V} :
    z ∈ K.centralSymmetral ↔ ∃ x ∈ K, ∃ y ∈ K, (1 / 2 : ℝ) • (x - y) = z := by
  change z ∈ (K.centralSymmetral : Set V) ↔ _
  rw [coe_centralSymmetral, mem_smul_set]
  constructor
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x - y, sub_mem_sub hx hy, rfl⟩

/-- The central symmetral of any convex body is origin-symmetric. -/
theorem centralSymmetral_isOriginSymmetric (K : ConvexBody V) :
    K.centralSymmetral.IsOriginSymmetric := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_centralSymmetral_iff.mp hz
  exact mem_centralSymmetral_iff.mpr ⟨y, hy, x, hx, by rw [← neg_sub, smul_neg]⟩

/-- Membership in `K.centralSymmetral` is invariant under negation. -/
theorem centralSymmetral_symmetric (K : ConvexBody V) :
    ∀ x ∈ K.centralSymmetral, -x ∈ K.centralSymmetral :=
  K.centralSymmetral_isOriginSymmetric

/-- The origin $0$ lies in `K.centralSymmetral`. -/
theorem zero_mem_centralSymmetral (K : ConvexBody V) : (0 : V) ∈ K.centralSymmetral :=
  K.centralSymmetral_isOriginSymmetric.zero_mem

/-- An origin-symmetric convex body coincides with its own central symmetral. -/
theorem centralSymmetral_eq_self_of_symmetric {K : ConvexBody V} (hK : K.IsOriginSymmetric) :
    K.centralSymmetral = K := by
  ext z
  change z ∈ K.centralSymmetral ↔ z ∈ K
  rw [mem_centralSymmetral_iff]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    rw [sub_eq_add_neg, smul_add]
    exact K.convex hx (hK.neg_mem hy) (by norm_num) (by norm_num) (by norm_num)
  · intro hz
    refine ⟨z, hz, -z, hK.neg_mem hz, ?_⟩
    rw [sub_neg_eq_add, ← two_smul ℝ z, smul_smul]
    norm_num

/-- Central symmetrization is invariant under translation $K \mapsto \{a\} + K$. -/
theorem centralSymmetral_translate (a : V) (K : ConvexBody V) :
    (singleton a + K).centralSymmetral = K.centralSymmetral := by
  ext z
  change z ∈ (singleton a + K).centralSymmetral ↔ z ∈ K.centralSymmetral
  rw [mem_centralSymmetral_iff, mem_centralSymmetral_iff]
  constructor
  · rintro ⟨x, ⟨u, hu, x', hx', rfl⟩, y, ⟨v, hv, y', hy', rfl⟩, rfl⟩
    have hu' : u = a := hu
    have hv' : v = a := hv
    rw [hu', hv']
    exact ⟨x', hx', y', hy', congrArg ((1 / 2 : ℝ) • ·) (add_sub_add_left_eq_sub x' y' a).symm⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨a + x, ⟨a, rfl, x, hx, rfl⟩, a + y, ⟨a, rfl, y, hy, rfl⟩,
      congrArg ((1 / 2 : ℝ) • ·) (add_sub_add_left_eq_sub x y a)⟩

/-- Central symmetrization commutes with continuous linear images. -/
theorem centralSymmetral_map_linear (T : V →L[ℝ] W) (K : ConvexBody V) :
    (K.map T).centralSymmetral = K.centralSymmetral.map T := by
  ext z
  change z ∈ (K.map T).centralSymmetral ↔ z ∈ K.centralSymmetral.map T
  rw [mem_centralSymmetral_iff, mem_map]
  constructor
  · rintro ⟨_, hx', _, hy', rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hx'
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hy'
    exact ⟨(1 / 2 : ℝ) • (x - y), mem_centralSymmetral_iff.mpr ⟨x, hx, y, hy, rfl⟩,
      by rw [map_smul, map_sub]⟩
  · rintro ⟨_, hz', rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_centralSymmetral_iff.mp hz'
    exact ⟨T x, mem_map.mpr ⟨x, hx, rfl⟩, T y, mem_map.mpr ⟨y, hy, rfl⟩,
      by rw [map_smul, map_sub]⟩

/-- Support function of the central symmetral:
$h_{K_{\mathrm{o}}}(f) = \frac{1}{2}(h_K(f) + h_K(-f)) = \frac{1}{2} w_K(f)$. -/
theorem supportFun_centralSymmetral (K : ConvexBody V) (f : StrongDual ℝ V) :
    K.centralSymmetral.supportFun f = (1 / 2 : ℝ) * (K.supportFun f + K.supportFun (-f)) := by
  rw [centralSymmetral_def, supportFun_smul_eq_mul_of_nonneg (by norm_num), supportFun_add,
    supportFun_smul, neg_one_smul]

/-- A continuous linear functional $f$ separates the translates $a + K$ and $b + K$ if and only if
$h_{K_{\mathrm{o}}}(f) \le f(\frac{1}{2}(b - a))$. -/
theorem separating_hyperplane_translate_iff_supportFun_centralSymmetral (K : ConvexBody V)
    (a b : V) (f : StrongDual ℝ V) :
    (∃ c : ℝ, (∀ x ∈ a +ᵥ (K : Set V), f x ≤ c) ∧ (∀ y ∈ b +ᵥ (K : Set V), c ≤ f y)) ↔
      K.centralSymmetral.supportFun f ≤ f ((1 / 2 : ℝ) • (b - a)) := by
  have hleft (c : ℝ) : (∀ x ∈ a +ᵥ (K : Set V), f x ≤ c) ↔ f a + K.supportFun f ≤ c := by
    rw [← le_sub_iff_add_le', K.supportFun_le_iff]
    constructor
    · intro h x hx
      have h' := h (a + x) (vadd_mem_vadd_set hx)
      rw [map_add] at h'
      linarith
    · rintro h _ ⟨x, hx, rfl⟩
      change f (a + x) ≤ c
      rw [map_add]
      linarith [h x hx]
  have hright (c : ℝ) : (∀ y ∈ b +ᵥ (K : Set V), c ≤ f y) ↔ c ≤ f b - K.supportFun (-f) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', K.supportFun_le_iff]
    constructor
    · intro h y hy
      have h' := h (b + y) (vadd_mem_vadd_set hy)
      rw [map_add] at h'
      simp only [neg_apply]
      linarith
    · rintro h _ ⟨y, hy, rfl⟩
      change c ≤ f (b + y)
      rw [map_add]
      have h' := h y hy
      simp only [neg_apply] at h'
      linarith
  simp_rw [hleft, hright]
  rw [supportFun_centralSymmetral, map_smul, map_sub, smul_eq_mul]
  constructor
  · rintro ⟨c, hc₁, hc₂⟩
    linarith
  · intro h
    exact ⟨f a + K.supportFun f, le_rfl, by linarith⟩

/-- A hyperplane with normal functional $f$ separates $a + K$ and $b + K$ if and only if a parallel
hyperplane separates $a + K_{\mathrm{o}}$ and $b + K_{\mathrm{o}}$. -/
theorem separating_hyperplane_translate_iff_centralSymmetral (K : ConvexBody V)
    (a b : V) (f : StrongDual ℝ V) :
    (∃ c : ℝ, (∀ x ∈ a +ᵥ (K : Set V), f x ≤ c) ∧ (∀ y ∈ b +ᵥ (K : Set V), c ≤ f y)) ↔
      ∃ c : ℝ, (∀ x ∈ a +ᵥ (K.centralSymmetral : Set V), f x ≤ c) ∧
        (∀ y ∈ b +ᵥ (K.centralSymmetral : Set V), c ≤ f y) := by
  rw [K.separating_hyperplane_translate_iff_supportFun_centralSymmetral,
    K.centralSymmetral.separating_hyperplane_translate_iff_supportFun_centralSymmetral,
    centralSymmetral_eq_self_of_symmetric K.centralSymmetral_isOriginSymmetric]

end CentralSymmetral

section CentralSymmetralTopology

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

private lemma interior_sub_self_eq (K : ConvexBody V) (hK : (interior (K : Set V)).Nonempty) :
    interior ((K : Set V) - (K : Set V)) = interior (K : Set V) - interior (K : Set V) := by
  refine Subset.antisymm ?_
    (interior_maximal (sub_subset_sub interior_subset interior_subset) isOpen_interior.sub_left)
  intro z hz
  have hcont : Continuous fun t : ℝ ↦ t • z := continuous_id.smul continuous_const
  have hnhds : (fun t : ℝ ↦ t • z) ⁻¹' interior ((K : Set V) - (K : Set V)) ∈ 𝓝 (1 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hz))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
  let t : ℝ := 1 + δ / 2
  have ht1 : 1 < t := by dsimp only [t]; linarith
  have ht_pos : 0 < t := one_pos.trans ht1
  have ht_mem : t • z ∈ interior ((K : Set V) - (K : Set V)) := by
    refine hδ_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, show t - 1 = δ / 2 by dsimp only [t]; ring,
      abs_of_pos (by positivity)]
    linarith
  obtain ⟨x, hx, y, hy, hxy⟩ := interior_subset ht_mem
  obtain ⟨c, hc⟩ := hK
  have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hrem_pos : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht1)
  have hx' : (1 - t⁻¹) • c + t⁻¹ • x ∈ interior (K : Set V) :=
    K.convex.combo_interior_self_mem_interior hc hx hrem_pos htinv_pos.le (sub_add_cancel 1 t⁻¹)
  have hy' : (1 - t⁻¹) • c + t⁻¹ • y ∈ interior (K : Set V) :=
    K.convex.combo_interior_self_mem_interior hc hy hrem_pos htinv_pos.le (sub_add_cancel 1 t⁻¹)
  refine ⟨(1 - t⁻¹) • c + t⁻¹ • x, hx', (1 - t⁻¹) • c + t⁻¹ • y, hy', ?_⟩
  change ((1 - t⁻¹) • c + t⁻¹ • x) - ((1 - t⁻¹) • c + t⁻¹ • y) = z
  change x - y = t • z at hxy
  rw [add_sub_add_left_eq_sub, ← smul_sub, hxy, inv_smul_smul₀ ht_pos.ne']

private lemma interior_centralSymmetral_eq (K : ConvexBody V)
    (hK : (interior (K : Set V)).Nonempty) :
    interior (K.centralSymmetral : Set V) =
      (1 / 2 : ℝ) • (interior (K : Set V) - interior (K : Set V)) := by
  rw [coe_centralSymmetral, interior_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0),
    interior_sub_self_eq K hK]

/-- If $K$ has nonempty interior, then $0$ lies in the interior of `K.centralSymmetral`. -/
theorem zero_mem_interior_centralSymmetral {K : ConvexBody V}
    (hK : (interior (K : Set V)).Nonempty) :
    (0 : V) ∈ interior (K.centralSymmetral : Set V) := by
  rw [interior_centralSymmetral_eq K hK]
  obtain ⟨c, hc⟩ := hK
  exact ⟨0, ⟨c, hc, c, hc, sub_self c⟩, smul_zero _⟩

/-- Every origin-symmetric convex body with nonempty interior contains $0$ in its interior. -/
theorem IsOriginSymmetric.zero_mem_interior {K : ConvexBody V} (hSym : K.IsOriginSymmetric)
    (hInt : (interior (K : Set V)).Nonempty) : (0 : V) ∈ interior (K : Set V) := by
  rw [← centralSymmetral_eq_self_of_symmetric hSym]
  exact zero_mem_interior_centralSymmetral hInt

/-- **Minkowski interior-disjointness criterion**: for a convex body $K$ with nonempty interior,
the interiors of $a + K$ and $b + K$ are disjoint if and only if
$\frac{1}{2}(a - b) \notin \mathrm{int}(K_{\mathrm{o}})$. -/
theorem disjoint_interior_translate_iff_notMem_interior_centralSymmetral (K : ConvexBody V)
    (hK : (interior (K : Set V)).Nonempty) (a b : V) :
    Disjoint (interior (a +ᵥ (K : Set V))) (interior (b +ᵥ (K : Set V))) ↔
      (1 / 2 : ℝ) • (a - b) ∉ interior (K.centralSymmetral : Set V) := by
  rw [interior_vadd, interior_vadd, interior_centralSymmetral_eq K hK,
    Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  refine not_congr ?_
  rw [mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), inv_smul_smul₀ (by norm_num)]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    refine ⟨y, hy, x, hx, ?_⟩
    change b + y = a + x at hxy
    change y - x = a - b
    rw [sub_eq_sub_iff_add_eq_add, add_comm y b, hxy]
  · rintro ⟨y, hy, x, hx, hyx⟩
    refine ⟨a + x, ⟨x, hx, rfl⟩, ⟨y, hy, ?_⟩⟩
    change b + y = a + x
    change y - x = a - b at hyx
    rw [sub_eq_sub_iff_add_eq_add, add_comm y b] at hyx
    exact hyx

/-- **Minkowski packing equivalence**: for a convex body $K$ with nonempty interior, the translates
$a + K$ and $b + K$ have disjoint interiors if and only if $a + K_{\mathrm{o}}$ and
$b + K_{\mathrm{o}}$ have disjoint interiors. -/
theorem disjoint_interior_translate_iff_centralSymmetral (K : ConvexBody V)
    (hK : (interior (K : Set V)).Nonempty) (a b : V) :
    Disjoint (interior (a +ᵥ (K : Set V))) (interior (b +ᵥ (K : Set V))) ↔
      Disjoint (interior (a +ᵥ (K.centralSymmetral : Set V)))
        (interior (b +ᵥ (K.centralSymmetral : Set V))) := by
  have hInt : (interior (K.centralSymmetral : Set V)).Nonempty :=
    ⟨0, zero_mem_interior_centralSymmetral hK⟩
  rw [K.disjoint_interior_translate_iff_notMem_interior_centralSymmetral hK,
    K.centralSymmetral.disjoint_interior_translate_iff_notMem_interior_centralSymmetral hInt,
    centralSymmetral_eq_self_of_symmetric K.centralSymmetral_isOriginSymmetric]

/-- **Minkowski touching equivalence**: in a Hausdorff real topological vector space, two translates
$a + K$ and $b + K$ of a convex body $K$ with nonempty interior touch (intersect with disjoint
interiors) if and only if $\frac{1}{2}(a - b) \in \partial K_{\mathrm{o}}$. -/
theorem touching_translate_iff_centralSymmetral [T2Space V] (K : ConvexBody V)
    (hK : (interior (K : Set V)).Nonempty) (a b : V) :
    ((a +ᵥ (K : Set V)) ∩ (b +ᵥ (K : Set V))).Nonempty ∧
        Disjoint (interior (a +ᵥ (K : Set V))) (interior (b +ᵥ (K : Set V))) ↔
      (1 / 2 : ℝ) • (a - b) ∈ frontier (K.centralSymmetral : Set V) := by
  rw [K.disjoint_interior_translate_iff_notMem_interior_centralSymmetral hK,
    frontier, K.centralSymmetral.isClosed.closure_eq, Set.mem_sdiff]
  refine and_congr_left fun _ ↦ ?_
  change _ ↔ (1 / 2 : ℝ) • (a - b) ∈ K.centralSymmetral
  rw [mem_centralSymmetral_iff]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    refine ⟨y, hy, x, hx, ?_⟩
    congr 1
    change b + y = a + x at hxy
    rw [sub_eq_sub_iff_add_eq_add, add_comm y b, hxy]
  · rintro ⟨y, hy, x, hx, heq⟩
    have hyx : y - x = a - b := smul_right_injective V (by norm_num : (1 / 2 : ℝ) ≠ 0) heq
    refine ⟨a + x, ⟨x, hx, rfl⟩, ⟨y, hy, ?_⟩⟩
    change b + y = a + x
    rw [sub_eq_sub_iff_add_eq_add, add_comm y b] at hyx
    exact hyx

/-- Two translates $a + K$ and $b + K$ of a convex body $K$ with nonempty interior touch if and only
if $a - b \in \partial (2 K_{\mathrm{o}})$. -/
theorem touching_iff_mem_frontier_smul_two [T2Space V] (K : ConvexBody V)
    (hK : (interior (K : Set V)).Nonempty) (a b : V) :
    ((a +ᵥ (K : Set V)) ∩ (b +ᵥ (K : Set V))).Nonempty ∧
        Disjoint (interior (a +ᵥ (K : Set V))) (interior (b +ᵥ (K : Set V))) ↔
      a - b ∈ frontier ((2 : ℝ) • (K.centralSymmetral : Set V)) := by
  have hfr : frontier ((2 : ℝ) • (K.centralSymmetral : Set V)) =
      (2 : ℝ) • frontier (K.centralSymmetral : Set V) :=
    ((Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).image_frontier
      (K.centralSymmetral : Set V)).symm
  rw [K.touching_translate_iff_centralSymmetral hK, hfr,
    mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (2 : ℝ) ≠ 0), one_div]

end CentralSymmetralTopology

/-! ### Minkowski-gauge Birkhoff orthogonality and Auerbach bases -/

section GaugeAuerbach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A vector $x$ is *Birkhoff orthogonal* to $y$ with respect to the Minkowski gauge of a convex
body $K$ if $\gamma_K(x) \le \gamma_K(x + t y)$ for all $t \in \mathbb{R}$. -/
def IsBirkhoffOrthogonal (K : ConvexBody E) (x y : E) : Prop :=
  ∀ t : ℝ, gauge (K : Set E) x ≤ gauge (K : Set E) (x + t • y)

/-- Definitional unfolding of `ConvexBody.IsBirkhoffOrthogonal`. -/
theorem isBirkhoffOrthogonal_def (K : ConvexBody E) (x y : E) :
    K.IsBirkhoffOrthogonal x y ↔ ∀ t : ℝ, gauge (K : Set E) x ≤ gauge (K : Set E) (x + t • y) :=
  Iff.rfl

@[simp, grind =]
theorem isBirkhoffOrthogonal_iff {K : ConvexBody E} {x y : E} :
    K.IsBirkhoffOrthogonal x y ↔ ∀ t : ℝ, gauge (K : Set E) x ≤ gauge (K : Set E) (x + t • y) :=
  Iff.rfl

/-- Zero is Birkhoff orthogonal to every vector with respect to any convex body. -/
@[grind .]
theorem isBirkhoffOrthogonal_zero_left (K : ConvexBody E) (y : E) :
    K.IsBirkhoffOrthogonal 0 y :=
  fun _ ↦ by simpa using gauge_nonneg _

/-- Every vector is Birkhoff orthogonal to zero with respect to any convex body. -/
@[grind .]
theorem isBirkhoffOrthogonal_zero_right (K : ConvexBody E) (x : E) :
    K.IsBirkhoffOrthogonal x 0 :=
  fun _ ↦ by simp

/-- Birkhoff orthogonality is preserved by arbitrary scalar multiplication on the right. -/
theorem IsBirkhoffOrthogonal.smul_right {K : ConvexBody E} {x y : E}
    (h : K.IsBirkhoffOrthogonal x y) (c : ℝ) : K.IsBirkhoffOrthogonal x (c • y) :=
  fun t ↦ by simpa only [smul_smul] using h (t * c)

/-- Birkhoff orthogonality is preserved by positive scalar multiplication on the left. -/
theorem IsBirkhoffOrthogonal.smul_left_of_pos {K : ConvexBody E} {x y : E}
    (h : K.IsBirkhoffOrthogonal x y) {c : ℝ} (hc : 0 < c) :
    K.IsBirkhoffOrthogonal (c • x) y := by
  intro t
  have h1 := mul_le_mul_of_nonneg_left (h (c⁻¹ * t)) hc.le
  rw [← smul_eq_mul, ← smul_eq_mul, ← gauge_smul_of_nonneg hc.le, ← gauge_smul_of_nonneg hc.le,
    smul_add, smul_smul, mul_inv_cancel_left₀ hc.ne'] at h1
  exact h1

/-- Private type synonym carrying the Minkowski gauge norm of `K`. -/
private def GaugeSpace (_ : ConvexBody E) : Type _ := E

private instance {K : ConvexBody E} : AddCommGroup (GaugeSpace K) :=
  inferInstanceAs (AddCommGroup E)

private instance {K : ConvexBody E} : Module ℝ (GaugeSpace K) :=
  inferInstanceAs (Module ℝ E)

private noncomputable instance {K : ConvexBody E} : Norm (GaugeSpace K) :=
  ⟨fun a : E ↦ gauge (K : Set E) a⟩

private lemma gaugeNormCore {K : ConvexBody E} (hSym : K.IsOriginSymmetric)
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    NormedSpace.Core ℝ (GaugeSpace K) := by
  have habs : Absorbent ℝ (K : Set E) := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  have hbdd : Bornology.IsVonNBounded ℝ (K : Set E) :=
    (NormedSpace.isVonNBounded_iff ℝ).2 K.isBounded
  exact
    { norm_nonneg := fun a : E ↦ gauge_nonneg a
      norm_smul := fun r (a : E) ↦ gauge_smul hSym.balanced r a
      norm_triangle := fun (a b : E) ↦ gauge_add_le K.convex habs a b
      norm_eq_zero_iff := fun a : E ↦ gauge_eq_zero habs hbdd }

/-- **Existence of an Auerbach basis for an origin-symmetric convex body**: every origin-symmetric
convex body $K$ with $0 \in \mathrm{int}(K)$ in a finite-dimensional real normed space $E$ of
dimension $d = \dim_{\mathbb{R}} E$ admits a basis $b_1, \dots, b_d$ and dual functionals
$f_1, \dots, f_d \in E^*$ such that $\gamma_K(b_i) = 1$, $|f_i(x)| \le 1$ for all $x \in K$,
$f_i(b_j) = \delta_{ij}$, and $b_i$ is Birkhoff orthogonal to $b_j$ for $i \neq j$. -/
theorem exists_auerbach_basis [FiniteDimensional ℝ E] (K : ConvexBody E)
    (hSym : K.IsOriginSymmetric) (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
      (f : Fin (Module.finrank ℝ E) → StrongDual ℝ E),
      (∀ i, gauge (K : Set E) (b i) = 1) ∧
      (∀ i, ∀ x ∈ K, |f i x| ≤ 1) ∧
      (∀ i j, f i (b j) = if i = j then 1 else 0) ∧
      (∀ i j, i ≠ j → K.IsBirkhoffOrthogonal (b i) (b j)) := by
  let hcore : NormedSpace.Core ℝ (GaugeSpace K) := gaugeNormCore hSym h0
  let _ : NormedAddCommGroup (GaugeSpace K) := NormedAddCommGroup.ofCore hcore
  let _ : NormedSpace ℝ (GaugeSpace K) := NormedSpace.ofCore hcore
  let eEquiv : GaugeSpace K ≃ₗ[ℝ] E := LinearEquiv.refl ℝ E
  have _ : FiniteDimensional ℝ (GaugeSpace K) := eEquiv.symm.finiteDimensional
  have hfin : Module.finrank ℝ (GaugeSpace K) = Module.finrank ℝ E := eEquiv.finrank_eq
  obtain ⟨bG, hbG⟩ := TauCeti.exists_isAuerbach_basis (𝕜 := ℝ) (E := GaugeSpace K)
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    (bG.map eEquiv).reindex (finCongr hfin)
  let f : Fin (Module.finrank ℝ E) → StrongDual ℝ E :=
    fun i ↦ (b.coord i).toContinuousLinearMap
  have hb_eq : ∀ i, b i = bG ((finCongr hfin).symm i) := fun i ↦ by
    dsimp only [b]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
    rfl
  have hf_eq : ∀ i (x : E), f i x = bG.repr (x : GaugeSpace K) ((finCongr hfin).symm i) :=
    fun i x ↦ by
      change (b.repr x) i = _
      dsimp only [b]
      rw [Module.Basis.repr_reindex_apply, Module.Basis.map_repr]
      rfl
  have hf_le_gauge : ∀ i (x : E), |f i x| ≤ gauge (K : Set E) x := by
    intro i x
    rw [hf_eq i x, ← Real.norm_eq_abs]
    exact hbG.norm_repr_le (x : GaugeSpace K) ((finCongr hfin).symm i)
  refine ⟨b, f, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hb_eq i]
    exact hbG.norm_apply ((finCongr hfin).symm i)
  · intro i x hx
    exact (hf_le_gauge i x).trans (gauge_le_one_of_mem hx)
  · intro i j
    change b.coord i (b j) = if i = j then 1 else 0
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  · intro i j hij t
    have hgi : gauge (K : Set E) (b i) = 1 := by
      rw [hb_eq i]
      exact hbG.norm_apply ((finCongr hfin).symm i)
    have hval : f i (b i + t • b j) = 1 := by
      change b.coord i (b i + t • b j) = 1
      rw [map_add, map_smul, smul_eq_mul]
      simp [Module.Basis.coord_apply, Module.Basis.repr_self, hij.symm]
    rw [hgi]
    calc (1 : ℝ) = |f i (b i + t • b j)| := by rw [hval, abs_one]
      _ ≤ gauge (K : Set E) (b i + t • b j) := hf_le_gauge i (b i + t • b j)

end GaugeAuerbach

/-! ### Outer unit normals, smoothness, and strict convexity -/

section OuterNormalAndSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit vector $u \in E$ is an *outer unit normal* to a convex body $K$ at a boundary point
$x \in \partial K$ if $\|u\| = 1$ and $\langle u, y \rangle \le \langle u, x \rangle$ for all
$y \in K$. -/
def IsOuterNormal (K : ConvexBody E) (x u : E) : Prop :=
  x ∈ frontier (K : Set E) ∧ ‖u‖ = 1 ∧ ∀ y ∈ (K : Set E), ⟪u, y⟫ ≤ ⟪u, x⟫

/-- Definitional unfolding of `ConvexBody.IsOuterNormal`. -/
theorem isOuterNormal_def (K : ConvexBody E) (x u : E) :
    K.IsOuterNormal x u ↔
      x ∈ frontier (K : Set E) ∧ ‖u‖ = 1 ∧ ∀ y ∈ (K : Set E), ⟪u, y⟫ ≤ ⟪u, x⟫ :=
  Iff.rfl

@[simp, grind =]
theorem isOuterNormal_iff {K : ConvexBody E} {x u : E} :
    K.IsOuterNormal x u ↔
      x ∈ frontier (K : Set E) ∧ ‖u‖ = 1 ∧ ∀ y ∈ (K : Set E), ⟪u, y⟫ ≤ ⟪u, x⟫ :=
  Iff.rfl

/-- An outer unit normal is attached to a boundary point of $K$. -/
theorem IsOuterNormal.mem_frontier {K : ConvexBody E} {x u : E} (h : K.IsOuterNormal x u) :
    x ∈ frontier (K : Set E) :=
  h.1

/-- The base point of an outer unit normal lies in $K$. -/
theorem IsOuterNormal.mem {K : ConvexBody E} {x u : E} (h : K.IsOuterNormal x u) : x ∈ K :=
  show x ∈ (K : Set E) from K.isClosed.closure_eq ▸ frontier_subset_closure h.1

/-- Every outer unit normal has norm $1$. -/
theorem IsOuterNormal.norm_eq_one {K : ConvexBody E} {x u : E} (h : K.IsOuterNormal x u) :
    ‖u‖ = 1 :=
  h.2.1

/-- Supporting hyperplane inequality for an outer unit normal. -/
theorem IsOuterNormal.inner_le {K : ConvexBody E} {x u : E} (h : K.IsOuterNormal x u) {y : E}
    (hy : y ∈ K) : ⟪u, y⟫ ≤ ⟪u, x⟫ :=
  h.2.2 y hy

/-- For an origin-symmetric convex body, negating both boundary point and outer unit normal
preserves the outer-normal relation. -/
theorem IsOuterNormal.neg_of_isOriginSymmetric {K : ConvexBody E} {x u : E}
    (h : K.IsOuterNormal x u) (hSym : K.IsOriginSymmetric) : K.IsOuterNormal (-x) (-u) := by
  refine ⟨?_, by rw [norm_neg, h.norm_eq_one], fun y hy ↦ ?_⟩
  · have hfr : frontier (-(K : Set E)) = -frontier (K : Set E) := by
      have himg := (Homeomorph.neg E).image_frontier (K : Set E)
      simpa only [Homeomorph.coe_neg, image_neg_eq_neg] using himg.symm
    rw [← hSym.neg_coe, hfr]
    exact neg_mem_neg.mpr h.1
  · rw [inner_neg_left, inner_neg_left, inner_neg_right, neg_neg]
    have hle := h.inner_le (hSym.neg_mem hy)
    rw [inner_neg_right] at hle
    exact hle

private lemma isOuterNormal_of_strongDual [CompleteSpace E] {K : ConvexBody E}
    {x : E} (hx : x ∈ frontier (K : Set E)) {f : StrongDual ℝ E} (hf_ne : f ≠ 0)
    (hf_le : ∀ y ∈ (K : Set E), f y ≤ f x) :
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    K.IsOuterNormal x (‖v‖⁻¹ • v) := by
  intro v
  have hv_ne : v ≠ 0 := fun hv0 ↦ hf_ne <| by
    simpa [v] using congrArg (InnerProductSpace.toDual ℝ E) hv0
  have hvn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨hx, ?_, fun y hy ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn_pos.le), inv_mul_cancel₀ hvn_pos.ne']
  · rw [real_inner_smul_left, real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvn_pos.le)
    simpa [v] using hf_le y hy

/-- Every boundary point of a convex body with nonempty interior in a complete real inner product
space admits at least one outer unit normal. -/
theorem exists_isOuterNormal [CompleteSpace E] (K : ConvexBody E)
    (hInt : (interior (K : Set E)).Nonempty) {x : E} (hx : x ∈ frontier (K : Set E)) :
    ∃ u : E, K.IsOuterNormal x u := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hx.2
  obtain ⟨c, hc⟩ := hInt
  have hf_ne : f ≠ 0 := fun h0 ↦ by have hlt := hf c hc; simp [h0] at hlt
  have hcl : closure (interior (K : Set E)) = (K : Set E) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior ⟨c, hc⟩, K.isClosed.closure_eq]
  have hf_le : ∀ y ∈ (K : Set E), f y ≤ f x := fun y hy ↦
    le_on_closure (fun z hz ↦ (hf z hz).le) f.continuous.continuousOn continuousOn_const
      (hcl.symm ▸ hy)
  exact ⟨_, isOuterNormal_of_strongDual hx hf_ne hf_le⟩

/-- A convex body $K$ in a real inner product space $E$ is *smooth* if it has nonempty interior and
every boundary point $x \in \partial K$ admits a unique outer unit normal. -/
def IsSmooth (K : ConvexBody E) : Prop :=
  (interior (K : Set E)).Nonempty ∧ ∀ x ∈ frontier (K : Set E), ∃! u : E, K.IsOuterNormal x u

/-- Definitional unfolding of `ConvexBody.IsSmooth`. -/
theorem isSmooth_def (K : ConvexBody E) :
    K.IsSmooth ↔
      (interior (K : Set E)).Nonempty ∧
        ∀ x ∈ frontier (K : Set E), ∃! u : E, K.IsOuterNormal x u :=
  Iff.rfl

@[simp, grind =]
theorem isSmooth_iff {K : ConvexBody E} :
    K.IsSmooth ↔
      (interior (K : Set E)).Nonempty ∧
        ∀ x ∈ frontier (K : Set E), ∃! u : E, K.IsOuterNormal x u :=
  Iff.rfl

/-- A smooth convex body has nonempty interior. -/
theorem IsSmooth.nonempty_interior {K : ConvexBody E} (hK : K.IsSmooth) :
    (interior (K : Set E)).Nonempty :=
  hK.1

/-- Every boundary point of a smooth convex body admits a unique outer unit normal. -/
theorem IsSmooth.existsUnique_isOuterNormal {K : ConvexBody E} (hK : K.IsSmooth)
    {x : E} (hx : x ∈ frontier (K : Set E)) : ∃! u : E, K.IsOuterNormal x u :=
  hK.2 x hx

/-- The *Gauss map* (unique outer unit normal map) of a smooth convex body $K$, returning the unique
outer unit normal at boundary points $x \in \partial K$ and $0$ off $\partial K$. -/
noncomputable def outerNormal (K : ConvexBody E) (hK : K.IsSmooth) (x : E) : E := by
  classical
  exact if hx : x ∈ frontier (K : Set E) then (hK.existsUnique_isOuterNormal hx).choose else 0

/-- Definitional unfolding of `ConvexBody.outerNormal`. -/
theorem outerNormal_def (K : ConvexBody E) (hK : K.IsSmooth) (x : E) :
    K.outerNormal hK x =
      by
        classical
        exact if hx : x ∈ frontier (K : Set E) then
          (hK.existsUnique_isOuterNormal hx).choose
        else 0 :=
  (rfl)

/-- At every boundary point $x \in \partial K$ of a smooth convex body $K$, `K.outerNormal hK x` is
an outer unit normal to $K$ at $x$. -/
theorem isOuterNormal_outerNormal (K : ConvexBody E) (hK : K.IsSmooth) {x : E}
    (hx : x ∈ frontier (K : Set E)) : K.IsOuterNormal x (K.outerNormal hK x) := by
  classical
  simp only [outerNormal_def, hx, ↓reduceDIte]
  exact (hK.existsUnique_isOuterNormal hx).choose_spec.1

/-- At every boundary point $x \in \partial K$ of a smooth convex body $K$, `K.outerNormal hK x` has
unit norm. -/
theorem norm_outerNormal (K : ConvexBody E) (hK : K.IsSmooth) {x : E}
    (hx : x ∈ frontier (K : Set E)) : ‖K.outerNormal hK x‖ = 1 :=
  (K.isOuterNormal_outerNormal hK hx).norm_eq_one

/-- Supporting hyperplane inequality for `K.outerNormal hK x` at any $x \in \partial K$. -/
theorem inner_le_outerNormal (K : ConvexBody E) (hK : K.IsSmooth) {x : E}
    (hx : x ∈ frontier (K : Set E)) {y : E} (hy : y ∈ K) :
    ⟪K.outerNormal hK x, y⟫ ≤ ⟪K.outerNormal hK x, x⟫ :=
  (K.isOuterNormal_outerNormal hK hx).inner_le hy

/-- Off the boundary $\partial K$, `K.outerNormal hK` takes the default value $0$. -/
theorem outerNormal_of_notMem_frontier (K : ConvexBody E) (hK : K.IsSmooth) {x : E}
    (hx : x ∉ frontier (K : Set E)) : K.outerNormal hK x = 0 := by
  classical
  simp only [outerNormal_def, hx, ↓reduceDIte]

/-- Uniqueness of the Gauss map: any outer unit normal to a smooth convex body $K$ at $x$ equals
`K.outerNormal hK x`. -/
theorem eq_outerNormal_of_isOuterNormal (K : ConvexBody E) (hK : K.IsSmooth) {x u : E}
    (hu : K.IsOuterNormal x u) : u = K.outerNormal hK x := by
  classical
  simp only [outerNormal_def, hu.1, ↓reduceDIte]
  exact (hK.existsUnique_isOuterNormal hu.1).choose_spec.2 u hu

/-- For a smooth origin-symmetric convex body $K$, the Gauss map is odd on $\partial K$:
`K.outerNormal hK (-x) = -K.outerNormal hK x`. -/
theorem outerNormal_neg (K : ConvexBody E) (hK : K.IsSmooth) (hSym : K.IsOriginSymmetric)
    {x : E} (hx : x ∈ frontier (K : Set E)) :
    K.outerNormal hK (-x) = -K.outerNormal hK x :=
  (K.eq_outerNormal_of_isOuterNormal hK
    ((K.isOuterNormal_outerNormal hK hx).neg_of_isOriginSymmetric hSym)).symm

/-- **Continuity of the Gauss map**: for a smooth convex body $K$ in a finite-dimensional real inner
product space, the outer unit normal map `K.outerNormal hK` is continuous on $\partial K$. -/
theorem continuousOn_outerNormal [FiniteDimensional ℝ E] (K : ConvexBody E) (hK : K.IsSmooth) :
    ContinuousOn (K.outerNormal hK) (frontier (K : Set E)) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  by_contra hnot
  push Not at hnot
  have hseq : ∀ n : ℕ, ∃ y ∈ frontier (K : Set E),
      dist y x < (1 : ℝ) / (n + 1 : ℕ) ∧ ε ≤ dist (K.outerNormal hK y) (K.outerNormal hK x) :=
    fun n ↦ hnot ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
  choose y hy_fr hy_dist hy_sep using hseq
  have hy_tend : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ (hy_dist n).trans_le ?_⟩
    have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    simpa [Nat.cast_add, Nat.cast_one] using
      (one_div_le_one_div_of_le (by positivity) hle).trans hN.le
  have hu_mem : ∀ n, K.outerNormal hK (y n) ∈ Metric.sphere (0 : E) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right]
    exact K.norm_outerNormal hK (hy_fr n)
  obtain ⟨v, hv_sph, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hu_mem
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_sph
  have hv_le : ∀ w ∈ (K : Set E), ⟪v, w⟫ ≤ ⟪v, x⟫ := by
    intro w hw
    have h1 : Tendsto (fun k ↦ ⟪K.outerNormal hK (y (φ k)), w⟫) atTop (𝓝 ⟪v, w⟫) :=
      hφ_tend.inner tendsto_const_nhds
    have h2 : Tendsto (fun k ↦ ⟪K.outerNormal hK (y (φ k)), y (φ k)⟫) atTop (𝓝 ⟪v, x⟫) :=
      hφ_tend.inner (hy_tend.comp hφ_mono.tendsto_atTop)
    exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k ↦
      K.inner_le_outerNormal hK (hy_fr (φ k)) hw)
  have hv_eq : v = K.outerNormal hK x :=
    K.eq_outerNormal_of_isOuterNormal hK ⟨hx, hv_norm, hv_le⟩
  rw [hv_eq] at hφ_tend
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
  exact (hy_sep (φ k)).not_gt (hk k le_rfl)

/-- **Linear invariance of smoothness**: any continuous linear equivalence between complete real
inner product spaces preserves smoothness of convex bodies. -/
theorem isSmooth_map_continuousLinearEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    {K : ConvexBody E} (hK : K.IsSmooth) (L : E ≃L[ℝ] F) :
    (K.map L.toContinuousLinearMap).IsSmooth := by
  have hLcoe : ((K.map L.toContinuousLinearMap : ConvexBody F) : Set F) =
      L.toHomeomorph '' (K : Set E) := by
    rw [coe_map]
    rfl
  have hInt : (interior ((K.map L.toContinuousLinearMap : ConvexBody F) : Set F)).Nonempty := by
    obtain ⟨c, hc⟩ := hK.1
    refine ⟨L c, ?_⟩
    rw [hLcoe, ← L.toHomeomorph.image_interior]
    exact ⟨c, hc, rfl⟩
  refine ⟨hInt, fun y hy ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := (K.map L.toContinuousLinearMap).exists_isOuterNormal hInt hy
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  have hy_fr : L.symm y ∈ frontier (K : Set E) := by
    rw [hLcoe, ← L.toHomeomorph.image_frontier] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using hx
  let A : F → E := fun v ↦
    (InnerProductSpace.toDual ℝ E).symm ((InnerProductSpace.toDual ℝ F v).comp
      L.toContinuousLinearMap)
  have hA_inner : ∀ (v : F) (z : E), ⟪A v, z⟫ = ⟪v, L z⟫ := fun v z ↦ by
    simp [A]
  have hA_smul : ∀ (r : ℝ) (v : F), A (r • v) = r • A v := fun r v ↦ by
    apply (InnerProductSpace.toDual ℝ E).injective
    ext z
    simp [A]
  have hA_zero : A 0 = 0 := by simp [A]
  have hA_inj : Function.Injective A := by
    intro v₁ v₂ hv
    have hsub : ∀ z : F, ⟪v₁ - v₂, z⟫ = 0 := by
      intro z
      rw [← L.apply_symm_apply z, inner_sub_left, ← hA_inner, ← hA_inner, hv, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hsub (v₁ - v₂)))
  have hpull : ∀ v : F, (K.map L.toContinuousLinearMap).IsOuterNormal y v →
      A v ≠ 0 ∧ K.IsOuterNormal (L.symm y) (‖A v‖⁻¹ • A v) := by
    intro v hv
    have hAv_ne : A v ≠ 0 := by
      intro h0
      have hv0 : v = 0 := hA_inj (h0.trans hA_zero.symm)
      have := hv.norm_eq_one
      simp [hv0] at this
    have hAv_pos : 0 < ‖A v‖ := norm_pos_iff.mpr hAv_ne
    refine ⟨hAv_ne, hy_fr, ?_, fun z hz ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hAv_pos.le), inv_mul_cancel₀ hAv_pos.ne']
    · rw [real_inner_smul_left, real_inner_smul_left]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hAv_pos.le)
      rw [hA_inner, hA_inner, L.apply_symm_apply]
      exact hv.inner_le (mem_map.mpr ⟨z, hz, rfl⟩)
  obtain ⟨hAu_ne, hAu_norm⟩ := hpull u hu
  obtain ⟨hAu₀_ne, hAu₀_norm⟩ := hpull u₀ hu₀
  have huniq : ‖A u‖⁻¹ • A u = ‖A u₀‖⁻¹ • A u₀ :=
    (K.eq_outerNormal_of_isOuterNormal hK hAu_norm).trans
      (K.eq_outerNormal_of_isOuterNormal hK hAu₀_norm).symm
  have hscaled : ‖A u‖⁻¹ • u = ‖A u₀‖⁻¹ • u₀ :=
    hA_inj (by rwa [hA_smul, hA_smul])
  have hnorms : ‖A u‖⁻¹ = ‖A u₀‖⁻¹ := by
    have h := congrArg norm hscaled
    rw [norm_smul, norm_smul, hu.norm_eq_one, hu₀.norm_eq_one, mul_one, mul_one,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at h
    exact h
  rw [hnorms] at hscaled
  exact smul_right_injective F (inv_ne_zero (norm_ne_zero_iff.mpr hAu₀_ne)) hscaled

/-- In finite-dimensional real inner product spaces, any linear isomorphism preserves smoothness of
convex bodies. -/
theorem isSmooth_map_linearEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {K : ConvexBody E} (hK : K.IsSmooth)
    (L : E ≃ₗ[ℝ] F) : (K.map L.toContinuousLinearEquiv.toContinuousLinearMap).IsSmooth :=
  isSmooth_map_continuousLinearEquiv hK L.toContinuousLinearEquiv

/-- **Smoothness of the central symmetral**: if $K$ is a smooth convex body in a complete real inner
product space, then its central symmetral $K_{\mathrm{o}} = \frac{1}{2}(K - K)$ is also smooth. -/
theorem isSmooth_centralSymmetral [CompleteSpace E] {K : ConvexBody E} (hK : K.IsSmooth) :
    K.centralSymmetral.IsSmooth := by
  have hInt : (interior (K.centralSymmetral : Set E)).Nonempty :=
    ⟨0, zero_mem_interior_centralSymmetral hK.1⟩
  refine ⟨hInt, fun z hz ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := K.centralSymmetral.exists_isOuterNormal hInt hz
  refine ⟨u₀, hu₀, fun u hu ↦ ?_⟩
  have hz_mem : z ∈ K.centralSymmetral :=
    show z ∈ (K.centralSymmetral : Set E) from
      K.centralSymmetral.isClosed.closure_eq ▸ frontier_subset_closure hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_centralSymmetral_iff.mp hz_mem
  have hx_fr : x ∈ frontier (K : Set E) := by
    refine ⟨subset_closure hx, fun hx_int ↦ hz.2 ?_⟩
    rw [coe_centralSymmetral, interior_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    refine ⟨x - y, interior_maximal (sub_subset_sub interior_subset Subset.rfl)
      isOpen_interior.sub_right (sub_mem_sub hx_int hy), rfl⟩
  have hlift : ∀ v : E, K.centralSymmetral.IsOuterNormal ((1 / 2 : ℝ) • (x - y)) v →
      K.IsOuterNormal x v := by
    intro v hv
    refine ⟨hx_fr, hv.norm_eq_one, fun w hw ↦ ?_⟩
    have hle := hv.inner_le (mem_centralSymmetral_iff.mpr ⟨w, hw, y, hy, rfl⟩)
    rw [real_inner_smul_right, real_inner_smul_right, inner_sub_right, inner_sub_right] at hle
    linarith
  exact (K.eq_outerNormal_of_isOuterNormal hK (hlift u hu)).trans
    (K.eq_outerNormal_of_isOuterNormal hK (hlift u₀ hu₀)).symm

/-- **Strict convexity of the central symmetral**: if $K$ is strictly convex, then its central
symmetral $K_{\mathrm{o}} = \frac{1}{2}(K - K)$ is also strictly convex. -/
theorem strictConvex_centralSymmetral {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {K : ConvexBody V}
    (hK : StrictConvex ℝ (K : Set V)) : StrictConvex ℝ (K.centralSymmetral : Set V) := by
  rw [coe_centralSymmetral]
  exact (hK.sub hK).smul (1 / 2 : ℝ)

/-- Every supporting hyperplane of a strictly convex body touches the body in a unique point. -/
theorem eq_of_isOuterNormal_of_strictConvex {K : ConvexBody E}
    (hStrict : StrictConvex ℝ (K : Set E)) {x u : E} (hu : K.IsOuterNormal x u)
    {y : E} (hy : y ∈ (K : Set E)) (hxy : ⟪u, y⟫ = ⟪u, x⟫) : y = x := by
  by_contra hne
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior (K : Set E) :=
    hStrict hu.mem hy (Ne.symm hne) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hmid
  have hpert : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y + (r / 2) • u ∈ (K : Set E) := by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hu.norm_eq_one, mul_one]
    linarith
  have hle := hu.inner_le hpert
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hu.norm_eq_one, hxy] at hle
  linarith

/-- **Boundary characterization of strict convexity**: a convex body $K$ in a Hausdorff real
topological vector space is strictly convex if and only if its boundary $\partial K$ contains no
nontrivial open line segment. -/
theorem strictConvex_iff_no_segment_frontier {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] [IsTopologicalAddGroup V] [ContinuousConstSMul ℝ V] [T2Space V]
    (K : ConvexBody V) :
    StrictConvex ℝ (K : Set V) ↔
      ∀ x ∈ frontier (K : Set V), ∀ y ∈ frontier (K : Set V),
        openSegment ℝ x y ⊆ frontier (K : Set V) → x = y := by
  have hfr : frontier (K : Set V) = (K : Set V) \ interior (K : Set V) := by
    rw [frontier, K.isClosed.closure_eq]
  constructor
  · intro hS x hx y hy hseg
    exact hS.eq_of_openSegment_subset_frontier (hfr ▸ hx).1 (hfr ▸ hy).1 hseg
  · intro hno
    refine K.convex.strictConvex fun x hx y hy hne ↦ ?_
    rw [← hfr] at hx hy
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
    exact hne (hno x hx y hy (openSegment_subset_segment ℝ x y |>.trans h_empty))

/-- **Smooth Birkhoff orthogonality characterization**: for a smooth origin-symmetric convex body
$K$ in a complete real inner product space and a boundary point $x \in \partial K$, a vector $y$ is
Birkhoff orthogonal to $x$ with respect to the gauge of $K$ if and only if $y$ is Euclidean
orthogonal to the unique outer unit normal at $x$. -/
theorem isBirkhoffOrthogonal_iff_inner_outerNormal_eq_zero [CompleteSpace E]
    (K : ConvexBody E) (hSym : K.IsOriginSymmetric) (hK : K.IsSmooth)
    {x : E} (hx : x ∈ frontier (K : Set E)) (y : E) :
    K.IsBirkhoffOrthogonal x y ↔ ⟪K.outerNormal hK x, y⟫ = 0 := by
  have h0 : (0 : E) ∈ interior (K : Set E) := hSym.zero_mem_interior hK.1
  have hnhds : (K : Set E) ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp h0
  have hgx : gauge (K : Set E) x = 1 := (gauge_eq_one_iff_mem_frontier K.convex hnhds).mpr hx
  set u := K.outerNormal hK x
  have hu : K.IsOuterNormal x u := K.isOuterNormal_outerNormal hK hx
  have hux_pos : 0 < ⟪u, x⟫ := by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
    have hmem : (r / 2) • u ∈ (K : Set E) := by
      refine interior_subset (hr_ball ?_)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        hu.norm_eq_one, mul_one]
      linarith
    have hle := hu.inner_le hmem
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu.norm_eq_one] at hle
    linarith
  constructor
  · intro hbo
    let L : Set E := {z : E | ∃ t : ℝ, z = x + t • y}
    have hL_conv : Convex ℝ L := by
      rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩ a b ha hb hab
      refine ⟨a * t₁ + b * t₂, ?_⟩
      calc a • (x + t₁ • y) + b • (x + t₂ • y)
          = (a + b) • x + (a * t₁ + b * t₂) • y := by
            rw [smul_add, smul_add, add_smul, add_smul, smul_smul, smul_smul]
            abel
        _ = x + (a * t₁ + b * t₂) • y := by rw [hab, one_smul]
    have hdisj : Disjoint (interior (K : Set E)) L := by
      rw [Set.disjoint_left]
      rintro z hz ⟨t, rfl⟩
      have hlt : gauge (K : Set E) (x + t • y) < 1 :=
        (gauge_lt_one_iff_mem_interior K.convex hnhds).mpr hz
      have hge : 1 ≤ gauge (K : Set E) (x + t • y) := hgx ▸ hbo t
      linarith
    obtain ⟨f, c, hf_lt, hf_ge⟩ :=
      geometric_hahn_banach_open K.convex.interior isOpen_interior hL_conv hdisj
    have hfy : f y = 0 := by
      by_contra hne
      have h1 := hf_ge (x + ((c - f x - 1) / f y) • y) ⟨(c - f x - 1) / f y, rfl⟩
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
      linarith
    have hcl : closure (interior (K : Set E)) = (K : Set E) := by
      rw [K.convex.closure_interior_eq_closure_of_nonempty_interior hK.1, K.isClosed.closure_eq]
    have hf_le_c : ∀ z ∈ (K : Set E), f z ≤ c := by
      intro z hz
      rw [← hcl] at hz
      exact le_on_closure (fun w hw ↦ (hf_lt w hw).le) f.continuous.continuousOn
        continuousOn_const hz
    have hfx_eq : f x = c :=
      le_antisymm (hf_le_c x hu.mem) (by simpa using hf_ge x ⟨0, by simp⟩)
    have hf_ne : f ≠ 0 := by
      intro hzero
      have hlt := hf_lt 0 h0
      have hge := hf_ge x ⟨0, by simp⟩
      simp [hzero] at hlt hge
      linarith
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hw_norm : K.IsOuterNormal x (‖v‖⁻¹ • v) :=
      isOuterNormal_of_strongDual hx hf_ne (fun z hz ↦ hfx_eq.symm ▸ hf_le_c z hz)
    have hw_eq : ‖v‖⁻¹ • v = u := K.eq_outerNormal_of_isOuterNormal hK hw_norm
    rw [← hw_eq, real_inner_smul_left]
    simpa [v] using congrArg (‖v‖⁻¹ * ·) hfy
  · intro huy t
    rw [hgx]
    set z := x + t • y
    have hle_gauge : ⟪u, z⟫ ≤ ⟪u, x⟫ * gauge (K : Set E) z := by
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hgz_pos : 0 < gauge (K : Set E) z := (K.gauge_pos_iff h0).mpr hz0
        have hunit : (gauge (K : Set E) z)⁻¹ • z ∈ (K : Set E) := by
          have hg1 : gauge (K : Set E) ((gauge (K : Set E) z)⁻¹ • z) ≤ 1 := by
            rw [gauge_smul_of_nonneg (inv_nonneg.mpr hgz_pos.le), smul_eq_mul,
              inv_mul_cancel₀ hgz_pos.ne']
          have hcl_mem : (gauge (K : Set E) z)⁻¹ • z ∈ closure (K : Set E) :=
            (gauge_le_one_iff_mem_closure K.convex hnhds).mp hg1
          rwa [K.isClosed.closure_eq] at hcl_mem
        have h1 := hu.inner_le hunit
        rw [real_inner_smul_right] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hgz_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hgz_pos.ne', one_mul, mul_comm] at h2
        exact h2
    have huz : ⟪u, z⟫ = ⟪u, x⟫ := by
      simp [z, inner_add_right, real_inner_smul_right, huy]
    rw [huz] at hle_gauge
    nlinarith

end OuterNormalAndSmooth

/-! ### Nontrivial Euclidean witnesses -/

section Witnesses

section Balls

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every closed ball centered at $0$ is origin-symmetric. -/
theorem isOriginSymmetric_closedBall_zero {r : ℝ} (hr : 0 ≤ r) :
    (closedBall (0 : E) _ hr).IsOriginSymmetric := by
  intro x hx
  simpa [mem_closedBall, dist_zero_right] using hx

/-- Every closed ball in a finite-dimensional real inner product space is strictly convex. -/
theorem strictConvex_closedBall_body (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    StrictConvex ℝ (closedBall x₀ _ hr : Set E) := by
  rw [coe_closedBall]
  exact strictConvex_closedBall ℝ x₀ r

/-- Characterization of outer unit normals of a centered closed ball $\overline{B}(0, r)$ ($r > 0$):
$u$ is an outer unit normal at $x$ if and only if $\|x\| = r$ and $u = r^{-1} x$. -/
theorem isOuterNormal_closedBall_zero_iff {r : ℝ} (hr : 0 < r) {x u : E} :
    (closedBall (0 : E) _ hr.le).IsOuterNormal x u ↔ ‖x‖ = r ∧ u = r⁻¹ • x := by
  rw [isOuterNormal_iff, coe_closedBall, frontier_closedBall (0 : E) hr.ne', Metric.mem_sphere,
    dist_zero_right]
  constructor
  · rintro ⟨hx, hu, hle⟩
    refine ⟨hx, ?_⟩
    have hru : r • u ∈ Metric.closedBall (0 : E) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
    have hge : r ≤ ⟪u, x⟫ := by
      have h1 := hle (r • u) hru
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h1
      linarith
    have hcs : ⟪u, x⟫ ≤ r := by
      calc ⟪u, x⟫ ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
        _ = r := by rw [hu, hx, one_mul]
    have hux : ⟪u, x⟫ = r := le_antisymm hcs hge
    have hdiff : ‖r • u - x‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one, hx,
        real_inner_smul_left, hux]
      ring
    have heq : r • u = x := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
    rw [← heq, inv_smul_smul₀ hr.ne']
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, ?_, fun y hy ↦ ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hx, inv_mul_cancel₀ hr.ne']
    · rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr.le)
      calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        _ ≤ r * r := by rw [hx]; exact mul_le_mul_of_nonneg_left hy hr.le
        _ = r ^ 2 := (sq r).symm

/-- Every centered closed ball of positive radius in a finite-dimensional real inner product space
is smooth. -/
theorem isSmooth_closedBall_zero {r : ℝ} (hr : 0 < r) :
    (closedBall (0 : E) _ hr.le).IsSmooth := by
  refine ⟨⟨0, ?_⟩, fun x hx ↦ ?_⟩
  · rw [coe_closedBall, interior_closedBall (0 : E) hr.ne', Metric.mem_ball, dist_self]
    exact hr
  · rw [coe_closedBall, frontier_closedBall (0 : E) hr.ne', Metric.mem_sphere,
      dist_zero_right] at hx
    refine ⟨r⁻¹ • x, (isOuterNormal_closedBall_zero_iff hr).mpr ⟨hx, rfl⟩, fun u hu ↦ ?_⟩
    exact ((isOuterNormal_closedBall_zero_iff hr).mp hu).2

/-- The Gauss map of a centered closed ball $\overline{B}(0, r)$ ($r > 0$) is $x \mapsto r^{-1} x$
on the sphere $\|x\| = r$. -/
theorem outerNormal_closedBall_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ = r) :
    (closedBall (0 : E) _ hr.le).outerNormal (isSmooth_closedBall_zero hr) x = r⁻¹ • x :=
  ((closedBall (0 : E) _ hr.le).eq_outerNormal_of_isOuterNormal (isSmooth_closedBall_zero hr)
    ((isOuterNormal_closedBall_zero_iff hr).mpr ⟨hx, rfl⟩)).symm

/-- Positive witness: the closed unit ball $\overline{B}(0, 1)$ in `EuclideanSpace ℝ (Fin 2)` is
origin-symmetric, smooth, and strictly convex, with Gauss map equal to the identity on the unit
circle. -/
theorem outerNormal_unitBall_euclideanFinTwo {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).outerNormal
      (isSmooth_closedBall_zero zero_lt_one) x = x := by
  simpa using outerNormal_closedBall_zero (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one hx

end Balls

section UnitSquare

private lemma unitSquare_props :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1} ∧
      IsCompact {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1} ∧
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1}.Nonempty := by
  let f : Fin 2 → Set ℝ := fun _ ↦ Icc (-1) 1
  have hS : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1} =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm '' (univ.pi f) := by
    ext x
    refine ⟨fun hx ↦ ⟨x, fun i _ ↦ ?_, by simp⟩,
      fun ⟨y, hy, hxy⟩ ↦ hxy ▸ ⟨hy 0 trivial, hy 1 trivial⟩⟩
    fin_cases i
    · exact hx.1
    · exact hx.2
  refine ⟨?_, ?_, ⟨0, ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩⟩⟩
  · rw [hS]
    exact (convex_pi fun _ _ ↦ convex_Icc (-1) 1).linear_image _
  · rw [hS]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

/-- The closed unit square $[-1, 1]^2$ in `EuclideanSpace ℝ (Fin 2)`, bundled as a convex body. -/
def unitSquareEuclideanFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1}
  convex' := unitSquare_props.1
  isCompact' := unitSquare_props.2.1
  nonempty' := unitSquare_props.2.2

/-- The underlying set of `ConvexBody.unitSquareEuclideanFinTwo` is $[-1, 1]^2$. -/
@[simp, grind =]
theorem coe_unitSquareEuclideanFinTwo :
    (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1} :=
  (rfl)

@[simp, grind =]
theorem mem_unitSquareEuclideanFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquareEuclideanFinTwo ↔ x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 :=
  Iff.rfl

/-- The unit square $[-1, 1]^2$ in `EuclideanSpace ℝ (Fin 2)` is origin-symmetric. -/
theorem isOriginSymmetric_unitSquareEuclideanFinTwo :
    unitSquareEuclideanFinTwo.IsOriginSymmetric := by
  intro x hx
  have hx' : x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1 := hx
  change (-x) 0 ∈ Icc (-1) 1 ∧ (-x) 1 ∈ Icc (-1) 1
  simp only [PiLp.neg_apply, mem_Icc] at hx' ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma notMem_interior_unitSquare_of_coord_zero_eq_one {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 = 1) : x ∉ interior (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hx_int
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
  have hmem : x + (r / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      unitSquareEuclideanFinTwo := by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
    linarith
  have h0 := (mem_unitSquareEuclideanFinTwo.mp hmem).1.2
  simp [hx] at h0
  linarith

/-- Negative witness: the unit square $[-1, 1]^2$ in `EuclideanSpace ℝ (Fin 2)` is not smooth, as
its corner $(1, 1)$ admits two distinct outer unit normals $e_0$ and $e_1$. -/
theorem not_isSmooth_unitSquareEuclideanFinTwo : ¬ unitSquareEuclideanFinTwo.IsSmooth := by
  intro hS
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  have hp_mem : p ∈ unitSquareEuclideanFinTwo := by
    simp [mem_unitSquareEuclideanFinTwo, p, e₀, e₁]
  have hp_fr : p ∈ frontier (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨subset_closure hp_mem, notMem_interior_unitSquare_of_coord_zero_eq_one ?_⟩
    simp [p, e₀, e₁]
  have he₀ : unitSquareEuclideanFinTwo.IsOuterNormal p e₀ := by
    refine ⟨hp_fr, by simp [e₀, PiLp.norm_single], fun y hy ↦ ?_⟩
    have hy0 := (mem_unitSquareEuclideanFinTwo.mp hy).1.2
    simpa [e₀, e₁, p, EuclideanSpace.inner_single_left] using hy0
  have he₁ : unitSquareEuclideanFinTwo.IsOuterNormal p e₁ := by
    refine ⟨hp_fr, by simp [e₁, PiLp.norm_single], fun y hy ↦ ?_⟩
    have hy1 := (mem_unitSquareEuclideanFinTwo.mp hy).2.2
    simpa [e₀, e₁, p, EuclideanSpace.inner_single_left] using hy1
  have heq : e₀ = e₁ :=
    (unitSquareEuclideanFinTwo.eq_outerNormal_of_isOuterNormal hS he₀).trans
      (unitSquareEuclideanFinTwo.eq_outerNormal_of_isOuterNormal hS he₁).symm
  have hcoord := congrFun (congrArg (⇑) heq) 0
  simp [e₀, e₁] at hcoord

/-- Negative witness: the unit square $[-1, 1]^2$ in `EuclideanSpace ℝ (Fin 2)` is not strictly
convex, as the midpoint $(1, 0)$ of $(1, 1)$ and $(1, -1)$ lies on its boundary. -/
theorem not_strictConvex_unitSquareEuclideanFinTwo :
    ¬ StrictConvex ℝ (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hStrict
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let p : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
  let q : EuclideanSpace ℝ (Fin 2) := e₀ - e₁
  have hp : p ∈ (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [p, e₀, e₁]
  have hq : q ∈ (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [q, e₀, e₁]
  have hpq : p ≠ q := by
    intro heq
    have h1 := congrFun (congrArg (⇑) heq) 1
    simp [p, q, e₀, e₁] at h1
    linarith
  have hmid : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q ∈
      interior (unitSquareEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    hStrict hp hq hpq (by norm_num) (by norm_num) (by norm_num)
  exact notMem_interior_unitSquare_of_coord_zero_eq_one (by simp [p, q, e₀, e₁]; norm_num) hmid

/-- Positive witness for Birkhoff orthogonality: with respect to the Euclidean unit ball in
`EuclideanSpace ℝ (Fin 2)`, the standard basis vector $e_0$ is Birkhoff orthogonal to $e_1$. -/
theorem isBirkhoffOrthogonal_unitBall_euclideanFinTwo :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).IsBirkhoffOrthogonal
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  have he₀ : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      frontier (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_closedBall, frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
      Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]
  rw [isBirkhoffOrthogonal_iff_inner_outerNormal_eq_zero
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one)
    (isOriginSymmetric_closedBall_zero zero_le_one) (isSmooth_closedBall_zero zero_lt_one) he₀,
    outerNormal_unitBall_euclideanFinTwo (by simp [PiLp.norm_single])]
  simp [EuclideanSpace.inner_single_left]

/-- Negative witness for Birkhoff orthogonality: with respect to the Euclidean unit ball in
`EuclideanSpace ℝ (Fin 2)`, the standard basis vector $e_0$ is not Birkhoff orthogonal to
itself. -/
theorem not_isBirkhoffOrthogonal_unitBall_euclideanFinTwo_self :
    ¬ (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).IsBirkhoffOrthogonal
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) := by
  intro hbo
  have h1 := hbo (-1)
  rw [coe_closedBall, gauge_closedBall zero_le_one, gauge_closedBall zero_le_one] at h1
  simp [PiLp.norm_single] at h1
  linarith

/-- Negative witness for origin symmetry: the rectangle $[0, 1] \times [0, 2]$ in
`EuclideanSpace ℝ (Fin 2)` is not origin-symmetric. -/
theorem not_isOriginSymmetric_rectOneTwoEuclideanFinTwo :
    ¬ rectOneTwoEuclideanFinTwo.IsOriginSymmetric := by
  intro hSym
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ rectOneTwoEuclideanFinTwo := by
    simp [mem_rectOneTwoEuclideanFinTwo]
  have hneg := (mem_rectOneTwoEuclideanFinTwo.mp (hSym.neg_mem hmem)).1.1
  simp at hneg
  linarith

end UnitSquare

end Witnesses

end ConvexBody

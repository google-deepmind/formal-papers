module

public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Analysis.InnerProductSpace.Reflection
public import TauCeti.Analysis.InnerProductSpace.SpecialOrthogonal

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Polar Reciprocity, Section–Projection Duality, and Reflection Invariance

This module develops four reusable interfaces connecting radial functions, Minkowski gauges,
inner-product support functions, one-sided polarity, orthogonal projections/sections, and subspace
reflections in real inner product spaces (and `RCLike` inner product spaces where natural):

- **Negation and translation actions on `ConvexBody`**: `InvolutiveNeg (ConvexBody V)` and
  `AddAction V (ConvexBody V)` (`-K` and `v +ᵥ K`) with `@[simp]` APIs and
  `ConvexBody.zero_mem_interior_neg`.
- **Radial–gauge–support reciprocity**: on any real normed space, for $K$ with
  $0 \in \mathrm{int}(K)$ and $x \ne 0$, $\rho_K(x) = \gamma_K(x)^{-1}$ and
  $\gamma_K(x) = \rho_K(x)^{-1}$ (complementing `ConvexBody.gauge_pos_iff` from
  `TauCeti.Analysis.Convex.Gauge`). On a real inner product space, this yields
  $\rho_{K^\circ}(x) = H_K(x)^{-1}$ and $H_{K^\circ}(x) = \rho_K(x)^{-1}$.
- **Polar negation and radial-function criteria**: negation equivariance for radial functions and
  one-sided polars (`Convex.radialFun_neg`, `LinearMap.oneSidedPolar_neg`,
  `InnerProductSpace.oneSidedPolar_neg`, `ConvexBody.polarBody_neg`), support function rules under
  negation and translation (`ConvexBody.innerSupportFun_neg`, `ConvexBody.innerSupportFun_vadd`),
  and exact `iff` criteria characterizing $K^\circ = v + L^\circ$ and $K^\circ = v + (-L^\circ)$
  via differences of inverse radial functions.
- **Central section–projection polar duality**: for any subspace $H$ with an orthogonal projection
  (`Submodule.orthogonalProjectionOnto`, replacing the deprecated `Submodule.orthogonalProjection`),
  $(K \cap H)^{\circ_H} = P_H(K^\circ)$, its ambient `Submodule.starProjection` form, and `iff`
  congruence transfer for both intrinsic `φ : H ≃ₗᵢ[ℝ] H` and ambient `H`-preserving
  `Φ : E ≃ₗᵢ[ℝ] E`.
- **Reflection determinants and symmetric-operator invariance**:
  $\det(\mathrm{refl}_W) = (-1)^{\dim E - \dim W}$, the bundled unitary operator
  `Submodule.reflectionUnitary` with `SO(E)` parity characterization, and commutation /
  quadratic-form invariance of symmetric linear operators with reflections across invariant
  subspaces, plus positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `ConvexBody.instNeg`, `ConvexBody.instInvolutiveNeg`, `ConvexBody.instVAdd`,
  `ConvexBody.instAddAction`, `ConvexBody.zero_mem_interior_neg`
- `ConvexBody.radialFun_eq_inv_gauge`, `ConvexBody.gauge_eq_inv_radialFun`,
  `ConvexBody.innerSupportFun_pos_iff`, `ConvexBody.radialFun_polarBody_eq_inv_innerSupportFun`,
  `ConvexBody.innerSupportFun_polarBody_eq_inv_radialFun`
- `Convex.radialFun_neg`, `LinearMap.oneSidedPolar_neg`, `InnerProductSpace.oneSidedPolar_neg`,
  `ConvexBody.polarBody_neg`, `ConvexBody.innerSupportFun_neg`, `ConvexBody.innerSupportFun_vadd`,
  `ConvexBody.eq_iff_innerSupportFun_eq`,
  `ConvexBody.polarBody_eq_vadd_iff_forall_inv_radialFun_sub`,
  `ConvexBody.inv_radialFun_sub_eq_inner_of_polarBody_eq_vadd`,
  `ConvexBody.polarBody_eq_vadd_neg_iff_forall_inv_radialFun_sub`,
  `ConvexBody.inv_radialFun_sub_neg_eq_inner_of_polarBody_eq_vadd_neg`
- `ConvexBody.zero_mem_interior_preimage_subtype`,
  `InnerProductSpace.oneSidedPolar_image_orthogonalProjection`,
  `InnerProductSpace.oneSidedPolar_preimage_subtype_eq_image_orthogonalProjection`,
  `InnerProductSpace.image_coe_oneSidedPolar_preimage_subtype_eq_image_starProjection`,
  `ConvexBody.orthogonalProjection_image_polarBody_eq_iff_section_image_eq`,
  `ConvexBody.image_coe_orthogonalProjection_image_polarBody_eq_iff_section_eq`,
  `ConvexBody.starProjection_image_polarBody_eq_iff_inter_eq`
- `Submodule.det_reflection_eq_neg_one_pow_sub`, `Submodule.reflectionUnitary`,
  `Submodule.det_reflectionUnitary`, `Submodule.reflection_mem_specialOrthogonalGroup_iff`,
  `LinearMap.IsSymmetric.mapsTo_orthogonal`, `LinearMap.IsSymmetric.map_starProjection_eq`,
  `LinearMap.IsSymmetric.map_reflection_eq`, `LinearMap.IsSymmetric.inner_reflection_eq`
-/

public section

open Set
open scoped Pointwise Topology RealInnerProductSpace

/-! ### Negation and translation actions on `ConvexBody` -/

namespace ConvexBody

section NegAction

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [ContinuousNeg V]

/-- Central negation $-K = \{-x \mid x \in K\}$ of a convex body `K : ConvexBody V`. -/
instance instNeg : Neg (ConvexBody V) where
  neg K := ⟨-(K : Set V), K.convex.neg, K.isCompact.neg, K.nonempty.neg⟩

/-- The underlying set of `-K` is `-(K : Set V)`. -/
@[simp, norm_cast, grind =]
theorem coe_neg (K : ConvexBody V) : ((-K : ConvexBody V) : Set V) = -(K : Set V) := rfl

/-- Membership criterion for `-K`: `x ∈ -K` if and only if `-x ∈ K`. -/
@[simp, grind =]
theorem mem_neg {K : ConvexBody V} {x : V} : x ∈ -K ↔ -x ∈ K := Iff.rfl

/-- Central negation on `ConvexBody V` is involutive: `- -K = K`. -/
instance instInvolutiveNeg : InvolutiveNeg (ConvexBody V) where
  neg_neg K := ConvexBody.ext (neg_neg (K : Set V))

/-- Central negation coincides with scalar multiplication by `-1 : ℝ`. -/
theorem neg_eq_neg_one_smul [ContinuousSMul ℝ V] (K : ConvexBody V) : -K = (-1 : ℝ) • K := by
  apply ConvexBody.ext
  ext x
  simp only [coe_neg, coe_smul, Set.mem_neg, Set.mem_smul_set, neg_smul, one_smul]
  exact ⟨fun hx ↦ ⟨-x, hx, neg_neg x⟩, fun ⟨y, hy, h⟩ ↦ by rwa [← h, neg_neg]⟩

/-- Central negation preserves membership of `0` in the interior of a convex body. -/
theorem zero_mem_interior_neg {K : ConvexBody V} (hK : (0 : V) ∈ interior (K : Set V)) :
    (0 : V) ∈ interior ((-K : ConvexBody V) : Set V) := by
  rw [coe_neg]
  have himg : -(K : Set V) = (Homeomorph.neg V) '' (K : Set V) := by
    ext x; simp [Homeomorph.neg]
  rw [himg, ← (Homeomorph.neg V).image_interior]
  exact ⟨0, hK, neg_zero⟩

end NegAction

section VAddAction

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [ContinuousVAdd V V]

/-- Translation $v + K = \{v + x \mid x \in K\}$ of `K : ConvexBody V` by `v : V`. -/
instance instVAdd : VAdd V (ConvexBody V) where
  vadd v K := ⟨v +ᵥ (K : Set V), K.convex.translate v, K.isCompact.vadd v, K.nonempty.vadd_set⟩

/-- The underlying set of `v +ᵥ K` is `v +ᵥ (K : Set V)`. -/
@[simp, norm_cast, grind =]
theorem coe_vadd (v : V) (K : ConvexBody V) :
    ((v +ᵥ K : ConvexBody V) : Set V) = v +ᵥ (K : Set V) := rfl

/-- Membership criterion for `v +ᵥ K`: `x ∈ v +ᵥ K` if and only if `-v + x ∈ K`. -/
@[simp, grind =]
theorem mem_vadd {v : V} {K : ConvexBody V} {x : V} : x ∈ v +ᵥ K ↔ -v + x ∈ K :=
  Set.mem_vadd_set_iff_neg_vadd_mem

/-- Vector translation defines an additive action of `V` on `ConvexBody V`. -/
instance instAddAction : AddAction V (ConvexBody V) where
  zero_vadd K := ConvexBody.ext (zero_vadd V (K : Set V))
  add_vadd u v K := ConvexBody.ext (add_vadd u v (K : Set V))

end VAddAction

/-! ### Radial–gauge–support reciprocity -/

section RadialGaugeReciprocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial function under central negation: $\rho_{-S}(x) = \rho_S(-x)$. -/
@[simp, grind =]
theorem _root_.Convex.radialFun_neg (S : Set E) (x : E) :
    Convex.radialFun (-S) x = Convex.radialFun S (-x) := by
  have hset : {c : ℝ | 0 ≤ c ∧ c • x ∈ -S} = {c : ℝ | 0 ≤ c ∧ c • (-x) ∈ S} := by
    ext c
    simp only [mem_ofPred_eq, Set.mem_neg, smul_neg]
  rw [Convex.radialFun_def, hset, Convex.radialFun_def]

/-- For a convex body $K$ with $0 \in \mathrm{int}(K)$ in a real normed space and any nonzero vector
$x \ne 0$, the radial function equals the reciprocal of the Minkowski gauge:
$\rho_K(x) = \gamma_K(x)^{-1}$. -/
theorem radialFun_eq_inv_gauge {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {x : E} (hx : x ≠ 0) :
    Convex.radialFun (K : Set E) x = (gauge (K : Set E) x)⁻¹ := by
  have hg_pos : 0 < gauge (K : Set E) x := (K.gauge_pos_iff hK).mpr hx
  have hset : {c : ℝ | 0 ≤ c ∧ c • x ∈ (K : Set E)} = Icc 0 (gauge (K : Set E) x)⁻¹ := by
    ext c
    simp only [mem_ofPred_eq, mem_Icc]
    refine and_congr_right fun hc ↦ ?_
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp only [zero_smul, inv_nonneg.mpr hg_pos.le, iff_true]
      exact interior_subset hK
    · have hmem : c • x ∈ (K : Set E) ↔ x ∈ c⁻¹ • (K : Set E) := by
        rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc_pos.ne'), inv_inv]
      rw [hmem, ← K.gauge_le_iff_mem_smul hK (inv_pos.mpr hc_pos), le_inv_comm₀ hg_pos hc_pos]
  rw [Convex.radialFun_def, hset, csSup_Icc (inv_nonneg.mpr hg_pos.le)]

/-- For a convex body $K$ with $0 \in \mathrm{int}(K)$ in a real normed space and any nonzero vector
$x \ne 0$, the Minkowski gauge equals the reciprocal of the radial function:
$\gamma_K(x) = \rho_K(x)^{-1}$. -/
theorem gauge_eq_inv_radialFun {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E))
    {x : E} (hx : x ≠ 0) :
    gauge (K : Set E) x = (Convex.radialFun (K : Set E) x)⁻¹ := by
  rw [radialFun_eq_inv_gauge hK hx, inv_inv]

end RadialGaugeReciprocity

section RadialSupportReciprocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a convex body $K$ with $0 \in \mathrm{int}(K)$ in a real inner product space, its inner
support function is strictly positive at $x$ if and only if $x \ne 0$. -/
theorem innerSupportFun_pos_iff {K : ConvexBody E} (hK : (0 : E) ∈ interior (K : Set E)) {x : E} :
    0 < K.innerSupportFun x ↔ x ≠ 0 := by
  rw [← K.gauge_polarBody_eq_innerSupportFun hK x]
  exact gauge_pos_iff (K.zero_mem_interior_polarBody hK)

/-- **Polar Radial–Support Reciprocity**: for a convex body $K$ with $0 \in \mathrm{int}(K)$ in a
real inner product space and $x \ne 0$, $\rho_{K^\circ}(x) = H_K(x)^{-1}$. -/
theorem radialFun_polarBody_eq_inv_innerSupportFun (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {x : E} (hx : x ≠ 0) :
    Convex.radialFun (K.polarBody hK : Set E) x = (K.innerSupportFun x)⁻¹ := by
  rw [radialFun_eq_inv_gauge (K.zero_mem_interior_polarBody hK) hx,
    K.gauge_polarBody_eq_innerSupportFun hK x]

/-- **Polar Support–Radial Reciprocity**: for a convex body $K$ with $0 \in \mathrm{int}(K)$ in a
real inner product space and $x \ne 0$, $H_{K^\circ}(x) = \rho_K(x)^{-1}$. -/
theorem innerSupportFun_polarBody_eq_inv_radialFun (K : ConvexBody E)
    (hK : (0 : E) ∈ interior (K : Set E)) {x : E} (hx : x ≠ 0) :
    (K.polarBody hK).innerSupportFun x = (Convex.radialFun (K : Set E) x)⁻¹ := by
  rw [← K.gauge_eq_innerSupportFun_polarBody hK x, gauge_eq_inv_radialFun hK hx]

end RadialSupportReciprocity

end ConvexBody

/-! ### Polar negation, support functions under negation/translation, and radial criteria -/

namespace LinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- Negation equivariance of one-sided polarity: $(-S)^{\circ, B} = -S^{\circ, B}$. -/
@[simp, grind =]
theorem oneSidedPolar_neg (S : Set E) : B.oneSidedPolar (-S) = -B.oneSidedPolar S := by
  ext y
  simp only [mem_oneSidedPolar, Set.mem_neg]
  exact ⟨fun hy x hx ↦ by simpa [map_neg] using hy (-x) (by simpa using hx),
    fun hy x hx ↦ by simpa [map_neg] using hy (-x) hx⟩

end LinearMap

namespace InnerProductSpace

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Negation equivariance of the inner-product one-sided polar: $(-S)^\circ = -S^\circ$. -/
@[simp, grind =]
theorem oneSidedPolar_neg (S : Set E) : oneSidedPolar (-S) = -oneSidedPolar S := by
  rw [oneSidedPolar_eq_innerₗ, oneSidedPolar_eq_innerₗ]
  exact (innerₗ E).oneSidedPolar_neg S

end InnerProductSpace

namespace ConvexBody

section InnerSupportTranslate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarity of origin-interior convex bodies commutes with central negation:
$(-K)^\circ = -(K^\circ)$. -/
@[simp, grind =]
theorem polarBody_neg (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    (-K).polarBody (zero_mem_interior_neg hK) = -(K.polarBody hK) := by
  apply ConvexBody.ext
  rw [coe_polarBody, coe_neg, coe_neg, coe_polarBody, InnerProductSpace.oneSidedPolar_neg]

/-- Inner support function of a centrally negated convex body: $H_{-K}(u) = H_K(-u)$. -/
@[simp, grind =]
theorem innerSupportFun_neg (K : ConvexBody E) (u : E) :
    (-K).innerSupportFun u = K.innerSupportFun (-u) := by
  refine le_antisymm ?_ ?_
  · refine (-K).innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    calc ⟪x, u⟫ = ⟪-x, -u⟫ := by simp
      _ ≤ K.innerSupportFun (-u) := K.inner_le_innerSupportFun (-u) (mem_neg.mp hx)
  · obtain ⟨x₀, hx₀, hval⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
    calc K.innerSupportFun (-u) = ⟪x₀, -u⟫ := hval.symm
      _ = ⟪-x₀, u⟫ := by simp
      _ ≤ (-K).innerSupportFun u := (-K).inner_le_innerSupportFun u (by simpa using hx₀)

/-- Inner support function of a translated convex body:
$H_{v + K}(u) = \langle v, u \rangle + H_K(u)$. -/
@[simp, grind =]
theorem innerSupportFun_vadd (v : E) (K : ConvexBody E) (u : E) :
    (v +ᵥ K).innerSupportFun u = ⟪v, u⟫ + K.innerSupportFun u := by
  refine le_antisymm ?_ ?_
  · refine (v +ᵥ K).innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    have hy_eq : y = v + (-v + y) := by abel
    rw [hy_eq, inner_add_left]
    exact add_le_add le_rfl (K.inner_le_innerSupportFun u (mem_vadd.mp hy))
  · obtain ⟨x₀, hx₀, hval⟩ := K.exists_mem_inner_eq_innerSupportFun u
    calc ⟪v, u⟫ + K.innerSupportFun u = ⟪v, u⟫ + ⟪x₀, u⟫ := by rw [hval]
      _ = ⟪v + x₀, u⟫ := (inner_add_left v x₀ u).symm
      _ ≤ (v +ᵥ K).innerSupportFun u :=
        (v +ᵥ K).inner_le_innerSupportFun u (mem_vadd.mpr (by simpa using hx₀))

/-- On a complete real inner product space, two convex bodies are equal if and only if their inner
support functions coincide. -/
theorem eq_iff_innerSupportFun_eq [CompleteSpace E] {K L : ConvexBody E} :
    K = L ↔ K.innerSupportFun = L.innerSupportFun := by
  rw [eq_iff_supportFun_eq, funext_iff, funext_iff]
  refine ⟨fun h u ↦ ?_, fun h f ↦ ?_⟩
  · rw [K.innerSupportFun_eq_supportFun_toDual u, L.innerSupportFun_eq_supportFun_toDual u, h]
  · let u := (InnerProductSpace.toDual ℝ E).symm f
    have hu : InnerProductSpace.toDual ℝ E u = f :=
      (InnerProductSpace.toDual ℝ E).apply_symm_apply f
    rw [← hu, ← K.innerSupportFun_eq_supportFun_toDual u,
      ← L.innerSupportFun_eq_supportFun_toDual u]
    exact h u

/-- **Translate-Polar Radial-Function Criterion**: for origin-interior convex bodies $K, L$,
$K^\circ = v + L^\circ$ holds if and only if
$\rho_K(x)^{-1} - \rho_L(x)^{-1} = \langle v, x \rangle$ for every nonzero vector $x \ne 0$. -/
theorem polarBody_eq_vadd_iff_forall_inv_radialFun_sub {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) (v : E) :
    (K.polarBody hK : Set E) = v +ᵥ (L.polarBody hL : Set E) ↔
      ∀ x ≠ 0, (Convex.radialFun (K : Set E) x)⁻¹ - (Convex.radialFun (L : Set E) x)⁻¹ =
        ⟪v, x⟫ := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  constructor
  · intro h x hx
    have hbody : K.polarBody hK = v +ᵥ L.polarBody hL := ConvexBody.ext h
    have hsup : (K.polarBody hK).innerSupportFun x =
        ⟪v, x⟫ + (L.polarBody hL).innerSupportFun x := by
      rw [hbody, innerSupportFun_vadd]
    rw [K.innerSupportFun_polarBody_eq_inv_radialFun hK hx,
      L.innerSupportFun_polarBody_eq_inv_radialFun hL hx] at hsup
    linarith
  · intro h
    suffices hbody : K.polarBody hK = v +ᵥ L.polarBody hL from congrArg (SetLike.coe) hbody
    rw [eq_iff_innerSupportFun_eq]
    funext x
    rw [innerSupportFun_vadd]
    by_cases hx : x = 0
    · simp [hx]
    · rw [K.innerSupportFun_polarBody_eq_inv_radialFun hK hx,
        L.innerSupportFun_polarBody_eq_inv_radialFun hL hx]
      linarith [h x hx]

/-- If $K^\circ = v + L^\circ$, then $\rho_K(x)^{-1} - \rho_L(x)^{-1} = \langle v, x \rangle$ for
every nonzero $x \ne 0$. -/
theorem inv_radialFun_sub_eq_inner_of_polarBody_eq_vadd {K L : ConvexBody E}
    {hK : (0 : E) ∈ interior (K : Set E)} {hL : (0 : E) ∈ interior (L : Set E)} {v : E}
    (h : (K.polarBody hK : Set E) = v +ᵥ (L.polarBody hL : Set E)) {x : E} (hx : x ≠ 0) :
    (Convex.radialFun (K : Set E) x)⁻¹ - (Convex.radialFun (L : Set E) x)⁻¹ = ⟪v, x⟫ :=
  (polarBody_eq_vadd_iff_forall_inv_radialFun_sub hK hL v).mp h x hx

/-- **Reflected Translate-Polar Radial-Function Criterion**: for origin-interior convex bodies
$K, L$, $K^\circ = v + (-L^\circ)$ holds if and only if
$\rho_K(x)^{-1} - \rho_L(-x)^{-1} = \langle v, x \rangle$ for every nonzero vector $x \ne 0$. -/
theorem polarBody_eq_vadd_neg_iff_forall_inv_radialFun_sub {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E)) (v : E) :
    (K.polarBody hK : Set E) = v +ᵥ (-(L.polarBody hL : Set E)) ↔
      ∀ x ≠ 0, (Convex.radialFun (K : Set E) x)⁻¹ - (Convex.radialFun (L : Set E) (-x))⁻¹ =
        ⟪v, x⟫ := by
  have hneg := polarBody_eq_vadd_iff_forall_inv_radialFun_sub hK (zero_mem_interior_neg hL) v
  rw [polarBody_neg L hL, coe_neg, coe_neg] at hneg
  simpa only [Convex.radialFun_neg] using hneg

/-- If $K^\circ = v + (-L^\circ)$, then $\rho_K(x)^{-1} - \rho_L(-x)^{-1} = \langle v, x \rangle$
for every nonzero $x \ne 0$. -/
theorem inv_radialFun_sub_neg_eq_inner_of_polarBody_eq_vadd_neg {K L : ConvexBody E}
    {hK : (0 : E) ∈ interior (K : Set E)} {hL : (0 : E) ∈ interior (L : Set E)} {v : E}
    (h : (K.polarBody hK : Set E) = v +ᵥ (-(L.polarBody hL : Set E))) {x : E} (hx : x ≠ 0) :
    (Convex.radialFun (K : Set E) x)⁻¹ - (Convex.radialFun (L : Set E) (-x))⁻¹ = ⟪v, x⟫ :=
  (polarBody_eq_vadd_neg_iff_forall_inv_radialFun_sub hK hL v).mp h x hx

end InnerSupportTranslate

/-! ### Polar duality between central sections and orthogonal projections -/

section CentralSection

/-- If $0 \in \mathrm{int}(K)$ in a real topological vector space $V$, then for every linear
subspace $H \subseteq V$, the origin lies in the relative interior of the central section
$H.\mathrm{subtype}^{-1}(K)$. -/
theorem zero_mem_interior_preimage_subtype {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    [Module ℝ V] (H : Submodule ℝ V) {K : ConvexBody V} (hK : (0 : V) ∈ interior (K : Set V)) :
    (0 : H) ∈ interior (H.subtype ⁻¹' (K : Set V)) :=
  preimage_interior_subset_interior_preimage continuous_subtypeVal hK

end CentralSection

end ConvexBody

namespace InnerProductSpace

section SectionProjectionDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a subspace $H$ admitting an orthogonal projection, the one-sided polar inside $H$ of the
projected polar body $P_H(K^\circ)$ equals the central section $H.\mathrm{subtype}^{-1}(K)$. -/
theorem oneSidedPolar_image_orthogonalProjection (H : Submodule ℝ E) [H.HasOrthogonalProjection]
    (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    oneSidedPolar (H.orthogonalProjectionOnto '' (K.polarBody hK : Set E)) =
      H.subtype ⁻¹' (K : Set E) := by
  ext x
  rw [mem_oneSidedPolar, mem_preimage, Submodule.coe_subtype]
  calc (∀ z ∈ H.orthogonalProjectionOnto '' (K.polarBody hK : Set E), ⟪z, x⟫ ≤ 1)
      ↔ ∀ y ∈ K.polarBody hK, ⟪H.orthogonalProjectionOnto y, x⟫ ≤ 1 := by
        simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        rfl
    _ ↔ ∀ y ∈ K.polarBody hK, ⟪y, (x : E)⟫ ≤ 1 := by
        refine forall₂_congr fun y _ ↦ ?_
        rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    _ ↔ (x : E) ∈ oneSidedPolar (K.polarBody hK : Set E) := mem_oneSidedPolar.symm
    _ ↔ (x : E) ∈ (K : Set E) := by rw [K.oneSidedPolar_polarBody hK]

/-- **Polar Duality Between Central Sections and Orthogonal Projections**: for any subspace $H$
admitting an orthogonal projection and any convex body $K$ with $0 \in \mathrm{int}(K)$, the
one-sided polar inside $H$ of the central section $H.\mathrm{subtype}^{-1}(K)$ equals the
orthogonal projection $P_H(K^\circ)$. -/
theorem oneSidedPolar_preimage_subtype_eq_image_orthogonalProjection (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    oneSidedPolar (H.subtype ⁻¹' (K : Set E)) =
      H.orthogonalProjectionOnto '' (K.polarBody hK : Set E) := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  set S : Set H := H.orthogonalProjectionOnto '' (K.polarBody hK : Set E)
  have hS_closed : IsClosed S :=
    ((K.polarBody hK).isCompact.image H.orthogonalProjectionOnto.continuous).isClosed
  have hS_conv : Convex ℝ S :=
    (K.polarBody hK).convex.linear_image H.orthogonalProjectionOnto.toLinearMap
  have h0S : (0 : H) ∈ S := ⟨0, K.zero_mem_polarBody hK, map_zero _⟩
  rw [← oneSidedPolar_image_orthogonalProjection H K hK]
  exact oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hS_closed hS_conv h0S

/-- Ambient `Submodule.starProjection` form of polar duality between central sections and
orthogonal projections: embedding $(H.\mathrm{subtype}^{-1}(K))^{\circ_H}$ into $E$ yields
$H.\mathrm{starProjection}(K^\circ)$. -/
theorem image_coe_oneSidedPolar_preimage_subtype_eq_image_starProjection (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E)) :
    ((↑) : H → E) '' oneSidedPolar (H.subtype ⁻¹' (K : Set E)) =
      H.starProjection '' (K.polarBody hK : Set E) := by
  rw [oneSidedPolar_preimage_subtype_eq_image_orthogonalProjection H K hK, image_image]
  rfl

end SectionProjectionDuality

end InnerProductSpace

namespace ConvexBody

section SectionProjectionCongruence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma image_coe_preimage_subtype (H : Submodule ℝ E) (S : Set E) :
    ((↑) : H → E) '' (H.subtype ⁻¹' S) = S ∩ (H : Set E) := by
  ext y
  simp only [mem_image, mem_preimage, Submodule.coe_subtype, mem_inter_iff, SetLike.mem_coe]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hx, x.property⟩, fun ⟨hyS, hyH⟩ ↦ ⟨⟨y, hyH⟩, hyS, rfl⟩⟩

/-- **Congruence Transfer Between Projections of Polars and Central Sections**: for any subspace
$H$ admitting an orthogonal projection, origin-interior convex bodies $K, L$, and linear isometry
$\varphi : H \simeq_{\mathrm{li}} H$, $\varphi(P_H(K^\circ)) = P_H(L^\circ)$ if and only if
$\varphi(K \cap H) = L \cap H$ (viewed inside $H$). -/
theorem orthogonalProjection_image_polarBody_eq_iff_section_image_eq (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E))
    (φ : H ≃ₗᵢ[ℝ] H) :
    φ '' (H.orthogonalProjectionOnto '' (K.polarBody hK : Set E)) =
        H.orthogonalProjectionOnto '' (L.polarBody hL : Set E) ↔
      φ '' (H.subtype ⁻¹' (K : Set E)) = H.subtype ⁻¹' (L : Set E) := by
  have := K.finiteDimensional_of_zero_mem_interior hK
  rw [← InnerProductSpace.oneSidedPolar_preimage_subtype_eq_image_orthogonalProjection H K hK,
    ← InnerProductSpace.oneSidedPolar_preimage_subtype_eq_image_orthogonalProjection H L hL,
    ← InnerProductSpace.oneSidedPolar_image_linearIsometryEquiv φ]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hbi := congrArg InnerProductSpace.oneSidedPolar h
  have hA_cl : IsClosed (H.subtype ⁻¹' (K : Set E)) := K.isClosed.preimage continuous_subtypeVal
  have hA_conv : Convex ℝ (H.subtype ⁻¹' (K : Set E)) := K.convex.linear_preimage H.subtype
  have hφA_cl : IsClosed (φ '' (H.subtype ⁻¹' (K : Set E))) :=
    (φ.toHomeomorph.isClosed_image).mpr hA_cl
  have hφA_conv : Convex ℝ (φ '' (H.subtype ⁻¹' (K : Set E))) :=
    hA_conv.linear_image φ.toLinearMap
  have h0φA : (0 : H) ∈ φ '' (H.subtype ⁻¹' (K : Set E)) :=
    ⟨0, interior_subset (zero_mem_interior_preimage_subtype H hK), map_zero φ⟩
  have hB_cl : IsClosed (H.subtype ⁻¹' (L : Set E)) := L.isClosed.preimage continuous_subtypeVal
  have hB_conv : Convex ℝ (H.subtype ⁻¹' (L : Set E)) := L.convex.linear_preimage H.subtype
  have h0B : (0 : H) ∈ H.subtype ⁻¹' (L : Set E) :=
    interior_subset (zero_mem_interior_preimage_subtype H hL)
  rwa [InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hφA_cl hφA_conv h0φA,
    InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hB_cl hB_conv h0B] at hbi

/-- Ambient `Subtype.val` form of congruence transfer between projected polar bodies and central
sections for an intrinsic linear isometry $\varphi : H \simeq_{\mathrm{li}} H$. -/
theorem image_coe_orthogonalProjection_image_polarBody_eq_iff_section_eq (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E))
    (φ : H ≃ₗᵢ[ℝ] H) :
    ((↑) : H → E) '' (φ '' (H.orthogonalProjectionOnto '' (K.polarBody hK : Set E))) =
        H.starProjection '' (L.polarBody hL : Set E) ↔
      ((↑) : H → E) '' (φ '' (H.subtype ⁻¹' (K : Set E))) = (L : Set E) ∩ (H : Set E) := by
  have hL_proj : H.starProjection '' (L.polarBody hL : Set E) =
      ((↑) : H → E) '' (H.orthogonalProjectionOnto '' (L.polarBody hL : Set E)) := by
    rw [image_image]; rfl
  rw [hL_proj, ← image_coe_preimage_subtype H (L : Set E),
    Set.image_eq_image Subtype.val_injective, Set.image_eq_image Subtype.val_injective]
  exact orthogonalProjection_image_polarBody_eq_iff_section_image_eq H hK hL φ

/-- Ambient congruence transfer for an ambient linear isometry $\Phi : E \simeq_{\mathrm{li}} E$
preserving the subspace $H$ (`H.map Φ.toLinearMap = H`):
$\Phi(P_H(K^\circ)) = P_H(L^\circ) \iff \Phi(K \cap H) = L \cap H$. -/
theorem starProjection_image_polarBody_eq_iff_inter_eq (H : Submodule ℝ E)
    [H.HasOrthogonalProjection] {K L : ConvexBody E}
    (hK : (0 : E) ∈ interior (K : Set E)) (hL : (0 : E) ∈ interior (L : Set E))
    (Φ : E ≃ₗᵢ[ℝ] E) (hΦ : H.map Φ.toLinearMap = H) :
    Φ '' (H.starProjection '' (K.polarBody hK : Set E)) =
        H.starProjection '' (L.polarBody hL : Set E) ↔
      Φ '' ((K : Set E) ∩ (H : Set E)) = (L : Set E) ∩ (H : Set E) := by
  have hmem_fwd : ∀ x : H, Φ x ∈ H := fun x ↦ by
    have hx : Φ x ∈ H.map Φ.toLinearMap := ⟨x.val, x.property, rfl⟩
    rwa [hΦ] at hx
  have hmem_symm : ∀ y : H, Φ.symm y ∈ H := fun y ↦ by
    have hy : (y : E) ∈ H.map Φ.toLinearMap := by rw [hΦ]; exact y.property
    rcases hy with ⟨x, hx, hxy⟩
    have : Φ.symm y = x := by rw [← hxy]; exact Φ.symm_apply_apply x
    rwa [this]
  let φ : H ≃ₗᵢ[ℝ] H :=
    { toFun := fun x ↦ ⟨Φ x, hmem_fwd x⟩
      invFun := fun y ↦ ⟨Φ.symm y, hmem_symm y⟩
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y)
      map_add' := fun x y ↦ Subtype.ext (map_add Φ (x : E) (y : E))
      map_smul' := fun c x ↦ Subtype.ext (map_smul Φ c (x : E))
      norm_map' := fun x ↦ Φ.norm_map x }
  have hcomm : ∀ S : Set H, ((↑) : H → E) '' (φ '' S) = Φ '' (((↑) : H → E) '' S) := fun S ↦ by
    rw [image_image, image_image]; rfl
  have hK_proj : Φ '' (H.starProjection '' (K.polarBody hK : Set E)) =
      ((↑) : H → E) '' (φ '' (H.orthogonalProjectionOnto '' (K.polarBody hK : Set E))) := by
    rw [hcomm, image_image, image_image, image_image]; rfl
  have hK_sec : Φ '' ((K : Set E) ∩ (H : Set E)) =
      ((↑) : H → E) '' (φ '' (H.subtype ⁻¹' (K : Set E))) := by
    rw [hcomm, image_coe_preimage_subtype]
  rw [hK_proj, hK_sec]
  exact image_coe_orthogonalProjection_image_polarBody_eq_iff_section_eq H hK hL φ

end SectionProjectionCongruence

end ConvexBody

/-! ### Reflection determinant, `SO(E)` criterion, and symmetric-operator invariance -/

namespace Submodule

section ReflectionDet

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In a finite-dimensional inner product space, the determinant of the orthogonal reflection across
a subspace $W$ is $(-1)^{\dim E - \dim W}$. -/
theorem det_reflection_eq_neg_one_pow_sub [FiniteDimensional 𝕜 E] (W : Submodule 𝕜 E) :
    LinearMap.det W.reflection.toLinearMap =
      (-1 : 𝕜) ^ (Module.finrank 𝕜 E - Module.finrank 𝕜 W) := by
  have hdim := W.finrank_add_finrank_orthogonal
  have hsub : Module.finrank 𝕜 Wᗮ = Module.finrank 𝕜 E - Module.finrank 𝕜 W := by omega
  rw [W.det_reflection, hsub]

/-- The orthogonal reflection across a subspace $W$ admitting an orthogonal projection, bundled as
an element of the unitary group `unitary (E →L[𝕜] E)`. -/
@[expose] noncomputable def reflectionUnitary [CompleteSpace E] (W : Submodule 𝕜 E)
    [W.HasOrthogonalProjection] : unitary (E →L[𝕜] E) :=
  ⟨(W.reflection : E →L[𝕜] E), W.reflection_mem_unitary⟩

/-- Definitional unfolding of `Submodule.reflectionUnitary`. -/
theorem reflectionUnitary_def [CompleteSpace E] (W : Submodule 𝕜 E) [W.HasOrthogonalProjection] :
    W.reflectionUnitary = ⟨(W.reflection : E →L[𝕜] E), W.reflection_mem_unitary⟩ := rfl

/-- The underlying bounded operator of `W.reflectionUnitary` is `W.reflection`. -/
@[simp, grind =]
theorem coe_reflectionUnitary [CompleteSpace E] (W : Submodule 𝕜 E) [W.HasOrthogonalProjection] :
    (W.reflectionUnitary : E →L[𝕜] E) = (W.reflection : E →L[𝕜] E) := rfl

/-- The determinant of `W.reflectionUnitary` equals $(-1)^{\dim E - \dim W}$. -/
theorem det_reflectionUnitary [CompleteSpace E] [FiniteDimensional 𝕜 E] (W : Submodule 𝕜 E) :
    (W.reflectionUnitary : E →L[𝕜] E).det =
      (-1 : 𝕜) ^ (Module.finrank 𝕜 E - Module.finrank 𝕜 W) := by
  rw [coe_reflectionUnitary, ContinuousLinearMap.det]
  exact W.det_reflection_eq_neg_one_pow_sub

end ReflectionDet

section SpecialOrthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a finite-dimensional real inner product space $E$, the reflection across a subspace $W$ lies
in the special orthogonal group `TauCeti.specialOrthogonalGroup E` if and only if its codimension
$\dim E - \dim W$ is even. -/
theorem reflection_mem_specialOrthogonalGroup_iff [FiniteDimensional ℝ E] (W : Submodule ℝ E) :
    W.reflectionUnitary ∈ TauCeti.specialOrthogonalGroup E ↔
      Even (Module.finrank ℝ E - Module.finrank ℝ W) := by
  rw [TauCeti.mem_specialOrthogonalGroup_iff, W.det_reflectionUnitary]
  exact neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)

end SpecialOrthogonal

end Submodule

namespace LinearMap

namespace IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- If $T$ is a symmetric linear operator leaving a subspace $W$ invariant, then $T$ also leaves
the orthogonal complement $W^\perp$ invariant. -/
theorem mapsTo_orthogonal {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {W : Submodule 𝕜 E}
    (hW : ∀ x ∈ W, T x ∈ W) {z : E} (hz : z ∈ Wᗮ) : T z ∈ Wᗮ := by
  rw [Submodule.mem_orthogonal] at hz ⊢
  intro w hw
  rw [← hT w z]
  exact hz (T w) (hW w hw)

/-- A symmetric linear operator leaving a subspace $W$ invariant commutes with the orthogonal
projection `W.starProjection`. -/
theorem map_starProjection_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {W : Submodule 𝕜 E}
    [W.HasOrthogonalProjection] (hW : ∀ x ∈ W, T x ∈ W) (x : E) :
    T (W.starProjection x) = W.starProjection (T x) := by
  have hp : W.starProjection x ∈ W := W.starProjection_apply_mem x
  have hq : Wᗮ.starProjection x ∈ Wᗮ := Wᗮ.starProjection_apply_mem x
  have hdecomp : T x = T (W.starProjection x) + T (Wᗮ.starProjection x) := by
    rw [← map_add, W.starProjection_add_starProjection_orthogonal x]
  exact (Submodule.eq_starProjection_of_mem_orthogonal' (hW _ hp)
    (hT.mapsTo_orthogonal hW hq) hdecomp).symm

/-- A symmetric linear operator leaving a subspace $W$ invariant commutes with the orthogonal
reflection `W.reflection`. -/
theorem map_reflection_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {W : Submodule 𝕜 E}
    [W.HasOrthogonalProjection] (hW : ∀ x ∈ W, T x ∈ W) (x : E) :
    T (W.reflection x) = W.reflection (T x) := by
  rw [Submodule.reflection_apply, map_sub, map_nsmul, hT.map_starProjection_eq hW x,
    ← Submodule.reflection_apply]

/-- For a symmetric linear operator $T$ leaving a subspace $W$ invariant, the associated quadratic
form $x \mapsto \langle T x, x \rangle$ is invariant under the orthogonal reflection across $W$. -/
theorem inner_reflection_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {W : Submodule 𝕜 E}
    [W.HasOrthogonalProjection] (hW : ∀ x ∈ W, T x ∈ W) (x : E) :
    inner 𝕜 (T (W.reflection x)) (W.reflection x) = inner 𝕜 (T x) x := by
  rw [hT.map_reflection_eq hW x, W.reflection.inner_map_map]

end IsSymmetric

end LinearMap

/-! ### Nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` -/

namespace ConvexBody

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: for the closed unit ball $B = \overline{B}(0,1)$
and $e_0 = (1, 0)$, the radial function and the polar body's inner support function both equal `1`.
-/
theorem radialFun_unitBall_euclideanFinTwo :
    let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    Convex.radialFun (B : Set (EuclideanSpace ℝ (Fin 2))) e₀ = 1 ∧
      (B.polarBody (zero_mem_interior_closedBall zero_lt_one)).innerSupportFun e₀ = 1 := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have hrad : Convex.radialFun (B : Set (EuclideanSpace ℝ (Fin 2))) e₀ = 1 := by
    rw [coe_closedBall]
    exact Convex.radialFun_closedBall zero_le_one he₀_norm
  refine ⟨hrad, ?_⟩
  rw [B.innerSupportFun_polarBody_eq_inv_radialFun
    (zero_mem_interior_closedBall zero_lt_one) he₀_ne, hrad, inv_one]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: polar duality between the central section and
orthogonal projection of the closed unit ball along $H = \mathbb{R} e_0$, together with explicit
membership of $e_0$ and non-membership of $2 e_0$. -/
theorem starProjection_polarBody_unitBall_axis_euclideanFinTwo :
    let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
    let hB := zero_mem_interior_closedBall (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
    ((↑) : H → EuclideanSpace ℝ (Fin 2)) ''
        InnerProductSpace.oneSidedPolar (H.subtype ⁻¹' (B : Set _)) =
        H.starProjection '' (B.polarBody hB : Set _) ∧
      e₀ ∈ H.starProjection '' (B.polarBody hB : Set _) ∧
      (2 : ℝ) • e₀ ∉ H.starProjection '' (B.polarBody hB : Set _) := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
  let hB := zero_mem_interior_closedBall (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  have hpol : (B.polarBody hB : Set (EuclideanSpace ℝ (Fin 2))) = Metric.closedBall 0 1 := by
    rw [coe_polarBody, coe_closedBall, InnerProductSpace.oneSidedPolar_closedBall zero_lt_one,
      inv_one]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  refine ⟨InnerProductSpace.image_coe_oneSidedPolar_preimage_subtype_eq_image_starProjection
      H B hB,
    ⟨e₀, by rw [hpol, mem_closedBall_zero_iff, he₀_norm],
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self _)⟩, ?_⟩
  rintro ⟨y, hy, hy_eq⟩
  rw [hpol, mem_closedBall_zero_iff] at hy
  have hnorm_le : ‖(2 : ℝ) • e₀‖ ≤ 1 :=
    hy_eq ▸ (H.norm_starProjection_apply_le y).trans hy
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀_norm, mul_one] at hnorm_le
  norm_num at hnorm_le

end Witnesses

end ConvexBody

namespace Submodule

section Witnesses

private lemma single_zero_ne_zero_finTwo :
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  norm_num at h0

/-- Negative $\mathrm{SO}(2)$ witness: reflection across the coordinate line $\mathbb{R} e_0$ in
`EuclideanSpace ℝ (Fin 2)` has determinant `-1`. -/
theorem det_reflection_axis_euclideanFinTwo :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single (0 : Fin 2) 1
    LinearMap.det W.reflection.toLinearMap = -1 := by
  dsimp only
  rw [Submodule.det_reflection_eq_neg_one_pow_sub, finrank_euclideanSpace_fin,
    finrank_span_singleton single_zero_ne_zero_finTwo]
  norm_num

/-- Negative $\mathrm{SO}(2)$ witness: reflection across the coordinate line $\mathbb{R} e_0$ in
`EuclideanSpace ℝ (Fin 2)` does not belong to `TauCeti.specialOrthogonalGroup`. -/
theorem reflectionUnitary_axis_notMem_specialOrthogonalGroup_euclideanFinTwo :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single (0 : Fin 2) 1
    W.reflectionUnitary ∉ TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)) := by
  dsimp only
  rw [Submodule.reflection_mem_specialOrthogonalGroup_iff, finrank_euclideanSpace_fin,
    finrank_span_singleton single_zero_ne_zero_finTwo]
  decide

/-- Positive $\mathrm{SO}(2)$ witness: origin reflection (`⊥.reflection`, i.e., `-id`) in
`EuclideanSpace ℝ (Fin 2)` has determinant `1`. -/
theorem det_reflection_bot_euclideanFinTwo :
    LinearMap.det (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).reflection.toLinearMap = 1 := by
  rw [Submodule.det_reflection_eq_neg_one_pow_sub, finrank_euclideanSpace_fin, finrank_bot]
  norm_num

/-- Positive $\mathrm{SO}(2)$ witness: origin reflection (`⊥.reflection`) in
`EuclideanSpace ℝ (Fin 2)` belongs to `TauCeti.specialOrthogonalGroup`. -/
theorem reflectionUnitary_bot_mem_specialOrthogonalGroup_euclideanFinTwo :
    (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).reflectionUnitary ∈
      TauCeti.specialOrthogonalGroup (EuclideanSpace ℝ (Fin 2)) := by
  rw [Submodule.reflection_mem_specialOrthogonalGroup_iff, finrank_euclideanSpace_fin, finrank_bot]
  decide

end Witnesses

end Submodule

namespace LinearMap

section Witnesses

/-- Negative sharpness witness for `LinearMap.IsSymmetric.map_reflection_eq`: on
`EuclideanSpace ℝ (Fin 2)`, the horizontal shear $(x_0, x_1) \mapsto (x_0 + x_1, x_1)$ leaves the
coordinate line $W = \mathbb{R} e_0$ invariant, is not symmetric, and fails to commute with
`W.reflection`. -/
theorem exists_not_commute_reflection_of_invariant_euclideanFinTwo :
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single (0 : Fin 2) 1
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ x ∈ W, T x ∈ W) ∧ ¬ T.IsSymmetric ∧
        ∃ x : EuclideanSpace ℝ (Fin 2), T (W.reflection x) ≠ W.reflection (T x) := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ EuclideanSpace.single (0 : Fin 2) 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0 + x 1, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }
  have hTe₁ : T e₁ = e₀ + e₁ := by ext i; fin_cases i <;> simp [T, e₀, e₁]
  refine ⟨T, ?_, ?_, e₁, ?_⟩
  · intro x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    have hTx : T (c • e₀) = c • e₀ := by ext i; fin_cases i <;> simp [T, e₀]
    rw [hTx]
    exact Submodule.smul_mem W c (Submodule.mem_span_singleton_self _)
  · intro hsym
    have h := hsym e₀ e₁
    have hTe₀ : T e₀ = e₀ := by ext i; fin_cases i <;> simp [T, e₀]
    rw [hTe₀, hTe₁, inner_add_right, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left] at h
    norm_num [e₀, e₁] at h
  · intro hcomm
    have hre₁ : W.reflection e₁ = -e₁ := by
      ext j
      rw [EuclideanSpace.reflection_singleton_single_apply]
      fin_cases j <;> simp [e₁]
    rw [hre₁, map_neg, hTe₁, map_add,
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _),
      hre₁] at hcomm
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcomm
    norm_num [e₀, e₁] at h0

end Witnesses

end LinearMap

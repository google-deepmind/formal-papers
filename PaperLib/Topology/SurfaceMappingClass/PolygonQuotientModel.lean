module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicRealization
public import PaperLib.Topology.SurfaceMappingClass.PolygonDisk
public import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.SidePairing.Identification

import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Disk
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.Convex.Sides
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Homeomorph.Quotient

/-!
# Polygonal Disk Boundary Homeomorphism and `PolygonQuotient` Model

This module constructs an explicit homeomorphism
`regularSurfacePolygonHomeomorphClosedBall` from `closedBall (0 : ℂ) 1` onto
`(regularSurfacePolygon hg).carrier` carrying each standard boundary arc `polygonArc (4 * g) k t`
at constant hyperbolic speed onto side `k` (`regularSurfaceSideParam hg k t`) compatibly with
`regularSurfaceSidePairing hg`, yielding the topological identification
`polygonQuotientOrientableHomeomorphHyperbolicSurface` between
`PolygonQuotient (orientableWord g)` and `HyperbolicSurface hg`.
-/

public section

noncomputable section

open Metric MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

section PolygonalDiskModel

/-- An isometry `g ∈ PSL(2, ℝ)` sending `A ↦ D` and `B ↦ C` (with `A ≠ B`) reverses the unit-speed
geodesic segment from `A` to `B` onto the unit-speed geodesic segment from `C` to `D`. -/
private theorem smul_geodesicLine_geodesicBetween_rev {g : PSL(2, ℝ)} {A B C D : ℍ}
    (hAB : A ≠ B) (hAD : g • A = D) (hBC : g • B = C) (s : ℝ) :
    g • geodesicLine (geodesicBetween A B) s =
      geodesicLine (geodesicBetween C D) (dist C D - s) := by
  have hdist : dist C D = dist A B := by
    rw [← hBC, ← hAD, (isometry_smul ℍ g).dist_eq, dist_comm]
  set k₁ := g * geodesicBetween A B
  set k₂ := geodesicBetween C D * ((dilation (dist C D) : SL(2, ℝ)) : PSL(2, ℝ)) * pslS
  have hk0 : geodesicLine k₁ 0 = geodesicLine k₂ 0 := by
    dsimp [k₁, k₂]
    rw [← smul_geodesicLine, geodesicLine_geodesicBetween_zero, hAD,
      geodesicLine_mul_pslS, neg_zero, geodesicLine_mul_dilation, add_zero,
      geodesicLine_geodesicBetween_dist]
  have hkd : geodesicLine k₁ (dist A B) = geodesicLine k₂ (dist A B) := by
    dsimp [k₁, k₂]
    rw [← smul_geodesicLine, geodesicLine_geodesicBetween_dist, hBC,
      geodesicLine_mul_pslS, geodesicLine_mul_dilation, hdist, add_neg_cancel,
      geodesicLine_geodesicBetween_zero]
  have heq : k₁ = k₂ := by
    have hfix0 : (k₂⁻¹ * k₁) • geodesicLine 1 0 = geodesicLine 1 0 := by
      rw [mul_smul, smul_geodesicLine, mul_one, hk0, smul_geodesicLine, inv_mul_cancel]
    have hfixd : (k₂⁻¹ * k₁) • geodesicLine 1 (dist A B) = geodesicLine 1 (dist A B) := by
      rw [mul_smul, smul_geodesicLine, mul_one, hkd, smul_geodesicLine, inv_mul_cancel]
    have hne : geodesicLine 1 0 ≠ geodesicLine 1 (dist A B) := fun h ↦
      (dist_pos.2 hAB).ne' (geodesicLine_injective 1 h).symm
    exact (eq_of_inv_mul_eq_one
      (Matrix.ProjectiveSpecialLinearGroup.eq_one_of_smul_eq_self_of_smul_eq_self hfix0 hfixd
        hne.symm)).symm
  calc
    g • geodesicLine (geodesicBetween A B) s = geodesicLine k₁ s :=
      smul_geodesicLine g (geodesicBetween A B) s
    _ = geodesicLine k₂ s := by rw [heq]
    _ = geodesicLine (geodesicBetween C D) (dist C D - s) := by
      dsimp [k₂]
      rw [geodesicLine_mul_pslS, geodesicLine_mul_dilation, sub_eq_add_neg]

/-- Constant-speed hyperbolic side length of `regularSurfacePolygon hg`. -/
def regularSurfaceSideLen {g : ℕ} [NeZero g] (hg : 2 ≤ g) : ℝ :=
  dist ((regularSurfacePolygon hg).vertex 0) ((regularSurfacePolygon hg).vertex 1)

/-- Definitional unfolding of `regularSurfaceSideLen`. -/
theorem regularSurfaceSideLen_def {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    regularSurfaceSideLen hg =
      dist ((regularSurfacePolygon hg).vertex 0) ((regularSurfacePolygon hg).vertex 1) := by rfl

/-- Every side of `regularSurfacePolygon hg` has length `regularSurfaceSideLen hg`. -/
theorem regularSurfacePolygon_dist_side {g : ℕ} [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g)) :
    dist ((regularSurfacePolygon hg).vertex k) ((regularSurfacePolygon hg).vertex (k + 1)) =
      regularSurfaceSideLen hg := by
  rw [regularSurfaceSideLen_def, regularSurfacePolygon_def]
  exact regularPolygon_dist_side (by omega) k

/-- The side length of `regularSurfacePolygon hg` is strictly positive. -/
theorem regularSurfaceSideLen_pos {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    0 < regularSurfaceSideLen hg := by
  simpa only [regularSurfaceSideLen_def, zero_add] using
    dist_pos.2 ((regularSurfacePolygon hg).vertex_ne_vertex_add_one 0)

private theorem geodesicSegment_eq_image_geodesicBetween (A B : ℍ) :
    geodesicSegment A B = geodesicLine (geodesicBetween A B) '' Icc 0 (dist A B) := by
  have h := geodesicSegment_geodesicLine (g := geodesicBetween A B) (s := 0) (t := dist A B)
  rwa [geodesicLine_geodesicBetween_zero, geodesicLine_geodesicBetween_dist,
    Set.uIcc_of_le dist_nonneg] at h

/-- Constant-speed geodesic parametrization of side `k` of `regularSurfacePolygon hg` on `[0, 1]`,
running from `vertex k` (`t = 0`) to `vertex (k + 1)` (`t = 1`). -/
def regularSurfaceSideParam {g : ℕ} [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g))
    (t : Icc (0 : ℝ) 1) : (regularSurfacePolygon hg).carrier :=
  ⟨geodesicLine
      (geodesicBetween ((regularSurfacePolygon hg).vertex k)
        ((regularSurfacePolygon hg).vertex (k + 1)))
      ((t : ℝ) * regularSurfaceSideLen hg), by
    set P := regularSurfacePolygon hg
    have hmem : geodesicLine (geodesicBetween (P.vertex k) (P.vertex (k + 1)))
        ((t : ℝ) * regularSurfaceSideLen hg) ∈ P.side k := by
      rw [← CompactConvexPolygon.side_toConvexPolygon, ConvexPolygon.side_def,
        CompactConvexPolygon.vertex_toConvexPolygon, CompactConvexPolygon.vertex_toConvexPolygon,
        extGeodesicSegment_inl_inl, geodesicSegment_eq_image_geodesicBetween,
        regularSurfacePolygon_dist_side hg k]
      exact ⟨(t : ℝ) * regularSurfaceSideLen hg,
        ⟨mul_nonneg t.property.1 (regularSurfaceSideLen_pos hg).le,
          (mul_le_of_le_one_left (regularSurfaceSideLen_pos hg).le t.property.2)⟩, rfl⟩
    rw [← CompactConvexPolygon.carrier_toConvexPolygon]
    exact P.toConvexPolygon.side_subset_carrier k
      (CompactConvexPolygon.side_toConvexPolygon P k ▸ hmem)⟩

/-- Value of `regularSurfaceSideParam` in `ℍ`. -/
theorem coe_regularSurfaceSideParam {g : ℕ} [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g))
    (t : Icc (0 : ℝ) 1) :
    (regularSurfaceSideParam hg k t : ℍ) =
      geodesicLine
        (geodesicBetween ((regularSurfacePolygon hg).vertex k)
          ((regularSurfacePolygon hg).vertex (k + 1)))
        ((t : ℝ) * regularSurfaceSideLen hg) := by rfl

/-- `regularSurfaceSideParam hg k t` lies on side `k` of `regularSurfacePolygon hg`. -/
theorem regularSurfaceSideParam_mem_side {g : ℕ} [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g))
    (t : Icc (0 : ℝ) 1) :
    (regularSurfaceSideParam hg k t : ℍ) ∈ (regularSurfacePolygon hg).side k := by
  rw [coe_regularSurfaceSideParam, ← CompactConvexPolygon.side_toConvexPolygon,
    ConvexPolygon.side_def, CompactConvexPolygon.vertex_toConvexPolygon,
    CompactConvexPolygon.vertex_toConvexPolygon, extGeodesicSegment_inl_inl,
    geodesicSegment_eq_image_geodesicBetween, regularSurfacePolygon_dist_side hg k]
  exact ⟨(t : ℝ) * regularSurfaceSideLen hg,
    ⟨mul_nonneg t.property.1 (regularSurfaceSideLen_pos hg).le,
      mul_le_of_le_one_left (regularSurfaceSideLen_pos hg).le t.property.2⟩, rfl⟩

/-- At `t = 0`, `regularSurfaceSideParam hg k` equals `vertex k`. -/
@[simp]
theorem regularSurfaceSideParam_zero {g : ℕ} [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g)) :
    (regularSurfaceSideParam hg k ⟨0, le_rfl, zero_le_one⟩ : ℍ) =
      (regularSurfacePolygon hg).vertex k := by
  simp [coe_regularSurfaceSideParam, geodesicLine_geodesicBetween_zero]

/-- At `t = 1`, `regularSurfaceSideParam hg k` equals `vertex (k + 1)`. -/
@[simp]
theorem regularSurfaceSideParam_one {g : ℕ} [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g)) :
    (regularSurfaceSideParam hg k ⟨1, zero_le_one, le_rfl⟩ : ℍ) =
      (regularSurfacePolygon hg).vertex (k + 1) := by
  rw [coe_regularSurfaceSideParam, one_mul, ← regularSurfacePolygon_dist_side hg k,
    geodesicLine_geodesicBetween_dist]

/-- **Side-pairing compatibility**: the side-pairing map `σ.map k` sends
`regularSurfaceSideParam hg k t` to `regularSurfaceSideParam hg (commutatorPair g k) (flipUnit t)`.
-/
theorem regularSurfaceSideParam_map_smul {g : ℕ} [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g))
    (t : Icc (0 : ℝ) 1) :
    (regularSurfaceSidePairing hg).map k • (regularSurfaceSideParam hg k t : ℍ) =
      (regularSurfaceSideParam hg (commutatorPair g k)
        (Homeomorph.MappingClassGroup.flipUnit t) : ℍ) := by
  set P := regularSurfacePolygon hg
  set σ := regularSurfaceSidePairing hg
  have hv0 : σ.map k • P.vertex k = P.vertex (commutatorPair g k + 1) := by
    have h := σ.map_smul_vertex k
    simpa only [P, σ, CompactConvexPolygon.vertex_toConvexPolygon, Sum.smul_inl,
      regularSurfaceSidePairing_pair, Sum.inl.injEq] using h
  have hv1 : σ.map k • P.vertex (k + 1) = P.vertex (commutatorPair g k) := by
    have h := σ.map_smul_vertex_add_one k
    simpa only [P, σ, CompactConvexPolygon.vertex_toConvexPolygon, Sum.smul_inl,
      regularSurfaceSidePairing_pair, Sum.inl.injEq] using h
  rw [coe_regularSurfaceSideParam, coe_regularSurfaceSideParam,
    smul_geodesicLine_geodesicBetween_rev (P.vertex_ne_vertex_add_one k) hv0 hv1,
    regularSurfacePolygon_dist_side hg (commutatorPair g k),
    Homeomorph.MappingClassGroup.flipUnit_val]
  congr 1; ring

/-- The piecewise geodesic map `[0, 4g] → ∂P` gluing `regularSurfaceSideParam` on consecutive unit
intervals `[k, k + 1]`. -/
private def boundaryPieceFun {g : ℕ} [NeZero g] (hg : 2 ≤ g) (x : ℝ) :
    (regularSurfacePolygon hg).carrier :=
  if h0 : 0 ≤ x then
    if hlt : ⌊x⌋₊ < 4 * g then
      regularSurfaceSideParam hg ⟨⌊x⌋₊, hlt⟩
        ⟨x - (⌊x⌋₊ : ℝ), sub_nonneg.2 (Nat.floor_le h0),
          le_of_lt (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one x))⟩
    else
      regularSurfaceSideParam hg ⟨0, by have := NeZero.pos g; omega⟩ ⟨0, le_rfl, zero_le_one⟩
  else
    regularSurfaceSideParam hg ⟨0, by have := NeZero.pos g; omega⟩ ⟨0, le_rfl, zero_le_one⟩

private theorem boundaryPieceFun_eq_sideParam {g : ℕ} [NeZero g] (hg : 2 ≤ g) (k : Fin (4 * g))
    (t : Icc (0 : ℝ) 1) :
    boundaryPieceFun hg ((k : ℝ) + (t : ℝ)) = regularSurfaceSideParam hg k t := by
  have hk0 : 0 ≤ (k : ℝ) + (t : ℝ) := add_nonneg (Nat.cast_nonneg _) t.property.1
  have h1val : (1 : Fin (4 * g)).val = 1 := by
    change 1 % (4 * g) = 1; exact Nat.mod_eq_of_lt (by have := NeZero.pos g; omega)
  by_cases ht1 : (t : ℝ) = 1
  · have ht_eq : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext ht1
    subst ht_eq
    have hfl : ⌊(k : ℝ) + 1⌋₊ = k.val + 1 := by
      rw [show (k : ℝ) + 1 = ((k.val + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    by_cases hlast : k.val + 1 < 4 * g
    · have hfl_lt : ⌊(k : ℝ) + 1⌋₊ < 4 * g := hfl.symm ▸ hlast
      have hk0' : 0 ≤ (k : ℝ) + 1 := hk0
      apply Subtype.ext
      simp only [boundaryPieceFun, hk0', hfl_lt, ↓reduceDIte]
      have hsub : (k : ℝ) + 1 - (⌊(k : ℝ) + 1⌋₊ : ℝ) = 0 := by rw [hfl]; push_cast; ring
      have heq0 : (⟨(k : ℝ) + 1 - (⌊(k : ℝ) + 1⌋₊ : ℝ),
          sub_nonneg.2 (Nat.floor_le hk0'),
          le_of_lt (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _))⟩ : Icc (0 : ℝ) 1) =
          ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hsub
      rw [heq0, regularSurfaceSideParam_zero, regularSurfaceSideParam_one]
      congr 1; ext
      simp only [Fin.val_add, h1val, hfl, Nat.mod_eq_of_lt hlast]
    · have hkmax : k.val + 1 = 4 * g := by omega
      have hfl_nlt : ¬ ⌊(k : ℝ) + 1⌋₊ < 4 * g := by omega
      have hk0' : 0 ≤ (k : ℝ) + 1 := hk0
      apply Subtype.ext
      simp only [boundaryPieceFun, hk0', hfl_nlt, ↓reduceDIte]
      rw [regularSurfaceSideParam_zero, regularSurfaceSideParam_one]
      congr 1; ext
      simp only [Fin.val_add, h1val, hkmax, Nat.mod_self]
  · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
    have hfl : ⌊(k : ℝ) + (t : ℝ)⌋₊ = k.val := by
      rw [Nat.floor_eq_iff hk0]
      exact ⟨by linarith [t.property.1], by linarith⟩
    have hfl_lt : ⌊(k : ℝ) + (t : ℝ)⌋₊ < 4 * g := hfl.symm ▸ k.isLt
    simp only [boundaryPieceFun, hk0, hfl_lt, ↓reduceDIte]
    congr 1
    · exact Fin.ext hfl
    · exact Subtype.ext (by
        change (k : ℝ) + (t : ℝ) - (⌊(k : ℝ) + (t : ℝ)⌋₊ : ℝ) = (t : ℝ)
        rw [hfl]; ring)

private theorem continuousOn_boundaryPieceFun {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    ContinuousOn (boundaryPieceFun hg) (Icc (0 : ℝ) (4 * g : ℝ)) := by
  have hstep : ∀ k : Fin (4 * g),
      ContinuousOn (boundaryPieceFun hg) (Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k
    have hcont : Continuous fun x : ℝ ↦
        geodesicLine (geodesicBetween ((regularSurfacePolygon hg).vertex k)
          ((regularSurfacePolygon hg).vertex (k + 1))) ((x - (k : ℝ)) * regularSurfaceSideLen hg) :=
      (isometry_geodesicLine _).continuous.comp
        ((continuous_id.sub continuous_const).mul continuous_const)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk (hcont.comp continuous_subtypeVal |>.congr fun ⟨x, hx⟩ ↦ ?_) _
    have ht_mem : x - (k : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hx.1, by linarith [hx.2]⟩
    have h1 := boundaryPieceFun_eq_sideParam hg k ⟨x - (k : ℝ), ht_mem⟩
    have hx_eq : (k : ℝ) + (x - (k : ℝ)) = x := by ring
    rw [hx_eq] at h1
    exact (congrArg Subtype.val h1).symm
  have hcov : ∀ m : ℕ, m ≤ 4 * g →
      ContinuousOn (boundaryPieceFun hg) (Icc (0 : ℝ) (m : ℝ)) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.cast_zero, Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hstep ⟨m, hm⟩
      have hunion : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
          Icc (0 : ℝ) (m : ℝ) ∪ Icc (m : ℝ) ((m : ℝ) + 1) := by
        ext x; simp only [mem_Icc, mem_union, Nat.cast_add, Nat.cast_one]
        constructor
        · intro ⟨h0, hle⟩
          rcases le_total x (m : ℝ) with hx | hx
          · exact Or.inl ⟨h0, hx⟩
          · exact Or.inr ⟨hx, hle⟩
        · rintro (⟨h0, hx⟩ | ⟨hx, hle⟩)
          · exact ⟨h0, hx.trans (by linarith)⟩
          · exact ⟨(Nat.cast_nonneg m).trans hx, hle⟩
      rw [hunion]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  simpa using hcov (4 * g) le_rfl

private theorem boundaryPieceFun_period {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    boundaryPieceFun hg (0 + (4 * g : ℝ)) = boundaryPieceFun hg 0 := by
  rw [zero_add]
  have h1val : (1 : Fin (4 * g)).val = 1 := by
    change 1 % (4 * g) = 1; exact Nat.mod_eq_of_lt (by have := NeZero.pos g; omega)
  let kLast : Fin (4 * g) := ⟨4 * g - 1, by have := NeZero.pos g; omega⟩
  let kZero : Fin (4 * g) := ⟨0, by have := NeZero.pos g; omega⟩
  have h1 := boundaryPieceFun_eq_sideParam hg kLast ⟨1, zero_le_one, le_rfl⟩
  have h2 := boundaryPieceFun_eq_sideParam hg kZero ⟨0, le_rfl, zero_le_one⟩
  have hadd : (kLast : ℝ) + ((⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) : ℝ) = (4 * g : ℝ) := by
    have : 1 ≤ 4 * g := by have := NeZero.pos g; omega
    dsimp [kLast]; exact_mod_cast Nat.sub_add_cancel this
  have hzero : (kZero : ℝ) + ((⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) : ℝ) = 0 := by
    simp [kZero]
  calc
    boundaryPieceFun hg (4 * g : ℝ) =
        boundaryPieceFun hg ((kLast : ℝ) + ((⟨1, zero_le_one, le_rfl⟩ : Icc (0 : ℝ) 1) : ℝ)) := by
      rw [hadd]
    _ = regularSurfaceSideParam hg kLast ⟨1, zero_le_one, le_rfl⟩ := h1
    _ = regularSurfaceSideParam hg kZero ⟨0, le_rfl, zero_le_one⟩ := by
      apply Subtype.ext
      rw [regularSurfaceSideParam_one, regularSurfaceSideParam_zero]
      congr 1; ext
      simp only [kLast, kZero, Fin.val_add, h1val,
        Nat.sub_add_cancel (by have := NeZero.pos g; omega : 1 ≤ 4 * g), Nat.mod_self]
    _ = boundaryPieceFun hg ((kZero : ℝ) + ((⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) : ℝ)) :=
      h2.symm
    _ = boundaryPieceFun hg 0 := by rw [hzero]

/-- Boundary circle homeomorphism conjugating the standard `4g`-gon arc parametrization to
the boundary of `e₀ : P.carrier ≃ₜ closedBall 0 1`. -/
private def regularSurfaceBoundaryCircleHomeo {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    Circle ≃ₜ Circle := by
  have hT_pos : (0 : ℝ) < (4 * g : ℝ) := by have := NeZero.pos g; positivity
  have : Fact ((0 : ℝ) < (4 * g : ℝ)) := ⟨hT_pos⟩
  let e₀ : (regularSurfacePolygon hg).carrier ≃ₜ closedBall (0 : ℂ) 1 :=
    (regularSurfacePolygon hg).exists_homeomorph_closedBall.choose
  have he₀_bdy := (regularSurfacePolygon hg).exists_homeomorph_closedBall.choose_spec.2
  have hper := boundaryPieceFun_period hg
  let β_add : AddCircle (4 * g : ℝ) → (regularSurfacePolygon hg).carrier :=
    AddCircle.liftIco (4 * g : ℝ) 0 (boundaryPieceFun hg)
  have hβ_cont : Continuous β_add :=
    AddCircle.liftIco_continuous hper.symm
      (by simpa [zero_add] using continuousOn_boundaryPieceFun hg)
  let β : Circle → (regularSurfacePolygon hg).carrier :=
    β_add ∘ (AddCircle.homeomorphCircle hT_pos.ne').symm
  have hβ_mem_bdy : ∀ u : Circle, ∃ k : Fin (4 * g),
      (β u : ℍ) ∈ (regularSurfacePolygon hg).side k := by
    intro u
    set a := (AddCircle.homeomorphCircle hT_pos.ne').symm u
    set x : ℝ := (AddCircle.equivIco (4 * g : ℝ) 0 a).val
    have hx : x ∈ Ico (0 : ℝ) (0 + (4 * g : ℝ)) := (AddCircle.equivIco (4 * g : ℝ) 0 a).property
    have ha : (x : AddCircle (4 * g : ℝ)) = a := AddCircle.coe_equivIco
    have hx_lt : ⌊x⌋₊ < 4 * g := by
      have : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx.1
      have : (⌊x⌋₊ : ℝ) < (4 * g : ℝ) := lt_of_le_of_lt this (by simpa using hx.2)
      exact_mod_cast this
    have hval : β_add a = boundaryPieceFun hg x := by
      rw [← ha]; exact AddCircle.liftIco_coe_apply hx
    change ∃ k, (β_add a : ℍ) ∈ (regularSurfacePolygon hg).side k
    rw [hval]
    refine ⟨⟨⌊x⌋₊, hx_lt⟩, ?_⟩
    have hsub_mem : x - (⌊x⌋₊ : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (Nat.floor_le hx.1), le_of_lt (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one x))⟩
    have heq := boundaryPieceFun_eq_sideParam hg ⟨⌊x⌋₊, hx_lt⟩ ⟨x - (⌊x⌋₊ : ℝ), hsub_mem⟩
    have hsum : ((⟨⌊x⌋₊, hx_lt⟩ : Fin (4 * g)) : ℝ) + (x - (⌊x⌋₊ : ℝ)) = x := by
      simp [add_sub_cancel]
    rw [hsum] at heq
    rw [heq]
    exact regularSurfaceSideParam_mem_side hg _ _
  -- Build the induced circle self-map `ψFun : Circle → Circle` via `e₀ ∘ β`.
  let ψFun : Circle → Circle := fun u ↦
    ⟨(e₀ (β u) : ℂ), by
      have hm := (he₀_bdy (β u)).2 (hβ_mem_bdy u)
      simpa only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk] using hm⟩
  have hψ_cont : Continuous ψFun :=
    Continuous.subtype_mk
      (continuous_subtypeVal.comp (e₀.continuous.comp
        (hβ_cont.comp (AddCircle.homeomorphCircle hT_pos.ne').symm.continuous))) _
  have hβ_inj : Function.Injective β := by
    intro u₁ u₂ hu
    apply (AddCircle.homeomorphCircle hT_pos.ne').symm.injective
    set a₁ := (AddCircle.homeomorphCircle hT_pos.ne').symm u₁
    set a₂ := (AddCircle.homeomorphCircle hT_pos.ne').symm u₂
    set x₁ : ℝ := (AddCircle.equivIco (4 * g : ℝ) 0 a₁).val
    have hx₁ : x₁ ∈ Ico (0 : ℝ) (0 + (4 * g : ℝ)) := (AddCircle.equivIco (4 * g : ℝ) 0 a₁).property
    have ha₁ : (x₁ : AddCircle (4 * g : ℝ)) = a₁ := AddCircle.coe_equivIco
    set x₂ : ℝ := (AddCircle.equivIco (4 * g : ℝ) 0 a₂).val
    have hx₂ : x₂ ∈ Ico (0 : ℝ) (0 + (4 * g : ℝ)) := (AddCircle.equivIco (4 * g : ℝ) 0 a₂).property
    have ha₂ : (x₂ : AddCircle (4 * g : ℝ)) = a₂ := AddCircle.coe_equivIco
    change β_add a₁ = β_add a₂ at hu
    dsimp only [β_add] at hu
    rw [← ha₁, ← ha₂, AddCircle.liftIco_coe_apply hx₁, AddCircle.liftIco_coe_apply hx₂] at hu
    have hk₁ : ⌊x₁⌋₊ < 4 * g := by
      have : (⌊x₁⌋₊ : ℝ) < (4 * g : ℝ) := lt_of_le_of_lt (Nat.floor_le hx₁.1) (by simpa using hx₁.2)
      exact_mod_cast this
    have hk₂ : ⌊x₂⌋₊ < 4 * g := by
      have : (⌊x₂⌋₊ : ℝ) < (4 * g : ℝ) := lt_of_le_of_lt (Nat.floor_le hx₂.1) (by simpa using hx₂.2)
      exact_mod_cast this
    set k₁ : Fin (4 * g) := ⟨⌊x₁⌋₊, hk₁⟩
    set k₂ : Fin (4 * g) := ⟨⌊x₂⌋₊, hk₂⟩
    set t₁ : Icc (0 : ℝ) 1 := ⟨x₁ - (k₁ : ℝ), sub_nonneg.2 (Nat.floor_le hx₁.1),
      le_of_lt (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one x₁))⟩
    set t₂ : Icc (0 : ℝ) 1 := ⟨x₂ - (k₂ : ℝ), sub_nonneg.2 (Nat.floor_le hx₂.1),
      le_of_lt (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one x₂))⟩
    have ht₂_lt : (t₂ : ℝ) < 1 := sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one x₂)
    have heq₁ : boundaryPieceFun hg x₁ = regularSurfaceSideParam hg k₁ t₁ := by
      have := boundaryPieceFun_eq_sideParam hg k₁ t₁
      rwa [show (k₁ : ℝ) + (t₁ : ℝ) = x₁ by simp [t₁]] at this
    have heq₂ : boundaryPieceFun hg x₂ = regularSurfaceSideParam hg k₂ t₂ := by
      have := boundaryPieceFun_eq_sideParam hg k₂ t₂
      rwa [show (k₂ : ℝ) + (t₂ : ℝ) = x₂ by simp [t₂]] at this
    rw [heq₁, heq₂] at hu
    have huH : (regularSurfaceSideParam hg k₁ t₁ : ℍ) = (regularSurfaceSideParam hg k₂ t₂ : ℍ) :=
      congrArg Subtype.val hu
    have hLpos := regularSurfaceSideLen_pos hg
    set P := regularSurfacePolygon hg
    have hk_eq : k₁ = k₂ := by
      by_cases ht10 : (t₁ : ℝ) = 0
      · have hv1 : (regularSurfaceSideParam hg k₁ t₁ : ℍ) = P.vertex k₁ := by
          rw [show t₁ = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext ht10,
            regularSurfaceSideParam_zero]
        have hmem2 : P.vertex k₁ ∈ P.toConvexPolygon.side k₂ := by
          rw [CompactConvexPolygon.side_toConvexPolygon, ← hv1, huH]
          exact regularSurfaceSideParam_mem_side hg k₂ t₂
        rcases P.toConvexPolygon.eq_or_eq_add_one_of_vertex_eq_inl_of_mem_side
            (CompactConvexPolygon.vertex_toConvexPolygon P k₁) hmem2 with h | h
        · exact h
        · exfalso
          have heq_end : (regularSurfaceSideParam hg k₂ t₂ : ℍ) = P.vertex (k₂ + 1) := by
            rw [← huH, hv1, h]
          rw [coe_regularSurfaceSideParam] at heq_end
          have hgeod : P.vertex (k₂ + 1) = geodesicLine
              (geodesicBetween (P.vertex k₂) (P.vertex (k₂ + 1))) (regularSurfaceSideLen hg) := by
            rw [← regularSurfacePolygon_dist_side hg k₂, geodesicLine_geodesicBetween_dist]
          have hts := geodesicLine_injective _ (heq_end.trans hgeod)
          have : (t₂ : ℝ) = 1 := by nlinarith
          linarith
      · have ht1_pos : 0 < (t₁ : ℝ) := lt_of_le_of_ne t₁.property.1 (Ne.symm ht10)
        have ht1_lt : (t₁ : ℝ) < 1 := sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one x₁)
        have hne0 :
            P.toConvexPolygon.vertex k₁ ≠ .inl (regularSurfaceSideParam hg k₁ t₁ : ℍ) := by
          rw [CompactConvexPolygon.vertex_toConvexPolygon]; intro h
          have h0 := Sum.inl.inj h
          rw [coe_regularSurfaceSideParam] at h0
          have hgeod : P.vertex k₁ = geodesicLine
              (geodesicBetween (P.vertex k₁) (P.vertex (k₁ + 1))) 0 :=
            (geodesicLine_geodesicBetween_zero _ _).symm
          have := geodesicLine_injective _ (hgeod.symm.trans h0)
          nlinarith
        have hne1 : P.toConvexPolygon.vertex (k₁ + 1) ≠
            .inl (regularSurfaceSideParam hg k₁ t₁ : ℍ) := by
          rw [CompactConvexPolygon.vertex_toConvexPolygon]; intro h
          have h1 := Sum.inl.inj h
          rw [coe_regularSurfaceSideParam] at h1
          have hgeod : P.vertex (k₁ + 1) = geodesicLine
              (geodesicBetween (P.vertex k₁) (P.vertex (k₁ + 1))) (regularSurfaceSideLen hg) := by
            rw [← regularSurfacePolygon_dist_side hg k₁, geodesicLine_geodesicBetween_dist]
          have := geodesicLine_injective _ (hgeod.symm.trans h1)
          nlinarith
        exact P.toConvexPolygon.eq_of_mem_side_of_mem_side
          (CompactConvexPolygon.side_toConvexPolygon P k₁ ▸
            regularSurfaceSideParam_mem_side hg k₁ t₁)
          hne0 hne1
          (CompactConvexPolygon.side_toConvexPolygon P k₂ ▸
            (huH ▸ regularSurfaceSideParam_mem_side hg k₂ t₂))
    rw [hk_eq, coe_regularSurfaceSideParam, coe_regularSurfaceSideParam] at huH
    have ht_eq : (t₁ : ℝ) = (t₂ : ℝ) := by
      have := geodesicLine_injective _ huH
      nlinarith
    have hx_eq : x₁ = x₂ := by
      have hk_val : (k₁ : ℝ) = (k₂ : ℝ) := congrArg (fun k : Fin (4 * g) ↦ (k : ℝ)) hk_eq
      dsimp [t₁, t₂] at ht_eq; linarith
    rw [← ha₁, ← ha₂, hx_eq]
  have hψ_inj : Function.Injective ψFun := fun u₁ u₂ h ↦
    hβ_inj (e₀.injective (Subtype.ext (congrArg (fun c : Circle ↦ (c : ℂ)) h)))
  have hψ_surj : Function.Surjective ψFun := by
    intro w
    set z : (regularSurfacePolygon hg).carrier :=
      e₀.symm ⟨(w : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩
    have hz_bdy : ∃ k : Fin (4 * g), (z : ℍ) ∈ (regularSurfacePolygon hg).side k := by
      rw [← he₀_bdy]
      have happly : e₀ z = ⟨(w : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩ :=
        e₀.apply_symm_apply _
      change (e₀ z : ℂ) ∈ sphere (0 : ℂ) 1
      rw [happly]
      exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)
    obtain ⟨k, hk⟩ := hz_bdy
    rw [← CompactConvexPolygon.side_toConvexPolygon, ConvexPolygon.side_def,
      CompactConvexPolygon.vertex_toConvexPolygon, CompactConvexPolygon.vertex_toConvexPolygon,
      extGeodesicSegment_inl_inl, geodesicSegment_eq_image_geodesicBetween,
      regularSurfacePolygon_dist_side hg k] at hk
    obtain ⟨s, hs, hsz⟩ := hk
    set t : Icc (0 : ℝ) 1 := ⟨s / regularSurfaceSideLen hg,
      div_nonneg hs.1 (regularSurfaceSideLen_pos hg).le,
      (div_le_one (regularSurfaceSideLen_pos hg)).2 hs.2⟩
    have hz_eq : z = regularSurfaceSideParam hg k t := by
      apply Subtype.ext
      rw [coe_regularSurfaceSideParam, ← hsz]
      dsimp [t]; rw [div_mul_cancel₀ _ (regularSurfaceSideLen_pos hg).ne']
    let u : Circle := AddCircle.homeomorphCircle hT_pos.ne' (((k : ℝ) + (t : ℝ) : ℝ) :
      AddCircle (4 * g : ℝ))
    refine ⟨u, Circle.ext ?_⟩
    dsimp only [ψFun]
    have hβu : β u = z := by
      dsimp only [β, u, Function.comp_apply]
      rw [Homeomorph.symm_apply_apply]
      by_cases hlast : (k : ℝ) + (t : ℝ) = (4 * g : ℝ)
      · have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + (4 * g : ℝ)) := by simp [hT_pos]
        dsimp only [β_add]
        rw [hlast, AddCircle.coe_period, show (0 : AddCircle (4 * g : ℝ)) = ((0 : ℝ) :
          AddCircle (4 * g : ℝ)) from rfl, AddCircle.liftIco_coe_apply h0mem, ← hper, zero_add,
          ← hlast, boundaryPieceFun_eq_sideParam hg k t, ← hz_eq]
      · have hmem : (k : ℝ) + (t : ℝ) ∈ Ico (0 : ℝ) (0 + (4 * g : ℝ)) := by
          rw [zero_add]
          refine ⟨add_nonneg (Nat.cast_nonneg _) t.property.1, lt_of_le_of_ne ?_ hlast⟩
          have : (k.val + 1 : ℕ) ≤ 4 * g := k.isLt
          have : (k : ℝ) + 1 ≤ (4 * g : ℝ) := by exact_mod_cast this
          linarith [t.property.2]
        dsimp only [β_add]
        rw [AddCircle.liftIco_coe_apply hmem, boundaryPieceFun_eq_sideParam hg k t, ← hz_eq]
    rw [hβu]; simp [z]
  exact hψ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψFun ⟨hψ_inj, hψ_surj⟩)

private theorem regularSurfaceBoundaryCircleHomeo_apply {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1) :
    ((regularSurfaceBoundaryCircleHomeo hg
      (AddCircle.homeomorphCircle (by have := NeZero.pos g; positivity : (0 : ℝ) < (4 * g : ℝ)).ne'
        (((k : ℝ) + (t : ℝ) : ℝ) : AddCircle (4 * g : ℝ))) : Circle) : ℂ) =
      (((regularSurfacePolygon hg).exists_homeomorph_closedBall.choose
        (regularSurfaceSideParam hg k t) : closedBall (0 : ℂ) 1) : ℂ) := by
  have hT_pos : (0 : ℝ) < (4 * g : ℝ) := by have := NeZero.pos g; positivity
  have : Fact ((0 : ℝ) < (4 * g : ℝ)) := ⟨hT_pos⟩
  set x : ℝ := (k : ℝ) + (t : ℝ)
  set u : Circle := AddCircle.homeomorphCircle hT_pos.ne' (x : AddCircle (4 * g : ℝ))
  have hval : ((regularSurfaceBoundaryCircleHomeo hg u : Circle) : ℂ) =
      (((regularSurfacePolygon hg).exists_homeomorph_closedBall.choose
        (AddCircle.liftIco (4 * g : ℝ) 0 (boundaryPieceFun hg)
          ((AddCircle.homeomorphCircle hT_pos.ne').symm u)) : closedBall (0 : ℂ) 1) : ℂ) := rfl
  rw [hval]
  congr 2
  dsimp only [u]
  rw [Homeomorph.symm_apply_apply]
  by_cases hlast : x = (4 * g : ℝ)
  · have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) (0 + (4 * g : ℝ)) := by simp [hT_pos]
    rw [hlast, AddCircle.coe_period, show (0 : AddCircle (4 * g : ℝ)) = ((0 : ℝ) :
      AddCircle (4 * g : ℝ)) from rfl, AddCircle.liftIco_coe_apply h0mem,
      ← boundaryPieceFun_period hg, zero_add, ← hlast, boundaryPieceFun_eq_sideParam hg k t]
  · have hmem : x ∈ Ico (0 : ℝ) (0 + (4 * g : ℝ)) := by
      rw [zero_add]
      refine ⟨add_nonneg (Nat.cast_nonneg _) t.property.1, lt_of_le_of_ne ?_ hlast⟩
      have : (k.val + 1 : ℕ) ≤ 4 * g := k.isLt
      have : (k : ℝ) + 1 ≤ (4 * g : ℝ) := by exact_mod_cast this
      linarith [t.property.2]
    rw [AddCircle.liftIco_coe_apply hmem, boundaryPieceFun_eq_sideParam hg k t]

/-- Explicit homeomorphism `closedBall (0 : ℂ) 1 ≃ₜ (regularSurfacePolygon hg).carrier` carrying
each boundary arc `polygonArc (4 * g) k t` onto side `k` via `regularSurfaceSideParam hg k t`. -/
def regularSurfacePolygonHomeomorphClosedBall {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    closedBall (0 : ℂ) 1 ≃ₜ (regularSurfacePolygon hg).carrier :=
  (Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph
    (regularSurfaceBoundaryCircleHomeo hg)).trans
    (regularSurfacePolygon hg).exists_homeomorph_closedBall.choose.symm

/-- **Boundary arc evaluation**: `regularSurfacePolygonHomeomorphClosedBall hg` maps each standard
boundary arc `polygonArc (4 * g) k t` onto `regularSurfaceSideParam hg k t`. -/
theorem regularSurfacePolygonHomeomorphClosedBall_polygonArc {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1) :
    regularSurfacePolygonHomeomorphClosedBall hg
        (Homeomorph.MappingClassGroup.polygonArc (4 * g) k t) =
      regularSurfaceSideParam hg k t := by
  have hT_pos : (0 : ℝ) < (4 * g : ℝ) := by have := NeZero.pos g; positivity
  set x : ℝ := (k : ℝ) + (t : ℝ)
  set u : Circle := AddCircle.homeomorphCircle hT_pos.ne' (x : AddCircle (4 * g : ℝ))
  have hu_coe : (u : ℂ) = (Homeomorph.MappingClassGroup.polygonArc (4 * g) k t : ℂ) := by
    rw [Homeomorph.MappingClassGroup.polygonArc_val]
    dsimp only [u]
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1; dsimp [x]; push_cast; ring
  have harc_eq : Homeomorph.MappingClassGroup.polygonArc (4 * g) k t =
      ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :=
    Subtype.ext hu_coe.symm
  rw [harc_eq]
  change (regularSurfacePolygon hg).exists_homeomorph_closedBall.choose.symm
    (Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph
      (regularSurfaceBoundaryCircleHomeo hg)
      ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩) =
    regularSurfaceSideParam hg k t
  have hdisk : Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph
      (regularSurfaceBoundaryCircleHomeo hg)
      ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ =
      (regularSurfacePolygon hg).exists_homeomorph_closedBall.choose
        (regularSurfaceSideParam hg k t) := by
    apply Subtype.ext
    rw [Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph_of_mem_circle]
    exact regularSurfaceBoundaryCircleHomeo_apply hg k t
  rw [hdisk, Homeomorph.symm_apply_apply]

/-- `regularSurfacePolygonHomeomorphClosedBall hg` maps the open unit disk `ball (0 : ℂ) 1` onto
`interior (regularSurfacePolygon hg).carrier`. -/
theorem regularSurfacePolygonHomeomorphClosedBall_mem_interior_iff {g : ℕ} [NeZero g] (hg : 2 ≤ g)
    (x : closedBall (0 : ℂ) 1) :
    ((regularSurfacePolygonHomeomorphClosedBall hg x : (regularSurfacePolygon hg).carrier) : ℍ) ∈
        interior (regularSurfacePolygon hg).carrier ↔ (x : ℂ) ∈ ball (0 : ℂ) 1 := by
  set P := regularSurfacePolygon hg
  have he₀_int := P.exists_homeomorph_closedBall.choose_spec.1
  rw [← he₀_int]
  set ψ := regularSurfaceBoundaryCircleHomeo hg
  change (P.exists_homeomorph_closedBall.choose
      (P.exists_homeomorph_closedBall.choose.symm
        (Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph ψ x)) : ℂ) ∈ ball (0 : ℂ) 1 ↔
    (x : ℂ) ∈ ball (0 : ℂ) 1
  rw [Homeomorph.apply_symm_apply]
  have hsph : ∀ z : closedBall (0 : ℂ) 1,
      (Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph ψ z : ℂ) ∈ sphere (0 : ℂ) 1 ↔
        (z : ℂ) ∈ sphere (0 : ℂ) 1 := by
    intro z
    constructor
    · intro hfz
      set w : Circle := ⟨_, by
        simpa only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk] using hfz⟩
      have heq : Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph ψ
          ⟨(ψ.symm w : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ =
          Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph ψ z := by
        apply Subtype.ext
        rw [Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph_of_mem_circle,
          Homeomorph.apply_symm_apply]
      have hz_eq := (Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph ψ).injective heq
      rw [← hz_eq]
      exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
    · intro hz
      set u : Circle := ⟨_, by
        simpa only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk] using hz⟩
      have hz_eq : z = ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :=
        Subtype.ext rfl
      rw [hz_eq, Homeomorph.MappingClassGroup.diskHomeomorphOfCircleHomeomorph_of_mem_circle]
      exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have hmem_ball : ∀ z : closedBall (0 : ℂ) 1,
      (z : ℂ) ∈ ball (0 : ℂ) 1 ↔ (z : ℂ) ∉ sphere (0 : ℂ) 1 := fun z ↦ by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm]
    exact ⟨ne_of_lt, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.property)⟩
  rw [hmem_ball, hmem_ball, hsph]

/-- **Side-pairing compatibility on `polygonArc`**: the side-pairing map `σ.map k` identifies the
images of `polygonArc (4 * g) k t` and `polygonArc (4 * g) (commutatorPair g k) (flipUnit t)`. -/
theorem regularSurfacePolygonHomeomorphClosedBall_pair_compatibility {g : ℕ} [NeZero g]
    (hg : 2 ≤ g) (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1) :
    (regularSurfaceSidePairing hg).map k •
        ((regularSurfacePolygonHomeomorphClosedBall hg
          (Homeomorph.MappingClassGroup.polygonArc (4 * g) k t) :
            (regularSurfacePolygon hg).carrier) : ℍ) =
      ((regularSurfacePolygonHomeomorphClosedBall hg
        (Homeomorph.MappingClassGroup.polygonArc (4 * g) (commutatorPair g k)
          (Homeomorph.MappingClassGroup.flipUnit t)) :
          (regularSurfacePolygon hg).carrier) : ℍ) := by
  rw [regularSurfacePolygonHomeomorphClosedBall_polygonArc,
    regularSurfacePolygonHomeomorphClosedBall_polygonArc,
    regularSurfaceSideParam_map_smul]

/-- Helper identifying the `k`-th entry of `orientableWord g`. -/
private theorem orientableWord_getElem (g : ℕ) (k : Fin (4 * g)) :
    (Homeomorph.MappingClassGroup.orientableWord g)[k.val]'(by
      rw [Homeomorph.MappingClassGroup.orientableWord_length]; exact k.isLt) =
      if k.val % 4 = 0 then (2 * (k.val / 4), true)
      else if k.val % 4 = 1 then (2 * (k.val / 4) + 1, true)
      else if k.val % 4 = 2 then (2 * (k.val / 4), false)
      else (2 * (k.val / 4) + 1, false) := by
  have hlen : ∀ m : ℕ, ((List.range m).flatMap fun i ↦
      [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]).length = 4 * m := by
    intro m; simp [List.length_flatMap, List.map_const', mul_comm]
  have hget {l₁ l₂ : List (ℕ × Bool)} (h : l₁ = l₂) (i : ℕ)
      (hi₁ : i < l₁.length) : l₁[i]'hi₁ = l₂[i]'(h ▸ hi₁) := by
    subst h; rfl
  have haux : ∀ (m : ℕ) (j : Fin (4 * m)),
      ((List.range m).flatMap fun i ↦
        [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)])[j.val]'(by
          rw [hlen m]; exact j.isLt) =
        if j.val % 4 = 0 then (2 * (j.val / 4), true)
        else if j.val % 4 = 1 then (2 * (j.val / 4) + 1, true)
        else if j.val % 4 = 2 then (2 * (j.val / 4), false)
        else (2 * (j.val / 4) + 1, false) := by
    intro m
    induction m with
    | zero => intro j; exact Fin.elim0 j
    | succ m ih =>
      intro j
      have hflat : ((List.range (m + 1)).flatMap fun i ↦
          [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) =
          ((List.range m).flatMap fun i ↦
            [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]) ++
          [(2 * m, true), (2 * m + 1, true), (2 * m, false), (2 * m + 1, false)] := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      refine (hget hflat j.val (by rw [hlen (m + 1)]; exact j.isLt)).trans ?_
      by_cases hlt : j.val < 4 * m
      · rw [List.getElem_append_left (by rw [hlen m]; exact hlt)]
        exact ih ⟨j.val, hlt⟩
      · rw [List.getElem_append_right (by rw [hlen m]; omega)]
        simp only [hlen m]
        have hq : j.val / 4 = m := by omega
        have hmod : j.val - 4 * m = 0 ∨ j.val - 4 * m = 1 ∨
            j.val - 4 * m = 2 ∨ j.val - 4 * m = 3 := by omega
        rcases hmod with h | h | h | h <;>
          simp [h, hq, show j.val % 4 = j.val - 4 * m by omega]
  exact (hget (Homeomorph.MappingClassGroup.orientableWord_def g) k.val
    (by rw [Homeomorph.MappingClassGroup.orientableWord_length]; exact k.isLt)).trans (haux g k)

/-- **Topological identification with `PolygonQuotient (orientableWord g)`**: the hyperbolic
surface `HyperbolicSurface hg` is explicitly homeomorphic to `PolygonQuotient (orientableWord g)`.
-/
def polygonQuotientOrientableHomeomorphHyperbolicSurface {g : ℕ} [NeZero g] (hg : 2 ≤ g) :
    Homeomorph.MappingClassGroup.PolygonQuotient (Homeomorph.MappingClassGroup.orientableWord g) ≃ₜ
      HyperbolicSurface hg := by
  set P := regularSurfacePolygon hg
  set σ := regularSurfaceSidePairing hg
  set w := Homeomorph.MappingClassGroup.orientableWord g
  have hwlen : w.length = 4 * g := Homeomorph.MappingClassGroup.orientableWord_length g
  let e : closedBall (0 : ℂ) 1 ≃ₜ P.toConvexPolygon.carrier :=
    (regularSurfacePolygonHomeomorphClosedBall hg).trans
      (Homeomorph.setCongr (CompactConvexPolygon.carrier_toConvexPolygon P).symm)
  have he_arc (k : Fin (4 * g)) (t : Icc (0 : ℝ) 1) :
      (e (Homeomorph.MappingClassGroup.polygonArc (4 * g) k t) : ℍ) =
        (regularSurfaceSideParam hg k t : ℍ) :=
    congrArg Subtype.val (regularSurfacePolygonHomeomorphClosedBall_polygonArc hg k t)
  have hrel_iff (x y : closedBall (0 : ℂ) 1) :
      (Homeomorph.MappingClassGroup.polygonSetoid w).r x y ↔ σ.carrierSetoid (e x) (e y) := by
    rw [Homeomorph.MappingClassGroup.polygonSetoid_def,
      ConvexPolygon.SidePairing.carrierSetoid_iff,
      ConvexPolygon.SidePairing.identification_iff]
    -- Show `EqvGen (polygonRel w) x y ↔ EqvGen (side-pairing step) (e x) (e y)` via `e`.
    have hstep_fwd : ∀ a b : closedBall (0 : ℂ) 1,
        Homeomorph.MappingClassGroup.polygonRel w a b →
        ∃ i : Fin (4 * g), (e a : ℍ) ∈ P.toConvexPolygon.side i ∧
          σ.map i • (e a : ℍ) = (e b : ℍ) := by
      rintro a b hrel
      rw [Homeomorph.MappingClassGroup.polygonRel_def] at hrel
      obtain ⟨k₁, k₂, t, hne, hlab, ha, hb⟩ := hrel
      let i₁ : Fin (4 * g) := k₁.cast hwlen
      let i₂ : Fin (4 * g) := k₂.cast hwlen
      have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (Fin.ext (by simpa [i₁, i₂] using congrArg Fin.val h))
      have he1 := orientableWord_getElem g i₁
      have he2 := orientableWord_getElem g i₂
      have hpair_eq : i₂ = commutatorPair g i₁ ∧ w[k₁.val].2 ≠ w[k₂.val].2 := by
        have hval1 : w[k₁.val] = w[i₁.val]'(by rw [hwlen]; exact i₁.isLt) := rfl
        have hval2 : w[k₂.val] = w[i₂.val]'(by rw [hwlen]; exact i₂.isLt) := rfl
        rw [hval1, hval2, he1, he2] at hlab ⊢
        have hm1 : i₁.val % 4 = 0 ∨ i₁.val % 4 = 1 ∨ i₁.val % 4 = 2 ∨ i₁.val % 4 = 3 := by omega
        have hm2 : i₂.val % 4 = 0 ∨ i₂.val % 4 = 1 ∨ i₂.val % 4 = 2 ∨ i₂.val % 4 = 3 := by omega
        rcases hm1 with h1 | h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2 | h2 <;>
          simp only [h1, h2, ↓reduceIte, Nat.one_ne_zero,
            show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
            show (3 : ℕ) ≠ 2 by omega] at hlab ⊢
        all_goals
          first
          | omega
          | exact ⟨Fin.ext (by rw [commutatorPair_def]; dsimp only; omega), by decide⟩
      refine ⟨i₁, ?_, ?_⟩
      · rw [ha, Homeomorph.MappingClassGroup.polygonArc_cast hwlen, he_arc,
          CompactConvexPolygon.side_toConvexPolygon]
        exact regularSurfaceSideParam_mem_side hg i₁ t
      · rw [ha, hb, ite_eq_right_iff.2 fun h ↦ absurd h hpair_eq.2,
          Homeomorph.MappingClassGroup.polygonArc_cast hwlen,
          Homeomorph.MappingClassGroup.polygonArc_cast hwlen, he_arc, he_arc,
          regularSurfaceSideParam_map_smul, ← hpair_eq.1]
    have hstep_bwd : ∀ a b : closedBall (0 : ℂ) 1,
        (∃ i : Fin (4 * g), (e a : ℍ) ∈ P.toConvexPolygon.side i ∧
          σ.map i • (e a : ℍ) = (e b : ℍ)) →
        Homeomorph.MappingClassGroup.polygonRel w a b := by
      rintro a b ⟨i, hmem, hsmul⟩
      rw [CompactConvexPolygon.side_toConvexPolygon, ← CompactConvexPolygon.side_toConvexPolygon,
        ConvexPolygon.side_def, CompactConvexPolygon.vertex_toConvexPolygon,
        CompactConvexPolygon.vertex_toConvexPolygon, extGeodesicSegment_inl_inl,
        geodesicSegment_eq_image_geodesicBetween, regularSurfacePolygon_dist_side hg i] at hmem
      obtain ⟨s, hs, hse⟩ := hmem
      set t : Icc (0 : ℝ) 1 := ⟨s / regularSurfaceSideLen hg,
        div_nonneg hs.1 (regularSurfaceSideLen_pos hg).le,
        (div_le_one (regularSurfaceSideLen_pos hg)).2 hs.2⟩
      have hea : (e a : ℍ) = (regularSurfaceSideParam hg i t : ℍ) := by
        rw [coe_regularSurfaceSideParam, ← hse]
        dsimp [t]; rw [div_mul_cancel₀ _ (regularSurfaceSideLen_pos hg).ne']
      have ha : a = Homeomorph.MappingClassGroup.polygonArc (4 * g) i t :=
        e.injective (Subtype.ext (hea.trans (he_arc i t).symm))
      have hb : b = Homeomorph.MappingClassGroup.polygonArc (4 * g) (commutatorPair g i)
          (Homeomorph.MappingClassGroup.flipUnit t) := by
        apply e.injective; apply Subtype.ext
        rw [he_arc, ← regularSurfaceSideParam_map_smul, ← hea, hsmul]
      rw [Homeomorph.MappingClassGroup.polygonRel_def]
      refine ⟨i.cast hwlen.symm, (commutatorPair g i).cast hwlen.symm, t, ?_, ?_, ?_, ?_⟩
      · intro h
        exact commutatorPair_ne_self g i (Fin.ext (congrArg Fin.val h).symm)
      · have he1 := orientableWord_getElem g i
        have he2 := orientableWord_getElem g (commutatorPair g i)
        have hq : (commutatorPair g i).val / 4 = i.val / 4 := by
          rw [commutatorPair_def]; dsimp only; omega
        have hr : (commutatorPair g i).val % 4 = (i.val % 4 + 2) % 4 := by
          rw [commutatorPair_def]; dsimp only; omega
        change (w[i.val]'(by rw [hwlen]; exact i.isLt)).1 =
          (w[(commutatorPair g i).val]'(by rw [hwlen]; exact (commutatorPair g i).isLt)).1
        rw [he1, he2, hq, hr]
        have hm : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
        rcases hm with h | h | h | h <;> simp [h]
      · rw [ha, Homeomorph.MappingClassGroup.polygonArc_cast hwlen]; rfl
      · have hbool : (w[i.val]'(by rw [hwlen]; exact i.isLt)).2 ≠
            (w[(commutatorPair g i).val]'(by rw [hwlen]; exact (commutatorPair g i).isLt)).2 := by
          have he1 := orientableWord_getElem g i
          have he2 := orientableWord_getElem g (commutatorPair g i)
          have hr : (commutatorPair g i).val % 4 = (i.val % 4 + 2) % 4 := by
            rw [commutatorPair_def]; dsimp only; omega
          rw [he1, he2, hr]
          have hm : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
          rcases hm with h | h | h | h <;> simp [h]
        change b = if (w[i.val]'(by rw [hwlen]; exact i.isLt)).2 =
            (w[(commutatorPair g i).val]'(by rw [hwlen]; exact (commutatorPair g i).isLt)).2 then _
          else _
        rw [ite_eq_right_iff.2 fun h ↦ absurd h hbool, hb,
          Homeomorph.MappingClassGroup.polygonArc_cast hwlen]; rfl
    constructor
    · intro h
      induction h with
      | rel a b hab => exact Relation.EqvGen.rel _ _ (hstep_fwd a b hab)
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      have hclosed : ∀ z₁ z₂ : ℍ,
          Relation.EqvGen (fun z w ↦ ∃ i, z ∈ P.toConvexPolygon.side i ∧ σ.map i • z = w) z₁ z₂ →
          (z₁ ∈ P.toConvexPolygon.carrier ↔ z₂ ∈ P.toConvexPolygon.carrier) := by
        intro z₁ z₂ hrel
        induction hrel with
        | rel u v huv =>
          obtain ⟨i, hi, rfl⟩ := huv
          exact ⟨fun _ ↦ P.toConvexPolygon.side_subset_carrier _ (σ.map_smul_mem_side hi),
            fun _ ↦ P.toConvexPolygon.side_subset_carrier i hi⟩
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hgeneral : ∀ z₁ z₂ : ℍ,
          Relation.EqvGen (fun z w ↦ ∃ i, z ∈ P.toConvexPolygon.side i ∧ σ.map i • z = w) z₁ z₂ →
          ∀ a b : closedBall (0 : ℂ) 1, (e a : ℍ) = z₁ → (e b : ℍ) = z₂ →
            Relation.EqvGen (Homeomorph.MappingClassGroup.polygonRel w) a b := by
        intro z₁ z₂ hrel
        induction hrel with
        | rel u v huv =>
          intro a b ha hb
          exact Relation.EqvGen.rel _ _ (hstep_bwd a b (by rwa [ha, hb]))
        | refl u =>
          intro a b ha hb
          have : a = b := e.injective (Subtype.ext (ha.trans hb.symm))
          subst this; exact Relation.EqvGen.refl a
        | symm u v _ ih =>
          intro a b ha hb
          exact Relation.EqvGen.symm _ _ (ih b a hb ha)
        | trans u v z huv hvz ih1 ih2 =>
          intro a b ha hb
          have hv_mem : v ∈ P.toConvexPolygon.carrier := (hclosed u v huv).1 (ha ▸ (e a).property)
          exact Relation.EqvGen.trans _ (e.symm ⟨v, hv_mem⟩) _
            (ih1 a _ ha (by simp)) (ih2 _ b (by simp) hb)
      exact hgeneral _ _ h x y rfl rfl
  -- Build the homeomorphism `PolygonQuotient w ≃ₜ Quotient σ.carrierSetoid` using quotient maps.
  have hq₁ := Homeomorph.MappingClassGroup.isQuotientMap_polygonQuotientMk w
  have hq₂ : IsQuotientMap (Quotient.mk σ.carrierSetoid) := isQuotientMap_quotient_mk'
  have hrel_mk (x y : closedBall (0 : ℂ) 1) :
      Homeomorph.MappingClassGroup.polygonQuotientMk w x =
          Homeomorph.MappingClassGroup.polygonQuotientMk w y ↔
        Quotient.mk σ.carrierSetoid (e x) = Quotient.mk σ.carrierSetoid (e y) := by
    rw [Homeomorph.MappingClassGroup.polygonQuotientMk_eq_iff,
      ← Homeomorph.MappingClassGroup.polygonSetoid_def, Quotient.eq]
    exact hrel_iff x y
  let toFun : Homeomorph.MappingClassGroup.PolygonQuotient w → Quotient σ.carrierSetoid :=
    fun q ↦ Quotient.mk σ.carrierSetoid (e (hq₁.surjective q).choose)
  let invFun : Quotient σ.carrierSetoid → Homeomorph.MappingClassGroup.PolygonQuotient w :=
    fun q ↦ Homeomorph.MappingClassGroup.polygonQuotientMk w (e.symm (hq₂.surjective q).choose)
  have hto_mk (x : closedBall (0 : ℂ) 1) :
      toFun (Homeomorph.MappingClassGroup.polygonQuotientMk w x) =
        Quotient.mk σ.carrierSetoid (e x) :=
    (hrel_mk _ x).1
      (hq₁.surjective (Homeomorph.MappingClassGroup.polygonQuotientMk w x)).choose_spec
  have hinv_mk (y : P.toConvexPolygon.carrier) :
      invFun (Quotient.mk σ.carrierSetoid y) =
        Homeomorph.MappingClassGroup.polygonQuotientMk w (e.symm y) := by
    apply (hrel_mk _ _).2
    simpa only [Homeomorph.apply_symm_apply] using
      (hq₂.surjective (Quotient.mk σ.carrierSetoid y)).choose_spec
  let q1 : Homeomorph.MappingClassGroup.PolygonQuotient w ≃ₜ Quotient σ.carrierSetoid :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun p ↦ by
        obtain ⟨x, rfl⟩ := hq₁.surjective p
        rw [hto_mk, hinv_mk, Homeomorph.symm_apply_apply]
      right_inv := fun p ↦ by
        obtain ⟨y, rfl⟩ := hq₂.surjective p
        rw [hinv_mk, hto_mk, Homeomorph.apply_symm_apply]
      continuous_toFun := hq₁.continuous_iff.2 <|
        (hq₂.continuous.comp e.continuous).congr fun x ↦ (hto_mk x).symm
      continuous_invFun := hq₂.continuous_iff.2 <|
        (hq₁.continuous.comp e.symm.continuous).congr fun y ↦ (hinv_mk y).symm }
  exact q1.trans (σ.carrierQuotientHomeomorph
    (regularSurfaceSidePairing_map_mem hg)
    (locallyFinite_smul_regularSurfacePolygon hg)
    (disjoint_smul_interior_regularSurfacePolygon hg))

end PolygonalDiskModel

end TauCeti.UpperHalfPlane

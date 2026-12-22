module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import PaperLib.Geometry.Convex.Tomography.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume

import PaperLib.Geometry.Convex.PolyhedralCone.AdjacentRays
import PaperLib.Geometry.Convex.PolyhedralFan.Basic
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Geometry.Convex.Cone.Face.Finite

/-!
# Polytope Subfacets, Canonical Belts, Parallelohedra, and Face-to-Face Lattice Tilings

Geometric theory of codimension-two polytope subfacets, canonical belts, parallelohedra, and
face-to-face lattice tilings in finite-dimensional real inner product spaces:

1. **Unique symmetry centers (`Convex.symmetryCenter`)**: existence, uniqueness, and equivariance
   of the reflection center $c$ with $(x \mapsto 2c - x) '' K = K$.
2. **Subfacets (`Convex.IsSubfacet`) and the Diamond Property**: codimension-two faces $G$ of a
   convex polytope $P$, orthogonal projection onto $(\mathrm{dir}\, G)^\perp$, exact face-lattice
   correspondence above $G$, and the Diamond Property ($G = F_1 \cap F_2$).
3. **Canonical belts (`Convex.BeltSubfacet`, `Convex.belt`)**: choice-free inductive generation by
   reflection across symmetry centers of centrally symmetric facets, finiteness, full-edge
   projection bijection onto $Q$, equality with parallel facets, evenness, and lower bound $\ge 4$.
4. **Face-to-face lattice tilings (`Convex.IsFaceToFaceLatticeTiling`) and parallelohedra
   (`Convex.IsParallelohedron`)**: Venkov--McMullen conditions (i)--(iv) and fundamental-domain and
   translational-tiling bridges.

## Main declarations

- `Convex.symmetryCenter`, `Convex.existsUnique_reflect_eq_of_isBounded`,
  `Convex.eq_symmetryCenter_of_reflect_eq`, `Convex.eq_two_smul_symmetryCenter_vadd_neg`,
  `Convex.symmetryCenter_neg`, `Convex.symmetryCenter_vadd`,
  `Convex.symmetryCenter_image_linearIsometryEquiv`, `Convex.symmetryCenter_mem_interior_of_convex`.
- `Convex.IsSubfacet`, `Convex.isSubfacet_def`, `Convex.isSubfacet_iff`,
  `Convex.IsSubfacet.isFacet_of_isFacet_subset`, `Convex.IsFacet.isSubfacet_of_isFacet`,
  `Convex.subfacetProj`, `Convex.IsSubfacet.finrank_orthogonal_vectorSpan`,
  `Convex.IsSubfacet.face_bijection_orthogonal_proj`, `Convex.IsSubfacet.diamond_property`.
- `Convex.BeltSubfacet`, `Convex.belt`, `Convex.belt_def`, `Convex.mem_belt_iff`,
  `Convex.belt_finite`, `Convex.belt_eq_and_bijOn_facets_proj`,
  `Convex.belt_eq_setOf_isFacet_vectorSpan_le`, `Convex.belt_ncard_even_and_ge_four`.
- `Convex.IsFaceToFaceLatticeTiling`, `Convex.isFaceToFaceLatticeTiling_def`,
  `Convex.isFaceToFaceLatticeTiling_iff`,
  `Convex.IsFaceToFaceLatticeTiling.isAddFundamentalDomain`,
  `Convex.IsFaceToFaceLatticeTiling.isTranslationalTile`,
  `Convex.IsParallelohedron`, `Convex.isParallelohedron_def`, `Convex.isParallelohedron_iff`.

## References

* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Unique Symmetry Centers -/

section SymmetryCenter

/-- The canonical symmetry center of `K`: a reflection center `c` satisfying
`(fun x ↦ 2 • c - x) '' K = K` when `PaperLib.Convex.IsCentrallySymmetric K`, and `0`
otherwise. -/
noncomputable def symmetryCenter {E : Type*} [AddCommGroup E] (K : Set E) : E := by
  classical
  exact if h : ∃ c : E, (fun x : E ↦ 2 • c - x) '' K = K then h.choose else 0

theorem symmetryCenter_def {E : Type*} [AddCommGroup E] (K : Set E) :
    symmetryCenter K =
      @dite E (∃ c : E, (fun x : E ↦ 2 • c - x) '' K = K) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Characterization of `Convex.symmetryCenter` when `K` is centrally symmetric. -/
theorem symmetryCenter_spec {E : Type*} [AddCommGroup E] {K : Set E}
    (hK : PaperLib.Convex.IsCentrallySymmetric K) :
    (fun x : E ↦ 2 • symmetryCenter K - x) '' K = K := by
  classical
  have hex : ∃ c : E, (fun x : E ↦ 2 • c - x) '' K = K :=
    PaperLib.Convex.isCentrallySymmetric_iff.mp hK
  simpa [symmetryCenter, hex] using hex.choose_spec

/-- Reflecting any point `x ∈ K` across `symmetryCenter K` remains in `K`. -/
theorem two_smul_symmetryCenter_sub_mem {E : Type*} [AddCommGroup E] {K : Set E}
    (hK : PaperLib.Convex.IsCentrallySymmetric K) {x : E} (hx : x ∈ K) :
    2 • symmetryCenter K - x ∈ K :=
  (Set.ext_iff.mp (symmetryCenter_spec hK) _).mp ⟨x, hx, rfl⟩

/-- Any centrally symmetric set equals `(2 • symmetryCenter K) +ᵥ (-K)`. -/
theorem eq_two_smul_symmetryCenter_vadd_neg {E : Type*} [AddCommGroup E] {K : Set E}
    (hK : PaperLib.Convex.IsCentrallySymmetric K) : K = (2 • symmetryCenter K) +ᵥ (-K) := by
  nth_rw 1 [← symmetryCenter_spec hK]
  ext y; simp only [mem_image, mem_vadd_set, Set.mem_neg, vadd_eq_add]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by simpa [sub_eq_add_neg] using hxy⟩,
    fun ⟨z, hz, hzy⟩ ↦ ⟨-z, hz, by simpa [sub_eq_add_neg] using hzy⟩⟩

/-- **Uniqueness of the center of symmetry**: for any nonempty bounded centrally symmetric set `K`
in a real normed space, there is a unique center `c` satisfying `(x ↦ 2 • c - x) '' K = K`. -/
theorem existsUnique_reflect_eq_of_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K)
    (hK : PaperLib.Convex.IsCentrallySymmetric K) :
    ∃! c : E, (fun x : E ↦ 2 • c - x) '' K = K := by
  obtain ⟨c₁, hc₁⟩ := PaperLib.Convex.isCentrallySymmetric_iff.mp hK
  refine ⟨c₁, hc₁, fun c₂ hc₂ ↦ ?_⟩; by_contra hne
  obtain ⟨x₀, hx₀⟩ := hKne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).mp hKb
  have hwalk : ∀ n : ℕ, x₀ + (2 * n) • (c₂ - c₁) ∈ K := fun n ↦ by
    induction n with
    | zero => simpa using hx₀
    | succ n ih =>
      have hy₂ : 2 • c₂ - (2 • c₁ - (x₀ + (2 * n) • (c₂ - c₁))) ∈ K :=
        hc₂ ▸ ⟨_, hc₁ ▸ ⟨_, ih, rfl⟩, rfl⟩
      convert hy₂ using 1; rw [mul_add, mul_one, add_nsmul, two_smul, two_smul, two_smul]; abel
  have hpos : 0 < ‖c₂ - c₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt ((max R 0 + ‖x₀‖) / ‖c₂ - c₁‖)
  have hbd : ‖x₀ + (2 * n) • (c₂ - c₁)‖ ≤ R := by
    simpa [dist_zero_right] using hR (hwalk n)
  have htri : ‖((2 * n : ℕ) : ℝ) • (c₂ - c₁)‖ ≤ ‖x₀ + (2 * n) • (c₂ - c₁)‖ + ‖x₀‖ := by
    rw [Nat.cast_smul_eq_nsmul]
    simpa [add_sub_cancel_left] using norm_sub_le (x₀ + (2 * n) • (c₂ - c₁)) x₀
  have hnorm : ‖((2 * n : ℕ) : ℝ) • (c₂ - c₁)‖ = (2 * (n : ℝ)) * ‖c₂ - c₁‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
  have hgt : max R 0 + ‖x₀‖ < (n : ℝ) * ‖c₂ - c₁‖ := by rwa [div_lt_iff₀ hpos] at hn
  linarith [le_max_left R 0, mul_nonneg (Nat.cast_nonneg n) hpos.le]

/-- If `K` is nonempty and bounded and `(x ↦ 2 • c - x) '' K = K`, then `c = symmetryCenter K`. -/
theorem eq_symmetryCenter_of_reflect_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K) {c : E}
    (hc : (fun x : E ↦ 2 • c - x) '' K = K) : c = symmetryCenter K :=
  (existsUnique_reflect_eq_of_isBounded hKne hKb
    (PaperLib.Convex.isCentrallySymmetric_iff.mpr ⟨c, hc⟩)).unique
    hc (symmetryCenter_spec (PaperLib.Convex.isCentrallySymmetric_iff.mpr ⟨c, hc⟩))

/-- For a nonempty bounded centrally symmetric set, negating the set negates its symmetry center. -/
theorem symmetryCenter_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K)
    (hK : PaperLib.Convex.IsCentrallySymmetric K) :
    symmetryCenter (-K) = -symmetryCenter K := by
  refine (eq_symmetryCenter_of_reflect_eq hKne.neg hKb.neg ?_).symm
  ext y; simp only [mem_image, Set.mem_neg]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by
      rw [← hxy]; convert two_smul_symmetryCenter_sub_mem hK hx using 1; simp only [two_smul]; abel,
    fun hy ↦ ⟨-(2 • symmetryCenter K - (-y)), by simpa using two_smul_symmetryCenter_sub_mem hK hy,
      by simp only [two_smul]; abel⟩⟩

/-- If a nonempty bounded set satisfies `-K = K`, then its symmetry center is `0`. -/
theorem symmetryCenter_eq_zero_of_neg_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K) (hneg : -K = K) :
    symmetryCenter K = 0 := by
  refine (eq_symmetryCenter_of_reflect_eq hKne hKb ?_).symm
  ext y; simp only [smul_zero, zero_sub, mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hneg ▸ (show -x ∈ -K by simpa using hx),
    fun hy ↦ ⟨-y, hneg ▸ (show -y ∈ -K by simpa using hy), neg_neg y⟩⟩

/-- Translation shifts `symmetryCenter K` by the translation vector. -/
theorem symmetryCenter_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K)
    (hK : PaperLib.Convex.IsCentrallySymmetric K)
    (v : E) : symmetryCenter (v +ᵥ K) = v + symmetryCenter K := by
  obtain ⟨x₀, hx₀⟩ := hKne
  refine (eq_symmetryCenter_of_reflect_eq ⟨v + x₀, vadd_mem_vadd_set hx₀⟩ (hKb.vadd v) ?_).symm
  ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨2 • symmetryCenter K - x,
      two_smul_symmetryCenter_sub_mem hK hx, by rw [← hxy]; simp only [two_smul]; abel⟩,
    fun ⟨z, hz, hzy⟩ ↦ ⟨v + (2 • symmetryCenter K - z), ⟨_, two_smul_symmetryCenter_sub_mem hK hz,
      rfl⟩, by rw [← hzy]; simp only [two_smul]; abel⟩⟩

/-- Linear isometric equivalences preserve `symmetryCenter`. -/
theorem symmetryCenter_image_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {K : Set E} (hKne : K.Nonempty) (hKb : Bornology.IsBounded K)
    (hK : PaperLib.Convex.IsCentrallySymmetric K) :
    symmetryCenter (e '' K) = e (symmetryCenter K) := by
  refine (eq_symmetryCenter_of_reflect_eq (hKne.image e)
    (e.isometry.lipschitzWith.isBounded_image hKb) ?_).symm
  ext y; simp only [mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨2 • symmetryCenter K - x,
      two_smul_symmetryCenter_sub_mem hK hx, by rw [← hxy, map_sub, map_nsmul]⟩,
    fun ⟨z, hz, hzy⟩ ↦ ⟨e (2 • symmetryCenter K - z), ⟨_, two_smul_symmetryCenter_sub_mem hK hz,
      rfl⟩, by rw [← hzy, map_sub, map_nsmul, sub_sub_cancel]⟩⟩

/-- For a convex centrally symmetric set with nonempty interior, `symmetryCenter K ∈ interior K`. -/
theorem symmetryCenter_mem_interior_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hKc : Convex ℝ K) (hKint : (interior K).Nonempty)
    (hK : PaperLib.Convex.IsCentrallySymmetric K) :
    symmetryCenter K ∈ interior K := by
  obtain ⟨x₀, hx₀⟩ := hKint; let c : E := symmetryCenter K
  let T : Homeomorph E E :=
    { toFun := fun x ↦ 2 • c - x, invFun := fun x ↦ 2 • c - x
      left_inv := fun x ↦ by simp only [two_smul]; abel
      right_inv := fun x ↦ by simp only [two_smul]; abel
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  have hTK : T '' K = K := symmetryCenter_spec hK
  have hx₀' : 2 • c - x₀ ∈ interior K := by
    have hmem : T x₀ ∈ T '' interior K := ⟨x₀, hx₀, rfl⟩; rwa [T.image_interior, hTK] at hmem
  have hc_eq : c = (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (2 • c - x₀) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2 c]; norm_num; module
  rw [show symmetryCenter K = c from rfl, hc_eq]
  exact hKc.interior hx₀ hx₀' (by norm_num) (by norm_num) (by norm_num)

end SymmetryCenter

/-! ### 2. Subfacets, Orthogonal 2D Projection, and the Diamond Property -/

section Subfacets

section TopologicalVectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A **subfacet** (ridge) of `P`: a nonempty face `G` of codimension `2`
(`affineDim G + 2 = affineDim P`). -/
def IsSubfacet (P G : Set E) : Prop :=
  IsFace P G ∧ G.Nonempty ∧ affineDim G + 2 = affineDim P

theorem isSubfacet_def (P G : Set E) :
    IsSubfacet P G = (IsFace P G ∧ G.Nonempty ∧ affineDim G + 2 = affineDim P) := rfl
@[simp, grind =] theorem isSubfacet_iff {P G : Set E} :
    IsSubfacet P G ↔ IsFace P G ∧ G.Nonempty ∧ affineDim G + 2 = affineDim P := Iff.rfl

theorem IsSubfacet.isFace {P G : Set E} (h : IsSubfacet P G) : IsFace P G := h.1
theorem IsSubfacet.nonempty {P G : Set E} (h : IsSubfacet P G) : G.Nonempty := h.2.1
theorem IsSubfacet.affineDim_add_two {P G : Set E} (h : IsSubfacet P G) :
    affineDim G + 2 = affineDim P := h.2.2
theorem IsSubfacet.ne {P G : Set E} (h : IsSubfacet P G) : G ≠ P := fun heq ↦ by
  have := h.affineDim_add_two; rw [heq] at this; omega
theorem IsSubfacet.ssubset {P G : Set E} (h : IsSubfacet P G) : G ⊂ P :=
  h.isFace.subset.ssubset_of_ne h.ne
theorem IsSubfacet.isPolytope {P G : Set E} (hP : IsPolytope P) (hG : IsSubfacet P G) :
    IsPolytope G := hP.of_isFace hG.isFace

/-- If `affineDim P ≤ 1`, then `P` has no subfacets. -/
theorem not_isSubfacet_of_affineDim_le_one {P G : Set E} (hdim : affineDim P ≤ 1) :
    ¬ IsSubfacet P G := fun hG ↦ by have := hG.affineDim_add_two; omega

/-- Any subfacet `G` contained in a facet `F` of `P` is a facet of `F`. -/
theorem IsSubfacet.isFacet_of_isFacet_subset {P F G : Set E}
    (hG : IsSubfacet P G) (hF : IsFacet P F) (hGF : G ⊆ F) : IsFacet F G := by
  rw [isFacet_iff_finrank_vectorSpan]
  refine ⟨IsExposed.mono hG.isFace hF.isFace.subset hGF, hG.nonempty, ?_⟩
  have h1 := hG.affineDim_add_two; have h2 := hF.finrank_vectorSpan
  rw [affineDim_def, affineDim_def] at h1; omega

/-- Continuous affine equivalences preserve and reflect `Convex.IsSubfacet`. -/
theorem isSubfacet_image_continuousAffineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (e : E ≃ᴬ[ℝ] F) (P G : Set E) : IsSubfacet (e '' P) (e '' G) ↔ IsSubfacet P G := by
  have hdim (S : Set E) : affineDim (e '' S) = affineDim S := by
    rw [affineDim_def, affineDim_def]
    have hmap : vectorSpan ℝ (e '' S) =
        (vectorSpan ℝ S).map e.toAffineEquiv.linear.toLinearMap := by
      rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]; congr 1; ext w
      simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub]
      have hlin (x y : E) : e x - e y = e.toAffineEquiv.linear (x - y) := by
        simpa [vsub_eq_sub] using (e.toAffineEquiv.toAffineMap.linear_apply_vsub x y).symm
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hw⟩ ↦
          ⟨x - y, ⟨x, hx, y, hy, rfl⟩, (hlin x y).symm.trans hw⟩,
        fun ⟨_, ⟨x, hx, y, hy, rfl⟩, hw⟩ ↦
          ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (hlin x y).trans hw⟩⟩
    rw [hmap]; exact LinearEquiv.finrank_map_eq e.toAffineEquiv.linear (vectorSpan ℝ S)
  rw [isSubfacet_iff, isSubfacet_iff, hdim G, hdim P]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.image_continuousAffineEquiv e⟩
    (and_congr (by simp) Iff.rfl)
  have hback := h.image_continuousAffineEquiv e.symm
  rwa [show e.symm '' (e '' P) = P by ext; simp,
    show e.symm '' (e '' G) = G by ext; simp] at hback

/-- Translation preserves and reflects `Convex.IsSubfacet`. -/
theorem isSubfacet_vadd [IsTopologicalAddGroup E] (v : E) (P G : Set E) :
    IsSubfacet (v +ᵥ P) (v +ᵥ G) ↔ IsSubfacet P G :=
  isSubfacet_image_continuousAffineEquiv (ContinuousAffineEquiv.constVAdd ℝ E v) P G

end TopologicalVectorSpace

section NormedSubfacet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear isometry equivalences preserve and reflect `Convex.IsSubfacet`. -/
theorem isSubfacet_image_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (P G : Set E) : IsSubfacet (e '' P) (e '' G) ↔ IsSubfacet P G :=
  isSubfacet_image_continuousAffineEquiv e.toContinuousLinearEquiv.toContinuousAffineEquiv P G

/-- Negation preserves and reflects `Convex.IsSubfacet`. -/
theorem isSubfacet_neg (P G : Set E) : IsSubfacet (-P) (-G) ↔ IsSubfacet P G := by
  simpa [Set.image_neg_eq_neg] using
    isSubfacet_image_linearIsometryEquiv (LinearIsometryEquiv.neg (R := ℝ) (E := E)) P G

/-- Affine equivalences preserve and reflect `Convex.IsSubfacet` in finite dimensions. -/
theorem isSubfacet_image_affineEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : E ≃ᵃ[ℝ] F) (P G : Set E) :
    IsSubfacet (e '' P) (e '' G) ↔ IsSubfacet P G :=
  isSubfacet_image_continuousAffineEquiv
    { toAffineEquiv := e
      continuous_toFun := e.toAffineMap.continuous_of_finiteDimensional
      continuous_invFun := e.symm.toAffineMap.continuous_of_finiteDimensional } P G

/-- Any facet `G` of a facet `F` of a polytope `P` is a subfacet of `P`. -/
theorem IsFacet.isSubfacet_of_isFacet [FiniteDimensional ℝ E] {P F G : Set E}
    (hP : IsPolytope P) (hF : IsFacet P F) (hG : IsFacet F G) : IsSubfacet P G := by
  rw [isSubfacet_iff, affineDim_def, affineDim_def]
  exact ⟨IsFace.trans hP hF.isFace hG.isFace, hG.nonempty, by
    rw [← hF.finrank_vectorSpan, ← hG.finrank_vectorSpan]⟩

end NormedSubfacet

section OrthogonalProjectionAndDiamond

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma vectorSpan_eq_top_of_nonempty_interior' {K : Set E} (hK : (interior K).Nonempty) :
    vectorSpan ℝ K = ⊤ := by
  obtain ⟨p, hp⟩ := hK; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  rw [eq_top_iff]; intro v _; let t : ℝ := r / (2 * (‖v‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hmem : p + t • v ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
    nlinarith [norm_nonneg v]
  have hsub : t • v ∈ vectorSpan ℝ K := by
    simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hp)
  simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ K).smul_mem t⁻¹ hsub

/-- For a subfacet `G` of a set `P` with nonempty interior, `(vectorSpan ℝ G)ᗮ` has
dimension `2`. -/
theorem IsSubfacet.finrank_orthogonal_vectorSpan {P G : Set E}
    (hPint : (interior P).Nonempty) (hG : IsSubfacet P G) :
    Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := by
  have hdimP : affineDim P = Module.finrank ℝ E := by
    rw [affineDim_def, vectorSpan_eq_top_of_nonempty_interior' hPint, finrank_top]
  have hcomp := Submodule.finrank_add_finrank_orthogonal (vectorSpan ℝ G)
  have hGdim := hG.affineDim_add_two; rw [affineDim_def, hdimP] at hGdim; omega

/-- Orthogonal projection `E →L[ℝ] (vectorSpan ℝ G)ᗮ` along `vectorSpan ℝ G`. -/
noncomputable def subfacetProj (G : Set E) : E →L[ℝ] (vectorSpan ℝ G)ᗮ :=
  ContinuousLinearMap.codRestrict (vectorSpan ℝ G)ᗮ.starProjection (vectorSpan ℝ G)ᗮ
    (Submodule.starProjection_apply_mem _)

theorem subfacetProj_def (G : Set E) (x : E) :
    (subfacetProj G x : E) = (vectorSpan ℝ G)ᗮ.starProjection x := rfl

/-- Inner-product adjoint identity: `⟪subfacetProj G x, u⟫ = ⟪x, (u : E)⟫`. -/
@[grind =] theorem inner_subfacetProj_left (G : Set E) (x : E) (u : (vectorSpan ℝ G)ᗮ) :
    ⟪subfacetProj G x, u⟫ = ⟪x, (u : E)⟫ := by
  change ⟪(vectorSpan ℝ G)ᗮ.starProjection x, (u : E)⟫ = ⟪x, (u : E)⟫
  have h0 := Submodule.starProjection_inner_eq_zero x (u : E) u.property
  rw [inner_sub_left] at h0; linarith

/-- Every vector in `(vectorSpan ℝ G)ᗮ` is fixed by `subfacetProj G`. -/
@[simp] theorem subfacetProj_coe_orthogonal (G : Set E) (u : (vectorSpan ℝ G)ᗮ) :
    subfacetProj G (u : E) = u :=
  Subtype.ext (Submodule.starProjection_mem_subspace_eq_self u)

/-- `subfacetProj G` collapses any nonempty subset `S` with `vectorSpan ℝ S ≤ vectorSpan ℝ G` to a
singleton. -/
theorem image_subfacetProj_eq_singleton_of_vectorSpan_le (G : Set E) {S : Set E}
    (hle : vectorSpan ℝ S ≤ vectorSpan ℝ G) {x₀ : E} (hx₀ : x₀ ∈ S) :
    subfacetProj G '' S = {subfacetProj G x₀} := by
  ext y; simp only [mem_image, mem_singleton_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨x₀, hx₀, hy.symm⟩⟩
  rw [← hxy]; apply ext_inner_right ℝ; intro u
  have hdiff := (Submodule.mem_orthogonal _ _).mp u.property (x -
      x₀) (hle (vsub_mem_vectorSpan ℝ hx hx₀))
  rw [inner_sub_left] at hdiff; rw [inner_subfacetProj_left, inner_subfacetProj_left]; linarith

/-- Image of a convex polytope `P` with nonempty interior under `subfacetProj G` is a convex
polytope with nonempty interior. -/
theorem isPolytope_image_subfacetProj (G : Set E) {P : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) :
    IsPolytope (subfacetProj G '' P) ∧ (interior (subfacetProj G '' P)).Nonempty := by
  classical
  obtain ⟨S, rfl⟩ := hP; obtain ⟨p, hp⟩ := hPint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  refine ⟨⟨S.image (subfacetProj G), by
      rw [Finset.coe_image]
      exact ((subfacetProj G).toLinearMap.toAffineMap.image_convexHull (S : Set E)).symm⟩,
    subfacetProj G p, mem_interior.mpr ⟨Metric.ball (subfacetProj G p) r, fun y hy ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩
  let v : (vectorSpan ℝ G)ᗮ := y - subfacetProj G p
  refine ⟨p + (v : E), interior_subset <| hball ?_, by simp [v]⟩
  simpa [Metric.mem_ball, dist_eq_norm, v] using hy

private lemma supportFaceSet_image_subfacetProj (G K : Set E) (u : (vectorSpan ℝ G)ᗮ) :
    supportFaceSet (subfacetProj G '' K) u = subfacetProj G '' supportFaceSet K (u : E) := by
  ext z; simp only [mem_supportFaceSet_iff, mem_image]
  constructor
  · rintro ⟨⟨x, hxK, rfl⟩, hmax⟩
    exact ⟨x, ⟨hxK, fun y hyK ↦ by
      rw [← inner_subfacetProj_left G y u, ← inner_subfacetProj_left G x u]
      exact hmax _ ⟨y, hyK, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hxK, hmax⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, fun w hw ↦ ?_⟩
    obtain ⟨y, hyK, rfl⟩ := hw
    rw [inner_subfacetProj_left, inner_subfacetProj_left]; exact hmax y hyK

private lemma face_preimage_subfacetProj_of_vectorSpan_le {G G' P F : Set E}
    (hspan : vectorSpan ℝ G ≤ vectorSpan ℝ G') (hF : IsFace P F) (hG'F : G' ⊆ F)
    (hG'ne : G'.Nonempty) :
    F = P ∩ subfacetProj G ⁻¹' (subfacetProj G '' F) ∧
      IsFace (subfacetProj G '' P) (subfacetProj G '' F) ∧
      normalCone P F = Subtype.val '' normalCone (subfacetProj G '' P) (subfacetProj G '' F) := by
  obtain ⟨v, hv⟩ := (isFace_iff_exists_supportFaceSet (hG'ne.mono hG'F)).mp hF
  let u : (vectorSpan ℝ G)ᗮ := ⟨v, (Submodule.orthogonal_le hspan)
    (normalCone_subset_orthogonal_vectorSpan P G'
      (normalCone_antitone P hG'F (by rw [mem_normalCone_iff]; exact hv ▸ Subset.rfl)))⟩
  have himgF : subfacetProj G '' F = supportFaceSet (subfacetProj G '' P) u := by
    rw [hv, supportFaceSet_image_subfacetProj]
  refine ⟨Subset.antisymm (fun x hxF ↦ ⟨hF.subset hxF, ⟨x, hxF, rfl⟩⟩) fun x ⟨hxP, hximg⟩ ↦ ?_,
    himgF ▸ isFace_supportFaceSet _ u, ?_⟩
  · rw [mem_preimage, himgF, mem_supportFaceSet_iff] at hximg; rw [hv, mem_supportFaceSet_iff]
    refine ⟨hxP, fun y hyP ↦ ?_⟩; change ⟪y, (u : E)⟫ ≤ ⟪x, (u : E)⟫
    rw [← inner_subfacetProj_left G y u, ← inner_subfacetProj_left G x u]
    exact hximg.2 _ ⟨y, hyP, rfl⟩
  · ext w; simp only [mem_image, Subtype.exists]
    constructor
    · intro hw
      refine ⟨w, (Submodule.orthogonal_le hspan)
        (normalCone_subset_orthogonal_vectorSpan P G' (normalCone_antitone P hG'F hw)), ?_, rfl⟩
      rw [mem_normalCone_iff_forall (image_mono hF.subset)]; rintro _ ⟨x, hxF, rfl⟩ _ ⟨y, hyP, rfl⟩
      rw [inner_subfacetProj_left, inner_subfacetProj_left]; exact (hw hxF).2 y hyP
    · rintro ⟨w, hw_orth, hwQ, rfl⟩
      rw [mem_normalCone_iff_forall hF.subset]; intro x hxF y hyP
      change ⟪y, (⟨w, hw_orth⟩ : (vectorSpan ℝ G)ᗮ).val⟫ ≤
          ⟪x, (⟨w, hw_orth⟩ : (vectorSpan ℝ G)ᗮ).val⟫
      rw [← inner_subfacetProj_left G y ⟨w, hw_orth⟩, ← inner_subfacetProj_left G x ⟨w, hw_orth⟩]
      exact (mem_normalCone_iff_forall (image_mono hF.subset)).mp hwQ
        _ ⟨x, hxF, rfl⟩ _ ⟨y, hyP, rfl⟩

omit [FiniteDimensional ℝ E] in
private lemma finrank_vectorSpan_subtype_image (U : Submodule ℝ E) (S : Set U) :
    Module.finrank ℝ (vectorSpan ℝ (Subtype.val '' S)) = Module.finrank ℝ (vectorSpan ℝ S) := by
  have hmap : vectorSpan ℝ (Subtype.val '' S) = (vectorSpan ℝ S).map U.subtype := by
    rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]; congr 1; ext w
    simp only [Set.mem_image, Set.mem_vsub, vsub_eq_sub, Submodule.coe_subtype]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hw⟩ ↦ ⟨a - b, ⟨a, ha, b, hb, rfl⟩, hw⟩,
      fun ⟨_, ⟨a, ha, b, hb, rfl⟩, hw⟩ ↦ ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, hw⟩⟩
  rw [hmap]
  exact (Submodule.equivMapOfInjective U.subtype (Submodule.subtype_injective _) _).finrank_eq.symm

private lemma face_bijection_of_vectorSpan_eq {P G G' : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hG : IsSubfacet P G)
    (hG' : IsSubfacet P G') (hspan : vectorSpan ℝ G' = vectorSpan ℝ G) :
    ∃ g' ∈ (subfacetProj G '' P).extremePoints ℝ,
      subfacetProj G '' G' = {g'} ∧ IsFace (subfacetProj G '' P) {g'} ∧
      (∀ F : Set E, IsFace P F → G' ⊆ F →
        F = P ∩ subfacetProj G ⁻¹' (subfacetProj G '' F) ∧
        IsFace (subfacetProj G '' P) (subfacetProj G '' F) ∧
        (IsFacet P F ↔ IsFacet (subfacetProj G '' P) (subfacetProj G '' F)) ∧
        normalCone P F = Subtype.val '' normalCone (subfacetProj G '' P) (subfacetProj G '' F)) ∧
      (∀ e : Set (vectorSpan ℝ G)ᗮ, IsFace (subfacetProj G '' P) e → g' ∈ e →
        ∃ F : Set E, IsFace P F ∧ G' ⊆ F ∧ subfacetProj G '' F = e ∧
          F = P ∩ subfacetProj G ⁻¹' e) := by
  obtain ⟨x₀, hx₀G⟩ := hG'.nonempty; let π := subfacetProj G; let Q := π '' P; let g' := π x₀
  obtain ⟨hQ, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  have hG'_img : π '' G' = {g'} := image_subfacetProj_eq_singleton_of_vectorSpan_le G hspan.le hx₀G
  have hG'_spec :=
    face_preimage_subfacetProj_of_vectorSpan_le hspan.ge hG'.isFace Subset.rfl hG'.nonempty
  have hg'_face : IsFace Q {g'} := hG'_img ▸ hG'_spec.2.1
  have hg'_ext : g' ∈ Q.extremePoints ℝ := by
    rwa [hQ.isFace_iff_isExtreme (convex_singleton g'), isExtreme_singleton] at hg'_face
  refine ⟨g', hg'_ext, hG'_img, hg'_face, fun F hF hGF ↦ ?_, fun e he hg'e ↦ ?_⟩
  · have hspec := face_preimage_subfacetProj_of_vectorSpan_le hspan.ge hF hGF hG'.nonempty
    refine ⟨hspec.1, hspec.2.1, ?_, hspec.2.2⟩
    have hFne : F.Nonempty := hG'.nonempty.mono hGF
    have hdimN := finrank_vectorSpan_subtype_image (vectorSpan ℝ G)ᗮ
      (normalCone (subfacetProj G '' P) (subfacetProj G '' F))
    rw [← hspec.2.2] at hdimN
    have hc1 := hP.finrank_vectorSpan_normalCone hF hFne
    have hc2 := hQ.finrank_vectorSpan_normalCone hspec.2.1 (hFne.image π)
    have hdimP : Module.finrank ℝ (vectorSpan ℝ P) = Module.finrank ℝ E := by
      rw [vectorSpan_eq_top_of_nonempty_interior' hPint, finrank_top]
    have hV2 : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := hG.finrank_orthogonal_vectorSpan hPint
    have hdimQ : Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) = 2 := by
      rw [vectorSpan_eq_top_of_nonempty_interior' hQint, finrank_top, hV2]
    rw [isFacet_iff_finrank_vectorSpan, isFacet_iff_finrank_vectorSpan, hdimP, hdimQ]
    exact ⟨fun ⟨_, _, _⟩ ↦ ⟨hspec.2.1, hFne.image π, by omega⟩,
      fun ⟨_, _, _⟩ ↦ ⟨hF, hFne, by omega⟩⟩
  · obtain ⟨u, hu⟩ := (isFace_iff_exists_supportFaceSet ⟨g', hg'e⟩).mp he
    let F := supportFaceSet P (u : E)
    have hGF : G' ⊆ F := fun x hxG ↦ by
      have hgx : π x = g' := mem_singleton_iff.mp (hG'_img ▸ ⟨x, hxG, rfl⟩)
      refine ⟨hG'.isFace.subset hxG, fun y hyP ↦ ?_⟩
      rw [← inner_subfacetProj_left G y u, ← inner_subfacetProj_left G x u, hgx]
      exact (mem_supportFaceSet_iff.mp (hu ▸ hg'e)).2 (π y) (mem_image_of_mem π hyP)
    have himgF : π '' F = e := by rw [hu]; exact (supportFaceSet_image_subfacetProj G P u).symm
    have hspec := face_preimage_subfacetProj_of_vectorSpan_le hspan.ge
      (isFace_supportFaceSet P (u : E)) hGF hG'.nonempty
    exact ⟨F, isFace_supportFaceSet P (u : E), hGF, himgF, himgF ▸ hspec.1⟩

/-- **Face-lattice correspondence under orthogonal projection along a subfacet**:
`π = subfacetProj G` maps `G` to a vertex `{g₀}` of `Q = π '' P`, and `F ↦ π '' F` is a bijection
between faces of `P` containing `G` and faces of `Q` containing `g₀`, preserving codimension and
identifying normal cones via `Subtype.val`. -/
theorem IsSubfacet.face_bijection_orthogonal_proj {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hG : IsSubfacet P G) :
    ∃ g₀ ∈ (subfacetProj G '' P).extremePoints ℝ,
      subfacetProj G '' G = {g₀} ∧ IsFace (subfacetProj G '' P) {g₀} ∧
      (∀ F : Set E, IsFace P F → G ⊆ F →
        F = P ∩ subfacetProj G ⁻¹' (subfacetProj G '' F) ∧
        IsFace (subfacetProj G '' P) (subfacetProj G '' F) ∧
        (IsFacet P F ↔ IsFacet (subfacetProj G '' P) (subfacetProj G '' F)) ∧
        normalCone P F = Subtype.val '' normalCone (subfacetProj G '' P) (subfacetProj G '' F)) ∧
      (∀ e : Set (vectorSpan ℝ G)ᗮ, IsFace (subfacetProj G '' P) e → g₀ ∈ e →
        ∃ F : Set E, IsFace P F ∧ G ⊆ F ∧ subfacetProj G '' F = e ∧
          F = P ∩ subfacetProj G ⁻¹' e) :=
  face_bijection_of_vectorSpan_eq hP hPint hG hG rfl

private lemma mem_intrinsicInterior_ray_of_ne_zero {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u : V} (hu : u ≠ 0) :
    u ∈ intrinsicInterior ℝ (PointedCone.hull ℝ ({u} : Set V) : Set V) := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ _ (PointedCone.subset_hull (mem_singleton u)), ?_⟩
  have hpos : ∀ᶠ y : V in 𝓝 u, 0 < ⟪y, u⟫ :=
    (isOpen_lt continuous_const (continuous_id.inner continuous_const)).mem_nhds
      (real_inner_self_pos.mpr hu)
  have hspan : affineSpan ℝ (PointedCone.hull ℝ ({u} : Set V) : Set V) =
      (Submodule.span ℝ ({u} : Set V)).toAffineSubspace := by
    refine le_antisymm (affineSpan_le.mpr fun _ hx ↦ SetLike.mem_coe.mpr
      (PointedCone.hull_le_span ℝ {u} hx)) fun x hx ↦ ?_
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h0 : (0 : V) ∈ affineSpan ℝ (PointedCone.hull ℝ ({u} : Set V) : Set V) :=
      subset_affineSpan ℝ _ (PointedCone.hull ℝ {u}).zero_mem
    have hdir : u ∈ (affineSpan ℝ (PointedCone.hull ℝ ({u} : Set V) : Set V)).direction := by
      simpa using AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (PointedCone.subset_hull (mem_singleton u))) h0
    simpa using AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ _).direction.smul_mem r hdir) h0
  filter_upwards [hpos] with y hy hyA
  rw [hspan] at hyA; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hyA
  rw [real_inner_smul_left] at hy
  exact PointedCone.mem_hull_singleton.mpr
    ⟨r, ((mul_pos_iff_of_pos_right (real_inner_self_pos.mpr hu)).mp hy).le, rfl⟩

private lemma exists_two_edges_of_vertex_finrank_eq_two {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V = 2) {Q : Set V} (hQ : IsPolytope Q) (hQint : (interior Q).Nonempty)
    {v : V} (hv : IsFace Q {v}) :
    ∃ e₁ e₂ : Set V, IsFacet Q e₁ ∧ IsFacet Q e₂ ∧ e₁ ≠ e₂ ∧ {v} = e₁ ∩ e₂ ∧
      (∀ e : Set V, IsFacet Q e → v ∈ e → e = e₁ ∨ e = e₂) ∧
      ∃ u₁ u₂ : V, ‖u₁‖ = 1 ∧ u₁ ∈ normalCone Q e₁ ∧ ‖u₂‖ = 1 ∧ u₂ ∈ normalCone Q e₂ ∧
        LinearIndependent ℝ ![u₁, u₂] ∧
        normalCone Q {v} = {w : V | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • u₁ + b • u₂} := by
  classical
  let fan := hQ.normalFan hQint; let C : PointedCone ℝ V := normalPointedCone Q {v} hv.subset
  have hC_mem : C ∈ fan.cones := ⟨{v}, hv, singleton_nonempty v, rfl⟩
  have hC_span : Module.finrank ℝ C.linearSpan = 2 := by
    have hsp := hQ.span_normalCone_eq_orthogonal_vectorSpan hv (singleton_nonempty v)
    rw [vectorSpan_singleton, Submodule.bot_orthogonal_eq_top] at hsp
    change Module.finrank ℝ (Submodule.span ℝ (normalCone Q {v})) = 2; rw [hsp, finrank_top, hV]
  obtain ⟨s, hs_gen, hC_eq⟩ := PointedCone.FG.eq_hull_extremalRayGens (fan.isFG hC_mem)
    (fan.salient hC_mem)
  have hs_ne : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : C.linearSpan = ⊥ := by
      rw [hC_eq, hemp, Finset.coe_empty, PointedCone.linearSpan_hull, Submodule.span_empty]
    rw [h0, finrank_bot] at hC_span; omega
  obtain ⟨v₁, hv₁s⟩ := hs_ne
  obtain ⟨v₂, hv₂s, hne₁₂⟩ : ∃ v₂ ∈ s, (ℝ ∙₊ v₁) ≠ (ℝ ∙₊ v₂) := by
    by_contra hall; push Not at hall
    have hle : C.linearSpan ≤ ℝ ∙ v₁ := by
      rw [hC_eq, PointedCone.linearSpan_hull, Submodule.span_le]
      exact fun w hw ↦ PointedCone.hull_le_span ℝ {v₁} ((hall w hw) ▸ PointedCone.subset_hull rfl)
    have hfin := (Submodule.finrank_mono hle).trans (finrank_span_le_card ({v₁} : Set V))
    simp at hfin; omega
  have hall_two : ∀ w ∈ s, (ℝ ∙₊ w) = (ℝ ∙₊ v₁) ∨ (ℝ ∙₊ w) = (ℝ ∙₊ v₂) := fun w hws ↦ by
    by_contra hneither; push Not at hneither
    have hcard := (PointedCone.linearIndependent_three_extremalRayGens (fan.salient hC_mem)
      (hs_gen v₁ hv₁s) (hs_gen v₂ hv₂s) (hs_gen w hws) hne₁₂ (Ne.symm hneither.1)
      (Ne.symm hneither.2)).fintype_card_le_finrank
    simp [hV] at hcard
  have hv₁g := hs_gen v₁ hv₁s; have hv₂g := hs_gen v₂ hv₂s
  let u₁ : V := ‖v₁‖⁻¹ • v₁; let u₂ : V := ‖v₂‖⁻¹ • v₂
  have hunit (w : V) (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hu₁_norm : ‖u₁‖ = 1 := hunit v₁ hv₁g.ne_zero
  have hu₂_norm : ‖u₂‖ = 1 := hunit v₂ hv₂g.ne_zero
  have hr₁ : (ℝ ∙₊ u₁) = (ℝ ∙₊ v₁) :=
    PointedCone.hull_singleton_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv₁g.ne_zero)) v₁
  have hr₂ : (ℝ ∙₊ u₂) = (ℝ ∙₊ v₂) :=
    PointedCone.hull_singleton_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv₂g.ne_zero)) v₂
  have hR_ne : (ℝ ∙₊ u₁) ≠ (ℝ ∙₊ u₂) := by rwa [hr₁, hr₂]
  have hR₁ : C.IsExtremalRay (ℝ ∙₊ u₁) := hr₁ ▸ hv₁g.isExtremalRay
  have hR₂ : C.IsExtremalRay (ℝ ∙₊ u₂) := hr₂ ▸ hv₂g.isExtremalRay
  have hC_hull : C = PointedCone.hull ℝ {u₁, u₂} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hx ↦ hx.elim
      (· ▸ hv₁g.isFaceOf.le (hr₁ ▸ PointedCone.subset_hull rfl))
      (· ▸ hv₂g.isFaceOf.le (hr₂ ▸ PointedCone.subset_hull rfl)))
    rw [hC_eq, Submodule.span_le]; intro w hw
    rcases hall_two w hw with heq | heq
    · exact Submodule.span_mono (singleton_subset_iff.mpr (Or.inl rfl))
        (by rw [hr₁, ← heq]; exact PointedCone.subset_hull rfl : w ∈ ℝ ∙₊ u₁)
    · exact Submodule.span_mono (singleton_subset_iff.mpr (Or.inr rfl))
        (by rw [hr₂, ← heq]; exact PointedCone.subset_hull rfl : w ∈ ℝ ∙₊ u₂)
  have hli : LinearIndependent ℝ ![u₁, u₂] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (Submodule.eq_top_of_finrank_eq <| by
      rw [show Set.range ![u₁, u₂] = {u₁, u₂} by
          ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩,
        ← PointedCone.linearSpan_hull, ← hC_hull, hC_span, hV]).ge (by simp [hV])
  let e₁ := supportFaceSet Q u₁; let e₂ := supportFaceSet Q u₂
  have hu₁_ne : u₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₁_norm]; norm_num)
  have hu₂_ne : u₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hu₂_norm]; norm_num)
  have hR_eq (u : V) (hu : u ≠ 0) (hR : C.IsExtremalRay (ℝ ∙₊ u)) :
      (ℝ ∙₊ u) = normalPointedCone Q (supportFaceSet Q u) (supportFaceSet_subset Q u) := by
    have hcar := fan.eq_carrier_of_mem_intrinsicInterior
      (fan.mem_of_isFaceOf hC_mem hR.isFaceOf) (mem_intrinsicInterior_ray_of_ne_zero hu)
    rwa [hQ.carrier_normalFan hQint u] at hcar
  have hR₁_eq := hR_eq u₁ hu₁_ne hR₁; have hR₂_eq := hR_eq u₂ hu₂_ne hR₂
  have hdimQ : Module.finrank ℝ (vectorSpan ℝ Q) = 2 := by
    rw [vectorSpan_eq_top_of_nonempty_interior' hQint, finrank_top, hV]
  have hmk_fac (u : V) (hu : u ≠ 0)
      (hReq : (ℝ ∙₊ u) = normalPointedCone Q (supportFaceSet Q u) (supportFaceSet_subset Q u)) :
      IsFacet Q (supportFaceSet Q u) := by
    have hne := supportFaceSet_nonempty hQ.isCompact (hQint.mono interior_subset) u
    rw [isFacet_iff_finrank_vectorSpan, hdimQ]; refine ⟨isFace_supportFaceSet Q u, hne, ?_⟩
    have hc := hQ.finrank_vectorSpan_normalCone (isFace_supportFaceSet Q u) hne
    have hnc : vectorSpan ℝ (normalCone Q (supportFaceSet Q u)) = ℝ ∙ u := by
      rw [← coe_normalPointedCone Q (supportFaceSet Q u) (supportFaceSet_subset Q u), ← hReq]
      refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_))
      · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
        obtain ⟨r₁, _, rfl⟩ := PointedCone.mem_hull_singleton.mp ha
        obtain ⟨r₂, _, rfl⟩ := PointedCone.mem_hull_singleton.mp hb
        exact Submodule.sub_mem _ (Submodule.mem_span_singleton.mpr ⟨r₁, rfl⟩)
          (Submodule.mem_span_singleton.mpr ⟨r₂, rfl⟩)
      · simpa [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ
          (PointedCone.subset_hull (mem_singleton u)) (PointedCone.hull ℝ {u}).zero_mem
    rw [hnc, finrank_span_singleton hu, hV] at hc; omega
  have he₁_fac := hmk_fac u₁ hu₁_ne hR₁_eq; have he₂_fac := hmk_fac u₂ hu₂_ne hR₂_eq
  have he_ne : e₁ ≠ e₂ := fun heq ↦ hR_ne <| by
    rw [hR₁_eq, hR₂_eq]; ext x; change x ∈ normalCone Q e₁ ↔ x ∈ normalCone Q e₂; rw [heq]
  have hv₁ : v ∈ e₁ := (hR₁.isFaceOf.le (PointedCone.subset_hull rfl)) (mem_singleton v)
  have hv₂ : v ∈ e₂ := (hR₂.isFaceOf.le (PointedCone.subset_hull rfl)) (mem_singleton v)
  have he_inter : {v} = e₁ ∩ e₂ := by
    refine Subset.antisymm (singleton_subset_iff.mpr ⟨hv₁, hv₂⟩) fun x ⟨hx₁, hx₂⟩ ↦ ?_
    rw [mem_singleton_iff]
    have horth (u : V) (hx : x ∈ supportFaceSet Q u) (hv' : v ∈ supportFaceSet Q u) :
        ⟪x - v, u⟫ = 0 := by
      rw [inner_sub_left]; linarith [(mem_supportFaceSet_iff.mp hx).2 v hv'.1,
        (mem_supportFaceSet_iff.mp hv').2 x hx.1]
    have h1 := horth u₁ hx₁ hv₁; have h2 := horth u₂ hx₂ hv₂
    have hspan_top : Submodule.span ℝ ({u₁, u₂} : Set V) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← PointedCone.linearSpan_hull, ← hC_hull, hC_span, hV])
    have hall : ∀ w : V, ⟪x - v, w⟫ = 0 := fun w ↦ by
      refine Submodule.span_induction (fun _ hz ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero])
        (hspan_top ▸ Submodule.mem_top : w ∈ Submodule.span ℝ ({u₁, u₂} : Set V))
      rcases hz with rfl | rfl <;> assumption
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall (x - v)))
  have he_uniq : ∀ e : Set V, IsFacet Q e → v ∈ e → e = e₁ ∨ e = e₂ := fun e he hve ↦ by
    let R : PointedCone ℝ V := normalPointedCone Q e he.isFace.subset
    have hR_face : R.IsFaceOf C := fan.isFaceOf_of_le hC_mem ⟨e, he.isFace, he.nonempty, rfl⟩
      (normalCone_antitone Q (singleton_subset_iff.mpr hve))
    have hReq := hR_face.eq_hull_inter_of_eq_hull hC_hull
    have hR_dim : Module.finrank ℝ R.linearSpan = 1 := by
      have hc := hQ.finrank_vectorSpan_normalCone he.isFace he.nonempty
      have hf := he.finrank_vectorSpan
      have hsp := hQ.span_normalCone_eq_orthogonal_vectorSpan he.isFace he.nonempty
      rw [hQ.vectorSpan_normalCone_eq_orthogonal_vectorSpan he.isFace he.nonempty] at hc
      change Module.finrank ℝ (Submodule.span ℝ (normalCone Q e)) = 1; rw [hsp]; omega
    by_cases h1 : u₁ ∈ R <;> by_cases h2 : u₂ ∈ R
    · exfalso
      have hRC : R = C := by
        rw [hReq, show ({u₁, u₂} : Set V) ∩ R = {u₁, u₂} by
          ext x; exact ⟨And.left, fun hx ↦ ⟨hx, hx.elim (· ▸ h1) (· ▸ h2)⟩⟩, ← hC_hull]
      rw [hRC, hC_span] at hR_dim; omega
    · left; exact (hQ.normalCone_eq_ray_and_supportFaceSet_of_isFacet hQint he hu₁_norm h1).1
    · right; exact (hQ.normalCone_eq_ray_and_supportFaceSet_of_isFacet hQint he hu₂_norm h2).1
    · exfalso
      have hRbot : R = ⊥ := by
        rw [hReq, show ({u₁, u₂} : Set V) ∩ R = ∅ by
          ext x; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
            iff_false, not_and]; rintro (rfl | rfl) <;> assumption]; simp
      rw [hRbot, PointedCone.linearSpan_bot, finrank_bot] at hR_dim; omega
  have hu₁_e₁ : u₁ ∈ normalCone Q e₁ :=
    (mem_normalPointedCone_iff (hFK := supportFaceSet_subset Q u₁)).mp
      (hR₁_eq ▸ PointedCone.subset_hull rfl)
  have hu₂_e₂ : u₂ ∈ normalCone Q e₂ :=
    (mem_normalPointedCone_iff (hFK := supportFaceSet_subset Q u₂)).mp
      (hR₂_eq ▸ PointedCone.subset_hull rfl)
  have hcone_eq : normalCone Q {v} = {w : V | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ w = a • u₁ + b • u₂} := by
    ext w; rw [← mem_normalPointedCone_iff (hFK := hv.subset)]
    change w ∈ C ↔ _; rw [hC_hull, PointedCone.hull, Submodule.mem_span_pair]
    exact ⟨fun ⟨a, b, hab⟩ ↦ ⟨a.val, b.val, a.val_nonneg, b.val_nonneg, by simpa using hab.symm⟩,
      fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩, by simpa using hab.symm⟩⟩
  exact ⟨e₁, e₂, he₁_fac, he₂_fac, he_ne, he_inter, he_uniq,
    u₁, u₂, hu₁_norm, hu₁_e₁, hu₂_norm, hu₂_e₂, hli, hcone_eq⟩

/-- **Diamond Property**: every subfacet `G` of a full-dimensional polytope `P` is `G = F₁ ∩ F₂`
for exactly two distinct facets `F₁ ≠ F₂` of `P`, and `G` is a facet of both `F₁` and `F₂`. -/
theorem IsSubfacet.diamond_property {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) (hG : IsSubfacet P G) :
    ∃ F₁ F₂ : Set E, IsFacet P F₁ ∧ IsFacet P F₂ ∧ F₁ ≠ F₂ ∧ G = F₁ ∩ F₂ ∧
      IsFacet F₁ G ∧ IsFacet F₂ G ∧ ∀ F : Set E, IsFacet P F → G ⊆ F → F = F₁ ∨ F = F₂ := by
  let π := subfacetProj G; obtain ⟨hQ, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  obtain ⟨g₀, _, hG_img, hg₀_face, hF_bij, he_bij⟩ := hG.face_bijection_orthogonal_proj hP hPint
  obtain ⟨e₁, e₂, he₁_fac, he₂_fac, he_ne, he_inter, he_uniq, -⟩ :=
    exists_two_edges_of_vertex_finrank_eq_two (hG.finrank_orthogonal_vectorSpan hPint)
      hQ hQint hg₀_face
  obtain ⟨F₁, hF₁_face, hGF₁, hF₁_img, hF₁_pre⟩ :=
    he_bij e₁ he₁_fac.isFace (he_inter ▸ mem_singleton g₀).1
  obtain ⟨F₂, hF₂_face, hGF₂, hF₂_img, hF₂_pre⟩ :=
    he_bij e₂ he₂_fac.isFace (he_inter ▸ mem_singleton g₀).2
  have hF₁_fac : IsFacet P F₁ := (hF_bij F₁ hF₁_face hGF₁).2.2.1.mpr (hF₁_img.symm ▸ he₁_fac)
  have hF₂_fac : IsFacet P F₂ := (hF_bij F₂ hF₂_face hGF₂).2.2.1.mpr (hF₂_img.symm ▸ he₂_fac)
  have hF_inter : G = F₁ ∩ F₂ :=
    Subset.antisymm (subset_inter hGF₁ hGF₂) fun x ⟨hx₁, hx₂⟩ ↦ by
      rw [(hF_bij G hG.isFace Subset.rfl).1]; refine ⟨hF₁_fac.isFace.subset hx₁, ?_⟩
      change π x ∈ π '' G; rw [hG_img, he_inter]
      exact ⟨hF₁_img ▸ ⟨x, hx₁, rfl⟩, hF₂_img ▸ ⟨x, hx₂, rfl⟩⟩
  refine ⟨F₁, F₂, hF₁_fac, hF₂_fac, fun h ↦ he_ne (hF₁_img ▸ hF₂_img ▸ congrArg (Set.image π) h),
    hF_inter, hG.isFacet_of_isFacet_subset hF₁_fac hGF₁, hG.isFacet_of_isFacet_subset hF₂_fac hGF₂,
    fun F hF hGF ↦ ?_⟩
  have hF_spec := hF_bij F hF.isFace hGF
  rcases he_uniq (π '' F) (hF_spec.2.2.1.mp hF)
      (image_mono hGF (hG_img ▸ mem_singleton g₀)) with heq | heq
  · exact Or.inl (hF_spec.1.trans (by rw [heq, ← hF₁_pre]))
  · exact Or.inr (hF_spec.1.trans (by rw [heq, ← hF₂_pre]))

end OrthogonalProjectionAndDiamond

end Subfacets

/-! ### 3. Canonical Belts -/

section Belts

section BeltDef

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Inductive generation of **belt subfacets** from `G` in `P`: starting from `G`, one steps from a
subfacet `G'` contained in a centrally symmetric facet `F` of `P` to its reflection
`(2 • symmetryCenter F) +ᵥ (-G')` across `symmetryCenter F`. -/
inductive BeltSubfacet (P G : Set E) : Set E → Prop
  | base : BeltSubfacet P G G
  | step {G' F : Set E} :
      BeltSubfacet P G G' → IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F → G' ⊆ F →
      BeltSubfacet P G ((2 • symmetryCenter F) +ᵥ (-G'))

/-- The **canonical belt** `belt P G` generated by `G`: the set of all facets `F` of `P` containing
at least one belt subfacet `G'` generated from `G`. -/
def belt (P G : Set E) : Set (Set E) :=
  {F | IsFacet P F ∧ ∃ G', BeltSubfacet P G G' ∧ G' ⊆ F}

theorem belt_def (P G : Set E) :
    belt P G = {F | IsFacet P F ∧ ∃ G', BeltSubfacet P G G' ∧ G' ⊆ F} := rfl
@[simp, grind =] theorem mem_belt_iff {P G F : Set E} :
    F ∈ belt P G ↔ IsFacet P F ∧ ∃ G', BeltSubfacet P G G' ∧ G' ⊆ F := Iff.rfl

private lemma isFacet_neg [IsTopologicalAddGroup E] (P F : Set E) :
    IsFacet (-P) (-F) ↔ IsFacet P F := by
  let e : E ≃ᴬ[ℝ] E :=
    { toAffineEquiv := (LinearEquiv.neg ℝ).toAffineEquiv
      continuous_toFun := continuous_neg, continuous_invFun := continuous_neg }
  have himg (S : Set E) : e '' S = -S := Set.image_neg_eq_neg
  rw [← himg P, ← himg F]; exact isFacet_image_continuousAffineEquiv e P F

/-- Every `G'` generated in `BeltSubfacet P G` is a translate of `G` or `-G`. -/
theorem BeltSubfacet.exists_vadd_eq {P G G' : Set E} (h : BeltSubfacet P G G') :
    ∃ v : E, G' = v +ᵥ G ∨ G' = v +ᵥ (-G) := by
  induction h with
  | base => exact ⟨0, Or.inl (zero_vadd E G).symm⟩
  | @step G' F _ _ _ _ ih =>
    obtain ⟨v, rfl | rfl⟩ := ih
    · refine ⟨2 • symmetryCenter F - v, Or.inr ?_⟩
      ext y; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add]
      rw [show -v + -(-(2 • symmetryCenter F) + y) = -(-(2 • symmetryCenter F - v) + y) by abel]
    · refine ⟨2 • symmetryCenter F - v, Or.inl ?_⟩
      ext y; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_neg, vadd_eq_add]
      rw [show -(-v + -(-(2 • symmetryCenter F) + y)) = -(2 • symmetryCenter F - v) + y by abel]

/-- Every `G'` generated in `BeltSubfacet P G` has the same `vectorSpan ℝ` as `G`. -/
theorem BeltSubfacet.vectorSpan_eq {P G G' : Set E} (h : BeltSubfacet P G G') :
    vectorSpan ℝ G' = vectorSpan ℝ G := by
  have hvadd (v : E) (S : Set E) : vectorSpan ℝ (v +ᵥ S) = vectorSpan ℝ S := by
    rw [vectorSpan_def, vectorSpan_def]; congr 1; ext w
    simp only [Set.mem_vsub, Set.mem_vadd_set, vadd_eq_add, vsub_eq_sub]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hw⟩ ↦ ⟨x, hx, y, hy, by rw [← hw]; abel⟩,
      fun ⟨x, hx, y, hy, hw⟩ ↦ ⟨v + x, ⟨x, hx, rfl⟩, v + y, ⟨y, hy, rfl⟩, by rw [← hw]; abel⟩⟩
  have hneg (S : Set E) : vectorSpan ℝ (-S) = vectorSpan ℝ S := by
    rw [vectorSpan_def, vectorSpan_def]; congr 1; ext w
    simp only [Set.mem_vsub, Set.mem_neg, vsub_eq_sub]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨-b, hb, -a, ha, by rw [← h]; abel⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨-b, by simpa using hb, -a, by simpa using ha, by rw [← h]; abel⟩⟩
  obtain ⟨v, rfl | rfl⟩ := h.exists_vadd_eq
  · exact hvadd v G
  · rw [hvadd, hneg]

end BeltDef

section BeltProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every `G'` generated in `BeltSubfacet P G` is again a subfacet of `P`. -/
theorem BeltSubfacet.isSubfacet {P G G' : Set E} (hP : IsPolytope P)
    (hG : IsSubfacet P G) (h : BeltSubfacet P G G') : IsSubfacet P G' := by
  induction h with
  | base => exact hG
  | @step G' F _ hF hFsym hGF ih =>
    have h3 : IsFacet ((2 • symmetryCenter F) +ᵥ (-F)) ((2 • symmetryCenter F) +ᵥ (-G')) :=
      (isFacet_vadd (2 • symmetryCenter F) (-F) (-G')).mpr
        ((isFacet_neg F G').mpr (ih.isFacet_of_isFacet_subset hF hGF))
    rw [← eq_two_smul_symmetryCenter_vadd_neg hFsym] at h3
    exact hF.isSubfacet_of_isFacet hP h3

omit [FiniteDimensional ℝ E] in
/-- Every belt of a convex polytope is finite. -/
theorem belt_finite {P G : Set E} (hP : IsPolytope P) : (belt P G).Finite :=
  hP.finite_facets.subset fun _ h ↦ h.1

omit [FiniteDimensional ℝ E] in
/-- Every facet in `belt P G` satisfies `vectorSpan ℝ G ≤ vectorSpan ℝ F`. -/
theorem belt_subset_setOf_isFacet_vectorSpan_le {P G : Set E} :
    belt P G ⊆ {F : Set E | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F} := by
  rintro F ⟨hF, G', hG', hGF⟩; exact ⟨hF, hG'.vectorSpan_eq ▸ vectorSpan_mono ℝ hGF⟩

private lemma exists_two_extremePoints_of_finrank_vectorSpan_eq_one {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hK : IsPolytope K) (hdim : Module.finrank ℝ (vectorSpan ℝ K) = 1) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ K.extremePoints ℝ = {v₁, v₂} ∧ K = convexHull ℝ {v₁, v₂} := by
  have hnot_sub : ¬ (K.extremePoints ℝ).Subsingleton := fun hsub ↦ by
    have hKsub : K.Subsingleton := by
      rw [hK.convexHull_extremePoints]
      rcases hsub.eq_empty_or_singleton with h0 | ⟨x, hx⟩ <;> simp [*]
    have h0 : Module.finrank ℝ (vectorSpan ℝ K) = 0 := by
      rw [← affineDim_def, affineDim_eq_zero_iff_subsingleton]; exact hKsub
    omega
  obtain ⟨v₁, hv₁, v₂, hv₂, h12⟩ := Set.not_subsingleton_iff.mp hnot_sub
  have hall : ∀ w ∈ K.extremePoints ℝ, w = v₁ ∨ w = v₂ := fun w hw ↦ by
    by_contra hne; push Not at hne
    have hsp : Submodule.span ℝ ({v₂ - v₁} : Set V) = vectorSpan ℝ K :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hv₂.1 hv₁.1)))
        (by rw [finrank_span_singleton (sub_ne_zero.mpr h12.symm), hdim])
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hsp.symm ▸ vsub_mem_vectorSpan ℝ hw.1 hv₁.1)
    have hweq : w = v₁ + t • (v₂ - v₁) := eq_add_of_sub_eq' ht.symm
    have ht0 : t ≠ 0 := fun h0 ↦ hne.1 (by rw [hweq, h0, zero_smul, add_zero])
    have ht1 : t ≠ 1 := fun h1 ↦ hne.2 (by rw [hweq, h1, one_smul, add_sub_cancel])
    rcases lt_or_gt_of_ne ht0 with htneg | htpos
    · have h1mt : 0 < 1 - t := by linarith
      refine hne.1 (hv₁.2 hw.1 hv₂.1 ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr h1mt,
        mul_pos (neg_pos.mpr htneg) (inv_pos.mpr h1mt), by field_simp; ring, ?_⟩)
      rw [hweq]; have hc1 : (1 - t)⁻¹ * (1 - t) = 1 := inv_mul_cancel₀ h1mt.ne'
      have hc2 : (1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹ = 0 := by ring
      calc (1 - t)⁻¹ • (v₁ + t • (v₂ - v₁)) + ((-t) * (1 - t)⁻¹) • v₂
          = ((1 - t)⁻¹ * (1 - t)) • v₁ + ((1 - t)⁻¹ * t + (-t) * (1 - t)⁻¹) • v₂ := by module
        _ = v₁ := by rw [hc1, hc2]; simp
    · rcases lt_or_gt_of_ne ht1 with htlt1 | htgt1
      · exact hne.1 (hw.2 hv₁.1 hv₂.1
          ⟨1 - t, t, sub_pos.mpr htlt1, htpos, sub_add_cancel 1 t, by rw [hweq]; module⟩).symm
      · refine h12 (hv₂.2 hv₁.1 hw.1 ⟨1 - t⁻¹, t⁻¹, sub_pos.mpr (inv_lt_one_of_one_lt₀ htgt1),
          inv_pos.mpr htpos, sub_add_cancel 1 t⁻¹, ?_⟩)
        rw [hweq, smul_add, smul_smul, smul_sub, inv_mul_cancel₀ htpos.ne']; module
  have hext : K.extremePoints ℝ = {v₁, v₂} :=
    Subset.antisymm hall (fun _ hx ↦ hx.elim (· ▸ hv₁) (· ▸ hv₂))
  exact ⟨v₁, v₂, h12, hext, hext ▸ hK.convexHull_extremePoints⟩

private lemma symmetryCenter_segment_swap {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} (hK : IsPolytope K) {v₁ v₂ : V} (hext : K.extremePoints ℝ = {v₁, v₂}) :
    2 • symmetryCenter K - v₁ = v₂ := by
  have hK_eq : K = convexHull ℝ {v₁, v₂} := hext ▸ hK.convexHull_extremePoints
  let c : V := (1 / 2 : ℝ) • (v₁ + v₂)
  have h2c : 2 • c = v₁ + v₂ := by dsimp [c]; rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hrefl : (fun y : V ↦ 2 • c - y) '' K = K := by
    let T : V →ᵃ[ℝ] V :=
      { toFun := fun y ↦ v₁ + v₂ - y, linear := -LinearMap.id
        map_vadd' := fun p v ↦ by
          simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.id_apply]; abel }
    rw [h2c]; change T '' K = K; rw [hK_eq, T.image_convexHull]; congr 1
    ext y; simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨z, hz, hzy⟩ ↦ hz.elim (fun h ↦ Or.inr ?_) (fun h ↦ Or.inl ?_),
      fun hy ↦ hy.elim (fun h ↦ ⟨v₂, Or.inr rfl, ?_⟩) (fun h ↦ ⟨v₁, Or.inl rfl, ?_⟩)⟩
    · rw [← hzy, h]; change v₁ + v₂ - v₁ = v₂; abel
    · rw [← hzy, h]; change v₁ + v₂ - v₂ = v₁; abel
    · rw [h]; change v₁ + v₂ - v₂ = v₁; abel
    · rw [h]; change v₁ + v₂ - v₁ = v₂; abel
  have hc_eq : c = symmetryCenter K :=
    eq_symmetryCenter_of_reflect_eq ⟨v₁, hK_eq ▸ subset_convexHull ℝ _ (Or.inl rfl)⟩
      hK.isCompact.isBounded hrefl
  rw [← hc_eq, h2c]; abel

private lemma open_wedge_around_edge_normal {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V = 2) {u u_a u_b w : V}
    (hu : ‖u‖ = 1) (hw : w ≠ 0) (huw : ⟪w, u⟫ = 0) (hua : ⟪w, u_a⟫ < 0) (hub : 0 < ⟪w, u_b⟫) :
    ∃ W : Set V, IsOpen W ∧ u ∈ W ∧
      W ⊆ {z : V | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • u + t • u_a} ∪
          {z : V | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • u + t • u_b} := by
  have huw' : ⟪u, w⟫ = 0 := by rwa [real_inner_comm]
  have hdecomp (z : V) : z = ⟪z, u⟫ • u + (⟪z, w⟫ / ‖w‖ ^ 2) • w := by
    let r : V := z - (⟪z, u⟫ • u + (⟪z, w⟫ / ‖w‖ ^ 2) • w)
    have hru : ⟪r, u⟫ = 0 := by
      dsimp [r]; rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        huw, mul_zero, add_zero, real_inner_self_eq_norm_sq, hu]; ring
    have hrw : ⟪r, w⟫ = 0 := by
      dsimp [r]; rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        huw', mul_zero, zero_add, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))]; ring
    have hli : LinearIndependent ℝ ![u, w] := by
      rw [Fintype.linearIndependent_iff]; intro f hf
      have h0 : f 0 = 0 := by
        have h := congrArg (⟪·, u⟫) hf
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left,
          real_inner_smul_left, huw, mul_zero, add_zero, real_inner_self_eq_norm_sq, hu, one_pow,
          mul_one, inner_zero_left] at h; exact h
      have h1 : f 1 = 0 := by
        have h := congrArg (⟪·, w⟫) hf
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, inner_add_left,
          real_inner_smul_left, huw', mul_zero, zero_add, real_inner_self_eq_norm_sq,
          inner_zero_left] at h
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
      intro i; fin_cases i <;> assumption
    have htop : Submodule.span ℝ ({u, w} : Set V) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      rw [show ({u, w} : Set V) = Set.range ![u, w] by
          ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩,
        finrank_span_eq_card hli, Fintype.card_fin, hV]
    have hr_all : ∀ y : V, ⟪r, y⟫ = 0 := fun y ↦ by
      refine Submodule.span_induction (fun _ hv ↦ ?_) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [real_inner_smul_right, ha, mul_zero])
        (htop ▸ Submodule.mem_top : y ∈ Submodule.span ℝ ({u, w} : Set V))
      rcases hv with rfl | rfl <;> assumption
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hr_all r))
  have hw2 : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  set α_a : ℝ := ⟪u_a, u⟫; set β_a : ℝ := ⟪u_a, w⟫ / ‖w‖ ^ 2
  set α_b : ℝ := ⟪u_b, u⟫; set β_b : ℝ := ⟪u_b, w⟫ / ‖w‖ ^ 2
  have hβ_a : β_a < 0 := div_neg_of_neg_of_pos (by rwa [real_inner_comm]) hw2
  have hβ_b : 0 < β_b := div_pos (by rwa [real_inner_comm]) hw2
  set M : ℝ := max (|α_a| / (-β_a)) (|α_b| / β_b) + 1
  have hM_a : |α_a| / (-β_a) < M := (le_max_left _ _).trans_lt (lt_add_one _)
  have hM_b : |α_b| / β_b < M := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨{z : V | M * |⟪z, w⟫ / ‖w‖ ^ 2| < ⟪z, u⟫},
    isOpen_lt (continuous_const.mul ((continuous_id.inner continuous_const).div_const _).abs)
      (continuous_id.inner continuous_const),
    by change M * |⟪u, w⟫ / ‖w‖ ^ 2| < ⟪u, u⟫
       rw [huw', zero_div, abs_zero, mul_zero, real_inner_self_eq_norm_sq, hu, one_pow]
       exact zero_lt_one,
    fun z hz ↦ ?_⟩
  change M * |⟪z, w⟫ / ‖w‖ ^ 2| < ⟪z, u⟫ at hz
  set c : ℝ := ⟪z, u⟫; set t : ℝ := ⟪z, w⟫ / ‖w‖ ^ 2
  have hz_eq : z = c • u + t • w := hdecomp z
  rcases le_total t 0 with ht | ht
  · left; let r₂ : ℝ := t / β_a; let r₁ : ℝ := c - α_a * r₂
    have hr₂ : 0 ≤ r₂ := div_nonneg_of_nonpos ht hβ_a.le
    have hle_M : α_a * r₂ ≤ M * |t| := calc
      α_a * r₂ ≤ |α_a| * r₂ := mul_le_mul_of_nonneg_right (le_abs_self _) hr₂
      _ = (|α_a| / (-β_a)) * (-t) := by
          rw [show r₂ = (-t) / (-β_a) from (neg_div_neg_eq t β_a).symm]; ring
      _ ≤ M * |t| := by
          rw [abs_of_nonpos ht]; exact mul_le_mul_of_nonneg_right hM_a.le (neg_nonneg.mpr ht)
    have hua_eq : u_a = α_a • u + β_a • w := hdecomp u_a
    refine ⟨r₁, r₂, by linarith, hr₂, ?_⟩
    rw [hz_eq, hua_eq, (div_mul_cancel₀ t hβ_a.ne).symm]; dsimp [r₁, r₂]; module
  · right; let r₂ : ℝ := t / β_b; let r₁ : ℝ := c - α_b * r₂
    have hr₂ : 0 ≤ r₂ := div_nonneg ht hβ_b.le
    have hle_M : α_b * r₂ ≤ M * |t| := calc
      α_b * r₂ ≤ |α_b| * r₂ := mul_le_mul_of_nonneg_right (le_abs_self _) hr₂
      _ = (|α_b| / β_b) * t := by dsimp [r₂]; ring
      _ ≤ M * |t| := by rw [abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_right hM_b.le ht
    have hub_eq : u_b = α_b • u + β_b • w := hdecomp u_b
    refine ⟨r₁, r₂, by linarith, hr₂, ?_⟩
    rw [hz_eq, hub_eq, (div_mul_cancel₀ t hβ_b.ne').symm]; dsimp [r₁, r₂]; module

private lemma open_wedge_in_cone {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 2) {u₁ u₂ : V}
    (hli : LinearIndependent ℝ ![u₁, u₂]) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ W : Set V, IsOpen W ∧ a • u₁ + b • u₂ ∈ W ∧
      W ⊆ {z : V | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • u₁ + t • u₂} := by
  let b₂ : Module.Basis (Fin 2) ℝ V :=
    Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hV])).ge
  have hb₀ : b₂ 0 = u₁ := by simp [b₂]
  have hb₁ : b₂ 1 = u₂ := by simp [b₂]
  have hcont (i : Fin 2) : Continuous (fun z : V ↦ b₂.repr z i) :=
    (b₂.coord i).continuous_of_finiteDimensional
  refine ⟨{z : V | 0 < b₂.repr z 0} ∩ {z : V | 0 < b₂.repr z 1},
    (isOpen_lt continuous_const (hcont 0)).inter (isOpen_lt continuous_const (hcont 1)), ?_,
    fun z ⟨hz0, hz1⟩ ↦ ⟨b₂.repr z 0, b₂.repr z 1, hz0.le, hz1.le, ?_⟩⟩
  · constructor <;> simp [← hb₀, ← hb₁, map_add, map_smul, ha, hb]
  · conv_lhs => rw [← b₂.sum_repr z, Fin.sum_univ_two, hb₀, hb₁]

private lemma open_wedge_at_edge {P G G' : Set E} {v : (vectorSpan ℝ G)ᗮ}
    {e e_a : Set (vectorSpan ℝ G)ᗮ} {u u_a : (vectorSpan ℝ G)ᗮ}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G)
    (hG'b : BeltSubfacet P G G') (hG'img : subfacetProj G '' G' = {v})
    (hQ : IsPolytope (subfacetProj G '' P)) (hQint : (interior (subfacetProj G '' P)).Nonempty)
    (he_fac : IsFacet (subfacetProj G '' P) e) (hea_fac : IsFacet (subfacetProj G '' P) e_a)
    (he_inter : {v} = e ∩ e_a)
    (hu_norm : ‖u‖ = 1) (hu_in : u ∈ normalCone (subfacetProj G '' P) e)
    (hua_norm : ‖u_a‖ = 1) (hua_in : u_a ∈ normalCone (subfacetProj G '' P) e_a)
    (hcone_v : normalCone (subfacetProj G '' P) {v} =
      {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • u + t • u_a}) :
    u ∈ interior (⋃ w ∈ {w | ∃ G₁, BeltSubfacet P G G₁ ∧ subfacetProj G '' G₁ = {w}},
      normalCone (subfacetProj G '' P) {w}) := by
  let π := subfacetProj G; let Q := π '' P
  have hV2 : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := hG.finrank_orthogonal_vectorSpan hPint
  have hG'_sf := hG'b.isSubfacet hP hG
  obtain ⟨g', hg'_ext, hG'g', _, hF'_bij, he'_bij⟩ :=
    face_bijection_of_vectorSpan_eq hP hPint hG hG'_sf hG'b.vectorSpan_eq
  have hvg' : v = g' := singleton_eq_singleton_iff.mp (hG'img.symm.trans hG'g')
  have hv_e : v ∈ e := (he_inter ▸ mem_singleton v).1
  obtain ⟨F, hF_face, hG'F, hF_img, _⟩ := he'_bij e he_fac.isFace (hvg' ▸ hv_e)
  have hF_fac : IsFacet P F := (hF'_bij F hF_face hG'F).2.2.1.mpr (hF_img.symm ▸ he_fac)
  let G'' := (2 • symmetryCenter F) +ᵥ (-G')
  have hG''_b : BeltSubfacet P G G'' := .step hG'b hF_fac (hFacSym F hF_fac) hG'F
  have hG''_sub : G'' ⊆ F := by
    conv_rhs => rw [eq_two_smul_symmetryCenter_vadd_neg (hFacSym F hF_fac)]
    exact vadd_set_mono (neg_subset_neg.mpr hG'F)
  obtain ⟨g'', _, hG''g'', hg''_face, -⟩ :=
    face_bijection_of_vectorSpan_eq hP hPint hG (hG''_b.isSubfacet hP hG) hG''_b.vectorSpan_eq
  have hg''_e : g'' ∈ e := by
    have : π '' G'' ⊆ π '' F := image_mono hG''_sub
    rwa [hG''g'', hF_img, singleton_subset_iff] at this
  have hv_ne_g'' : v ≠ g'' := by
    obtain ⟨x₀, hx₀G'⟩ := hG'_sf.nonempty
    have hv_eq : v = π x₀ := (singleton_eq_singleton_iff.mp
      ((image_subfacetProj_eq_singleton_of_vectorSpan_le G hG'b.vectorSpan_eq.le hx₀G').symm.trans
        hG'img)).symm
    have hg''_eq : g'' = 2 • π (symmetryCenter F) - π x₀ := by
      have himg : π (2 • symmetryCenter F - x₀) ∈ π '' G'' :=
        ⟨_, ⟨-x₀, by simpa using hx₀G', by simp only [vadd_eq_add, two_smul]; abel⟩, rfl⟩
      rw [hG''g'', mem_singleton_iff] at himg; rw [← himg, map_sub, map_nsmul]
    have hdim_e : Module.finrank ℝ (vectorSpan ℝ e) = 1 := by
      have h1 := he_fac.finrank_vectorSpan
      have hdimQ : Module.finrank ℝ (vectorSpan ℝ (subfacetProj G '' P)) = 2 := by
        rw [vectorSpan_eq_top_of_nonempty_interior' hQint, finrank_top, hV2]
      omega
    obtain ⟨p, q, hpq_ne, hpq_ext, _⟩ :=
      exists_two_extremePoints_of_finrank_vectorSpan_eq_one (hQ.of_isFace he_fac.isFace) hdim_e
    have hv_ext : v ∈ e.extremePoints ℝ := by
      rw [he_fac.isFace.extremePoints_eq]; exact ⟨hvg' ▸ hg'_ext, hv_e⟩
    have hc_eq : π (symmetryCenter F) = symmetryCenter e := by
      refine eq_symmetryCenter_of_reflect_eq he_fac.nonempty
        (hQ.of_isFace he_fac.isFace).isCompact.isBounded ?_
      rw [← hF_img]; ext y; simp only [mem_image]
      exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨2 • symmetryCenter F - x,
          two_smul_symmetryCenter_sub_mem (hFacSym F hF_fac) hx, by rw [← hxy, map_sub, map_nsmul]⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨π (2 • symmetryCenter F - x),
          ⟨_, two_smul_symmetryCenter_sub_mem (hFacSym F hF_fac) hx, rfl⟩,
          by rw [← hxy, map_sub, map_nsmul, sub_sub_cancel]⟩⟩
    have hv_g''_eq : 2 • symmetryCenter e - v = g'' := by rw [← hc_eq, hg''_eq, hv_eq]
    rw [hpq_ext] at hv_ext
    rcases hv_ext with rfl | rfl
    · rw [symmetryCenter_segment_swap (hQ.of_isFace he_fac.isFace) hpq_ext] at hv_g''_eq
      exact hv_g''_eq ▸ hpq_ne
    · rw [symmetryCenter_segment_swap (hQ.of_isFace he_fac.isFace)
        (by rw [hpq_ext, Set.pair_comm])] at hv_g''_eq
      exact hv_g''_eq ▸ hpq_ne.symm
  obtain ⟨ea, eb, hea_fac', heb_fac', heab_ne, heab_inter, heab_uniq,
    ua, ub, hua_norm', hua_ea, hub_norm', hub_eb, _, hcone_g''⟩ :=
    exists_two_edges_of_vertex_finrank_eq_two hV2 hQ hQint hg''_face
  obtain ⟨e_b, u_b, heb_fac, _, heb_inter, hub_norm, hub_in, hcone_other⟩ :
      ∃ e_o u_o, IsFacet Q e_o ∧ e_o ≠ e ∧ {g''} = e ∩ e_o ∧ ‖u_o‖ = 1 ∧ u_o ∈ normalCone Q e_o ∧
        normalCone Q {g''} = {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • u + t • u_o} := by
    rcases heab_uniq e he_fac hg''_e with rfl | rfl
    · refine ⟨eb, ub, heb_fac', heab_ne.symm, heab_inter, hub_norm', hub_eb, ?_⟩
      have hua_eq : ua = u := (hQ.existsUnique_unit_normal_of_isFacet hQint hea_fac').unique
        ⟨hua_norm', hua_ea⟩ ⟨hu_norm, hu_in⟩
      rw [hcone_g'', hua_eq]
    · refine ⟨ea, ua, hea_fac', heab_ne, by rw [Set.inter_comm]; exact heab_inter,
        hua_norm', hua_ea, ?_⟩
      have hub_eq : ub = u := (hQ.existsUnique_unit_normal_of_isFacet hQint heb_fac').unique
        ⟨hub_norm', hub_eb⟩ ⟨hu_norm, hu_in⟩
      rw [hcone_g'', hub_eq]; ext z; simp only [mem_ofPred_eq]
      exact ⟨fun ⟨s, t, hs, ht, h⟩ ↦ ⟨t, s, ht, hs, by rw [h, add_comm]⟩,
        fun ⟨s, t, hs, ht, h⟩ ↦ ⟨t, s, ht, hs, by rw [h, add_comm]⟩⟩
  let w := g'' - v
  have hwu : ⟪w, u⟫ = 0 := by
    have h1 := (mem_normalCone_iff_forall he_fac.isFace.subset).mp hu_in
    change ⟪g'' - v, u⟫ = 0; rw [inner_sub_left]
    linarith [h1 g'' hg''_e v (he_fac.isFace.subset hv_e),
      h1 v hv_e g'' (he_fac.isFace.subset hg''_e)]
  have hwua : ⟪w, u_a⟫ < 0 := by
    have hg''_not : g'' ∉ e_a := fun h ↦ hv_ne_g''
      (mem_singleton_iff.mp (he_inter.symm ▸ ⟨hg''_e, h⟩)).symm
    have h1 := (mem_normalCone_iff_forall hea_fac.isFace.subset).mp hua_in v
      (he_inter ▸ mem_singleton v).2
    change ⟪g'' - v, u_a⟫ < 0; rw [inner_sub_left, sub_lt_zero]
    refine lt_of_le_of_ne (h1 g'' (he_fac.isFace.subset hg''_e)) fun heq ↦ hg''_not ?_
    rw [(hQ.normalCone_eq_ray_and_supportFaceSet_of_isFacet hQint hea_fac hua_norm hua_in).1,
      mem_supportFaceSet_iff]
    exact ⟨he_fac.isFace.subset hg''_e, fun y hyQ ↦ heq.symm ▸ h1 y hyQ⟩
  have hwub : 0 < ⟪w, u_b⟫ := by
    have hv_not : v ∉ e_b := fun h ↦ hv_ne_g'' (mem_singleton_iff.mp (heb_inter.symm ▸ ⟨hv_e, h⟩))
    have h1 := (mem_normalCone_iff_forall heb_fac.isFace.subset).mp hub_in g''
      (heb_inter ▸ mem_singleton g'').2
    change 0 < ⟪g'' - v, u_b⟫; rw [inner_sub_left, sub_pos]
    refine lt_of_le_of_ne (h1 v (he_fac.isFace.subset hv_e)) fun heq ↦ hv_not ?_
    rw [(hQ.normalCone_eq_ray_and_supportFaceSet_of_isFacet hQint heb_fac hub_norm hub_in).1,
      mem_supportFaceSet_iff]
    exact ⟨he_fac.isFace.subset hv_e, fun y hyQ ↦ heq ▸ h1 y hyQ⟩
  obtain ⟨W, hW_open, hu_W, hW_sub⟩ :=
    open_wedge_around_edge_normal hV2 hu_norm (sub_ne_zero.mpr hv_ne_g''.symm) hwu hwua hwub
  refine mem_interior.mpr ⟨W, hW_sub.trans (union_subset ?_ ?_), hW_open, hu_W⟩
  · intro z hz; refine mem_biUnion ⟨G', hG'b, hG'img⟩ ?_; rwa [hcone_v]
  · intro z hz; refine mem_biUnion ⟨G'', hG''_b, hG''g''⟩ ?_; rwa [hcone_other]

/-- **Belt characterization & edge bijection**: for a convex polytope `P` with nonempty interior
whose facets are all centrally symmetric, and any subfacet `G` of `P`,
1. `belt P G = {F | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F}`, and
2. `F ↦ subfacetProj G '' F` maps `belt P G` bijectively onto
   `{e | IsFacet (subfacetProj G '' P) e}`. -/
theorem belt_eq_and_bijOn_facets_proj {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G) :
    belt P G = {F : Set E | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F} ∧
      Set.BijOn (fun F : Set E ↦ subfacetProj G '' F) (belt P G)
        {e : Set (vectorSpan ℝ G)ᗮ | IsFacet (subfacetProj G '' P) e} := by
  classical
  let π := subfacetProj G; let Q := π '' P
  obtain ⟨hQ, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  have hV2 : Module.finrank ℝ (vectorSpan ℝ G)ᗮ = 2 := hG.finrank_orthogonal_vectorSpan hPint
  let V_reach : Set (vectorSpan ℝ G)ᗮ := {v | ∃ G', BeltSubfacet P G G' ∧ π '' G' = {v}}
  have hV_fin : V_reach.Finite := hQ.extremePoints_finite.subset fun v ⟨G', hG'b, hG'img⟩ ↦ by
    obtain ⟨g', hg'_ext, hG'g', -⟩ := face_bijection_of_vectorSpan_eq hP hPint hG
      (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
    exact (singleton_eq_singleton_iff.mp (hG'img.symm.trans hG'g')) ▸ hg'_ext
  let A : Set (vectorSpan ℝ G)ᗮ := ⋃ v ∈ V_reach, normalCone Q {v}
  have hA_closed : IsClosed A := hV_fin.isClosed_biUnion fun v _ ↦ isClosed_normalCone Q {v}
  have hS_sub : Metric.sphere (0 : (vectorSpan ℝ G)ᗮ) 1 ⊆ A := by
    have hconn : IsConnected (Metric.sphere (0 : (vectorSpan ℝ G)ᗮ) 1) :=
      isConnected_sphere (by rw [← Module.finrank_eq_rank, hV2]; norm_num) 0 zero_le_one
    obtain ⟨g₀, _, hG₀_img, hg₀_face, -⟩ := face_bijection_of_vectorSpan_eq hP hPint hG hG rfl
    obtain ⟨_, _, _, _, _, _, _, u₀, _, hu₀_norm, _, _, _, _, hcone₀⟩ :=
      exists_two_edges_of_vertex_finrank_eq_two hV2 hQ hQint hg₀_face
    have hu₀_in : u₀ ∈ Metric.sphere (0 : (vectorSpan ℝ G)ᗮ) 1 ∩ A :=
      ⟨by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_norm,
        mem_biUnion ⟨G, .base, hG₀_img⟩
          (by rw [hcone₀]; exact ⟨1, 0, zero_le_one, le_rfl, by simp⟩)⟩
    have hsub_int : Metric.sphere (0 : (vectorSpan ℝ G)ᗮ) 1 ∩ A ⊆ interior A := by
      rintro u ⟨hu_sph, huA⟩
      have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
      obtain ⟨v, ⟨G', hG'b, hG'img⟩, hu_nv⟩ := mem_iUnion₂.mp huA
      obtain ⟨g', _, hG'g', hg'_face, -⟩ := face_bijection_of_vectorSpan_eq hP hPint hG
        (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
      have hvg' : v = g' := singleton_eq_singleton_iff.mp (hG'img.symm.trans hG'g'); subst hvg'
      obtain ⟨e₁, e₂, he₁_fac, he₂_fac, _, he_inter, _,
        u₁, u₂, hu₁_norm, hu₁_e₁, hu₂_norm, hu₂_e₂, hli, hcone⟩ :=
        exists_two_edges_of_vertex_finrank_eq_two hV2 hQ hQint hg'_face
      rw [hcone] at hu_nv; obtain ⟨a, b, ha, hb, rfl⟩ := hu_nv
      by_cases ha0 : a = 0
      · subst ha0; rw [zero_smul, zero_add] at hu_norm ⊢
        have hb1 : b = 1 := by
          rw [norm_smul, Real.norm_of_nonneg hb, hu₂_norm, mul_one] at hu_norm; exact hu_norm
        subst hb1; rw [one_smul]
        have hcone' : normalCone Q {v} = {z | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ z = s • u₂ + t • u₁} := by
          rw [hcone]; ext z; simp only [mem_ofPred_eq]
          exact ⟨fun ⟨s, t, hs, ht, h⟩ ↦ ⟨t, s, ht, hs, by rw [h, add_comm]⟩,
            fun ⟨s, t, hs, ht, h⟩ ↦ ⟨t, s, ht, hs, by rw [h, add_comm]⟩⟩
        exact open_wedge_at_edge hP hPint hFacSym hG hG'b hG'img hQ hQint he₂_fac he₁_fac
          (by rw [Set.inter_comm]; exact he_inter) hu₂_norm hu₂_e₂ hu₁_norm hu₁_e₁ hcone'
      · by_cases hb0 : b = 0
        · subst hb0; rw [zero_smul, add_zero] at hu_norm ⊢
          have ha1 : a = 1 := by
            rw [norm_smul, Real.norm_of_nonneg ha, hu₁_norm, mul_one] at hu_norm; exact hu_norm
          subst ha1; rw [one_smul]
          exact open_wedge_at_edge hP hPint hFacSym hG hG'b hG'img hQ hQint he₁_fac he₂_fac
            he_inter hu₁_norm hu₁_e₁ hu₂_norm hu₂_e₂ hcone
        · obtain ⟨W, hW_open, hW_mem, hW_sub⟩ := open_wedge_in_cone hV2 hli
            (lt_of_le_of_ne ha (Ne.symm ha0)) (lt_of_le_of_ne hb (Ne.symm hb0))
          exact mem_interior.mpr ⟨W, fun z hz ↦ mem_biUnion ⟨G', hG'b, hG'img⟩
            (hcone ▸ hW_sub hz), hW_open, hW_mem⟩
    have hcov : Metric.sphere (0 : (vectorSpan ℝ G)ᗮ) 1 ⊆ interior A ∪ Aᶜ := fun u hu ↦
      if huA : u ∈ A then Or.inl (hsub_int ⟨hu, huA⟩) else Or.inr huA
    exact (hconn.isPreconnected.subset_left_of_subset_union isOpen_interior hA_closed.isOpen_compl
      (Disjoint.mono_left interior_subset disjoint_compl_right) hcov
      ⟨u₀, hu₀_in.1, hsub_int hu₀_in⟩).trans interior_subset
  have hbelt_eq : belt P G = {F : Set E | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F} := by
    refine Subset.antisymm belt_subset_setOf_isFacet_vectorSpan_le fun F ⟨hF, hspan⟩ ↦ ?_
    obtain ⟨ξ, ⟨hξ_norm, hξ_mem⟩, -⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
    let u : (vectorSpan ℝ G)ᗮ := ⟨ξ, (Submodule.orthogonal_le hspan)
      (normalCone_subset_orthogonal_vectorSpan P F hξ_mem)⟩
    obtain ⟨v, ⟨G', hG'b, hG'img⟩, hu_nv⟩ := mem_iUnion₂.mp <|
      hS_sub (by simpa [Metric.mem_sphere, dist_zero_right] using hξ_norm : u ∈ _)
    have hG'F : G' ⊆ F := fun x hxG' ↦ by
      have hx_img : π x = v := mem_singleton_iff.mp (hG'img ▸ ⟨x, hxG', rfl⟩)
      rw [(hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hξ_norm hξ_mem).1,
        mem_supportFaceSet_iff]
      refine ⟨(hG'b.isSubfacet hP hG).isFace.subset hxG', fun y hyP ↦ ?_⟩
      change ⟪y, (u : E)⟫ ≤ ⟪x, (u : E)⟫
      rw [← inner_subfacetProj_left G y u, ← inner_subfacetProj_left G x u, hx_img]
      exact (mem_supportFaceSet_iff.mp (hu_nv (mem_singleton v))).2 (π y) ⟨y, hyP, rfl⟩
    exact ⟨hF, G', hG'b, hG'F⟩
  refine ⟨hbelt_eq, ?_, ?_, ?_⟩
  · rintro F ⟨hF, G', hG'b, hG'F⟩
    obtain ⟨_, _, _, _, hF_bij, _⟩ :=
      face_bijection_of_vectorSpan_eq hP hPint hG (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
    exact (hF_bij F hF.isFace hG'F).2.2.1.mp hF
  · rintro F₁ ⟨hF₁, G₁, hG₁b, hG₁F⟩ F₂ ⟨hF₂, G₂, hG₂b, hG₂F⟩ hEq
    obtain ⟨_, _, _, _, hF₁_bij, _⟩ :=
      face_bijection_of_vectorSpan_eq hP hPint hG (hG₁b.isSubfacet hP hG) hG₁b.vectorSpan_eq
    obtain ⟨_, _, _, _, hF₂_bij, _⟩ :=
      face_bijection_of_vectorSpan_eq hP hPint hG (hG₂b.isSubfacet hP hG) hG₂b.vectorSpan_eq
    exact (hF₁_bij F₁ hF₁.isFace hG₁F).1.trans
      (by dsimp at hEq; rw [hEq, ← (hF₂_bij F₂ hF₂.isFace hG₂F).1])
  · rintro e he
    obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hQ.existsUnique_unit_normal_of_isFacet hQint he
    obtain ⟨v, ⟨G', hG'b, hG'img⟩, hu_nv⟩ := mem_iUnion₂.mp <|
      hS_sub (by simpa [Metric.mem_sphere, dist_zero_right] using hu_norm : u ∈ _)
    have hv_e : v ∈ e :=
      (hQ.normalCone_eq_ray_and_supportFaceSet_of_isFacet hQint he hu_norm hu_mem).1 ▸
        hu_nv (mem_singleton v)
    obtain ⟨g', _, hG'g', _, hF_bij, he_bij⟩ :=
      face_bijection_of_vectorSpan_eq hP hPint hG (hG'b.isSubfacet hP hG) hG'b.vectorSpan_eq
    obtain ⟨F, hF_face, hG'F, hF_img, _⟩ :=
      he_bij e he.isFace (singleton_eq_singleton_iff.mp (hG'img.symm.trans hG'g') ▸ hv_e)
    exact ⟨F, ⟨(hF_bij F hF_face hG'F).2.2.1.mpr (hF_img.symm ▸ he), G', hG'b, hG'F⟩, hF_img⟩

/-- `belt P G` equals `{F | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F}` under central
symmetry of all facets of `P`. -/
theorem belt_eq_setOf_isFacet_vectorSpan_le {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G) :
    belt P G = {F : Set E | IsFacet P F ∧ vectorSpan ℝ G ≤ vectorSpan ℝ F} :=
  (belt_eq_and_bijOn_facets_proj hP hPint hFacSym hG).1

private lemma even_ncard_of_fixed_point_free_involution {α : Type*} {S : Set α}
    (hfin : S.Finite) (f : α → α) (hf_maps : Set.MapsTo f S S)
    (hf_inv : ∀ x ∈ S, f (f x) = x) (hf_ne : ∀ x ∈ S, f x ≠ x) :
    ∃ m : ℕ, S.ncard = 2 * m := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, S.ncard = n := ⟨S.ncard, rfl⟩
  induction n using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hemp : S = ∅
    · subst hemp; exact ⟨0, by simp⟩
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hemp
    have hfx : f x ∈ S := hf_maps hx; have hne : f x ≠ x := hf_ne x hx
    let S' := S \ {x, f x}
    have hS'maps : Set.MapsTo f S' S' := fun y ⟨hyS, hy_not⟩ ↦
      ⟨hf_maps hyS, fun hfy ↦ hy_not <| hfy.elim
        (fun heq ↦ Or.inr (mem_singleton_iff.mpr (by rw [← hf_inv y hyS, heq])))
        (fun heq ↦ Or.inl (by rw [← hf_inv y hyS, heq, hf_inv x hx]))⟩
    have hS'card : S'.ncard + 2 = S.ncard := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset
        (show {x, f x} ⊆ S by rintro y (rfl | rfl) <;> assumption) hfin
      rwa [Set.ncard_pair hne.symm] at hadd
    obtain ⟨m', hm'⟩ := ih S'.ncard (by omega) (hfin.subset Set.sdiff_subset) hS'maps
      (fun y hy ↦ hf_inv y hy.1) (fun y hy ↦ hf_ne y hy.1) rfl
    exact ⟨m' + 1, by rw [← hS'card, hm']; ring⟩

/-- For a centrally symmetric polytope `P` with nonempty interior and centrally symmetric facets,
every belt has even cardinality `≥ 4`. -/
theorem belt_ncard_even_and_ge_four {P G : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty)
    (hPsym : PaperLib.Convex.IsCentrallySymmetric P)
    (hFacSym : ∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F)
    (hG : IsSubfacet P G) :
    ∃ m : ℕ, 2 ≤ m ∧ (belt P G).ncard = 2 * m := by
  let π := subfacetProj G; let Q := π '' P
  obtain ⟨hQ, hQint⟩ := isPolytope_image_subfacetProj G hP hPint
  have hQsym : PaperLib.Convex.IsCentrallySymmetric Q :=
    hPsym.image_addMonoidHom π.toLinearMap.toAddMonoidHom
  let cQ := symmetryCenter Q
  have hcQ_int : cQ ∈ interior Q := symmetryCenter_mem_interior_of_convex hQ.convex hQint hQsym
  let T : (vectorSpan ℝ G)ᗮ ≃ᵃ[ℝ] (vectorSpan ℝ G)ᗮ :=
    { toFun := fun x ↦ 2 • cQ - x, invFun := fun x ↦ 2 • cQ - x
      left_inv := fun x ↦ by simp only [two_smul]; abel
      right_inv := fun x ↦ by simp only [two_smul]; abel
      linear := LinearEquiv.neg ℝ
      map_vadd' := fun p v ↦ by
        change 2 • cQ - (v + p) = (-v) + (2 • cQ - p); abel }
  let refl : Set (vectorSpan ℝ G)ᗮ → Set (vectorSpan ℝ G)ᗮ := fun e ↦ (fun x ↦ 2 • cQ - x) '' e
  have hT_img : (fun x ↦ 2 • cQ - x) '' Q = Q := symmetryCenter_spec hQsym
  have hrefl_fac : ∀ e, IsFacet Q e → IsFacet Q (refl e) := fun e he ↦ by
    have h_eq := (isFacet_image_continuousAffineEquiv
      { toAffineEquiv := T
        continuous_toFun := T.toAffineMap.continuous_of_finiteDimensional
        continuous_invFun := T.symm.toAffineMap.continuous_of_finiteDimensional } Q e).mpr he
    change IsFacet (T '' Q) (T '' e) at h_eq; simpa [T, hT_img, refl] using h_eq
  have hrefl_inv : ∀ e, refl (refl e) = e := fun e ↦ by
    ext y; simp only [refl, mem_image]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ by
        convert hx using 1; rw [← hxy]; simp only [two_smul]; abel,
      fun hy ↦ ⟨2 • cQ - y, ⟨y, hy, rfl⟩, by simp only [two_smul]; abel⟩⟩
  have hnot_max (e : Set (vectorSpan ℝ G)ᗮ) (he : IsFacet Q e) {u : (vectorSpan ℝ G)ᗮ}
      (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ normalCone Q e) {x : (vectorSpan ℝ G)ᗮ}
      (hx : x ∈ e) (hc_eq : ⟪cQ, u⟫ = ⟪x, u⟫) : False := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior cQ hcQ_int
    have hpt : cQ + (r / 2) • u ∈ Q := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hr).le, hu_norm, mul_one]; exact half_lt_self hr
    have hle := (mem_normalCone_iff_forall he.isFace.subset).mp hu_mem x hx _ hpt
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow,
      mul_one, hc_eq] at hle
    linarith [half_pos hr]
  have hrefl_ne : ∀ e, IsFacet Q e → refl e ≠ e := fun e he heq ↦ by
    obtain ⟨u, ⟨hu_norm, hu_mem⟩, -⟩ := hQ.existsUnique_unit_normal_of_isFacet hQint he
    obtain ⟨x, hx⟩ := he.nonempty; have hrx : 2 • cQ - x ∈ e := heq ▸ ⟨x, hx, rfl⟩
    have h_orth : ⟪2 • cQ - x - x, u⟫ = 0 := by
      have h1 := (mem_normalCone_iff_forall he.isFace.subset).mp hu_mem
      rw [inner_sub_left]
      linarith [h1 x hx _ (he.isFace.subset hrx), h1 _ hrx x (he.isFace.subset hx)]
    refine hnot_max e he hu_norm hu_mem hx ?_
    rw [inner_sub_left, inner_sub_left, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left] at h_orth
    change (2 : ℝ) * ⟪cQ, u⟫ - ⟪x, u⟫ - ⟪x, u⟫ = 0 at h_orth; linarith
  have hbij := (belt_eq_and_bijOn_facets_proj hP hPint hFacSym hG).2
  have hncard_eq : (belt P G).ncard = {e : Set (vectorSpan ℝ G)ᗮ | IsFacet Q e}.ncard :=
    Set.ncard_congr (fun F _ ↦ π '' F) (fun _ h ↦ hbij.mapsTo h)
      (fun _ _ h₁ h₂ hEq ↦ hbij.injOn h₁ h₂ hEq)
      (fun e he ↦ let ⟨F, hF, hFe⟩ := hbij.surjOn he; ⟨F, hF, hFe⟩)
  obtain ⟨m, hm⟩ := even_ncard_of_fixed_point_free_involution hQ.finite_facets refl
    (fun e he ↦ hrefl_fac e he) (fun e _ ↦ hrefl_inv e) (fun e he ↦ hrefl_ne e he)
  have hge4 : 4 ≤ {e : Set (vectorSpan ℝ G)ᗮ | IsFacet Q e}.ncard := by
    obtain ⟨g₀, _, _, hg₀_face, -⟩ := face_bijection_of_vectorSpan_eq hP hPint hG hG rfl
    obtain ⟨e₁, e₂, he₁, he₂, he₁₂, he_inter, _, u₁, _, hu₁_norm, hu₁_mem, _, -⟩ :=
      exists_two_edges_of_vertex_finrank_eq_two (hG.finrank_orthogonal_vectorSpan hPint)
        hQ hQint hg₀_face
    have h1 := hrefl_ne e₁ he₁; have h2 := hrefl_ne e₂ he₂
    have h3 : refl e₁ ≠ refl e₂ := fun heq ↦ he₁₂ (by rw [← hrefl_inv e₁, heq, hrefl_inv e₂])
    have h4 : refl e₁ ≠ e₂ := fun heq ↦ by
      have hg₀_e₁ : g₀ ∈ e₁ := (he_inter ▸ mem_singleton g₀).1
      have hg₀_e₂ : g₀ ∈ e₂ := (he_inter ▸ mem_singleton g₀).2
      have hrg₀_eq : 2 • cQ - g₀ = g₀ := mem_singleton_iff.mp <| by
        rw [he_inter]
        exact ⟨(by rw [← heq, hrefl_inv] : refl e₂ = e₁) ▸ ⟨g₀, hg₀_e₂, rfl⟩,
          heq ▸ ⟨g₀, hg₀_e₁, rfl⟩⟩
      have hc_eq_g : cQ = g₀ := by
        apply smul_right_injective (vectorSpan ℝ G)ᗮ (by norm_num : (2 : ℝ) ≠ 0)
        dsimp only; rw [show (2 : ℝ) • cQ = 2 • cQ by rw [← Nat.cast_smul_eq_nsmul ℝ]; rfl,
          show (2 : ℝ) • g₀ = 2 • g₀ by rw [← Nat.cast_smul_eq_nsmul ℝ]; rfl]
        simp only [two_smul] at hrg₀_eq ⊢; exact sub_eq_iff_eq_add.mp hrg₀_eq
      exact hnot_max e₁ he₁ hu₁_norm hu₁_mem hg₀_e₁ (hc_eq_g ▸ rfl)
    have h5 : refl e₂ ≠ e₁ := fun heq ↦ h4 (by rw [← heq, hrefl_inv])
    let S₄ : Set (Set (vectorSpan ℝ G)ᗮ) := {e₁, e₂, refl e₁, refl e₂}
    have hS₄_sub : S₄ ⊆ {e : Set (vectorSpan ℝ G)ᗮ | IsFacet Q e} := by
      rintro e (rfl | rfl | rfl | rfl)
      exacts [he₁, he₂, hrefl_fac e₁ he₁, hrefl_fac e₂ he₂]
    have hS₄_card : S₄.ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [he₁₂, h1.symm, h5.symm]),
        Set.ncard_insert_of_notMem (by simp [h4.symm, h2.symm]), Set.ncard_pair h3]
    exact hS₄_card ▸ Set.ncard_le_ncard hS₄_sub hQ.finite_facets
  have hm' : {e : Set (vectorSpan ℝ G)ᗮ | IsFacet Q e}.ncard = 2 * m := hm
  exact ⟨m, by omega, by rw [hncard_eq, hm']⟩

end BeltProperties

end Belts

/-! ### 4. Face-to-Face Lattice Tilings and Parallelohedra -/

section TilingAndParallelohedra

/-- A subset `P ⊆ E` tiles `E` **face-to-face along a submodule `L ≤ E`** if `L` is a discrete
full-rank `ℤ`-lattice in `E`, the translates `{ℓ +ᵥ P : ℓ ∈ L}` cover `E` and have pairwise
disjoint interiors, and every nonempty intersection `P ∩ (ℓ +ᵥ P)` (`ℓ ∈ L`) is a face of
both `P` and `ℓ +ᵥ P`. -/
def IsFaceToFaceLatticeTiling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (L : Submodule ℤ E) : Prop :=
  ∃ (_ : DiscreteTopology L), IsZLattice ℝ L ∧
    (⋃ ℓ : L, (ℓ : E) +ᵥ P) = Set.univ ∧
    (∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → Disjoint (interior (ℓ₁ +ᵥ P)) (interior (ℓ₂ +ᵥ P))) ∧
    (∀ ℓ ∈ L, (P ∩ (ℓ +ᵥ P)).Nonempty →
      IsFace P (P ∩ (ℓ +ᵥ P)) ∧ IsFace (ℓ +ᵥ P) (P ∩ (ℓ +ᵥ P)))

theorem isFaceToFaceLatticeTiling_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (L : Submodule ℤ E) :
    IsFaceToFaceLatticeTiling P L =
      (∃ (_ : DiscreteTopology L), IsZLattice ℝ L ∧
        (⋃ ℓ : L, (ℓ : E) +ᵥ P) = Set.univ ∧
        (∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → Disjoint (interior (ℓ₁ +ᵥ P)) (interior (ℓ₂ +ᵥ P))) ∧
        (∀ ℓ ∈ L, (P ∩ (ℓ +ᵥ P)).Nonempty →
          IsFace P (P ∩ (ℓ +ᵥ P)) ∧ IsFace (ℓ +ᵥ P) (P ∩ (ℓ +ᵥ P)))) := rfl

@[simp, grind =] theorem isFaceToFaceLatticeTiling_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} {L : Submodule ℤ E} :
    IsFaceToFaceLatticeTiling P L ↔
      ∃ (_ : DiscreteTopology L), IsZLattice ℝ L ∧
        (⋃ ℓ : L, (ℓ : E) +ᵥ P) = Set.univ ∧
        (∀ ℓ₁ ∈ L, ∀ ℓ₂ ∈ L, ℓ₁ ≠ ℓ₂ → Disjoint (interior (ℓ₁ +ᵥ P)) (interior (ℓ₂ +ᵥ P))) ∧
        (∀ ℓ ∈ L, (P ∩ (ℓ +ᵥ P)).Nonempty →
          IsFace P (P ∩ (ℓ +ᵥ P)) ∧ IsFace (ℓ +ᵥ P) (P ∩ (ℓ +ᵥ P))) := Iff.rfl

theorem IsFaceToFaceLatticeTiling.discreteTopology {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} {L : Submodule ℤ E} (h : IsFaceToFaceLatticeTiling P L) :
    DiscreteTopology L := h.1
theorem IsFaceToFaceLatticeTiling.isZLattice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {L : Submodule ℤ E} (h : IsFaceToFaceLatticeTiling P L) :
    let _ : DiscreteTopology L := h.discreteTopology; IsZLattice ℝ L := h.2.1
theorem IsFaceToFaceLatticeTiling.iUnion_vadd_eq_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} {L : Submodule ℤ E} (h : IsFaceToFaceLatticeTiling P L) :
    (⋃ ℓ : L, (ℓ : E) +ᵥ P) = Set.univ := h.2.2.1
theorem IsFaceToFaceLatticeTiling.disjoint_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Set E} {L : Submodule ℤ E} (h : IsFaceToFaceLatticeTiling P L)
    {ℓ₁ ℓ₂ : E} (h₁ : ℓ₁ ∈ L) (h₂ : ℓ₂ ∈ L) (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (interior (ℓ₁ +ᵥ P)) (interior (ℓ₂ +ᵥ P)) := h.2.2.2.1 ℓ₁ h₁ ℓ₂ h₂ hne
theorem IsFaceToFaceLatticeTiling.isFace_inter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {L : Submodule ℤ E} (h : IsFaceToFaceLatticeTiling P L) {ℓ : E} (hℓ : ℓ ∈ L)
    (hne : (P ∩ (ℓ +ᵥ P)).Nonempty) :
    IsFace P (P ∩ (ℓ +ᵥ P)) ∧ IsFace (ℓ +ᵥ P) (P ∩ (ℓ +ᵥ P)) := h.2.2.2.2 ℓ hℓ hne

/-- A subset `P ⊆ E` of a real inner product space is a **parallelohedron** (satisfying the four
Venkov--McMullen conditions) if:
(i) `P` is a convex polytope with nonempty interior;
(ii) `P` is centrally symmetric;
(iii) every facet of `P` is centrally symmetric; and
(iv) every belt of `P` generated by a subfacet has cardinality `4` or `6`. -/
def IsParallelohedron {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Set E) : Prop :=
  IsPolytope P ∧ (interior P).Nonempty ∧ PaperLib.Convex.IsCentrallySymmetric P ∧
    (∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F) ∧
    (∀ G : Set E, IsSubfacet P G → (belt P G).ncard = 4 ∨ (belt P G).ncard = 6)

theorem isParallelohedron_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Set E) :
    IsParallelohedron P =
      (IsPolytope P ∧ (interior P).Nonempty ∧ PaperLib.Convex.IsCentrallySymmetric P ∧
        (∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F) ∧
        (∀ G : Set E, IsSubfacet P G → (belt P G).ncard = 4 ∨ (belt P G).ncard = 6)) := rfl

@[simp, grind =] theorem isParallelohedron_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} :
    IsParallelohedron P ↔
      IsPolytope P ∧ (interior P).Nonempty ∧ PaperLib.Convex.IsCentrallySymmetric P ∧
        (∀ F : Set E, IsFacet P F → PaperLib.Convex.IsCentrallySymmetric F) ∧
        (∀ G : Set E, IsSubfacet P G → (belt P G).ncard = 4 ∨ (belt P G).ncard = 6) := Iff.rfl

theorem IsParallelohedron.isPolytope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} (h : IsParallelohedron P) : IsPolytope P := h.1
theorem IsParallelohedron.nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (h : IsParallelohedron P) : (interior P).Nonempty := h.2.1
theorem IsParallelohedron.isConvexBody {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Set E} (h : IsParallelohedron P) : IsConvexBody P :=
  ⟨h.isPolytope.convex, h.isPolytope.isCompact, h.nonempty_interior⟩
theorem IsParallelohedron.isCentrallySymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (h : IsParallelohedron P) :
    PaperLib.Convex.IsCentrallySymmetric P := h.2.2.1
theorem IsParallelohedron.facet_isCentrallySymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (h : IsParallelohedron P) {F : Set E} (hF : IsFacet P F) :
    PaperLib.Convex.IsCentrallySymmetric F := h.2.2.2.1 F hF
theorem IsParallelohedron.belt_ncard_eq_four_or_six {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : Set E} (h : IsParallelohedron P) {G : Set E}
    (hG : IsSubfacet P G) : (belt P G).ncard = 4 ∨ (belt P G).ncard = 6 := h.2.2.2.2 G hG

/-- Any convex compact set tiling a finite-dimensional real normed space face-to-face along a
lattice `L` is an additive fundamental domain for `L` with respect to any additive Haar measure. -/
theorem IsFaceToFaceLatticeTiling.isAddFundamentalDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] {P : Set E} {L : Submodule ℤ E}
    (hconv : Convex ℝ P) (hcomp : IsCompact P) (htile : IsFaceToFaceLatticeTiling P L) :
    MeasureTheory.IsAddFundamentalDomain L P μ := by
  refine ⟨hcomp.isClosed.measurableSet.nullMeasurableSet, ae_of_all _ fun x ↦ ?_,
    fun ℓ₁ ℓ₂ hne ↦ ?_⟩
  · obtain ⟨ℓ, y, hyP, hxy⟩ := mem_iUnion.mp (htile.iUnion_vadd_eq_univ ▸ mem_univ x)
    refine ⟨-ℓ, ?_⟩; change -((ℓ : E)) + x ∈ P
    rw [← hxy]; simpa [vadd_eq_add] using hyP
  · have hsub : ((ℓ₁ : E) +ᵥ P) ∩ ((ℓ₂ : E) +ᵥ P) ⊆
        frontier ((ℓ₁ : E) +ᵥ P) ∪ frontier ((ℓ₂ : E) +ᵥ P) := by
      intro x ⟨hx₁, hx₂⟩
      by_cases h1 : x ∈ interior ((ℓ₁ : E) +ᵥ P)
      · right; exact ⟨subset_closure hx₂, fun h2 ↦ Set.disjoint_left.mp
          (htile.disjoint_interior ℓ₁.property ℓ₂.property (Subtype.coe_ne_coe.mpr hne)) h1 h2⟩
      · left; exact ⟨subset_closure hx₁, h1⟩
    exact measure_mono_null hsub (measure_union_null ((hconv.vadd ℓ₁).addHaar_frontier μ)
      ((hconv.vadd ℓ₂).addHaar_frontier μ))

/-- Any convex compact body with nonempty interior tiling `EuclideanSpace ℝ (Fin d)` face-to-face
along a lattice `L` is a translational tile (`MeasureTheory.IsTranslationalTile`). -/
theorem IsFaceToFaceLatticeTiling.isTranslationalTile {d : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin d))} {L : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ P) (hcomp : IsCompact P) (hint : (interior P).Nonempty)
    (htile : IsFaceToFaceLatticeTiling P L) : MeasureTheory.IsTranslationalTile P := by
  have _ : DiscreteTopology L := htile.discreteTopology
  have _ : IsZLattice ℝ L := htile.2.1
  have _ : Countable L.toAddSubgroup := instCountable_of_discrete_submodule L
  have hfund : MeasureTheory.IsAddFundamentalDomain L.toAddSubgroup P volume :=
    htile.isAddFundamentalDomain volume hconv hcomp
  have hbody : IsConvexBody P := ⟨hconv, hcomp, hint⟩
  exact MeasureTheory.isTranslationalTile_of_isAddFundamentalDomain
    hcomp.isClosed.measurableSet hbody.volume_pos hcomp.measure_lt_top hfund

end TilingAndParallelohedra

end Convex

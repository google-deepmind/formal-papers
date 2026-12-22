module

public import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxis
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Topology.Circle.Arc

/-!
# Hyperbolic Geodesic Intersection, Endpoint Linking, and Boundary Limit Sets

Establishes:
1. Poincaré-disk endpoint linking (`EndpointsLink`) on `Metric.sphere (0 : ℂ) 1`, invariance under
   circle homeomorphisms (including `cayleySphereHomeo`), the geodesic intersection dichotomy and
   uniqueness in `ℍ`, and the topological endpoint-linking intersection theorem via Janiszewski's
   theorem (`nonempty_inter_of_endpointsLink_of_isClosed`).
2. Stolz-cone boundary limit sets (`closure_cayleyEmbed_inter_sphere_of_bounded_dist`) for any
   subset of `ℍ` at bounded hyperbolic distance from a geodesic line.
-/

@[expose] public section

noncomputable section

open Filter Metric Matrix.SpecialLinearGroup TauCeti.UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real Topology UpperHalfPlane

namespace TopologicalSpace

/-! ### Section 1: Poincaré-Disk Endpoint Linking and Minimal Intersection in `ℍ` -/

section EndpointLinking

/-- Homeomorphism identifying `Metric.sphere (0 : ℂ) 1` with Mathlib's `Circle`. -/
def sphereZeroOneHomeoCircle : Metric.sphere (0 : ℂ) 1 ≃ₜ Circle where
  toFun u := ⟨(u : ℂ), by simp [Submonoid.unitSphere]⟩
  invFun z := ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk continuous_subtypeVal (fun u ↦ by simp [Submonoid.unitSphere])
  continuous_invFun := Continuous.subtype_mk continuous_subtypeVal
    (fun z ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z))

@[simp] theorem coe_sphereZeroOneHomeoCircle (u : Metric.sphere (0 : ℂ) 1) :
    (sphereZeroOneHomeoCircle u : ℂ) = (u : ℂ) := rfl

@[simp] theorem coe_sphereZeroOneHomeoCircle_symm (z : Circle) :
    (sphereZeroOneHomeoCircle.symm z : ℂ) = (z : ℂ) := rfl

/-- Embedding of `ℍ` into `ℂ` via the Cayley disc homeomorphism `cayleyBallHomeomorph`. -/
def cayleyEmbed (z : ℍ) : ℂ := (cayleyBallHomeomorph z : ℂ)

@[simp] theorem cayleyEmbed_apply (z : ℍ) : cayleyEmbed z = (cayleyBallHomeomorph z : ℂ) := rfl

/-- Two boundary endpoint pairs `(a₁, a₂)` and `(b₁, b₂)` on `Metric.sphere (0 : ℂ) 1` *link*
(strictly alternate in cyclic order) if `a₁ ≠ a₂` and `b₁, b₂` lie in the two distinct connected
components of `sphere (0 : ℂ) 1 \ {a₁, a₂}`. -/
def EndpointsLink (a₁ a₂ b₁ b₂ : Metric.sphere (0 : ℂ) 1) : Prop :=
  a₁ ≠ a₂ ∧ b₁ ≠ a₁ ∧ b₁ ≠ a₂ ∧ b₂ ≠ a₁ ∧ b₂ ≠ a₂ ∧
    b₂ ∉ connectedComponentIn ({a₁, a₂} : Set (Metric.sphere (0 : ℂ) 1))ᶜ b₁

theorem EndpointsLink.swap_left {a₁ a₂ b₁ b₂ : Metric.sphere (0 : ℂ) 1}
    (h : EndpointsLink a₁ a₂ b₁ b₂) : EndpointsLink a₂ a₁ b₁ b₂ :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, by rw [Set.pair_comm]; exact h.2.2.2.2.2⟩

theorem EndpointsLink.swap_right {a₁ a₂ b₁ b₂ : Metric.sphere (0 : ℂ) 1}
    (h : EndpointsLink a₁ a₂ b₁ b₂) : EndpointsLink a₁ a₂ b₂ b₁ := by
  refine ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1, h.2.2.1, fun hb ↦ h.2.2.2.2.2 ?_⟩
  rw [← connectedComponentIn_eq hb]
  exact mem_connectedComponentIn (by simp [h.2.2.2.1, h.2.2.2.2.1])

theorem EndpointsLink.ne_right {a₁ a₂ b₁ b₂ : Metric.sphere (0 : ℂ) 1}
    (h : EndpointsLink a₁ a₂ b₁ b₂) : b₁ ≠ b₂ := by
  rintro rfl
  exact h.2.2.2.2.2 (mem_connectedComponentIn (by simp [h.2.1, h.2.2.1]))

private theorem mem_connectedComponentIn_homeomorph_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {S : Set X} {x y : X} :
    e y ∈ connectedComponentIn (e '' S) (e x) ↔ y ∈ connectedComponentIn S x := by
  constructor
  · intro hy
    have hpre : IsPreconnected (e.symm '' connectedComponentIn (e '' S) (e x)) :=
      isPreconnected_connectedComponentIn.image e.symm e.symm.continuous.continuousOn
    have hsub : e.symm '' connectedComponentIn (e '' S) (e x) ⊆ S := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := connectedComponentIn_subset _ _ hw; simpa using hz
    have hxS : e x ∈ e '' S := connectedComponentIn_nonempty_iff.mp ⟨e y, hy⟩
    exact hpre.subset_connectedComponentIn ⟨e x, mem_connectedComponentIn hxS, e.symm_apply_apply x⟩
      hsub ⟨e y, hy, e.symm_apply_apply y⟩
  · intro hy
    have hpre : IsPreconnected (e '' connectedComponentIn S x) :=
      isPreconnected_connectedComponentIn.image e e.continuous.continuousOn
    have hxS : x ∈ S := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
    exact hpre.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hxS, rfl⟩
      (Set.image_mono (connectedComponentIn_subset _ _)) ⟨y, hy, rfl⟩

/-- `EndpointsLink` is invariant under every self-homeomorphism of `Metric.sphere (0 : ℂ) 1`. -/
theorem endpointsLink_homeomorph (e : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1)
    {a₁ a₂ b₁ b₂ : Metric.sphere (0 : ℂ) 1} :
    EndpointsLink (e a₁) (e a₂) (e b₁) (e b₂) ↔ EndpointsLink a₁ a₂ b₁ b₂ := by
  have himg : e '' ({a₁, a₂} : Set (Metric.sphere (0 : ℂ) 1))ᶜ = ({e a₁, e a₂} : Set _)ᶜ := by
    rw [e.image_compl, Set.image_pair]
  simp only [EndpointsLink, e.injective.ne_iff, ← himg, mem_connectedComponentIn_homeomorph_iff]

theorem endpointsLink_cayleySphereHomeo (g : PSL(2, ℝ)) {a₁ a₂ b₁ b₂ : Metric.sphere (0 : ℂ) 1} :
    EndpointsLink (cayleySphereHomeo g a₁) (cayleySphereHomeo g a₂)
      (cayleySphereHomeo g b₁) (cayleySphereHomeo g b₂) ↔ EndpointsLink a₁ a₂ b₁ b₂ :=
  endpointsLink_homeomorph (cayleySphereHomeo g)

/-- On `OnePoint ℝ`, `(0, ∞)` links `(ξ, η)` iff `ξ, η` are finite reals of opposite sign. -/
theorem endpointsLink_zero_infty_iff {ξ η : OnePoint ℝ} :
    EndpointsLink (onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ)) (onePointCayleyEquiv ∞)
      (onePointCayleyEquiv ξ) (onePointCayleyEquiv η) ↔
      ∃ x y : ℝ, ξ = x ∧ η = y ∧ x * y < 0 := by
  have himg : onePointCayleyEquiv '' ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ))ᶜ =
      ({onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ), onePointCayleyEquiv ∞} : Set _)ᶜ := by
    rw [onePointCayleyEquiv.image_compl, Set.image_pair]
  simp only [EndpointsLink, onePointCayleyEquiv.injective.ne_iff, ← himg,
    mem_connectedComponentIn_homeomorph_iff]
  let Uneg : Set (OnePoint ℝ) := ((↑) : ℝ → OnePoint ℝ) '' Set.Iio 0
  let Upos : Set (OnePoint ℝ) := ((↑) : ℝ → OnePoint ℝ) '' Set.Ioi 0
  have hUn_open : IsOpen Uneg := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Iio
  have hUp_open : IsOpen Upos := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_Ioi
  have hdisj : Disjoint Uneg Upos := Set.disjoint_left.mpr fun _ ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩ ↦ by
    have hxy : x = y := OnePoint.coe_eq_coe.mp (hxe.trans hye.symm)
    exact absurd (hxy ▸ hx) (not_lt.mpr hy.le)
  have hunion : ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ))ᶜ = Uneg ∪ Upos := by
    ext p; cases p with
    | infty => simp [Uneg, Upos]
    | coe x =>
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe,
        OnePoint.coe_ne_infty, or_false, Set.mem_union, Set.mem_image, Uneg, Upos, Set.mem_Iio,
        Set.mem_Ioi, exists_eq_right]
      exact ne_iff_lt_or_gt
  have hsep : ∀ {U V : Set (OnePoint ℝ)} {x y : OnePoint ℝ}, IsOpen U → IsOpen V → Disjoint U V →
      ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ))ᶜ = U ∪ V → x ∈ U → y ∈ V →
      y ∉ connectedComponentIn ({((0 : ℝ) : OnePoint ℝ), ∞} : Set (OnePoint ℝ))ᶜ x := by
    intro U V x y hUo hVo hd hu hxU hyV hyc
    obtain ⟨w, _, hwU, hwV⟩ := isPreconnected_connectedComponentIn U V hUo hVo
      ((connectedComponentIn_subset _ _).trans hu.subset)
      ⟨x, mem_connectedComponentIn (hu ▸ Or.inl hxU), hxU⟩ ⟨y, hyc, hyV⟩
    exact Set.disjoint_left.mp hd hwU hwV
  constructor
  · rintro ⟨_, hξ0, hξi, hη0, hηi, hnc⟩
    cases ξ with
    | infty => exact absurd rfl hξi
    | coe x =>
      cases η with
      | infty => exact absurd rfl hηi
      | coe y =>
        refine ⟨x, y, rfl, rfl, ?_⟩
        have hx0 : x ≠ 0 := fun h ↦ hξ0 (by rw [h])
        have hy0 : y ≠ 0 := fun h ↦ hη0 (by rw [h])
        rcases lt_or_gt_of_ne hx0 with hx | hx <;> rcases lt_or_gt_of_ne hy0 with hy | hy
        · exact absurd
            ((isPreconnected_Iio.image _
              OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
              ⟨x, hx, rfl⟩ (hunion ▸ Set.subset_union_left) ⟨y, hy, rfl⟩) hnc
        · exact mul_neg_of_neg_of_pos hx hy
        · exact mul_neg_of_pos_of_neg hx hy
        · exact absurd
            ((isPreconnected_Ioi.image _
              OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
              ⟨x, hx, rfl⟩ (hunion ▸ Set.subset_union_right) ⟨y, hy, rfl⟩) hnc
  · rintro ⟨x, y, rfl, rfl, hxy⟩
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy.ne
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy.ne
    refine ⟨OnePoint.coe_ne_infty 0, by simpa using hx0, OnePoint.coe_ne_infty x,
      by simpa using hy0, OnePoint.coe_ne_infty y, ?_⟩
    rcases mul_neg_iff.mp hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hsep hUp_open hUn_open hdisj.symm (hunion.trans (Set.union_comm Uneg Upos))
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    · exact hsep hUn_open hUp_open hdisj hunion ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- Two distinct hyperbolic geodesic lines in `ℍ` intersect in at most one point. -/
theorem geodesicLine_inter_subsingleton {g₁ g₂ : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂)) :
    (Set.range (geodesicLine g₁) ∩ Set.range (geodesicLine g₂)).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂; by_contra hne_z
  exact hne (range_geodesicLine_eq_of_mem hne_z hz₁.1 hz₂.1 hz₁.2 hz₂.2)

/-- Two distinct hyperbolic geodesic lines in `ℍ` intersect iff their boundary endpoints link on
`Metric.sphere (0 : ℂ) 1`. -/
theorem geodesicLine_inter_nonempty_iff_endpointsLink {g₁ g₂ : PSL(2, ℝ)}
    (hne : Set.range (geodesicLine g₁) ≠ Set.range (geodesicLine g₂)) :
    (Set.range (geodesicLine g₁) ∩ Set.range (geodesicLine g₂)).Nonempty ↔
      EndpointsLink (onePointCayleyEquiv (g₁ • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (g₁ • (∞ : OnePoint ℝ)))
        (onePointCayleyEquiv (g₂ • ((0 : ℝ) : OnePoint ℝ)))
        (onePointCayleyEquiv (g₂ • (∞ : OnePoint ℝ))) := by
  have hinter_iff : (Set.range (geodesicLine g₁) ∩ Set.range (geodesicLine g₂)).Nonempty ↔
      (Set.range (geodesicLine 1) ∩ Set.range (geodesicLine (g₁⁻¹ * g₂))).Nonempty :=
    ⟨fun ⟨z, hz₁, hz₂⟩ ↦ ⟨g₁⁻¹ • z,
        by rwa [← inv_mul_cancel g₁, ← smul_range_geodesicLine,
          Set.smul_mem_smul_set_iff (a := g₁⁻¹)],
        by rwa [← smul_range_geodesicLine, Set.smul_mem_smul_set_iff (a := g₁⁻¹)]⟩,
     fun ⟨z, hz₁, hz₂⟩ ↦ ⟨g₁ • z,
        by rw [show Set.range (geodesicLine g₁) = g₁ • Set.range (geodesicLine 1) by
                 rw [smul_range_geodesicLine, mul_one]]
           exact Set.smul_mem_smul_set hz₁,
        by rw [show Set.range (geodesicLine g₂) = g₁ • Set.range (geodesicLine (g₁⁻¹ * g₂)) by
                 rw [smul_range_geodesicLine, mul_inv_cancel_left]]
           exact Set.smul_mem_smul_set hz₂⟩⟩
  rw [hinter_iff, ← endpointsLink_cayleySphereHomeo g₁⁻¹, cayleySphereHomeo_onePointCayleyEquiv,
    cayleySphereHomeo_onePointCayleyEquiv, cayleySphereHomeo_onePointCayleyEquiv,
    cayleySphereHomeo_onePointCayleyEquiv, inv_smul_smul, inv_smul_smul, ← mul_smul, ← mul_smul,
    endpointsLink_zero_infty_iff]
  have hne' : Set.range (geodesicLine 1) ≠ Set.range (geodesicLine (g₁⁻¹ * g₂)) := fun heq ↦
    hne <| by
      have := congrArg (g₁ • ·) heq
      rwa [smul_range_geodesicLine, smul_range_geodesicLine, mul_one, mul_inv_cancel_left] at this
  generalize g₁⁻¹ * g₂ = k at hne' ⊢
  induction k using QuotientGroup.induction_on with | H A =>
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact A.det_coe
  have hre : ∀ t : ℝ, (geodesicLine (A : PSL(2, ℝ)) t).re =
      (A 0 0 * A 1 0 * Real.exp t ^ 2 + A 0 1 * A 1 1) /
        (A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2) := fun t ↦ by
    rw [← mul_one (A : PSL(2, ℝ)), ← smul_geodesicLine, UpperHalfPlane.pslMk_smul,
      geodesicLine_one_apply]
    have hcoe := UpperHalfPlane.coe_specialLinearGroup_apply A
      (UpperHalfPlane.mk ⟨0, Real.exp t⟩ (Real.exp_pos t))
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcoe
    rw [UpperHalfPlane.re, hcoe, Complex.div_re]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hden_pos : ∀ t : ℝ, 0 < A 1 0 ^ 2 * Real.exp t ^ 2 + A 1 1 ^ 2 := fun t ↦ by
    by_contra hle; push Not at hle
    have h1 : A 1 0 * Real.exp t = 0 := by
      nlinarith [sq_nonneg (A 1 0 * Real.exp t), sq_nonneg (A 1 1)]
    have h2 : A 1 1 = 0 := by
      nlinarith [sq_nonneg (A 1 0 * Real.exp t), sq_nonneg (A 1 1)]
    have h3 : A 1 0 = 0 := (mul_eq_zero.mp h1).resolve_right (Real.exp_pos t).ne'
    rw [h2, h3] at hdet; linarith
  have hmem1 : ∀ z : ℍ, z ∈ Set.range (geodesicLine 1) ↔ z.re = 0 := fun z ↦
    ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, geodesicLine_one_apply]; rfl,
     fun hz ↦ ⟨Real.log z.im, UpperHalfPlane.ext_re_im
       (by simp [geodesicLine_one_apply, hz])
       (by simp [geodesicLine_one_apply, Real.exp_log z.im_pos])⟩⟩
  have hnot_c0 : A 1 0 = 0 → A 0 1 ≠ 0 := fun hc hb ↦ hne' <| by
    have hall : ∀ t : ℝ, geodesicLine (A : PSL(2, ℝ)) t ∈ Set.range (geodesicLine 1) := fun t ↦
      (hmem1 _).mpr (by rw [hre t, hc, hb]; simp)
    exact range_geodesicLine_eq_of_mem ((geodesicLine_injective (A : PSL(2, ℝ))).ne zero_ne_one)
      (hall 0) (hall 1) ⟨0, rfl⟩ ⟨1, rfl⟩
  have hnot_d0 : A 1 1 = 0 → A 0 0 ≠ 0 := fun hd ha ↦ hne' <| by
    have hall : ∀ t : ℝ, geodesicLine (A : PSL(2, ℝ)) t ∈ Set.range (geodesicLine 1) := fun t ↦
      (hmem1 _).mpr (by rw [hre t, hd, ha]; simp)
    exact range_geodesicLine_eq_of_mem ((geodesicLine_injective (A : PSL(2, ℝ))).ne zero_ne_one)
      (hall 0) (hall 1) ⟨0, rfl⟩ ⟨1, rfl⟩
  rw [OnePoint.pslMk_smul, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite,
    OnePoint.smul_infty_eq_ite]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, mul_zero, zero_add]
  by_cases hc : A 1 0 = 0
  · simp only [hc, ↓reduceIte]
    have hb := hnot_c0 hc
    have hd0 : A 1 1 ≠ 0 := fun hd ↦ by rw [hc, hd] at hdet; linarith
    exact ⟨fun ⟨_, h1, ⟨t, ht⟩⟩ ↦ by
        have hnum :=
          (div_eq_zero_iff.mp ((hre t).symm.trans ((hmem1 _).mp (ht ▸ h1)))).resolve_right
            (hden_pos t).ne'
        rw [hc] at hnum; exact absurd (by linarith : A 0 1 * A 1 1 = 0) (mul_ne_zero hb hd0),
      fun ⟨_, y, _, hy, _⟩ ↦ absurd hy.symm (OnePoint.coe_ne_infty y)⟩
  · by_cases hd : A 1 1 = 0
    · simp only [hd, ↓reduceIte]; have ha := hnot_d0 hd
      exact ⟨fun ⟨_, h1, ⟨t, ht⟩⟩ ↦ by
          have hnum :=
            (div_eq_zero_iff.mp ((hre t).symm.trans ((hmem1 _).mp (ht ▸ h1)))).resolve_right
              (hden_pos t).ne'
          rw [hd] at hnum
          exact absurd (by linarith : A 0 0 * A 1 0 * Real.exp t ^ 2 = 0)
            (mul_ne_zero (mul_ne_zero ha hc) (pow_ne_zero 2 (Real.exp_pos t).ne')),
        fun ⟨x, _, hx, _, _⟩ ↦ absurd hx.symm (OnePoint.coe_ne_infty x)⟩
    · simp only [hc, hd, ↓reduceIte, OnePoint.coe_eq_coe]
      have hprod_eq : A 0 1 / A 1 1 * (A 0 0 / A 1 0) =
          (A 0 0 * A 1 0) * (A 0 1 * A 1 1) / (A 1 0 * A 1 1) ^ 2 := by field_simp [hc, hd]
      constructor
      · rintro ⟨_, h1, ⟨t, rfl⟩⟩
        have hnum := (div_eq_zero_iff.mp ((hre t).symm.trans ((hmem1 _).mp h1))).resolve_right
          (hden_pos t).ne'
        refine ⟨A 0 1 / A 1 1, A 0 0 / A 1 0, rfl, rfl, ?_⟩
        rw [hprod_eq]
        refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero (mul_ne_zero hc hd))
        have hbd : A 0 1 * A 1 1 = -(A 0 0 * A 1 0 * Real.exp t ^ 2) := by linarith
        have hac : A 0 0 * A 1 0 ≠ 0 := fun h0' ↦ by
          have hb0 : A 0 1 = 0 :=
            (mul_eq_zero.mp (by rw [h0', zero_mul, neg_zero] at hbd; exact hbd)).resolve_right hd
          have ha0 : A 0 0 = 0 := (mul_eq_zero.mp h0').resolve_right hc
          rw [ha0, hb0] at hdet; linarith
        rw [hbd]; nlinarith [sq_pos_of_ne_zero hac, sq_pos_of_ne_zero (Real.exp_pos t).ne']
      · rintro ⟨_, _, rfl, rfl, hxy⟩
        rw [hprod_eq] at hxy
        have hprod : (A 0 0 * A 1 0) * (A 0 1 * A 1 1) < 0 :=
          (div_neg_iff.mp hxy).elim (fun h ↦ absurd h.2 (not_lt.mpr (sq_nonneg _))) (fun h ↦ h.1)
        have hratio_pos : 0 < -(A 0 1 * A 1 1) / (A 0 0 * A 1 0) := by
          rw [div_pos_iff]
          rcases mul_neg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by linarith, h1⟩
          · exact Or.inr ⟨by linarith, h1⟩
        set t := Real.log (Real.sqrt (-(A 0 1 * A 1 1) / (A 0 0 * A 1 0)))
        refine ⟨geodesicLine (A : PSL(2, ℝ)) t, (hmem1 _).mpr ?_, ⟨t, rfl⟩⟩
        rw [hre t, Real.exp_log (Real.sqrt_pos.mpr hratio_pos), Real.sq_sqrt hratio_pos.le,
          mul_div_cancel₀ _ (left_ne_zero_of_mul hprod.ne), neg_add_cancel, zero_div]

/-- Normalized Janiszewski disc-crossing lemma on `closedBall (0 : ℂ) 1`. -/
private theorem nonempty_inter_normalized_of_janiszewski {δ : ℝ} (hδ0 : 0 < δ) (hδπ : δ < Real.pi)
    {b₁ b₂ : Circle} (hb₁ : δ < |Complex.arg (b₁ : ℂ)|) (hb₂ : |Complex.arg (b₂ : ℂ)| < δ)
    {K₁ K₂ : Set ℂ} (hK₁c : IsClosed K₁) (hK₁p : IsPreconnected K₁) (hK₂p : IsPreconnected K₂)
    (hK₁b : K₁ ⊆ Metric.closedBall 0 1) (hK₂b : K₂ ⊆ Metric.closedBall 0 1)
    (hK₁s : K₁ ∩ Metric.sphere 0 1 = {(Circle.exp (-δ) : ℂ), (Circle.exp δ : ℂ)})
    (hK₂s : K₂ ∩ Metric.sphere 0 1 = {(b₁ : ℂ), (b₂ : ℂ)}) :
    (K₁ ∩ K₂).Nonempty := by
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hba : ∀ (b : Circle) (s : ℝ), |s| = δ → |Complex.arg (b : ℂ)| ≠ δ →
      (b : ℂ) ≠ Circle.exp s := fun b s hs hne heq ↦ hne <| by
    rw [heq, Circle.arg_exp (by linarith [(abs_le.mp hs.le).1])
      (by linarith [(abs_le.mp hs.le).2]), hs]
  have hb₁p : (b₁ : ℂ) ≠ Circle.exp δ := hba b₁ δ (abs_of_pos hδ0) hb₁.ne'
  have hb₁n : (b₁ : ℂ) ≠ Circle.exp (-δ) := hba b₁ (-δ) (by rw [abs_neg, abs_of_pos hδ0]) hb₁.ne'
  have hb₂p : (b₂ : ℂ) ≠ Circle.exp δ := hba b₂ δ (abs_of_pos hδ0) hb₂.ne
  have hb₂n : (b₂ : ℂ) ≠ Circle.exp (-δ) := hba b₂ (-δ) (by rw [abs_neg, abs_of_pos hδ0]) hb₂.ne
  let Γ₁ : Set ℂ := (fun r : ℝ ↦ (r : ℂ) * (Circle.exp δ : ℂ)) '' Set.Icc 1 2
  let Γ₂ : Set ℂ := (fun r : ℝ ↦ (r : ℂ) * (Circle.exp (-δ) : ℂ)) '' Set.Icc 1 2
  let Γ₃ : Set ℂ := (fun t : ℝ ↦ ((2 : ℝ) : ℂ) * (Circle.exp t : ℂ)) '' Set.Icc (-δ) δ
  let Γe : Set ℂ := Γ₁ ∪ Γ₂ ∪ Γ₃
  let S : Set ℂ := K₁ ∪ Γe
  let T : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hΓek : IsCompact Γe :=
    ((isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)).union
      (isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const))).union
      (isCompact_Icc.image
        (continuous_const.mul (continuous_subtypeVal.comp Circle.exp.continuous)))
  have hΓe_inter_T : Γe ∩ T ⊆ {(Circle.exp (-δ) : ℂ), (Circle.exp δ : ℂ)} := by
    rintro z ⟨((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨t, _, rfl⟩), hzT⟩
    · have hn := mem_closedBall_zero_iff.mp hzT
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]),
        Circle.norm_coe, mul_one] at hn
      simp [show r = 1 by linarith [hr.1]]
    · have hn := mem_closedBall_zero_iff.mp hzT
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]),
        Circle.norm_coe, mul_one] at hn
      simp [show r = 1 by linarith [hr.1]]
    · exfalso; have hn := mem_closedBall_zero_iff.mp hzT
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Circle.norm_coe,
        mul_one] at hn; linarith
  have hST_eq : S ∩ T = K₁ := by
    refine subset_antisymm ?_ (Set.subset_inter Set.subset_union_left hK₁b)
    rintro z ⟨hzK | hzΓ, hzT⟩
    · exact hzK
    · exact (hK₁s ▸ hΓe_inter_T ⟨hzΓ, hzT⟩).1
  let p : ℂ := ((3 / 2 : ℝ) : ℂ) * (b₂ : ℂ)
  let q : ℂ := ((3 / 2 : ℝ) : ℂ) * (b₁ : ℂ)
  have hTsep : q ∈ connectedComponentIn Tᶜ p := by
    refine (isPreconnected_univ.image (fun u : Circle ↦ ((3 / 2 : ℝ) : ℂ) * (u : ℂ))
      (continuous_const.mul continuous_subtypeVal).continuousOn).subset_connectedComponentIn
      ⟨b₂, Set.mem_univ _, rfl⟩ ?_ ⟨b₁, Set.mem_univ _, rfl⟩
    rintro _ ⟨u, _, rfl⟩ huT
    have hn := mem_closedBall_zero_iff.mp huT
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Circle.norm_coe,
      mul_one] at hn; linarith
  have hSsep : q ∈ connectedComponentIn Sᶜ p := by
    let seg : Circle → Set ℂ := fun b ↦ (fun r : ℝ ↦ (r : ℂ) * (b : ℂ)) '' Set.Icc 1 (3 / 2)
    have hseg_miss : ∀ (b : Circle), (b : ℂ) ≠ Circle.exp δ → (b : ℂ) ≠ Circle.exp (-δ) →
        (b : ℂ) ∉ K₁ → seg b ⊆ Sᶜ := by
      rintro b hbp hbn hbK _ ⟨r, hr, rfl⟩ (hzK | ((⟨s, hs, hse⟩ | ⟨s, hs, hse⟩) | ⟨t, _, hte⟩))
      · have hn := mem_closedBall_zero_iff.mp (hK₁b hzK)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.1]),
          Circle.norm_coe, mul_one] at hn
        have hr1 : r = 1 := by linarith [hr.1]
        subst hr1; exact hbK (by simpa using hzK)
      · have hrs : s = r := by
          have := congrArg norm hse
          simpa [norm_mul, Real.norm_of_nonneg (by linarith [hr.1] : 0 ≤ r),
            Real.norm_of_nonneg (by linarith [hs.1] : 0 ≤ s)] using this
        exact hbp (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [hr.1]))
          (hrs ▸ hse.symm))
      · have hrs : s = r := by
          have := congrArg norm hse
          simpa [norm_mul, Real.norm_of_nonneg (by linarith [hr.1] : 0 ≤ r),
            Real.norm_of_nonneg (by linarith [hs.1] : 0 ≤ s)] using this
        exact hbn (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [hr.1]))
          (hrs ▸ hse.symm))
      · have := congrArg norm hte
        simp only [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (by linarith [hr.1] : 0 ≤ r),
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)] at this; linarith [hr.2]
    have hb₁_mem : (b₁ : ℂ) ∈ K₂ := (hK₂s ▸ (Set.mem_insert _ _ : (b₁ : ℂ) ∈ _)).1
    have hb₂_mem : (b₂ : ℂ) ∈ K₂ := (hK₂s ▸ (Set.mem_insert_of_mem _ rfl : (b₂ : ℂ) ∈ _)).1
    have hK₂_sub : K₂ ⊆ Sᶜ := by
      rintro z hz (hzK₁ | hzΓ)
      · have : z ∈ K₁ ∩ K₂ := ⟨hzK₁, hz⟩; rw [hdisj] at this; exact this
      · have hp1 := hΓe_inter_T ⟨hzΓ, hK₂b hz⟩
        have hz_sph : z ∈ Metric.sphere (0 : ℂ) 1 := by rcases hp1 with rfl | rfl <;> simp
        have hp2 : z ∈ ({(b₁ : ℂ), (b₂ : ℂ)} : Set ℂ) := by rw [← hK₂s]; exact ⟨hz, hz_sph⟩
        rcases hp2 with rfl | rfl <;> rcases hp1 with h | h
        · exact hb₁n h
        · exact hb₁p h
        · exact hb₂n h
        · exact hb₂p h
    have hP_pre : IsPreconnected (seg b₂ ∪ K₂ ∪ seg b₁) := by
      have hseg_pre : ∀ b : Circle, IsPreconnected (seg b) := fun b ↦
        isPreconnected_Icc.image _ (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have h1_mem : ∀ b : Circle, (b : ℂ) ∈ seg b := fun b ↦
        ⟨1, ⟨le_rfl, by norm_num⟩, by simp⟩
      exact ((hseg_pre b₂).union' ⟨(b₂ : ℂ), h1_mem b₂, hb₂_mem⟩ hK₂p).union'
        ⟨(b₁ : ℂ), Or.inr hb₁_mem, h1_mem b₁⟩ (hseg_pre b₁)
    refine hP_pre.subset_connectedComponentIn (Or.inl (Or.inl ⟨3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩))
      (Set.union_subset (Set.union_subset
        (hseg_miss b₂ hb₂p hb₂n fun h ↦ by
          have : (b₂ : ℂ) ∈ K₁ ∩ K₂ := ⟨h, hb₂_mem⟩; rw [hdisj] at this; exact this)
        hK₂_sub)
        (hseg_miss b₁ hb₁p hb₁n fun h ↦ by
          have : (b₁ : ℂ) ∈ K₁ ∩ K₂ := ⟨h, hb₁_mem⟩; rw [hdisj] at this; exact this))
      (Or.inr ⟨3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩)
  have hSTsep : q ∈ connectedComponentIn (S ∪ T)ᶜ p :=
    TauCeti.janiszewski (hK₁c.union hΓek.isClosed) isClosed_closedBall
      ((Metric.isBounded_closedBall.subset hK₁b).union hΓek.isBounded) Metric.isBounded_closedBall
      (hST_eq ▸ hK₁p) hSsep hTsep
  let Q : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2 ∧ |Complex.arg z| < δ}
  have hQ_open : IsOpen Q := by
    have hQ_eq : Q = {z : ℂ | 1 < ‖z‖} ∩ {z : ℂ | ‖z‖ < 2} ∩
        (Complex.slitPlane ∩ {z : ℂ | |Complex.arg z| < δ}) := by
      ext z; simp only [Q, Set.mem_ofPred_eq, Set.mem_inter_iff]
      refine ⟨fun ⟨h1, h2, ha⟩ ↦ ⟨⟨h1, h2⟩, ?_, ha⟩, fun ⟨⟨h1, h2⟩, _, ha⟩ ↦ ⟨h1, h2, ha⟩⟩
      rw [Complex.mem_slitPlane_iff]; by_contra hns; push Not at hns
      have hre : z.re < 0 := lt_of_le_of_ne hns.1 fun h0 ↦
        (norm_pos_iff.mp (by linarith)) (Complex.ext h0 hns.2)
      rw [Complex.arg_eq_pi_iff.mpr ⟨hre, hns.2⟩, abs_of_pos Real.pi_pos] at ha; linarith
    rw [hQ_eq]
    exact ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).inter
      ((Complex.continuousOn_arg.abs).isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Iio)
  have hpQ : p ∈ Q := by
    have hp_norm : ‖p‖ = 3 / 2 := by simp [p]
    refine ⟨by linarith, by linarith, ?_⟩
    rwa [show Complex.arg p = Complex.arg (b₂ : ℂ) from
      Complex.arg_ofReal_mul (by positivity) (b₂ : ℂ)]
  have hqQ : q ∉ Q := fun ⟨_, _, ha⟩ ↦ by
    rw [show Complex.arg q = Complex.arg (b₁ : ℂ) from
      Complex.arg_ofReal_mul (by positivity) (b₁ : ℂ)] at ha
    linarith
  have hQ_sub : Q ⊆ (S ∪ T)ᶜ := fun z ⟨h1, h2, ha⟩ hzST ↦ by
    rcases hzST with (hzK | ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨t, _, rfl⟩)) | hzT
    · linarith [mem_closedBall_zero_iff.mp (hK₁b hzK)]
    · rw [Complex.arg_ofReal_mul (by linarith [hr.1] : 0 < r),
        Circle.arg_exp (by linarith) (by linarith), abs_of_pos hδ0] at ha; linarith
    · rw [Complex.arg_ofReal_mul (by linarith [hr.1] : 0 < r),
        Circle.arg_exp (by linarith) (by linarith), abs_neg, abs_of_pos hδ0] at ha; linarith
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Circle.norm_coe,
        mul_one] at h2; linarith
    · linarith [mem_closedBall_zero_iff.mp hzT]
  have hQ_fr : closure Q \ Q ⊆ S ∪ T := by
    let Qbar : Set ℂ :=
      (fun x : ℝ × ℝ ↦ (x.1 : ℂ) * (Circle.exp x.2 : ℂ)) '' (Set.Icc 1 2 ×ˢ Set.Icc (-δ) δ)
    have hQbar_cl : IsClosed Qbar :=
      ((isCompact_Icc.prod isCompact_Icc).image
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          ((continuous_subtypeVal.comp Circle.exp.continuous).comp continuous_snd))).isClosed
    have hQ_sub_bar : Q ⊆ Qbar := by
      rintro w ⟨h1, h2, ha⟩
      exact ⟨(‖w‖, Complex.arg w), ⟨⟨h1.le, h2.le⟩, abs_le.mp ha.le⟩, by
        simp only [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
    rintro z ⟨hzcl, hznot⟩
    obtain ⟨⟨r, t⟩, ⟨⟨hr1, hr2⟩, ⟨ht1, ht2⟩⟩, rfl⟩ := closure_minimal hQ_sub_bar hQbar_cl hzcl
    have hrn : ‖(r : ℂ) * (Circle.exp t : ℂ)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe, mul_one]
    have hta : Complex.arg ((r : ℂ) * (Circle.exp t : ℂ)) = t := by
      rw [Complex.arg_ofReal_mul (by linarith : 0 < r), Circle.arg_exp (by linarith) (by linarith)]
    rcases eq_or_lt_of_le hr1 with rfl | hr1'
    · exact Or.inr (mem_closedBall_zero_iff.mpr hrn.le)
    rcases eq_or_lt_of_le hr2 with rfl | hr2'
    · exact Or.inl (Or.inr (Or.inr ⟨t, ⟨ht1, ht2⟩, rfl⟩))
    rcases eq_or_lt_of_le ht1 with rfl | ht1'
    · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨r, ⟨hr1, hr2⟩, rfl⟩)))
    rcases eq_or_lt_of_le ht2 with rfl | ht2'
    · exact Or.inl (Or.inr (Or.inl (Or.inl ⟨r, ⟨hr1, hr2⟩, rfl⟩)))
    exact absurd ⟨by rwa [hrn], by rwa [hrn], by rw [hta]; exact abs_lt.mpr ⟨ht1', ht2'⟩⟩ hznot
  exact hqQ <| isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hQ_open
    ⟨p, mem_connectedComponentIn (hQ_sub hpQ), hpQ⟩ (fun z ⟨hzcl, hzc⟩ ↦ by
      by_contra hzn; exact connectedComponentIn_subset _ _ hzc (hQ_fr ⟨hzcl, hzn⟩)) hSTsep

/-- **Topological endpoint-linking intersection**: if closed connected subsets `C₁, C₂ ⊆ ℍ` have
Cayley closures meeting `sphere (0 : ℂ) 1` in `{a₁, a₂}` and `{b₁, b₂}` with
`EndpointsLink a₁ a₂ b₁ b₂`, then `(C₁ ∩ C₂).Nonempty`. -/
theorem nonempty_inter_of_endpointsLink_of_isClosed {C₁ C₂ : Set ℍ}
    (hC₁cl : IsClosed C₁) (hC₂cl : IsClosed C₂)
    (hC₁c : IsConnected C₁) (hC₂c : IsConnected C₂)
    {a₁ a₂ b₁ b₂ : Metric.sphere (0 : ℂ) 1} (hlink : EndpointsLink a₁ a₂ b₁ b₂)
    (hE₁ : closure (cayleyEmbed '' C₁) ∩ Metric.sphere (0 : ℂ) 1 = {(a₁ : ℂ), (a₂ : ℂ)})
    (hE₂ : closure (cayleyEmbed '' C₂) ∩ Metric.sphere (0 : ℂ) 1 = {(b₁ : ℂ), (b₂ : ℂ)}) :
    (C₁ ∩ C₂).Nonempty := by
  let z₁ := sphereZeroOneHomeoCircle a₁; let z₂ := sphereZeroOneHomeoCircle a₂
  let w₁ := sphereZeroOneHomeoCircle b₁; let w₂ := sphereZeroOneHomeoCircle b₂
  have hz₁₂ : z₁ ≠ z₂ := sphereZeroOneHomeoCircle.injective.ne hlink.1
  have hα0 : 0 < Circle.angleDiff z₁ z₂ :=
    lt_of_le_of_ne (Circle.angleDiff_nonneg z₁ z₂) fun h0 ↦
      hz₁₂ (by simpa [← h0] using Circle.exp_angleDiff_mul (x := z₁) (y := z₂))
  let δ : ℝ := Circle.angleDiff z₁ z₂ / 2
  have hδ0 : 0 < δ := by positivity
  have hδπ : δ < Real.pi := by dsimp [δ]; linarith [Circle.angleDiff_lt_two_pi z₁ z₂]
  let u : Circle := Circle.exp (-(Complex.arg (z₁ : ℂ) + δ))
  let rot : ℂ ≃ₜ ℂ :=
    { toFun := fun z ↦ (u : ℂ) * z
      invFun := fun z ↦ (u⁻¹ : Circle) * z
      left_inv := fun z ↦ by
        dsimp only; rw [← mul_assoc]
        have : ((u⁻¹ : Circle) : ℂ) * (u : ℂ) = 1 := by
          rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
        rw [this, one_mul]
      right_inv := fun z ↦ by
        dsimp only; rw [← mul_assoc]
        have : (u : ℂ) * ((u⁻¹ : Circle) : ℂ) = 1 := by
          rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
        rw [this, one_mul]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hrot_norm : ∀ z : ℂ, ‖rot z‖ = ‖z‖ := fun z ↦ by simp [rot]
  let rotS : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    { toFun := fun x ↦ ⟨rot (x : ℂ), by simp [hrot_norm, mem_sphere_zero_iff_norm.mp x.property]⟩
      invFun := fun x ↦ ⟨rot.symm (x : ℂ), by simp [rot, mem_sphere_zero_iff_norm.mp x.property]⟩
      left_inv := fun x ↦ Subtype.ext (rot.symm_apply_apply _)
      right_inv := fun x ↦ Subtype.ext (rot.apply_symm_apply _)
      continuous_toFun := Continuous.subtype_mk (rot.continuous.comp continuous_subtypeVal)
        (fun x ↦ by simp [hrot_norm, mem_sphere_zero_iff_norm.mp x.property])
      continuous_invFun := Continuous.subtype_mk (rot.symm.continuous.comp continuous_subtypeVal)
        (fun x ↦ by simp [rot, mem_sphere_zero_iff_norm.mp x.property]) }
  have hrot_a₁ : rot (a₁ : ℂ) = (Circle.exp (-δ) : ℂ) := by
    calc rot (a₁ : ℂ) = (u : ℂ) * (z₁ : ℂ) := by simp [rot, z₁]
      _ = ((u * z₁ : Circle) : ℂ) := (Circle.coe_mul u z₁).symm
      _ = (Circle.exp (-δ) : ℂ) := by
          congr 1; rw [← Circle.exp_arg z₁, ← Circle.exp_add]; congr 1; ring
  have hrot_a₂ : rot (a₂ : ℂ) = (Circle.exp δ : ℂ) := by
    calc rot (a₂ : ℂ) = (u : ℂ) * (z₂ : ℂ) := by simp [rot, z₂]
      _ = ((u * z₂ : Circle) : ℂ) := (Circle.coe_mul u z₂).symm
      _ = (Circle.exp δ : ℂ) := by
          congr 1
          calc u * z₂ = u * (Circle.exp (z₁.angleDiff z₂) * z₁) := by
                  rw [Circle.exp_angleDiff_mul]
            _ = Circle.exp (-(Complex.arg (z₁ : ℂ) + δ)) *
                  (Circle.exp (z₁.angleDiff z₂) * Circle.exp (Complex.arg (z₁ : ℂ))) := by
                  rw [Circle.exp_arg]
            _ = Circle.exp
                  (-(Complex.arg (z₁ : ℂ) + δ) + (z₁.angleDiff z₂ + Complex.arg (z₁ : ℂ))) := by
                  rw [← Circle.exp_add, ← Circle.exp_add]
            _ = Circle.exp δ := by congr 1; dsimp [δ]; ring
  have hlink_rot : EndpointsLink (rotS a₁) (rotS a₂) (rotS b₁) (rotS b₂) :=
    (endpointsLink_homeomorph rotS).mpr hlink
  let rb₁ : Circle := u * w₁; let rb₂ : Circle := u * w₂
  have hrb₁_coe : (rb₁ : ℂ) = (rotS b₁ : ℂ) := by simp [rb₁, rotS, rot, w₁, Circle.coe_mul]
  have hrb₂_coe : (rb₂ : ℂ) = (rotS b₂ : ℂ) := by simp [rb₂, rotS, rot, w₂, Circle.coe_mul]
  have harg_ne : ∀ b : Circle, (b : ℂ) ≠ Circle.exp (-δ) → (b : ℂ) ≠ Circle.exp δ →
      |Complex.arg (b : ℂ)| ≠ δ := fun b h1 h2 heq ↦ by
    rcases (abs_eq hδ0.le).mp heq with hpos | hneg
    · exact h2 (by rw [← hpos, Circle.exp_arg])
    · exact h1 (by rw [show -δ = Complex.arg (b : ℂ) by linarith, Circle.exp_arg])
  have hrb₁_ne : |Complex.arg (rb₁ : ℂ)| ≠ δ :=
    harg_ne rb₁
      (by rw [hrb₁_coe, ← hrot_a₁]; exact Subtype.coe_injective.ne hlink_rot.2.1)
      (by rw [hrb₁_coe, ← hrot_a₂]; exact Subtype.coe_injective.ne hlink_rot.2.2.1)
  have hrb₂_ne : |Complex.arg (rb₂ : ℂ)| ≠ δ :=
    harg_ne rb₂
      (by rw [hrb₂_coe, ← hrot_a₁]; exact Subtype.coe_injective.ne hlink_rot.2.2.2.1)
      (by rw [hrb₂_coe, ← hrot_a₂]; exact Subtype.coe_injective.ne hlink_rot.2.2.2.2.1)
  have hnot_same : ¬ ((|Complex.arg (rb₁ : ℂ)| < δ ∧ |Complex.arg (rb₂ : ℂ)| < δ) ∨
      (δ < |Complex.arg (rb₁ : ℂ)| ∧ δ < |Complex.arg (rb₂ : ℂ)|)) := by
    have hcomp_in : IsPreconnected
        (sphereZeroOneHomeoCircle.symm '' (Circle.exp '' Set.Ioo (-δ) δ)) :=
      (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).image _
        sphereZeroOneHomeoCircle.symm.continuous.continuousOn
    have hcomp_out : IsPreconnected
        (sphereZeroOneHomeoCircle.symm '' (Circle.exp '' Set.Ioo δ (-δ + 2 * Real.pi))) :=
      (isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn).image _
        sphereZeroOneHomeoCircle.symm.continuous.continuousOn
    have hin_sub : sphereZeroOneHomeoCircle.symm '' (Circle.exp '' Set.Ioo (-δ) δ) ⊆
        ({rotS a₁, rotS a₂} : Set (Metric.sphere (0 : ℂ) 1))ᶜ := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩ (h | h)
      · have h' := congrArg Complex.arg (congrArg Subtype.val h)
        simp only [coe_sphereZeroOneHomeoCircle_symm,
          show (rotS a₁ : ℂ) = Circle.exp (-δ) from hrot_a₁] at h'
        rw [Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2]),
          Circle.arg_exp (by linarith) (by linarith)] at h'; linarith [ht.1]
      · have h' := congrArg Complex.arg (congrArg Subtype.val h)
        simp only [coe_sphereZeroOneHomeoCircle_symm,
          show (rotS a₂ : ℂ) = Circle.exp δ from hrot_a₂] at h'
        rw [Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2]),
          Circle.arg_exp (by linarith) (by linarith)] at h'; linarith [ht.2]
    have hout_sub : sphereZeroOneHomeoCircle.symm '' (Circle.exp '' Set.Ioo δ (-δ + 2 * Real.pi)) ⊆
        ({rotS a₁, rotS a₂} : Set (Metric.sphere (0 : ℂ) 1))ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ (h | h)
      · rw [← TauCeti.compl_circleExp_image_Icc] at hz
        have h' : (z : ℂ) = Circle.exp (-δ) := by
          simpa [coe_sphereZeroOneHomeoCircle_symm] using (congrArg Subtype.val h).trans hrot_a₁
        exact hz ⟨-δ, ⟨le_rfl, by linarith⟩, Circle.coe_injective h'.symm⟩
      · rw [← TauCeti.compl_circleExp_image_Icc] at hz
        have h' : (z : ℂ) = Circle.exp δ := by
          simpa [coe_sphereZeroOneHomeoCircle_symm] using (congrArg Subtype.val h).trans hrot_a₂
        exact hz ⟨δ, ⟨by linarith, le_rfl⟩, Circle.coe_injective h'.symm⟩
    have hrb₁_eq : sphereZeroOneHomeoCircle.symm rb₁ = rotS b₁ := Subtype.ext (by simp [hrb₁_coe])
    have hrb₂_eq : sphereZeroOneHomeoCircle.symm rb₂ = rotS b₂ := Subtype.ext (by simp [hrb₂_coe])
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hlink_rot.2.2.2.2.2 (hcomp_in.subset_connectedComponentIn
        ⟨rb₁, ⟨Complex.arg (rb₁ : ℂ), abs_lt.mp h1, Circle.exp_arg rb₁⟩, hrb₁_eq⟩ hin_sub
        ⟨rb₂, ⟨Complex.arg (rb₂ : ℂ), abs_lt.mp h2, Circle.exp_arg rb₂⟩, hrb₂_eq⟩)
    · exact hlink_rot.2.2.2.2.2 (hcomp_out.subset_connectedComponentIn
        ⟨rb₁, by rw [← TauCeti.compl_circleExp_image_Icc, Set.mem_compl_iff,
          TauCeti.mem_circleExp_image_Icc_neg_iff]; linarith, hrb₁_eq⟩ hout_sub
        ⟨rb₂, by rw [← TauCeti.compl_circleExp_image_Icc, Set.mem_compl_iff,
          TauCeti.mem_circleExp_image_Icc_neg_iff]; linarith, hrb₂_eq⟩)
  let K₁ : Set ℂ := rot '' closure (cayleyEmbed '' C₁)
  let K₂ : Set ℂ := rot '' closure (cayleyEmbed '' C₂)
  have hcl_ball : ∀ C : Set ℍ, closure (cayleyEmbed '' C) ⊆ Metric.closedBall 0 1 := fun C ↦
    closure_minimal
      (by rintro _ ⟨w, _, rfl⟩; exact ball_subset_closedBall (cayleyBallHomeomorph w).property)
      isClosed_closedBall
  have hball : ∀ C : Set ℍ, rot '' closure (cayleyEmbed '' C) ⊆ Metric.closedBall 0 1 := by
    rintro C _ ⟨z, hz, rfl⟩; rw [mem_closedBall_zero_iff, hrot_norm]
    exact mem_closedBall_zero_iff.mp (hcl_ball C hz)
  have hrot_sph : rot '' Metric.sphere (0 : ℂ) 1 = Metric.sphere (0 : ℂ) 1 := by
    ext z; simp only [Set.mem_image, mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨w, hw, hwe⟩ ↦ by rw [← hwe, hrot_norm, hw],
      fun hz ↦ ⟨rot.symm z, by simpa [rot] using hz, rot.apply_symm_apply z⟩⟩
  have hK₁s : K₁ ∩ Metric.sphere 0 1 = {(Circle.exp (-δ) : ℂ), (Circle.exp δ : ℂ)} := by
    rw [← hrot_sph, ← Set.image_inter rot.injective, hE₁, Set.image_pair, hrot_a₁, hrot_a₂]
  have hK₂s : K₂ ∩ Metric.sphere 0 1 = {(rb₁ : ℂ), (rb₂ : ℂ)} := by
    rw [← hrot_sph, ← Set.image_inter rot.injective, hE₂, Set.image_pair]
    change {(rotS b₁ : ℂ), (rotS b₂ : ℂ)} = {(rb₁ : ℂ), (rb₂ : ℂ)}
    rw [hrb₁_coe, hrb₂_coe]
  have hK_inter : (K₁ ∩ K₂).Nonempty := by
    have hK₁p : IsPreconnected K₁ :=
      (hC₁c.isPreconnected.image _
        (continuous_subtypeVal.comp cayleyBallHomeomorph.continuous).continuousOn).closure.image
        _ rot.continuous.continuousOn
    have hK₂p : IsPreconnected K₂ :=
      (hC₂c.isPreconnected.image _
        (continuous_subtypeVal.comp cayleyBallHomeomorph.continuous).continuousOn).closure.image
        _ rot.continuous.continuousOn
    rcases lt_or_gt_of_ne hrb₁_ne with h1 | h1 <;> rcases lt_or_gt_of_ne hrb₂_ne with h2 | h2
    · exact absurd (Or.inl ⟨h1, h2⟩) hnot_same
    · exact nonempty_inter_normalized_of_janiszewski hδ0 hδπ h2 h1
        (rot.isClosed_image.mpr isClosed_closure) hK₁p hK₂p (hball C₁) (hball C₂) hK₁s
        (by rw [hK₂s, Set.pair_comm])
    · exact nonempty_inter_normalized_of_janiszewski hδ0 hδπ h1 h2
        (rot.isClosed_image.mpr isClosed_closure) hK₁p hK₂p (hball C₁) (hball C₂) hK₁s hK₂s
    · exact absurd (Or.inr ⟨h1, h2⟩) hnot_same
  obtain ⟨_, ⟨z, hz₁, rfl⟩, ⟨z', hz', heq⟩⟩ := hK_inter
  have hz₂ : z ∈ closure (cayleyEmbed '' C₂) := rot.injective heq ▸ hz'
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    have hz_cl : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hcl_ball C₁ hz₁)
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne hz_cl fun hnorm ↦ ?_)
    have hz_s : z ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hnorm
    have h1 : z ∈ ({(a₁ : ℂ), (a₂ : ℂ)} : Set ℂ) := by rw [← hE₁]; exact ⟨hz₁, hz_s⟩
    have h2 : z ∈ ({(b₁ : ℂ), (b₂ : ℂ)} : Set ℂ) := by rw [← hE₂]; exact ⟨hz₂, hz_s⟩
    rcases h1 with rfl | rfl <;> rcases h2 with heq' | heq'
    · exact hlink.2.1 (Subtype.ext heq'.symm)
    · exact hlink.2.2.2.1 (Subtype.ext heq'.symm)
    · exact hlink.2.2.1 (Subtype.ext heq'.symm)
    · exact hlink.2.2.2.2.1 (Subtype.ext heq'.symm)
  have hmem_of_cl : ∀ {C : Set ℍ}, IsClosed C → z ∈ closure (cayleyEmbed '' C) →
      cayleyBallHomeomorph.symm ⟨z, hz_ball⟩ ∈ C := fun {C} hCcl hzC ↦ by
    obtain ⟨F, hFcl, hFeq⟩ := isClosed_induced_iff.mp (cayleyBallHomeomorph.isClosed_image.mpr hCcl)
    have hsub : cayleyEmbed '' C ⊆ F := by
      rintro _ ⟨w, hw, rfl⟩
      have : cayleyBallHomeomorph w ∈ ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ⁻¹' F :=
        hFeq ▸ ⟨w, hw, rfl⟩
      exact this
    obtain ⟨w, hw, hwe⟩ : (⟨z, hz_ball⟩ : Metric.ball (0 : ℂ) 1) ∈ cayleyBallHomeomorph '' C :=
      hFeq ▸ closure_minimal hsub hFcl hzC
    rwa [← hwe, cayleyBallHomeomorph.symm_apply_apply]
  exact ⟨cayleyBallHomeomorph.symm ⟨z, hz_ball⟩, hmem_of_cl hC₁cl hz₁, hmem_of_cl hC₂cl hz₂⟩

end EndpointLinking

/-! ### Section 2: Stolz-Cone Boundary Limit Sets for Bounded-Distance Curves -/

section BoundaryLimits

private theorem stolz_bounds_of_dist_geodesicLine_one {z : ℍ} {t M : ℝ} (hM : 0 ≤ M)
    (hdist : dist z (geodesicLine 1 t) ≤ M) :
    Real.exp t / (2 * Real.cosh M) ≤ z.im ∧ z.im ≤ 2 * Real.cosh M * Real.exp t ∧
      |z.re| ≤ 2 * Real.cosh M * z.im := by
  have hcosh : Real.cosh (dist z (geodesicLine 1 t)) ≤ Real.cosh M :=
    Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hM])
  rw [UpperHalfPlane.cosh_dist] at hcosh
  have hgt_re : (geodesicLine 1 t).re = 0 := by
    rw [geodesicLine_one_apply]; simp [UpperHalfPlane.re]
  have hgt_im : (geodesicLine 1 t).im = Real.exp t := by
    rw [geodesicLine_one_apply]; simp [UpperHalfPlane.im]
  have hdist_sq : dist (z : ℂ) (geodesicLine 1 t : ℂ) ^ 2 =
      z.re ^ 2 + (z.im - Real.exp t) ^ 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    change (z.re - (geodesicLine 1 t).re) * (z.re - (geodesicLine 1 t).re) +
      (z.im - (geodesicLine 1 t).im) * (z.im - (geodesicLine 1 t).im) = _
    rw [hgt_re, hgt_im]; ring
  rw [hdist_sq, hgt_im] at hcosh
  have hpos : 0 < 2 * z.im * Real.exp t := by positivity [z.im_pos, Real.exp_pos t]
  have hmul : z.re ^ 2 + (z.im - Real.exp t) ^ 2 ≤
      (Real.cosh M - 1) * (2 * z.im * Real.exp t) := by
    have := (div_le_iff₀ hpos).mp (by linarith : (z.re ^ 2 + (z.im - Real.exp t) ^ 2) /
      (2 * z.im * Real.exp t) ≤ Real.cosh M - 1)
    exact this
  set K : ℝ := 2 * Real.cosh M
  have hKpos : 0 < K := by have := Real.one_le_cosh M; positivity
  have hmain : z.re ^ 2 + z.im ^ 2 + Real.exp t ^ 2 ≤ K * z.im * Real.exp t := by
    dsimp [K]; linarith [show (z.im - Real.exp t) ^ 2 =
      z.im ^ 2 - 2 * z.im * Real.exp t + Real.exp t ^ 2 by ring]
  have hhi : z.im ≤ K * Real.exp t := by
    have : z.im * z.im ≤ (K * Real.exp t) * z.im := by
      nlinarith [sq_nonneg z.re, sq_nonneg (Real.exp t)]
    exact le_of_mul_le_mul_right this z.im_pos
  have hlo : Real.exp t / K ≤ z.im := by
    rw [div_le_iff₀ hKpos]
    have : Real.exp t * Real.exp t ≤ (z.im * K) * Real.exp t := by
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    exact le_of_mul_le_mul_right this (Real.exp_pos t)
  have hre_sq : z.re ^ 2 ≤ (K * z.im) ^ 2 := by
    have : Real.exp t ≤ K * z.im := (div_le_iff₀ hKpos).mp hlo |>.trans_eq (mul_comm _ _)
    nlinarith [sq_nonneg z.im, sq_nonneg (Real.exp t), mul_nonneg hKpos.le z.im_pos.le]
  have hre : |z.re| ≤ K * z.im := by
    rw [← abs_of_nonneg (mul_nonneg hKpos.le z.im_pos.le)]
    exact sq_le_sq.mp hre_sq
  exact ⟨hlo, hhi, hre⟩

/-- **Stolz-cone boundary limit theorem**: if `C ⊆ ℍ` lies within hyperbolic distance `M` of
`geodesicLine h` and visits arbitrarily large positive and negative parameters along it,
then the Cayley boundary accumulation set `closure (cayleyEmbed '' C) ∩ sphere (0 : ℂ) 1` equals
the two-point ideal endpoint set `{onePointCayleyEquiv (h • 0), onePointCayleyEquiv (h • ∞)}`. -/
theorem closure_cayleyEmbed_inter_sphere_of_bounded_dist {h : PSL(2, ℝ)} {C : Set ℍ}
    {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ z ∈ C, ∃ t : ℝ, dist z (geodesicLine h t) ≤ M)
    (htop : ∀ R : ℝ, ∃ z ∈ C, ∃ t : ℝ, R ≤ t ∧ dist z (geodesicLine h t) ≤ M)
    (hbot : ∀ R : ℝ, ∃ z ∈ C, ∃ t : ℝ, t ≤ R ∧ dist z (geodesicLine h t) ≤ M) :
    closure (cayleyEmbed '' C) ∩ Metric.sphere (0 : ℂ) 1 =
      {(onePointCayleyEquiv (h • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
       (onePointCayleyEquiv (h • (∞ : OnePoint ℝ)) : ℂ)} := by
  -- First reduce to `h = 1` via the closed-ball homeomorphism `cayleyClosedBallHomeo h`.
  suffices h1 : ∀ {C' : Set ℍ},
      (∀ z ∈ C', ∃ t : ℝ, dist z (geodesicLine 1 t) ≤ M) →
      (∀ R : ℝ, ∃ z ∈ C', ∃ t : ℝ, R ≤ t ∧ dist z (geodesicLine 1 t) ≤ M) →
      (∀ R : ℝ, ∃ z ∈ C', ∃ t : ℝ, t ≤ R ∧ dist z (geodesicLine 1 t) ≤ M) →
      closure (cayleyEmbed '' C') ∩ Metric.sphere (0 : ℂ) 1 =
        {(onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ) : ℂ),
         (onePointCayleyEquiv (∞ : OnePoint ℝ) : ℂ)} by
    let C' : Set ℍ := h⁻¹ • C
    have hdist_inv : ∀ (z : ℍ) (t : ℝ),
        dist (h⁻¹ • z) (geodesicLine 1 t) = dist z (geodesicLine h t) := fun z t ↦ by
      rw [← dist_smul h (h⁻¹ • z) (geodesicLine 1 t), smul_inv_smul, smul_geodesicLine, mul_one]
    have hbdd' : ∀ z ∈ C', ∃ t : ℝ, dist z (geodesicLine 1 t) ≤ M := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, ht⟩ := hbdd z hz
      exact ⟨t, by rwa [hdist_inv]⟩
    have htop' : ∀ R : ℝ, ∃ z ∈ C', ∃ t : ℝ, R ≤ t ∧ dist z (geodesicLine 1 t) ≤ M := fun R ↦ by
      obtain ⟨z, hz, t, htR, ht⟩ := htop R
      exact ⟨h⁻¹ • z, ⟨z, hz, rfl⟩, t, htR, by rwa [hdist_inv]⟩
    have hbot' : ∀ R : ℝ, ∃ z ∈ C', ∃ t : ℝ, t ≤ R ∧ dist z (geodesicLine 1 t) ≤ M := fun R ↦ by
      obtain ⟨z, hz, t, htR, ht⟩ := hbot R
      exact ⟨h⁻¹ • z, ⟨z, hz, rfl⟩, t, htR, by rwa [hdist_inv]⟩
    have hbase := h1 hbdd' htop' hbot'
    let e := cayleyClosedBallHomeo h
    let emb : Metric.closedBall (0 : ℂ) 1 → ℂ := Subtype.val
    let S' : Set (Metric.closedBall (0 : ℂ) 1) :=
      (fun z : ℍ ↦ ⟨cayleyEmbed z, ball_subset_closedBall (cayleyBallHomeomorph z).property⟩) '' C'
    let S : Set (Metric.closedBall (0 : ℂ) 1) :=
      (fun z : ℍ ↦ ⟨cayleyEmbed z, ball_subset_closedBall (cayleyBallHomeomorph z).property⟩) '' C
    have heS : e '' S' = S := by
      ext w; simp only [S, S', Set.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        refine ⟨z, hz, Subtype.ext ?_⟩
        dsimp only [e, cayleyEmbed]
        rw [coe_cayleyClosedBallHomeo_ball, smul_inv_smul]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨cayleyEmbed (h⁻¹ • z), ball_subset_closedBall (cayleyBallHomeomorph _).property⟩,
          ⟨h⁻¹ • z, ⟨z, hz, rfl⟩, rfl⟩, Subtype.ext ?_⟩
        dsimp only [e, cayleyEmbed]
        rw [coe_cayleyClosedBallHomeo_ball, smul_inv_smul]
    have hemb_cl : ∀ T : Set (Metric.closedBall (0 : ℂ) 1),
        emb '' closure T = closure (emb '' T) := fun T ↦
      ((Topology.IsClosedEmbedding.subtypeVal isClosed_closedBall).closure_image_eq T).symm
    have himg_eq : emb '' S = cayleyEmbed '' C := by
      ext z; simp [S, emb]
    have himg_eq' : emb '' S' = cayleyEmbed '' C' := by
      ext z; simp [S', emb]
    have hsph_img : emb '' (e '' (closure S' ∩ {w | (w : ℂ) ∈ Metric.sphere (0 : ℂ) 1})) =
        closure (cayleyEmbed '' C) ∩ Metric.sphere (0 : ℂ) 1 := by
      rw [Set.image_inter e.injective, e.image_closure, heS]
      ext z; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, emb]
      constructor
      · rintro ⟨w, ⟨hwcl, ⟨v, hvS, rfl⟩⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · have hmem : (e v : ℂ) ∈ emb '' closure S := ⟨e v, hwcl, rfl⟩
          rwa [hemb_cl, himg_eq] at hmem
        · have hv : (v : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := hvS
          have hvv := (cayleySphereHomeo h ⟨(v : ℂ), hv⟩).property
          simpa [e, coe_cayleySphereHomeo] using hvv
      · rintro ⟨hzcl, hzs⟩
        have hzB : z ∈ Metric.closedBall (0 : ℂ) 1 := sphere_subset_closedBall hzs
        have hwcl : (⟨z, hzB⟩ : Metric.closedBall (0 : ℂ) 1) ∈ closure S := by
          have : z ∈ emb '' closure S := by rw [hemb_cl, himg_eq]; exact hzcl
          obtain ⟨w, hw, hwe⟩ := this
          have hwe' : w = ⟨z, hzB⟩ := Subtype.ext hwe
          exact hwe' ▸ hw
        refine ⟨⟨z, hzB⟩, ⟨hwcl, e.symm ⟨z, hzB⟩, ?_, e.apply_symm_apply _⟩, rfl⟩
        dsimp only [e]; rw [cayleyClosedBallHomeo_symm]
        have hvv := (cayleySphereHomeo h⁻¹ ⟨z, hzs⟩).property
        simpa [coe_cayleySphereHomeo] using hvv
    rw [← hsph_img]
    have hbaseS : closure S' ∩ {w : Metric.closedBall (0 : ℂ) 1 | (w : ℂ) ∈ Metric.sphere 0 1} =
        {⟨(onePointCayleyEquiv ((0 : ℝ) : OnePoint ℝ) : ℂ),
            sphere_subset_closedBall (onePointCayleyEquiv _).property⟩,
         ⟨(onePointCayleyEquiv (∞ : OnePoint ℝ) : ℂ),
            sphere_subset_closedBall (onePointCayleyEquiv _).property⟩} := by
      ext w
      have hiff : w ∈ closure S' ↔ (w : ℂ) ∈ closure (cayleyEmbed '' C') := by
        rw [← himg_eq', ← hemb_cl]
        exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨v, hv, hve⟩ ↦ Subtype.ext hve ▸ hv⟩
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, Subtype.ext_iff]
      exact Set.ext_iff.mp hbase (w : ℂ)
    rw [hbaseS, Set.image_pair, Set.image_pair]
    simp only [emb, e, coe_cayleyClosedBallHomeo_sphere]
  -- Now prove the normalized `h = 1` case via Stolz bounds.
  intro C' hbdd' htop' hbot'
  set K : ℝ := 2 * Real.cosh M
  have hKpos : 0 < K := by have := Real.one_le_cosh M; positivity
  ext u; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    coe_onePointCayleyEquiv_zero, coe_onePointCayleyEquiv_infty]
  constructor
  · rintro ⟨hucl, hus⟩
    by_cases hu1 : u = 1
    · exact Or.inr hu1
    · left
      have h1u : (1 : ℂ) - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
      let invC : ℂ → ℂ := fun w ↦ Complex.I * (1 + w) / (1 - w)
      have hcont : ContinuousAt invC u :=
        (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
          (continuousAt_const.sub continuousAt_id) h1u
      have hinv_z : ∀ z : ℍ, invC (cayleyEmbed z) = (z : ℂ) := fun z ↦ by
        simp only [invC, cayleyEmbed_apply, coe_cayleyBallHomeomorph]
        have hzI : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
        have hden : 1 - ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) =
            2 * Complex.I / ((z : ℂ) + Complex.I) := by field_simp [hzI]; ring
        rw [hden]
        have h2I : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
        field_simp [hzI, h2I]; ring
      have hinv_real : (invC u).im = 0 := by
        have hns : u.re * u.re + u.im * u.im = 1 := by
          have := mem_sphere_zero_iff_norm.mp hus
          have h2 : Complex.normSq u = 1 := by rw [← Complex.sq_norm, this, one_pow]
          simpa [Complex.normSq_apply] using h2
        simp only [invC, Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        rw [← sub_div]; convert zero_div (Complex.normSq (1 - u)); nlinarith
      have hstolz_cl : |(invC u).re| ≤ K * (invC u).im := by
        have hmem_cl : invC u ∈ closure (invC '' (cayleyEmbed '' C')) := by
          rw [mem_closure_iff_nhds]
          intro V hV
          obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.mp hucl (invC ⁻¹' V) (hcont hV)
          exact ⟨invC w, hw1, w, hw2, rfl⟩
        have hsub : invC '' (cayleyEmbed '' C') ⊆ {w : ℂ | |w.re| ≤ K * w.im} := by
          rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          rw [hinv_z z]
          obtain ⟨t, ht⟩ := hbdd' z hz
          exact (stolz_bounds_of_dist_geodesicLine_one hM ht).2.2
        have hcl_cone : IsClosed {w : ℂ | |w.re| ≤ K * w.im} :=
          isClosed_le (continuous_abs.comp Complex.continuous_re)
            (continuous_const.mul Complex.continuous_im)
        exact closure_minimal hsub hcl_cone hmem_cl
      have hre0 : (invC u).re = 0 := by
        rw [hinv_real, mul_zero] at hstolz_cl
        exact abs_nonpos_iff.mp hstolz_cl
      have hinv0 : invC u = 0 := Complex.ext hre0 hinv_real
      have h1pu : 1 + u = 0 := by
        have := (div_eq_zero_iff.mp hinv0).resolve_right h1u
        exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
      exact eq_neg_of_add_eq_zero_right h1pu
  · rintro (rfl | rfl)
    · refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by simp⟩
      set R : ℝ := Real.log (ε / (4 * K * (K + 1)))
      obtain ⟨z, hz, t, htR, ht⟩ := hbot' R
      obtain ⟨_, hhi, hre⟩ := stolz_bounds_of_dist_geodesicLine_one hM ht
      refine ⟨cayleyEmbed z, ⟨z, hz, rfl⟩, ?_⟩
      rw [dist_comm, Complex.dist_eq, sub_neg_eq_add, cayleyEmbed_apply, coe_cayleyBallHomeomorph]
      have hzI : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
      have hsimp : ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) + 1 =
          2 * (z : ℂ) / ((z : ℂ) + Complex.I) := by field_simp [hzI]; ring
      rw [hsimp, norm_div, norm_mul, Complex.norm_ofNat]
      have hden_ge : (1 : ℝ) ≤ ‖(z : ℂ) + Complex.I‖ := by
        have h1 : ((z : ℂ) + Complex.I).im ≤ ‖(z : ℂ) + Complex.I‖ := Complex.im_le_norm _
        simp only [Complex.add_im, Complex.I_im, UpperHalfPlane.coe_im] at h1
        linarith [z.im_pos]
      have hzn : ‖(z : ℂ)‖ ≤ (K + 1) * z.im := by
        calc ‖(z : ℂ)‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im (z : ℂ)
          _ = |z.re| + z.im := by rw [abs_of_pos z.im_pos]
          _ ≤ K * z.im + z.im := by linarith
          _ = (K + 1) * z.im := by ring
      have heR : Real.exp t ≤ ε / (4 * K * (K + 1)) := by
        calc Real.exp t ≤ Real.exp R := Real.exp_le_exp.mpr htR
          _ = ε / (4 * K * (K + 1)) := Real.exp_log (by positivity)
      have hK1 : 0 ≤ (K + 1) * K := by positivity
      calc 2 * ‖(z : ℂ)‖ / ‖(z : ℂ) + Complex.I‖ ≤ 2 * ‖(z : ℂ)‖ / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hden_ge
        _ = 2 * ‖(z : ℂ)‖ := div_one _
        _ ≤ 2 * ((K + 1) * (K * Real.exp t)) := by
            have : z.im ≤ K * Real.exp t := hhi; nlinarith
        _ ≤ 2 * ((K + 1) * (K * (ε / (4 * K * (K + 1))))) := by
            have : (K + 1) * K * Real.exp t ≤ (K + 1) * K * (ε / (4 * K * (K + 1))) :=
              mul_le_mul_of_nonneg_left heR hK1
            linarith
        _ = ε / 2 := by field_simp [hKpos.ne', (show K + 1 ≠ 0 by positivity)]; ring
        _ < ε := half_lt_self hε
    · refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by simp⟩
      set R : ℝ := Real.log (4 * K / ε)
      obtain ⟨z, hz, t, htR, ht⟩ := htop' R
      obtain ⟨hlo, _, _⟩ := stolz_bounds_of_dist_geodesicLine_one hM ht
      refine ⟨cayleyEmbed z, ⟨z, hz, rfl⟩, ?_⟩
      rw [dist_comm, Complex.dist_eq, cayleyEmbed_apply, coe_cayleyBallHomeomorph]
      have hzI : (z : ℂ) + Complex.I ≠ 0 := TauCeti.add_I_ne_zero_of_im_nonneg z.im_pos.le
      have hsimp : ((z : ℂ) - Complex.I) / ((z : ℂ) + Complex.I) - 1 =
          -(2 * Complex.I) / ((z : ℂ) + Complex.I) := by field_simp [hzI]; ring
      rw [hsimp, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have heR : 4 * K / ε ≤ Real.exp t := by
        calc 4 * K / ε = Real.exp R := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp t := Real.exp_le_exp.mpr htR
      have hden_ge : 4 / ε ≤ ‖(z : ℂ) + Complex.I‖ := by
        have h1 : ((z : ℂ) + Complex.I).im ≤ ‖(z : ℂ) + Complex.I‖ := Complex.im_le_norm _
        simp only [Complex.add_im, Complex.I_im, UpperHalfPlane.coe_im] at h1
        have hlo' : Real.exp t / K ≤ z.im := hlo
        have h2 : 4 / ε ≤ Real.exp t / K := by
          rw [div_le_div_iff₀ hε hKpos]
          have := (div_le_iff₀ hε).mp heR; linarith
        linarith
      calc 2 / ‖(z : ℂ) + Complex.I‖ ≤ 2 / (4 / ε) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hden_ge
        _ = ε / 2 := by field_simp [hε.ne']; ring
        _ < ε := half_lt_self hε

/-- The Cayley closure of any hyperbolic geodesic line `geodesicLine h` meets `sphere (0 : ℂ) 1`
in its two ideal endpoints `{onePointCayleyEquiv (h • 0), onePointCayleyEquiv (h • ∞)}`. -/
theorem closure_cayleyEmbed_range_geodesicLine_inter_sphere (h : PSL(2, ℝ)) :
    closure (cayleyEmbed '' Set.range (geodesicLine h)) ∩ Metric.sphere (0 : ℂ) 1 =
      {(onePointCayleyEquiv (h • ((0 : ℝ) : OnePoint ℝ)) : ℂ),
       (onePointCayleyEquiv (h • (∞ : OnePoint ℝ)) : ℂ)} :=
  closure_cayleyEmbed_inter_sphere_of_bounded_dist le_rfl
    (fun _ ⟨t, ht⟩ ↦ ⟨t, by rw [← ht, dist_self]⟩)
    (fun R ↦ ⟨geodesicLine h R, ⟨R, rfl⟩, R, le_rfl, by rw [dist_self]⟩)
    (fun R ↦ ⟨geodesicLine h R, ⟨R, rfl⟩, R, le_rfl, by rw [dist_self]⟩)

end BoundaryLimits

end TopologicalSpace

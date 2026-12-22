module

public import PaperLib.Geometry.Sphere.Cap
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Spherical Covering Radius and Optimal Spherical Codes

In a real inner product space `E`, the angular distance
`InnerProductGeometry.sphericalAngleDist C u` from a unit vector `u` to a subset
`C ⊆ Metric.sphere (0 : E) 1` is the infimum of unoriented angles `angle (u : E) (c : E)` over
`c ∈ C` (defaulting to `π` when `C = ∅`), and equals `Real.arccos (sphericalMaxInner C u)`
where `sphericalMaxInner C u` is the corresponding supremum of inner products (defaulting to
`-1`). Taking the supremum over `u : Metric.sphere (0 : E) 1` defines the spherical covering
radius `InnerProductGeometry.sphericalCovRad C` and its cosine
`InnerProductGeometry.sphericalCosCovRad C`.

For nonempty finite codes `C`, `sphericalCovRad (C : Set _) ≤ θ` for `θ ∈ [0, π]` is equivalent to
covering the entire unit sphere by the closed spherical caps `Metric.closedSphericalCap (c : E)
(Real.cos θ)` for `c ∈ C`. On `EuclideanSpace ℝ (Fin n)` with `2 ≤ n`, great-circle embeddings
from `(0, 1)` show `Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)`, ensuring that the
optimal spherical covering radius `InnerProductGeometry.optSphericalCovRad n m` over `m`-point
codes is well-behaved, bounded in `[0, π]`, and antitone in `m`. Concrete witnesses on
`EuclideanSpace ℝ (Fin 2)` certify the empty code covering radius `π`, the antipodal pair
`{(1, 0), (-1, 0)}` with covering radius `π / 2`, and `optSphericalCovRad 2 2 ≤ π / 2 < π =
optSphericalCovRad 2 1`.

## Main declarations

* `InnerProductGeometry.sphericalAngleDist` (`sphericalAngleDist_def`, `sphericalAngleDist_nonneg`,
  `sphericalAngleDist_le_pi`, `sphericalAngleDist_le_of_mem`,
  `sphericalAngleDist_eq_sInf_of_nonempty`, `sphericalAngleDist_eq_finset_inf'`,
  `sphericalAngleDist_empty`, `sphericalAngleDist_antitone`,
  `sphericalAngleDist_le_iff_of_finset`, `sphericalAngleDist_linearIsometryEquiv`).
* `InnerProductGeometry.sphericalMaxInner` (`sphericalMaxInner_def`, `sphericalMaxInner_mem_Icc`,
  `sphericalMaxInner_eq_sSup_of_nonempty`, `sphericalMaxInner_eq_finset_sup'`,
  `sphericalAngleDist_eq_arccos_sphericalMaxInner`, `cos_sphericalAngleDist_eq_sphericalMaxInner`).
* `InnerProductGeometry.sphericalCovRad` (`sphericalCovRad_def`, `sphericalCovRad_nonneg`,
  `sphericalCovRad_le_pi`, `sphericalAngleDist_le_sphericalCovRad`, `sphericalCovRad_le_iff`,
  `sphericalCovRad_antitone`, `sphericalCovRad_linearIsometryEquiv`,
  `sphericalCovRad_le_iff_closedSphericalCap`,
  `sphericalCovRad_le_of_subset_iUnion_closedSphericalCap`, `sphericalCovRad_empty`).
* `InnerProductGeometry.sphericalCosCovRad` (`sphericalCosCovRad_def`,
  `sphericalCosCovRad_mem_Icc`, `sphericalCovRad_eq_arccos_sphericalCosCovRad`,
  `cos_sphericalCovRad_eq_sphericalCosCovRad`).
* `InnerProductGeometry.infinite_sphere_of_two_le`, `InnerProductGeometry.optSphericalCovRad`
  (`optSphericalCovRad_def`, `optSphericalCovRad_nonneg`, `optSphericalCovRad_le_pi`,
  `optSphericalCovRad_le_of_card_eq`, `le_optSphericalCovRad`, `optSphericalCovRad_antitone`).
* `InnerProductGeometry.antipodalCodeFinTwo` (`antipodalCodeFinTwo_def`,
  `antipodalCodeFinTwo_card`), `InnerProductGeometry.sphericalCovRad_empty_euclideanFinTwo`,
  `InnerProductGeometry.sphericalCovRad_antipodalCodeFinTwo`,
  `InnerProductGeometry.optSphericalCovRad_two_two_le`,
  `InnerProductGeometry.optSphericalCovRad_two_one_eq`.

## References

* Bardia Zadeh, George A. Constantinides, *Direction-Preserving Number Representations*,
  arXiv:2605.07662 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace

namespace InnerProductGeometry

section UnitSphereAux

private lemma unitSphere_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nonempty (Metric.sphere (0 : E) 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  refine ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 ?_⟩⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

private lemma inner_unitSphere_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u c : Metric.sphere (0 : E) 1) :
    ⟪(u : E), (c : E)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm (u : E) (c : E)

private lemma arccos_inner_unitSphere_eq_angle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u c : Metric.sphere (0 : E) 1) :
    Real.arccos ⟪(u : E), (c : E)⟫_ℝ = InnerProductGeometry.angle (u : E) (c : E) := by
  rw [inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere c),
    Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]

end UnitSphereAux

/-! ### 1. Angular Distance to a Spherical Subset -/

section SphericalAngleDist

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The angular distance from a unit vector `u` to a subset `C` of `Metric.sphere (0 : E) 1`,
defined as `sInf (insert Real.pi ((fun c ↦ angle (u : E) (c : E)) '' C))` (defaulting to `π`
when `C = ∅`). -/
noncomputable def sphericalAngleDist (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) : ℝ :=
  sInf (insert Real.pi ((fun c : Metric.sphere (0 : E) 1 ↦
    InnerProductGeometry.angle (u : E) (c : E)) '' C))

/-- Definitional unfolding of `InnerProductGeometry.sphericalAngleDist`. -/
theorem sphericalAngleDist_def (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    sphericalAngleDist C u =
      sInf (insert Real.pi ((fun c : Metric.sphere (0 : E) 1 ↦
        InnerProductGeometry.angle (u : E) (c : E)) '' C)) :=
  (rfl)

private lemma zero_le_of_mem_insert_pi_angle (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) {x : ℝ}
    (hx : x ∈ insert Real.pi
      ((fun c : Metric.sphere (0 : E) 1 ↦ InnerProductGeometry.angle (u : E) (c : E)) '' C)) :
    0 ≤ x := by
  rcases hx with rfl | ⟨c, _, hx⟩
  · exact Real.pi_pos.le
  · rw [← hx]
    exact angle_nonneg (u : E) (c : E)

private lemma bddBelow_insert_pi_angle (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    BddBelow (insert Real.pi
      ((fun c : Metric.sphere (0 : E) 1 ↦ InnerProductGeometry.angle (u : E) (c : E)) '' C)) :=
  ⟨0, fun _ hx ↦ zero_le_of_mem_insert_pi_angle C u hx⟩

private lemma bddBelow_image_angle (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    BddBelow ((fun c : Metric.sphere (0 : E) 1 ↦
      InnerProductGeometry.angle (u : E) (c : E)) '' C) :=
  ⟨0, fun _ ⟨c, _, hx⟩ ↦ hx ▸ angle_nonneg (u : E) (c : E)⟩

/-- The angular distance `sphericalAngleDist C u` is nonnegative. -/
theorem sphericalAngleDist_nonneg (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    0 ≤ sphericalAngleDist C u :=
  le_csInf (Set.insert_nonempty _ _) fun _ hx ↦ zero_le_of_mem_insert_pi_angle C u hx

/-- The angular distance `sphericalAngleDist C u` is at most `π`. -/
theorem sphericalAngleDist_le_pi (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    sphericalAngleDist C u ≤ Real.pi :=
  csInf_le (bddBelow_insert_pi_angle C u) (Set.mem_insert _ _)

/-- For every `c ∈ C`, `sphericalAngleDist C u ≤ angle (u : E) (c : E)`. -/
theorem sphericalAngleDist_le_of_mem {C : Set (Metric.sphere (0 : E) 1)}
    {u c : Metric.sphere (0 : E) 1} (hc : c ∈ C) :
    sphericalAngleDist C u ≤ InnerProductGeometry.angle (u : E) (c : E) :=
  csInf_le (bddBelow_insert_pi_angle C u)
    (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hc))

/-- For a nonempty subset `C`, `sphericalAngleDist C u` equals the infimum of
`angle (u : E) (c : E)` over `c ∈ C`. -/
theorem sphericalAngleDist_eq_sInf_of_nonempty {C : Set (Metric.sphere (0 : E) 1)}
    (hC : C.Nonempty) (u : Metric.sphere (0 : E) 1) :
    sphericalAngleDist C u =
      sInf ((fun c : Metric.sphere (0 : E) 1 ↦
        InnerProductGeometry.angle (u : E) (c : E)) '' C) := by
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf (bddBelow_insert_pi_angle C u) (hC.image _) (Set.subset_insert _ _)
  · obtain ⟨c₀, hc₀⟩ := hC
    refine le_csInf (Set.insert_nonempty _ _) fun x hx ↦ ?_
    rcases hx with rfl | hx'
    · exact (csInf_le (bddBelow_image_angle C u)
        (Set.mem_image_of_mem _ hc₀)).trans (angle_le_pi (u : E) (c₀ : E))
    · exact csInf_le (bddBelow_image_angle C u) hx'

/-- For a nonempty finite subset `C`, `sphericalAngleDist (C : Set _) u` equals `C.inf'` of
`c ↦ angle (u : E) (c : E)`. -/
theorem sphericalAngleDist_eq_finset_inf' (C : Finset (Metric.sphere (0 : E) 1))
    (hC : C.Nonempty) (u : Metric.sphere (0 : E) 1) :
    sphericalAngleDist (C : Set (Metric.sphere (0 : E) 1)) u =
      C.inf' hC (fun c ↦ InnerProductGeometry.angle (u : E) (c : E)) := by
  rw [sphericalAngleDist_eq_sInf_of_nonempty hC u]
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc, hmin⟩ :=
      Finset.exists_mem_eq_inf' hC (fun c ↦ InnerProductGeometry.angle (u : E) (c : E))
    rw [hmin]
    exact csInf_le (bddBelow_image_angle (C : Set _) u)
      (Set.mem_image_of_mem _ (Finset.mem_coe.2 hc))
  · refine le_csInf ((Finset.coe_nonempty.2 hC).image _) fun x ⟨c, hc, hx⟩ ↦ ?_
    rw [← hx]
    exact Finset.inf'_le (s := C) (b := c)
      (fun c ↦ InnerProductGeometry.angle (u : E) (c : E)) (Finset.mem_coe.1 hc)

/-- On the empty set, `sphericalAngleDist ∅ u` equals `π`. -/
@[simp, grind =]
theorem sphericalAngleDist_empty (u : Metric.sphere (0 : E) 1) :
    sphericalAngleDist (∅ : Set (Metric.sphere (0 : E) 1)) u = Real.pi := by
  simp [sphericalAngleDist_def]

/-- `sphericalAngleDist C u` is antitone in the subset `C`. -/
theorem sphericalAngleDist_antitone (u : Metric.sphere (0 : E) 1) :
    Antitone (fun C : Set (Metric.sphere (0 : E) 1) ↦ sphericalAngleDist C u) := by
  intro C₁ C₂ hC
  exact csInf_le_csInf (bddBelow_insert_pi_angle C₂ u) (Set.insert_nonempty _ _)
    (Set.insert_subset_insert (Set.image_mono hC))

/-- For a nonempty finite subset `C`, `sphericalAngleDist (C : Set _) u ≤ θ` if and only if
some `c ∈ C` satisfies `angle (u : E) (c : E) ≤ θ`. -/
theorem sphericalAngleDist_le_iff_of_finset (C : Finset (Metric.sphere (0 : E) 1))
    (hC : C.Nonempty) (u : Metric.sphere (0 : E) 1) {θ : ℝ} :
    sphericalAngleDist (C : Set (Metric.sphere (0 : E) 1)) u ≤ θ ↔
      ∃ c ∈ C, InnerProductGeometry.angle (u : E) (c : E) ≤ θ := by
  rw [sphericalAngleDist_eq_finset_inf' C hC u, Finset.inf'_le_iff]

/-- Linear isometric equivalences preserve `sphericalAngleDist`. -/
@[simp]
theorem sphericalAngleDist_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    (C : Set (Metric.sphere (0 : E) 1)) (u : Metric.sphere (0 : E) 1) :
    sphericalAngleDist (e.unitSphereEquiv '' C) (e.unitSphereEquiv u) =
      sphericalAngleDist C u := by
  simp only [sphericalAngleDist_def, Set.image_image, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  congr! 3
  exact e.toLinearIsometry.angle_map _ _

end SphericalAngleDist

/-! ### 2. Maximum Inner Product and Arccos Identity -/

section SphericalMaxInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The maximum inner product between a unit vector `u` and elements of
`C ⊆ Metric.sphere (0 : E) 1`, defined as
`sSup (insert (-1 : ℝ) ((fun c ↦ ⟪(u : E), (c : E)⟫_ℝ) '' C))` (defaulting to `-1` when
`C = ∅`). -/
noncomputable def sphericalMaxInner (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) : ℝ :=
  sSup (insert (-1 : ℝ) ((fun c : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (c : E)⟫_ℝ) '' C))

/-- Definitional unfolding of `InnerProductGeometry.sphericalMaxInner`. -/
theorem sphericalMaxInner_def (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    sphericalMaxInner C u =
      sSup (insert (-1 : ℝ) ((fun c : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (c : E)⟫_ℝ) '' C)) :=
  (rfl)

private lemma le_one_of_mem_insert_neg_one_inner (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) {x : ℝ}
    (hx : x ∈ insert (-1 : ℝ)
      ((fun c : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (c : E)⟫_ℝ) '' C)) :
    x ≤ 1 := by
  rcases hx with rfl | ⟨c, _, hx⟩
  · norm_num
  · rw [← hx]
    exact (inner_unitSphere_mem_Icc u c).2

private lemma bddAbove_insert_neg_one_inner (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    BddAbove (insert (-1 : ℝ)
      ((fun c : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (c : E)⟫_ℝ) '' C)) :=
  ⟨1, fun _ hx ↦ le_one_of_mem_insert_neg_one_inner C u hx⟩

private lemma bddAbove_image_inner (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    BddAbove ((fun c : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (c : E)⟫_ℝ) '' C) :=
  ⟨1, fun _ ⟨c, _, hx⟩ ↦ hx ▸ (inner_unitSphere_mem_Icc u c).2⟩

/-- The supremum inner product `sphericalMaxInner C u` lies in `[-1, 1]`. -/
theorem sphericalMaxInner_mem_Icc (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    sphericalMaxInner C u ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_csSup (bddAbove_insert_neg_one_inner C u) (Set.mem_insert _ _),
    csSup_le (Set.insert_nonempty _ _) fun _ hx ↦ le_one_of_mem_insert_neg_one_inner C u hx⟩

/-- For a nonempty subset `C`, `sphericalMaxInner C u` equals the supremum of
`⟪(u : E), (c : E)⟫_ℝ` over `c ∈ C`. -/
theorem sphericalMaxInner_eq_sSup_of_nonempty {C : Set (Metric.sphere (0 : E) 1)}
    (hC : C.Nonempty) (u : Metric.sphere (0 : E) 1) :
    sphericalMaxInner C u =
      sSup ((fun c : Metric.sphere (0 : E) 1 ↦ ⟪(u : E), (c : E)⟫_ℝ) '' C) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c₀, hc₀⟩ := hC
    refine csSup_le (Set.insert_nonempty _ _) fun x hx ↦ ?_
    rcases hx with rfl | hx'
    · exact (inner_unitSphere_mem_Icc u c₀).1.trans
        (le_csSup (bddAbove_image_inner C u) (Set.mem_image_of_mem _ hc₀))
    · exact le_csSup (bddAbove_image_inner C u) hx'
  · exact csSup_le_csSup (bddAbove_insert_neg_one_inner C u) (hC.image _) (Set.subset_insert _ _)

/-- For a nonempty finite subset `C`, `sphericalMaxInner (C : Set _) u` equals `C.sup'` of
`c ↦ ⟪(u : E), (c : E)⟫_ℝ`. -/
theorem sphericalMaxInner_eq_finset_sup' (C : Finset (Metric.sphere (0 : E) 1))
    (hC : C.Nonempty) (u : Metric.sphere (0 : E) 1) :
    sphericalMaxInner (C : Set (Metric.sphere (0 : E) 1)) u =
      C.sup' hC (fun c ↦ ⟪(u : E), (c : E)⟫_ℝ) := by
  rw [sphericalMaxInner_eq_sSup_of_nonempty hC u]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((Finset.coe_nonempty.2 hC).image _) fun x ⟨c, hc, hx⟩ ↦ ?_
    rw [← hx]
    exact Finset.le_sup' (s := C) (b := c) (fun c ↦ ⟪(u : E), (c : E)⟫_ℝ) (Finset.mem_coe.1 hc)
  · obtain ⟨c, hc, hmax⟩ := Finset.exists_mem_eq_sup' hC (fun c ↦ ⟪(u : E), (c : E)⟫_ℝ)
    rw [hmax]
    exact le_csSup (bddAbove_image_inner (C : Set _) u)
      (Set.mem_image_of_mem _ (Finset.mem_coe.2 hc))

/-- `sphericalAngleDist C u` equals `Real.arccos (sphericalMaxInner C u)`. -/
theorem sphericalAngleDist_eq_arccos_sphericalMaxInner (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    sphericalAngleDist C u = Real.arccos (sphericalMaxInner C u) := by
  have hmIcc : sphericalMaxInner C u ∈ Set.Icc (-1 : ℝ) 1 := sphericalMaxInner_mem_Icc C u
  refine le_antisymm ?_ ?_
  · have hdIcc : sphericalAngleDist C u ∈ Set.Icc 0 Real.pi :=
      ⟨sphericalAngleDist_nonneg C u, sphericalAngleDist_le_pi C u⟩
    have haIcc : Real.arccos (sphericalMaxInner C u) ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    rw [← Real.strictAntiOn_cos.le_iff_ge haIcc hdIcc, Real.cos_arccos hmIcc.1 hmIcc.2]
    refine csSup_le (Set.insert_nonempty _ _) fun x hx ↦ ?_
    rcases hx with rfl | ⟨c, hc, hx⟩
    · rw [← Real.cos_pi]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (sphericalAngleDist_nonneg C u) le_rfl
        (sphericalAngleDist_le_pi C u)
    · rw [← hx]
      have hle : sphericalAngleDist C u ≤ Real.arccos ⟪(u : E), (c : E)⟫_ℝ := by
        rw [arccos_inner_unitSphere_eq_angle]
        exact sphericalAngleDist_le_of_mem hc
      have hcIcc := inner_unitSphere_mem_Icc u c
      calc ⟪(u : E), (c : E)⟫_ℝ
          = Real.cos (Real.arccos ⟪(u : E), (c : E)⟫_ℝ) :=
            (Real.cos_arccos hcIcc.1 hcIcc.2).symm
        _ ≤ Real.cos (sphericalAngleDist C u) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (sphericalAngleDist_nonneg C u)
              (Real.arccos_le_pi _) hle
  · refine le_csInf (Set.insert_nonempty _ _) fun y hy ↦ ?_
    rcases hy with rfl | ⟨c, hc, hy⟩
    · exact Real.arccos_le_pi _
    · rw [← hy]
      dsimp only
      rw [← arccos_inner_unitSphere_eq_angle]
      exact Real.arccos_le_arccos
        (le_csSup (bddAbove_insert_neg_one_inner C u)
          (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hc)))

/-- The cosine of `sphericalAngleDist C u` equals `sphericalMaxInner C u`. -/
@[simp]
theorem cos_sphericalAngleDist_eq_sphericalMaxInner (C : Set (Metric.sphere (0 : E) 1))
    (u : Metric.sphere (0 : E) 1) :
    Real.cos (sphericalAngleDist C u) = sphericalMaxInner C u := by
  rw [sphericalAngleDist_eq_arccos_sphericalMaxInner]
  exact Real.cos_arccos (sphericalMaxInner_mem_Icc C u).1 (sphericalMaxInner_mem_Icc C u).2

end SphericalMaxInner

/-! ### 3. Spherical Covering Radius and Cap Covering Equivalence -/

section SphericalCovRad

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The spherical covering radius of a subset `C` of `Metric.sphere (0 : E) 1`, defined as
`⨆ u : Metric.sphere (0 : E) 1, sphericalAngleDist C u`. -/
noncomputable def sphericalCovRad (C : Set (Metric.sphere (0 : E) 1)) : ℝ :=
  ⨆ u : Metric.sphere (0 : E) 1, sphericalAngleDist C u

/-- Definitional unfolding of `InnerProductGeometry.sphericalCovRad`. -/
theorem sphericalCovRad_def (C : Set (Metric.sphere (0 : E) 1)) :
    sphericalCovRad C = ⨆ u : Metric.sphere (0 : E) 1, sphericalAngleDist C u :=
  (rfl)

private lemma bddAbove_range_sphericalAngleDist (C : Set (Metric.sphere (0 : E) 1)) :
    BddAbove (Set.range (sphericalAngleDist C)) :=
  ⟨Real.pi, Set.forall_mem_range.2 (sphericalAngleDist_le_pi C)⟩

/-- In a nontrivial real inner product space, `sphericalCovRad C` is nonnegative. -/
theorem sphericalCovRad_nonneg [Nontrivial E] (C : Set (Metric.sphere (0 : E) 1)) :
    0 ≤ sphericalCovRad C := by
  obtain ⟨u⟩ := unitSphere_nonempty (E := E)
  exact (sphericalAngleDist_nonneg C u).trans (le_ciSup (bddAbove_range_sphericalAngleDist C) u)

/-- In a nontrivial real inner product space, `sphericalCovRad C` is at most `π`. -/
theorem sphericalCovRad_le_pi [Nontrivial E] (C : Set (Metric.sphere (0 : E) 1)) :
    sphericalCovRad C ≤ Real.pi := by
  have hne : Nonempty (Metric.sphere (0 : E) 1) := unitSphere_nonempty
  exact ciSup_le (sphericalAngleDist_le_pi C)

/-- Every unit vector `u` has angular distance at most `sphericalCovRad C` from `C`. -/
theorem sphericalAngleDist_le_sphericalCovRad
    (C : Set (Metric.sphere (0 : E) 1)) (u : Metric.sphere (0 : E) 1) :
    sphericalAngleDist C u ≤ sphericalCovRad C :=
  le_ciSup (bddAbove_range_sphericalAngleDist C) u

/-- In a nontrivial real inner product space, `sphericalCovRad C ≤ r` if and only if every
unit vector `u` satisfies `sphericalAngleDist C u ≤ r`. -/
theorem sphericalCovRad_le_iff [Nontrivial E] (C : Set (Metric.sphere (0 : E) 1)) {r : ℝ} :
    sphericalCovRad C ≤ r ↔ ∀ u : Metric.sphere (0 : E) 1, sphericalAngleDist C u ≤ r := by
  have hne : Nonempty (Metric.sphere (0 : E) 1) := unitSphere_nonempty
  exact ciSup_le_iff (bddAbove_range_sphericalAngleDist C)

/-- In a nontrivial real inner product space, the covering radius of the empty set is `π`. -/
@[simp, grind =]
theorem sphericalCovRad_empty [Nontrivial E] :
    sphericalCovRad (∅ : Set (Metric.sphere (0 : E) 1)) = Real.pi := by
  refine le_antisymm (sphericalCovRad_le_pi _) ?_
  obtain ⟨u⟩ := unitSphere_nonempty (E := E)
  have h := sphericalAngleDist_le_sphericalCovRad (∅ : Set (Metric.sphere (0 : E) 1)) u
  rwa [sphericalAngleDist_empty] at h

/-- `sphericalCovRad` is antitone in the subset `C`. -/
theorem sphericalCovRad_antitone :
    Antitone (sphericalCovRad (E := E)) := by
  intro C₁ C₂ hC
  by_cases hE : Nonempty (Metric.sphere (0 : E) 1)
  · exact ciSup_mono (bddAbove_range_sphericalAngleDist C₁) fun u ↦
      sphericalAngleDist_antitone u hC
  · simp [sphericalCovRad_def, not_nonempty_iff.1 hE]

/-- Linear isometric equivalences preserve `sphericalCovRad`. -/
@[simp]
theorem sphericalCovRad_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F)
    (C : Set (Metric.sphere (0 : E) 1)) :
    sphericalCovRad (e.unitSphereEquiv '' C) = sphericalCovRad C := by
  simp only [sphericalCovRad_def, iSup]
  rw [← e.unitSphereEquiv.surjective.range_comp _]
  simp only [Function.comp_def, sphericalAngleDist_linearIsometryEquiv]

/-- If the closed spherical caps of angular radius `θ ∈ [0, π]` centered at `C` cover the unit
sphere, then `sphericalCovRad C ≤ θ`. -/
theorem sphericalCovRad_le_of_subset_iUnion_closedSphericalCap [Nontrivial E]
    (C : Set (Metric.sphere (0 : E) 1)) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi)
    (hcov : (Set.univ : Set (Metric.sphere (0 : E) 1)) ⊆
      ⋃ c ∈ C, Metric.closedSphericalCap (c : E) (Real.cos θ)) :
    sphericalCovRad C ≤ θ := by
  rw [sphericalCovRad_le_iff]
  intro u
  have hu := hcov (Set.mem_univ u)
  simp only [Set.mem_iUnion, exists_prop] at hu
  obtain ⟨c, hc, huc⟩ := hu
  rw [Metric.mem_closedSphericalCap,
    inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere c)] at huc
  have hang : InnerProductGeometry.angle (u : E) (c : E) ≤ θ :=
    (Real.strictAntiOn_cos.le_iff_ge hθ ⟨angle_nonneg _ _, angle_le_pi _ _⟩).1 huc
  exact (sphericalAngleDist_le_of_mem hc).trans hang

/-- For a nonempty finite code `C` and `θ ∈ [0, π]`, `sphericalCovRad (C : Set _) ≤ θ` if and
only if the closed spherical caps `Metric.closedSphericalCap (c : E) (Real.cos θ)` for `c ∈ C`
cover the unit sphere. -/
theorem sphericalCovRad_le_iff_closedSphericalCap
    (C : Finset (Metric.sphere (0 : E) 1)) (hC : C.Nonempty)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) :
    sphericalCovRad (C : Set (Metric.sphere (0 : E) 1)) ≤ θ ↔
      (Set.univ : Set (Metric.sphere (0 : E) 1)) ⊆
        ⋃ c ∈ C, Metric.closedSphericalCap (c : E) (Real.cos θ) := by
  have hnt : Nontrivial E := by
    obtain ⟨c₀, _⟩ := hC
    refine ⟨⟨(c₀ : E), 0, fun h ↦ ?_⟩⟩
    have hn := norm_eq_of_mem_sphere c₀
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨fun h u _ ↦ ?_, fun hcov ↦ ?_⟩
  · have hu : sphericalAngleDist (C : Set (Metric.sphere (0 : E) 1)) u ≤ θ :=
      (sphericalAngleDist_le_sphericalCovRad (C : Set _) u).trans h
    obtain ⟨c, hc, huc⟩ := (sphericalAngleDist_le_iff_of_finset C hC u).1 hu
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨c, hc, ?_⟩
    rw [Metric.mem_closedSphericalCap,
      inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere c)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) hθ.2 huc
  · refine sphericalCovRad_le_of_subset_iUnion_closedSphericalCap
      (C : Set (Metric.sphere (0 : E) 1)) hθ fun u hu ↦ ?_
    have hu' := hcov hu
    simp only [Set.mem_iUnion, exists_prop] at hu' ⊢
    obtain ⟨c, hc, huc⟩ := hu'
    exact ⟨c, Finset.mem_coe.2 hc, huc⟩

end SphericalCovRad

/-! ### 4. Cosine of the Spherical Covering Radius -/

section SphericalCosCovRad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The cosine of the spherical covering radius of `C ⊆ Metric.sphere (0 : E) 1`, defined as
`⨅ u : Metric.sphere (0 : E) 1, sphericalMaxInner C u`. -/
noncomputable def sphericalCosCovRad (C : Set (Metric.sphere (0 : E) 1)) : ℝ :=
  ⨅ u : Metric.sphere (0 : E) 1, sphericalMaxInner C u

/-- Definitional unfolding of `InnerProductGeometry.sphericalCosCovRad`. -/
theorem sphericalCosCovRad_def (C : Set (Metric.sphere (0 : E) 1)) :
    sphericalCosCovRad C = ⨅ u : Metric.sphere (0 : E) 1, sphericalMaxInner C u :=
  (rfl)

private lemma bddBelow_range_sphericalMaxInner (C : Set (Metric.sphere (0 : E) 1)) :
    BddBelow (Set.range (sphericalMaxInner C)) :=
  ⟨-1, Set.forall_mem_range.2 fun u ↦ (sphericalMaxInner_mem_Icc C u).1⟩

/-- In a nontrivial real inner product space, `sphericalCosCovRad C` lies in `[-1, 1]`. -/
theorem sphericalCosCovRad_mem_Icc [Nontrivial E] (C : Set (Metric.sphere (0 : E) 1)) :
    sphericalCosCovRad C ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨u₀⟩ := unitSphere_nonempty (E := E)
  have hne : Nonempty (Metric.sphere (0 : E) 1) := ⟨u₀⟩
  refine ⟨le_ciInf fun u ↦ (sphericalMaxInner_mem_Icc C u).1, ?_⟩
  exact (ciInf_le (bddBelow_range_sphericalMaxInner C) u₀).trans
    (sphericalMaxInner_mem_Icc C u₀).2

/-- In a nontrivial real inner product space, `sphericalCovRad C` equals
`Real.arccos (sphericalCosCovRad C)`. -/
theorem sphericalCovRad_eq_arccos_sphericalCosCovRad [Nontrivial E]
    (C : Set (Metric.sphere (0 : E) 1)) :
    sphericalCovRad C = Real.arccos (sphericalCosCovRad C) := by
  have hne : Nonempty (Metric.sphere (0 : E) 1) := unitSphere_nonempty
  have hcIcc : sphericalCosCovRad C ∈ Set.Icc (-1 : ℝ) 1 := sphericalCosCovRad_mem_Icc C
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun u ↦ ?_
    rw [sphericalAngleDist_eq_arccos_sphericalMaxInner]
    exact Real.arccos_le_arccos (ciInf_le (bddBelow_range_sphericalMaxInner C) u)
  · have hrIcc : sphericalCovRad C ∈ Set.Icc 0 Real.pi :=
      ⟨sphericalCovRad_nonneg C, sphericalCovRad_le_pi C⟩
    have haIcc : Real.arccos (sphericalCosCovRad C) ∈ Set.Icc 0 Real.pi :=
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    rw [← Real.strictAntiOn_cos.le_iff_ge hrIcc haIcc, Real.cos_arccos hcIcc.1 hcIcc.2]
    refine le_ciInf fun u ↦ ?_
    have hle : sphericalAngleDist C u ≤ sphericalCovRad C :=
      sphericalAngleDist_le_sphericalCovRad C u
    rw [← cos_sphericalAngleDist_eq_sphericalMaxInner C u]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (sphericalAngleDist_nonneg C u)
      (sphericalCovRad_le_pi C) hle

/-- In a nontrivial real inner product space, the cosine of `sphericalCovRad C` equals
`sphericalCosCovRad C`. -/
@[simp]
theorem cos_sphericalCovRad_eq_sphericalCosCovRad [Nontrivial E]
    (C : Set (Metric.sphere (0 : E) 1)) :
    Real.cos (sphericalCovRad C) = sphericalCosCovRad C := by
  rw [sphericalCovRad_eq_arccos_sphericalCosCovRad]
  exact Real.cos_arccos (sphericalCosCovRad_mem_Icc C).1 (sphericalCosCovRad_mem_Icc C).2

end SphericalCosCovRad

/-! ### 5. Sphere Cardinality and Optimal Spherical Covering Radius -/

section OptimalSphericalCovRad

/-- For `2 ≤ n`, the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` is infinite. -/
theorem infinite_sphere_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single i₀ 1, by simp⟩
  let e₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨EuclideanSpace.single i₁ 1, by simp⟩
  have he01 : ⟪(e₀ : EuclideanSpace ℝ (Fin n)), (e₁ : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right, hi01]
  let f : Set.Ioo (0 : ℝ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun θ ↦ TauCeti.greatCircle e₀ e₁ he01 θ.val
  have hf : Function.Injective f := by
    intro θ₁ θ₂ hθ
    have hcoord := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (x : EuclideanSpace ℝ (Fin n)) i₀) hθ
    have hcos : Real.cos θ₁.val = Real.cos θ₂.val := by
      simpa [f, e₀, e₁, hi01.symm] using hcoord
    have hIcc₁ : θ₁.val ∈ Set.Icc 0 Real.pi :=
      ⟨θ₁.property.1.le, θ₁.property.2.le.trans (by linarith [Real.two_le_pi])⟩
    have hIcc₂ : θ₂.val ∈ Set.Icc 0 Real.pi :=
      ⟨θ₂.property.1.le, θ₂.property.2.le.trans (by linarith [Real.two_le_pi])⟩
    exact Subtype.ext (Real.strictAntiOn_cos.injOn hIcc₁ hIcc₂ hcos)
  have hIoo : Infinite (Set.Ioo (0 : ℝ) 1) := Set.Ioo.infinite (by norm_num)
  exact Infinite.of_injective f hf

/-- The optimal spherical covering radius `ρ(n, m)` of `m`-point spherical codes in
`EuclideanSpace ℝ (Fin n)`, defined as the infimum of `sphericalCovRad (C : Set _)` over all
`m`-element finite subsets `C` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
noncomputable def optSphericalCovRad (n m : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
    C.card = m ∧ sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) = r}

/-- Definitional unfolding of `InnerProductGeometry.optSphericalCovRad`. -/
theorem optSphericalCovRad_def (n m : ℕ) :
    optSphericalCovRad n m =
      sInf {r : ℝ | ∃ C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
        C.card = m ∧
          sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) = r} :=
  (rfl)

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
  simp at h0

private lemma bddBelow_optSphericalCovRadSet (n m : ℕ) :
    BddBelow {r : ℝ | ∃ C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      C.card = m ∧
        sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨C, _, rfl⟩
  rcases n with _ | n
  · have hemp : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
      ⟨fun x ↦ by
        have hn := mem_sphere_zero_iff_norm.1 x.property
        rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hn
        exact zero_ne_one hn⟩
    simp [sphericalCovRad_def]
  · have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
      nontrivial_euclideanSpace_of_one_le (Nat.succ_pos n)
    exact sphericalCovRad_nonneg (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- For `1 ≤ n`, `optSphericalCovRad n m` is nonnegative. -/
theorem optSphericalCovRad_nonneg {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    0 ≤ optSphericalCovRad n m := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  rw [optSphericalCovRad_def]
  exact Real.sInf_nonneg fun r ⟨C, _, hr⟩ ↦
    hr ▸ sphericalCovRad_nonneg (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- For `2 ≤ n`, `optSphericalCovRad n m` is at most `π`. -/
theorem optSphericalCovRad_le_pi {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    optSphericalCovRad n m ≤ Real.pi := by
  have : Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    infinite_sphere_of_two_le hn
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    nontrivial_euclideanSpace_of_one_le (by omega)
  obtain ⟨C, hC⟩ := Infinite.exists_subset_card_eq
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) m
  rw [optSphericalCovRad_def]
  exact (csInf_le (bddBelow_optSphericalCovRadSet n m) ⟨C, hC, rfl⟩).trans
    (sphericalCovRad_le_pi (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)))

/-- Any `m`-point finite code `C` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` gives an
upper bound `optSphericalCovRad n m ≤ sphericalCovRad (C : Set _)`. -/
theorem optSphericalCovRad_le_of_card_eq {n m : ℕ}
    {C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} (hC : C.card = m) :
    optSphericalCovRad n m ≤
      sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  csInf_le (bddBelow_optSphericalCovRadSet n m) ⟨C, hC, rfl⟩

/-- For `2 ≤ n`, if every `m`-point finite code `C` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` has covering radius at least `r`, then
`r ≤ optSphericalCovRad n m`. -/
theorem le_optSphericalCovRad {n m : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr : ∀ C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1),
      C.card = m →
        r ≤ sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    r ≤ optSphericalCovRad n m := by
  have : Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    infinite_sphere_of_two_le hn
  obtain ⟨C₀, hC₀⟩ := Infinite.exists_subset_card_eq
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) m
  rw [optSphericalCovRad_def]
  refine le_csInf
    ⟨sphericalCovRad (C₀ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)),
      ⟨C₀, hC₀, rfl⟩⟩ ?_
  rintro x ⟨C, hC, rfl⟩
  exact hr C hC

/-- For `2 ≤ n`, `optSphericalCovRad n` is antitone in the code size `m`. -/
theorem optSphericalCovRad_antitone {n : ℕ} (hn : 2 ≤ n) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    optSphericalCovRad n m₂ ≤ optSphericalCovRad n m₁ := by
  have : Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    infinite_sphere_of_two_le hn
  refine le_optSphericalCovRad hn fun C₁ hC₁ ↦ ?_
  obtain ⟨C₂, hC₁₂, hC₂⟩ := Infinite.exists_superset_card_eq C₁ m₂ (hC₁.trans_le hm)
  exact (optSphericalCovRad_le_of_card_eq hC₂).trans
    (sphericalCovRad_antitone (Finset.coe_subset.2 hC₁₂))

end OptimalSphericalCovRad

/-! ### 6. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- The antipodal two-point spherical code `{(1, 0), (-1, 0)}` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
noncomputable def antipodalCodeFinTwo :
    Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {⟨EuclideanSpace.single 0 1, by simp⟩, -⟨EuclideanSpace.single 0 1, by simp⟩}

/-- Definitional unfolding of `InnerProductGeometry.antipodalCodeFinTwo`. -/
theorem antipodalCodeFinTwo_def :
    antipodalCodeFinTwo =
      {⟨EuclideanSpace.single 0 1, by simp⟩, -⟨EuclideanSpace.single 0 1, by simp⟩} :=
  (rfl)

/-- The antipodal spherical code `antipodalCodeFinTwo` has cardinality `2`. -/
theorem antipodalCodeFinTwo_card : antipodalCodeFinTwo.card = 2 := by
  refine Finset.card_pair fun h ↦ ?_
  have h0 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
    (x : EuclideanSpace ℝ (Fin 2)) 0) h
  norm_num at h0

/-- On `EuclideanSpace ℝ (Fin 2)`, the empty spherical code has covering radius `π`. -/
theorem sphericalCovRad_empty_euclideanFinTwo :
    sphericalCovRad (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) = Real.pi :=
  sphericalCovRad_empty

/-- On `EuclideanSpace ℝ (Fin 2)`, the antipodal pair `{(1, 0), (-1, 0)}` has covering radius
`π / 2`. -/
theorem sphericalCovRad_antipodalCodeFinTwo :
    sphericalCovRad (antipodalCodeFinTwo : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi / 2 := by
  let east : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let north : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single 1 1, by simp⟩
  refine le_antisymm ?_ ?_
  · refine sphericalCovRad_le_of_subset_iUnion_closedSphericalCap _
      ⟨by positivity, by linarith [Real.pi_pos]⟩ fun u _ ↦ ?_
    simp only [Set.mem_iUnion, exists_prop]
    rcases le_total 0 ((u : EuclideanSpace ℝ (Fin 2)) 0) with hu | hu
    · refine ⟨east, Finset.mem_coe.2 (by simp [antipodalCodeFinTwo, east]), ?_⟩
      rw [Metric.mem_closedSphericalCap, Real.cos_pi_div_two]
      simpa [east, EuclideanSpace.inner_single_right] using hu
    · refine ⟨-east, Finset.mem_coe.2 (by simp [antipodalCodeFinTwo, east]), ?_⟩
      rw [Metric.mem_closedSphericalCap, Real.cos_pi_div_two, coe_neg_sphere, inner_neg_right]
      have h0 : ⟪(u : EuclideanSpace ℝ (Fin 2)), (east : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
          (u : EuclideanSpace ℝ (Fin 2)) 0 := by
        simp [east, EuclideanSpace.inner_single_right]
      linarith
  · refine le_trans ?_ (sphericalAngleDist_le_sphericalCovRad _ north)
    have hne : InnerProductGeometry.angle
        (north : EuclideanSpace ℝ (Fin 2)) (east : EuclideanSpace ℝ (Fin 2)) =
        Real.pi / 2 := by
      rw [← inner_eq_zero_iff_angle_eq_pi_div_two]
      norm_num [north, east, EuclideanSpace.inner_single_right]
    have hnne : InnerProductGeometry.angle
        (north : EuclideanSpace ℝ (Fin 2)) ((-east : _) : EuclideanSpace ℝ (Fin 2)) =
        Real.pi / 2 := by
      rw [← inner_eq_zero_iff_angle_eq_pi_div_two, coe_neg_sphere, inner_neg_right]
      norm_num [north, east, EuclideanSpace.inner_single_right]
    have hnonempty : antipodalCodeFinTwo.Nonempty :=
      ⟨east, by simp [antipodalCodeFinTwo, east]⟩
    rw [sphericalAngleDist_eq_finset_inf' antipodalCodeFinTwo hnonempty north]
    refine Finset.le_inf' hnonempty _ fun c hc ↦ ?_
    simp only [antipodalCodeFinTwo, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hne.ge
    · exact hnne.ge

/-- In `EuclideanSpace ℝ (Fin 2)`, the optimal covering radius of `2`-point spherical codes is at
most `π / 2`. -/
theorem optSphericalCovRad_two_two_le :
    optSphericalCovRad 2 2 ≤ Real.pi / 2 :=
  (optSphericalCovRad_le_of_card_eq antipodalCodeFinTwo_card).trans
    sphericalCovRad_antipodalCodeFinTwo.le

/-- In `EuclideanSpace ℝ (Fin 2)`, every `1`-point spherical code has covering radius `π`, so
`optSphericalCovRad 2 1 = π`. -/
theorem optSphericalCovRad_two_one_eq :
    optSphericalCovRad 2 1 = Real.pi := by
  refine le_antisymm (optSphericalCovRad_le_pi (by norm_num) 1) ?_
  refine le_optSphericalCovRad (by norm_num) fun C hC ↦ ?_
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hC
  rw [Finset.coe_singleton]
  refine le_trans ?_
    (sphericalAngleDist_le_sphericalCovRad
      ({c} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (-c))
  have hang : InnerProductGeometry.angle
      ((-c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : EuclideanSpace ℝ (Fin 2))
      (c : EuclideanSpace ℝ (Fin 2)) = Real.pi := by
    refine Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _, angle_le_pi _ _⟩
      ⟨Real.pi_pos.le, le_rfl⟩ ?_
    rw [← inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere (-c)) (norm_eq_of_mem_sphere c),
      Real.cos_pi, coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere c, one_pow]
  rw [sphericalAngleDist_eq_sInf_of_nonempty (Set.singleton_nonempty c),
    Set.image_singleton, csInf_singleton, hang]

end ConcreteWitnesses

end InnerProductGeometry

end

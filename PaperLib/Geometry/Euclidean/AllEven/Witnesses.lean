module

public import PaperLib.Geometry.Euclidean.AllEven.Obstructions
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Concrete Planar Benchmark Witnesses for All-Even and Height-Rigid Sets

Concrete finite planar point sets in $\mathbb{R}^2$ illustrating the interplay between
directional projection parity and height-rigidity:

* `EuclideanGeometry.unitSquare`: the planar unit square $\{(0, 0), (1, 0), (0, 1), (1, 1)\}$,
  together with `EuclideanGeometry.not_isAllEven_unitSquare` (the diagonal direction $(1, 1)$
  meets $3$ lines) and `EuclideanGeometry.isHeightRigid_unitSquare` (parallel opposite sides
  enforce the parallelogram height identity).
* `EuclideanGeometry.nonRigidQuad`: the general-position quadrilateral
  $\{(0, 0), (1, 0), (0, 1), (2, 3)\}$ with pairwise non-parallel secants, together with
  `EuclideanGeometry.not_isHeightRigid_nonRigidQuad`.
* `EuclideanGeometry.isHeightRigid_of_noncollinear_triple`: every non-collinear triple in
  $\mathbb{R}^2$ is height-rigid.
* `EuclideanGeometry.unitTriangle`: the unit triangle $\{(0, 0), (1, 0), (0, 1)\}$, together
  with `EuclideanGeometry.isHeightRigid_unitTriangle`.

## References

* Daniel Kalmanovich, Gabriel Nivasch, *All-even sets in $\mathbb{R}^2$ and $\mathbb{R}^3$*,
  arXiv:2610.38864 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace EuclideanGeometry

section Witnesses

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
private theorem pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl

@[simp]
private theorem pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

/-- The planar unit square $\{(0, 0), (1, 0), (0, 1), (1, 1)\} \subset \mathbb{R}^2$. -/
noncomputable def unitSquare : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact
    { (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1] }

private theorem unitSquare_eq_pt2 :
    unitSquare = by classical exact {pt2 0 0, pt2 1 0, pt2 0 1, pt2 1 1} :=
  rfl

/-- The planar unit square is not all-even (its diagonal direction $(1, 1)$ meets $3$ lines). -/
theorem not_isAllEven_unitSquare : ¬ IsAllEven unitSquare := by
  classical
  intro hAE
  let u := pt2 1 1
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (· 0) h
    simp [u] at h0
  have heven := (isAllEven_iff.mp hAE).2 (Projectivization.mk ℝ u hu)
  rw [planeProjectionCount_mk, unitSquare_eq_pt2] at heven
  have hinner : ∀ x y : ℝ, ⟪pt2 x y, u⟫ = x + y := by
    intro x y
    simp only [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, pt2_zero, pt2_one]
    ring
  have himg : ((fun p ↦ ⟪p, u⟫) ''
      (({pt2 0 0, pt2 1 0, pt2 0 1, pt2 1 1} : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2)))) = {0, 1, 2} := by
    ext r
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl | rfl | rfl, rfl⟩
      · left; rw [hinner]; norm_num
      · right; left; rw [hinner]; norm_num
      · right; left; rw [hinner]; norm_num
      · right; right; rw [hinner]; norm_num
    · rintro (rfl | rfl | rfl)
      · exact ⟨pt2 0 0, Or.inl rfl, by rw [hinner]; norm_num⟩
      · exact ⟨pt2 1 0, Or.inr (Or.inl rfl), by rw [hinner]; norm_num⟩
      · exact ⟨pt2 1 1, Or.inr (Or.inr (Or.inr rfl)), by rw [hinner]; norm_num⟩
  have hcard : ({0, 1, 2} : Set ℝ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by norm_num), Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_singleton]
  rw [himg, hcard] at heven
  exact absurd heven (by decide)

/-- The planar unit square is height-rigid (parallel opposite sides force the parallelogram
height identity $z(1, 1) = z(1, 0) + z(0, 1) - z(0, 0)$). -/
theorem isHeightRigid_unitSquare : IsHeightRigid unitSquare := by
  classical
  rw [isHeightRigid_iff_exists_coords]
  intro z hz
  have hp₀₀ : pt2 0 0 ∈ unitSquare := by simp [unitSquare_eq_pt2]
  have hp₁₀ : pt2 1 0 ∈ unitSquare := by simp [unitSquare_eq_pt2]
  have hp₀₁ : pt2 0 1 ∈ unitSquare := by simp [unitSquare_eq_pt2]
  have hp₁₁ : pt2 1 1 ∈ unitSquare := by simp [unitSquare_eq_pt2]
  let γ := z ⟨pt2 0 0, hp₀₀⟩
  let α := z ⟨pt2 1 0, hp₁₀⟩ - γ
  let β := z ⟨pt2 0 1, hp₀₁⟩ - γ
  have hvec : pt2 1 0 - pt2 0 0 = (1 : ℝ) • (pt2 1 1 - pt2 0 1) := by
    ext i
    fin_cases i <;> simp
  have hpar := (isAdmissibleHeight_iff.mp hz) ⟨pt2 0 0, hp₀₀⟩ ⟨pt2 1 0, hp₁₀⟩
    ⟨pt2 0 1, hp₀₁⟩ ⟨pt2 1 1, hp₁₁⟩ 1 one_ne_zero hvec
  refine ⟨α, β, γ, fun ⟨a, ha⟩ ↦ ?_⟩
  rw [unitSquare_eq_pt2] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · change z ⟨pt2 0 0, hp₀₀⟩ = α * 0 + β * 0 + γ
    ring
  · change z ⟨pt2 1 0, hp₁₀⟩ = α * 1 + β * 0 + γ
    ring
  · change z ⟨pt2 0 1, hp₀₁⟩ = α * 0 + β * 1 + γ
    ring
  · change z ⟨pt2 1 1, hp₁₁⟩ = α * 1 + β * 1 + γ
    linarith

/-- A four-point planar quadrilateral $\{(0, 0), (1, 0), (0, 1), (2, 3)\}$ with pairwise
non-parallel secants. -/
noncomputable def nonRigidQuad : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact
    { (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, 3] }

private theorem nonRigidQuad_eq_pt2 :
    nonRigidQuad = by classical exact {pt2 0 0, pt2 1 0, pt2 0 1, pt2 2 3} :=
  rfl

private noncomputable def slopeTag (x y : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  if x 0 = y 0 then (0, 1) else (1, (y 1 - x 1) / (y 0 - x 0))

private theorem slopeTag_eq_of_smul {p q r s : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (hc : c ≠ 0)
    (h : q - p = c • (s - r)) : slopeTag p q = slopeTag r s := by
  have h0 : q 0 - p 0 = c * (s 0 - r 0) := congrArg (· 0) h
  have h1 : q 1 - p 1 = c * (s 1 - r 1) := congrArg (· 1) h
  by_cases hpq : p 0 = q 0
  · have hsub : q 0 - p 0 = 0 := sub_eq_zero.mpr hpq.symm
    have hrs : r 0 = s 0 := by
      rw [hsub, eq_comm, mul_eq_zero] at h0
      exact (sub_eq_zero.mp (h0.resolve_left hc)).symm
    simp [slopeTag, hpq, hrs]
  · have hrs : r 0 ≠ s 0 := by
      intro heq
      apply hpq
      have hsub : s 0 - r 0 = 0 := sub_eq_zero.mpr heq.symm
      rw [hsub, mul_zero] at h0
      exact (sub_eq_zero.mp h0).symm
    dsimp only [slopeTag]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpq),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hrs)]
    simp only [Prod.mk.injEq, true_and]
    rw [h1, h0, mul_div_mul_left _ _ hc]

private theorem nonRigidQuad_slopeTag_unique {p q r s : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ nonRigidQuad) (hq : q ∈ nonRigidQuad) (hr : r ∈ nonRigidQuad) (hs : s ∈ nonRigidQuad)
    (hpq : p ≠ q) (hrs : r ≠ s) (htag : slopeTag p q = slopeTag r s) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  rw [nonRigidQuad_eq_pt2] at hp hq hr hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr hs
  rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | exact absurd rfl hrs
    | (left; exact ⟨rfl, rfl⟩)
    | (right; exact ⟨rfl, rfl⟩)
    | (exfalso
       simp only [slopeTag, pt2_zero, pt2_one] at htag
       norm_num at htag)

/-- The four-point general-position quadrilateral `nonRigidQuad` is not height-rigid. -/
theorem not_isHeightRigid_nonRigidQuad : ¬ IsHeightRigid nonRigidQuad := by
  classical
  rw [isHeightRigid_iff_exists_coords]
  push Not
  let z : nonRigidQuad → ℝ := fun a ↦ if (a : EuclideanSpace ℝ (Fin 2)) 1 = 3 then 1 else 0
  refine ⟨z, ?_, fun α β γ ↦ ?_⟩
  · rw [isAdmissibleHeight_iff_mem]
    intro p hp q hq r hr s hs hpq hrs c hc hvec
    have htag := slopeTag_eq_of_smul hc hvec
    rcases nonRigidQuad_slopeTag_unique hp hq hr hs hpq hrs htag with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc1 : c = 1 := by
        have h0 : (q - p) 0 = (c • (q - p)) 0 := congrArg (· 0) hvec
        have h1 : (q - p) 1 = (c • (q - p)) 1 := congrArg (· 1) hvec
        by_cases h00 : (q - p) 0 = 0
        · have h11 : (q - p) 1 ≠ 0 := fun h ↦
            hpq (by ext i; fin_cases i <;> exact (sub_eq_zero.mp (by assumption)).symm)
          simp only [PiLp.smul_apply, smul_eq_mul] at h1
          exact mul_left_cancel₀ h11 (by linarith)
        · simp only [PiLp.smul_apply, smul_eq_mul] at h0
          exact mul_left_cancel₀ h00 (by linarith)
      rw [hc1, one_mul]
    · have hc1 : c = -1 := by
        by_cases h00 : (q - p) 0 = 0
        · have h11 : (q - p) 1 ≠ 0 := fun h ↦
            hpq (by ext i; fin_cases i <;> exact (sub_eq_zero.mp (by assumption)).symm)
          have h1' : (q - p) 1 = (-c) * (q - p) 1 := by
            have h := congrArg (· 1) hvec
            simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h ⊢
            linarith
          have hnc : -c = 1 := mul_right_cancel₀ h11 (by rw [← h1', one_mul])
          linarith
        · have h0' : (q - p) 0 = (-c) * (q - p) 0 := by
            have h := congrArg (· 0) hvec
            simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h ⊢
            linarith
          have hnc : -c = 1 := mul_right_cancel₀ h00 (by rw [← h0', one_mul])
          linarith
      rw [hc1]
      ring
  · by_contra hcoords
    push Not at hcoords
    have hq₀ : pt2 0 0 ∈ nonRigidQuad := by simp [nonRigidQuad_eq_pt2]
    have hq₁ : pt2 1 0 ∈ nonRigidQuad := by simp [nonRigidQuad_eq_pt2]
    have hq₂ : pt2 0 1 ∈ nonRigidQuad := by simp [nonRigidQuad_eq_pt2]
    have hq₃ : pt2 2 3 ∈ nonRigidQuad := by simp [nonRigidQuad_eq_pt2]
    have h0 := hcoords ⟨pt2 0 0, hq₀⟩
    have h1 := hcoords ⟨pt2 1 0, hq₁⟩
    have h2 := hcoords ⟨pt2 0 1, hq₂⟩
    have h3 := hcoords ⟨pt2 2 3, hq₃⟩
    simp only [z, pt2_zero, pt2_one] at h0 h1 h2 h3
    norm_num at h0 h1 h2 h3
    linarith

/-- Every non-collinear triple $\{a, b, c\} \subset \mathbb{R}^2$ is height-rigid. -/
theorem isHeightRigid_of_noncollinear_triple {a b c : EuclideanSpace ℝ (Fin 2)}
    (hcol : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    IsHeightRigid (by classical exact ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  rw [isHeightRigid_iff]
  intro z _
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  have htop : affineSpan ℝ (Set.range ![a, b, c]) = ⊤ :=
    (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hind).mpr (by simp)
  let B : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨![a, b, c], hind, htop⟩
  have ha : a ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) := by simp
  have hb : b ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) := by simp
  have hc : c ∈ ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) := by simp
  let w : Fin 3 → ℝ := ![z ⟨a, ha⟩, z ⟨b, hb⟩, z ⟨c, hc⟩]
  refine ⟨(Fintype.linearCombination ℝ w).toAffineMap.comp B.coords, fun ⟨x, hx⟩ ↦ ?_⟩
  simp only [AffineMap.coe_comp, LinearMap.coe_toAffineMap, Function.comp_apply,
    Fintype.linearCombination_apply]
  have heval : ∀ i : Fin 3, (∑ j : Fin 3, B.coords (B i) j • w j) = w i := by
    intro i
    simp only [AffineBasis.coords_apply, AffineBasis.coord_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · change z ⟨B 0, ha⟩ = ∑ j : Fin 3, B.coords (B 0) j • w j
    rw [heval 0]
    rfl
  · change z ⟨B 1, hb⟩ = ∑ j : Fin 3, B.coords (B 1) j • w j
    rw [heval 1]
    rfl
  · change z ⟨B 2, hc⟩ = ∑ j : Fin 3, B.coords (B 2) j • w j
    rw [heval 2]
    rfl

/-- The standard non-collinear right triangle $\{(0, 0), (1, 0), (0, 1)\} \subset \mathbb{R}^2$. -/
noncomputable def unitTriangle : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact
    { (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] }

private theorem unitTriangle_eq_pt2 :
    unitTriangle = by classical exact {pt2 0 0, pt2 1 0, pt2 0 1} :=
  rfl

/-- The planar unit triangle is height-rigid. -/
theorem isHeightRigid_unitTriangle : IsHeightRigid unitTriangle := by
  classical
  rw [isHeightRigid_iff_exists_coords]
  intro z _
  have hp₀₀ : pt2 0 0 ∈ unitTriangle := by simp [unitTriangle_eq_pt2]
  have hp₁₀ : pt2 1 0 ∈ unitTriangle := by simp [unitTriangle_eq_pt2]
  have hp₀₁ : pt2 0 1 ∈ unitTriangle := by simp [unitTriangle_eq_pt2]
  let γ := z ⟨pt2 0 0, hp₀₀⟩
  let α := z ⟨pt2 1 0, hp₁₀⟩ - γ
  let β := z ⟨pt2 0 1, hp₀₁⟩ - γ
  refine ⟨α, β, γ, fun ⟨a, ha⟩ ↦ ?_⟩
  rw [unitTriangle_eq_pt2] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · change z ⟨pt2 0 0, hp₀₀⟩ = α * 0 + β * 0 + γ
    ring
  · change z ⟨pt2 1 0, hp₁₀⟩ = α * 1 + β * 0 + γ
    ring
  · change z ⟨pt2 0 1, hp₀₁⟩ = α * 0 + β * 1 + γ
    ring

end Witnesses

end EuclideanGeometry

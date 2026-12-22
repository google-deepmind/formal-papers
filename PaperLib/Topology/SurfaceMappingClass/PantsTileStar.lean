module

public import PaperLib.Topology.SurfaceMappingClass.PantsTileSpace

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet

/-!
# Local Star Topology and Hausdorffness of `PantsDecomposition.GluedSpace`

Given a hyperbolic pants decomposition `P : PantsDecomposition Γ ι`, this module analyzes the
exact local tile star around every point of the abstract glued hexagon space `P.GluedSpace`:

* `TauCeti.UpperHalfPlane.PantsDecomposition.starTiles`: the set of tile indices `(γ, p, b)`
  meeting a given tile point `t : P.Tile` in `P.GluedSpace`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.starTiles_interior`: exact 1-tile star for interior
  points, with saturated open star radius.
* `TauCeti.UpperHalfPlane.PantsDecomposition.starTiles_seam_only`: exact 2-tile star for
  seam-only points, with saturated open star radius.
* `TauCeti.UpperHalfPlane.PantsDecomposition.starTiles_cuff`: exact finite (2- to 4-tile) star for
  cuff points, with saturated open star radius.
* `TauCeti.UpperHalfPlane.PantsDecomposition.exists_isOpen_starBall`: saturated open star
  neighborhoods around every point of `P.GluedSpace`.
* `TauCeti.UpperHalfPlane.PantsDecomposition.t2Space_gluedSpace`: `P.GluedSpace` is Hausdorff.
-/

open scoped MatrixGroups UpperHalfPlane Topology Pointwise
open Matrix.SpecialLinearGroup Metric Set Filter

namespace TauCeti.UpperHalfPlane

public section

namespace PantsDecomposition

noncomputable section

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]
variable (P : PantsDecomposition Γ ι)

/-! ### 1. Tile index, star set, and cuff intervals -/

/-- The discrete index `(γ, p, b)` of a tile point `t : P.Tile`. -/
def tileIdx (t : P.Tile) : Γ × ι × Bool :=
  (t.1, t.2.1, t.2.2.1)

/-- Unfolding lemma for `PantsDecomposition.tileIdx`. -/
@[simp]
theorem tileIdx_mk (γ : Γ) (p : ι) (b : Bool) (x : (P.hex p).carrier) :
    P.tileIdx ⟨γ, p, b, x⟩ = (γ, p, b) := by rfl

/-- `sourceMap` is injective on each single tile `(γ, p, b)`. -/
theorem sourceMap_injective_on_tile (γ : Γ) (p : ι) (b : Bool) :
    Function.Injective (fun x : (P.hex p).carrier ↦ P.sourceMap ⟨γ, p, b, x⟩) := by
  intro x₁ x₂ h
  dsimp only at h
  cases b
  · rw [P.sourceMap_false, P.sourceMap_false] at h
    exact Subtype.ext (MulAction.injective (γ : PSL(2, ℝ)) h)
  · rw [P.sourceMap_true, P.sourceMap_true] at h
    exact Subtype.ext ((geodesicReflection (P.seam p)).injective
      (MulAction.injective (γ : PSL(2, ℝ)) h))

/-- Continuity of `P.sourceMap` restricted to a single tile `(γ, p, b)`. -/
theorem continuous_sourceMap_tile (γ : Γ) (p : ι) (b : Bool) :
    Continuous (fun x : (P.hex p).carrier ↦ P.sourceMap ⟨γ, p, b, x⟩) := by
  have h1 : (fun x : (P.hex p).carrier ↦ P.sourceMap ⟨γ, p, b, x⟩) =
      fun x ↦ P.sourceProj (P.mkGlued ⟨γ, p, b, x⟩) := by
    funext x; exact (P.sourceProj_mk _).symm
  rw [h1]
  exact P.continuous_sourceProj.comp (P.continuous_mkGlued.comp
    (continuous_sigmaMk.comp (continuous_sigmaMk.comp (continuous_sigmaMk.comp continuous_id))))

/-- `sourceMap` on tile `(γ, p, b)` is an isometry `(P.hex p).carrier → ℍ`. -/
theorem dist_sourceMap_same_tile (γ : Γ) (p : ι) (b : Bool) (x₁ x₂ : (P.hex p).carrier) :
    dist (P.sourceMap ⟨γ, p, b, x₁⟩) (P.sourceMap ⟨γ, p, b, x₂⟩) = dist (x₁ : ℍ) (x₂ : ℍ) := by
  cases b
  · rw [P.sourceMap_false, P.sourceMap_false, dist_smul]
  · rw [P.sourceMap_true, P.sourceMap_true, dist_smul, (geodesicReflection (P.seam p)).dist_eq]

/-- The set of tile indices `(γ', p', b')` whose tile meets `t` in `P.GluedSpace`. -/
def starTiles (t : P.Tile) : Set (Γ × ι × Bool) :=
  {idx | ∃ x' : (P.hex idx.2.1).carrier, P.mkGlued ⟨idx.1, idx.2.1, idx.2.2, x'⟩ = P.mkGlued t}

/-- Unfolding lemma for `PantsDecomposition.starTiles`. -/
theorem mem_starTiles_iff (t : P.Tile) (idx : Γ × ι × Bool) :
    idx ∈ P.starTiles t ↔
      ∃ x' : (P.hex idx.2.1).carrier, P.mkGlued ⟨idx.1, idx.2.1, idx.2.2, x'⟩ = P.mkGlued t := by
  rfl

/-- Every tile belongs to its own `starTiles`. -/
@[simp]
theorem tileIdx_mem_starTiles (t : P.Tile) : P.tileIdx t ∈ P.starTiles t :=
  ⟨t.2.2.2, rfl⟩

/-- `starTiles` depends only on the equivalence class `P.mkGlued t`. -/
theorem starTiles_eq_of_mkGlued_eq {t₁ t₂ : P.Tile} (h : P.mkGlued t₁ = P.mkGlued t₂) :
    P.starTiles t₁ = P.starTiles t₂ := by
  ext idx; simp only [mem_starTiles_iff, h]

/-- The group shift `seamShift p k : Γ` across odd seam side `seamSide k` of `P.hex p`:
`1` for `side 1`, `gen p 1` for `side 3`, and `(gen p 0)⁻¹` for `side 5`. -/
def seamShift (p : ι) (k : Fin 3) : Γ :=
  match k with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => P.gen p 1
  | ⟨2, _⟩ => (P.gen p 0)⁻¹

/-- Unfolding lemma for `PantsDecomposition.seamShift`. -/
@[simp]
theorem seamShift_def (p : ι) (k : Fin 3) :
    P.seamShift p k =
      match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => P.gen p 1 | ⟨2, _⟩ => (P.gen p 0)⁻¹ := by
  rfl

/-- Uniform seam-step constructor: `TileStep ⟨γ, p, false, x⟩ ⟨γ * seamShift p k, p, true, x⟩`
for `x ∈ (P.hex p).side (seamSide k)`. -/
theorem tileStep_seam (γ : Γ) (p : ι) (k : Fin 3) (x : (P.hex p).carrier)
    (hx : (x : ℍ) ∈ (P.hex p).side (seamSide k)) :
    P.TileStep ⟨γ, p, false, x⟩ ⟨γ * P.seamShift p k, p, true, x⟩ := by
  fin_cases k <;> simp only [seamSide_def, seamShift_def] at hx ⊢
  · simpa using TileStep.seam1 γ p x hx
  · exact TileStep.seam3 γ p x hx
  · exact TileStep.seam5 γ p x hx

/-- The arclength interval on `P.axis p s` covered by cuff side `cuffSide s` of tile
`((P.gen p s)^n * (P.cuffBase p s b)⁻¹, p, b)`. -/
def cuffInterval (p : ι) (s : Fin 3) (b : Bool) (n : ℤ) : Set ℝ :=
  let t₀ := P.cuffOrigin p s
  let τ := translationLength (P.isHyperbolic p s)
  match b with
  | false => Icc (t₀ + n * τ) (t₀ + τ / 2 + n * τ)
  | true =>
    if s = 1 then Icc (t₀ - τ / 2 + n * τ) (t₀ + n * τ)
    else Icc (t₀ + τ / 2 + n * τ) (t₀ + τ + n * τ)

/-- Exact characterization of when a cuff-side point of tile
`(g₀ * (gen p s)^n * (cuffBase)⁻¹, p, b)` maps to `g₀ • geodesicLine (P.axis p s) u`. -/
theorem exists_mem_cuffSide_sourceMap_iff (g₀ : Γ) (p : ι) (s : Fin 3) (b : Bool) (n : ℤ)
    (u : ℝ) :
    (∃ x : (P.hex p).carrier, (x : ℍ) ∈ (P.hex p).side (cuffSide s) ∧
      P.sourceMap ⟨g₀ * (P.gen p s) ^ n * (P.cuffBase p s b)⁻¹, p, b, x⟩ =
        (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u) ↔
    u ∈ P.cuffInterval p s b n := by
  set t₀ := P.cuffOrigin p s
  set τ := translationLength (P.isHyperbolic p s)
  have hshift : ∀ x : (P.hex p).carrier,
      P.sourceMap ⟨g₀ * (P.gen p s) ^ n * (P.cuffBase p s b)⁻¹, p, b, x⟩ =
        (g₀ : PSL(2, ℝ)) • P.sourceMap ⟨(P.gen p s) ^ n * (P.cuffBase p s b)⁻¹, p, b, x⟩ := by
    intro x
    have := P.sourceMap_tileSmul g₀ ⟨(P.gen p s) ^ n * (P.cuffBase p s b)⁻¹, p, b, x⟩
    simpa [mul_assoc] using this
  constructor
  · rintro ⟨x, hx, hmap⟩
    rw [hshift] at hmap
    have h1 := MulAction.injective (g₀ : PSL(2, ℝ)) hmap
    rw [P.side_cuffSide_eq_image p s] at hx
    obtain ⟨v, ⟨hv0, hv1⟩, hvx⟩ := hx
    cases b
    · rw [P.sourceMap_false] at h1
      simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
        ← hvx, P.gen_zpow_smul_geodesicLine_axis] at h1
      have huv := (isometry_geodesicLine (P.axis p s)).injective h1
      change u ∈ Icc (t₀ + n * τ) (t₀ + τ / 2 + n * τ)
      exact ⟨by linarith, by linarith⟩
    · rw [P.sourceMap_true, Subgroup.coe_mul, mul_smul, ← hvx] at h1
      have hcb : (((P.cuffBase p s true)⁻¹ : Γ) : PSL(2, ℝ)) =
          ((P.cuffBase p s true : PSL(2, ℝ)))⁻¹ := rfl
      rw [hcb, P.sourceMap_cuffSide_true p s, P.gen_zpow_smul_geodesicLine_axis] at h1
      have huv := (isometry_geodesicLine (P.axis p s)).injective h1
      dsimp only [cuffInterval]
      split_ifs at huv ⊢ with hs1
      · subst hs1; exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
  · intro hu
    cases b
    · rcases hu with ⟨hu0, hu1⟩
      have hx : geodesicLine (P.axis p s) (u - n * τ) ∈ (P.hex p).side (cuffSide s) := by
        rw [P.side_cuffSide_eq_image p s]
        exact ⟨u - n * τ, ⟨by linarith, by linarith⟩, rfl⟩
      refine ⟨⟨_, (P.hex p).side_subset_carrier _ hx⟩, hx, ?_⟩
      rw [hshift]
      congr 1
      rw [P.sourceMap_false]
      simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one, mul_one,
        P.gen_zpow_smul_geodesicLine_axis]
      congr 1; ring
    · dsimp only [cuffInterval] at hu
      split_ifs at hu with hs1
      · subst hs1
        rcases hu with ⟨hu0, hu1⟩
        set v := 2 * t₀ - (u - n * τ)
        have hx : geodesicLine (P.axis p 1) v ∈ (P.hex p).side (cuffSide 1) := by
          rw [P.side_cuffSide_eq_image p 1]
          exact ⟨v, ⟨by linarith, by linarith⟩, rfl⟩
        refine ⟨⟨_, (P.hex p).side_subset_carrier _ hx⟩, hx, ?_⟩
        rw [hshift]
        congr 1
        rw [P.sourceMap_true, Subgroup.coe_mul, mul_smul]
        have hcb : (((P.cuffBase p 1 true)⁻¹ : Γ) : PSL(2, ℝ)) =
            ((P.cuffBase p 1 true : PSL(2, ℝ)))⁻¹ := rfl
        rw [hcb, P.sourceMap_cuffSide_true p 1, ite_eq_left rfl, P.gen_zpow_smul_geodesicLine_axis]
        congr 1; linarith
      · rcases hu with ⟨hu0, hu1⟩
        set v := 2 * t₀ + τ - (u - n * τ)
        have hx : geodesicLine (P.axis p s) v ∈ (P.hex p).side (cuffSide s) := by
          rw [P.side_cuffSide_eq_image p s]
          exact ⟨v, ⟨by linarith, by linarith⟩, rfl⟩
        refine ⟨⟨_, (P.hex p).side_subset_carrier _ hx⟩, hx, ?_⟩
        rw [hshift]
        congr 1
        rw [P.sourceMap_true, Subgroup.coe_mul, mul_smul]
        have hcb : (((P.cuffBase p s true)⁻¹ : Γ) : PSL(2, ℝ)) =
            ((P.cuffBase p s true : PSL(2, ℝ)))⁻¹ := rfl
        rw [hcb, P.sourceMap_cuffSide_true p s, ite_eq_right hs1,
          P.gen_zpow_smul_geodesicLine_axis]
        congr 1; linarith

/-- Helper: integer bounds from overlapping half-period intervals of positive width `τ`. -/
private theorem int_eq_of_interval_overlap {τ a₁ a₂ b₁ b₂ u : ℝ} (hτ : 0 < τ) {m₁ m₂ : ℤ}
    (h1a : a₁ + m₁ * τ ≤ u) (h1b : u ≤ b₁ + m₁ * τ)
    (h2a : a₂ + m₂ * τ ≤ u) (h2b : u ≤ b₂ + m₂ * τ)
    (hle1 : b₁ - a₂ < τ) (hle2 : b₂ - a₁ < τ) : m₁ = m₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
    nlinarith
  · have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
    nlinarith

/-- Helper: integer `m₂` lies in `{m₁, m₁ - 1}` or `{m₁, m₁ + 1}` when intervals of width `τ/2`
meet at endpoints. -/
private theorem int_eq_or_sub_one_of_overlap {τ t₀ u : ℝ} (hτ : 0 < τ) {m₁ m₂ : ℤ}
    (h1a : t₀ + m₁ * τ ≤ u) (h1b : u ≤ t₀ + τ / 2 + m₁ * τ)
    (h2a : t₀ + τ / 2 + m₂ * τ ≤ u) (h2b : u ≤ t₀ + τ + m₂ * τ) :
    m₂ = m₁ ∨ m₂ = m₁ - 1 := by
  have h1 : m₂ ≤ m₁ := by
    by_contra hc; push Not at hc
    have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc
    nlinarith
  have h2 : m₁ - 1 ≤ m₂ := by
    by_contra hc; push Not at hc
    have : (m₂ : ℝ) + 2 ≤ (m₁ : ℝ) := by exact_mod_cast (by omega : m₂ + 2 ≤ m₁)
    nlinarith
  omega

/-- Any two cuff-side tiles on the SAME side of `g₀ • P.axis p s` hitting the same parameter `u`
are equal in `P.GluedSpace`. -/
theorem mkGlued_eq_of_cuffInterval_overlap (g₀ : Γ) (p : ι) (s : Fin 3)
    {b₁ b₂ : Bool} {n₁ n₂ : ℤ} {u : ℝ}
    {x₁ x₂ : (P.hex p).carrier}
    (hx₁ : (x₁ : ℍ) ∈ (P.hex p).side (cuffSide s))
    (hx₂ : (x₂ : ℍ) ∈ (P.hex p).side (cuffSide s))
    (h1 : P.sourceMap ⟨g₀ * (P.gen p s) ^ n₁ * (P.cuffBase p s b₁)⁻¹, p, b₁, x₁⟩ =
      (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u)
    (h2 : P.sourceMap ⟨g₀ * (P.gen p s) ^ n₂ * (P.cuffBase p s b₂)⁻¹, p, b₂, x₂⟩ =
      (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u) :
    P.mkGlued ⟨g₀ * (P.gen p s) ^ n₁ * (P.cuffBase p s b₁)⁻¹, p, b₁, x₁⟩ =
      P.mkGlued ⟨g₀ * (P.gen p s) ^ n₂ * (P.cuffBase p s b₂)⁻¹, p, b₂, x₂⟩ := by
  set t₀ := P.cuffOrigin p s
  set τ := translationLength (P.isHyperbolic p s)
  have hτ : 0 < τ := translationLength_pos (P.isHyperbolic p s)
  have hu₁ : u ∈ P.cuffInterval p s b₁ n₁ :=
    (P.exists_mem_cuffSide_sourceMap_iff g₀ p s b₁ n₁ u).1 ⟨x₁, hx₁, h1⟩
  have hu₂ : u ∈ P.cuffInterval p s b₂ n₂ :=
    (P.exists_mem_cuffSide_sourceMap_iff g₀ p s b₂ n₂ u).1 ⟨x₂, hx₂, h2⟩
  have hsame_idx : ∀ (γ : Γ) (b : Bool) (y₁ y₂ : (P.hex p).carrier),
      P.sourceMap ⟨γ, p, b, y₁⟩ = P.sourceMap ⟨γ, p, b, y₂⟩ →
      P.mkGlued ⟨γ, p, b, y₁⟩ = P.mkGlued ⟨γ, p, b, y₂⟩ := fun γ b y₁ y₂ h ↦ by
    rw [P.sourceMap_injective_on_tile γ p b h]
  have hft : ∀ (m₁ m₂ : ℤ) (y₁ y₂ : (P.hex p).carrier),
      (y₁ : ℍ) ∈ (P.hex p).side (cuffSide s) → (y₂ : ℍ) ∈ (P.hex p).side (cuffSide s) →
      P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁ * (P.cuffBase p s false)⁻¹, p, false, y₁⟩ =
        (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u →
      P.sourceMap ⟨g₀ * (P.gen p s) ^ m₂ * (P.cuffBase p s true)⁻¹, p, true, y₂⟩ =
        (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u →
      P.mkGlued ⟨g₀ * (P.gen p s) ^ m₁ * (P.cuffBase p s false)⁻¹, p, false, y₁⟩ =
        P.mkGlued ⟨g₀ * (P.gen p s) ^ m₂ * (P.cuffBase p s true)⁻¹, p, true, y₂⟩ := by
    intro m₁ m₂ y₁ y₂ hy₁ hy₂ hm₁ hm₂
    have hi₁ : u ∈ P.cuffInterval p s false m₁ :=
      (P.exists_mem_cuffSide_sourceMap_iff g₀ p s false m₁ u).1 ⟨y₁, hy₁, hm₁⟩
    have hi₂ : u ∈ P.cuffInterval p s true m₂ :=
      (P.exists_mem_cuffSide_sourceMap_iff g₀ p s true m₂ u).1 ⟨y₂, hy₂, hm₂⟩
    rcases hi₁ with ⟨h1a, h1b⟩
    dsimp only [cuffInterval] at hi₂
    have hstart_eq : u = t₀ + m₁ * τ → (y₁ : ℍ) = (P.hex p).vertex (cuffSide s) := fun h_eq ↦ by
      have hm₁' : P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁, p, false, y₁⟩ =
          P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁, p, false,
            ⟨(P.hex p).vertex (cuffSide s), (P.hex p).vertex_mem_carrier _⟩⟩ := by
        have hm₁_lhs : P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁, p, false, y₁⟩ =
            (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u := by
          simpa using hm₁
        rw [hm₁_lhs, P.sourceMap_false]
        dsimp only
        rw [Subgroup.coe_mul, mul_smul, P.vertex_cuffSide_start,
          P.gen_zpow_smul_geodesicLine_axis, ← h_eq]
      exact congrArg Subtype.val (P.sourceMap_injective_on_tile _ p false hm₁')
    have hend_eq : u = t₀ + τ / 2 + m₁ * τ →
        (y₁ : ℍ) = (P.hex p).vertex (cuffSide s + 1) := fun h_eq ↦ by
      have hm₁' : P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁, p, false, y₁⟩ =
          P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁, p, false,
            ⟨(P.hex p).vertex (cuffSide s + 1), (P.hex p).vertex_mem_carrier _⟩⟩ := by
        have hm₁_lhs : P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁, p, false, y₁⟩ =
            (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u := by
          simpa using hm₁
        rw [hm₁_lhs, P.sourceMap_false]
        dsimp only
        rw [Subgroup.coe_mul, mul_smul, P.vertex_cuffSide_end,
          P.gen_zpow_smul_geodesicLine_axis, ← h_eq]
      exact congrArg Subtype.val (P.sourceMap_injective_on_tile _ p false hm₁')
    have hseam_finish : ∀ (k : Fin 3), (y₁ : ℍ) ∈ (P.hex p).side (seamSide k) →
        g₀ * (P.gen p s) ^ m₂ * (P.cuffBase p s true)⁻¹ =
          g₀ * (P.gen p s) ^ m₁ * P.seamShift p k →
        P.mkGlued ⟨g₀ * (P.gen p s) ^ m₁ * (P.cuffBase p s false)⁻¹, p, false, y₁⟩ =
          P.mkGlued ⟨g₀ * (P.gen p s) ^ m₂ * (P.cuffBase p s true)⁻¹, p, true, y₂⟩ := by
      intro k hk hγ_eq
      have hcb_f : P.cuffBase p s false = 1 := by simp
      rw [hcb_f, inv_one, mul_one, hγ_eq]
      have hstep := P.mkGlued_sound (P.tileStep_seam (g₀ * (P.gen p s) ^ m₁) p k y₁ hk)
      have hsm_eq : P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁ * P.seamShift p k, p, true, y₁⟩ =
          P.sourceMap ⟨g₀ * (P.gen p s) ^ m₁ * P.seamShift p k, p, true, y₂⟩ := by
        rw [← P.sourceMap_eq_of_tileStep (P.tileStep_seam _ p k y₁ hk), ← hγ_eq]
        simpa [hcb_f] using hm₁.trans hm₂.symm
      exact hstep.trans (hsame_idx _ true y₁ y₂ hsm_eq)
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp
    rcases hs_cases with rfl | rfl | rfl
    · have hi₂' : t₀ + τ / 2 + m₂ * τ ≤ u ∧ u ≤ t₀ + τ + m₂ * τ := by
        simpa [t₀, τ] using hi₂
      rcases int_eq_or_sub_one_of_overlap hτ h1a h1b hi₂'.1 hi₂'.2 with hm_eq | hm_eq
      · subst hm_eq
        refine hseam_finish 0 ?_ (by simp)
        have hv : (y₁ : ℍ) = (P.hex p).vertex 1 := by
          have := hend_eq (by linarith); rwa [cuffSide_def] at this
        rw [hv, seamSide_def, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.left_mem_geodesicSegment _ _
      · subst hm_eq
        refine hseam_finish 2 ?_ (by rw [zpow_sub, zpow_one]; simp [mul_assoc])
        have hu_eq : u = t₀ + m₁ * τ := by push_cast at hi₂'; linarith
        have hv : (y₁ : ℍ) = (P.hex p).vertex 0 := by
          have := hstart_eq hu_eq; rwa [cuffSide_def] at this
        rw [hv, seamSide_def, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.right_mem_geodesicSegment _ _
    · have hi₂' : t₀ - τ / 2 + m₂ * τ ≤ u ∧ u ≤ t₀ + m₂ * τ := by
        simpa [t₀, τ] using hi₂
      have hcases : m₂ = m₁ ∨ m₂ = m₁ + 1 := by
        have := int_eq_or_sub_one_of_overlap hτ
          (m₁ := m₁) (m₂ := m₂ - 1) (t₀ := t₀) h1a h1b
          (by push_cast; linarith [hi₂'.1]) (by push_cast; linarith [hi₂'.2])
        omega
      rcases hcases with hm_eq | hm_eq
      · subst hm_eq
        refine hseam_finish 0 ?_ (by simp)
        have hv : (y₁ : ℍ) = (P.hex p).vertex 2 := by
          have := hstart_eq (by linarith [hi₂'.2]); rwa [cuffSide_def] at this
        rw [hv, seamSide_def, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.right_mem_geodesicSegment _ _
      · subst hm_eq
        refine hseam_finish 1 ?_ (by rw [zpow_add, zpow_one]; simp [mul_assoc])
        have hu_eq : u = t₀ + τ / 2 + m₁ * τ := by push_cast at hi₂'; linarith
        have hv : (y₁ : ℍ) = (P.hex p).vertex 3 := by
          have := hend_eq hu_eq; rwa [cuffSide_def] at this
        rw [hv, seamSide_def, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.left_mem_geodesicSegment _ _
    · have hi₂' : t₀ + τ / 2 + m₂ * τ ≤ u ∧ u ≤ t₀ + τ + m₂ * τ := by
        simpa [t₀, τ] using hi₂
      rcases int_eq_or_sub_one_of_overlap hτ h1a h1b hi₂'.1 hi₂'.2 with hm_eq | hm_eq
      · subst hm_eq
        refine hseam_finish 2 ?_ (by simp)
        have hv : (y₁ : ℍ) = (P.hex p).vertex 5 := by
          have := hend_eq (by linarith); rwa [cuffSide_def] at this
        rw [hv, seamSide_def, CompactConvexPolygon.side_def]
        exact UpperHalfPlane.left_mem_geodesicSegment _ _
      · subst hm_eq
        refine hseam_finish 1 ?_ ?_
        · have hu_eq : u = t₀ + m₁ * τ := by push_cast at hi₂'; linarith
          have hv : (y₁ : ℍ) = (P.hex p).vertex 4 := by
            have := hstart_eq hu_eq; rwa [cuffSide_def] at this
          rw [hv, seamSide_def, CompactConvexPolygon.side_def]
          exact UpperHalfPlane.right_mem_geodesicSegment _ _
        · have hrel : (P.gen p 2)⁻¹ * (P.gen p 0)⁻¹ = P.gen p 1 := by
            have h := P.mul_eq_one p
            calc (P.gen p 2)⁻¹ * (P.gen p 0)⁻¹
                = (P.gen p 2)⁻¹ * (P.gen p 2 * P.gen p 1 * P.gen p 0) * (P.gen p 0)⁻¹ := by
                  rw [h, mul_one]
              _ = P.gen p 1 := by group
          change g₀ * (P.gen p 2) ^ (m₁ - 1) * (P.cuffBase p 2 true)⁻¹ =
            g₀ * (P.gen p 2) ^ m₁ * P.seamShift p 1
          simp only [cuffBase_def, and_self, ↓reduceIte, seamShift_def]
          rw [zpow_sub, zpow_one, mul_assoc, mul_assoc, hrel, ← mul_assoc]
  cases b₁ <;> cases b₂
  · have hn : n₁ = n₂ :=
      int_eq_of_interval_overlap hτ hu₁.1 hu₁.2 hu₂.1 hu₂.2 (by linarith) (by linarith)
    subst hn; exact hsame_idx _ false x₁ x₂ (h1.trans h2.symm)
  · exact hft n₁ n₂ x₁ x₂ hx₁ hx₂ h1 h2
  · exact (hft n₂ n₁ x₂ x₁ hx₂ hx₁ h2 h1).symm
  · have hn : n₁ = n₂ := by
      dsimp only [cuffInterval] at hu₁ hu₂
      split_ifs at hu₁ hu₂
      · exact int_eq_of_interval_overlap hτ hu₁.1 hu₁.2 hu₂.1 hu₂.2 (by linarith) (by linarith)
      · exact int_eq_of_interval_overlap hτ hu₁.1 hu₁.2 hu₂.1 hu₂.2 (by linarith) (by linarith)
    subst hn; exact hsame_idx _ true x₁ x₂ (h1.trans h2.symm)

/-- Helper for constructing `TileStep.cuff` when the partner indices match up to equalities. -/
private theorem tileStep_cuff_of_eq {γ₁ γ₂ : Γ} {p₁ p₂ : ι} {s₁ s₂ : Fin 3} {b₁ b₂ : Bool}
    {x₁ : (P.hex p₁).carrier} {x₂ : (P.hex p₂).carrier}
    (hp : P.partner p₁ s₁ = p₂) (hs : P.partnerSlot p₁ s₁ = s₂)
    (hx₁ : (x₁ : ℍ) ∈ (P.hex p₁).side (cuffSide s₁))
    (hx₂ : (x₂ : ℍ) ∈ (P.hex p₂).side (cuffSide s₂))
    (n : ℤ)
    (hγ : γ₂ * P.cuffBase p₂ s₂ b₂ =
      γ₁ * P.cuffBase p₁ s₁ b₁ * (P.gen p₁ s₁) ^ n * P.glueElt p₁ s₁)
    (hmap : P.sourceMap ⟨γ₁, p₁, b₁, x₁⟩ = P.sourceMap ⟨γ₂, p₂, b₂, x₂⟩) :
    P.TileStep ⟨γ₁, p₁, b₁, x₁⟩ ⟨γ₂, p₂, b₂, x₂⟩ := by
  subst hp; subst hs
  exact TileStep.cuff γ₁ γ₂ p₁ s₁ b₁ b₂ x₁ x₂ hx₁ hx₂ n hγ hmap

/-- Symmetry of `TileStep.cuff`: reversing a cuff gluing step produces a valid `TileStep.cuff`. -/
theorem tileStep_cuff_symm {γ₁ γ₂ : Γ} {p : ι} {s : Fin 3} {b₁ b₂ : Bool}
    {x₁ : (P.hex p).carrier} {x₂ : (P.hex (P.partner p s)).carrier}
    (hx₁ : (x₁ : ℍ) ∈ (P.hex p).side (cuffSide s))
    (hx₂ : (x₂ : ℍ) ∈ (P.hex (P.partner p s)).side (cuffSide (P.partnerSlot p s)))
    (n : ℤ)
    (hγ : γ₂ * P.cuffBase (P.partner p s) (P.partnerSlot p s) b₂ =
      γ₁ * P.cuffBase p s b₁ * (P.gen p s) ^ n * P.glueElt p s)
    (hmap : P.sourceMap ⟨γ₁, p, b₁, x₁⟩ = P.sourceMap ⟨γ₂, P.partner p s, b₂, x₂⟩) :
    P.TileStep ⟨γ₂, P.partner p s, b₂, x₂⟩ ⟨γ₁, p, b₁, x₁⟩ := by
  set p' := P.partner p s
  set s' := P.partnerSlot p s
  have hconj : P.glueElt p s * (P.gen p' s') ^ n * (P.glueElt p s)⁻¹ = (P.gen p s) ^ (-n) := by
    have h1 := P.glueElt_conj_gen p s
    have hpow : P.glueElt p s * (P.gen p' s') ^ n * (P.glueElt p s)⁻¹ =
        ((P.gen p s)⁻¹) ^ n := by
      simpa [conj_zpow] using congrArg (· ^ n) h1
    rwa [inv_zpow'] at hpow
  have hγ' : γ₁ * P.cuffBase p s b₁ =
      γ₂ * P.cuffBase p' s' b₂ * (P.gen p' s') ^ n * P.glueElt p' s' := by
    rw [hγ, P.glueElt_partner p s]
    calc γ₁ * P.cuffBase p s b₁
        = γ₁ * P.cuffBase p s b₁ * ((P.gen p s) ^ n * (P.gen p s) ^ (-n)) := by
          rw [← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      _ = γ₁ * P.cuffBase p s b₁ * (P.gen p s) ^ n *
            (P.glueElt p s * (P.gen p' s') ^ n * (P.glueElt p s)⁻¹) := by
          rw [← hconj]; simp only [mul_assoc]
      _ = γ₁ * P.cuffBase p s b₁ * (P.gen p s) ^ n * P.glueElt p s * (P.gen p' s') ^ n *
            (P.glueElt p s)⁻¹ := by simp only [mul_assoc]
  exact P.tileStep_cuff_of_eq (P.partner_partner p s) (P.partnerSlot_partner p s)
    hx₂ hx₁ n hγ' hmap.symm

/-! ### 2. Margin helpers and exact local star characterizations -/

/-- Any point `z : ℍ` has a positive margin `δ > 0` to every side `H.side i` not containing `z`. -/
private theorem exists_pos_margin_nonincident_sides (H : CompactConvexPolygon 6) (z : ℍ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (i : Fin 6), z ∉ H.side i → ∀ w ∈ H.side i, δ ≤ dist w z := by
  have hne : ∀ i : Fin 6, z ∉ H.side i → ∃ d : ℝ, 0 < d ∧ ∀ w ∈ H.side i, d ≤ dist w z := by
    intro i hi
    have hcl : IsClosed (H.side i) := by simpa using H.toConvexPolygon.isClosed_side i
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z hi
    refine ⟨d, hd, fun w hw ↦ ?_⟩
    by_contra hlt; push Not at hlt
    exact hball hlt hw
  classical
  let dFun : Fin 6 → ℝ := fun i ↦ if h : z ∈ H.side i then 1 else (hne i h).choose
  have hdFun_pos : ∀ i : Fin 6, 0 < dFun i := fun i ↦ by
    dsimp only [dFun]; split_ifs with h
    · exact one_pos
    · exact (hne i h).choose_spec.1
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ dFun Finset.univ_nonempty
  refine ⟨dFun i₀, hdFun_pos i₀, fun i hi w hw ↦ ?_⟩
  have hle : dFun i₀ ≤ dFun i := hi₀ i (Finset.mem_univ i)
  have hge : dFun i ≤ dist w z := by
    dsimp only [dFun]; rw [dite_eq_right hi]; exact (hne i hi).choose_spec.2 w hw
  exact hle.trans hge

/-- For any cuff `(p, s)` and parameter `u : ℝ`, there exists `δ > 0` such that any `u'` with
`|u' - u| < δ` lies only in `cuffInterval p s b n` that already contain `u`. -/
private theorem exists_pos_cuffInterval_margin (p : ι) (s : Fin 3) (u : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : Bool) (n : ℤ) (u' : ℝ),
      |u' - u| < δ → u' ∈ P.cuffInterval p s b n → u ∈ P.cuffInterval p s b n := by
  set t₀ := P.cuffOrigin p s
  set τ := translationLength (P.isHyperbolic p s)
  have hτ : 0 < τ := translationLength_pos (P.isHyperbolic p s)
  set h := τ / 2
  have hh : 0 < h := half_pos hτ
  set k : ℤ := ⌊(u - t₀) / h⌋
  set r := (u - t₀) - k * h
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hh).1 (Int.floor_le ((u - t₀) / h)); linarith
  have hr1 : r < h := by
    have := (div_lt_iff₀ hh).1 (Int.lt_floor_add_one ((u - t₀) / h)); linarith
  let δ : ℝ := if r = 0 then h / 2 else min (r / 2) ((h - r) / 2)
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hr
    · linarith
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
      exact lt_min (by linarith) (by linarith)
  refine ⟨δ, hδ, fun b n u' hu' hu'_mem ↦ ?_⟩
  have hform : ∃ j : ℤ, P.cuffInterval p s b n = Icc (t₀ + j * h) (t₀ + (j + 1) * h) := by
    cases b
    · refine ⟨2 * n, ?_⟩
      change Icc (t₀ + n * τ) (t₀ + τ / 2 + n * τ) = _
      congr 1 <;> push_cast <;> ring
    · dsimp only [cuffInterval]
      split_ifs
      · refine ⟨2 * n - 1, ?_⟩; congr 1 <;> push_cast <;> ring
      · refine ⟨2 * n + 1, ?_⟩; congr 1 <;> push_cast <;> ring
  obtain ⟨j, hj⟩ := hform
  rw [hj] at hu'_mem ⊢
  rcases hu'_mem with ⟨ha, hb⟩
  have hdu : u - δ < u' ∧ u' < u + δ := by
    have := abs_lt.1 hu'; exact ⟨by linarith, by linarith⟩
  dsimp only [δ] at hdu
  split_ifs at hdu with hr
  · have hu_eq : u = t₀ + k * h := by linarith
    have hj1 : j ≤ k := by
      by_contra hlt; push Not at hlt
      have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
      nlinarith
    have hj2 : k - 1 ≤ j := by
      by_contra hlt; push Not at hlt
      have : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ k)
      nlinarith
    rcases (by omega : j = k ∨ j = k - 1) with rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · push_cast; exact ⟨by linarith, by linarith⟩
  · have hmin1 : min (r / 2) ((h - r) / 2) ≤ r / 2 := min_le_left _ _
    have hmin2 : min (r / 2) ((h - r) / 2) ≤ (h - r) / 2 := min_le_right _ _
    have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hj_eq : j = k := by
      have h1 : j ≤ k := by
        by_contra hlt; push Not at hlt
        have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        nlinarith
      have h2 : k ≤ j := by
        by_contra hlt; push Not at hlt
        have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        nlinarith
      omega
    subst hj_eq
    exact ⟨by linarith, by linarith⟩

/-- Whenever cuff side `cuffSide sq` and seam side `seamSide k` of `P.hex q` intersect,
`seamShift q k * cuffBase q sq true = cuffBase q sq false * (gen q sq) ^ d` for some `d : ℤ`. -/
private theorem seamShift_mul_cuffBase {q : ι} {sq k : Fin 3} {y : ℍ}
    (hc : y ∈ (P.hex q).side (cuffSide sq)) (hs : y ∈ (P.hex q).side (seamSide k)) :
    ∃ d : ℤ,
      P.seamShift q k * P.cuffBase q sq true = P.cuffBase q sq false * (P.gen q sq) ^ d := by
  fin_cases sq <;> fin_cases k <;> simp only [cuffSide_def, seamSide_def] at hc hs
  · exact ⟨0, by simp⟩
  · exact absurd hs (Set.disjoint_left.1
      (disjoint_nonadjacent_side (P.hex q) (by decide) (by decide) (by decide)) hc)
  · exact ⟨-1, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact absurd hs (Set.disjoint_left.1
      (disjoint_nonadjacent_side (P.hex q) (by decide) (by decide) (by decide)) hc)
  · exact absurd hc (Set.disjoint_left.1
      (disjoint_nonadjacent_side (P.hex q) (by decide) (by decide) (by decide)) hs)
  · refine ⟨-1, ?_⟩
    simp only [seamShift_def, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, and_true,
      one_mul, zpow_neg_one]
    have h := P.mul_eq_one q
    calc P.gen q 1 * P.gen q 0
        = (P.gen q 2)⁻¹ * (P.gen q 2 * P.gen q 1 * P.gen q 0) := by group
      _ = (P.gen q 2)⁻¹ * 1 := by rw [h]
      _ = (P.gen q 2)⁻¹ := mul_one _
  · exact ⟨0, by simp⟩

/-- Saturation principle: if `S ⊆ P.starTiles t` contains `P.tileIdx t` and some `r > 0` makes
`{u | P.tileIdx u ∈ S ∧ dist (P.sourceMap u) (P.sourceMap t) < r}` closed under `TileStep` in
both directions, then `P.starTiles t = S`. -/
private theorem starTiles_eq_of_saturated {t : P.Tile} {S : Set (Γ × ι × Bool)}
    (hSsub : S ⊆ P.starTiles t) (hmem : P.tileIdx t ∈ S) {r : ℝ} (hr : 0 < r)
    (hclosed : ∀ u v : P.Tile, P.tileIdx u ∈ S → dist (P.sourceMap u) (P.sourceMap t) < r →
      (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ S) :
    P.starTiles t = S := by
  let W : Set P.Tile := {u | P.tileIdx u ∈ S ∧ dist (P.sourceMap u) (P.sourceMap t) < r}
  have hW_sat : ∀ u v : P.Tile, P.TileStep u v → (u ∈ W ↔ v ∈ W) := by
    intro u v huv
    have hsm : P.sourceMap u = P.sourceMap v := P.sourceMap_eq_of_tileStep huv
    constructor
    · rintro ⟨huS, hud⟩; exact ⟨hclosed u v huS hud (Or.inl huv), hsm ▸ hud⟩
    · rintro ⟨hvS, hvd⟩; exact ⟨hclosed v u hvS hvd (Or.inr huv), hsm.symm ▸ hvd⟩
  have hW_eqv : ∀ u v : P.Tile, P.mkGlued u = P.mkGlued v → (u ∈ W ↔ v ∈ W) := by
    intro u v h
    have heqv := P.mkGlued_eq_iff.1 h
    clear h
    induction heqv with
    | rel a b hab => exact hW_sat a b hab
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine Set.Subset.antisymm ?_ hSsub
  rintro idx ⟨x', hx'⟩
  have htW : t ∈ W := ⟨hmem, by simpa using hr⟩
  exact ((hW_eqv _ _ hx').2 htW).1

/-- Uniform positive side margin across a finite candidate set `S ⊆ P.starTiles t`. -/
private theorem exists_margin_finite_star {t : P.Tile} {S : Set (Γ × ι × Bool)}
    (hSfin : S.Finite) (hSsub : S ⊆ P.starTiles t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : P.Tile, P.tileIdx u ∈ S →
      dist (P.sourceMap u) (P.sourceMap t) < δ →
      ∀ (i : Fin 6), (u.2.2.2 : ℍ) ∈ (P.hex u.2.1).side i →
        ∃ x₀ : (P.hex u.2.1).carrier,
          P.sourceMap ⟨u.1, u.2.1, u.2.2.1, x₀⟩ = P.sourceMap t ∧
          (x₀ : ℍ) ∈ (P.hex u.2.1).side i := by
  classical
  have htile_d : ∀ idx ∈ S, ∃ d : ℝ, 0 < d ∧
      ∃ x₀ : (P.hex idx.2.1).carrier,
        P.sourceMap ⟨idx.1, idx.2.1, idx.2.2, x₀⟩ = P.sourceMap t ∧
        ∀ (i : Fin 6), (x₀ : ℍ) ∉ (P.hex idx.2.1).side i →
          ∀ w ∈ (P.hex idx.2.1).side i, d ≤ dist w (x₀ : ℍ) := by
    intro idx hidx
    obtain ⟨x₀, hx₀⟩ := hSsub hidx
    have hsm : P.sourceMap ⟨idx.1, idx.2.1, idx.2.2, x₀⟩ = P.sourceMap t := by
      simpa [sourceProj_mk] using congrArg P.sourceProj hx₀
    obtain ⟨d, hd, hmarg⟩ := exists_pos_margin_nonincident_sides (P.hex idx.2.1) x₀.val
    exact ⟨d, hd, x₀, hsm, hmarg⟩
  by_cases hSne : S.Nonempty
  · let Sfin : Finset (Γ × ι × Bool) := hSfin.toFinset
    have hSfin_ne : Sfin.Nonempty := by
      obtain ⟨a, ha⟩ := hSne; exact ⟨a, hSfin.mem_toFinset.2 ha⟩
    let dFun : (Γ × ι × Bool) → ℝ := fun idx ↦
      if h : idx ∈ S then (htile_d idx h).choose else 1
    obtain ⟨idx₀, hidx₀_mem, hidx₀_min⟩ := Finset.exists_min_image Sfin dFun hSfin_ne
    have hidx₀ : idx₀ ∈ S := hSfin.mem_toFinset.1 hidx₀_mem
    have hd_pos : 0 < dFun idx₀ := by
      dsimp only [dFun]; rw [dite_eq_left hidx₀]; exact (htile_d idx₀ hidx₀).choose_spec.1
    refine ⟨dFun idx₀, hd_pos, fun u huS hud i hui ↦ ?_⟩
    rcases u with ⟨γu, pu, bu, xu⟩
    simp only [tileIdx_mk] at huS
    obtain ⟨x₀, hsm₀, hmarg₀⟩ := (htile_d (γu, pu, bu) huS).choose_spec.2
    refine ⟨x₀, hsm₀, ?_⟩
    by_contra hni
    have hle1 : dFun idx₀ ≤ dFun (γu, pu, bu) :=
      hidx₀_min (γu, pu, bu) (hSfin.mem_toFinset.2 huS)
    have hle2 : dFun (γu, pu, bu) ≤ dist (xu : ℍ) (x₀ : ℍ) := by
      dsimp only [dFun]; rw [dite_eq_left huS]; exact hmarg₀ i hni xu.val hui
    have hdist_eq : dist (xu : ℍ) (x₀ : ℍ) =
        dist (P.sourceMap ⟨γu, pu, bu, xu⟩) (P.sourceMap t) := by
      rw [← hsm₀, P.dist_sourceMap_same_tile]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hSne
    exact ⟨1, one_pos, fun u huS _ _ _ ↦ absurd huS (by simp [hSne])⟩

/-- **Case 1 (Interior star)**: if `x ∈ interior (P.hex p).carrier`, then
`P.starTiles ⟨γ, p, b, x⟩ = {(γ, p, b)}` with a saturated star ball radius. -/
theorem starTiles_interior (γ : Γ) (p : ι) (b : Bool) (x : (P.hex p).carrier)
    (hint : (x : ℍ) ∈ interior (P.hex p).carrier) :
    P.starTiles ⟨γ, p, b, x⟩ = {(γ, p, b)} ∧
    ∃ r : ℝ, 0 < r ∧ ∀ u v : P.Tile,
      P.tileIdx u ∈ P.starTiles ⟨γ, p, b, x⟩ →
      dist (P.sourceMap u) (P.sourceMap ⟨γ, p, b, x⟩) < r →
      (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ P.starTiles ⟨γ, p, b, x⟩ := by
  have hSsub : ({(γ, p, b)} : Set (Γ × ι × Bool)) ⊆ P.starTiles ⟨γ, p, b, x⟩ :=
    Set.singleton_subset_iff.2 (P.tileIdx_mem_starTiles _)
  obtain ⟨δ, hδ, hmarg⟩ := P.exists_margin_finite_star (Set.finite_singleton _) hSsub
  have hclosed : ∀ u v : P.Tile, P.tileIdx u ∈ ({(γ, p, b)} : Set (Γ × ι × Bool)) →
      dist (P.sourceMap u) (P.sourceMap ⟨γ, p, b, x⟩) < δ →
      (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ ({(γ, p, b)} : Set (Γ × ι × Bool)) := by
    intro u v huS hud hstep
    exfalso
    have hside : ∃ i : Fin 6, (u.2.2.2 : ℍ) ∈ (P.hex u.2.1).side i := by
      rcases hstep with h | h
      · cases h with
        | seam1 _ _ _ hx => exact ⟨1, hx⟩
        | seam3 _ _ _ hx => exact ⟨3, hx⟩
        | seam5 _ _ _ hx => exact ⟨5, hx⟩
        | cuff _ _ _ s _ _ _ _ hx _ _ _ _ => exact ⟨cuffSide s, hx⟩
      · cases h with
        | seam1 _ _ _ hx => exact ⟨1, hx⟩
        | seam3 _ _ _ hx => exact ⟨3, hx⟩
        | seam5 _ _ _ hx => exact ⟨5, hx⟩
        | cuff _ _ p₀ s₀ _ _ _ _ _ hx _ _ _ => exact ⟨cuffSide (P.partnerSlot p₀ s₀), hx⟩
    obtain ⟨i, hi⟩ := hside
    obtain ⟨x₀, hsm₀, hx₀i⟩ := hmarg u huS hud i hi
    rcases u with ⟨γu, pu, bu, xu⟩
    simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at huS
    obtain ⟨h1, h2, h3⟩ := huS
    subst h1; subst h2; subst h3
    have hx₀_eq : x₀ = x := P.sourceMap_injective_on_tile γu pu bu hsm₀
    rw [hx₀_eq] at hx₀i
    have hfr : (x : ℍ) ∈ frontier (P.hex pu).toConvexPolygon.carrier :=
      (P.hex pu).toConvexPolygon.side_subset_frontier_carrier i (by simpa using hx₀i)
    rw [(P.hex pu).toConvexPolygon.isClosed_carrier.frontier_eq] at hfr
    exact hfr.2 (by simpa using hint)
  have hEq := P.starTiles_eq_of_saturated hSsub (Set.mem_singleton _) hδ hclosed
  exact ⟨hEq, δ, hδ, by simpa [hEq] using hclosed⟩

/-- **Case 2 (Seam-only star)**: if `x ∈ (P.hex p).side (seamSide k)` and `x` lies on no cuff side,
then `P.starTiles ⟨γ, p, b, x⟩` is the exact 2-tile pair glued across `seamSide k`. -/
theorem starTiles_seam_only (γ : Γ) (p : ι) (b : Bool) (x : (P.hex p).carrier) (k : Fin 3)
    (hss : (x : ℍ) ∈ (P.hex p).side (seamSide k))
    (hcuff : ¬ ∃ s : Fin 3, (x : ℍ) ∈ (P.hex p).side (cuffSide s)) :
    let γF : Γ := if b = false then γ else γ * (P.seamShift p k)⁻¹
    P.starTiles ⟨γ, p, b, x⟩ = {(γF, p, false), (γF * P.seamShift p k, p, true)} ∧
    ∃ r : ℝ, 0 < r ∧ ∀ u v : P.Tile,
      P.tileIdx u ∈ P.starTiles ⟨γ, p, b, x⟩ →
      dist (P.sourceMap u) (P.sourceMap ⟨γ, p, b, x⟩) < r →
      (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ P.starTiles ⟨γ, p, b, x⟩ := by
  dsimp only
  set γF : Γ := if b = false then γ else γ * (P.seamShift p k)⁻¹
  set γT : Γ := γF * P.seamShift p k
  let S : Set (Γ × ι × Bool) := {(γF, p, false), (γT, p, true)}
  have hSfin : S.Finite := (Set.finite_singleton _).union (Set.finite_singleton _)
  have hmem : (γ, p, b) ∈ S := by
    cases b
    · exact Or.inl (by simp [γF])
    · exact Or.inr (by simp [γT, γF])
  have hpair_eq : P.mkGlued ⟨γF, p, false, x⟩ = P.mkGlued ⟨γT, p, true, x⟩ :=
    P.mkGlued_sound (P.tileStep_seam γF p k x hss)
  have hSsub : S ⊆ P.starTiles ⟨γ, p, b, x⟩ := by
    rintro idx (rfl | rfl)
    · cases b
      · exact ⟨x, by simp [γF]⟩
      · refine ⟨x, ?_⟩; simpa [γT, γF] using hpair_eq
    · cases b
      · refine ⟨x, ?_⟩; simpa [γT, γF] using hpair_eq.symm
      · exact ⟨x, by simp [γT, γF]⟩
  obtain ⟨δ, hδ, hmarg⟩ := P.exists_margin_finite_star hSfin hSsub
  have hclosed : ∀ u v : P.Tile, P.tileIdx u ∈ S →
      dist (P.sourceMap u) (P.sourceMap ⟨γ, p, b, x⟩) < δ →
      (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ S := by
    intro u v huS hud hstep
    have hmust_k : ∀ i : Fin 6, (u.2.2.2 : ℍ) ∈ (P.hex u.2.1).side i → i = seamSide k := by
      intro i hi
      obtain ⟨x₀, hsm₀, hx₀i⟩ := hmarg u huS hud i hi
      rcases u with ⟨γu, pu, bu, xu⟩
      dsimp only at hsm₀ hx₀i
      have hpu : pu = p := by
        rcases huS with h | h
        · exact (Prod.mk.inj (Prod.mk.inj h).2).1
        · exact (Prod.mk.inj (Prod.mk.inj h).2).1
      subst hpu
      have hx₀_eq : x₀ = x := by
        rcases huS with huF | huT
        · simp only [tileIdx_mk, Prod.mk.injEq] at huF
          obtain ⟨rfl, _, rfl⟩ := huF
          have hzF : P.sourceMap ⟨γ, pu, b, x⟩ = P.sourceMap ⟨γF, pu, false, x⟩ := by
            cases b
            · simp only [γF, ↓reduceIte]
            · have := P.sourceMap_eq_of_tileStep (P.tileStep_seam γF pu k x hss)
              simpa [γT, γF] using this.symm
          exact P.sourceMap_injective_on_tile γF pu false (hsm₀.trans hzF)
        · simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at huT
          obtain ⟨rfl, _, rfl⟩ := huT
          have hzT : P.sourceMap ⟨γ, pu, b, x⟩ = P.sourceMap ⟨γT, pu, true, x⟩ := by
            cases b
            · have := P.sourceMap_eq_of_tileStep (P.tileStep_seam γF pu k x hss)
              simpa [γT, γF] using this
            · simp only [γT, γF, Bool.true_eq_false, ↓reduceIte, inv_mul_cancel_right]
          exact P.sourceMap_injective_on_tile γT pu true (hsm₀.trans hzT)
      rw [hx₀_eq] at hx₀i
      fin_cases i <;> dsimp only at hx₀i ⊢
      · exact absurd ⟨0, by rwa [cuffSide_def]⟩ hcuff
      · by_contra hne
        exact Set.disjoint_left.1 (disjoint_seamSide (P.hex pu) (k₂ := 0)
          (fun h ↦ hne (by simp [h]))) hss (by rwa [seamSide_def])
      · exact absurd ⟨1, by rwa [cuffSide_def]⟩ hcuff
      · by_contra hne
        exact Set.disjoint_left.1 (disjoint_seamSide (P.hex pu) (k₂ := 1)
          (fun h ↦ hne (by simp [h]))) hss (by rwa [seamSide_def])
      · exact absurd ⟨2, by rwa [cuffSide_def]⟩ hcuff
      · by_contra hne
        exact Set.disjoint_left.1 (disjoint_seamSide (P.hex pu) (k₂ := 2)
          (fun h ↦ hne (by simp [h]))) hss (by rwa [seamSide_def])
    rcases hstep with h | h
    · cases h with
      | seam1 γ₁ p₁ x₁ hx₁ =>
        have hk0 : k = 0 := by have := hmust_k 1 hx₁; fin_cases k <;> simp at this ⊢
        rcases huS with h | h
        · simp only [tileIdx_mk, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _⟩ := h; exact Or.inr (by simp [γT, hk0])
        · simp at h
      | seam3 γ₁ p₁ x₁ hx₁ =>
        have hk1 : k = 1 := by have := hmust_k 3 hx₁; fin_cases k <;> simp at this ⊢
        rcases huS with h | h
        · simp only [tileIdx_mk, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _⟩ := h; exact Or.inr (by simp [γT, hk1])
        · simp at h
      | seam5 γ₁ p₁ x₁ hx₁ =>
        have hk2 : k = 2 := by have := hmust_k 5 hx₁; fin_cases k <;> simp at this ⊢
        rcases huS with h | h
        · simp only [tileIdx_mk, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _⟩ := h; exact Or.inr (by simp [γT, hk2])
        · simp at h
      | cuff _ _ _ s₁ _ _ _ _ hx₁ _ _ _ _ =>
        have hbad := hmust_k (cuffSide s₁) hx₁
        fin_cases s₁ <;> fin_cases k <;> simp at hbad
    · cases h with
      | seam1 γ₁ p₁ x₁ hx₁ =>
        have hk0 : k = 0 := by have := hmust_k 1 hx₁; fin_cases k <;> simp at this ⊢
        rcases huS with h | h
        · simp at h
        · simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at h
          obtain ⟨hγ, rfl, _⟩ := h; exact Or.inl (by simp [hγ, γT, hk0])
      | seam3 γ₁ p₁ x₁ hx₁ =>
        have hk1 : k = 1 := by have := hmust_k 3 hx₁; fin_cases k <;> simp at this ⊢
        rcases huS with h | h
        · simp at h
        · simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at h
          obtain ⟨hγ, rfl, _⟩ := h
          have hγ' : γ₁ = γF := by simpa [γT, hk1] using hγ
          exact Or.inl (by simp [hγ'])
      | seam5 γ₁ p₁ x₁ hx₁ =>
        have hk2 : k = 2 := by have := hmust_k 5 hx₁; fin_cases k <;> simp at this ⊢
        rcases huS with h | h
        · simp at h
        · simp only [tileIdx_mk, Set.mem_singleton_iff, Prod.mk.injEq] at h
          obtain ⟨hγ, rfl, _⟩ := h
          have hγ' : γ₁ = γF := by simpa [γT, hk2] using hγ
          exact Or.inl (by simp [hγ'])
      | cuff _ _ p₁ s₁ _ _ _ _ _ hx₂ _ _ _ =>
        have hbad := hmust_k (cuffSide (P.partnerSlot p₁ s₁)) hx₂
        have hne : ∀ s' : Fin 3, cuffSide s' ≠ seamSide k := by
          intro s'; fin_cases s' <;> fin_cases k <;> simp
        exact absurd hbad (hne _)
  have hEq := P.starTiles_eq_of_saturated hSsub hmem hδ hclosed
  exact ⟨hEq, δ, hδ, by simpa [hEq] using hclosed⟩

/-- The finite set of tile indices on the `(g_ref, q, sq)` side of a cuff axis hitting parameter
`w₀ : ℝ`. -/
def cuffSideStar (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ) : Set (Γ × ι × Bool) :=
  {idx | ∃ (n : ℤ) (b' : Bool), w₀ ∈ P.cuffInterval q sq b' n ∧
    idx = (g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq b')⁻¹, q, b')}

/-- `P.cuffSideStar g_ref q sq w₀` is finite. -/
theorem finite_cuffSideStar (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ) :
    (P.cuffSideStar g_ref q sq w₀).Finite := by
  have hfin_int : ∀ b' : Bool, {n : ℤ | w₀ ∈ P.cuffInterval q sq b' n}.Finite := by
    intro b'
    set τq := translationLength (P.isHyperbolic q sq)
    have hτq : 0 < τq := translationLength_pos (P.isHyperbolic q sq)
    set tq := P.cuffOrigin q sq
    refine Set.Finite.subset (Set.finite_Icc (⌊(w₀ - tq) / τq⌋ - 2) (⌊(w₀ - tq) / τq⌋ + 2)) ?_
    intro n hn
    have hw1 : (⌊(w₀ - tq) / τq⌋ : ℝ) * τq ≤ w₀ - tq := (le_div_iff₀ hτq).1 (Int.floor_le _)
    have hw2 : w₀ - tq < ((⌊(w₀ - tq) / τq⌋ : ℝ) + 1) * τq :=
      (div_lt_iff₀ hτq).1 (Int.lt_floor_add_one _)
    cases b'
    · rcases hn with ⟨ha, hb⟩
      exact ⟨Int.le_of_lt (by exact_mod_cast (by push_cast; nlinarith :
          ((⌊(w₀ - tq) / τq⌋ - 2 : ℤ) : ℝ) < (n : ℝ))),
        Int.le_of_lt (by exact_mod_cast (by push_cast; nlinarith :
          (n : ℝ) < ((⌊(w₀ - tq) / τq⌋ + 2 : ℤ) : ℝ)))⟩
    · dsimp only [cuffInterval] at hn
      split_ifs at hn <;> rcases hn with ⟨ha, hb⟩ <;>
      exact ⟨Int.le_of_lt (by exact_mod_cast (by push_cast; nlinarith :
          ((⌊(w₀ - tq) / τq⌋ - 2 : ℤ) : ℝ) < (n : ℝ))),
        Int.le_of_lt (by exact_mod_cast (by push_cast; nlinarith :
          (n : ℝ) < ((⌊(w₀ - tq) / τq⌋ + 2 : ℤ) : ℝ)))⟩
  have hsub : P.cuffSideStar g_ref q sq w₀ ⊆
      (fun n ↦ (g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq false)⁻¹, q, false)) ''
        {n | w₀ ∈ P.cuffInterval q sq false n} ∪
      (fun n ↦ (g_ref * (P.gen q sq) ^ n * (P.cuffBase q sq true)⁻¹, q, true)) ''
        {n | w₀ ∈ P.cuffInterval q sq true n} := by
    rintro idx ⟨n, b', hn, rfl⟩; cases b'
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr ⟨n, hn, rfl⟩
  exact (((hfin_int false).image _).union ((hfin_int true).image _)).subset hsub

/-- **Case 3 (Cuff star)**: if `x ∈ (P.hex p).side (cuffSide s)`, then `P.starTiles ⟨γ, p, b, x⟩`
is the finite union of `cuffSideStar` on the `(p, s)` side and on the partner `(p', s')` side,
with a saturated star ball radius. -/
theorem starTiles_cuff (γ : Γ) (p : ι) (b : Bool) (x : (P.hex p).carrier) (s : Fin 3)
    (hcs : (x : ℍ) ∈ (P.hex p).side (cuffSide s)) :
    ∃ u₀ u₀' : ℝ,
      let g₀ := γ * P.cuffBase p s b
      P.sourceMap ⟨γ, p, b, x⟩ = (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u₀ ∧
      P.sourceMap ⟨γ, p, b, x⟩ = ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) •
        geodesicLine (P.axis (P.partner p s) (P.partnerSlot p s)) u₀' ∧
      P.starTiles ⟨γ, p, b, x⟩ =
        P.cuffSideStar g₀ p s u₀ ∪
          P.cuffSideStar (g₀ * P.glueElt p s) (P.partner p s) (P.partnerSlot p s) u₀' ∧
      ∃ r : ℝ, 0 < r ∧ ∀ u v : P.Tile,
        P.tileIdx u ∈ P.starTiles ⟨γ, p, b, x⟩ →
        dist (P.sourceMap u) (P.sourceMap ⟨γ, p, b, x⟩) < r →
        (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ P.starTiles ⟨γ, p, b, x⟩ := by
  set z := P.sourceMap ⟨γ, p, b, x⟩
  set g₀ : Γ := γ * P.cuffBase p s b
  set p' := P.partner p s
  set s' := P.partnerSlot p s
  have hz_axis : ((g₀ : PSL(2, ℝ)))⁻¹ • z ∈ Set.range (geodesicLine (P.axis p s)) := by
    rw [P.side_cuffSide_eq_image p s] at hcs
    obtain ⟨v, _, hvx⟩ := hcs
    cases b
    · refine ⟨v, ?_⟩
      simp only [z, g₀, P.sourceMap_false, cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte,
        mul_one, inv_smul_smul, hvx]
    · refine ⟨if s = 1 then 2 * P.cuffOrigin p 1 - v
          else 2 * P.cuffOrigin p s + translationLength (P.isHyperbolic p s) - v, ?_⟩
      simp only [z, g₀, P.sourceMap_true, Subgroup.coe_mul, mul_inv_rev, mul_smul, inv_smul_smul,
        ← hvx]
      exact (P.sourceMap_cuffSide_true p s v).symm
  obtain ⟨u₀, hu₀⟩ := hz_axis
  have hz_eq : z = (g₀ : PSL(2, ℝ)) • geodesicLine (P.axis p s) u₀ := by
    rw [hu₀, smul_inv_smul]
  have hz_axis' : (((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)))⁻¹ • z ∈
      Set.range (geodesicLine (P.axis p' s')) := by
    have h1 : geodesicLine (P.axis p s) u₀ ∈
        Set.range (geodesicLine ((P.glueElt p s : PSL(2, ℝ)) * P.axis p' s')) := by
      rw [(P.glueElt_smul_axis_range p s).1]; exact mem_range_self _
    obtain ⟨v', hv'⟩ := h1
    refine ⟨v', ?_⟩
    rw [hz_eq, Subgroup.coe_mul, mul_inv_rev, mul_smul, inv_smul_smul,
      ← hv', ← smul_geodesicLine, inv_smul_smul]
  obtain ⟨u₀', hu₀'⟩ := hz_axis'
  have hz_eq' : z = ((g₀ * P.glueElt p s : Γ) : PSL(2, ℝ)) • geodesicLine (P.axis p' s') u₀' := by
    rw [hu₀', smul_inv_smul]
  let S : Set (Γ × ι × Bool) :=
    P.cuffSideStar g₀ p s u₀ ∪ P.cuffSideStar (g₀ * P.glueElt p s) p' s' u₀'
  have hSfin : S.Finite :=
    (P.finite_cuffSideStar g₀ p s u₀).union (P.finite_cuffSideStar _ p' s' u₀')
  have hγ_self : g₀ * (P.gen p s) ^ (0 : ℤ) * (P.cuffBase p s b)⁻¹ = γ := by
    simp only [g₀, zpow_zero, mul_one, mul_inv_cancel_right]
  have hmem_self : (γ, p, b) ∈ S := by
    left
    have hu_self : u₀ ∈ P.cuffInterval p s b 0 :=
      (P.exists_mem_cuffSide_sourceMap_iff g₀ p s b 0 u₀).1 ⟨x, hcs, by rw [hγ_self]; exact hz_eq⟩
    exact ⟨0, b, hu_self, by rw [hγ_self]⟩
  have hSsub : S ⊆ P.starTiles ⟨γ, p, b, x⟩ := by
    rintro idx (⟨n, b', hn, rfl⟩ | ⟨m, b', hm, rfl⟩)
    · obtain ⟨x', hx', hsm'⟩ := (P.exists_mem_cuffSide_sourceMap_iff g₀ p s b' n u₀).2 hn
      refine ⟨x', ?_⟩
      have heq := P.mkGlued_eq_of_cuffInterval_overlap g₀ p s hx' hcs hsm'
        (by rw [hγ_self]; exact hz_eq)
      rwa [hγ_self] at heq
    · obtain ⟨x', hx', hsm'⟩ :=
        (P.exists_mem_cuffSide_sourceMap_iff (g₀ * P.glueElt p s) p' s' b' m u₀').2 hm
      refine ⟨x', ?_⟩
      have hconj : (P.gen p s) ^ (-m) * P.glueElt p s = P.glueElt p s * (P.gen p' s') ^ m := by
        have h1 := P.glueElt_conj_gen p s
        have hpow : P.glueElt p s * (P.gen p' s') ^ m * (P.glueElt p s)⁻¹ =
            ((P.gen p s)⁻¹) ^ m := by
          simpa [conj_zpow] using congrArg (· ^ m) h1
        rw [inv_zpow'] at hpow
        calc (P.gen p s) ^ (-m) * P.glueElt p s
            = (P.glueElt p s * (P.gen p' s') ^ m * (P.glueElt p s)⁻¹) * P.glueElt p s := by
              rw [hpow]
          _ = P.glueElt p s * (P.gen p' s') ^ m := by group
      have hγ_cuff : g₀ * P.glueElt p s * (P.gen p' s') ^ m * (P.cuffBase p' s' b')⁻¹ *
          P.cuffBase p' s' b' =
          γ * P.cuffBase p s b * (P.gen p s) ^ (-m) * P.glueElt p s := by
        simp only [g₀, mul_assoc, inv_mul_cancel, mul_one]
        rw [← mul_assoc _ (P.glueElt p s), hconj, mul_assoc]
      exact (P.mkGlued_sound (TileStep.cuff γ _ p s b b' x x' hcs hx' (-m) hγ_cuff
        (hz_eq'.trans hsm'.symm))).symm
  obtain ⟨δ_side, hδ_side, hmarg_side⟩ := P.exists_margin_finite_star hSfin hSsub
  obtain ⟨δ_L, hδ_L, hmarg_L⟩ := P.exists_pos_cuffInterval_margin p s u₀
  obtain ⟨δ_R, hδ_R, hmarg_R⟩ := P.exists_pos_cuffInterval_margin p' s' u₀'
  set r := min δ_side (min δ_L δ_R)
  have hr : 0 < r := lt_min hδ_side (lt_min hδ_L hδ_R)
  have hclosed : ∀ u v : P.Tile, P.tileIdx u ∈ S → dist (P.sourceMap u) z < r →
      (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ S := by
    intro u v huS hud hstep
    have hud_side : dist (P.sourceMap u) z < δ_side := lt_of_lt_of_le hud (min_le_left _ _)
    have hud_L : dist (P.sourceMap u) z < δ_L :=
      lt_of_lt_of_le hud ((min_le_right _ _).trans (min_le_left _ _))
    have hud_R : dist (P.sourceMap u) z < δ_R :=
      lt_of_lt_of_le hud ((min_le_right _ _).trans (min_le_right _ _))
    have hseam_side : ∀ (u' v' : P.Tile) (g_ref : Γ) (q : ι) (sq : Fin 3) (w₀ : ℝ),
        P.tileIdx u' ∈ S → dist (P.sourceMap u') z < δ_side →
        z = (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ →
        P.tileIdx u' ∈ P.cuffSideStar g_ref q sq w₀ →
        ∀ (k₀ : Fin 3),
          ((u'.2.2.2 : ℍ) ∈ (P.hex u'.2.1).side (seamSide k₀) ∧
            ((u'.2.2.1 = false ∧ v'.1 = u'.1 * P.seamShift u'.2.1 k₀ ∧
              v'.2.1 = u'.2.1 ∧ v'.2.2.1 = true) ∨
             (u'.2.2.1 = true ∧ u'.1 = v'.1 * P.seamShift v'.2.1 k₀ ∧
              v'.2.1 = u'.2.1 ∧ v'.2.2.1 = false))) →
          P.tileIdx v' ∈ P.cuffSideStar g_ref q sq w₀ := by
      intro u' v' g_ref q₀ sq w₀ huS' hud' hz_ref hidx_mem k₀ ⟨hu_seam, hdir⟩
      obtain ⟨n, bu₀, hwn, hidx_u⟩ := hidx_mem
      obtain ⟨x₀, hsm₀, hx₀_seam⟩ := hmarg_side u' huS' hud' (seamSide k₀) hu_seam
      rcases u' with ⟨γu, q, bu, xu⟩
      rcases v' with ⟨γv, pv, bv', xv⟩
      simp only [tileIdx_mk, Prod.mk.injEq] at hidx_u
      obtain ⟨hγu_eq, hpu_eq, hbu_eq⟩ := hidx_u
      subst hγu_eq; subst hpu_eq; subst hbu_eq
      dsimp only at hsm₀ hx₀_seam hdir
      obtain ⟨x_c, hx_c, hsm_c⟩ := (P.exists_mem_cuffSide_sourceMap_iff g_ref q sq bu n w₀).2 hwn
      have hx₀_eq : x₀ = x_c :=
        P.sourceMap_injective_on_tile _ q bu (hsm₀.trans (hz_ref.trans hsm_c.symm))
      have hx₀_cuff : (x₀ : ℍ) ∈ (P.hex q).side (cuffSide sq) := hx₀_eq ▸ hx_c
      obtain ⟨d, hd⟩ := P.seamShift_mul_cuffBase hx₀_cuff hx₀_seam
      rcases hdir with ⟨hbu_f, hγv, hq, hbv_t⟩ | ⟨hbu_t, hγu, hq, hbv_f⟩
      · subst hbu_f; subst hq; subst hbv_t
        have hγv_eq : γv = g_ref * (P.gen pv sq) ^ (n + d) * (P.cuffBase pv sq true)⁻¹ := by
          rw [hγv, zpow_add]
          calc g_ref * (P.gen pv sq) ^ n * (P.cuffBase pv sq false)⁻¹ * P.seamShift pv k₀
              = g_ref * (P.gen pv sq) ^ n * (P.cuffBase pv sq false)⁻¹ *
                  (P.seamShift pv k₀ * P.cuffBase pv sq true) *
                  (P.cuffBase pv sq true)⁻¹ := by group
            _ = g_ref * (P.gen pv sq) ^ n * (P.cuffBase pv sq false)⁻¹ *
                  (P.cuffBase pv sq false * (P.gen pv sq) ^ d) *
                  (P.cuffBase pv sq true)⁻¹ := by rw [hd]
            _ = g_ref * ((P.gen pv sq) ^ n * (P.gen pv sq) ^ d) *
                  (P.cuffBase pv sq true)⁻¹ := by group
        have hv_z : P.sourceMap ⟨γv, pv, true, x₀⟩ =
            (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis pv sq) w₀ := by
          rw [hγv, ← P.sourceMap_eq_of_tileStep (P.tileStep_seam _ pv k₀ x₀ hx₀_seam), hsm₀]
          exact hz_ref
        refine ⟨n + d, true, ?_, by simp [hγv_eq]⟩
        rw [← P.exists_mem_cuffSide_sourceMap_iff]
        exact ⟨x₀, hx₀_cuff, hγv_eq ▸ hv_z⟩
      · subst hbu_t; subst hq; subst hbv_f
        have hγv_eq : γv = g_ref * (P.gen pv sq) ^ (n - d) * (P.cuffBase pv sq false)⁻¹ := by
          have hγv : γv = g_ref * (P.gen pv sq) ^ n * (P.cuffBase pv sq true)⁻¹ *
              (P.seamShift pv k₀)⁻¹ := by
            calc γv = γv * P.seamShift pv k₀ * (P.seamShift pv k₀)⁻¹ := by group
              _ = _ := by rw [← hγu]
          have hd_inv : (P.cuffBase pv sq true)⁻¹ * (P.seamShift pv k₀)⁻¹ =
              (P.gen pv sq) ^ (-d) * (P.cuffBase pv sq false)⁻¹ := by
            have := congrArg Inv.inv hd
            simp only [mul_inv_rev, zpow_neg] at this ⊢
            exact this
          rw [hγv, mul_assoc (g_ref * (P.gen pv sq) ^ n), hd_inv, zpow_sub]
          group
        have hv_z : P.sourceMap ⟨γv, pv, false, x₀⟩ =
            (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis pv sq) w₀ := by
          rw [P.sourceMap_eq_of_tileStep (P.tileStep_seam γv pv k₀ x₀ hx₀_seam), ← hγu, hsm₀]
          exact hz_ref
        refine ⟨n - d, false, ?_, by simp [hγv_eq]⟩
        rw [← P.exists_mem_cuffSide_sourceMap_iff]
        exact ⟨x₀, hx₀_cuff, hγv_eq ▸ hv_z⟩
    have hcuff_cross : ∀ (u' v' : P.Tile) (g_ref : Γ) (q : ι) (sq : Fin 3)
        (w₀ w₀' : ℝ) (δ_w' : ℝ),
        P.tileIdx u' ∈ S → dist (P.sourceMap u') z < δ_side →
        (∀ b' m' w', |w' - w₀'| < δ_w' →
          w' ∈ P.cuffInterval (P.partner q sq) (P.partnerSlot q sq) b' m' →
          w₀' ∈ P.cuffInterval (P.partner q sq) (P.partnerSlot q sq) b' m') →
        z = (g_ref : PSL(2, ℝ)) • geodesicLine (P.axis q sq) w₀ →
        z = ((g_ref * P.glueElt q sq : Γ) : PSL(2, ℝ)) •
            geodesicLine (P.axis (P.partner q sq) (P.partnerSlot q sq)) w₀' →
        dist (P.sourceMap u') z < δ_w' →
        P.tileIdx u' ∈ P.cuffSideStar g_ref q sq w₀ →
        ∀ (su : Fin 3) (k : ℤ)
          (hxu : (u'.2.2.2 : ℍ) ∈ (P.hex u'.2.1).side (cuffSide su))
          (hv_p : v'.2.1 = P.partner u'.2.1 su)
          (hxv : (v'.2.2.2 : ℍ) ∈ (P.hex v'.2.1).side (cuffSide (P.partnerSlot u'.2.1 su))),
          v'.1 * P.cuffBase v'.2.1 (P.partnerSlot u'.2.1 su) v'.2.2.1 =
            u'.1 * P.cuffBase u'.2.1 su u'.2.2.1 * (P.gen u'.2.1 su) ^ k * P.glueElt u'.2.1 su →
          P.sourceMap u' = P.sourceMap v' →
          P.tileIdx v' ∈ P.cuffSideStar (g_ref * P.glueElt q sq)
            (P.partner q sq) (P.partnerSlot q sq) w₀' := by
      intro u' v' g_ref q₀ sq w₀ w₀' δ_w' huS' hud' hmarg_w' hz_ref hz_ref' hud_w' hidx_mem
        su k hxu hv_p hxv hγ_rel hsm_uv
      obtain ⟨n, bu₀, hwn, hidx_u⟩ := hidx_mem
      obtain ⟨x₀, hsm₀, hx₀_su⟩ := hmarg_side u' huS' hud' (cuffSide su) hxu
      rcases u' with ⟨γu, q, bu, xu⟩
      rcases v' with ⟨γv, pv, bv', xv⟩
      simp only [tileIdx_mk, Prod.mk.injEq] at hidx_u
      obtain ⟨hγu_eq, hpu_eq, hbu_eq⟩ := hidx_u
      subst hγu_eq; subst hpu_eq; subst hbu_eq
      dsimp only at hsm₀ hx₀_su hv_p hxv hγ_rel hsm_uv hud_w'
      obtain ⟨x_c, hx_c, hsm_c⟩ := (P.exists_mem_cuffSide_sourceMap_iff g_ref q sq bu n w₀).2 hwn
      have hx₀_eq : x₀ = x_c :=
        P.sourceMap_injective_on_tile _ q bu (hsm₀.trans (hz_ref.trans hsm_c.symm))
      have hx₀_sq : (x₀ : ℍ) ∈ (P.hex q).side (cuffSide sq) := hx₀_eq ▸ hx_c
      have hsu_eq : su = sq := by
        by_contra hne
        exact Set.disjoint_left.1 (disjoint_cuffSide (P.hex q) hne) hx₀_su hx₀_sq
      subst hsu_eq; subst hv_p
      let q' := P.partner q su
      let sq' := P.partnerSlot q su
      have hconj : (P.gen q su) ^ (n + k) * P.glueElt q su =
          P.glueElt q su * (P.gen q' sq') ^ (-(n + k)) := by
        have h1 := P.glueElt_conj_gen q su
        have hpow : P.glueElt q su * (P.gen q' sq') ^ (-(n + k)) * (P.glueElt q su)⁻¹ =
            ((P.gen q su)⁻¹) ^ (-(n + k)) := by
          simpa [conj_zpow] using congrArg (· ^ (-(n + k))) h1
        rw [inv_zpow', neg_neg] at hpow
        calc (P.gen q su) ^ (n + k) * P.glueElt q su
            = (P.glueElt q su * (P.gen q' sq') ^ (-(n + k)) * (P.glueElt q su)⁻¹) *
                P.glueElt q su := by rw [hpow]
          _ = P.glueElt q su * (P.gen q' sq') ^ (-(n + k)) := by group
      have hγv_eq : γv = g_ref * P.glueElt q su * (P.gen q' sq') ^ (-(n + k)) *
          (P.cuffBase q' sq' bv')⁻¹ := by
        have h1 : γv * P.cuffBase q' sq' bv' =
            g_ref * P.glueElt q su * (P.gen q' sq') ^ (-(n + k)) := by
          rw [hγ_rel]
          simp only [mul_assoc, inv_mul_cancel, mul_one]
          rw [← mul_assoc ((P.gen q su) ^ n), ← zpow_add, ← mul_assoc _ (P.glueElt q su),
            hconj, mul_assoc]
        calc γv = γv * P.cuffBase q' sq' bv' * (P.cuffBase q' sq' bv')⁻¹ := by group
          _ = _ := by rw [h1]
      have hv_on_axis : (((g_ref * P.glueElt q su : Γ) : PSL(2, ℝ)))⁻¹ •
          P.sourceMap ⟨γv, q', bv', xv⟩ ∈ Set.range (geodesicLine (P.axis q' sq')) := by
        rw [P.side_cuffSide_eq_image q' sq'] at hxv
        obtain ⟨v_par, _, hv_par⟩ := hxv
        have hsm_shift : P.sourceMap ⟨γv, q', bv', xv⟩ =
            ((g_ref * P.glueElt q su : Γ) : PSL(2, ℝ)) •
              P.sourceMap ⟨(P.gen q' sq') ^ (-(n + k)) * (P.cuffBase q' sq' bv')⁻¹,
                q', bv', xv⟩ := by
          rw [hγv_eq]
          have hts := P.sourceMap_tileSmul (g_ref * P.glueElt q su)
            ⟨(P.gen q' sq') ^ (-(n + k)) * (P.cuffBase q' sq' bv')⁻¹, q', bv', xv⟩
          rw [P.tileSmul_def] at hts
          simpa only [mul_assoc] using hts
        rw [hsm_shift, inv_smul_smul]
        cases bv'
        · refine ⟨v_par + (-(n + k) : ℤ) * translationLength (P.isHyperbolic q' sq'), ?_⟩
          rw [P.sourceMap_false]
          simp only [cuffBase_def, Bool.false_eq_true, and_false, ↓reduceIte, inv_one,
            mul_one, ← hv_par, P.gen_zpow_smul_geodesicLine_axis]
        · refine ⟨(if sq' = 1 then 2 * P.cuffOrigin q' 1 - v_par
              else 2 * P.cuffOrigin q' sq' + translationLength (P.isHyperbolic q' sq') - v_par) +
              (-(n + k) : ℤ) * translationLength (P.isHyperbolic q' sq'), ?_⟩
          rw [P.sourceMap_true, Subgroup.coe_mul, mul_smul, ← hv_par]
          have hcb : (((P.cuffBase q' sq' true)⁻¹ : Γ) : PSL(2, ℝ)) =
              ((P.cuffBase q' sq' true : PSL(2, ℝ)))⁻¹ := rfl
          rw [hcb, P.sourceMap_cuffSide_true q' sq', P.gen_zpow_smul_geodesicLine_axis]
      obtain ⟨w', hw'⟩ := hv_on_axis
      have hsm_w' : P.sourceMap ⟨γv, q', bv', xv⟩ =
          ((g_ref * P.glueElt q su : Γ) : PSL(2, ℝ)) • geodesicLine (P.axis q' sq') w' := by
        rw [hw', smul_inv_smul]
      have hw'_int : w' ∈ P.cuffInterval q' sq' bv' (-(n + k)) :=
        (P.exists_mem_cuffSide_sourceMap_iff (g_ref * P.glueElt q su) q' sq' bv' (-(n + k)) w').1
          ⟨xv, hxv, hγv_eq ▸ hsm_w'⟩
      have hw'_dist : |w' - w₀'| < δ_w' := by
        have h1 : dist (geodesicLine (P.axis q' sq') w') (geodesicLine (P.axis q' sq') w₀') =
            dist (P.sourceMap
              ⟨g_ref * (P.gen q su) ^ n * (P.cuffBase q su bu)⁻¹, q, bu, xu⟩) z := by
          rw [hsm_uv, hsm_w', hz_ref', dist_smul]
        rw [(isometry_geodesicLine (P.axis q' sq')).dist_eq, Real.dist_eq] at h1
        linarith
      exact ⟨-(n + k), bv', hmarg_w' bv' (-(n + k)) w' hw'_dist hw'_int, by simp [hγv_eq, q', sq']⟩
    have hstep' : P.TileStep u v ∨
        (∃ k₀ : Fin 3, (u.2.2.2 : ℍ) ∈ (P.hex u.2.1).side (seamSide k₀) ∧
          u.2.2.1 = true ∧ u.1 = v.1 * P.seamShift v.2.1 k₀ ∧
          v.2.1 = u.2.1 ∧ v.2.2.1 = false) := by
      rcases hstep with h | h
      · exact Or.inl h
      · cases h with
        | seam1 γ₁ p₁ x₁ hx₁ => exact Or.inr ⟨0, by simpa using hx₁, rfl, by simp, rfl, rfl⟩
        | seam3 γ₁ p₁ x₁ hx₁ => exact Or.inr ⟨1, by simpa using hx₁, rfl, rfl, rfl, rfl⟩
        | seam5 γ₁ p₁ x₁ hx₁ => exact Or.inr ⟨2, by simpa using hx₁, rfl, rfl, rfl, rfl⟩
        | cuff γ₁ γ₂ p₁ s₁ b₁ b₂ x₁ x₂ hx₁ hx₂ n hγ hmap =>
          exact Or.inl (P.tileStep_cuff_symm hx₁ hx₂ n hγ hmap)
    rcases hstep' with h | ⟨k₀, hu_s, hbu, hγu, hv_p, hbv⟩
    · cases h with
      | seam1 γ₁ p₁ x₁ hx₁ =>
        rcases huS with hL | hR
        · exact Or.inl (hseam_side _ _ g₀ p s u₀ (Or.inl hL) hud_side hz_eq hL 0
            ⟨by simpa using hx₁, Or.inl ⟨rfl, by simp, rfl, rfl⟩⟩)
        · exact Or.inr (hseam_side _ _ (g₀ * P.glueElt p s) p' s' u₀' (Or.inr hR) hud_side hz_eq'
            hR 0 ⟨by simpa using hx₁, Or.inl ⟨rfl, by simp, rfl, rfl⟩⟩)
      | seam3 γ₁ p₁ x₁ hx₁ =>
        rcases huS with hL | hR
        · exact Or.inl (hseam_side _ _ g₀ p s u₀ (Or.inl hL) hud_side hz_eq hL 1
            ⟨by simpa using hx₁, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
        · exact Or.inr (hseam_side _ _ (g₀ * P.glueElt p s) p' s' u₀' (Or.inr hR) hud_side hz_eq'
            hR 1 ⟨by simpa using hx₁, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
      | seam5 γ₁ p₁ x₁ hx₁ =>
        rcases huS with hL | hR
        · exact Or.inl (hseam_side _ _ g₀ p s u₀ (Or.inl hL) hud_side hz_eq hL 2
            ⟨by simpa using hx₁, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
        · exact Or.inr (hseam_side _ _ (g₀ * P.glueElt p s) p' s' u₀' (Or.inr hR) hud_side hz_eq'
            hR 2 ⟨by simpa using hx₁, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
      | cuff γ₁ γ₂ p₁ s₁ b₁ b₂ x₁ x₂ hx₁ hx₂ k hγ hmap =>
        rcases huS with hL | hR
        · exact Or.inr (hcuff_cross _ _ g₀ p s u₀ u₀' δ_R (Or.inl hL) hud_side hmarg_R hz_eq
            hz_eq' hud_R hL s₁ k hx₁ rfl hx₂ hγ hmap)
        · have hz_back : z = ((g₀ * P.glueElt p s * P.glueElt p' s' : Γ) : PSL(2, ℝ)) •
              geodesicLine (P.axis (P.partner p' s') (P.partnerSlot p' s')) u₀ := by
            rw [P.partner_partner, P.partnerSlot_partner, P.glueElt_partner, mul_assoc,
              mul_inv_cancel, mul_one]
            exact hz_eq
          have hmarg_L' : ∀ b' m' w', |w' - u₀| < δ_L →
              w' ∈ P.cuffInterval (P.partner p' s') (P.partnerSlot p' s') b' m' →
              u₀ ∈ P.cuffInterval (P.partner p' s') (P.partnerSlot p' s') b' m' := by
            rw [P.partner_partner, P.partnerSlot_partner]; exact hmarg_L
          have hres := hcuff_cross _ _ (g₀ * P.glueElt p s) p' s' u₀' u₀ δ_L (Or.inr hR) hud_side
            hmarg_L' hz_eq' hz_back hud_L hR s₁ k hx₁ rfl hx₂ hγ hmap
          rw [P.partner_partner, P.partnerSlot_partner, P.glueElt_partner, mul_assoc g₀,
            mul_inv_cancel, mul_one] at hres
          exact Or.inl hres
    · rcases huS with hL | hR
      · exact Or.inl (hseam_side u v g₀ p s u₀ (Or.inl hL) hud_side hz_eq hL k₀
          ⟨hu_s, Or.inr ⟨hbu, hγu, hv_p, hbv⟩⟩)
      · exact Or.inr (hseam_side u v (g₀ * P.glueElt p s) p' s' u₀' (Or.inr hR) hud_side hz_eq' hR
          k₀ ⟨hu_s, Or.inr ⟨hbu, hγu, hv_p, hbv⟩⟩)
  have hEq := P.starTiles_eq_of_saturated hSsub hmem_self hr hclosed
  exact ⟨u₀, u₀', hz_eq, hz_eq', hEq, r, hr, by simpa [hEq] using hclosed⟩

/-! ### 3. Saturated open star balls and `T2Space P.GluedSpace` -/

/-- **Master local-star theorem**: for every tile point `t : P.Tile`, `P.starTiles t` is finite,
and there exists `r > 0` such that any `TileStep` (in either direction) starting from `u` with
`P.tileIdx u ∈ P.starTiles t` and `dist (P.sourceMap u) (P.sourceMap t) < r` stays inside
`P.starTiles t`. -/
theorem exists_star_ball_saturated (t : P.Tile) :
    (P.starTiles t).Finite ∧
    ∃ r : ℝ, 0 < r ∧ ∀ u v : P.Tile,
      P.tileIdx u ∈ P.starTiles t →
      dist (P.sourceMap u) (P.sourceMap t) < r →
      (P.TileStep u v ∨ P.TileStep v u) → P.tileIdx v ∈ P.starTiles t := by
  rcases t with ⟨γ, p, b, x⟩
  by_cases hcuff : ∃ s : Fin 3, (x : ℍ) ∈ (P.hex p).side (cuffSide s)
  · obtain ⟨s, hcs⟩ := hcuff
    obtain ⟨u₀, u₀', _, _, hEq, hsat⟩ := P.starTiles_cuff γ p b x s hcs
    exact ⟨hEq ▸ (P.finite_cuffSideStar _ p s u₀).union
      (P.finite_cuffSideStar _ _ _ u₀'), hsat⟩
  · rcases mem_carrier_six_trichotomy (P.hex p) x.property with hint | ⟨s, hcs⟩ | ⟨k, hss⟩
    · obtain ⟨hEq, hsat⟩ := P.starTiles_interior γ p b x hint
      exact ⟨hEq ▸ Set.finite_singleton _, hsat⟩
    · exact absurd ⟨s, hcs⟩ hcuff
    · obtain ⟨hEq, hsat⟩ := P.starTiles_seam_only γ p b x k hss hcuff
      exact ⟨hEq ▸ (Set.finite_singleton _).union (Set.finite_singleton _), hsat⟩

/-- `P.starTiles t` is finite for every tile point `t : P.Tile`. -/
theorem finite_starTiles (t : P.Tile) : (P.starTiles t).Finite :=
  (P.exists_star_ball_saturated t).1

/-- The open star ball `P.starBall t r` in `P.GluedSpace`. -/
def starBall (t : P.Tile) (r : ℝ) : Set P.GluedSpace :=
  P.mkGlued '' {u : P.Tile | P.tileIdx u ∈ P.starTiles t ∧
    dist (P.sourceMap u) (P.sourceMap t) < r}

/-- The closed star ball `P.closedStarBall t r` in `P.GluedSpace`. -/
def closedStarBall (t : P.Tile) (r : ℝ) : Set P.GluedSpace :=
  P.mkGlued '' {u : P.Tile | P.tileIdx u ∈ P.starTiles t ∧
    dist (P.sourceMap u) (P.sourceMap t) ≤ r}

/-- Unfolding lemma for `PantsDecomposition.starBall`. -/
theorem mem_starBall_iff (t : P.Tile) (r : ℝ) (q : P.GluedSpace) :
    q ∈ P.starBall t r ↔ ∃ u : P.Tile,
      P.tileIdx u ∈ P.starTiles t ∧ dist (P.sourceMap u) (P.sourceMap t) < r ∧
      P.mkGlued u = q := by
  simp [starBall, and_assoc]

/-- Unfolding lemma for `PantsDecomposition.closedStarBall`. -/
theorem mem_closedStarBall_iff (t : P.Tile) (r : ℝ) (q : P.GluedSpace) :
    q ∈ P.closedStarBall t r ↔ ∃ u : P.Tile,
      P.tileIdx u ∈ P.starTiles t ∧ dist (P.sourceMap u) (P.sourceMap t) ≤ r ∧
      P.mkGlued u = q := by
  simp [closedStarBall, and_assoc]

/-- Every `closedStarBall t r` is compact in `P.GluedSpace`. -/
theorem isCompact_closedStarBall (t : P.Tile) (r : ℝ) : IsCompact (P.closedStarBall t r) := by
  have hfin := P.finite_starTiles t
  have hunion : P.closedStarBall t r =
      ⋃ idx ∈ P.starTiles t,
        (fun x : (P.hex idx.2.1).carrier ↦ P.mkGlued ⟨idx.1, idx.2.1, idx.2.2, x⟩) ''
          {x : (P.hex idx.2.1).carrier |
            dist (P.sourceMap ⟨idx.1, idx.2.1, idx.2.2, x⟩) (P.sourceMap t) ≤ r} := by
    ext q; constructor
    · rintro ⟨⟨γu, pu, bu, xu⟩, ⟨huS, hud⟩, rfl⟩
      exact Set.mem_biUnion huS ⟨xu, hud, rfl⟩
    · intro hq
      obtain ⟨idx, hidx, x', hx', rfl⟩ := Set.mem_iUnion₂.1 hq
      exact ⟨⟨idx.1, idx.2.1, idx.2.2, x'⟩, ⟨hidx, hx'⟩, rfl⟩
  rw [hunion]
  refine hfin.isCompact_biUnion fun idx _ ↦ ?_
  have hcomp_hex : IsCompact (Set.univ : Set (P.hex idx.2.1).carrier) :=
    isCompact_iff_isCompact_univ.1 (P.hex idx.2.1).isCompact_carrier
  have hcl : IsClosed {x : (P.hex idx.2.1).carrier |
      dist (P.sourceMap ⟨idx.1, idx.2.1, idx.2.2, x⟩) (P.sourceMap t) ≤ r} :=
    isClosed_le ((P.continuous_sourceMap_tile idx.1 idx.2.1 idx.2.2).dist continuous_const)
      continuous_const
  have hcont_mk : Continuous (fun x : (P.hex idx.2.1).carrier ↦
      P.mkGlued ⟨idx.1, idx.2.1, idx.2.2, x⟩) :=
    P.continuous_mkGlued.comp
      (continuous_sigmaMk.comp (continuous_sigmaMk.comp (continuous_sigmaMk.comp continuous_id)))
  exact (hcomp_hex.of_isClosed_subset hcl (Set.subset_univ _)).image hcont_mk

/-- For every tile point `t : P.Tile`, there exists `r₀ > 0` such that `P.starBall t r` is an open
neighborhood of `P.mkGlued t` for all `0 < r ≤ r₀`, and its preimage in `P.Tile` is precisely
`{u | tileIdx u ∈ starTiles t ∧ dist (sourceMap u) (sourceMap t) < r}`. -/
theorem exists_isOpen_starBall (t : P.Tile) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      IsOpen (P.starBall t r) ∧
      P.mkGlued t ∈ P.starBall t r ∧
      P.mkGlued ⁻¹' P.starBall t r =
        {u : P.Tile | P.tileIdx u ∈ P.starTiles t ∧ dist (P.sourceMap u) (P.sourceMap t) < r} := by
  obtain ⟨_, r₀, hr₀, hclosed⟩ := P.exists_star_ball_saturated t
  refine ⟨r₀, hr₀, fun r hr hrr₀ ↦ ?_⟩
  let W : Set P.Tile :=
    {u : P.Tile | P.tileIdx u ∈ P.starTiles t ∧ dist (P.sourceMap u) (P.sourceMap t) < r}
  have hW_sat : ∀ u v : P.Tile, P.TileStep u v → (u ∈ W ↔ v ∈ W) := by
    intro u v huv
    have hsm : P.sourceMap u = P.sourceMap v := P.sourceMap_eq_of_tileStep huv
    constructor
    · rintro ⟨huS, hud⟩
      exact ⟨hclosed u v huS (lt_of_lt_of_le hud hrr₀) (Or.inl huv), hsm ▸ hud⟩
    · rintro ⟨hvS, hvd⟩
      exact ⟨hclosed v u hvS (lt_of_lt_of_le hvd hrr₀) (Or.inr huv), hsm.symm ▸ hvd⟩
  have hW_eqv : ∀ u v : P.Tile, P.mkGlued u = P.mkGlued v → (u ∈ W ↔ v ∈ W) := by
    intro u v h
    have heqv := P.mkGlued_eq_iff.1 h
    clear h
    induction heqv with
    | rel a b hab => exact hW_sat a b hab
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hpre : P.mkGlued ⁻¹' P.starBall t r = W := by
    ext u; constructor
    · rintro ⟨v, hvW, hvq⟩; exact (hW_eqv u v hvq.symm).2 hvW
    · intro huW; exact ⟨u, huW, rfl⟩
  have hopen_W : IsOpen W := by
    rw [isOpen_sigma_iff]; intro γ
    rw [isOpen_sigma_iff]; intro p
    rw [isOpen_sigma_iff]; intro b
    change IsOpen {x : (P.hex p).carrier | (⟨γ, p, b, x⟩ : P.Tile) ∈ W}
    by_cases hmem : (γ, p, b) ∈ P.starTiles t
    · have heq : {x : (P.hex p).carrier | (⟨γ, p, b, x⟩ : P.Tile) ∈ W} =
          {x : (P.hex p).carrier | dist (P.sourceMap ⟨γ, p, b, x⟩) (P.sourceMap t) < r} := by
        ext x; simp [W, hmem]
      rw [heq]
      exact isOpen_lt ((P.continuous_sourceMap_tile γ p b).dist continuous_const) continuous_const
    · have heq : {x : (P.hex p).carrier | (⟨γ, p, b, x⟩ : P.Tile) ∈ W} = ∅ := by
        ext x; simp [W, hmem]
      rw [heq]
      exact isOpen_empty
  have hopen : IsOpen (P.starBall t r) := P.isOpen_gluedSpace_iff.2 (hpre ▸ hopen_W)
  refine ⟨hopen, ⟨t, ⟨P.tileIdx_mem_starTiles t, by simpa using hr⟩, rfl⟩, hpre⟩

/-- `P.GluedSpace` is Hausdorff (`T2Space`). -/
instance t2Space_gluedSpace : T2Space P.GluedSpace := by
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  by_cases hproj : P.sourceProj q₁ ≠ P.sourceProj q₂
  · obtain ⟨U, V, hUo, hVo, h1, h2, hdisj⟩ := t2_separation hproj
    exact ⟨P.sourceProj ⁻¹' U, P.sourceProj ⁻¹' V,
      hUo.preimage P.continuous_sourceProj, hVo.preimage P.continuous_sourceProj,
      h1, h2, hdisj.preimage _⟩
  · push Not at hproj
    have hsep : ∀ (a b : P.GluedSpace), a ≠ b → P.sourceProj a = P.sourceProj b →
        ∃ U V, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V := by
      intro a
      refine P.gluedSpace_ind (motive := fun a ↦ ∀ b, a ≠ b → P.sourceProj a = P.sourceProj b →
        ∃ U V, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧ Disjoint U V) (fun t₁ b ↦ ?_) a
      refine P.gluedSpace_ind (motive := fun b ↦ P.mkGlued t₁ ≠ b →
        P.sourceProj (P.mkGlued t₁) = P.sourceProj b →
        ∃ U V, IsOpen U ∧ IsOpen V ∧ P.mkGlued t₁ ∈ U ∧ b ∈ V ∧ Disjoint U V)
        (fun t₂ hne hproj ↦ ?_) b
      have hsm : P.sourceMap t₁ = P.sourceMap t₂ := by
        simpa [P.sourceProj_mk] using hproj
      have hdisj_star : Disjoint (P.starTiles t₁) (P.starTiles t₂) := by
        rw [Set.disjoint_left]
        intro idx h1 h2
        obtain ⟨x₁, hx₁⟩ := h1
        obtain ⟨x₂, hx₂⟩ := h2
        have hsm1 : P.sourceMap ⟨idx.1, idx.2.1, idx.2.2, x₁⟩ = P.sourceMap t₁ := by
          simpa [sourceProj_mk] using congrArg P.sourceProj hx₁
        have hsm2 : P.sourceMap ⟨idx.1, idx.2.1, idx.2.2, x₂⟩ = P.sourceMap t₂ := by
          simpa [sourceProj_mk] using congrArg P.sourceProj hx₂
        have hx_eq : x₁ = x₂ :=
          P.sourceMap_injective_on_tile idx.1 idx.2.1 idx.2.2 (hsm1.trans (hsm.trans hsm2.symm))
        rw [hx_eq] at hx₁
        exact hne (hx₁.symm.trans hx₂)
      obtain ⟨r₁, hr₁, hopen₁⟩ := P.exists_isOpen_starBall t₁
      obtain ⟨r₂, hr₂, hopen₂⟩ := P.exists_isOpen_starBall t₂
      obtain ⟨hU₁, hm₁, hpre₁⟩ := hopen₁ r₁ hr₁ le_rfl
      obtain ⟨hU₂, hm₂, hpre₂⟩ := hopen₂ r₂ hr₂ le_rfl
      refine ⟨P.starBall t₁ r₁, P.starBall t₂ r₂, hU₁, hU₂, hm₁, hm₂, ?_⟩
      rw [Set.disjoint_left]
      intro q
      refine P.gluedSpace_ind (motive := fun q ↦ q ∈ P.starBall t₁ r₁ → q ∉ P.starBall t₂ r₂)
        (fun u hq1 hq2 ↦ ?_) q
      have hu1 : u ∈ P.mkGlued ⁻¹' P.starBall t₁ r₁ := hq1
      have hu2 : u ∈ P.mkGlued ⁻¹' P.starBall t₂ r₂ := hq2
      rw [hpre₁] at hu1; rw [hpre₂] at hu2
      exact Set.disjoint_left.1 hdisj_star hu1.1 hu2.1
    exact hsep q₁ q₂ hne hproj

end

end PantsDecomposition

end

end TauCeti.UpperHalfPlane

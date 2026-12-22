module

public import PaperLib.Geometry.Convex.Piercing.Defs
public import PaperLib.Geometry.Convex.Transversal.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.Pointwise
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Affine Lines, Line-Piercing Numbers, and Property $T(r)$

Affine-line piercing invariants for finite families of sets in real vector spaces under standard
Lean axioms, bridging `SetFamily` piercing with `Convex.IsLineTransversal` and
`Convex.HasLineTransversal`:
- **Affine lines**: `SetFamily.IsAffineLine`, `SetFamily.isAffineLine_iff_finrank_direction_eq_one`,
  point-direction and two-point span characterizations, and existence in nontrivial spaces.
- **Line piercing and property $T(r)$**: `SetFamily.IsPiercedByLines`,
  `SetFamily.linePiercingNumber`, `SetFamily.HasLineTransversalProperty`, comparison
  $\tau_{\mathrm{line}}(\mathcal{F}) \le \tau(\mathcal{F})$, and equivalences with
  `Convex.IsLineTransversal` and `Convex.HasLineTransversal`.
- **Parallel-line padding and affine invariance**: infinite parallel families of affine lines when
  $\dim_{\mathbb{R}} E \ge 2$, indexed `Fin m` and `Fin k` piercing characterizations, and
  invariance under real affine equivalences $E_1 \simeq_{\mathrm{aff}} E_2$.
- **Planar witnesses**: boundary empty-set witness and standard-triangle vertex and edge families
  in `EuclideanSpace ℝ (Fin 2)` separating $T(2)$ from $T(3)$ and $\tau_{\mathrm{line}} = 1$ from
  $\tau = 2$.

## Main declarations

- `SetFamily.IsAffineLine`, `SetFamily.isAffineLine_iff_finrank_direction_eq_one`,
  `SetFamily.IsPiercedByLines`, `SetFamily.linePiercingNumber`,
  `SetFamily.HasLineTransversalProperty`, `SetFamily.isPiercedByLines_one_iff_hasLineTransversal`.
- `SetFamily.exists_infinite_parallel_isAffineLine`, `SetFamily.isPiercedByLines_iff_exists_fin`,
  `SetFamily.isPiercedByLines_mapFamily_affineEquiv_iff`, `SetFamily.planarTriangleVertices`,
  `SetFamily.planarTriangleEdges`, `SetFamily.linePiercingNumber_planarTriangleVertices`,
  `SetFamily.piercingNumber_planarTriangleEdges`.

## References

* Shira Zerbib, *Bounds on piercing and line-piercing numbers in families of convex sets in the
  plane*, arXiv:2303.16240 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Affine Pointwise

namespace SetFamily

/-! ### 1. Affine lines and point-direction characterizations -/

section AffineLines

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An affine subspace `ℓ` of a real vector space `E` is an *affine line* if it is nonempty and
its direction submodule has dimension `1` over `ℝ`. -/
def IsAffineLine (ℓ : AffineSubspace ℝ E) : Prop :=
  (ℓ : Set E).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1

theorem isAffineLine_def (ℓ : AffineSubspace ℝ E) :
    IsAffineLine ℓ = ((ℓ : Set E).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1) := by rfl

@[simp, grind =] theorem isAffineLine_iff {ℓ : AffineSubspace ℝ E} :
    IsAffineLine ℓ ↔ (ℓ : Set E).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1 := by rfl

/-- Every affine line is nonempty as a subset of `E`. -/
theorem IsAffineLine.nonempty {ℓ : AffineSubspace ℝ E} (hℓ : IsAffineLine ℓ) :
    (ℓ : Set E).Nonempty := hℓ.1

/-- Every affine line has a `1`-dimensional direction submodule over `ℝ`. -/
theorem IsAffineLine.finrank_direction {ℓ : AffineSubspace ℝ E} (hℓ : IsAffineLine ℓ) :
    Module.finrank ℝ ℓ.direction = 1 := hℓ.2

/-- An affine subspace `ℓ` is an affine line if and only if `Module.finrank ℝ ℓ.direction = 1`,
since `ℓ = ⊥` would have `0`-dimensional direction. -/
theorem isAffineLine_iff_finrank_direction_eq_one {ℓ : AffineSubspace ℝ E} :
    IsAffineLine ℓ ↔ Module.finrank ℝ ℓ.direction = 1 := by
  rw [isAffineLine_iff]; refine ⟨And.right, fun hdim ↦ ⟨?_, hdim⟩⟩
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, ℓ.coe_eq_bot_iff] at hemp
  rw [hemp, AffineSubspace.direction_bot, finrank_bot] at hdim; omega

/-- `AffineSubspace.mk' p (ℝ ∙ v)` is an affine line whenever `v ≠ 0`. -/
theorem isAffineLine_mk'_span_singleton (p : E) {v : E} (hv : v ≠ 0) :
    IsAffineLine (AffineSubspace.mk' p (ℝ ∙ v)) :=
  ⟨⟨p, AffineSubspace.self_mem_mk' p _⟩, by
    rw [AffineSubspace.direction_mk', finrank_span_singleton hv]⟩

/-- Any translate `w +ᵥ AffineSubspace.mk' p (ℝ ∙ v)` (`v ≠ 0`) is an affine line. -/
theorem isAffineLine_vadd_mk'_span_singleton (w p : E) {v : E} (hv : v ≠ 0) :
    IsAffineLine (w +ᵥ AffineSubspace.mk' p (ℝ ∙ v)) := by
  refine ⟨⟨w +ᵥ p, AffineSubspace.vadd_mem_pointwise_vadd_iff.mpr
    (AffineSubspace.self_mem_mk' p _)⟩, ?_⟩
  rw [AffineSubspace.pointwise_vadd_direction, AffineSubspace.direction_mk',
    finrank_span_singleton hv]

/-- Characterization of `SetFamily.IsAffineLine` as a point-direction line `p + ℝ ∙ v` (`v ≠ 0`). -/
theorem isAffineLine_iff_exists_mk'_span_singleton {ℓ : AffineSubspace ℝ E} :
    IsAffineLine ℓ ↔ ∃ p v : E, v ≠ 0 ∧ ℓ = AffineSubspace.mk' p (ℝ ∙ v) := by
  refine ⟨?_, fun ⟨p, v, hv, h⟩ ↦ h ▸ isAffineLine_mk'_span_singleton p hv⟩
  rintro ⟨⟨p, hp⟩, hdim⟩; obtain ⟨u, hu_ne, hu_span⟩ := finrank_eq_one_iff'.mp hdim
  let v : E := u
  refine ⟨p, v, Subtype.coe_ne_coe.mpr hu_ne, ?_⟩
  have hdir : ℓ.direction = (ℝ ∙ v) := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hu_span ⟨x, hx⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx; exact ℓ.direction.smul_mem c u.property
  exact (AffineSubspace.mk'_eq hp).symm.trans (congrArg (AffineSubspace.mk' p) hdir)

/-- The affine span of two distinct points `p ≠ q` in `E` is an affine line. -/
theorem isAffineLine_affineSpan_pair {p q : E} (hpq : p ≠ q) :
    IsAffineLine (affineSpan ℝ ({p, q} : Set E)) :=
  ⟨⟨p, left_mem_affineSpan_pair ℝ p q⟩, by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]⟩

/-- In any nontrivial real vector space `E`, every point lies on an affine line. -/
theorem exists_isAffineLine_mem [Nontrivial E] (p : E) :
    ∃ ℓ : AffineSubspace ℝ E, IsAffineLine ℓ ∧ p ∈ ℓ :=
  let ⟨v, hv⟩ := exists_ne (0 : E)
  ⟨AffineSubspace.mk' p (ℝ ∙ v), isAffineLine_mk'_span_singleton p hv,
    AffineSubspace.self_mem_mk' p _⟩

/-- When `1 ≤ Module.finrank ℝ E`, every point `p : E` lies on an affine line. -/
theorem exists_isAffineLine_mem_of_one_le_finrank (hdim : 1 ≤ Module.finrank ℝ E) (p : E) :
    ∃ ℓ : AffineSubspace ℝ E, IsAffineLine ℓ ∧ p ∈ ℓ :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  exists_isAffineLine_mem p

end AffineLines

/-! ### 2. Line piercing, property $T(r)$, and bridges to `Convex.HasLineTransversal` -/

section LinePiercingAndTransversals

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite set family `ℱ` in `E` is *pierced by `k` lines* if there exists a `k`-element finite
set `ℒ` of affine lines whose union meets every member of `ℱ`. -/
def IsPiercedByLines (ℱ : Finset (Set E)) (k : ℕ) : Prop :=
  ∃ ℒ : Finset (AffineSubspace ℝ E), ℒ.card = k ∧ (∀ ℓ ∈ ℒ, IsAffineLine ℓ) ∧
    ∀ F ∈ ℱ, (F ∩ ⋃ ℓ ∈ ℒ, (ℓ : Set E)).Nonempty

theorem isPiercedByLines_def (ℱ : Finset (Set E)) (k : ℕ) :
    IsPiercedByLines ℱ k =
      (∃ ℒ : Finset (AffineSubspace ℝ E), ℒ.card = k ∧ (∀ ℓ ∈ ℒ, IsAffineLine ℓ) ∧
        ∀ F ∈ ℱ, (F ∩ ⋃ ℓ ∈ ℒ, (ℓ : Set E)).Nonempty) := by rfl

@[grind =] theorem isPiercedByLines_iff {ℱ : Finset (Set E)} {k : ℕ} :
    IsPiercedByLines ℱ k ↔
      ∃ ℒ : Finset (AffineSubspace ℝ E), ℒ.card = k ∧ (∀ ℓ ∈ ℒ, IsAffineLine ℓ) ∧
        ∀ F ∈ ℱ, (F ∩ ⋃ ℓ ∈ ℒ, (ℓ : Set E)).Nonempty := by rfl

@[simp] theorem isPiercedByLines_zero_iff {ℱ : Finset (Set E)} :
    IsPiercedByLines ℱ 0 ↔ ℱ = ∅ := by
  rw [isPiercedByLines_iff]; refine ⟨?_, fun h ↦ h ▸ ⟨∅, Finset.card_empty, by simp, by simp⟩⟩
  rintro ⟨ℒ, hcard, -, hhit⟩; rw [Finset.card_eq_zero.mp hcard] at hhit
  ext F; simp only [Finset.notMem_empty, iff_false]
  intro hF; obtain ⟨_, -, hx⟩ := hhit F hF; simp at hx

/-- A family containing the empty set cannot be pierced by any number of lines. -/
theorem not_isPiercedByLines_of_empty_mem {ℱ : Finset (Set E)} (hemp : ∅ ∈ ℱ) (k : ℕ) :
    ¬ IsPiercedByLines ℱ k := fun ⟨_, _, _, hhit⟩ ↦ (hhit ∅ hemp).choose_spec.1

/-- Single-line piercing `IsPiercedByLines ℱ 1` holds iff some affine line meets all `F ∈ ℱ`. -/
theorem isPiercedByLines_one_iff_exists_isAffineLine {ℱ : Finset (Set E)} :
    IsPiercedByLines ℱ 1 ↔
      ∃ ℓ : AffineSubspace ℝ E, IsAffineLine ℓ ∧ ∀ F ∈ ℱ, (F ∩ (ℓ : Set E)).Nonempty := by
  rw [isPiercedByLines_iff]; refine ⟨?_, fun ⟨ℓ, hℓ, hhit⟩ ↦
    ⟨{ℓ}, Finset.card_singleton ℓ, fun _ hL ↦ (Finset.mem_singleton.mp hL) ▸ hℓ,
      fun F hF ↦ by simpa using hhit F hF⟩⟩
  rintro ⟨ℒ, hcard, hlines, hhit⟩; obtain ⟨ℓ, rfl⟩ := Finset.card_eq_one.mp hcard
  exact ⟨ℓ, hlines ℓ (Finset.mem_singleton_self ℓ), fun F hF ↦ by simpa using hhit F hF⟩

/-- Every `Convex.IsLineTransversal` is an affine line in the sense of `SetFamily.IsAffineLine`. -/
theorem isAffineLine_of_isLineTransversal {ι : Type*} {F : ι → Set E}
    {ℓ : AffineSubspace ℝ E} (h : Convex.IsLineTransversal F ℓ) : IsAffineLine ℓ :=
  isAffineLine_iff_finrank_direction_eq_one.mpr (Convex.isLineTransversal_iff.mp h).1

/-- Single-line piercing `IsPiercedByLines ℱ 1` is equivalent to the existence of a
`Convex.IsLineTransversal` for the subtype-indexed family `fun S : ℱ ↦ S.1`. -/
theorem isPiercedByLines_one_iff_exists_isLineTransversal {ℱ : Finset (Set E)} :
    IsPiercedByLines ℱ 1 ↔
      ∃ ℓ : AffineSubspace ℝ E, Convex.IsLineTransversal (fun S : ℱ ↦ S.val) ℓ := by
  rw [isPiercedByLines_one_iff_exists_isAffineLine]; refine exists_congr fun ℓ ↦ ?_
  rw [Convex.isLineTransversal_iff, isAffineLine_iff_finrank_direction_eq_one]
  exact and_congr_right' ⟨fun h S ↦ h S.val S.property, fun h F hF ↦ h ⟨F, hF⟩⟩

/-- Bridge between finite set-family `1`-line piercing and `Convex.HasLineTransversal`. -/
theorem isPiercedByLines_one_iff_hasLineTransversal {ℱ : Finset (Set E)} :
    IsPiercedByLines ℱ 1 ↔ Convex.HasLineTransversal (fun S : ℱ ↦ S.val) := by
  rw [isPiercedByLines_one_iff_exists_isLineTransversal, Convex.hasLineTransversal_iff]
  exact exists_congr fun _ ↦ Convex.isLineTransversal_iff

/-- Extended *line-piercing number* of a finite set family `ℱ` in `E`. -/
noncomputable def linePiercingNumber (ℱ : Finset (Set E)) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, n = k ∧ IsPiercedByLines ℱ k }

theorem linePiercingNumber_def (ℱ : Finset (Set E)) :
    linePiercingNumber ℱ = sInf { n : ℕ∞ | ∃ k : ℕ, n = k ∧ IsPiercedByLines ℱ k } := by rfl

/-- Any `k`-line piercing bounds `linePiercingNumber ℱ` from above by `k`. -/
theorem linePiercingNumber_le_of_isPiercedByLines {ℱ : Finset (Set E)} {k : ℕ}
    (h : IsPiercedByLines ℱ k) : linePiercingNumber ℱ ≤ k := sInf_le ⟨k, rfl, h⟩

@[simp] theorem linePiercingNumber_empty : linePiercingNumber (∅ : Finset (Set E)) = 0 := by
  rw [← Nat.cast_zero]
  exact le_antisymm
    (linePiercingNumber_le_of_isPiercedByLines (isPiercedByLines_zero_iff.mpr rfl)) bot_le

/-- In any nontrivial real vector space, the line-piercing number never exceeds the point-piercing
number. -/
theorem linePiercingNumber_le_piercingNumber [Nontrivial E] (ℱ : Finset (Set E)) :
    linePiercingNumber ℱ ≤ piercingNumber ℱ := by
  classical
  by_cases hemp : ∅ ∈ ℱ
  · rw [piercingNumber_eq_top_iff.mpr hemp]; exact le_top
  · rw [← coe_natPiercingNumber hemp]
    obtain ⟨C, -, hcard, hhit⟩ :=
      isPiercedByPoints_iff.mp (isPiercedByPoints_natPiercingNumber hemp)
    choose ℓ hℓ_line hℓ_mem using exists_isAffineLine_mem (E := E)
    let ℒ : Finset (AffineSubspace ℝ E) := C.image ℓ
    have hp : IsPiercedByLines ℱ ℒ.card := by
      refine ⟨ℒ, rfl, fun L hL ↦ ?_, fun F hF ↦ ?_⟩
      · rcases Finset.mem_image.mp hL with ⟨x, -, rfl⟩; exact hℓ_line x
      · obtain ⟨x, hxF, hxC⟩ := hhit F hF
        exact ⟨x, hxF, Set.mem_iUnion₂.mpr
          ⟨ℓ x, Finset.mem_image_of_mem ℓ (Finset.mem_coe.mp hxC), hℓ_mem x⟩⟩
    exact (linePiercingNumber_le_of_isPiercedByLines hp).trans
      (Nat.cast_le.mpr (Finset.card_image_le.trans hcard.le))

/-- In a nontrivial real vector space, `linePiercingNumber ℱ = ⊤` if and only if `∅ ∈ ℱ`. -/
@[simp] theorem linePiercingNumber_eq_top_iff [Nontrivial E] {ℱ : Finset (Set E)} :
    linePiercingNumber ℱ = ⊤ ↔ ∅ ∈ ℱ := by
  refine ⟨fun h ↦ ?_, fun hemp ↦ sInf_eq_top.mpr fun _ ⟨k, _, hk⟩ ↦
    absurd hk (not_isPiercedByLines_of_empty_mem hemp k)⟩
  by_contra hemp
  exact ENat.natCast_ne_top (natPiercingNumber ℱ) (top_unique
    (h ▸ (linePiercingNumber_le_piercingNumber ℱ).trans_eq (coe_natPiercingNumber hemp).symm))

/-- In a nontrivial real vector space, `linePiercingNumber ℱ` is finite if and only if `∅ ∉ ℱ`. -/
theorem linePiercingNumber_ne_top_iff [Nontrivial E] {ℱ : Finset (Set E)} :
    linePiercingNumber ℱ ≠ ⊤ ↔ ∅ ∉ ℱ := linePiercingNumber_eq_top_iff.not

/-- A finite set family `ℱ` in `E` has *property `T(r)`* (`HasLineTransversalProperty r ℱ`) if
every subfamily of `ℱ` of cardinality at most `r` is pierced by a single affine line. -/
def HasLineTransversalProperty (r : ℕ) (ℱ : Finset (Set E)) : Prop :=
  ∀ 𝒢 ⊆ ℱ, 𝒢.card ≤ r → IsPiercedByLines 𝒢 1

theorem hasLineTransversalProperty_def (r : ℕ) (ℱ : Finset (Set E)) :
    HasLineTransversalProperty r ℱ = (∀ 𝒢 ⊆ ℱ, 𝒢.card ≤ r → IsPiercedByLines 𝒢 1) := by rfl

@[grind =] theorem hasLineTransversalProperty_iff {r : ℕ} {ℱ : Finset (Set E)} :
    HasLineTransversalProperty r ℱ ↔ ∀ 𝒢 ⊆ ℱ, 𝒢.card ≤ r → IsPiercedByLines 𝒢 1 := by rfl

@[simp] theorem hasLineTransversalProperty_empty [Nontrivial E] (r : ℕ) :
    HasLineTransversalProperty r (∅ : Finset (Set E)) := by
  rw [hasLineTransversalProperty_iff]; intro 𝒢 h𝒢 _
  rw [Finset.subset_empty.mp h𝒢, isPiercedByLines_one_iff_exists_isAffineLine]
  obtain ⟨ℓ, hℓ, -⟩ := exists_isAffineLine_mem (0 : E); exact ⟨ℓ, hℓ, by simp⟩

/-- Property `T(r)` is hereditary under taking subfamilies. -/
theorem HasLineTransversalProperty.mono_family {r : ℕ} {ℱ₁ ℱ₂ : Finset (Set E)}
    (h : HasLineTransversalProperty r ℱ₂) (hsub : ℱ₁ ⊆ ℱ₂) : HasLineTransversalProperty r ℱ₁ :=
  fun 𝒢 h𝒢 hcard ↦ h 𝒢 (h𝒢.trans hsub) hcard

/-- Property `T(r)` is antitone in the order parameter `r`. -/
theorem HasLineTransversalProperty.anti_order {r₁ r₂ : ℕ} {ℱ : Finset (Set E)}
    (h : HasLineTransversalProperty r₂ ℱ) (hr : r₁ ≤ r₂) : HasLineTransversalProperty r₁ ℱ :=
  fun 𝒢 h𝒢 hcard ↦ h 𝒢 h𝒢 (hcard.trans hr)

/-- Bridge characterizing `SetFamily.HasLineTransversalProperty` via `Convex.HasLineTransversal`. -/
theorem hasLineTransversalProperty_iff_forall_hasLineTransversal {r : ℕ} {ℱ : Finset (Set E)} :
    HasLineTransversalProperty r ℱ ↔
      ∀ 𝒢 ⊆ ℱ, 𝒢.card ≤ r → Convex.HasLineTransversal (fun S : 𝒢 ↦ S.val) := by
  rw [hasLineTransversalProperty_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    isPiercedByLines_one_iff_hasLineTransversal

/-- `ℱ` satisfies `T(|ℱ|)` iff `ℱ` admits a line transversal (`Convex.HasLineTransversal`). -/
theorem hasLineTransversalProperty_card_iff_hasLineTransversal {ℱ : Finset (Set E)} :
    HasLineTransversalProperty ℱ.card ℱ ↔ Convex.HasLineTransversal (fun S : ℱ ↦ S.val) := by
  rw [hasLineTransversalProperty_iff_forall_hasLineTransversal]
  exact ⟨fun h ↦ h ℱ (Finset.Subset.refl ℱ) le_rfl, fun h 𝒢 h𝒢 _ ↦ by
    simpa [Function.comp_def] using
      Convex.HasLineTransversal.comp (fun S : 𝒢 ↦ (⟨S.val, h𝒢 S.property⟩ : ℱ)) h⟩

/-- In a nontrivial real vector space, every finite family of nonempty sets satisfies `T(r)` for
`r ≤ 2` (since any two points lie on an affine line). -/
theorem hasLineTransversalProperty_of_le_two [Nontrivial E] {ℱ : Finset (Set E)}
    (hne : ∀ S ∈ ℱ, S.Nonempty) {r : ℕ} (hr : r ≤ 2) : HasLineTransversalProperty r ℱ := by
  classical
  rw [hasLineTransversalProperty_iff]; intro 𝒢 h𝒢 hcard
  rw [isPiercedByLines_one_iff_exists_isAffineLine]
  have hle2 : 𝒢.card ≤ 2 := hcard.trans hr
  rcases hG : 𝒢.card with _ | _ | m
  · rw [Finset.card_eq_zero.mp hG]; obtain ⟨ℓ, hℓ, -⟩ := exists_isAffineLine_mem (0 : E)
    exact ⟨ℓ, hℓ, by simp⟩
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hG
    obtain ⟨p, hp⟩ := hne A (h𝒢 (Finset.mem_singleton_self A))
    obtain ⟨ℓ, hℓ, hpℓ⟩ := exists_isAffineLine_mem p
    exact ⟨ℓ, hℓ, fun F hF ↦ (Finset.mem_singleton.mp hF) ▸ ⟨p, hp, hpℓ⟩⟩
  · have hm0 : m = 0 := by omega
    subst hm0; obtain ⟨A, B, -, rfl⟩ := Finset.card_eq_two.mp hG
    obtain ⟨p, hp⟩ := hne A (h𝒢 (Finset.mem_insert_self A {B}))
    obtain ⟨q, hq⟩ := hne B (h𝒢 (by simp))
    by_cases hpq : p = q
    · subst hpq; obtain ⟨ℓ, hℓ, hpℓ⟩ := exists_isAffineLine_mem p
      refine ⟨ℓ, hℓ, fun F hF ↦ ?_⟩; rcases Finset.mem_insert.mp hF with rfl | hFB
      · exact ⟨p, hp, hpℓ⟩
      · exact (Finset.mem_singleton.mp hFB) ▸ ⟨p, hq, hpℓ⟩
    · refine ⟨affineSpan ℝ ({p, q} : Set E), isAffineLine_affineSpan_pair hpq, fun F hF ↦ ?_⟩
      rcases Finset.mem_insert.mp hF with rfl | hFB
      · exact ⟨p, hp, left_mem_affineSpan_pair ℝ p q⟩
      · exact (Finset.mem_singleton.mp hFB) ▸ ⟨q, hq, right_mem_affineSpan_pair ℝ p q⟩

/-- In a nontrivial real vector space, every pairwise intersecting finite family of sets satisfies
property `T(r)` for `r ≤ 3` (via `Convex.hasLineTransversal_of_le_three`). -/
theorem hasLineTransversalProperty_of_le_three_of_pairwise_nonempty [Nontrivial E]
    {ℱ : Finset (Set E)} (hinter : ∀ S ∈ ℱ, ∀ S' ∈ ℱ, (S ∩ S').Nonempty)
    {r : ℕ} (hr : r ≤ 3) : HasLineTransversalProperty r ℱ := by
  classical
  rw [hasLineTransversalProperty_iff_forall_hasLineTransversal]; intro 𝒢 h𝒢 hcard
  let e : 𝒢 ≃ Fin 𝒢.card := Finset.equivFin 𝒢
  have hFin : Convex.HasLineTransversal (fun i : Fin 𝒢.card ↦ (e.symm i).val) :=
    Convex.hasLineTransversal_of_le_three (hcard.trans hr) fun i j ↦
      hinter (e.symm i).val (h𝒢 (e.symm i).property) (e.symm j).val (h𝒢 (e.symm j).property)
  simpa [Function.comp_def] using hFin.comp e

end LinePiercingAndTransversals

/-! ### 3. Parallel-line padding and affine-equivalence invariance -/

section PaddingAndAffineInvariance

variable {E E₁ E₂ : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- When `2 ≤ Module.finrank ℝ E`, there exist infinitely many pairwise distinct parallel affine
lines `(m : ℝ) • v₂ +ᵥ AffineSubspace.mk' 0 (ℝ ∙ v₁)`. -/
theorem exists_infinite_parallel_isAffineLine (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ v₁ v₂ : E, v₁ ≠ 0 ∧
      Function.Injective (fun m : ℕ ↦ (m : ℝ) • v₂ +ᵥ AffineSubspace.mk' (0 : E) (ℝ ∙ v₁)) ∧
      ∀ m : ℕ, IsAffineLine ((m : ℝ) • v₂ +ᵥ AffineSubspace.mk' (0 : E) (ℝ ∙ v₁)) := by
  have hfin : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasis ℝ E
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank ℝ E) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let L : ℕ → AffineSubspace ℝ E := fun m ↦
    (m : ℝ) • b i₁ +ᵥ AffineSubspace.mk' (0 : E) (ℝ ∙ b i₀)
  refine ⟨b i₀, b i₁, b.ne_zero i₀, ?_,
    fun m ↦ isAffineLine_vadd_mk'_span_singleton _ 0 (b.ne_zero i₀)⟩
  intro m₁ m₂ (hEq : L m₁ = L m₂)
  have hmem₁ : (m₁ : ℝ) • b i₁ ∈ L m₁ := by
    simpa [L] using AffineSubspace.vadd_mem_pointwise_vadd_iff.mpr
      (AffineSubspace.self_mem_mk' (0 : E) (ℝ ∙ b i₀))
  rw [hEq] at hmem₁
  have hcoe : ((m₁ : ℝ) • b i₁ : E) ∈ ((L m₂ : AffineSubspace ℝ E) : Set E) := hmem₁
  rw [show ((L m₂ : AffineSubspace ℝ E) : Set E) =
      (m₂ : ℝ) • b i₁ +ᵥ (AffineSubspace.mk' (0 : E) (ℝ ∙ b i₀) : Set E) from
    AffineSubspace.coe_pointwise_vadd _ _] at hcoe
  rcases Set.mem_vadd_set.mp hcoe with ⟨z, hz, hzeq⟩
  have hz' : z ∈ (ℝ ∙ b i₀) := by
    have hz_mem : z ∈ AffineSubspace.mk' (0 : E) (ℝ ∙ b i₀) := hz
    rwa [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero] at hz_mem
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz'
  have hrel : c • b i₀ - ((m₁ : ℝ) - (m₂ : ℝ)) • b i₁ = 0 := by
    rw [sub_smul, sub_eq_zero]
    have hadd : (m₂ : ℝ) • b i₁ + c • b i₀ = (m₁ : ℝ) • b i₁ := by simpa [vadd_eq_add] using hzeq
    rw [← hadd]; abel
  have hcoeff : (m₁ : ℝ) - (m₂ : ℝ) = 0 := by
    have hrepr := congrArg (fun x ↦ b.repr x i₁) hrel
    simp only [map_zero, map_sub, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one, FunLike.coe_sub, Pi.sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hi₀₁.symm, FunLike.coe_zero, Pi.zero_apply] at hrepr
    linarith
  exact Nat.cast_injective (sub_eq_zero.mp hcoeff)

/-- When `2 ≤ Module.finrank ℝ E`, the set of affine lines in `E` is infinite. -/
theorem infinite_setOf_isAffineLine (hdim : 2 ≤ Module.finrank ℝ E) :
    { ℓ : AffineSubspace ℝ E | IsAffineLine ℓ }.Infinite := by
  obtain ⟨_, _, -, hinj, hline⟩ := exists_infinite_parallel_isAffineLine hdim
  exact Set.infinite_of_injective_forall_mem hinj hline

private lemma exists_superset_isAffineLine_card_eq (hdim : 2 ≤ Module.finrank ℝ E)
    {ℒ₀ : Finset (AffineSubspace ℝ E)} (hℒ₀ : ∀ ℓ ∈ ℒ₀, IsAffineLine ℓ) {k : ℕ}
    (hle : ℒ₀.card ≤ k) :
    ∃ ℒ : Finset (AffineSubspace ℝ E), ℒ₀ ⊆ ℒ ∧ ℒ.card = k ∧ ∀ ℓ ∈ ℒ, IsAffineLine ℓ := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => exact ⟨ℒ₀, Finset.Subset.refl _, by omega, hℒ₀⟩
  | succ _ ih =>
    obtain ⟨ℒ, hsub, hcard, hlines⟩ := ih
    obtain ⟨ℓ_new, hℓ_line, hℓ_notMem⟩ :=
      ((infinite_setOf_isAffineLine hdim).sdiff ℒ.finite_toSet).nonempty
    have hnot : ℓ_new ∉ ℒ := fun hm ↦ hℓ_notMem (Finset.mem_coe.mpr hm)
    refine ⟨insert ℓ_new ℒ, hsub.trans (Finset.subset_insert _ _),
      by rw [Finset.card_insert_of_notMem hnot, hcard]; omega, fun ℓ hℓ ↦ ?_⟩
    rcases Finset.mem_insert.mp hℓ with rfl | hℓ'
    · exact hℓ_line
    · exact hlines ℓ hℓ'

/-- When `2 ≤ Module.finrank ℝ E`, `ℱ` is pierced by `k` lines iff it is pierced by an indexed
family `ℓ : Fin m → AffineSubspace ℝ E` of at most `k` affine lines (`m ≤ k`). -/
theorem isPiercedByLines_iff_exists_le_fin (hdim : 2 ≤ Module.finrank ℝ E)
    {ℱ : Finset (Set E)} {k : ℕ} :
    IsPiercedByLines ℱ k ↔
      ∃ (m : ℕ) (ℓ : Fin m → AffineSubspace ℝ E), m ≤ k ∧ (∀ i, IsAffineLine (ℓ i)) ∧
        ∀ F ∈ ℱ, (F ∩ ⋃ i, (ℓ i : Set E)).Nonempty := by
  classical
  constructor
  · rintro ⟨ℒ, hcard, hlines, hhit⟩
    let e : Fin k ≃ ℒ := (Finset.equivFinOfCardEq hcard).symm
    refine ⟨k, fun i ↦ (e i).val, le_rfl, fun i ↦ hlines _ (e i).property, fun F hF ↦ ?_⟩
    obtain ⟨x, hxF, hxU⟩ := hhit F hF; rcases Set.mem_iUnion₂.mp hxU with ⟨L, hL, hxL⟩
    exact ⟨x, hxF, Set.mem_iUnion.mpr ⟨e.symm ⟨L, hL⟩, by simpa using hxL⟩⟩
  · rintro ⟨m, ℓ, hmk, hlines, hhit⟩
    rcases Nat.eq_zero_or_pos k with rfl | _
    · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmk
      subst hm0; rw [isPiercedByLines_zero_iff]
      ext F; simp only [Finset.notMem_empty, iff_false]
      intro hF; exact Fin.elim0 (Set.mem_iUnion.mp (hhit F hF).choose_spec.2).choose
    · let ℒ₀ : Finset (AffineSubspace ℝ E) := Finset.univ.image ℓ
      have hℒ₀_card : ℒ₀.card ≤ k := Finset.card_image_le.trans (by simpa using hmk)
      have hℒ₀_lines : ∀ L ∈ ℒ₀, IsAffineLine L := fun L hL ↦ by
        rcases Finset.mem_image.mp hL with ⟨i, -, rfl⟩; exact hlines i
      obtain ⟨ℒ, hsub, hcard, hℒ_lines⟩ :=
        exists_superset_isAffineLine_card_eq hdim hℒ₀_lines hℒ₀_card
      refine ⟨ℒ, hcard, hℒ_lines, fun F hF ↦ ?_⟩
      obtain ⟨x, hxF, hxU⟩ := hhit F hF; rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
      exact ⟨x, hxF, Set.mem_iUnion₂.mpr
        ⟨ℓ i, hsub (Finset.mem_image_of_mem ℓ (Finset.mem_univ i)), hxi⟩⟩

/-- When `2 ≤ Module.finrank ℝ E`, `ℱ` is pierced by `k` lines iff there is an indexed family
`ℓ : Fin k → AffineSubspace ℝ E` of affine lines (allowing duplicates) piercing `ℱ`. -/
theorem isPiercedByLines_iff_exists_fin (hdim : 2 ≤ Module.finrank ℝ E)
    {ℱ : Finset (Set E)} {k : ℕ} :
    IsPiercedByLines ℱ k ↔
      ∃ ℓ : Fin k → AffineSubspace ℝ E, (∀ i, IsAffineLine (ℓ i)) ∧
        ∀ F ∈ ℱ, (F ∩ ⋃ i, (ℓ i : Set E)).Nonempty := by
  classical
  constructor
  · rintro ⟨ℒ, hcard, hlines, hhit⟩
    let e : Fin k ≃ ℒ := (Finset.equivFinOfCardEq hcard).symm
    refine ⟨fun i ↦ (e i).val, fun i ↦ hlines _ (e i).property, fun F hF ↦ ?_⟩
    obtain ⟨x, hxF, hxU⟩ := hhit F hF; rcases Set.mem_iUnion₂.mp hxU with ⟨L, hL, hxL⟩
    exact ⟨x, hxF, Set.mem_iUnion.mpr ⟨e.symm ⟨L, hL⟩, by simpa using hxL⟩⟩
  · rintro ⟨ℓ, hlines, hhit⟩
    exact (isPiercedByLines_iff_exists_le_fin hdim).mpr ⟨k, ℓ, le_rfl, hlines, hhit⟩

/-- Invariance of `SetFamily.HasPQProperty` under any real affine equivalence `E₁ ≃ᵃ[ℝ] E₂`. -/
@[simp] theorem hasPQProperty_mapFamily_affineEquiv_iff (e : E₁ ≃ᵃ[ℝ] E₂)
    {p q : ℕ} {ℱ : Finset (Set E₁)} :
    HasPQProperty p q (mapFamily e ℱ) ↔ HasPQProperty p q ℱ :=
  hasPQProperty_mapFamily_equiv_iff e.toEquiv

private lemma isAffineLine_map_of_affineEquiv (e : E₁ ≃ᵃ[ℝ] E₂) {ℓ : AffineSubspace ℝ E₁}
    (h : IsAffineLine ℓ) : IsAffineLine (ℓ.map e.toAffineMap) := by
  obtain ⟨p, v, hv, rfl⟩ := isAffineLine_iff_exists_mk'_span_singleton.mp h
  refine ⟨⟨e p, AffineSubspace.mem_map.mpr ⟨p, AffineSubspace.self_mem_mk' p _, rfl⟩⟩, ?_⟩
  rw [AffineSubspace.map_direction, AffineSubspace.direction_mk']
  have hv' : e.linear v ≠ 0 := fun h0 ↦ hv (e.linear.injective (h0.trans (map_zero _).symm))
  have hmap : Submodule.map e.toAffineMap.linear (ℝ ∙ v) = (ℝ ∙ e.linear v) := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_span_singleton, AffineEquiv.linear_toAffineMap]
    refine ⟨by rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, (map_smul e.linear c v).symm⟩, ?_⟩
    rintro ⟨c, rfl⟩; exact ⟨c • v, ⟨c, rfl⟩, map_smul e.linear c v⟩
  rw [hmap, finrank_span_singleton hv']

/-- Invariance of `SetFamily.IsAffineLine` under any real affine equivalence `E₁ ≃ᵃ[ℝ] E₂`. -/
theorem isAffineLine_map_affineEquiv_iff (e : E₁ ≃ᵃ[ℝ] E₂) (ℓ : AffineSubspace ℝ E₁) :
    IsAffineLine (ℓ.map e.toAffineMap) ↔ IsAffineLine ℓ := by
  refine ⟨fun h ↦ ?_, isAffineLine_map_of_affineEquiv e⟩
  have h' := isAffineLine_map_of_affineEquiv e.symm h
  have hmap : (ℓ.map e.toAffineMap).map e.symm.toAffineMap = ℓ := by
    ext x; simp [AffineSubspace.mem_map]
  rwa [hmap] at h'

private lemma isPiercedByLines_mapFamily_of_affineEquiv (e : E₁ ≃ᵃ[ℝ] E₂)
    {ℱ : Finset (Set E₁)} {k : ℕ} (h : IsPiercedByLines ℱ k) :
    IsPiercedByLines (mapFamily e ℱ) k := by
  classical
  obtain ⟨ℒ, hcard, hlines, hhit⟩ := h
  let mapL : AffineSubspace ℝ E₁ → AffineSubspace ℝ E₂ := fun ℓ ↦ ℓ.map e.toAffineMap
  have hinj : Function.Injective mapL := fun ℓ₁ ℓ₂ hEq ↦ by
    ext x; have hcoe := congrArg (fun L : AffineSubspace ℝ E₂ ↦ (L : Set E₂)) hEq
    simp only [mapL, AffineSubspace.coe_map] at hcoe
    exact ⟨fun hx ↦ e.injective.mem_set_image.mp (hcoe ▸ Set.mem_image_of_mem e hx),
      fun hx ↦ e.injective.mem_set_image.mp (hcoe.symm ▸ Set.mem_image_of_mem e hx)⟩
  refine ⟨ℒ.image mapL, (Finset.card_image_of_injective ℒ hinj).trans hcard, ?_, ?_⟩
  · intro L hL; rcases Finset.mem_image.mp hL with ⟨ℓ, hℓ, rfl⟩
    exact (isAffineLine_map_affineEquiv_iff e ℓ).mpr (hlines ℓ hℓ)
  · intro T hT; obtain ⟨F, hF, rfl⟩ := mem_mapFamily_iff.mp hT
    obtain ⟨x, hxF, hxU⟩ := hhit F hF; rcases Set.mem_iUnion₂.mp hxU with ⟨ℓ, hℓ, hxℓ⟩
    exact ⟨e x, Set.mem_image_of_mem e hxF, Set.mem_iUnion₂.mpr
      ⟨mapL ℓ, Finset.mem_image_of_mem mapL hℓ, AffineSubspace.mem_map.mpr ⟨x, hxℓ, rfl⟩⟩⟩

/-- Invariance of `SetFamily.IsPiercedByLines` under any real affine equivalence `E₁ ≃ᵃ[ℝ] E₂`. -/
@[simp] theorem isPiercedByLines_mapFamily_affineEquiv_iff (e : E₁ ≃ᵃ[ℝ] E₂)
    {ℱ : Finset (Set E₁)} {k : ℕ} :
    IsPiercedByLines (mapFamily e ℱ) k ↔ IsPiercedByLines ℱ k := by
  refine ⟨fun h ↦ ?_, isPiercedByLines_mapFamily_of_affineEquiv e⟩
  have h' := isPiercedByLines_mapFamily_of_affineEquiv e.symm h
  rwa [mapFamily_comp, show (e.symm : E₂ → E₁) ∘ (e : E₁ → E₂) = id from
    funext e.symm_apply_apply, mapFamily_id] at h'

/-- Invariance of `SetFamily.linePiercingNumber` under any real affine equivalence `E₁ ≃ᵃ[ℝ] E₂`. -/
@[simp] theorem linePiercingNumber_mapFamily_affineEquiv (e : E₁ ≃ᵃ[ℝ] E₂) (ℱ : Finset (Set E₁)) :
    linePiercingNumber (mapFamily e ℱ) = linePiercingNumber ℱ := by
  simp only [linePiercingNumber_def, isPiercedByLines_mapFamily_affineEquiv_iff]

/-- Invariance of `SetFamily.HasLineTransversalProperty` under any real affine equivalence. -/
@[simp] theorem hasLineTransversalProperty_mapFamily_affineEquiv_iff (e : E₁ ≃ᵃ[ℝ] E₂)
    {r : ℕ} {ℱ : Finset (Set E₁)} :
    HasLineTransversalProperty r (mapFamily e ℱ) ↔ HasLineTransversalProperty r ℱ := by
  classical
  constructor
  · intro h 𝒢 h𝒢 hcard
    have hsub : mapFamily e 𝒢 ⊆ mapFamily e ℱ := fun _ hT ↦ by
      obtain ⟨S, hS, rfl⟩ := mem_mapFamily_iff.mp hT; exact mem_mapFamily_iff.mpr ⟨S, h𝒢 hS, rfl⟩
    exact (isPiercedByLines_mapFamily_affineEquiv_iff e).mp
      (h (mapFamily e 𝒢) hsub ((card_mapFamily_le _ _).trans hcard))
  · intro h 𝒢 h𝒢 hcard
    have hsub : mapFamily e.symm 𝒢 ⊆ ℱ := fun _ hS ↦ by
      obtain ⟨T, hT, rfl⟩ := mem_mapFamily_iff.mp hS
      obtain ⟨S₀, hS₀, rfl⟩ := mem_mapFamily_iff.mp (h𝒢 hT)
      simpa [Set.image_image, show (e.symm : E₂ → E₁) ∘ (e : E₁ → E₂) = id from
        funext e.symm_apply_apply] using hS₀
    have hp := (isPiercedByLines_mapFamily_affineEquiv_iff e).mpr
      (h (mapFamily e.symm 𝒢) hsub ((card_mapFamily_le _ _).trans hcard))
    rwa [mapFamily_comp, show (e : E₁ → E₂) ∘ (e.symm : E₂ → E₁) = id from
      funext e.apply_symm_apply, mapFamily_id] at hp

end PaddingAndAffineInvariance

/-! ### 4. Concrete positive and negative witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- The singleton empty-set family `{∅}` in `EuclideanSpace ℝ (Fin 2)` cannot be pierced by `k`
lines for any `k : ℕ`. -/
theorem not_isPiercedByLines_singleton_empty (k : ℕ) :
    ¬ IsPiercedByLines ({∅} : Finset (Set (EuclideanSpace ℝ (Fin 2)))) k :=
  not_isPiercedByLines_of_empty_mem (Finset.mem_singleton_self ∅) k

/-- First standard basis vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarBasisZero : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

theorem planarBasisZero_def : planarBasisZero = EuclideanSpace.single 0 1 := by rfl

@[simp, grind =] theorem planarBasisZero_zero : planarBasisZero 0 = 1 := by simp [planarBasisZero]

@[simp, grind =] theorem planarBasisZero_one : planarBasisZero 1 = 0 := by simp [planarBasisZero]

/-- Second standard basis vector `(0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarBasisOne : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

theorem planarBasisOne_def : planarBasisOne = EuclideanSpace.single 1 1 := by rfl

@[simp, grind =] theorem planarBasisOne_zero : planarBasisOne 0 = 0 := by simp [planarBasisOne]

@[simp, grind =] theorem planarBasisOne_one : planarBasisOne 1 = 1 := by simp [planarBasisOne]

private lemma planarBasisZero_ne_zero : planarBasisZero ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0

private lemma planarBasisOne_ne_zero : planarBasisOne ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp at h1

private lemma planarBasisZero_ne_planarBasisOne : planarBasisZero ≠ planarBasisOne := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp at h0

/-- Three non-collinear compact convex singleton sets `{{0}, {(1, 0)}, {(0, 1)}}` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarTriangleVertices : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact {{0}, {planarBasisZero}, {planarBasisOne}}

theorem planarTriangleVertices_def [DecidableEq (Set (EuclideanSpace ℝ (Fin 2)))] :
    planarTriangleVertices = {{0}, {planarBasisZero}, {planarBasisOne}} := by
  classical ext S; simp [planarTriangleVertices]

@[simp, grind =] theorem mem_planarTriangleVertices_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    S ∈ planarTriangleVertices ↔ S = {0} ∨ S = {planarBasisZero} ∨ S = {planarBasisOne} := by
  classical simp [planarTriangleVertices]

/-- Three pairwise-intersecting compact convex edge segments of the standard right triangle in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarTriangleEdges : Finset (Set (EuclideanSpace ℝ (Fin 2))) := by
  classical exact {segment ℝ 0 planarBasisZero, segment ℝ 0 planarBasisOne,
    segment ℝ planarBasisZero planarBasisOne}

theorem planarTriangleEdges_def [DecidableEq (Set (EuclideanSpace ℝ (Fin 2)))] :
    planarTriangleEdges = {segment ℝ 0 planarBasisZero, segment ℝ 0 planarBasisOne,
      segment ℝ planarBasisZero planarBasisOne} := by
  classical ext S; simp [planarTriangleEdges]

@[simp, grind =] theorem mem_planarTriangleEdges_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    S ∈ planarTriangleEdges ↔
      S = segment ℝ 0 planarBasisZero ∨ S = segment ℝ 0 planarBasisOne ∨
        S = segment ℝ planarBasisZero planarBasisOne := by
  classical simp [planarTriangleEdges]

/-- `planarTriangleVertices` is pierced by `2` lines, not by `1` line, and thus has exact
line-piercing number `2`. -/
theorem linePiercingNumber_planarTriangleVertices :
    IsPiercedByLines planarTriangleVertices 2 ∧
      ¬ IsPiercedByLines planarTriangleVertices 1 ∧
      linePiercingNumber planarTriangleVertices = 2 := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hp2 : IsPiercedByLines planarTriangleVertices 2 := by
    rw [isPiercedByLines_iff_exists_fin hdim]
    let ℓ₀ := AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 2)) (ℝ ∙ planarBasisZero)
    let ℓ₁ := AffineSubspace.mk' (0 : EuclideanSpace ℝ (Fin 2)) (ℝ ∙ planarBasisOne)
    refine ⟨![ℓ₀, ℓ₁], fun i ↦ by
      fin_cases i
      · exact isAffineLine_mk'_span_singleton 0 planarBasisZero_ne_zero
      · exact isAffineLine_mk'_span_singleton 0 planarBasisOne_ne_zero, fun F hF ↦ ?_⟩
    rcases mem_planarTriangleVertices_iff.mp hF with rfl | rfl | rfl
    · exact ⟨0, rfl, Set.mem_iUnion.mpr ⟨0, AffineSubspace.self_mem_mk' 0 _⟩⟩
    · refine ⟨planarBasisZero, rfl, Set.mem_iUnion.mpr ⟨0, ?_⟩⟩
      change planarBasisZero ∈ ℓ₀; rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact Submodule.mem_span_singleton_self _
    · refine ⟨planarBasisOne, rfl, Set.mem_iUnion.mpr ⟨1, ?_⟩⟩
      change planarBasisOne ∈ ℓ₁; rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero]
      exact Submodule.mem_span_singleton_self _
  have hnot1 : ¬ IsPiercedByLines planarTriangleVertices 1 := by
    rintro ⟨ℒ, hcard, hlines, hhit⟩; obtain ⟨ℓ, rfl⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨p, v, -, rfl⟩ :=
      isAffineLine_iff_exists_mk'_span_singleton.mp (hlines ℓ (Finset.mem_singleton_self ℓ))
    have hmem : ∀ q : EuclideanSpace ℝ (Fin 2), {q} ∈ planarTriangleVertices →
        q ∈ AffineSubspace.mk' p (ℝ ∙ v) := fun q hq ↦ by
      obtain ⟨x, hxq, hxℓ⟩ := hhit {q} hq; rw [Set.mem_singleton_iff.mp hxq] at hxℓ; simpa using hxℓ
    have hmem0 := hmem 0 (mem_planarTriangleVertices_iff.mpr (Or.inl rfl))
    have hdirA := AffineSubspace.vsub_mem_direction
      (hmem planarBasisZero (mem_planarTriangleVertices_iff.mpr (Or.inr (Or.inl rfl)))) hmem0
    have hdirB := AffineSubspace.vsub_mem_direction
      (hmem planarBasisOne (mem_planarTriangleVertices_iff.mpr (Or.inr (Or.inr rfl)))) hmem0
    rw [AffineSubspace.direction_mk', vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton] at hdirA hdirB
    obtain ⟨cA, hcA⟩ := hdirA; obtain ⟨cB, hcB⟩ := hdirB
    have hcA_ne : cA ≠ 0 := fun h0 ↦ by
      have hA0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hcA; simp [h0] at hA0
    have hmul : cA * v 1 = 0 := by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hcA
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hcA_ne
    have hB1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hcB; simp [hv1] at hB1
  have hnot0 : ¬ IsPiercedByLines planarTriangleVertices 0 := by
    rw [isPiercedByLines_zero_iff]; intro hEmpty
    exact Finset.notMem_empty _ (hEmpty ▸ mem_planarTriangleVertices_iff.mpr (Or.inl rfl))
  refine ⟨hp2, hnot1, le_antisymm (linePiercingNumber_le_of_isPiercedByLines hp2) ?_⟩
  rw [linePiercingNumber_def]; refine le_csInf ⟨(2 : ℕ), 2, rfl, hp2⟩ ?_; rintro _ ⟨k, rfl, hk⟩
  have hk2 : 2 ≤ k := by by_contra! hlt; interval_cases k <;> [exact hnot0 hk; exact hnot1 hk]
  exact_mod_cast hk2

/-- `planarTriangleVertices` satisfies property `T(2)` and fails property `T(3)`. -/
theorem hasLineTransversalProperty_planarTriangleVertices :
    HasLineTransversalProperty 2 planarTriangleVertices ∧
      ¬ HasLineTransversalProperty 3 planarTriangleVertices := by
  refine ⟨hasLineTransversalProperty_of_le_two (fun S hS ↦ by
    rcases mem_planarTriangleVertices_iff.mp hS with rfl | rfl | rfl <;>
      exact Set.singleton_nonempty _) le_rfl, fun h3 ↦ ?_⟩
  have hcard : planarTriangleVertices.card ≤ 3 := by
    classical dsimp only [planarTriangleVertices]
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  exact linePiercingNumber_planarTriangleVertices.2.1
    (h3 planarTriangleVertices (Finset.Subset.refl _) hcard)

/-- `planarTriangleEdges` consists of compact convex sets with no isolated sets, satisfies the
`(2, 2)` property, is pierced by `1` line, and has exact point-piercing number `2`. -/
theorem piercingNumber_planarTriangleEdges :
    (∀ S ∈ planarTriangleEdges, IsCompact S ∧ Convex ℝ S) ∧
      HasNoIsolatedSets planarTriangleEdges ∧ HasPQProperty 2 2 planarTriangleEdges ∧
      IsPiercedByLines planarTriangleEdges 1 ∧ piercingNumber planarTriangleEdges = 2 := by
  classical
  let E01 := segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) planarBasisZero
  let E02 := segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) planarBasisOne
  let E12 := segment ℝ planarBasisZero planarBasisOne
  have h0_notMem_E12 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ E12 := by
    change (0 : EuclideanSpace ℝ (Fin 2)) ∉ segment ℝ planarBasisZero planarBasisOne
    rw [segment_eq_image]; rintro ⟨t, -, ht⟩
    have ht0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht
    have ht1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ht; simp at ht0 ht1; linarith
  have hdisj_all : E01 ∩ E02 ∩ E12 = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx01, hx02⟩, hx12⟩
    change x ∈ segment ℝ 0 planarBasisZero at hx01; change x ∈ segment ℝ 0 planarBasisOne at hx02
    rw [segment_eq_image] at hx01 hx02; rcases hx01 with ⟨t₁, -, rfl⟩; rcases hx02 with ⟨t₂, -, ht₂⟩
    have hc1 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht₂
    have ht₁0 : t₁ = 0 := by simpa using hc1.symm
    have hzero : ((1 - t₁) • (0 : EuclideanSpace ℝ (Fin 2)) + t₁ • planarBasisZero) = 0 := by
      simp [ht₁0]
    exact h0_notMem_E12 (hzero ▸ hx12)
  have hE01_ne_E02 : E01 ≠ E02 := fun h ↦ by
    have hmem : planarBasisZero ∈ E02 := h ▸ right_mem_segment ℝ 0 planarBasisZero
    change planarBasisZero ∈ segment ℝ 0 planarBasisOne at hmem
    rw [segment_eq_image] at hmem; rcases hmem with ⟨t, -, ht⟩
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ht; simp at h0
  have hE01_ne_E12 : E01 ≠ E12 := fun h ↦ h0_notMem_E12 (h ▸ left_mem_segment ℝ 0 planarBasisZero)
  have hcomp_conv : ∀ S ∈ planarTriangleEdges, IsCompact S ∧ Convex ℝ S := fun S hS ↦ by
    have hc : ∀ a b : EuclideanSpace ℝ (Fin 2), IsCompact (segment ℝ a b) := fun a b ↦ by
      rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
    rcases mem_planarTriangleEdges_iff.mp hS with rfl | rfl | rfl <;>
      exact ⟨hc _ _, convex_segment _ _⟩
  have hinter : ∀ S ∈ planarTriangleEdges, ∀ S' ∈ planarTriangleEdges, (S ∩ S').Nonempty :=
    fun S hS S' hS' ↦ by
      rcases mem_planarTriangleEdges_iff.mp hS with rfl | rfl | rfl <;>
        rcases mem_planarTriangleEdges_iff.mp hS' with rfl | rfl | rfl <;>
        first
        | exact ⟨0, left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
        | exact ⟨planarBasisZero, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
        | exact ⟨planarBasisZero, left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
        | exact ⟨planarBasisZero, left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
        | exact ⟨planarBasisOne, right_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
  have hnoIso : HasNoIsolatedSets planarTriangleEdges := by
    rw [hasNoIsolatedSets_iff]; intro S hS
    rcases mem_planarTriangleEdges_iff.mp hS with rfl | rfl | rfl
    · exact ⟨E02, mem_planarTriangleEdges_iff.mpr (Or.inr (Or.inl rfl)), hE01_ne_E02.symm,
        hinter E01 hS E02 (mem_planarTriangleEdges_iff.mpr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨E01, mem_planarTriangleEdges_iff.mpr (Or.inl rfl), hE01_ne_E02,
        hinter E02 hS E01 (mem_planarTriangleEdges_iff.mpr (Or.inl rfl))⟩
    · exact ⟨E01, mem_planarTriangleEdges_iff.mpr (Or.inl rfl), hE01_ne_E12,
        hinter E12 hS E01 (mem_planarTriangleEdges_iff.mpr (Or.inl rfl))⟩
  have hpq : HasPQProperty 2 2 planarTriangleEdges := by
    rw [hasPQProperty_iff]; intro 𝒢 h𝒢 hcard; obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp hcard
    exact ⟨{A, B}, Finset.Subset.refl _, Finset.card_pair hAB,
      by simpa using hinter A (h𝒢 (Finset.mem_insert_self A {B})) B (h𝒢 (by simp))⟩
  have hline1 : IsPiercedByLines planarTriangleEdges 1 := by
    rw [isPiercedByLines_one_iff_exists_isAffineLine]
    refine ⟨affineSpan ℝ ({planarBasisZero, planarBasisOne} : Set (EuclideanSpace ℝ (Fin 2))),
      isAffineLine_affineSpan_pair planarBasisZero_ne_planarBasisOne, fun F hF ↦ ?_⟩
    rcases mem_planarTriangleEdges_iff.mp hF with rfl | rfl | rfl
    · exact ⟨planarBasisZero, right_mem_segment ℝ _ _, left_mem_affineSpan_pair ℝ _ _⟩
    · exact ⟨planarBasisOne, right_mem_segment ℝ _ _, right_mem_affineSpan_pair ℝ _ _⟩
    · exact ⟨planarBasisZero, left_mem_segment ℝ _ _, left_mem_affineSpan_pair ℝ _ _⟩
  have hpierce_le2 : piercingNumber planarTriangleEdges ≤ (2 : ℕ) := by
    rw [piercingNumber_le_natCast_iff]
    refine ⟨{0, planarBasisZero}, (Finset.card_insert_le _ _).trans (by simp), fun F hF ↦ ?_⟩
    rcases mem_planarTriangleEdges_iff.mp hF with rfl | rfl | rfl <;>
      first
      | exact ⟨0, left_mem_segment ℝ _ _, by simp⟩
      | exact ⟨planarBasisZero, left_mem_segment ℝ _ _, by simp⟩
  have hpierce_not1 : ¬ piercingNumber planarTriangleEdges ≤ (1 : ℕ) := by
    rw [piercingNumber_le_natCast_iff]; rintro ⟨C, hcard, hhit⟩
    obtain ⟨x₁, hx₁E, hx₁C⟩ := hhit E01 (mem_planarTriangleEdges_iff.mpr (Or.inl rfl))
    obtain ⟨x₂, hx₂E, hx₂C⟩ := hhit E02 (mem_planarTriangleEdges_iff.mpr (Or.inr (Or.inl rfl)))
    obtain ⟨x₃, hx₃E, hx₃C⟩ := hhit E12 (mem_planarTriangleEdges_iff.mpr (Or.inr (Or.inr rfl)))
    have hsub := Finset.card_le_one.mp hcard
    have h12 : x₁ = x₂ := hsub x₁ (Finset.mem_coe.mp hx₁C) x₂ (Finset.mem_coe.mp hx₂C)
    have h13 : x₁ = x₃ := hsub x₁ (Finset.mem_coe.mp hx₁C) x₃ (Finset.mem_coe.mp hx₃C)
    have hx_all : x₁ ∈ E01 ∩ E02 ∩ E12 := ⟨⟨hx₁E, h12 ▸ hx₂E⟩, h13 ▸ hx₃E⟩
    rw [hdisj_all] at hx_all; exact hx_all
  refine ⟨hcomp_conv, hnoIso, hpq, hline1, le_antisymm hpierce_le2 ?_⟩
  by_contra! hlt
  have hemp : ∅ ∉ planarTriangleEdges := piercingNumber_ne_top_iff.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hpierce_le2)
  rw [← coe_natPiercingNumber hemp] at hlt hpierce_not1
  have hlt_nat : natPiercingNumber planarTriangleEdges < 2 := by exact_mod_cast hlt
  exact hpierce_not1 (by exact_mod_cast Nat.le_of_lt_succ hlt_nat)

end PlanarWitnesses

end SetFamily

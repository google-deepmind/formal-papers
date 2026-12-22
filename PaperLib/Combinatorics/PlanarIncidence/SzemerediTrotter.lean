module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Szemerédi–Trotter Planar Point–Line Incidence Theorem

Establishes the affine point–line incidence counter `AffineSubspace.pointLineIncidences` and
proves the Szemerédi–Trotter point–line incidence theorem on `EuclideanSpace ℝ (Fin 2)` in Lean with
standard axioms
 via Székely's Crossing Lemma argument built on
`SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber`.

## Main declarations

- **Point–line incidence counting API**: `AffineSubspace.pointLineIncidences`,
  `AffineSubspace.pointLineIncidences_def`, `AffineSubspace.pointLineIncidences_empty_left`,
  `AffineSubspace.pointLineIncidences_empty_right`,
  `AffineSubspace.pointLineIncidences_singleton_left`,
  `AffineSubspace.pointLineIncidences_singleton_right`,
  `AffineSubspace.pointLineIncidences_eq_sum_lines`,
  `AffineSubspace.pointLineIncidences_eq_sum_points`,
  `AffineSubspace.pointLineIncidences_mono`,
  `AffineSubspace.pointLineIncidences_union_left_le`,
  `AffineSubspace.pointLineIncidences_union_right_le`,
  `AffineSubspace.pointLineIncidences_le_card_mul_card`.
- **Affine line uniqueness and inner-product lines**:
  `AffineSubspace.eq_of_mem_of_finrank_direction_eq_one`, `AffineSubspace.innerEqLine`,
  `AffineSubspace.innerEqLine_def`, `AffineSubspace.mem_innerEqLine_iff`,
  `AffineSubspace.innerEqLine_nonempty`, `AffineSubspace.direction_innerEqLine`,
  `AffineSubspace.finrank_direction_innerEqLine`,
  `AffineSubspace.innerEqLine_injective_of_ne_zero`.
- **Szemerédi–Trotter theorem and inner-product corollary (under standard Lean axioms)**:
  `AffineSubspace.pointLineIncidences_le_szemerediTrotter` and
  `AffineSubspace.card_inner_eq_const_le_szemerediTrotter`.
- **Non-vacuity and sharpness witnesses**:
  `AffineSubspace.exists_planar_pointLineIncidences_witness` and
  `AffineSubspace.exists_planar_counterexample_without_finrank_one`.

## References

* Ciprian Demeter, *Sharp $L^6$ Fourier moments and (3,$δ$)-energy estimates for fractal
  measures on the truncated cone in $\R^3$*, arXiv:2610.23679 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace AffineSubspace

open scoped RealInnerProductSpace unitInterval

/-! ### 1. Point–Line Incidence Counting API -/

section IncidenceAPI

variable {k V E : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V E]

/-- Number of incidences between a finite point set `P` and a finite family of affine subspaces
`L`, counting `{(p, ℓ) ∈ P ×ˢ L | p ∈ ℓ}`. -/
noncomputable def pointLineIncidences (P : Finset E) (L : Finset (AffineSubspace k E)) : ℕ := by
  classical exact ((P ×ˢ L).filter fun pl ↦ pl.1 ∈ pl.2).card

/-- Definitional expansion of `AffineSubspace.pointLineIncidences`. -/
theorem pointLineIncidences_def [DecidablePred fun pl : E × AffineSubspace k E ↦ pl.1 ∈ pl.2]
    (P : Finset E) (L : Finset (AffineSubspace k E)) :
    pointLineIncidences P L = ((P ×ˢ L).filter fun pl ↦ pl.1 ∈ pl.2).card := by
  unfold pointLineIncidences; congr 1; ext pl; simp

@[simp, grind =]
theorem pointLineIncidences_empty_left (L : Finset (AffineSubspace k E)) :
    pointLineIncidences (∅ : Finset E) L = 0 := by
  classical simp [pointLineIncidences_def]

@[simp, grind =]
theorem pointLineIncidences_empty_right (P : Finset E) :
    pointLineIncidences P (∅ : Finset (AffineSubspace k E)) = 0 := by
  classical simp [pointLineIncidences_def]

/-- Fiber-sum expansion of `pointLineIncidences` summing over affine subspaces `ℓ ∈ L`. -/
theorem pointLineIncidences_eq_sum_lines (P : Finset E) (L : Finset (AffineSubspace k E))
    [∀ ℓ : AffineSubspace k E, DecidablePred fun p : E ↦ p ∈ ℓ] :
    pointLineIncidences P L = ∑ ℓ ∈ L, (P.filter fun p ↦ p ∈ ℓ).card := by
  classical
  rw [pointLineIncidences_def, Finset.card_filter, Finset.sum_product_right]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Finset.card_filter]

/-- Fiber-sum expansion of `pointLineIncidences` summing over points `p ∈ P`. -/
theorem pointLineIncidences_eq_sum_points (P : Finset E) (L : Finset (AffineSubspace k E))
    [∀ p : E, DecidablePred fun ℓ : AffineSubspace k E ↦ p ∈ ℓ] :
    pointLineIncidences P L = ∑ p ∈ P, (L.filter fun ℓ ↦ p ∈ ℓ).card := by
  classical
  rw [pointLineIncidences_def, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_filter]

@[simp, grind =]
theorem pointLineIncidences_singleton_left (p : E) (L : Finset (AffineSubspace k E))
    [DecidablePred fun ℓ : AffineSubspace k E ↦ p ∈ ℓ] :
    pointLineIncidences {p} L = (L.filter fun ℓ ↦ p ∈ ℓ).card := by
  classical rw [pointLineIncidences_eq_sum_points, Finset.sum_singleton]; congr 1; ext ℓ; simp

@[simp, grind =]
theorem pointLineIncidences_singleton_right (P : Finset E) (ℓ : AffineSubspace k E)
    [DecidablePred fun p : E ↦ p ∈ ℓ] :
    pointLineIncidences P {ℓ} = (P.filter fun p ↦ p ∈ ℓ).card := by
  classical rw [pointLineIncidences_eq_sum_lines, Finset.sum_singleton]; congr 1; ext p; simp

/-- Monotonicity of `pointLineIncidences` in both arguments. -/
theorem pointLineIncidences_mono {P₁ P₂ : Finset E} {L₁ L₂ : Finset (AffineSubspace k E)}
    (hP : P₁ ⊆ P₂) (hL : L₁ ⊆ L₂) :
    pointLineIncidences P₁ L₁ ≤ pointLineIncidences P₂ L₂ := by
  classical
  rw [pointLineIncidences_def, pointLineIncidences_def]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hP hL))

/-- Subadditivity of `pointLineIncidences` under finite unions of point sets. -/
theorem pointLineIncidences_union_left_le [DecidableEq E] (P₁ P₂ : Finset E)
    (L : Finset (AffineSubspace k E)) :
    pointLineIncidences (P₁ ∪ P₂) L ≤
      pointLineIncidences P₁ L + pointLineIncidences P₂ L := by
  classical
  rw [pointLineIncidences_eq_sum_lines, pointLineIncidences_eq_sum_lines,
    pointLineIncidences_eq_sum_lines, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ℓ _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Subadditivity of `pointLineIncidences` under finite unions of line families. -/
theorem pointLineIncidences_union_right_le [DecidableEq (AffineSubspace k E)] (P : Finset E)
    (L₁ L₂ : Finset (AffineSubspace k E)) :
    pointLineIncidences P (L₁ ∪ L₂) ≤
      pointLineIncidences P L₁ + pointLineIncidences P L₂ := by
  classical
  rw [pointLineIncidences_eq_sum_points, pointLineIncidences_eq_sum_points,
    pointLineIncidences_eq_sum_points, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ ↦ by rw [Finset.filter_union]; exact Finset.card_union_le _ _

/-- Trivial product upper bound $I(P, L) \le |P| |L|$. -/
theorem pointLineIncidences_le_card_mul_card (P : Finset E) (L : Finset (AffineSubspace k E)) :
    pointLineIncidences P L ≤ P.card * L.card := by
  classical rw [pointLineIncidences_def, ← Finset.card_product]; exact Finset.card_filter_le _ _

end IncidenceAPI

/-! ### 2. Affine Line Uniqueness and Inner-Product Lines -/

section AffineLines

variable {K V E : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V E]

/-- Two affine lines (`finrank = 1`) sharing two distinct points coincide. -/
theorem eq_of_mem_of_finrank_direction_eq_one {ℓ₁ ℓ₂ : AffineSubspace K E}
    (h₁ : Module.finrank K ℓ₁.direction = 1) (h₂ : Module.finrank K ℓ₂.direction = 1)
    {p q : E} (hpq : p ≠ q) (hp₁ : p ∈ ℓ₁) (hq₁ : q ∈ ℓ₁)
    (hp₂ : p ∈ ℓ₂) (hq₂ : q ∈ ℓ₂) : ℓ₁ = ℓ₂ := by
  have hne : (q -ᵥ p : V) ≠ 0 := vsub_ne_zero.mpr hpq.symm
  have hspan_le : ∀ {ℓ : AffineSubspace K E}, p ∈ ℓ → q ∈ ℓ →
      Submodule.span K {(q -ᵥ p : V)} ≤ ℓ.direction := fun hp hq ↦
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_direction hq hp))
  have hfin_span : Module.finrank K (Submodule.span K {(q -ᵥ p : V)}) = 1 :=
    finrank_span_singleton hne
  have hdir₁ : Submodule.span K {(q -ᵥ p : V)} = ℓ₁.direction := by
    have : FiniteDimensional K ℓ₁.direction := Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq (hspan_le hp₁ hq₁) (hfin_span.trans h₁.symm)
  have hdir₂ : Submodule.span K {(q -ᵥ p : V)} = ℓ₂.direction := by
    have : FiniteDimensional K ℓ₂.direction := Module.finite_of_finrank_pos (by omega)
    exact Submodule.eq_of_le_of_finrank_eq (hspan_le hp₂ hq₂) (hfin_span.trans h₂.symm)
  have hdir : ℓ₁.direction = ℓ₂.direction := hdir₁.symm.trans hdir₂
  have hle : ℓ₁ ≤ ℓ₂ := fun x hx ↦ by
    have hmem : x -ᵥ p ∈ ℓ₂.direction := hdir ▸ vsub_mem_direction hx hp₁
    simpa [vsub_vadd] using vadd_mem_of_mem_direction hmem hp₂
  exact eq_of_direction_eq_of_nonempty_of_le hdir ⟨p, hp₁⟩ hle

end AffineLines

section InnerEqLine

/-- The affine hyperplane `{v | ⟪a, v⟫ = c}` in `EuclideanSpace ℝ (Fin 2)` with normal `a` and
level `c`. When `a ≠ 0`, this is an affine line (`Module.finrank ℝ direction = 1`). -/
noncomputable def innerEqLine (a : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) where
  carrier := {v | ⟪a, v⟫ = c}
  smul_vsub_vadd_mem' t p₁ p₂ p₃ h₁ h₂ h₃ := by
    change ⟪a, t • (p₁ - p₂) + p₃⟫ = c
    rw [inner_add_right, inner_smul_right, inner_sub_right, h₁, h₂, h₃]; ring

/-- Definitional expansion of `AffineSubspace.innerEqLine`. -/
theorem innerEqLine_def (a : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    (innerEqLine a c : Set (EuclideanSpace ℝ (Fin 2))) = {v | ⟪a, v⟫ = c} := rfl

@[simp, grind =]
theorem mem_innerEqLine_iff (a v : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    v ∈ innerEqLine a c ↔ ⟪a, v⟫ = c := Iff.rfl

/-- For `a ≠ 0`, the affine line `innerEqLine a c` is nonempty. -/
theorem innerEqLine_nonempty {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (c : ℝ) :
    ((innerEqLine a c : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  refine ⟨(c / ‖a‖ ^ 2) • a, ?_⟩
  rw [SetLike.mem_coe, mem_innerEqLine_iff, inner_smul_right, real_inner_self_eq_norm_sq]
  exact div_mul_cancel₀ c (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))

/-- The direction of `innerEqLine a c` for `a ≠ 0` is the kernel of `innerSL ℝ a`. -/
theorem direction_innerEqLine {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (c : ℝ) :
    (innerEqLine a c).direction = LinearMap.ker (innerSL ℝ a).toLinearMap := by
  obtain ⟨p₀, hp₀⟩ := innerEqLine_nonempty ha c
  have hp₀' : p₀ ∈ innerEqLine a c := hp₀
  ext v; constructor
  · intro hv
    have hv' : v +ᵥ p₀ ∈ innerEqLine a c := vadd_mem_of_mem_direction hv hp₀'
    rw [mem_innerEqLine_iff] at hp₀' hv'
    change ⟪a, v⟫ = 0
    have hadd : ⟪a, v + p₀⟫ = c := hv'
    rw [inner_add_right, hp₀'] at hadd; linarith
  · intro hv
    have hv0 : ⟪a, v⟫ = 0 := hv
    have hpv : v + p₀ ∈ innerEqLine a c := by
      rw [mem_innerEqLine_iff, inner_add_right, hv0, zero_add]; exact hp₀'
    simpa [vsub_eq_sub] using vsub_mem_direction hpv hp₀'

/-- For `a ≠ 0`, `innerEqLine a c` has one-dimensional direction. -/
theorem finrank_direction_innerEqLine {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (c : ℝ) :
    Module.finrank ℝ (innerEqLine a c).direction = 1 := by
  rw [direction_innerEqLine ha c]
  have htop : LinearMap.range (innerSL ℝ a).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr fun r ↦ ⟨(r / ‖a‖ ^ 2) • a, by
      change ⟪a, (r / ‖a‖ ^ 2) • a⟫ = r
      rw [inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ r (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]⟩
  have hker := LinearMap.finrank_range_add_finrank_ker (innerSL ℝ a).toLinearMap
  rw [htop, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hker; omega

/-- When `c ≠ 0`, distinct nonzero normals define distinct affine lines `innerEqLine a c`. -/
theorem innerEqLine_injective_of_ne_zero {c : ℝ} (hc : c ≠ 0) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : innerEqLine a c = innerEqLine b c) : a = b := by
  have hker : LinearMap.ker (innerSL ℝ a).toLinearMap =
      LinearMap.ker (innerSL ℝ b).toLinearMap := by
    rw [← direction_innerEqLine ha c, ← direction_innerEqLine hb c, h]
  have hnorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  have hmem_a : (c / ‖a‖ ^ 2) • a ∈ innerEqLine a c := by
    rw [mem_innerEqLine_iff, inner_smul_right, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ c hnorm
  have hba_eq : ⟪b, (c / ‖a‖ ^ 2) • a⟫ = c := by
    have hmem_b : (c / ‖a‖ ^ 2) • a ∈ innerEqLine b c := h ▸ hmem_a
    exact hmem_b
  have hba_norm : ⟪b, a⟫ = ‖a‖ ^ 2 := by
    rw [inner_smul_right] at hba_eq
    have h1 : c * (⟪b, a⟫ / ‖a‖ ^ 2) = c := by
      have : c * (⟪b, a⟫ / ‖a‖ ^ 2) = (c / ‖a‖ ^ 2) * ⟪b, a⟫ := by ring
      linarith
    exact ((div_eq_iff hnorm).mp (mul_left_cancel₀ hc (h1.trans (mul_one c).symm))).trans
      (one_mul _)
  have hinner_eq : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪b, v⟫ = ⟪a, v⟫ := fun v ↦ by
    have hv : v - (⟪a, v⟫ / ‖a‖ ^ 2) • a ∈
        LinearMap.ker (innerSL ℝ a).toLinearMap := by
      change ⟪a, v - (⟪a, v⟫ / ‖a‖ ^ 2) • a⟫ = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ hnorm, sub_self]
    have hvb : ⟪b, v - (⟪a, v⟫ / ‖a‖ ^ 2) • a⟫ = 0 := by
      have hv' : v - (⟪a, v⟫ / ‖a‖ ^ 2) • a ∈
          LinearMap.ker (innerSL ℝ b).toLinearMap := hker ▸ hv
      exact hv'
    rw [inner_sub_right, inner_smul_right, hba_norm, div_mul_cancel₀ _ hnorm] at hvb; linarith
  have hzero : ⟪b - a, b - a⟫ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_eq b, hinner_eq a]; ring
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm

end InnerEqLine

/-! ### 3. Székely Crossing-Lemma Construction and Szemerédi–Trotter Theorem -/

section SzemerediTrotter

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def toComplex : E2 →ₗ[ℝ] ℂ where
  toFun x := Complex.equivRealProd.symm (x 0, x 1)
  map_add' x y := by apply Complex.ext <;> simp [Complex.equivRealProd_symm_apply]
  map_smul' r x := by apply Complex.ext <;> simp [Complex.equivRealProd_symm_apply]

private lemma toComplex_injective : Function.Injective toComplex := by
  intro x y h; ext i; fin_cases i
  · simpa [toComplex, Complex.equivRealProd_symm_apply] using congrArg Complex.re h
  · simpa [toComplex, Complex.equivRealProd_symm_apply] using congrArg Complex.im h

private lemma mem_segment_toComplex_image_Ioo_iff (p q : E2) (z : ℂ) :
    z ∈ _root_.Path.segment (toComplex p) (toComplex q) '' Set.Ioo (0 : unitInterval) 1 ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, toComplex ((1 - t) • p + t • q) = z := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t : ℝ), ⟨ht.1, ht.2⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩, ?_⟩
    rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]

private lemma exists_unit_dir_of_finrank_eq_one {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    ∃ u : E2, u ∈ ℓ.direction ∧ ‖u‖ = 1 ∧
      ∀ w ∈ ℓ.direction, ∃ t : ℝ, t • u = w := by
  obtain ⟨v, hv0, hspan⟩ := (finrank_eq_one_iff' (K := ℝ) (V := ℓ.direction)).mp hℓ
  have hnorm_pos : 0 < ‖(v : E2)‖ := norm_pos_iff.mpr fun h ↦ hv0 (Subtype.ext h)
  refine ⟨‖(v : E2)‖⁻¹ • (v : E2), ℓ.direction.smul_mem _ v.property, ?_, fun w hw ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  · obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
    refine ⟨c * ‖(v : E2)‖, ?_⟩
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', mul_one]
    exact congrArg Subtype.val hc

private noncomputable def lineDir (ℓ : AffineSubspace ℝ E2) : E2 :=
  if h : Module.finrank ℝ ℓ.direction = 1 then
    Classical.choose (exists_unit_dir_of_finrank_eq_one h)
  else 0

private lemma norm_lineDir {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) : ‖lineDir ℓ‖ = 1 := by
  simp only [lineDir, hℓ, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unit_dir_of_finrank_eq_one hℓ)).2.1

private lemma lineDir_span {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {w : E2} (hw : w ∈ ℓ.direction) :
    ∃ t : ℝ, t • lineDir ℓ = w := by
  simp only [lineDir, hℓ, ↓reduceDIte]
  exact (Classical.choose_spec (exists_unit_dir_of_finrank_eq_one hℓ)).2.2 w hw

private noncomputable def lineCoord (ℓ : AffineSubspace ℝ E2) (p : E2) : ℝ :=
  ⟪p, lineDir ℓ⟫

private lemma lineCoord_injective_on {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {p q : E2} (hp : p ∈ ℓ) (hq : q ∈ ℓ)
    (heq : lineCoord ℓ p = lineCoord ℓ q) : p = q := by
  obtain ⟨t, ht⟩ := lineDir_span hℓ (vsub_mem_direction hq hp)
  have ht' : t • lineDir ℓ = q - p := ht
  have hinner : lineCoord ℓ q - lineCoord ℓ p = t := by
    rw [lineCoord, lineCoord, ← inner_sub_left, ← ht', inner_smul_left,
      real_inner_self_eq_norm_sq, norm_lineDir hℓ]; simp
  have ht0 : t = 0 := by linarith
  rw [ht0, zero_smul] at ht'
  exact (sub_eq_zero.mp ht'.symm).symm

private noncomputable def sortedOnLine (P : Finset E2) (ℓ : AffineSubspace ℝ E2) : List E2 := by
  classical
  let coords : Finset ℝ := (P.filter fun p ↦ p ∈ ℓ).image (lineCoord ℓ)
  exact coords.sort.map fun r ↦
    if h : ∃ p ∈ P, p ∈ ℓ ∧ lineCoord ℓ p = r then Classical.choose h else 0

private lemma sortedOnLine_spec (P : Finset E2) {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    (∀ p, p ∈ sortedOnLine P ℓ ↔ p ∈ P ∧ p ∈ ℓ) ∧
      (sortedOnLine P ℓ).length =
        (by classical exact (P.filter fun p ↦ p ∈ ℓ).card) ∧
      (sortedOnLine P ℓ).Pairwise (fun p q ↦ lineCoord ℓ p < lineCoord ℓ q) := by
  classical
  let S : Finset E2 := P.filter fun p ↦ p ∈ ℓ
  let coords : Finset ℝ := S.image (lineCoord ℓ)
  let lift : ℝ → E2 := fun r ↦
    if h : ∃ p ∈ P, p ∈ ℓ ∧ lineCoord ℓ p = r then Classical.choose h else 0
  have hcoord_inj : Set.InjOn (lineCoord ℓ) (S : Set E2) := fun p hp q hq h ↦
    lineCoord_injective_on hℓ (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 h
  have hlift_spec : ∀ {r : ℝ}, r ∈ coords →
      lift r ∈ P ∧ lift r ∈ ℓ ∧ lineCoord ℓ (lift r) = r := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have hex : ∃ q ∈ P, q ∈ ℓ ∧ lineCoord ℓ q = lineCoord ℓ p :=
      ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, rfl⟩
    simp only [lift, hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hlift_coord : ∀ {p : E2}, p ∈ S → lift (lineCoord ℓ p) = p := fun hp ↦ by
    have hsp := hlift_spec (Finset.mem_image_of_mem _ hp)
    exact lineCoord_injective_on hℓ hsp.2.1 (Finset.mem_filter.mp hp).2 hsp.2.2
  have hdef : sortedOnLine P ℓ = coords.sort.map lift := rfl
  rw [hdef]
  refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · simp only [List.mem_map, Finset.mem_sort]
    exact ⟨fun ⟨r, hr, h⟩ ↦ h ▸ ⟨(hlift_spec hr).1, (hlift_spec hr).2.1⟩, fun ⟨hpP, hpℓ⟩ ↦
      ⟨lineCoord ℓ p, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hpP, hpℓ⟩),
        hlift_coord (Finset.mem_filter.mpr ⟨hpP, hpℓ⟩)⟩⟩
  · rw [List.length_map, Finset.length_sort, Finset.card_image_of_injOn hcoord_inj]
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {r₁ r₂} hr₁ hr₂ hlt12 ↦ ?_) coords.sortedLT_sort.pairwise
    rw [(hlift_spec (by simpa [Finset.mem_sort] using hr₁)).2.2,
      (hlift_spec (by simpa [Finset.mem_sort] using hr₂)).2.2]
    exact hlt12

private noncomputable def consecEdgeSet (P : Finset E2) (ℓ : AffineSubspace ℝ E2) :
    Set (Sym2 {p : E2 // p ∈ P}) :=
  {e | ∃ (i : ℕ) (hi : i + 1 < (sortedOnLine P ℓ).length),
    let a := (sortedOnLine P ℓ)[i]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnLine P ℓ)[i + 1]'hi
    ∃ (ha : a ∈ P) (hb : b ∈ P), e = s(⟨a, ha⟩, ⟨b, hb⟩)}

private lemma consecEdgeSet_endpoints_mem {P : Finset E2} {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {u v : {p : E2 // p ∈ P}}
    (he : s(u, v) ∈ consecEdgeSet P ℓ) :
    u.val ∈ ℓ ∧ v.val ∈ ℓ ∧ u ≠ v ∧
      ∀ w : {p : E2 // p ∈ P}, w.val ∈ ℓ →
        ¬ (min (lineCoord ℓ u.val) (lineCoord ℓ v.val) < lineCoord ℓ w.val ∧
            lineCoord ℓ w.val < max (lineCoord ℓ u.val) (lineCoord ℓ v.val)) := by
  obtain ⟨hmem, -, hpw_list⟩ := sortedOnLine_spec P hℓ
  rcases he with ⟨i, hi, _, _, heq⟩
  set L := sortedOnLine P ℓ
  set a := L[i]'(Nat.lt_of_succ_lt hi); set b := L[i + 1]'hi
  have haL : a ∈ ℓ := ((hmem a).mp (List.getElem_mem _)).2
  have hbL : b ∈ ℓ := ((hmem b).mp (List.getElem_mem _)).2
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hab_lt : lineCoord ℓ a < lineCoord ℓ b := hpw i (i + 1) _ hi (Nat.lt_succ_self i)
  have hab_ne : a ≠ b := fun h ↦ ne_of_lt hab_lt (congrArg (lineCoord ℓ) h)
  have hno : ∀ w : {p : E2 // p ∈ P}, w.val ∈ ℓ →
      ¬ (lineCoord ℓ a < lineCoord ℓ w.val ∧ lineCoord ℓ w.val < lineCoord ℓ b) := by
    intro w hw ⟨h1, h2⟩
    obtain ⟨k, hk, hwk⟩ := List.mem_iff_getElem.mp ((hmem w.val).mpr ⟨w.property, hw⟩)
    have hki : i < k := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hwk ▸ h1)
      · exact lt_asymm h1 (hwk ▸ hpw k i hk (Nat.lt_of_succ_lt hi) hlt)
    have hkj : k < i + 1 := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · exact lt_irrefl _ (hwk ▸ h2)
      · exact lt_asymm h2 (hwk ▸ hpw (i + 1) k hi hk hlt)
    omega
  rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hu1 : u.val = a := congrArg Subtype.val hu; have hv1 : v.val = b := congrArg Subtype.val hv
    refine ⟨hu1 ▸ haL, hv1 ▸ hbL,
      fun h ↦ hab_ne (hu1.symm.trans ((congrArg Subtype.val h).trans hv1)), fun w hw ↦ ?_⟩
    rw [hu1, hv1, min_eq_left hab_lt.le, max_eq_right hab_lt.le]; exact hno w hw
  · have hu1 : u.val = b := congrArg Subtype.val hu; have hv1 : v.val = a := congrArg Subtype.val hv
    refine ⟨hu1 ▸ hbL, hv1 ▸ haL,
      fun h ↦ hab_ne (hv1.symm.trans ((congrArg Subtype.val h.symm).trans hu1)), fun w hw ↦ ?_⟩
    rw [hu1, hv1, min_eq_right hab_lt.le, max_eq_left hab_lt.le]; exact hno w hw

private lemma ncard_consecEdgeSet (P : Finset E2) {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) [DecidablePred fun p : E2 ↦ p ∈ ℓ] :
    (consecEdgeSet P ℓ).ncard = (P.filter fun p ↦ p ∈ ℓ).card - 1 := by
  obtain ⟨hmem, hlen, hpw_list⟩ := sortedOnLine_spec P hℓ
  have hlen' : (sortedOnLine P ℓ).length = (P.filter fun p ↦ p ∈ ℓ).card := by
    rw [hlen]; congr 1; ext p; simp
  rw [← hlen']
  let f : Fin ((sortedOnLine P ℓ).length - 1) → Sym2 {p : E2 // p ∈ P} := fun i ↦
    let hi : i.val + 1 < (sortedOnLine P ℓ).length := by omega
    let a := (sortedOnLine P ℓ)[i.val]'(Nat.lt_of_succ_lt hi)
    let b := (sortedOnLine P ℓ)[i.val + 1]'hi
    s(⟨a, ((hmem a).mp (List.getElem_mem _)).1⟩, ⟨b, ((hmem b).mp (List.getElem_mem _)).1⟩)
  have hrange : consecEdgeSet P ℓ = Set.range f := by
    ext e; constructor
    · rintro ⟨i, hi, _, _, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩; exact ⟨i, by omega, _, _, rfl⟩
  have hpw := List.pairwise_iff_getElem.mp hpw_list
  have hfinj : Function.Injective f := by
    intro i j hij
    have hi : i.val + 1 < (sortedOnLine P ℓ).length := by omega
    have hj : j.val + 1 < (sortedOnLine P ℓ).length := by omega
    have h1 := hpw i.val (i.val + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self _)
    have h2 := hpw j.val (j.val + 1) (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self _)
    rcases Sym2.eq_iff.mp hij with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have ha' : (sortedOnLine P ℓ)[i.val]'(Nat.lt_of_succ_lt hi) =
          (sortedOnLine P ℓ)[j.val]'(Nat.lt_of_succ_lt hj) := congrArg Subtype.val ha
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact (ne_of_lt (hpw i.val j.val _ _ hlt) (congrArg (lineCoord ℓ) ha')).elim
      · exact heq
      · exact (ne_of_lt (hpw j.val i.val _ _ hgt) (congrArg (lineCoord ℓ) ha'.symm)).elim
    · have ha' : (sortedOnLine P ℓ)[i.val]'(Nat.lt_of_succ_lt hi) =
          (sortedOnLine P ℓ)[j.val + 1]'hj := congrArg Subtype.val ha
      have hb' : (sortedOnLine P ℓ)[i.val + 1]'hi =
          (sortedOnLine P ℓ)[j.val]'(Nat.lt_of_succ_lt hj) := congrArg Subtype.val hb
      rw [ha', hb'] at h1; exact (lt_asymm h1 h2).elim
  rw [hrange, Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def incidenceGraph (P : Finset E2)
    (L : Finset (AffineSubspace ℝ E2))
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    SimpleGraph {p : E2 // p ∈ P} where
  Adj u v := ∃ ℓ ∈ L, s(u, v) ∈ consecEdgeSet P ℓ
  symm := ⟨fun _ _ ⟨ℓ, hℓ, he⟩ ↦ ⟨ℓ, hℓ, by rwa [Sym2.eq_swap]⟩⟩
  loopless :=
    ⟨fun _ ⟨ℓ, hℓ, he⟩ ↦ (consecEdgeSet_endpoints_mem (hL ℓ hℓ) he).2.2.1 rfl⟩

private lemma incidenceGraph_edgeSet (P : Finset E2) (L : Finset (AffineSubspace ℝ E2))
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    (incidenceGraph P L hL).edgeSet =
      ⋃ ℓ ∈ (L : Set (AffineSubspace ℝ E2)), consecEdgeSet P ℓ := by
  ext e; induction e using Sym2.ind with | _ u v => simp [incidenceGraph]

private lemma consecEdgeSet_disjoint {P : Finset E2} {ℓ₁ ℓ₂ : AffineSubspace ℝ E2}
    (h₁ : Module.finrank ℝ ℓ₁.direction = 1)
    (h₂ : Module.finrank ℝ ℓ₂.direction = 1) (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (consecEdgeSet P ℓ₁) (consecEdgeSet P ℓ₂) := by
  rw [Set.disjoint_left]; intro e he₁ he₂
  induction e using Sym2.ind with | _ u v =>
  obtain ⟨hu₁, hv₁, huv, -⟩ := consecEdgeSet_endpoints_mem h₁ he₁
  obtain ⟨hu₂, hv₂, -, -⟩ := consecEdgeSet_endpoints_mem h₂ he₂
  exact hne (eq_of_mem_of_finrank_direction_eq_one h₁ h₂
    (fun h ↦ huv (Subtype.ext h)) hu₁ hv₁ hu₂ hv₂)

private lemma ncard_edgeSet_incidenceGraph {P : Finset E2} {L : Finset (AffineSubspace ℝ E2)}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    pointLineIncidences P L ≤ (incidenceGraph P L hL).edgeSet.ncard + L.card := by
  classical
  have hsum : (incidenceGraph P L hL).edgeSet.ncard =
      ∑ ℓ ∈ L, (consecEdgeSet P ℓ).ncard := by
    rw [incidenceGraph_edgeSet]
    have hdisj : (L : Set (AffineSubspace ℝ E2)).PairwiseDisjoint (consecEdgeSet P) :=
      fun _ h₁ _ h₂ hne ↦ consecEdgeSet_disjoint (hL _ h₁) (hL _ h₂) hne
    have hfin : ∀ ℓ ∈ L, (consecEdgeSet P ℓ).Finite := fun _ _ ↦ Set.toFinite _
    clear hL
    induction L using Finset.induction_on with
    | empty => simp
    | @insert ℓ L' hnot ih =>
      rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert hnot]
      have hdisj_ins : Disjoint (consecEdgeSet P ℓ)
          (⋃ ℓ' ∈ (L' : Set (AffineSubspace ℝ E2)), consecEdgeSet P ℓ') :=
        Set.disjoint_iUnion₂_right.mpr fun ℓ' hℓ' ↦ hdisj (Finset.mem_insert_self ℓ L')
          (Finset.mem_insert_of_mem hℓ') (fun h ↦ hnot (h ▸ hℓ'))
      rw [Set.ncard_union_eq hdisj_ins (hfin ℓ (Finset.mem_insert_self _ _))
        (Set.Finite.biUnion (Finset.finite_toSet L') fun ℓ' hℓ' ↦
          hfin ℓ' (Finset.mem_insert_of_mem hℓ'))]
      rw [ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
        (fun ℓ' hℓ' ↦ hfin ℓ' (Finset.mem_insert_of_mem hℓ'))]
  rw [pointLineIncidences_eq_sum_lines, hsum, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
  rw [ncard_consecEdgeSet P (hL ℓ hℓ)]; omega

private lemma mem_line_and_coord_of_open_segment {ℓ : AffineSubspace ℝ E2}
    {p q : E2} (hp : p ∈ ℓ) (hq : q ∈ ℓ) (t : ℝ) :
    (1 - t) • p + t • q ∈ ℓ ∧
      lineCoord ℓ ((1 - t) • p + t • q) =
        (1 - t) * lineCoord ℓ p + t * lineCoord ℓ q := by
  have hmem : (1 - t) • p + t • q ∈ ℓ := by
    convert ℓ.smul_vsub_vadd_mem t hq hp hp using 1
    simp only [vsub_eq_sub, vadd_eq_add]; module
  refine ⟨hmem, ?_⟩
  rw [lineCoord, inner_add_left, inner_smul_left, inner_smul_left]; simp [lineCoord]

private lemma open_segment_coord_between {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {p q : E2} (hp : p ∈ ℓ) (hq : q ∈ ℓ)
    (hpq : p ≠ q) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    min (lineCoord ℓ p) (lineCoord ℓ q) < lineCoord ℓ ((1 - t) • p + t • q) ∧
      lineCoord ℓ ((1 - t) • p + t • q) < max (lineCoord ℓ p) (lineCoord ℓ q) := by
  rw [(mem_line_and_coord_of_open_segment hp hq t).2]
  have hne : lineCoord ℓ p ≠ lineCoord ℓ q := fun h ↦
    hpq (lineCoord_injective_on hℓ hp hq h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma disjoint_open_segment_same_line {P : Finset E2} {ℓ : AffineSubspace ℝ E2}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) {u₁ v₁ u₂ v₂ : {p : E2 // p ∈ P}}
    (he₁ : s(u₁, v₁) ∈ consecEdgeSet P ℓ) (he₂ : s(u₂, v₂) ∈ consecEdgeSet P ℓ)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint
      (_root_.Path.segment (toComplex u₁.val) (toComplex v₁.val) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (toComplex u₂.val) (toComplex v₂.val) ''
        Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  rcases (mem_segment_toComplex_image_Ioo_iff u₁.val v₁.val z).mp hz₁ with ⟨s, hs, hzs⟩
  rcases (mem_segment_toComplex_image_Ioo_iff u₂.val v₂.val z).mp hz₂ with ⟨t, ht, hzt⟩
  have hpt : (1 - s) • u₁.val + s • v₁.val = (1 - t) • u₂.val + t • v₂.val :=
    toComplex_injective (hzs.trans hzt.symm)
  obtain ⟨hu₁, hv₁, huv₁, hno₁⟩ := consecEdgeSet_endpoints_mem hℓ he₁
  obtain ⟨hu₂, hv₂, huv₂, hno₂⟩ := consecEdgeSet_endpoints_mem hℓ he₂
  have hm₁ := open_segment_coord_between hℓ hu₁ hv₁ (fun h ↦ huv₁ (Subtype.ext h)) hs
  have hm₂ := open_segment_coord_between hℓ hu₂ hv₂ (fun h ↦ huv₂ (Subtype.ext h)) ht
  rw [hpt] at hm₁
  set c := lineCoord ℓ
  set a₁ := min (c u₁.val) (c v₁.val); set b₁ := max (c u₁.val) (c v₁.val)
  set a₂ := min (c u₂.val) (c v₂.val); set b₂ := max (c u₂.val) (c v₂.val)
  have ha_eq : a₁ = a₂ := by
    have hnot : ∀ {x y : {p : E2 // p ∈ P}}, x.val ∈ ℓ → y.val ∈ ℓ →
        (∀ w : {p : E2 // p ∈ P}, w.val ∈ ℓ → ¬ (min (c x.val) (c y.val) < c w.val ∧
          c w.val < max (c x.val) (c y.val))) →
        ∀ {p q : {p : E2 // p ∈ P}}, p.val ∈ ℓ → q.val ∈ ℓ →
          min (c x.val) (c y.val) < min (c p.val) (c q.val) →
          min (c p.val) (c q.val) < max (c x.val) (c y.val) → False :=
      fun _ _ hno p q hp hq h1 h2 ↦ by
        rcases le_total (c p.val) (c q.val) with h | h
        · rw [min_eq_left h] at h1 h2; exact hno p hp ⟨h1, h2⟩
        · rw [min_eq_right h] at h1 h2; exact hno q hq ⟨h1, h2⟩
    rcases lt_trichotomy a₁ a₂ with hlt | heq | hgt
    · exact (hnot hu₁ hv₁ hno₁ hu₂ hv₂ hlt (lt_trans hm₂.1 hm₁.2)).elim
    · exact heq
    · exact (hnot hu₂ hv₂ hno₂ hu₁ hv₁ hgt (lt_trans hm₁.1 hm₂.2)).elim
  have hb_eq : b₁ = b₂ := by
    have hnot : ∀ {x y : {p : E2 // p ∈ P}}, x.val ∈ ℓ → y.val ∈ ℓ →
        (∀ w : {p : E2 // p ∈ P}, w.val ∈ ℓ → ¬ (min (c x.val) (c y.val) < c w.val ∧
          c w.val < max (c x.val) (c y.val))) →
        ∀ {p q : {p : E2 // p ∈ P}}, p.val ∈ ℓ → q.val ∈ ℓ →
          min (c x.val) (c y.val) < max (c p.val) (c q.val) →
          max (c p.val) (c q.val) < max (c x.val) (c y.val) → False :=
      fun _ _ hno p q hp hq h1 h2 ↦ by
        rcases le_total (c p.val) (c q.val) with h | h
        · rw [max_eq_right h] at h1 h2; exact hno q hq ⟨h1, h2⟩
        · rw [max_eq_left h] at h1 h2; exact hno p hp ⟨h1, h2⟩
    rcases lt_trichotomy b₁ b₂ with hlt | heq | hgt
    · exact (hnot hu₂ hv₂ hno₂ hu₁ hv₁ (lt_trans hm₂.1 hm₁.2) hlt).elim
    · exact heq
    · exact (hnot hu₁ hv₁ hno₁ hu₂ hv₂ (lt_trans hm₁.1 hm₂.2) hgt).elim
  have hmk : ∀ {x y : {p : E2 // p ∈ P}}, x.val ∈ ℓ → y.val ∈ ℓ → c x.val = c y.val → x = y :=
    fun hx hy h ↦ Subtype.ext (lineCoord_injective_on hℓ hx hy h)
  rcases le_total (c u₁.val) (c v₁.val) with h1 | h1 <;>
    rcases le_total (c u₂.val) (c v₂.val) with h2 | h2
  · exact hne (Sym2.eq_iff.mpr (Or.inl
      ⟨hmk hu₁ hu₂ (by simpa [a₁, a₂, min_eq_left h1, min_eq_left h2] using ha_eq),
       hmk hv₁ hv₂ (by simpa [b₁, b₂, max_eq_right h1, max_eq_right h2] using hb_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr
      ⟨hmk hu₁ hv₂ (by simpa [a₁, a₂, min_eq_left h1, min_eq_right h2] using ha_eq),
       hmk hv₁ hu₂ (by simpa [b₁, b₂, max_eq_right h1, max_eq_left h2] using hb_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr
      ⟨hmk hu₁ hv₂ (by simpa [b₁, b₂, max_eq_left h1, max_eq_right h2] using hb_eq),
       hmk hv₁ hu₂ (by simpa [a₁, a₂, min_eq_right h1, min_eq_left h2] using ha_eq)⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inl
      ⟨hmk hu₁ hu₂ (by simpa [b₁, b₂, max_eq_left h1, max_eq_left h2] using hb_eq),
       hmk hv₁ hv₂ (by simpa [a₁, a₂, min_eq_right h1, min_eq_right h2] using ha_eq)⟩))

private lemma isGoodDrawing_incidenceGraph {P : Finset E2} {L : Finset (AffineSubspace ℝ E2)}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    (incidenceGraph P L hL).IsGoodDrawing (fun p ↦ toComplex p.val)
      (fun u v _ ↦ _root_.Path.segment (toComplex u.val) (toComplex v.val)) := by
  have hν : Function.Injective (fun p : {p : E2 // p ∈ P} ↦ toComplex p.val) :=
    toComplex_injective.comp Subtype.val_injective
  refine ⟨hν, fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne), ?_, ?_, ?_⟩
  · intro _ _ _; dsimp only; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v ⟨ℓ, hℓ, he⟩ w hmem
    rcases (mem_segment_toComplex_image_Ioo_iff u.val v.val (toComplex w.val)).mp hmem with
      ⟨t, ht, htw⟩
    have hw_eq : (1 - t) • u.val + t • v.val = w.val := toComplex_injective htw
    obtain ⟨hu, hv, huv, hno⟩ := consecEdgeSet_endpoints_mem (hL ℓ hℓ) he
    have hw_mem : w.val ∈ ℓ := hw_eq ▸ (mem_line_and_coord_of_open_segment hu hv t).1
    exact hno w hw_mem (hw_eq ▸ open_segment_coord_between (hL ℓ hℓ) hu hv
      (fun h ↦ huv (Subtype.ext h)) ht)
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne ⟨w, hw₁, hw₂⟩
    rcases h₁ with ⟨ℓ₁, hℓ₁, he₁⟩; rcases h₂ with ⟨ℓ₂, hℓ₂, he₂⟩
    by_cases heq_ℓ : ℓ₁ = ℓ₂
    · subst heq_ℓ; exact disjoint_open_segment_same_line (hL ℓ₁ hℓ₁) he₁ he₂ hne
    · rw [Set.disjoint_left]; intro z hz₁ hz₂
      rcases (mem_segment_toComplex_image_Ioo_iff u₁.val v₁.val z).mp hz₁ with ⟨s, hs, hzs⟩
      rcases (mem_segment_toComplex_image_Ioo_iff u₂.val v₂.val z).mp hz₂ with ⟨t, ht, hzt⟩
      have hpt : (1 - s) • u₁.val + s • v₁.val = (1 - t) • u₂.val + t • v₂.val :=
        toComplex_injective (hzs.trans hzt.symm)
      obtain ⟨hu₁, hv₁, huv₁, -⟩ := consecEdgeSet_endpoints_mem (hL ℓ₁ hℓ₁) he₁
      obtain ⟨hu₂, hv₂, -, -⟩ := consecEdgeSet_endpoints_mem (hL ℓ₂ hℓ₂) he₂
      have hwℓ₁ : w.val ∈ ℓ₁ := by
        rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> assumption
      have hwℓ₂ : w.val ∈ ℓ₂ := by
        rcases Sym2.mem_iff.mp hw₂ with rfl | rfl <;> assumption
      set x := (1 - s) • u₁.val + s • v₁.val
      have hx₁ : x ∈ ℓ₁ := (mem_line_and_coord_of_open_segment hu₁ hv₁ s).1
      have hx₂ : x ∈ ℓ₂ := hpt ▸ (mem_line_and_coord_of_open_segment hu₂ hv₂ t).1
      have hxw : x ≠ w.val := by
        intro heq
        rcases Sym2.mem_iff.mp hw₁ with hwu | hwv
        · have hsub : s • (v₁.val - u₁.val) = 0 := by
            calc s • (v₁.val - u₁.val) = ((1 - s) • u₁.val + s • v₁.val) - u₁.val := by module
              _ = w.val - u₁.val := by rw [← heq]
              _ = 0 := by rw [hwu, sub_self]
          rcases smul_eq_zero.mp hsub with hs0 | hvu
          · exact ne_of_gt hs.1 hs0
          · exact huv₁ (Subtype.ext (sub_eq_zero.mp hvu).symm)
        · have hsub : (1 - s) • (u₁.val - v₁.val) = 0 := by
            calc (1 - s) • (u₁.val - v₁.val)
                = ((1 - s) • u₁.val + s • v₁.val) - v₁.val := by module
              _ = w.val - v₁.val := by rw [← heq]
              _ = 0 := by rw [hwv, sub_self]
          rcases smul_eq_zero.mp hsub with hs1 | huv
          · linarith [hs.2]
          · exact huv₁ (Subtype.ext (sub_eq_zero.mp huv))
      exact heq_ℓ (eq_of_mem_of_finrank_direction_eq_one (hL ℓ₁ hℓ₁) (hL ℓ₂ hℓ₂)
        hxw hx₁ hwℓ₁ hx₂ hwℓ₂)

private lemma eq_edges_of_same_crossing_lines {P : Finset E2}
    {ℓ₁ ℓ₂ : AffineSubspace ℝ E2} (hf₁ : Module.finrank ℝ ℓ₁.direction = 1)
    (hf₂ : Module.finrank ℝ ℓ₂.direction = 1) (hneℓ : ℓ₁ ≠ ℓ₂)
    {p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : {p : E2 // p ∈ P}} {w₁ w₂ : ℂ}
    (hpq₁ : s(p₁, q₁) ∈ consecEdgeSet P ℓ₁) (hrs₁ : s(r₁, s₁) ∈ consecEdgeSet P ℓ₂)
    (hw₁p : w₁ ∈ _root_.Path.segment (toComplex p₁.val) (toComplex q₁.val) ''
      Set.Ioo (0 : unitInterval) 1)
    (hw₁r : w₁ ∈ _root_.Path.segment (toComplex r₁.val) (toComplex s₁.val) ''
      Set.Ioo (0 : unitInterval) 1)
    (hpq₂ : s(p₂, q₂) ∈ consecEdgeSet P ℓ₁) (hrs₂ : s(r₂, s₂) ∈ consecEdgeSet P ℓ₂)
    (hw₂p : w₂ ∈ _root_.Path.segment (toComplex p₂.val) (toComplex q₂.val) ''
      Set.Ioo (0 : unitInterval) 1)
    (hw₂r : w₂ ∈ _root_.Path.segment (toComplex r₂.val) (toComplex s₂.val) ''
      Set.Ioo (0 : unitInterval) 1) :
    s(p₁, q₁) = s(p₂, q₂) ∧ s(r₁, s₁) = s(r₂, s₂) := by
  rcases (mem_segment_toComplex_image_Ioo_iff p₁.val q₁.val w₁).mp hw₁p with ⟨t₁, _, hw₁_eq⟩
  rcases (mem_segment_toComplex_image_Ioo_iff r₁.val s₁.val w₁).mp hw₁r with ⟨u₁, _, hw₁_eq'⟩
  rcases (mem_segment_toComplex_image_Ioo_iff p₂.val q₂.val w₂).mp hw₂p with ⟨t₂, _, hw₂_eq⟩
  rcases (mem_segment_toComplex_image_Ioo_iff r₂.val s₂.val w₂).mp hw₂r with ⟨u₂, _, hw₂_eq'⟩
  set x₁ := (1 - t₁) • p₁.val + t₁ • q₁.val
  set x₂ := (1 - t₂) • p₂.val + t₂ • q₂.val
  have hx₁_1 : x₁ ∈ ℓ₁ := (mem_line_and_coord_of_open_segment
    (consecEdgeSet_endpoints_mem hf₁ hpq₁).1 (consecEdgeSet_endpoints_mem hf₁ hpq₁).2.1 t₁).1
  have hx₁_2 : x₁ ∈ ℓ₂ := (toComplex_injective (hw₁_eq.trans hw₁_eq'.symm)) ▸
    (mem_line_and_coord_of_open_segment (consecEdgeSet_endpoints_mem hf₂ hrs₁).1
      (consecEdgeSet_endpoints_mem hf₂ hrs₁).2.1 u₁).1
  have hx₂_1 : x₂ ∈ ℓ₁ := (mem_line_and_coord_of_open_segment
    (consecEdgeSet_endpoints_mem hf₁ hpq₂).1 (consecEdgeSet_endpoints_mem hf₁ hpq₂).2.1 t₂).1
  have hx₂_2 : x₂ ∈ ℓ₂ := (toComplex_injective (hw₂_eq.trans hw₂_eq'.symm)) ▸
    (mem_line_and_coord_of_open_segment (consecEdgeSet_endpoints_mem hf₂ hrs₂).1
      (consecEdgeSet_endpoints_mem hf₂ hrs₂).2.1 u₂).1
  have hx_eq : x₁ = x₂ := by
    by_contra hne_x
    exact hneℓ (eq_of_mem_of_finrank_direction_eq_one hf₁ hf₂ hne_x hx₁_1 hx₂_1 hx₁_2 hx₂_2)
  have hw_eq : w₁ = w₂ := hw₁_eq.symm.trans ((congrArg toComplex hx_eq).trans hw₂_eq)
  refine ⟨?_, ?_⟩
  · by_contra hne_e
    exact Set.disjoint_left.mp (disjoint_open_segment_same_line hf₁ hpq₁ hpq₂ hne_e)
      hw₁p (hw_eq ▸ hw₂p)
  · by_contra hne_e
    exact Set.disjoint_left.mp (disjoint_open_segment_same_line hf₂ hrs₁ hrs₂ hne_e)
      hw₁r (hw_eq ▸ hw₂r)

private lemma pairCrossingCount_incidenceGraph_le {P : Finset E2}
    {L : Finset (AffineSubspace ℝ E2)}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    2 * (incidenceGraph P L hL).pairCrossingCount (fun p ↦ toComplex p.val)
      (fun u v _ ↦ _root_.Path.segment (toComplex u.val) (toComplex v.val)) ≤ L.card ^ 2 := by
  classical
  set G := incidenceGraph P L hL
  set ν : {p : E2 // p ∈ P} → ℂ := fun p ↦ toComplex p.val
  set γ : ∀ ⦃u v : {p : E2 // p ∈ P}⦄, G.Adj u v → _root_.Path (ν u) (ν v) :=
    fun u v _ ↦ _root_.Path.segment (ν u) (ν v)
  have hedge_line : ∀ e : Sym2 {p : E2 // p ∈ P}, e ∈ G.edgeSet →
      ∃ ℓ ∈ L, e ∈ consecEdgeSet P ℓ := fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact he
  let edgeLine : Sym2 {p : E2 // p ∈ P} → AffineSubspace ℝ E2 := fun e ↦
    if h : e ∈ G.edgeSet then Classical.choose (hedge_line e h) else ⊥
  have hMem : ∀ {e}, (h : e ∈ G.edgeSet) → edgeLine e ∈ L := fun h ↦ by
    simp only [edgeLine, h, ↓reduceDIte]; exact (Classical.choose_spec (hedge_line _ h)).1
  have hCon : ∀ {e}, (h : e ∈ G.edgeSet) → e ∈ consecEdgeSet P (edgeLine e) := fun h ↦ by
    simp only [edgeLine, h, ↓reduceDIte]; exact (Classical.choose_spec (hedge_line _ h)).2
  set C : Set (Sym2 (Sym2 {p : E2 // p ∈ P})) := {q | G.EdgePairCrosses ν γ q}
  set target : Finset (Sym2 (AffineSubspace ℝ E2)) := (L.offDiag).image fun p ↦ s(p.1, p.2)
  have hmap_mem : ∀ q ∈ C,
      Sym2.map edgeLine q ∈ (target : Set (Sym2 (AffineSubspace ℝ E2))) := by
    rintro q ⟨u₁, v₁, u₂, v₂, h₁, h₂, rfl, hne, z, hz₁, hz₂⟩
    have h₁' : s(u₁, v₁) ∈ G.edgeSet := h₁
    have h₂' : s(u₂, v₂) ∈ G.edgeSet := h₂
    have hℓ₁_mem : edgeLine s(u₁, v₁) ∈ L := hMem h₁'
    have hℓ_ne : edgeLine s(u₁, v₁) ≠ edgeLine s(u₂, v₂) := fun heq ↦
      Set.disjoint_left.mp (disjoint_open_segment_same_line (hL _ hℓ₁_mem)
        (hCon h₁') (heq ▸ hCon h₂') hne) hz₁ hz₂
    simp only [target, Finset.mem_coe, Finset.mem_image, Finset.mem_offDiag, Sym2.map_mk]
    exact ⟨(edgeLine s(u₁, v₁), edgeLine s(u₂, v₂)), ⟨hℓ₁_mem, hMem h₂', hℓ_ne⟩, rfl⟩
  have hmap_inj : Set.InjOn (Sym2.map edgeLine) C := by
    rintro _ ⟨a₁, b₁, c₁, d₁, hab₁, hcd₁, rfl, hne₁, z₁, hz₁a, hz₁c⟩
      _ ⟨a₂, b₂, c₂, d₂, hab₂, hcd₂, rfl, hne₂, z₂, hz₂a, hz₂c⟩ heq
    have hab₁' : s(a₁, b₁) ∈ G.edgeSet := hab₁
    have hcd₁' : s(c₁, d₁) ∈ G.edgeSet := hcd₁
    have hab₂' : s(a₂, b₂) ∈ G.edgeSet := hab₂
    have hcd₂' : s(c₂, d₂) ∈ G.edgeSet := hcd₂
    have hℓab₁ := hMem hab₁'; have hℓcd₁ := hMem hcd₁'
    have hne_ℓ₁ : edgeLine s(a₁, b₁) ≠ edgeLine s(c₁, d₁) := fun h ↦
      Set.disjoint_left.mp (disjoint_open_segment_same_line (hL _ hℓab₁)
        (hCon hab₁') (h ▸ hCon hcd₁') hne₁) hz₁a hz₁c
    simp only [Sym2.map_mk] at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨he₁, he₂⟩ :=
        eq_edges_of_same_crossing_lines (hL _ hℓab₁) (hL _ hℓcd₁) hne_ℓ₁
          (hCon hab₁') (hCon hcd₁') hz₁a hz₁c
          (h1 ▸ hCon hab₂') (h2 ▸ hCon hcd₂') hz₂a hz₂c
      rw [he₁, he₂]
    · obtain ⟨he₁, he₂⟩ :=
        eq_edges_of_same_crossing_lines (hL _ hℓab₁) (hL _ hℓcd₁) hne_ℓ₁
          (hCon hab₁') (hCon hcd₁') hz₁a hz₁c
          (h1 ▸ hCon hcd₂') (h2 ▸ hCon hab₂') hz₂c hz₂a
      rw [he₁, he₂, Sym2.eq_swap]
  have hC_le : C.ncard ≤ target.card := by
    rw [← Set.ncard_coe_finset, ← hmap_inj.ncard_image]
    exact Set.ncard_le_ncard (Set.image_subset_iff.mpr hmap_mem) (Finset.finite_toSet target)
  have htarget_card : 2 * target.card ≤ L.offDiag.card := by
    have hfib : ∑ e ∈ target, (L.offDiag.filter fun p ↦ s(p.1, p.2) = e).card =
        L.offDiag.card :=
      (Finset.sum_card_fiberwise_eq_card_filter _ _ _).trans (by
        rw [Finset.filter_true_of_mem]
        intro p hp; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    rw [← hfib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨⟨ℓ₁, ℓ₂⟩, hp, rfl⟩ := Finset.mem_image.mp he
    have hne : ℓ₁ ≠ ℓ₂ := (Finset.mem_offDiag.mp hp).2.2
    have hsub : ({(ℓ₁, ℓ₂), (ℓ₂, ℓ₁)} : Finset _) ⊆
        L.offDiag.filter fun p ↦ s(p.1, p.2) = s(ℓ₁, ℓ₂) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hp, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨(Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).1, hne.symm⟩,
          Sym2.eq_swap⟩
    have hpair : ({(ℓ₁, ℓ₂), (ℓ₂, ℓ₁)} : Finset _).card = 2 :=
      Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))
    calc 2 = ({(ℓ₁, ℓ₂), (ℓ₂, ℓ₁)} : Finset _).card := hpair.symm
      _ ≤ (L.offDiag.filter fun p ↦ s(p.1, p.2) = s(ℓ₁, ℓ₂)).card :=
        Finset.card_le_card hsub
  have hoff_le : L.offDiag.card ≤ L.card ^ 2 := by
    rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
  change 2 * C.ncard ≤ L.card ^ 2; omega

/-- **Szemerédi–Trotter Point–Line Incidence Theorem** (standard Lean axioms, via Székely's
Crossing Lemma
proof): for any finite set of points `P` and finite set of distinct affine lines `L`
(`Module.finrank ℝ ℓ.direction = 1`) in `EuclideanSpace ℝ (Fin 2)`,
$$I(P, L) \le 4 |P|^{2/3} |L|^{2/3} + 4 |P| + |L|.$$ -/
theorem pointLineIncidences_le_szemerediTrotter
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) :
    (pointLineIncidences P L : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (L.card : ℝ) := by
  set G := incidenceGraph P L hL
  have hV : Nat.card {p : E2 // p ∈ P} = P.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hI_le : pointLineIncidences P L ≤ G.edgeSet.ncard + L.card :=
    ncard_edgeSet_incidenceGraph hL
  by_cases hsparse : G.edgeSet.ncard < 4 * P.card
  · have hreal : (pointLineIncidences P L : ℝ) ≤ 4 * (P.card : ℝ) + (L.card : ℝ) := by
      exact_mod_cast (show pointLineIncidences P L ≤ 4 * P.card + L.card by omega)
    have hnonneg : 0 ≤ 4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) := by
      positivity
    linarith
  · push Not at hsparse
    have hcross_lemma : G.edgeSet.ncard ^ 3 ≤ 64 * G.pairCrossingNumber * P.card ^ 2 := by
      rw [← hV]
      exact SimpleGraph.ncard_edgeSet_pow_three_le_pairCrossingNumber G (hV.symm ▸ hsparse)
    have hcr_le : 2 * G.pairCrossingNumber ≤ L.card ^ 2 :=
      (Nat.mul_le_mul_left 2 (isGoodDrawing_incidenceGraph hL).pairCrossingNumber_le).trans
        (pairCrossingCount_incidenceGraph_le hL)
    have hcube_nat : G.edgeSet.ncard ^ 3 ≤ 32 * L.card ^ 2 * P.card ^ 2 := by
      have h2 : 2 * G.edgeSet.ncard ^ 3 ≤ 2 * (32 * L.card ^ 2 * P.card ^ 2) := by
        calc 2 * G.edgeSet.ncard ^ 3
            ≤ 2 * (64 * G.pairCrossingNumber * P.card ^ 2) := Nat.mul_le_mul_left 2 hcross_lemma
          _ = 64 * (2 * G.pairCrossingNumber) * P.card ^ 2 := by ring
          _ ≤ 64 * L.card ^ 2 * P.card ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hcr_le)
          _ = 2 * (32 * L.card ^ 2 * P.card ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left h2 (by decide)
    have hcube_real : (G.edgeSet.ncard : ℝ) ^ 3 ≤
        (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 := by
      have h32 : (G.edgeSet.ncard : ℝ) ^ 3 ≤ 32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
        exact_mod_cast hcube_nat
      have hrhs : (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
          64 * (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 := by
        have hP : ((P.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (P.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hL' : ((L.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (L.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [mul_pow, mul_pow, hP, hL']; norm_num
      rw [hrhs]; nlinarith [sq_nonneg (P.card : ℝ), sq_nonneg (L.card : ℝ)]
    have hE_le : (G.edgeSet.ncard : ℝ) ≤
        4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) := by
      by_contra hgt; push Not at hgt
      have : (4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 <
          (G.edgeSet.ncard : ℝ) ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
      linarith
    have hI_real : (pointLineIncidences P L : ℝ) ≤ (G.edgeSet.ncard : ℝ) + (L.card : ℝ) := by
      exact_mod_cast hI_le
    linarith [show (0 : ℝ) ≤ 4 * (P.card : ℝ) by positivity]

/-- **Inner-product corollary of the Szemerédi–Trotter theorem**: for any nonzero level `c ≠ 0`
and finite sets `P, A ⊆ EuclideanSpace ℝ (Fin 2)` with `0 ∉ A`, the number of pairs
`(p, a) ∈ P × A` satisfying `⟪a, p⟫ = c` satisfies
$$|\{(p, a) \in P \times A : \langle a, p \rangle = c\}|
  \le 4 |P|^{2/3} |A|^{2/3} + 4 |P| + |A|.$$ -/
theorem card_inner_eq_const_le_szemerediTrotter
    (P A : Finset (EuclideanSpace ℝ (Fin 2))) {c : ℝ} (hc : c ≠ 0) (hA : ∀ a ∈ A, a ≠ 0) :
    (((P ×ˢ A).filter fun pa ↦ ⟪pa.2, pa.1⟫ = c).card : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (A.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (A.card : ℝ) := by
  classical
  let L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := A.image (innerEqLine · c)
  have hinj : Set.InjOn (innerEqLine · c) (A : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun a ha b hb h ↦ innerEqLine_injective_of_ne_zero hc (hA a ha) (hA b hb) h
  have hL_card : L.card = A.card := Finset.card_image_of_injOn hinj
  have hL_dim : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1 := fun ℓ hℓ ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hℓ
    exact finrank_direction_innerEqLine (hA a ha) c
  have hcount :
      ((P ×ˢ A).filter fun pa ↦ ⟪pa.2, pa.1⟫ = c).card = pointLineIncidences P L := by
    rw [pointLineIncidences_def]
    refine Finset.card_bij (fun pa _ ↦ (pa.1, innerEqLine pa.2 c)) ?_ ?_ ?_
    · intro ⟨p, a⟩ hpa; simp only [Finset.mem_filter, Finset.mem_product] at hpa ⊢
      exact ⟨⟨hpa.1.1, Finset.mem_image_of_mem _ hpa.1.2⟩, hpa.2⟩
    · intro ⟨p₁, a₁⟩ h₁ ⟨p₂, a₂⟩ h₂ hEq
      simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
      have hp : p₁ = p₂ := congrArg Prod.fst hEq
      exact Prod.ext hp (hinj h₁.1.2 h₂.1.2 (congrArg Prod.snd hEq))
    · intro ⟨p, ℓ⟩ hpl
      simp only [Finset.mem_filter, Finset.mem_product, L, Finset.mem_image] at hpl
      obtain ⟨⟨hp, a, ha, rfl⟩, hmem⟩ := hpl
      exact ⟨(p, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, ha⟩, hmem⟩, rfl⟩
  rw [hcount, ← hL_card]
  exact pointLineIncidences_le_szemerediTrotter P L hL_dim

end SzemerediTrotter

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Nontrivial witness on `EuclideanSpace ℝ (Fin 2)`: two distinct points and two distinct affine
lines (`finrank = 1`) realizing `pointLineIncidences P L = 3` and satisfying the hypotheses of
`pointLineIncidences_le_szemerediTrotter`. -/
theorem exists_planar_pointLineIncidences_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
      P.card = 2 ∧ L.card = 2 ∧ (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) ∧
        pointLineIncidences P L = 3 := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun (congrArg WithLp.ofLp h) 1
  have hne_pt : e₀ ≠ e₀ + e₁ := fun h ↦
    he₁ (by simpa using congrArg (fun x ↦ x - e₀) h.symm)
  let ℓ₁ := innerEqLine e₀ 1; let ℓ₂ := innerEqLine e₁ 0
  have h00 : ⟪e₀, e₀⟫ = 1 := by simp [e₀]
  have h01 : ⟪e₀, e₁⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h10 : ⟪e₁, e₀⟫ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have h11 : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
  have hne_line : ℓ₁ ≠ ℓ₂ := fun h ↦ by
    have hmem : e₀ + e₁ ∈ ℓ₁ := by
      rw [mem_innerEqLine_iff, inner_add_right, h00, h01, add_zero]
    rw [h, mem_innerEqLine_iff, inner_add_right, h10, h11, zero_add] at hmem
    norm_num at hmem
  refine ⟨{e₀, e₀ + e₁}, {ℓ₁, ℓ₂}, Finset.card_pair hne_pt,
    Finset.card_pair hne_line, fun ℓ hℓ ↦ ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl
    · exact finrank_direction_innerEqLine he₀ 1
    · exact finrank_direction_innerEqLine he₁ 0
  · rw [pointLineIncidences_eq_sum_lines, Finset.sum_pair hne_line]
    have h1 :
        ({e₀, e₀ + e₁} : Finset _).filter (fun p ↦ p ∈ ℓ₁) = {e₀, e₀ + e₁} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact h00
      · rw [mem_innerEqLine_iff, inner_add_right, h00, h01, add_zero]
    have h2 : ({e₀, e₀ + e₁} : Finset _).filter (fun p ↦ p ∈ ℓ₂) = {e₀} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ ⟨Or.inl h, h ▸ h10⟩⟩
      rintro ⟨rfl | rfl, hp⟩
      · rfl
      · rw [mem_innerEqLine_iff, inner_add_right, h10, h11, zero_add] at hp; norm_num at hp
    rw [h1, h2, Finset.card_pair hne_pt, Finset.card_singleton]

/-- Hypothesis-sharpness witness showing that `Module.finrank ℝ ℓ.direction = 1` cannot be
dropped without losing affine-line geometry: the two-dimensional affine subspace `⊤` has
`finrank ≠ 1` and achieves full incidence `pointLineIncidences P {⊤} = P.card * 1` while
sharing two distinct points with a distinct affine line `ℓ ≠ ⊤` (refuting
`eq_of_mem_of_finrank_direction_eq_one` without `finrank = 1`). -/
theorem exists_planar_counterexample_without_finrank_one :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 2)))
      (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
      (ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (p q : EuclideanSpace ℝ (Fin 2)),
      p ≠ q ∧ p ∈ ℓ₁ ∧ q ∈ ℓ₁ ∧ p ∈ ℓ₂ ∧ q ∈ ℓ₂ ∧ ℓ₁ ≠ ℓ₂ ∧
        (∃ ℓ ∈ L, Module.finrank ℝ ℓ.direction ≠ 1) ∧
        pointLineIncidences P L = P.card * L.card ∧ 0 < P.card ∧ 0 < L.card := by
  classical
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun (congrArg WithLp.ofLp h) 0
  let ℓ₁ := innerEqLine e₁ 0
  have hne_line : ℓ₁ ≠ ⊤ := fun h ↦ by
    have hmem : e₁ ∈ ℓ₁ := h ▸ AffineSubspace.mem_top ℝ _ e₁
    rw [mem_innerEqLine_iff] at hmem
    have h1 : ⟪e₁, e₁⟫ = 1 := by simp [e₁]
    linarith
  refine ⟨{0, e₀}, {⊤}, ℓ₁, ⊤, 0, e₀, he₀.symm, by simp [ℓ₁],
    by simp [ℓ₁, e₀, e₁, EuclideanSpace.inner_single_left],
    AffineSubspace.mem_top _ _ _, AffineSubspace.mem_top _ _ _,
    hne_line, ⟨⊤, Finset.mem_singleton_self _, ?_⟩, ?_, by simp, by simp⟩
  · rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]; decide
  · rw [pointLineIncidences_singleton_right]; simp

end Witnesses

end AffineSubspace

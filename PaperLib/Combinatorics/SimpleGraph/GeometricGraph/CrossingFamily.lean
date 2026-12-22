module

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.Basic
public import PaperLib.Combinatorics.Caterpillar.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Analysis.Convex.Between
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Crossing Segments, Crossing Families, Plane Geometric Graphs, and Tree Partitions

Planar straight-line geometric graph theory in `EuclideanSpace ℝ (Fin 2)`:

* **Crossing segments (`PaperLib.EuclideanGeometry.AreCrossingSegments`)**: interior intersection
  with non-collinearity, open half-plane product characterization via
  `stdPlaneOrientation.areaForm`, symmetries, general position, incompatibility with avoiding
  segments, and unit-square benchmarks.
* **Crossing families (`PaperLib.EuclideanGeometry.IsCrossingFamily`,
  `PaperLib.EuclideanGeometry.IsCrossingFamilyOn`)**: pairwise crossing nondegenerate segments and
  `2 * F.card ≤ P.card`.
* **Plane geometric graphs (`PaperLib.SimpleGraph.IsPlaneGeometricGraph`)**: vertex
  injectivity, vertex-to-open-edge avoidance, open-segment disjointness, monotonicity,
  embeddings/induced subgraphs/isomorphisms, equivalence with absence of crossing segments
  in general position, and planarity of star subgraphs.
* **Tree decompositions**: the Alon--Hajiaghayi--Keller edge-disjoint double-star theorem (`k`
  edge-disjoint plane spanning double stars of diameter `≤ 3`) and the
  Bose--Hurtado--Rivera-Campo--Wood plane tree partition theorem (edge partition of
  `⊤ : SimpleGraph V` into `n - k` plane trees).

## Main declarations

* `PaperLib.EuclideanGeometry.AreCrossingSegments` (`_def`, `_iff`, `_iff_areaForm_mul_neg`),
  `PaperLib.EuclideanGeometry.IsCrossingFamily` (`_def`, `_iff`, `.subset`,
  `.card_mul_two_le_card`),
  `PaperLib.EuclideanGeometry.IsCrossingFamilyOn` (`_def`, `_iff`, `.two_mul_card_le`).
* `PaperLib.SimpleGraph.IsPlaneGeometricGraph` (`_def`, `_iff`, `.mono`, `.induce`,
  `isPlaneGeometricGraph_iff_not_areCrossingSegments`, `.isPlane_of_star_subset`),
  `PaperLib.SimpleGraph.exists_edgeDisjoint_plane_spanning_double_star_of_crossingFamily`,
  `PaperLib.SimpleGraph.exists_plane_tree_partition_of_crossingFamily`.

## References

* B. Aronov, P. Erdős, W. Goddard, D. J. Kleitman, M. Klugerman, J. Pach, and L. J. Schulman,
  *Crossing families*, Combinatorica (1994), `doi:10.1007/bf01215345`.
* J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002,
  `doi:10.1007/978-1-4613-0039-7`.
* P. Valtr, *On Geometric Graphs with No k Pairwise Parallel Edges*, Discrete and Computational
  Geometry (1998), `doi:10.1007/pl00009364`.
* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry
open scoped _root_.EuclideanGeometry

/-! ### 1. Crossing Segments and Open Half-Plane Characterization -/

/-- Two segments with endpoints `(a, b)` and `(c, d)` in `EuclideanSpace ℝ (Fin 2)` **cross**
(properly) if their open interiors share a point `m` and `{a, b, c}` is not collinear. -/
def AreCrossingSegments (a b c d : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ m : EuclideanSpace ℝ (Fin 2), Sbtw ℝ a m b ∧ Sbtw ℝ c m d ∧
    ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional expansion of `PaperLib.EuclideanGeometry.AreCrossingSegments`. -/
theorem areCrossingSegments_def (a b c d : EuclideanSpace ℝ (Fin 2)) :
    AreCrossingSegments a b c d ↔
      ∃ m : EuclideanSpace ℝ (Fin 2), Sbtw ℝ a m b ∧ Sbtw ℝ c m d ∧
        ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

/-- Existential characterization of `PaperLib.EuclideanGeometry.AreCrossingSegments`. -/
@[grind =]
theorem areCrossingSegments_iff {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreCrossingSegments a b c d ↔
      ∃ m : EuclideanSpace ℝ (Fin 2), Sbtw ℝ a m b ∧ Sbtw ℝ c m d ∧
        ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := Iff.rfl

private lemma not_collinear_of_areaForm_ne_zero {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x) ≠ 0) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) :=
  (affineIndependent_iff_not_collinear_set (k := ℝ)).mp
    ((stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent x y z).mp h)

private lemma areaForm_ne_zero_of_not_collinear {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2)))) :
    stdPlaneOrientation.areaForm (y -ᵥ x) (z -ᵥ x) ≠ 0 :=
  (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent x y z).mpr
    ((affineIndependent_iff_not_collinear_set (k := ℝ)).mpr h)

private lemma exists_sbtw_diagonals_of_areaForm_pos
    {p₀ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hA₀ : 0 < stdPlaneOrientation.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀))
    (hA₁ : 0 < stdPlaneOrientation.areaForm (p₂ -ᵥ p₁) (p₃ -ᵥ p₁))
    (hA₂ : 0 < stdPlaneOrientation.areaForm (p₃ -ᵥ p₂) (p₀ -ᵥ p₂))
    (hA₃ : 0 < stdPlaneOrientation.areaForm (p₀ -ᵥ p₃) (p₁ -ᵥ p₃)) :
    ∃ m : EuclideanSpace ℝ (Fin 2), Sbtw ℝ p₀ m p₂ ∧ Sbtw ℝ p₁ m p₃ := by
  set ω := stdPlaneOrientation.areaForm
  set A₀ := ω (p₁ -ᵥ p₀) (p₂ -ᵥ p₀); set A₁ := ω (p₂ -ᵥ p₁) (p₃ -ᵥ p₁)
  set A₂ := ω (p₃ -ᵥ p₂) (p₀ -ᵥ p₂); set A₃ := ω (p₀ -ᵥ p₃) (p₁ -ᵥ p₃)
  have hsum : A₁ + A₃ = A₂ + A₀ := by
    simp only [A₀, A₁, A₂, A₃, ω, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]
    ring
  have hS : 0 < A₁ + A₃ := by positivity
  have hS' : 0 < A₂ + A₀ := hsum ▸ hS
  let m := AffineMap.lineMap p₀ p₂ (A₃ / (A₁ + A₃))
  have hm_eq : m = AffineMap.lineMap p₁ p₃ (A₀ / (A₂ + A₀)) := by
    have hlin : (A₁ + A₃) • AffineMap.lineMap p₀ p₂ (A₃ / (A₁ + A₃)) =
        (A₂ + A₀) • AffineMap.lineMap p₁ p₃ (A₀ / (A₂ + A₀)) := by
      have ht₁ := mul_div_cancel₀ A₃ (ne_of_gt hS); have ht₂ := mul_div_cancel₀ A₀ (ne_of_gt hS')
      have hcoord : ∀ j : Fin 2, A₁ * p₀ j + A₃ * p₂ j = A₂ * p₁ j + A₀ * p₃ j := fun j ↦ by
        fin_cases j <;> (simp only [A₀, A₁, A₂, A₃, ω, stdPlaneOrientation_areaForm_apply,
          vsub_eq_sub, PiLp.sub_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue]; ring)
      ext j
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination hcoord j + (p₂ j - p₀ j) * ht₁ - (p₃ j - p₁ j) * ht₂
    exact smul_right_injective _ (ne_of_gt hS) (hsum ▸ hlin)
  have hp02 : p₀ ≠ p₂ := fun h ↦ by simp [A₀, ω, h] at hA₀
  have hp13 : p₁ ≠ p₃ := fun h ↦ by simp [A₁, ω, h] at hA₁
  exact ⟨m, sbtw_lineMap_iff.mpr ⟨hp02, div_pos hA₃ hS, (div_lt_one hS).mpr (by linarith)⟩,
    hm_eq ▸ sbtw_lineMap_iff.mpr ⟨hp13, div_pos hA₀ hS', (div_lt_one hS').mpr (by linarith)⟩⟩

private lemma areaForm_swap_endpoints (a b x : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (a -ᵥ b) (x -ᵥ b) =
      -stdPlaneOrientation.areaForm (b -ᵥ a) (x -ᵥ a) := by
  simp only [stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; ring

private lemma areaForm_mul_swap_left (a b c d : EuclideanSpace ℝ (Fin 2)) :
    stdPlaneOrientation.areaForm (a -ᵥ b) (c -ᵥ b) *
        stdPlaneOrientation.areaForm (a -ᵥ b) (d -ᵥ b) =
      stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) *
        stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a) := by
  rw [areaForm_swap_endpoints a b c, areaForm_swap_endpoints a b d, neg_mul_neg]

/-- **Open half-plane characterization of crossing segments**: two segments `(a, b)` and `(c, d)`
in `EuclideanSpace ℝ (Fin 2)` cross if and only if `c` and `d` lie in strictly opposite open
half-planes of the line through `a` and `b`, and `a` and `b` lie in strictly opposite open
half-planes of the line through `c` and `d`. -/
theorem areCrossingSegments_iff_areaForm_mul_neg {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreCrossingSegments a b c d ↔
      stdPlaneOrientation.areaForm (b -ᵥ a) (c -ᵥ a) *
          stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a) < 0 ∧
        stdPlaneOrientation.areaForm (d -ᵥ c) (a -ᵥ c) *
            stdPlaneOrientation.areaForm (d -ᵥ c) (b -ᵥ c) < 0 := by
  set ω := stdPlaneOrientation.areaForm
  constructor
  · rintro ⟨m, hm_ab, hm_cd, hnc⟩
    obtain ⟨t, ⟨ht0, ht1⟩, hmt⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hm_ab).1
    obtain ⟨s, ⟨hs0, hs1⟩, hms⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hm_cd).1
    have hline : ∀ {p q : EuclideanSpace ℝ (Fin 2)} {k : ℝ}, m = AffineMap.lineMap p q k →
        ω (q -ᵥ p) (m -ᵥ p) = 0 := fun hmu ↦ by
      rw [hmu, AffineMap.lineMap_apply, vadd_vsub, map_smul,
        stdPlaneOrientation.areaForm_apply_self, smul_zero]
    have hmix : ∀ p q r : EuclideanSpace ℝ (Fin 2), ∀ k : ℝ, m = AffineMap.lineMap q r k →
        m -ᵥ p = (1 - k) • (q -ᵥ p) + k • (r -ᵥ p) := fun p q r k hmk ↦ by
      rw [hmk, AffineMap.lineMap_apply, vadd_vsub_assoc]; ext i
      simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hm_a1 := hline hmt.symm
    rw [hmix a c d s hms.symm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm_a1
    have h1 : ω (b -ᵥ a) (c -ᵥ a) * ω (b -ᵥ a) (d -ᵥ a) < 0 := by
      have hid : s * (ω (b -ᵥ a) (c -ᵥ a) * ω (b -ᵥ a) (d -ᵥ a)) =
          -(1 - s) * ω (b -ᵥ a) (c -ᵥ a) ^ 2 := by linear_combination ω (b -ᵥ a) (c -ᵥ a) * hm_a1
      nlinarith [sq_pos_of_ne_zero (areaForm_ne_zero_of_not_collinear hnc), sub_pos.mpr hs1]
    have hdiff_ne : ω (d -ᵥ c) (b -ᵥ c) - ω (d -ᵥ c) (a -ᵥ c) ≠ 0 := by
      have hid : ω (d -ᵥ c) (b -ᵥ c) - ω (d -ᵥ c) (a -ᵥ c) =
          ω (b -ᵥ a) (c -ᵥ a) - ω (b -ᵥ a) (d -ᵥ a) := by
        simp only [ω, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]; ring
      rw [hid]; intro hzero; rw [sub_eq_zero.mp hzero] at h1
      nlinarith [sq_nonneg (ω (b -ᵥ a) (d -ᵥ a))]
    have hm_c1 := hline hms.symm
    rw [hmix c a b t hmt.symm, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm_c1
    have hω_da_ne : ω (d -ᵥ c) (a -ᵥ c) ≠ 0 := fun ha0 ↦ by
      rw [ha0, mul_zero, zero_add] at hm_c1
      exact hdiff_ne (by rw [ha0, (mul_eq_zero.mp hm_c1).resolve_left (ne_of_gt ht0), sub_self])
    have h2 : ω (d -ᵥ c) (a -ᵥ c) * ω (d -ᵥ c) (b -ᵥ c) < 0 := by
      have hid : t * (ω (d -ᵥ c) (a -ᵥ c) * ω (d -ᵥ c) (b -ᵥ c)) =
          -(1 - t) * ω (d -ᵥ c) (a -ᵥ c) ^ 2 := by linear_combination ω (d -ᵥ c) (a -ᵥ c) * hm_c1
      nlinarith [sq_pos_of_ne_zero hω_da_ne, sub_pos.mpr ht1]
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hnc := not_collinear_of_areaForm_ne_zero (left_ne_zero_of_mul (ne_of_lt h1))
    have hstep : ∀ {c' d' : EuclideanSpace ℝ (Fin 2)},
        0 < ω (b -ᵥ a) (c' -ᵥ a) → ω (b -ᵥ a) (d' -ᵥ a) < 0 →
        ω (d' -ᵥ c') (a -ᵥ c') * ω (d' -ᵥ c') (b -ᵥ c') < 0 →
        ∃ m : EuclideanSpace ℝ (Fin 2), Sbtw ℝ a m b ∧ Sbtw ℝ d' m c' :=
      fun {c' d'} hc' hd' hcd' ↦ by
        have hrel : ω (d' -ᵥ a) (b -ᵥ a) = -ω (b -ᵥ a) (d' -ᵥ a) ∧
            ω (c' -ᵥ b) (a -ᵥ b) = ω (b -ᵥ a) (c' -ᵥ a) ∧
            ω (b -ᵥ d') (c' -ᵥ d') + ω (a -ᵥ c') (d' -ᵥ c') =
              ω (c' -ᵥ b) (a -ᵥ b) + ω (d' -ᵥ a) (b -ᵥ a) ∧
            ω (b -ᵥ d') (c' -ᵥ d') * ω (a -ᵥ c') (d' -ᵥ c') =
              -(ω (d' -ᵥ c') (a -ᵥ c') * ω (d' -ᵥ c') (b -ᵥ c')) := by
          simp only [ω, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]
          exact ⟨by ring, by ring, by ring, by ring⟩
        exact exists_sbtw_diagonals_of_areaForm_pos
          (by linarith) (by nlinarith) (by linarith) (by nlinarith)
    rcases mul_neg_iff.mp h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · obtain ⟨m, hm1, hm2⟩ := hstep hc hd h2; exact ⟨m, hm1, sbtw_comm.mp hm2, hnc⟩
    · have h2' : ω (c -ᵥ d) (a -ᵥ d) * ω (c -ᵥ d) (b -ᵥ d) < 0 := by
        rwa [areaForm_mul_swap_left c d a b]
      obtain ⟨m, hm1, hm2⟩ := hstep hd hc h2'; exact ⟨m, hm1, hm2, hnc⟩

/-- Crossing segments are symmetric in the two segments. -/
theorem AreCrossingSegments.symm {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) : AreCrossingSegments c d a b := by
  rw [areCrossingSegments_iff_areaForm_mul_neg] at h ⊢; exact ⟨h.2, h.1⟩

/-- Symmetry equivalence for `PaperLib.EuclideanGeometry.AreCrossingSegments`. -/
theorem areCrossingSegments_comm {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreCrossingSegments c d a b ↔ AreCrossingSegments a b c d :=
  ⟨AreCrossingSegments.symm, AreCrossingSegments.symm⟩

/-- Swapping the endpoints of the first segment preserves `AreCrossingSegments`. -/
theorem AreCrossingSegments.swap_left {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) : AreCrossingSegments b a c d := by
  rw [areCrossingSegments_iff_areaForm_mul_neg] at h ⊢
  rwa [areaForm_mul_swap_left a b c d, mul_comm (stdPlaneOrientation.areaForm (d -ᵥ c) (b -ᵥ c))]

/-- Endpoint-swap invariance on the first segment for `AreCrossingSegments`. -/
theorem areCrossingSegments_swap_left {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreCrossingSegments b a c d ↔ AreCrossingSegments a b c d :=
  ⟨AreCrossingSegments.swap_left, AreCrossingSegments.swap_left⟩

/-- Swapping the endpoints of the second segment preserves `AreCrossingSegments`. -/
theorem AreCrossingSegments.swap_right {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) : AreCrossingSegments a b d c := by
  rw [areCrossingSegments_iff_areaForm_mul_neg] at h ⊢
  rwa [mul_comm (stdPlaneOrientation.areaForm (b -ᵥ a) (d -ᵥ a)), areaForm_mul_swap_left c d a b]

/-- Endpoint-swap invariance on the second segment for `AreCrossingSegments`. -/
theorem areCrossingSegments_swap_right {a b c d : EuclideanSpace ℝ (Fin 2)} :
    AreCrossingSegments a b d c ↔ AreCrossingSegments a b c d :=
  ⟨AreCrossingSegments.swap_right, AreCrossingSegments.swap_right⟩

/-- If `AreCrossingSegments a b c d`, the four endpoints `![a, b, c, d]` are pairwise distinct. -/
theorem AreCrossingSegments.injective_vertices {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) : Function.Injective ![a, b, c, d] := by
  obtain ⟨h1, h2⟩ := areCrossingSegments_iff_areaForm_mul_neg.mp h
  have hbc := left_ne_zero_of_mul (ne_of_lt h1); have hbd := right_ne_zero_of_mul (ne_of_lt h1)
  have hda := left_ne_zero_of_mul (ne_of_lt h2); have hdb := right_ne_zero_of_mul (ne_of_lt h2)
  have hab : a ≠ b := fun heq ↦ hbc (by rw [heq, vsub_self, map_zero, LinearMap.zero_apply])
  have hcd : c ≠ d := fun heq ↦ hda (by rw [heq, vsub_self, map_zero, LinearMap.zero_apply])
  have hac : a ≠ c := fun heq ↦ hbc (by rw [← heq, vsub_self, map_zero])
  have had : a ≠ d := fun heq ↦ hbd (by rw [← heq, vsub_self, map_zero])
  have hbc' : b ≠ c := fun heq ↦ hdb (by rw [heq, vsub_self, map_zero])
  have hbd' : b ≠ d := fun heq ↦ hdb (by rw [heq, stdPlaneOrientation.areaForm_apply_self])
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- A degenerate left segment `(a, a)` never crosses another segment. -/
theorem not_areCrossingSegments_self_left (a c d : EuclideanSpace ℝ (Fin 2)) :
    ¬ AreCrossingSegments a a c d :=
  fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (h.injective_vertices rfl)

/-- A degenerate right segment `(c, c)` never crosses another segment. -/
theorem not_areCrossingSegments_self_right (a b c : EuclideanSpace ℝ (Fin 2)) :
    ¬ AreCrossingSegments a b c c :=
  fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (h.injective_vertices rfl)

/-- No segment crosses itself. -/
theorem not_areCrossingSegments_self (a b : EuclideanSpace ℝ (Fin 2)) :
    ¬ AreCrossingSegments a b a b :=
  fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (h.injective_vertices rfl)

/-- For crossing segments `(a, b)` and `(c, d)`, `{a, b, c}` is not collinear. -/
theorem AreCrossingSegments.not_collinear_one_two_three {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) :
    ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_of_areaForm_ne_zero
    (left_ne_zero_of_mul (ne_of_lt (areCrossingSegments_iff_areaForm_mul_neg.mp h).1))

/-- For crossing segments `(a, b)` and `(c, d)`, `{a, b, d}` is not collinear. -/
theorem AreCrossingSegments.not_collinear_one_two_four {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) :
    ¬ Collinear ℝ ({a, b, d} : Set (EuclideanSpace ℝ (Fin 2))) :=
  not_collinear_of_areaForm_ne_zero
    (right_ne_zero_of_mul (ne_of_lt (areCrossingSegments_iff_areaForm_mul_neg.mp h).1))

/-- For crossing segments `(a, b)` and `(c, d)`, `{a, c, d}` is not collinear. -/
theorem AreCrossingSegments.not_collinear_one_three_four {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) :
    ¬ Collinear ℝ ({a, c, d} : Set (EuclideanSpace ℝ (Fin 2))) :=
  (by ext x; simp [or_comm, or_left_comm] : ({a, c, d} : Set _) = {c, d, a}) ▸
    h.symm.not_collinear_one_two_three

/-- For crossing segments `(a, b)` and `(c, d)`, `{b, c, d}` is not collinear. -/
theorem AreCrossingSegments.not_collinear_two_three_four {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) :
    ¬ Collinear ℝ ({b, c, d} : Set (EuclideanSpace ℝ (Fin 2))) :=
  (by ext x; simp [or_comm, or_left_comm] : ({b, c, d} : Set _) = {c, d, b}) ▸
    h.symm.not_collinear_one_two_four

/-- The four endpoints `![a, b, c, d]` of crossing segments are in general position in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem AreCrossingSegments.inGeneralPosition {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) :
    EuclideanSpace.InGeneralPosition ![a, b, c, d] := by
  let q : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![a, b, c, d]
  rw [EuclideanSpace.inGeneralPosition_iff]; intro s hs
  have hinj_sub : Function.Injective (fun i : s ↦ q i.val) :=
    h.injective_vertices.comp Subtype.val_injective
  by_cases h1 : s.card ≤ 1
  · have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa using h1)
    exact affineIndependent_of_subsingleton ℝ _
  · by_cases h2 : s.card = 2
    · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card s = 2 by simpa using h2)
      rw [← affineIndependent_equiv e.symm, show ((fun i : s ↦ q i.val) ∘ e.symm) =
        ![q (e.symm 0).val, q (e.symm 1).val] by ext k; fin_cases k <;> rfl]
      exact affineIndependent_of_ne ℝ
        ((hinj_sub.comp e.symm.injective).ne (by decide : (0 : Fin 2) ≠ 1))
    · have hs3 : s.card = 3 := by omega
      obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (show Fintype.card s = 3 by simpa using hs3)
      rw [← affineIndependent_equiv e.symm]
      let u₀ := (e.symm 0).val; let u₁ := (e.symm 1).val; let u₂ := (e.symm 2).val
      rw [show ((fun i : s ↦ q i.val) ∘ e.symm) = ![q u₀, q u₁, q u₂] by ext k; fin_cases k <;> rfl,
        affineIndependent_iff_not_collinear_set]
      intro hcol
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ∉ s := by
        by_contra hall; push Not at hall
        have h4 := Finset.card_le_card (fun x (_ : x ∈ (Finset.univ : Finset (Fin 4))) ↦ hall x)
        rw [Finset.card_fin] at h4; omega
      have hs_eq : s = Finset.univ.erase j := Finset.eq_of_subset_of_card_le
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), Finset.mem_univ x⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, hs3])
      have hm : ∀ i : Fin 4, i ≠ j → q i ∈ ({q u₀, q u₁, q u₂} : Set _) := fun i hij ↦ by
        obtain ⟨k, hk⟩ : ∃ k : Fin 3,
            e ⟨i, hs_eq ▸ Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩ = k := ⟨_, rfl⟩
        have hval : (e.symm k).val = i := by
          rw [← hk]; exact congrArg Subtype.val (e.symm_apply_apply _)
        rw [← hval]; fin_cases k <;> simp [u₀, u₁, u₂]
      have hkill : ∀ i₁ i₂ i₃ : Fin 4, i₁ ≠ j → i₂ ≠ j → i₃ ≠ j →
          ¬ Collinear ℝ ({q i₁, q i₂, q i₃} : Set _) → False := fun i₁ i₂ i₃ h1 h2 h3 hnc ↦
        hnc (hcol.subset fun y hy ↦ by
          rcases hy with rfl | rfl | rfl; exacts [hm i₁ h1, hm i₂ h2, hm i₃ h3])
      fin_cases j
      exacts [hkill 1 2 3 (by decide) (by decide) (by decide) h.not_collinear_two_three_four,
        hkill 0 2 3 (by decide) (by decide) (by decide) h.not_collinear_one_three_four,
        hkill 0 1 3 (by decide) (by decide) (by decide) h.not_collinear_one_two_four,
        hkill 0 1 2 (by decide) (by decide) (by decide) h.not_collinear_one_two_three]

/-- Crossing segments are never avoiding segments. -/
theorem AreCrossingSegments.not_areAvoidingSegments {a b c d : EuclideanSpace ℝ (Fin 2)}
    (h : AreCrossingSegments a b c d) : ¬ AreAvoidingSegments a b c d := fun ha ↦ by
  linarith [(areCrossingSegments_iff_areaForm_mul_neg.mp h).1,
    (areAvoidingSegments_iff_areaForm_mul_pos.mp ha).1]

/-- **Positive unit-square benchmark**: the diagonals `[(0, 0), (1, 1)]` and `[(1, 0), (0, 1)]`
of `Polygon.unitSquarePolygon` are crossing segments. -/
theorem areCrossingSegments_unitSquare_diagonals :
    AreCrossingSegments (Polygon.unitSquarePolygon 0) (Polygon.unitSquarePolygon 2)
      (Polygon.unitSquarePolygon 1) (Polygon.unitSquarePolygon 3) := by
  rw [areCrossingSegments_iff_areaForm_mul_neg]; simp

/-- **Negative unit-square benchmark**: the opposite horizontal edges `[(0, 0), (1, 0)]` and
`[(1, 1), (0, 1)]` of `Polygon.unitSquarePolygon` are not crossing segments. -/
theorem not_areCrossingSegments_unitSquare_opposite :
    ¬ AreCrossingSegments (Polygon.unitSquarePolygon 0) (Polygon.unitSquarePolygon 1)
        (Polygon.unitSquarePolygon 2) (Polygon.unitSquarePolygon 3) := by
  rw [areCrossingSegments_iff_areaForm_mul_neg]; simp

/-! ### 2. Crossing Families and Endpoint Cardinality Bound -/

/-- A finite set `F` of unordered pairs in `EuclideanSpace ℝ (Fin 2)` is a **crossing family**
if every element is nondegenerate (`¬ e.IsDiag`) and every two distinct elements cross. -/
def IsCrossingFamily (F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  (∀ e ∈ F, ¬ e.IsDiag) ∧
    ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      ∃ a b c d, e = s(a, b) ∧ f = s(c, d) ∧ AreCrossingSegments a b c d

/-- Definitional expansion of `PaperLib.EuclideanGeometry.IsCrossingFamily`. -/
theorem isCrossingFamily_def (F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) :
    IsCrossingFamily F ↔
      (∀ e ∈ F, ¬ e.IsDiag) ∧
        ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
          ∃ a b c d, e = s(a, b) ∧ f = s(c, d) ∧ AreCrossingSegments a b c d := Iff.rfl

/-- Characterization of `PaperLib.EuclideanGeometry.IsCrossingFamily`. -/
@[grind =]
theorem isCrossingFamily_iff {F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} :
    IsCrossingFamily F ↔
      (∀ e ∈ F, ¬ e.IsDiag) ∧
        ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
          ∃ a b c d, e = s(a, b) ∧ f = s(c, d) ∧ AreCrossingSegments a b c d := Iff.rfl

/-- Any subset of a crossing family is a crossing family. -/
theorem IsCrossingFamily.subset {F₁ F₂ : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))}
    (hsub : F₁ ⊆ F₂) (hF₂ : IsCrossingFamily F₂) : IsCrossingFamily F₁ :=
  ⟨fun e he ↦ hF₂.1 e (hsub he), fun e he f hf ↦ hF₂.2 e (hsub he) f (hsub hf)⟩

private lemma sym2_mk_out {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e := e.out_eq

private lemma crossingFamily_pairwiseDisjoint_toFinset {V : Type*} [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp_inj : Function.Injective p)
    {F : Finset (Sym2 V)} (hF : IsCrossingFamily (F.image (Sym2.map p))) :
    Set.PairwiseDisjoint (F : Set (Sym2 V)) Sym2.toFinset := by
  intro e he f hf hef
  rw [Function.onFun, Finset.disjoint_left]; intro x hxe hxf
  obtain ⟨a, b, c, d, hab, hcd, hcross⟩ := hF.2 _ (Finset.mem_image_of_mem _ he) _
    (Finset.mem_image_of_mem _ hf) ((Sym2.map.injective hp_inj).ne hef)
  have hp1 : s(p e.out.1, p e.out.2) = s(a, b) := by rw [← Sym2.map_mk, sym2_mk_out, hab]
  have hp2 : s(p f.out.1, p f.out.2) = s(c, d) := by rw [← Sym2.map_mk, sym2_mk_out, hcd]
  have hcr : AreCrossingSegments (p e.out.1) (p e.out.2) (p f.out.1) (p f.out.2) := by
    rcases Sym2.eq_iff.mp hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases Sym2.eq_iff.mp hp2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rwa [h1, h2, h3, h4]
    · rwa [h1, h2, h3, h4, areCrossingSegments_swap_right]
    · rwa [h1, h2, h3, h4, areCrossingSegments_swap_left]
    · rwa [h1, h2, h3, h4, areCrossingSegments_swap_left, areCrossingSegments_swap_right]
  rw [Sym2.mem_toFinset, ← e.out_eq, Sym2.mem_iff] at hxe
  rw [Sym2.mem_toFinset, ← f.out_eq, Sym2.mem_iff] at hxf
  have hinj := hcr.injective_vertices
  rcases hxe with rfl | rfl <;> rcases hxf with hx | hx
  exacts [(by decide : (0 : Fin 4) ≠ 2) (hinj (congrArg p hx)),
    (by decide : (0 : Fin 4) ≠ 3) (hinj (congrArg p hx)),
    (by decide : (1 : Fin 4) ≠ 2) (hinj (congrArg p hx)),
    (by decide : (1 : Fin 4) ≠ 3) (hinj (congrArg p hx))]

private lemma crossingFamily_card_biUnion {V : Type*} [DecidableEq V]
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp_inj : Function.Injective p)
    {F : Finset (Sym2 V)} (hF : IsCrossingFamily (F.image (Sym2.map p)))
    (hdiag : ∀ e ∈ F, ¬ e.IsDiag) :
    (F.biUnion Sym2.toFinset).card = 2 * F.card := by
  rw [Finset.card_biUnion (crossingFamily_pairwiseDisjoint_toFinset hp_inj hF),
    Finset.sum_congr rfl fun e he ↦ Sym2.card_toFinset_of_not_isDiag e (hdiag e he),
    Finset.sum_const_nat (fun _ _ ↦ rfl), mul_comm]

/-- Any crossing family whose endpoints lie in `P` has at most `P.card / 2` segments. -/
theorem IsCrossingFamily.card_mul_two_le_card
    {F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hF : IsCrossingFamily F) (hP : ∀ e ∈ F, ∀ x ∈ e, x ∈ P) :
    2 * F.card ≤ P.card := by
  classical
  have hsub : F.biUnion Sym2.toFinset ⊆ P := fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx; exact hP e he x (Sym2.mem_toFinset.mp hxe)
  exact (crossingFamily_card_biUnion Function.injective_id (by simpa using hF) hF.1) ▸
    Finset.card_le_card hsub

/-- A finite set `F` is a **crossing family on `P`** if `F` is a crossing family and every
endpoint of every segment in `F` belongs to `P`. -/
def IsCrossingFamilyOn (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) : Prop :=
  IsCrossingFamily F ∧ ∀ e ∈ F, ∀ x ∈ e, x ∈ P

/-- Definitional expansion of `PaperLib.EuclideanGeometry.IsCrossingFamilyOn`. -/
theorem isCrossingFamilyOn_def (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))) :
    IsCrossingFamilyOn P F ↔ IsCrossingFamily F ∧ ∀ e ∈ F, ∀ x ∈ e, x ∈ P := Iff.rfl

/-- Characterization of `PaperLib.EuclideanGeometry.IsCrossingFamilyOn`. -/
@[grind =]
theorem isCrossingFamilyOn_iff {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} :
    IsCrossingFamilyOn P F ↔ IsCrossingFamily F ∧ ∀ e ∈ F, ∀ x ∈ e, x ∈ P := Iff.rfl

/-- A crossing family on `P` satisfies `2 * F.card ≤ P.card`. -/
theorem IsCrossingFamilyOn.two_mul_card_le {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {F : Finset (Sym2 (EuclideanSpace ℝ (Fin 2)))} (h : IsCrossingFamilyOn P F) :
    2 * F.card ≤ P.card := h.1.card_mul_two_le_card h.2

end PaperLib.EuclideanGeometry

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.EuclideanGeometry PaperLib.EuclideanGeometry
open scoped _root_.EuclideanGeometry

/-! ### 3. Plane Straight-Line Geometric Graphs -/

section PlaneGeometricGraph

variable {V W : Type*}

/-- A geometric graph `(G, p)` in `EuclideanSpace ℝ (Fin 2)` is a **plane geometric graph**
if `p` is injective, no vertex image lies in the open line segment of an edge of `G`, and any
two distinct edges of `G` have disjoint open line segments. -/
def IsPlaneGeometricGraph (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Injective p ∧
    (∀ ⦃a b v : V⦄, G.Adj a b → p v ∉ openSegment ℝ (p a) (p b)) ∧
    ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

/-- Definitional expansion of `PaperLib.SimpleGraph.IsPlaneGeometricGraph`. -/
theorem isPlaneGeometricGraph_def (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2)) :
    IsPlaneGeometricGraph G p ↔
      Function.Injective p ∧
        (∀ ⦃a b v : V⦄, G.Adj a b → p v ∉ openSegment ℝ (p a) (p b)) ∧
        ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
          Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d)) := Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsPlaneGeometricGraph`. -/
@[grind =]
theorem isPlaneGeometricGraph_iff {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)} :
    IsPlaneGeometricGraph G p ↔
      Function.Injective p ∧
        (∀ ⦃a b v : V⦄, G.Adj a b → p v ∉ openSegment ℝ (p a) (p b)) ∧
        ∀ ⦃a b c d : V⦄, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
          Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d)) := Iff.rfl

/-- Monotonicity of `PaperLib.SimpleGraph.IsPlaneGeometricGraph` under taking spanning
subgraphs. -/
theorem IsPlaneGeometricGraph.mono {H G : SimpleGraph V} (hle : H ≤ G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (hG : IsPlaneGeometricGraph G p) :
    IsPlaneGeometricGraph H p :=
  let ⟨hinj, hvert, hedge⟩ := hG
  ⟨hinj, fun _ _ _ hab ↦ hvert (hle hab),
    fun _ _ _ _ hab hcd hne ↦ hedge (hle hab) (hle hcd) hne⟩

/-- Graph embeddings pull back plane geometric graph drawings. -/
theorem Embedding.isPlaneGeometricGraph {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G)
    {p : V → EuclideanSpace ℝ (Fin 2)} (hG : IsPlaneGeometricGraph G p) :
    IsPlaneGeometricGraph H (p ∘ f) := by
  rcases hG with ⟨hinj, hvert, hedge⟩
  refine ⟨hinj.comp f.injective, fun a b _ hab ↦ hvert (f.map_adj_iff.mpr hab),
    fun a b c d hab hcd hne ↦
      hedge (f.map_adj_iff.mpr hab) (f.map_adj_iff.mpr hcd) fun heq ↦ hne ?_⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [f.injective h1, f.injective h2]
  exact Sym2.eq_swap

/-- Induced subgraphs of plane geometric graphs remain plane geometric graphs. -/
theorem IsPlaneGeometricGraph.induce {G : SimpleGraph V} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hG : IsPlaneGeometricGraph G p) (s : Set V) :
    IsPlaneGeometricGraph (G.induce s) (p ∘ Subtype.val) :=
  Embedding.isPlaneGeometricGraph (_root_.SimpleGraph.Embedding.induce s) hG

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsPlaneGeometricGraph`. -/
theorem Iso.isPlaneGeometricGraph_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    {p : V → EuclideanSpace ℝ (Fin 2)} :
    IsPlaneGeometricGraph H (p ∘ e) ↔ IsPlaneGeometricGraph G p := by
  refine ⟨fun hH ↦ ?_, Embedding.isPlaneGeometricGraph e.toEmbedding⟩
  have hcomp : (p ∘ e) ∘ e.symm = p := by ext x; simp
  exact hcomp ▸ Embedding.isPlaneGeometricGraph e.symm.toEmbedding hH

private lemma affineIndependent_three_of_inGeneralPosition
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition p)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    AffineIndependent ℝ ![p x, p y, p z] := by
  classical
  let q : Fin 3 → V := ![x, y, z]
  have hq : Function.Injective q := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [q]
  have hind' := hp.affineIndependent (s := ({x, y, z} : Finset V))
    (Finset.card_le_three.trans (by decide))
  let f : Fin 3 ↪ ({x, y, z} : Finset V) :=
    ⟨fun k ↦ ⟨q k, by fin_cases k <;> simp [q]⟩, fun _ _ hij ↦ hq (congrArg Subtype.val hij)⟩
  simpa [show ((fun i : ({x, y, z} : Finset V) ↦ p i.val) ∘ f) = ![p x, p y, p z] by
    ext k; fin_cases k <;> rfl] using hind'.comp_embedding f

private lemma disjoint_openSegment_of_shared_endpoint {x y z : EuclideanSpace ℝ (Fin 2)}
    (hind : AffineIndependent ℝ ![x, y, z]) :
    Disjoint (openSegment ℝ x y) (openSegment ℝ x z) := by
  let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} :=
    { toFun := fun | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩
      invFun := fun i ↦ if i.val = 1 then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact absurd rfl hi; rfl; rfl] }
  have hli : LinearIndependent ℝ ![y - x, z - x] := by
    rw [show (![y - x, z - x] : Fin 2 → EuclideanSpace ℝ (Fin 2)) =
        (fun i : {i : Fin 3 // i ≠ 0} ↦ ![x, y, z] i.val -ᵥ ![x, y, z] 0) ∘ e by
      ext k; fin_cases k <;> rfl]
    exact ((affineIndependent_iff_linearIndependent_vsub ℝ ![x, y, z] 0).mp hind).comp
      e e.injective
  have hinter : segment ℝ x y ∩ segment ℝ x z = {x} := by
    simpa [vsub_eq_sub] using segment_inter_eq_endpoint_of_linearIndependent_sub ℝ hli
  refine Set.disjoint_left.mpr fun w hwy hwz ↦ hind.injective.ne (by decide : (0 : Fin 3) ≠ 1) ?_
  have hwx : w = x := Set.mem_singleton_iff.mp <|
    hinter ▸ ⟨openSegment_subset_segment ℝ x y hwy, openSegment_subset_segment ℝ x z hwz⟩
  rwa [hwx, left_mem_openSegment_iff] at hwy

/-- **General-position planarity criterion**: when `p` is in general position, `(G, p)` is a
plane geometric graph if and only if no pair of vertex-disjoint edges of `G` has crossing
segments. -/
theorem isPlaneGeometricGraph_iff_not_areCrossingSegments {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition p) :
    IsPlaneGeometricGraph G p ↔
      ∀ a b c d : V, G.Adj a b → G.Adj c d → Disjoint ({a, b} : Set V) {c, d} →
        ¬ AreCrossingSegments (p a) (p b) (p c) (p d) := by
  have hpinj : Function.Injective p := hp.injective (by decide)
  constructor
  · intro hG a b c d hab hcd hdisj hcross
    rcases hG with ⟨_, _, hedge⟩
    have hne : s(a, b) ≠ s(c, d) := fun heq ↦ Set.disjoint_left.mp hdisj (Set.mem_insert a {b})
      (Sym2.mem_iff.mp (show a ∈ s(c, d) from heq ▸ Sym2.mem_mk_left a b))
    obtain ⟨m, hm1, hm2, _⟩ := hcross
    exact Set.disjoint_left.mp (hedge hab hcd hne)
      (openSegment_eq_image_lineMap ℝ (p a) (p b) ▸ hm1.mem_image_Ioo)
      (openSegment_eq_image_lineMap ℝ (p c) (p d) ▸ hm2.mem_image_Ioo)
  · intro hnc
    refine ⟨hpinj, fun a b v hab hv ↦ ?_, fun a b c d hab hcd hne ↦ ?_⟩
    · by_cases hva : v = a
      · subst hva
        exact hpinj.ne (G.ne_of_adj hab) (left_mem_openSegment_iff.mp hv)
      · by_cases hvb : v = b
        · subst hvb
          exact (hpinj.ne (G.ne_of_adj hab)).symm
            (left_mem_openSegment_iff.mp (openSegment_symm ℝ (p a) (p v) ▸ hv))
        · have hncol := (affineIndependent_iff_not_collinear_set (k := ℝ)).mp
            (affineIndependent_three_of_inGeneralPosition hp (G.ne_of_adj hab)
              (Ne.symm hva) (Ne.symm hvb))
          have hsbtw : Sbtw ℝ (p a) (p v) (p b) := sbtw_iff_mem_image_Ioo_and_ne.mpr
            ⟨openSegment_eq_image_lineMap ℝ (p a) (p b) ▸ hv, hpinj.ne (G.ne_of_adj hab)⟩
          exact hncol ((by ext x; simp [or_comm] :
            ({p a, p b, p v} : Set (EuclideanSpace ℝ (Fin 2))) = {p a, p v, p b}) ▸
            hsbtw.wbtw.collinear)
    · by_cases hdisj : Disjoint ({a, b} : Set V) {c, d}
      · refine Set.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
        rw [openSegment_eq_image_lineMap] at hm1 hm2
        have hca : a ≠ c := fun h ↦ Set.disjoint_left.mp hdisj
          (Set.mem_insert a {b}) (h ▸ Set.mem_insert c {d})
        have hcb : b ≠ c := fun h ↦ Set.disjoint_left.mp hdisj
          (Set.mem_insert_of_mem a rfl) (h ▸ Set.mem_insert c {d})
        have hncol := (affineIndependent_iff_not_collinear_set (k := ℝ)).mp
          (affineIndependent_three_of_inGeneralPosition hp (G.ne_of_adj hab) hca hcb)
        exact hnc a b c d hab hcd hdisj
          ⟨m, sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨hm1, hpinj.ne (G.ne_of_adj hab)⟩,
           sbtw_iff_mem_image_Ioo_and_ne.mpr ⟨hm2, hpinj.ne (G.ne_of_adj hcd)⟩, hncol⟩
      · obtain ⟨v, hv1, hv2⟩ := Set.not_disjoint_iff.mp hdisj
        have helper : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
            Disjoint (openSegment ℝ (p x) (p y)) (openSegment ℝ (p x) (p z)) :=
          fun x y z h1 h2 h3 ↦ disjoint_openSegment_of_shared_endpoint
            (affineIndependent_three_of_inGeneralPosition hp h1 h2 h3)
        have hab' := G.ne_of_adj hab; have hcd' := G.ne_of_adj hcd
        rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
        · exact helper v b d hab' hcd' fun hbd ↦ hne (by rw [hbd])
        · rw [openSegment_symm ℝ (p c) (p v)]
          exact helper v b c hab' hcd'.symm fun hbc ↦ hne (by rw [hbc, Sym2.eq_swap])
        · rw [openSegment_symm ℝ (p a) (p v)]
          exact helper v a d hab'.symm hcd' fun had ↦ hne (by rw [had, Sym2.eq_swap])
        · rw [openSegment_symm ℝ (p a) (p v), openSegment_symm ℝ (p c) (p v)]
          exact helper v a c hab'.symm hcd'.symm fun hac ↦ hne (by rw [hac])

/-- Any subgraph of a star graph placed in general position is a plane geometric graph. -/
theorem IsPlaneGeometricGraph.isPlane_of_star_subset {G : SimpleGraph V}
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition p)
    {r : V} (hG : G ≤ starGraph r) : IsPlaneGeometricGraph G p := by
  rw [isPlaneGeometricGraph_iff_not_areCrossingSegments hp]
  intro a b c d hab hcd hdisj _
  have hr : ∀ {u v : V}, G.Adj u v → r ∈ ({u, v} : Set V) := fun h ↦ by
    rcases (starGraph_adj.mp (hG h)).2 with rfl | rfl <;> simp
  exact Set.disjoint_left.mp hdisj (hr hab) (hr hcd)

/-- Every star graph placed in general position is a plane geometric graph. -/
theorem isPlaneGeometricGraph_starGraph {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) (r : V) :
    IsPlaneGeometricGraph (starGraph r) p :=
  IsPlaneGeometricGraph.isPlane_of_star_subset hp le_rfl

end PlaneGeometricGraph

/-! ### 4. AHK Double-Star Decomposition and BHRW Plane Tree Partition -/

section Decompositions

private def ahkDoubleStar {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) (a b : V) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧
    ((u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨
    (u = a ∧ v ≠ a ∧ v ≠ b ∧ 0 < stdPlaneOrientation.areaForm (p b -ᵥ p a) (p v -ᵥ p a)) ∨
    (v = a ∧ u ≠ a ∧ u ≠ b ∧ 0 < stdPlaneOrientation.areaForm (p b -ᵥ p a) (p u -ᵥ p a)) ∨
    (u = b ∧ v ≠ a ∧ v ≠ b ∧ stdPlaneOrientation.areaForm (p b -ᵥ p a) (p v -ᵥ p a) < 0) ∨
    (v = b ∧ u ≠ a ∧ u ≠ b ∧ stdPlaneOrientation.areaForm (p b -ᵥ p a) (p u -ᵥ p a) < 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with h | h | h | h | h | h
    exacts [Or.inr (Or.inl ⟨h.2, h.1⟩), Or.inl ⟨h.2, h.1⟩, Or.inr (Or.inr (Or.inr (Or.inl h))),
      Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma ahkDoubleStar_adj_base {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2))
    {a b : V} (hab : a ≠ b) : (ahkDoubleStar p a b).Adj a b :=
  ⟨hab, Or.inl ⟨rfl, rfl⟩⟩

private lemma ahkDoubleStar_areaForm_ne_zero {V : Type*} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) {a b v : V} (hab : a ≠ b) (hva : v ≠ a)
    (hvb : v ≠ b) :
    stdPlaneOrientation.areaForm (p b -ᵥ p a) (p v -ᵥ p a) ≠ 0 :=
  (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent (p a) (p b) (p v)).mpr
    (affineIndependent_three_of_inGeneralPosition hp hab hva.symm hvb.symm)

private lemma ahkDoubleStar_exists_iso_doubleStar {V : Type*} [Finite V]
    {p : V → EuclideanSpace ℝ (Fin 2)} (hp : EuclideanSpace.InGeneralPosition p)
    {a b : V} (hab : a ≠ b) :
    ∃ m n : ℕ, Nonempty (ahkDoubleStar p a b ≃g doubleStar m n) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let L : Finset V := Finset.univ.filter fun v ↦
    v ≠ a ∧ v ≠ b ∧ 0 < stdPlaneOrientation.areaForm (p b -ᵥ p a) (p v -ᵥ p a)
  let R : Finset V := Finset.univ.filter fun v ↦
    v ≠ a ∧ v ≠ b ∧ stdPlaneOrientation.areaForm (p b -ᵥ p a) (p v -ᵥ p a) < 0
  let eL := L.equivFin; let eR := R.equivFin
  have hLR_ne : ∀ {v : V}, v ∈ L ∨ v ∈ R → v ≠ a ∧ v ≠ b := fun hv ↦ by
    rcases hv with h | h <;> rw [Finset.mem_filter] at h <;> exact ⟨h.2.1, h.2.2.1⟩
  have hLn := fun i ↦ hLR_ne (Or.inl (eL.symm i).property)
  have hRn := fun j ↦ hLR_ne (Or.inr (eR.symm j).property)
  have hL_adj : ∀ i : Fin L.card, (ahkDoubleStar p a b).Adj a (eL.symm i).val := fun i ↦ by
    have hv := (Finset.mem_filter.mp (eL.symm i).property).2
    exact ⟨hv.1.symm, Or.inr (Or.inr (Or.inl ⟨rfl, hv⟩))⟩
  have hR_adj : ∀ j : Fin R.card, (ahkDoubleStar p a b).Adj b (eR.symm j).val := fun j ↦ by
    have hv := (Finset.mem_filter.mp (eR.symm j).property).2
    exact ⟨hv.2.1.symm, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hv⟩))))⟩
  have hmem_or : ∀ v : V, v ≠ a → v ≠ b → v ∈ L ∨ v ∈ R := fun v hva hvb ↦ by
    rcases lt_or_gt_of_ne (ahkDoubleStar_areaForm_ne_zero hp hab hva hvb) with hlt | hgt
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hva, hvb, hlt⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hva, hvb, hgt⟩)
  let equiv : Option (Fin L.card) ⊕ Option (Fin R.card) ≃ V :=
    { toFun
        | .inl none => a | .inl (some i) => (eL.symm i).val
        | .inr none => b | .inr (some j) => (eR.symm j).val
      invFun := fun v ↦
        if ha : v = a then .inl none else if hb : v = b then .inr none
        else if hvL : v ∈ L then .inl (some (eL ⟨v, hvL⟩))
        else .inr (some (eR ⟨v, (hmem_or v ha hb).resolve_left hvL⟩))
      left_inv := fun
        | .inl none => by simp
        | .inr none => by simp [hab.symm]
        | .inl (some i) => by simp [(hLn i).1, (hLn i).2, (eL.symm i).property]
        | .inr (some j) => by
          have hnot : (eR.symm j).val ∉ L := fun hL ↦ by
            have h1' := (Finset.mem_filter.mp hL).2.2.2
            have h2' := (Finset.mem_filter.mp (eR.symm j).property).2.2.2; linarith
          simp [(hRn j).1, (hRn j).2, hnot]
      right_inv := fun v ↦ by
        by_cases ha : v = a; · simp [ha]
        by_cases hb : v = b; · simp [hb, hab.symm]
        by_cases hvL : v ∈ L <;> simp [ha, hb, hvL] }
  have hnot_aR : ∀ j : Fin R.card, ¬ (ahkDoubleStar p a b).Adj a (eR.symm j).val :=
    fun j ⟨_, h⟩ ↦ by
      have hneg := (Finset.mem_filter.mp (eR.symm j).property).2.2.2
      rcases h with ⟨_, hq⟩ | ⟨hba, _⟩ | ⟨_, _, _, hp⟩ | ⟨hva, _⟩ | ⟨hba, _⟩ | ⟨hvb, _⟩ <;>
        first | exact (hRn j).2 hq | exact hab hba | exact (hRn j).1 hva |
          exact (hRn j).2 hvb | linarith
  have hnot_bL : ∀ i : Fin L.card, ¬ (ahkDoubleStar p a b).Adj b (eL.symm i).val :=
    fun i ⟨_, h⟩ ↦ by
      have hpos := (Finset.mem_filter.mp (eL.symm i).property).2.2.2
      rcases h with ⟨hba, _⟩ | ⟨_, hq⟩ | ⟨hba, _⟩ | ⟨hva, _⟩ | ⟨_, _, _, hn⟩ | ⟨hvb, _⟩ <;>
        first | exact hab hba.symm | exact (hLn i).1 hq | exact (hLn i).1 hva |
          exact (hLn i).2 hvb | linarith
  have hnot_leaf : ∀ {u v : V}, u ≠ a → u ≠ b → v ≠ a → v ≠ b →
      ¬ (ahkDoubleStar p a b).Adj u v := fun hua hub hva hvb ⟨_, h⟩ ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact hua h | exact hub h | exact hva h | exact hvb h
  refine ⟨L.card, R.card, ⟨RelIso.symm { toEquiv := equiv, map_rel_iff' := fun {x y} ↦ ?_ }⟩⟩
  rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j')
  · exact iff_of_false (ahkDoubleStar p a b).irrefl (by simp)
  · exact iff_of_true (hL_adj i') (by simp)
  · exact iff_of_true (ahkDoubleStar_adj_base p hab) (by simp)
  · exact iff_of_false (hnot_aR j') (by simp)
  · exact iff_of_true (hL_adj i).symm (by simp)
  · exact iff_of_false (hnot_leaf (hLn i).1 (hLn i).2 (hLn i').1 (hLn i').2) (by simp)
  · exact iff_of_false (fun h ↦ hnot_bL i h.symm) (by simp)
  · exact iff_of_false (hnot_leaf (hLn i).1 (hLn i).2 (hRn j').1 (hRn j').2) (by simp)
  · exact iff_of_true (ahkDoubleStar_adj_base p hab).symm (by simp)
  · exact iff_of_false (hnot_bL i') (by simp)
  · exact iff_of_false (ahkDoubleStar p a b).irrefl (by simp)
  · exact iff_of_true (hR_adj j') (by simp)
  · exact iff_of_false (fun h ↦ hnot_aR j h.symm) (by simp)
  · exact iff_of_false (hnot_leaf (hRn j).1 (hRn j).2 (hLn i').1 (hLn i').2) (by simp)
  · exact iff_of_true (hR_adj j).symm (by simp)
  · exact iff_of_false (hnot_leaf (hRn j).1 (hRn j).2 (hRn j').1 (hRn j').2) (by simp)

private lemma ahkDoubleStar_ediam_le_three {V : Type*} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) {a b : V} (hab : a ≠ b) :
    (ahkDoubleStar p a b).ediam ≤ 3 := by
  let T := ahkDoubleStar p a b
  have hside : ∀ v : V, T.edist v a ≤ 1 ∨ T.edist v b ≤ 1 := fun v ↦ by
    by_cases hva : v = a; · exact Or.inl (by simp [hva])
    by_cases hvb : v = b; · exact Or.inr (by simp [hvb])
    rcases lt_or_gt_of_ne (ahkDoubleStar_areaForm_ne_zero hp hab hva hvb) with hn | hp'
    · exact Or.inr (le_of_eq (edist_eq_one_iff_adj.mpr
        ⟨hvb, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hva, hvb, hn⟩))))⟩))
    · exact Or.inl (le_of_eq (edist_eq_one_iff_adj.mpr
        ⟨hva, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hva, hvb, hp'⟩)))⟩))
  have hed_ab : T.edist a b ≤ 1 :=
    le_of_eq (edist_eq_one_iff_adj.mpr (ahkDoubleStar_adj_base p hab))
  have hed_ba : T.edist b a ≤ 1 := by rw [T.edist_comm]; exact hed_ab
  refine ediam_le_of_edist_le fun u v ↦ ?_
  have hside' : ∀ x : V, T.edist a x ≤ 1 ∨ T.edist b x ≤ 1 := fun x ↦ by
    simpa [T.edist_comm] using hside x
  rcases hside u with hu | hu <;> rcases hside' v with hv | hv
  exacts [T.edist_triangle.trans ((add_le_add hu hv).trans (by decide)),
    T.edist_triangle.trans ((add_le_add hu
      (T.edist_triangle.trans (add_le_add hed_ab hv))).trans (by decide)),
    T.edist_triangle.trans ((add_le_add hu
      (T.edist_triangle.trans (add_le_add hed_ba hv))).trans (by decide)),
    T.edist_triangle.trans ((add_le_add hu hv).trans (by decide))]

private lemma ahkDoubleStar_adj_cases {V : Type*} {p : V → EuclideanSpace ℝ (Fin 2)}
    {a b u v : V} (h : (ahkDoubleStar p a b).Adj u v) :
    s(u, v) = s(a, b) ∨
    (∃ x, s(u, v) = s(a, x) ∧ x ≠ a ∧ x ≠ b ∧
      0 < stdPlaneOrientation.areaForm (p b -ᵥ p a) (p x -ᵥ p a)) ∨
    (∃ y, s(u, v) = s(b, y) ∧ y ≠ a ∧ y ≠ b ∧
      stdPlaneOrientation.areaForm (p b -ᵥ p a) (p y -ᵥ p a) < 0) := by
  rcases h.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩ |
      ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2, h3⟩
  exacts [Or.inl rfl, Or.inl Sym2.eq_swap, Or.inr (Or.inl ⟨v, rfl, h1, h2, h3⟩),
    Or.inr (Or.inl ⟨u, Sym2.eq_swap, h1, h2, h3⟩), Or.inr (Or.inr ⟨v, rfl, h1, h2, h3⟩),
    Or.inr (Or.inr ⟨u, Sym2.eq_swap, h1, h2, h3⟩)]

private lemma ahkDoubleStar_isPlane {V : Type*} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) {a b : V} :
    IsPlaneGeometricGraph (ahkDoubleStar p a b) p := by
  rw [isPlaneGeometricGraph_iff_not_areCrossingSegments hp]
  set ω := stdPlaneOrientation.areaForm
  have hcontra : ∀ {x y : V}, 0 < ω (p b -ᵥ p a) (p x -ᵥ p a) →
      ω (p b -ᵥ p a) (p y -ᵥ p a) < 0 → ¬ AreCrossingSegments (p a) (p x) (p b) (p y) := by
    rintro x y hpos hneg ⟨m, hm1, hm2, _⟩
    obtain ⟨t, ⟨ht0, _⟩, rfl⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hm1).1
    obtain ⟨s, ⟨hs0, _⟩, hms⟩ := (sbtw_iff_mem_image_Ioo_and_ne.mp hm2).1
    have h1 : 0 < ω (p b -ᵥ p a) (AffineMap.lineMap (p a) (p x) t -ᵥ p a) := by
      rw [AffineMap.lineMap_apply, vadd_vsub, map_smul, smul_eq_mul]; exact mul_pos ht0 hpos
    have h2 : ω (p b -ᵥ p a) (AffineMap.lineMap (p b) (p y) s -ᵥ p a) < 0 := by
      have hv : AffineMap.lineMap (p b) (p y) s -ᵥ p a =
          (1 - s) • (p b -ᵥ p a) + s • (p y -ᵥ p a) := by
        rw [AffineMap.lineMap_apply, vadd_vsub_assoc]; ext i
        simp only [vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hv, map_add, map_smul, map_smul, stdPlaneOrientation.areaForm_apply_self, smul_zero,
        zero_add, smul_eq_mul]; exact mul_neg_of_pos_of_neg hs0 hneg
    rw [hms] at h2; linarith
  have hmem : ∀ {u v c d : V}, s(u, v) = s(c, d) → c ∈ ({u, v} : Set V) ∧ d ∈ ({u, v} : Set V) :=
    fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  intro u₁ v₁ u₂ v₂ h1 h2 hdisj hcross
  have hcross_sym2 : ∀ {c₁ d₁ c₂ d₂ : V}, s(u₁, v₁) = s(c₁, d₁) → s(u₂, v₂) = s(c₂, d₂) →
      AreCrossingSegments (p c₁) (p d₁) (p c₂) (p d₂) := fun e1 e2 ↦ by
    rcases Sym2.eq_iff.mp e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hcross, hcross.swap_right, hcross.swap_left, hcross.swap_left.swap_right]
  have hn := Set.disjoint_left.mp hdisj
  rcases ahkDoubleStar_adj_cases h1 with e1 | ⟨x, e1, _, _, hpos1⟩ | ⟨y, e1, _, _, hneg1⟩ <;>
    rcases ahkDoubleStar_adj_cases h2 with e2 | ⟨x', e2, _, _, hpos2⟩ | ⟨y', e2, _, _, hneg2⟩
  exacts [hn (hmem e1).1 (hmem e2).1, hn (hmem e1).1 (hmem e2).1, hn (hmem e1).2 (hmem e2).1,
    hn (hmem e1).1 (hmem e2).1, hn (hmem e1).1 (hmem e2).1,
    hcontra hpos1 hneg2 (hcross_sym2 e1 e2), hn (hmem e1).1 (hmem e2).2,
    hcontra hpos2 hneg1 (hcross_sym2 e1 e2).symm, hn (hmem e1).1 (hmem e2).1]

private lemma ahkDoubleStar_crossEdges_iff {V : Type*} {p : V → EuclideanSpace ℝ (Fin 2)}
    {a₁ b₁ a₂ b₂ : V} (hcross : AreCrossingSegments (p a₁) (p b₁) (p a₂) (p b₂))
    {x y : V} (hx : x = a₁ ∨ x = b₁) (hy : y = a₂ ∨ y = b₂) :
    (ahkDoubleStar p a₁ b₁).Adj x y ↔ ¬ (ahkDoubleStar p a₂ b₂).Adj x y := by
  have hinj := hcross.injective_vertices
  have ha₁a₂ : a₁ ≠ a₂ := fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (hinj (congrArg p h))
  have ha₁b₂ : a₁ ≠ b₂ := fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (hinj (congrArg p h))
  have hb₁a₂ : b₁ ≠ a₂ := fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (hinj (congrArg p h))
  have hb₁b₂ : b₁ ≠ b₂ := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (hinj (congrArg p h))
  have ha₁b₁ : a₁ ≠ b₁ := fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (hinj (congrArg p h))
  have ha₂b₂ : a₂ ≠ b₂ := fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (hinj (congrArg p h))
  have hxy_ne : x ≠ y := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl; exacts [ha₁a₂, ha₁b₂, hb₁a₂, hb₁b₂]
  set ω := stdPlaneOrientation.areaForm
  set α₁ := ω (p b₁ -ᵥ p a₁) (p a₂ -ᵥ p a₁); set α₂ := ω (p b₁ -ᵥ p a₁) (p b₂ -ᵥ p a₁)
  set β₁ := ω (p b₂ -ᵥ p a₂) (p a₁ -ᵥ p a₂); set β₂ := ω (p b₂ -ᵥ p a₂) (p b₁ -ᵥ p a₂)
  obtain ⟨hα, hβ⟩ := areCrossingSegments_iff_areaForm_mul_neg.mp hcross
  have hid : α₂ - α₁ = β₁ - β₂ := by
    simp only [α₁, α₂, β₁, β₂, ω, stdPlaneOrientation_areaForm_apply, vsub_eq_sub, PiLp.sub_apply]
    ring
  have hadj : ∀ {c d u v : V}, u ≠ v → v ≠ c → v ≠ d →
      ((ahkDoubleStar p c d).Adj u v ↔
        (u = c ∧ 0 < ω (p d -ᵥ p c) (p v -ᵥ p c)) ∨
        (u = d ∧ ω (p d -ᵥ p c) (p v -ᵥ p c) < 0)) := fun huv hvc hvd ↦ by
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨huv, ?_⟩⟩
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, _, _, hp⟩ | ⟨h, _⟩ | ⟨rfl, _, _, hn⟩ | ⟨h, _⟩
      exacts [(hvd h).elim, (hvc h).elim, Or.inl ⟨rfl, hp⟩, (hvc h).elim,
        Or.inr ⟨rfl, hn⟩, (hvd h).elim]
    · rcases h with ⟨rfl, hp⟩ | ⟨rfl, hn⟩
      exacts [Or.inr (Or.inr (Or.inl ⟨rfl, hvc, hvd, hp⟩)),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hvc, hvd, hn⟩))))]
  have hy_ne : y ≠ a₁ ∧ y ≠ b₁ := by
    rcases hy with rfl | rfl; exacts [⟨ha₁a₂.symm, hb₁a₂.symm⟩, ⟨ha₁b₂.symm, hb₁b₂.symm⟩]
  have hx_ne : x ≠ a₂ ∧ x ≠ b₂ := by
    rcases hx with rfl | rfl; exacts [⟨ha₁a₂, ha₁b₂⟩, ⟨hb₁a₂, hb₁b₂⟩]
  rw [hadj hxy_ne hy_ne.1 hy_ne.2, adj_comm, hadj hxy_ne.symm hx_ne.1 hx_ne.2]
  rcases mul_neg_iff.mp (show α₁ * α₂ < 0 from hα) with
      ⟨hα₁_pos, hα₂_neg⟩ | ⟨hα₁_neg, hα₂_pos⟩ <;>
    rcases mul_neg_iff.mp (show β₁ * β₂ < 0 from hβ) with
      ⟨hβ₁_pos, hβ₂_neg⟩ | ⟨hβ₁_neg, hβ₂_pos⟩
  · exfalso; linarith
  · rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp only [hx, hy, ha₁b₁, ha₁b₁.symm, ha₂b₂, ha₂b₂.symm,
        true_and, false_and, or_false, false_or]
    exacts [iff_of_true hα₁_pos (not_lt_of_gt hβ₁_neg),
      iff_of_false (not_lt_of_gt hα₂_neg) (not_not.mpr hβ₁_neg),
      iff_of_false (not_lt_of_gt hα₁_pos) (not_not.mpr hβ₂_pos),
      iff_of_true hα₂_neg (not_lt_of_gt hβ₂_pos)]
  · rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      simp only [hx, hy, ha₁b₁, ha₁b₁.symm, ha₂b₂, ha₂b₂.symm,
        true_and, false_and, or_false, false_or]
    exacts [iff_of_false (not_lt_of_gt hα₁_neg) (not_not.mpr hβ₁_pos),
      iff_of_true hα₂_pos (not_lt_of_gt hβ₁_pos),
      iff_of_true hα₁_neg (not_lt_of_gt hβ₂_neg),
      iff_of_false (not_lt_of_gt hα₂_pos) (not_not.mpr hβ₂_neg)]
  · exfalso; linarith

private lemma ahkDoubleStar_disjoint_edgeSet {V : Type*} {p : V → EuclideanSpace ℝ (Fin 2)}
    {a₁ b₁ a₂ b₂ : V} (hcross : AreCrossingSegments (p a₁) (p b₁) (p a₂) (p b₂)) :
    Disjoint (ahkDoubleStar p a₁ b₁).edgeSet (ahkDoubleStar p a₂ b₂).edgeSet := by
  have hinj := hcross.injective_vertices
  have ha₁a₂ : a₁ ≠ a₂ := fun h ↦ (by decide : (0 : Fin 4) ≠ 2) (hinj (congrArg p h))
  have ha₁b₂ : a₁ ≠ b₂ := fun h ↦ (by decide : (0 : Fin 4) ≠ 3) (hinj (congrArg p h))
  have hb₁a₂ : b₁ ≠ a₂ := fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (hinj (congrArg p h))
  have hb₁b₂ : b₁ ≠ b₂ := fun h ↦ (by decide : (1 : Fin 4) ≠ 3) (hinj (congrArg p h))
  have hend : ∀ {c d u v : V}, (ahkDoubleStar p c d).Adj u v → u = c ∨ u = d ∨ v = c ∨ v = d :=
    fun ⟨_, h⟩ ↦ by
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  refine Set.disjoint_left.mpr fun e he1 he2 ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeSet] at he1 he2
  have hcheck : ∀ {x y : V}, (ahkDoubleStar p a₁ b₁).Adj x y →
      (ahkDoubleStar p a₂ b₂).Adj x y → (x = a₁ ∨ x = b₁) → False := fun {x y} hxy1 hxy2 hx1 ↦ by
    have hnot2 : ¬ (x = a₂ ∨ x = b₂) := fun hx2 ↦ by
      rcases hx1 with rfl | rfl <;> rcases hx2 with hx2 | hx2
      exacts [ha₁a₂ hx2, ha₁b₂ hx2, hb₁a₂ hx2, hb₁b₂ hx2]
    have hy2 : y = a₂ ∨ y = b₂ := by
      rcases hend hxy2 with h | h | h | h
      exacts [(hnot2 (Or.inl h)).elim, (hnot2 (Or.inr h)).elim, Or.inl h, Or.inr h]
    exact (ahkDoubleStar_crossEdges_iff hcross hx1 hy2).mp hxy1 hxy2
  rcases hend he1 with rfl | rfl | rfl | rfl
  exacts [hcheck he1 he2 (Or.inl rfl), hcheck he1 he2 (Or.inr rfl),
    hcheck he1.symm he2.symm (Or.inl rfl), hcheck he1.symm he2.symm (Or.inr rfl)]

private lemma crossingFamily_pair_crossing {V : Type*} {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) {F : Finset (Sym2 V)}
    (hF_cross : IsCrossingFamily (F.image (Sym2.map p))) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ F) (he₂ : e₂ ∈ F) (hne : e₁ ≠ e₂) :
    AreCrossingSegments (p e₁.out.1) (p e₁.out.2) (p e₂.out.1) (p e₂.out.2) := by
  have hpinj : Function.Injective p := hp.injective (by decide)
  obtain ⟨a, b, c, d, hab, hcd, hcross⟩ := hF_cross.2 _ (Finset.mem_image_of_mem _ he₁) _
    (Finset.mem_image_of_mem _ he₂) ((Sym2.map.injective hpinj).ne hne)
  have h1 : s(p e₁.out.1, p e₁.out.2) = s(a, b) := by rw [← Sym2.map_mk, sym2_mk_out, hab]
  have h2 : s(p e₂.out.1, p e₂.out.2) = s(c, d) := by rw [← Sym2.map_mk, sym2_mk_out, hcd]
  rcases Sym2.eq_iff.mp h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases Sym2.eq_iff.mp h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rw [ha, hb, hc, hd]
  exacts [hcross, hcross.swap_right, hcross.swap_left, hcross.swap_left.swap_right]

/-- **Alon--Hajiaghayi--Keller Edge-Disjoint Double-Star Theorem**: given a finite point set `V`
in general position in `ℝ²` and a crossing family `F` of `k` edges on `V`, there exist `k`
edge-disjoint plane spanning double stars of diameter (and extended diameter) at most `3`. -/
theorem exists_edgeDisjoint_plane_spanning_double_star_of_crossingFamily
    {V : Type*} [Finite V] {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) {F : Finset (Sym2 V)}
    (hF_cross : IsCrossingFamily (F.image (Sym2.map p))) :
    ∃ T : Fin F.card → SimpleGraph V,
      (∀ i, (T i).IsTree) ∧ (∀ i, IsPlaneGeometricGraph (T i) p) ∧
      (∀ i, (T i).diam ≤ 3 ∧ (T i).ediam ≤ 3) ∧
      (∀ i, ∃ m n : ℕ, Nonempty ((T i) ≃g doubleStar m n)) ∧
      Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet := by
  classical
  let eEquiv := F.equivFin; let vert : Fin F.card → V × V := fun i ↦ (eEquiv.symm i).val.out
  have hvert_ne : ∀ i, (vert i).1 ≠ (vert i).2 := fun i heq ↦
    hF_cross.1 _ (Finset.mem_image_of_mem _ (eEquiv.symm i).property) <| by
      rw [← sym2_mk_out (eEquiv.symm i).val,
        show (eEquiv.symm i).val.out.1 = (eEquiv.symm i).val.out.2 from heq, Sym2.map_mk]; simp
  let T : Fin F.card → SimpleGraph V := fun i ↦ ahkDoubleStar p (vert i).1 (vert i).2
  have hiso : ∀ i, ∃ m n : ℕ, Nonempty (T i ≃g doubleStar m n) :=
    fun i ↦ ahkDoubleStar_exists_iso_doubleStar hp (hvert_ne i)
  refine ⟨T, ?_, fun _ ↦ ahkDoubleStar_isPlane hp, ?_, hiso, ?_⟩
  · intro i; obtain ⟨m, n, ⟨e⟩⟩ := hiso i; exact e.isTree_iff.mpr (isTree_doubleStar m n)
  · intro i; have hed := ahkDoubleStar_ediam_le_three hp (hvert_ne i)
    exact ⟨by simpa [_root_.SimpleGraph.diam] using ENat.toNat_le_of_le_natCast hed, hed⟩
  · intro i j hij
    exact ahkDoubleStar_disjoint_edgeSet (crossingFamily_pair_crossing hp hF_cross
      (eEquiv.symm i).property (eEquiv.symm j).property fun heq ↦ hij (eEquiv.symm.injective
          (Subtype.ext heq)))

/-- **Bose--Hurtado--Rivera-Campo--Wood Plane Tree Partition Theorem**: given a finite point set
`V` in general position in `ℝ²` and a crossing family `F` of `k` edges on `V`, the complete graph
`⊤ : SimpleGraph V` can be edge-partitioned into `|V| - k` plane trees (in particular, fewer than
`|V|` trees whenever `1 ≤ F.card`). -/
theorem exists_plane_tree_partition_of_crossingFamily
    {V : Type*} [Fintype V] {p : V → EuclideanSpace ℝ (Fin 2)}
    (hp : EuclideanSpace.InGeneralPosition p) {F : Finset (Sym2 V)}
    (hF_cross : IsCrossingFamily (F.image (Sym2.map p))) :
    ∃ T : Fin (Fintype.card V - F.card) → (⊤ : SimpleGraph V).Subgraph,
      (∀ i, (T i).coe.IsTree) ∧
      (∀ i, IsPlaneGeometricGraph (T i).coe (p ∘ Subtype.val)) ∧
      Pairwise (fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) ∧
      (∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ i, e ∈ (T i).edgeSet) ∧
      (∀ i, (T i).edgeSet ⊆ (⊤ : SimpleGraph V).edgeSet) := by
  classical
  have hpinj : Function.Injective p := hp.injective (by decide)
  have hF_not_diag : ∀ e ∈ F, ¬ e.IsDiag := fun e he he_diag ↦
    hF_cross.1 _ (Finset.mem_image_of_mem _ he) he_diag.map
  have h2k_le : 2 * F.card ≤ Fintype.card V := by
    have hle := hF_cross.card_mul_two_le_card (P := Finset.univ.image p) fun _ he' x hx ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he'
      obtain ⟨v, _, rfl⟩ := Sym2.mem_map.mp hx
      exact Finset.mem_image_of_mem p (Finset.mem_univ v)
    rwa [Finset.card_image_of_injective _ (Sym2.map.injective hpinj),
      Finset.card_image_of_injective _ hpinj, Finset.card_univ] at hle
  let Ufin : Finset V := F.biUnion Sym2.toFinset
  let eEquiv := F.equivFin; let vert : Fin F.card → V × V := fun i ↦ (eEquiv.symm i).val.out
  have hvert_eq : ∀ i, s((vert i).1, (vert i).2) = (eEquiv.symm i).val := fun i ↦ sym2_mk_out _
  have hvert_mem : ∀ i, (vert i).1 ∈ Ufin ∧ (vert i).2 ∈ Ufin := fun i ↦
    ⟨Finset.mem_biUnion.mpr ⟨_, (eEquiv.symm i).property, Sym2.mem_toFinset.mpr
        (Sym2.out_fst_mem _)⟩,
     Finset.mem_biUnion.mpr ⟨_, (eEquiv.symm i).property, Sym2.mem_toFinset.mpr
         (Sym2.out_snd_mem _)⟩⟩
  have hvert_ne : ∀ i, (vert i).1 ≠ (vert i).2 := fun i heq ↦
    hF_not_diag _ (eEquiv.symm i).property (by rw [← hvert_eq i, heq]; simp)
  have hcross_pair : ∀ {i j : Fin F.card}, i ≠ j →
      AreCrossingSegments (p (vert i).1) (p (vert i).2) (p (vert j).1) (p (vert j).2) :=
    fun {i j} hij ↦ crossingFamily_pair_crossing hp hF_cross (eEquiv.symm i).property
        (eEquiv.symm j).property
      (fun heq ↦ hij (eEquiv.symm.injective (Subtype.ext heq)))
  have hU_card : Ufin.card = 2 * F.card := crossingFamily_card_biUnion hpinj hF_cross hF_not_diag
  let Wfin : Finset V := Finset.univ \ Ufin
  have hW_card : Wfin.card = Fintype.card V - 2 * F.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hU_card]
  let eW := Wfin.equivFin.trans (finCongr hW_card)
  let w : Fin (Fintype.card V - 2 * F.card) → V := fun r ↦ (eW.symm r).val
  have hw_inj : Function.Injective w := Subtype.val_injective.comp eW.symm.injective
  have hw_notU : ∀ r, w r ∉ Ufin := fun r ↦ (Finset.mem_sdiff.mp (eW.symm r).property).2
  have hnotU_mem : ∀ v : V, v ∉ Ufin → ∃ r, w r = v := fun v hv ↦
    ⟨eW ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩,
      congrArg Subtype.val (eW.symm_apply_apply _)⟩
  let T_cross : Fin F.card → (⊤ : SimpleGraph V).Subgraph := fun i ↦
    { verts := (Ufin : Set V)
      Adj := fun u v ↦ u ∈ Ufin ∧ v ∈ Ufin ∧ (ahkDoubleStar p (vert i).1 (vert i).2).Adj u v
      adj_sub := fun h ↦ h.2.2.ne, edge_vert := fun h ↦ h.1
      symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩ }
  let V_star : Fin (Fintype.card V - 2 * F.card) → Set V := fun r ↦
    (Ufin : Set V) ∪ {x | ∃ s : Fin (Fintype.card V - 2 * F.card), r ≤ s ∧ w s = x}
  have hw_mem_Vstar : ∀ r, w r ∈ V_star r := fun r ↦ Or.inr ⟨r, le_rfl, rfl⟩
  let T_star : Fin (Fintype.card V - 2 * F.card) → (⊤ : SimpleGraph V).Subgraph := fun r ↦
    { verts := V_star r
      Adj := fun u v ↦ u ∈ V_star r ∧ v ∈ V_star r ∧ u ≠ v ∧ (u = w r ∨ v = w r)
      adj_sub := fun h ↦ h.2.2.1, edge_vert := fun h ↦ h.1
      symm := ⟨fun _ _ ⟨hu, hv, hne, hor⟩ ↦ ⟨hv, hu, hne.symm, hor.symm⟩⟩ }
  have hpU : EuclideanSpace.InGeneralPosition (p ∘ (Subtype.val : Ufin → V)) :=
    hp.comp_injective Subtype.val_injective
  have hT_cross_coe : ∀ i, (T_cross i).coe = ahkDoubleStar (p ∘ Subtype.val)
      ⟨(vert i).1, (hvert_mem i).1⟩ ⟨(vert i).2, (hvert_mem i).2⟩ := fun i ↦ by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Subgraph.coe_adj, T_cross, ahkDoubleStar, Function.comp_apply, ne_eq,
      Subtype.ext_iff, show u ∈ Ufin from hu, show v ∈ Ufin from hv, true_and]
  have hT_star_coe : ∀ r, (T_star r).coe = starGraph ⟨w r, hw_mem_Vstar r⟩ := fun r ↦ by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Subgraph.coe_adj, T_star, starGraph_adj, Subtype.ext_iff, hu, hv, true_and, ne_eq]
  let idxEquiv : Fin F.card ⊕ Fin (Fintype.card V - 2 * F.card) ≃
      Fin (Fintype.card V - F.card) := finSumFinEquiv.trans (finCongr (by omega))
  let T : Fin (Fintype.card V - F.card) → (⊤ : SimpleGraph V).Subgraph :=
    Sum.elim T_cross T_star ∘ idxEquiv.symm
  refine ⟨T, ?_, ?_, ?_, ?_, fun i ↦ (T i).edgeSet_subset⟩
  · intro i; dsimp only [T, Function.comp_apply]; rcases idxEquiv.symm i with i₁ | r
    · rw [Sum.elim_inl, hT_cross_coe i₁]
      obtain ⟨m, n, ⟨e⟩⟩ := ahkDoubleStar_exists_iso_doubleStar hpU
        (a := ⟨(vert i₁).1, (hvert_mem i₁).1⟩) (b := ⟨(vert i₁).2, (hvert_mem i₁).2⟩)
        (fun heq ↦ hvert_ne i₁ (congrArg Subtype.val heq))
      exact e.isTree_iff.mpr (isTree_doubleStar m n)
    · rw [Sum.elim_inr, hT_star_coe r]; exact isTree_starGraph _
  · intro i; dsimp only [T, Function.comp_apply]; rcases idxEquiv.symm i with i₁ | r
    · rw [Sum.elim_inl, hT_cross_coe i₁]; exact ahkDoubleStar_isPlane hpU
    · rw [Sum.elim_inr, hT_star_coe r]
      exact isPlaneGeometricGraph_starGraph (hp.comp_injective Subtype.val_injective) _
  · intro i j hij
    have hne_s := idxEquiv.symm.injective.ne hij
    have hcs : ∀ i₁ r, Disjoint (T_cross i₁).edgeSet (T_star r).edgeSet := fun i₁ r ↦
      Set.disjoint_left.mpr fun e he1 he2 ↦ by
        induction e using Sym2.ind with | _ u v =>
        rw [Subgraph.mem_edgeSet] at he1 he2
        rcases he2.2.2.2 with rfl | rfl <;> [exact hw_notU r he1.1; exact hw_notU r he1.2.1]
    have hstar_disj : ∀ a b : Fin (Fintype.card V - 2 * F.card), a < b →
        Disjoint (T_star a).edgeSet (T_star b).edgeSet := fun a b hab_lt ↦
      Set.disjoint_left.mpr fun e hea heb ↦ by
        induction e using Sym2.ind with | _ u v =>
        rw [Subgraph.mem_edgeSet] at hea heb
        have hnot : w a ∉ V_star b := fun h ↦
          h.elim (hw_notU a) fun ⟨s, hbs, hws⟩ ↦ absurd (hw_inj hws) (by omega)
        rcases hea.2.2.2 with rfl | rfl <;> [exact hnot heb.1; exact hnot heb.2.1]
    dsimp only [T, Function.comp_apply]
    rcases hi : idxEquiv.symm i with i₁ | r₁ <;> rcases hj : idxEquiv.symm j with i₂ | r₂
    · have hij' : i₁ ≠ i₂ := fun h ↦ hne_s (by rw [hi, hj, h])
      refine Set.disjoint_left.mpr fun e he1 he2 ↦ ?_
      induction e using Sym2.ind with | _ u v =>
      rw [Subgraph.mem_edgeSet] at he1 he2
      exact Set.disjoint_left.mp (ahkDoubleStar_disjoint_edgeSet (hcross_pair hij'))
        ((mem_edgeSet _).mpr he1.2.2) ((mem_edgeSet _).mpr he2.2.2)
    · exact hcs i₁ r₂
    · exact (hcs i₂ r₁).symm
    · rcases lt_or_gt_of_ne (fun (h : r₁ = r₂) ↦ hne_s (by rw [hi, hj, h])) with hlt | hgt
      exacts [hstar_disj r₁ r₂ hlt, (hstar_disj r₂ r₁ hgt).symm]
  · intro e he
    induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := (_root_.SimpleGraph.mem_edgeSet (G := ⊤)).mp he
    have hmem_cross : ∀ i₁ {u v}, u ∈ Ufin → v ∈ Ufin →
        (ahkDoubleStar p (vert i₁).1 (vert i₁).2).Adj u v → ∃ i, s(u, v) ∈ (T i).edgeSet :=
      fun i₁ {u v} hu hv h ↦ ⟨idxEquiv (.inl i₁), by simpa [T] using ⟨hu, hv, h⟩⟩
    have hmem_star : ∀ r {u v}, u ∈ V_star r → v ∈ V_star r → u ≠ v →
        (u = w r ∨ v = w r) → ∃ i, s(u, v) ∈ (T i).edgeSet :=
      fun r {u v} hu hv hn ho ↦ ⟨idxEquiv (.inr r), by simpa [T] using ⟨hu, hv, hn, ho⟩⟩
    by_cases hxU : x ∈ Ufin <;> by_cases hyU : y ∈ Ufin
    · obtain ⟨e₁, he₁, hxe₁⟩ := Finset.mem_biUnion.mp hxU
      obtain ⟨e₂, he₂, hye₂⟩ := Finset.mem_biUnion.mp hyU
      let i₁ := eEquiv ⟨e₁, he₁⟩; let i₂ := eEquiv ⟨e₂, he₂⟩
      have hx₁ : x = (vert i₁).1 ∨ x = (vert i₁).2 := Sym2.mem_iff.mp <|
        (by simpa [i₁] using hvert_eq i₁ : s((vert i₁).1, (vert i₁).2) = e₁).symm ▸
          Sym2.mem_toFinset.mp hxe₁
      have hy₂ : y = (vert i₂).1 ∨ y = (vert i₂).2 := Sym2.mem_iff.mp <|
        (by simpa [i₂] using hvert_eq i₂ : s((vert i₂).1, (vert i₂).2) = e₂).symm ▸
          Sym2.mem_toFinset.mp hye₂
      by_cases h12 : i₁ = i₂
      · refine hmem_cross i₁ hxU hyU ?_
        rcases hx₁ with rfl | rfl <;> rcases h12 ▸ hy₂ with rfl | rfl
        exacts [absurd rfl hxy, ahkDoubleStar_adj_base p (hvert_ne i₁),
          (ahkDoubleStar_adj_base p (hvert_ne i₁)).symm, absurd rfl hxy]
      · by_cases hadj₁ : (ahkDoubleStar p (vert i₁).1 (vert i₁).2).Adj x y
        · exact hmem_cross i₁ hxU hyU hadj₁
        · exact hmem_cross i₂ hxU hyU
            (not_not.mp ((ahkDoubleStar_crossEdges_iff (hcross_pair h12) hx₁ hy₂).not.mp hadj₁))
    · obtain ⟨r, hr⟩ := hnotU_mem y hyU
      exact hmem_star r (Or.inl hxU) (hr ▸ hw_mem_Vstar r) hxy (Or.inr hr.symm)
    · obtain ⟨r, hr⟩ := hnotU_mem x hxU
      exact hmem_star r (hr ▸ hw_mem_Vstar r) (Or.inl hyU) hxy (Or.inl hr.symm)
    · obtain ⟨r₁, hr₁⟩ := hnotU_mem x hxU; obtain ⟨r₂, hr₂⟩ := hnotU_mem y hyU
      rcases lt_or_gt_of_ne (fun (heq : r₁ = r₂) ↦ hxy (hr₁.symm.trans (heq ▸ hr₂))) with h | h
      · exact hmem_star r₁ (hr₁ ▸ hw_mem_Vstar r₁) (Or.inr ⟨r₂, le_of_lt h, hr₂⟩)
          hxy (Or.inl hr₁.symm)
      · exact hmem_star r₂ (Or.inr ⟨r₁, le_of_lt h, hr₁⟩) (hr₂ ▸ hw_mem_Vstar r₂)
          hxy (Or.inr hr₂.symm)

end Decompositions

end PaperLib.SimpleGraph

end

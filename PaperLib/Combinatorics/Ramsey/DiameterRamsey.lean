module

public import PaperLib.Geometry.Convex.Jung
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Triangle

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Diameter-Ramsey Point Configurations and the Corsten–Frankl Circumradius Obstruction

This module develops the theory of Euclidean Ramsey and diameter-Ramsey finite point
configurations in Euclidean spaces under standard Lean axioms, following Erdős, Graham,
Montgomery, Rothschild, Spencer, and Straus (*J. Combin. Theory Ser. A* 14, 1973, 341–363),
Frankl, Pach, Reiher, and Rödl (*Connections in Discrete Mathematics*, Cambridge Univ. Press,
2018, 259–277), and Corsten and Frankl (*European J. Combin.* 71, 2018, 51–54):

1. **Euclidean Ramsey and diameter-Ramsey predicates**: `EuclideanGeometry.IsEuclideanRamsey` and
   `EuclideanGeometry.IsDiameterRamsey`, together with `_def` and `_iff` API
   lemmas, monotonicity (`IsDiameterRamsey.isEuclideanRamsey`), invariance under isometric
   equivalences (`IsDiameterRamsey.of_isometryEquiv`), invariance under nonzero scalar dilations
   (`IsDiameterRamsey.smul`, `isDiameterRamsey_smul_iff`), an indexed-configuration introduction
   criterion (`isDiameterRamsey_range_of_forall_coloring`), and unconditional proofs for singletons
   and two-point configurations (`isDiameterRamsey_singleton`, `isDiameterRamsey_pair`).
2. **Corsten–Frankl circumradius obstruction**: if a configuration `P` lies on a sphere of radius
   `ρ > Metric.diam P / √2` centered at a point `o ∈ affineSpan ℝ P`, then `P` is not
   diameter-Ramsey (`not_isDiameterRamsey_of_cospherical_radius_gt`, unit-diameter specialization
   `not_isDiameterRamsey_of_diam_eq_one_of_cospherical_radius_gt`, and simplex specialization
   `Affine.Simplex.not_isDiameterRamsey_of_circumradius_gt`), proved by combining Jung's
   enclosing-ball theorem (`Metric.subset_closedBall_circumcenter_jung`) with radial shell
   colorings and affine inner-product variance identities.
3. **Obtuse triangles and the Corsten–Frankl simplex conjecture**: for any obtuse Euclidean
   triangle, the circumcenter lies strictly outside the convex hull of the vertices
   (`Affine.Triangle.circumcenter_notMem_convexHull_of_pi_div_two_lt_angle`); we formulate
   `EuclideanGeometry.CorstenFranklSimplexConjecture` (Corsten and Frankl, 2018), prove its
   `1`-simplex base case unconditionally
   (`isDiameterRamsey_and_circumcenter_mem_convexHull_simplex_one`), and construct an explicit
   planar obtuse triangle witnessing both circumradius obstruction and exterior circumcenter
   (`exists_triangle_not_isDiameterRamsey`).

## Main declarations

- `EuclideanGeometry.IsEuclideanRamsey`, `EuclideanGeometry.isEuclideanRamsey_def`,
  `EuclideanGeometry.isEuclideanRamsey_iff`.
- `EuclideanGeometry.IsDiameterRamsey`, `EuclideanGeometry.isDiameterRamsey_def`,
  `EuclideanGeometry.isDiameterRamsey_iff`, `EuclideanGeometry.IsDiameterRamsey.isEuclideanRamsey`,
  `EuclideanGeometry.IsDiameterRamsey.of_isometryEquiv`,
  `EuclideanGeometry.IsDiameterRamsey.smul`, `EuclideanGeometry.isDiameterRamsey_smul_iff`,
  `EuclideanGeometry.isDiameterRamsey_range_of_forall_coloring`,
  `EuclideanGeometry.isDiameterRamsey_singleton`, `EuclideanGeometry.isDiameterRamsey_pair`.
- `EuclideanGeometry.not_isDiameterRamsey_of_cospherical_radius_gt`,
  `EuclideanGeometry.not_isDiameterRamsey_of_diam_eq_one_of_cospherical_radius_gt`,
  `Affine.Simplex.not_isDiameterRamsey_of_circumradius_gt`.
- `Affine.Triangle.circumcenter_notMem_convexHull_of_pi_div_two_lt_angle`,
  `EuclideanGeometry.CorstenFranklSimplexConjecture`,
  `EuclideanGeometry.corstenFranklSimplexConjecture_def`,
  `EuclideanGeometry.corstenFranklSimplexConjecture_iff`,
  `EuclideanGeometry.isDiameterRamsey_and_circumcenter_mem_convexHull_simplex_one`,
  `EuclideanGeometry.exists_triangle_not_isDiameterRamsey`.

## References

* Yaping Mao, *Diameter-Ramsey triangles below the $135^\circ$ threshold*, arXiv:2604.22090
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Set
open scoped EuclideanGeometry RealInnerProductSpace

namespace EuclideanGeometry

/-! ### 1. Euclidean Ramsey and Diameter-Ramsey Predicates, Invariance, and Base Cases -/

section MetricPredicates

variable {E E₁ E₂ : Type*} [MetricSpace E] [MetricSpace E₁] [MetricSpace E₂]

/-- A configuration `P : Set E` is **Euclidean Ramsey** (Erdős–Graham–Montgomery–Rothschild–
Spencer–Straus, 1973) if `P` is finite and nonempty, and for every number of colors `r ≥ 2` there
exists a finite nonempty host set `R` in some finite-dimensional Euclidean space
`EuclideanSpace ℝ (Fin D)` every `r`-coloring of which contains a monochromatic isometric copy of
`P`. -/
def IsEuclideanRamsey (P : Set E) : Prop :=
  P.Finite ∧ P.Nonempty ∧
    ∀ r : ℕ, 2 ≤ r →
      ∃ (D : ℕ) (R : Finset (EuclideanSpace ℝ (Fin D))),
        R.Nonempty ∧
        ∀ c : R → Fin r, ∃ (col : Fin r) (Q : Set (EuclideanSpace ℝ (Fin D))),
          Q ⊆ (R : Set (EuclideanSpace ℝ (Fin D))) ∧
          Nonempty (P ≃ᵢ Q) ∧
          ∀ (x : EuclideanSpace ℝ (Fin D)) (hx : x ∈ R), x ∈ Q → c ⟨x, hx⟩ = col

/-- Definitional unfolding of `EuclideanGeometry.IsEuclideanRamsey`. -/
theorem isEuclideanRamsey_def (P : Set E) :
    IsEuclideanRamsey P =
      (P.Finite ∧ P.Nonempty ∧
        ∀ r : ℕ, 2 ≤ r →
          ∃ (D : ℕ) (R : Finset (EuclideanSpace ℝ (Fin D))),
            R.Nonempty ∧
            ∀ c : R → Fin r, ∃ (col : Fin r) (Q : Set (EuclideanSpace ℝ (Fin D))),
              Q ⊆ (R : Set (EuclideanSpace ℝ (Fin D))) ∧
              Nonempty (P ≃ᵢ Q) ∧
              ∀ (x : EuclideanSpace ℝ (Fin D)) (hx : x ∈ R), x ∈ Q → c ⟨x, hx⟩ = col) := by
  rfl

/-- Logical characterization of `EuclideanGeometry.IsEuclideanRamsey`. -/
theorem isEuclideanRamsey_iff {P : Set E} :
    IsEuclideanRamsey P ↔
      P.Finite ∧ P.Nonempty ∧
        ∀ r : ℕ, 2 ≤ r →
          ∃ (D : ℕ) (R : Finset (EuclideanSpace ℝ (Fin D))),
            R.Nonempty ∧
            ∀ c : R → Fin r, ∃ (col : Fin r) (Q : Set (EuclideanSpace ℝ (Fin D))),
              Q ⊆ (R : Set (EuclideanSpace ℝ (Fin D))) ∧
              Nonempty (P ≃ᵢ Q) ∧
              ∀ (x : EuclideanSpace ℝ (Fin D)) (hx : x ∈ R), x ∈ Q → c ⟨x, hx⟩ = col := by
  rfl

/-- Every Euclidean Ramsey configuration is finite. -/
theorem IsEuclideanRamsey.finite {P : Set E} (h : IsEuclideanRamsey P) : P.Finite := h.1

/-- Every Euclidean Ramsey configuration is nonempty. -/
theorem IsEuclideanRamsey.nonempty {P : Set E} (h : IsEuclideanRamsey P) : P.Nonempty := h.2.1

/-- A configuration `P : Set E` is **diameter-Ramsey** (Frankl–Pach–Reiher–Rödl, 2018) if `P` is
finite and nonempty, and for every number of colors `r ≥ 2` there exists a finite nonempty host set
`R` in some finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin D)` having exact diameter
`Metric.diam R = Metric.diam P` such that every `r`-coloring of `R` contains a monochromatic
isometric copy of `P`. -/
def IsDiameterRamsey (P : Set E) : Prop :=
  P.Finite ∧ P.Nonempty ∧
    ∀ r : ℕ, 2 ≤ r →
      ∃ (D : ℕ) (R : Finset (EuclideanSpace ℝ (Fin D))),
        R.Nonempty ∧
        Metric.diam (R : Set (EuclideanSpace ℝ (Fin D))) = Metric.diam P ∧
        ∀ c : R → Fin r, ∃ (col : Fin r) (Q : Set (EuclideanSpace ℝ (Fin D))),
          Q ⊆ (R : Set (EuclideanSpace ℝ (Fin D))) ∧
          Nonempty (P ≃ᵢ Q) ∧
          ∀ (x : EuclideanSpace ℝ (Fin D)) (hx : x ∈ R), x ∈ Q → c ⟨x, hx⟩ = col

/-- Definitional unfolding of `EuclideanGeometry.IsDiameterRamsey`. -/
theorem isDiameterRamsey_def (P : Set E) :
    IsDiameterRamsey P =
      (P.Finite ∧ P.Nonempty ∧
        ∀ r : ℕ, 2 ≤ r →
          ∃ (D : ℕ) (R : Finset (EuclideanSpace ℝ (Fin D))),
            R.Nonempty ∧
            Metric.diam (R : Set (EuclideanSpace ℝ (Fin D))) = Metric.diam P ∧
            ∀ c : R → Fin r, ∃ (col : Fin r) (Q : Set (EuclideanSpace ℝ (Fin D))),
              Q ⊆ (R : Set (EuclideanSpace ℝ (Fin D))) ∧
              Nonempty (P ≃ᵢ Q) ∧
              ∀ (x : EuclideanSpace ℝ (Fin D)) (hx : x ∈ R), x ∈ Q → c ⟨x, hx⟩ = col) := by
  rfl

/-- Logical characterization of `EuclideanGeometry.IsDiameterRamsey`. -/
theorem isDiameterRamsey_iff {P : Set E} :
    IsDiameterRamsey P ↔
      P.Finite ∧ P.Nonempty ∧
        ∀ r : ℕ, 2 ≤ r →
          ∃ (D : ℕ) (R : Finset (EuclideanSpace ℝ (Fin D))),
            R.Nonempty ∧
            Metric.diam (R : Set (EuclideanSpace ℝ (Fin D))) = Metric.diam P ∧
            ∀ c : R → Fin r, ∃ (col : Fin r) (Q : Set (EuclideanSpace ℝ (Fin D))),
              Q ⊆ (R : Set (EuclideanSpace ℝ (Fin D))) ∧
              Nonempty (P ≃ᵢ Q) ∧
              ∀ (x : EuclideanSpace ℝ (Fin D)) (hx : x ∈ R), x ∈ Q → c ⟨x, hx⟩ = col := by
  rfl

/-- Every diameter-Ramsey configuration is finite. -/
theorem IsDiameterRamsey.finite {P : Set E} (h : IsDiameterRamsey P) : P.Finite := h.1

/-- Every diameter-Ramsey configuration is nonempty. -/
theorem IsDiameterRamsey.nonempty {P : Set E} (h : IsDiameterRamsey P) : P.Nonempty := h.2.1

/-- Every diameter-Ramsey configuration is Euclidean Ramsey. -/
theorem IsDiameterRamsey.isEuclideanRamsey {P : Set E} (h : IsDiameterRamsey P) :
    IsEuclideanRamsey P := by
  refine ⟨h.1, h.2.1, fun r hr ↦ ?_⟩
  obtain ⟨D, R, hRne, _, hc⟩ := h.2.2 r hr
  exact ⟨D, R, hRne, hc⟩

private lemma diam_eq_of_isometryEquiv {P : Set E₁} {P' : Set E₂} (e : P ≃ᵢ P') :
    Metric.diam P = Metric.diam P' := by
  have he₁ : Metric.ediam P = Metric.ediam (Set.univ : Set P) := by
    simpa [Subtype.range_coe] using (isometry_subtypeVal (s := P)).ediam_range
  have he₂ : Metric.ediam P' = Metric.ediam (Set.univ : Set P) := by
    have hcomp : Isometry ((Subtype.val : P' → E₂) ∘ e) := isometry_subtypeVal.comp e.isometry
    have hrange : Set.range ((Subtype.val : P' → E₂) ∘ e) = P' := by
      rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    simpa [hrange] using hcomp.ediam_range
  simp only [Metric.diam, he₁, he₂]

/-- The diameter-Ramsey property is invariant under isometric equivalences of configurations. -/
theorem IsDiameterRamsey.of_isometryEquiv {P : Set E₁} {P' : Set E₂} (e : P ≃ᵢ P')
    (h : IsDiameterRamsey P) : IsDiameterRamsey P' := by
  have hfin : P'.Finite := by
    have := h.finite.to_subtype
    have := Finite.of_equiv P e.toEquiv
    exact Set.toFinite P'
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  have hne : P'.Nonempty := ⟨(e ⟨x₀, hx₀⟩).val, (e ⟨x₀, hx₀⟩).property⟩
  refine ⟨hfin, hne, fun r hr ↦ ?_⟩
  obtain ⟨D, R, hRne, hdiam, hc⟩ := h.2.2 r hr
  refine ⟨D, R, hRne, hdiam.trans (diam_eq_of_isometryEquiv e), fun c ↦ ?_⟩
  obtain ⟨col, Q, hQR, ⟨eQ⟩, hmono⟩ := hc c
  exact ⟨col, Q, hQR, ⟨e.symm.trans eQ⟩, hmono⟩

/-- Ergonomic criterion establishing `IsDiameterRamsey (Set.range v)` for an injective finite
family of points `v : ι → E` from monochromatic isometric index embeddings `f : ι → R`. -/
theorem isDiameterRamsey_range_of_forall_coloring {ι : Type*} [Finite ι] [Nonempty ι]
    {v : ι → E} (hv : Function.Injective v)
    (h : ∀ r : ℕ, 2 ≤ r →
      ∃ (D : ℕ) (R : Finset (EuclideanSpace ℝ (Fin D))),
        R.Nonempty ∧
        Metric.diam (R : Set (EuclideanSpace ℝ (Fin D))) = Metric.diam (Set.range v) ∧
        ∀ c : R → Fin r, ∃ (col : Fin r) (f : ι → EuclideanSpace ℝ (Fin D))
          (hf : ∀ i, f i ∈ R),
          (∀ i, c ⟨f i, hf i⟩ = col) ∧ (∀ i j, dist (f i) (f j) = dist (v i) (v j))) :
    IsDiameterRamsey (Set.range v) := by
  refine ⟨Set.finite_range v, Set.range_nonempty v, fun r hr ↦ ?_⟩
  obtain ⟨D, R, hRne, hdiam, hc⟩ := h r hr
  refine ⟨D, R, hRne, hdiam, fun c ↦ ?_⟩
  obtain ⟨col, f, hf, hcol, hdist⟩ := hc c
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hv
    rw [← dist_eq_zero, ← hdist i j, hij, dist_self]
  let ev : Set.range v ≃ Set.range f :=
    (Equiv.ofInjective v hv).symm.trans (Equiv.ofInjective f hfinj)
  have hiso : Isometry ev := by
    rw [isometry_iff_dist_eq]
    intro x y
    let i := (Equiv.ofInjective v hv).symm x
    let j := (Equiv.ofInjective v hv).symm y
    have hi : v i = x.val := congr_arg Subtype.val ((Equiv.ofInjective v hv).apply_symm_apply x)
    have hj : v j = y.val := congr_arg Subtype.val ((Equiv.ofInjective v hv).apply_symm_apply y)
    change dist (f i) (f j) = dist x.val y.val
    rw [hdist i j, hi, hj]
  refine ⟨col, Set.range f, Set.range_subset_iff.mpr hf,
    ⟨{ toEquiv := ev, isometry_toFun := hiso }⟩, ?_⟩
  rintro _ _ ⟨i, rfl⟩
  exact hcol i

/-- Every singleton `{x}` is diameter-Ramsey. -/
theorem isDiameterRamsey_singleton (x : E) : IsDiameterRamsey ({x} : Set E) := by
  have hrange : Set.range (fun _ : Unit ↦ x) = {x} := Set.range_const
  rw [← hrange]
  refine isDiameterRamsey_range_of_forall_coloring (fun a b _ ↦ Subsingleton.elim a b) ?_
  intro r _
  let R₀ : Finset (EuclideanSpace ℝ (Fin 1)) := {0}
  refine ⟨1, R₀, Finset.singleton_nonempty 0, ?_, fun c ↦ ?_⟩
  · simp [R₀, hrange]
  · refine ⟨c ⟨0, Finset.mem_singleton_self 0⟩, fun _ ↦ 0,
      fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ rfl, fun _ _ ↦ by simp⟩

private lemma norm_single_sub_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ = Real.sqrt 2 := by
  have hsq :
      ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real]
    simp [EuclideanSpace.inner_single_right, hij.symm]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Every two-point configuration `{x, y}` is diameter-Ramsey, witnessed in dimension `r + 1` by
the scaled standard basis simplex of edge length `dist x y`. -/
theorem isDiameterRamsey_pair (x y : E) : IsDiameterRamsey ({x, y} : Set E) := by
  by_cases hxy : x = y
  · rw [hxy, pair_eq_singleton]
    exact isDiameterRamsey_singleton y
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  let v : Fin 2 → E := ![x, y]
  have hv_range : Set.range v = {x, y} := by
    ext z
    simp [v, or_comm]
  have hv_inj : Function.Injective v := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v]
  rw [← hv_range]
  refine isDiameterRamsey_range_of_forall_coloring hv_inj (fun r hr ↦ ?_)
  let d := dist x y
  let g : Fin (r + 1) → EuclideanSpace ℝ (Fin (r + 1)) :=
    fun i ↦ (d / Real.sqrt 2) • EuclideanSpace.single i (1 : ℝ)
  have hg_dist : ∀ i j : Fin (r + 1), i ≠ j → dist (g i) (g j) = d := by
    intro i j hij
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hd_pos (Real.sqrt_pos.mpr zero_lt_two)),
      norm_single_sub_single hij, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have h0 : dist (g i) (g j) = 0 := by simp [hij]
    linarith [hg_dist i j hne]
  let R : Finset (EuclideanSpace ℝ (Fin (r + 1))) := Finset.univ.map ⟨g, hg_inj⟩
  have hRne : R.Nonempty := Finset.map_nonempty.mpr Finset.univ_nonempty
  have hR_coe : (R : Set (EuclideanSpace ℝ (Fin (r + 1)))) = Set.range g := by
    simp [R]
  have hdiamR :
      Metric.diam (R : Set (EuclideanSpace ℝ (Fin (r + 1)))) = Metric.diam (Set.range v) := by
    rw [hv_range, Metric.diam_pair, hR_coe]
    refine le_antisymm (Metric.diam_le_of_forall_dist_le hd_pos.le ?_) ?_
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      by_cases hij : i = j
      · simp [hij, hd_pos.le]
      · exact (hg_dist i j hij).le
    · have h01 : (⟨0, by omega⟩ : Fin (r + 1)) ≠ ⟨1, by omega⟩ := by simp
      change d ≤ Metric.diam (Set.range g)
      rw [← hR_coe, ← hg_dist ⟨0, by omega⟩ ⟨1, by omega⟩ h01]
      exact Metric.dist_le_diam_of_mem R.finite_toSet.isBounded
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ _)))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ (Finset.mem_univ _)))
  refine ⟨r + 1, R, hRne, hdiamR, fun c ↦ ?_⟩
  let c' : Fin (r + 1) → Fin r := fun i ↦ c ⟨g i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have hlt : Fintype.card (Fin r) < Fintype.card (Fin (r + 1)) := by simp
  obtain ⟨i, j, hij, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt c' hlt
  let f : Fin 2 → EuclideanSpace ℝ (Fin (r + 1)) := ![g i, g j]
  have hf : ∀ k : Fin 2, f k ∈ R := by
    intro k
    fin_cases k <;> exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  refine ⟨c' i, f, hf, ?_, ?_⟩
  · intro k
    fin_cases k
    · rfl
    · exact hcij.symm
  · intro a b
    fin_cases a <;> fin_cases b
    · simp
    · simp [f, v, hg_dist i j hij, d]
    · simp [f, v, dist_comm (g j) (g i), hg_dist i j hij, dist_comm y x, d]
    · simp

end MetricPredicates

section NormedScaling

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma diam_smul_image {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    (a : ℝ) (S : Set W) :
    Metric.diam ((a • ·) '' S) = |a| * Metric.diam S := by
  have hed : Metric.ediam ((a • ·) '' S) = ENNReal.ofReal |a| * Metric.ediam S := by
    simp only [Metric.ediam, iSup_image, edist_dist, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_eq_abs]
    calc
      (⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal (|a| * ‖x - y‖))
        = ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal |a| * ENNReal.ofReal ‖x - y‖ := by
          congr with x; congr with _; congr with y; congr with _
          exact ENNReal.ofReal_mul (abs_nonneg a)
      _ = ENNReal.ofReal |a| * ⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal ‖x - y‖ := by
          simp_rw [← ENNReal.mul_iSup]
  simp only [Metric.diam, hed, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg a)]

/-- Nonzero real scalar dilations preserve the diameter-Ramsey property. -/
theorem IsDiameterRamsey.smul {P : Set V} {a : ℝ} (ha : a ≠ 0) (h : IsDiameterRamsey P) :
    IsDiameterRamsey ((a • ·) '' P) := by
  have ha_abs : |a| ≠ 0 := abs_ne_zero.mpr ha
  refine ⟨h.finite.image _, h.nonempty.image _, fun r hr ↦ ?_⟩
  obtain ⟨D, R, hRne, hdiam, hc⟩ := h.2.2 r hr
  let emb : EuclideanSpace ℝ (Fin D) ↪ EuclideanSpace ℝ (Fin D) :=
    ⟨(|a| • ·), smul_right_injective _ ha_abs⟩
  let R' : Finset (EuclideanSpace ℝ (Fin D)) := R.map emb
  have hR'ne : R'.Nonempty := Finset.map_nonempty.mpr hRne
  have hR'coe : (R' : Set (EuclideanSpace ℝ (Fin D))) = (|a| • ·) '' (R : Set _) := by
    simp [R', emb]
  have hdiam' : Metric.diam (R' : Set (EuclideanSpace ℝ (Fin D))) = Metric.diam ((a • ·) '' P) := by
    rw [hR'coe, diam_smul_image, diam_smul_image, abs_abs, hdiam]
  refine ⟨D, R', hR'ne, hdiam', fun c' ↦ ?_⟩
  let c : R → Fin r := fun x ↦ c' ⟨|a| • x.val, Finset.mem_map_of_mem emb x.property⟩
  obtain ⟨col, Q, hQR, ⟨eQ⟩, hmono⟩ := hc c
  let Q' : Set (EuclideanSpace ℝ (Fin D)) := (|a| • ·) '' Q
  have hQ'R' : Q' ⊆ (R' : Set (EuclideanSpace ℝ (Fin D))) := by
    rw [hR'coe]
    exact Set.image_mono hQR
  let eqv : ((a • ·) '' P) ≃ Q' :=
    (Equiv.Set.image (a • ·) P (smul_right_injective _ ha)).symm.trans
      (eQ.toEquiv.trans (Equiv.Set.image (|a| • ·) Q (smul_right_injective _ ha_abs)))
  have hiso : Isometry eqv := by
    rw [isometry_iff_dist_eq]
    rintro ⟨_, p₁, hp₁, rfl⟩ ⟨_, p₂, hp₂, rfl⟩
    have h₁ : (Equiv.Set.image (a • ·) P (smul_right_injective _ ha)).symm
        ⟨a • p₁, ⟨p₁, hp₁, rfl⟩⟩ = ⟨p₁, hp₁⟩ :=
      (Equiv.Set.image (a • ·) P (smul_right_injective _ ha)).symm_apply_apply ⟨p₁, hp₁⟩
    have h₂ : (Equiv.Set.image (a • ·) P (smul_right_injective _ ha)).symm
        ⟨a • p₂, ⟨p₂, hp₂, rfl⟩⟩ = ⟨p₂, hp₂⟩ :=
      (Equiv.Set.image (a • ·) P (smul_right_injective _ ha)).symm_apply_apply ⟨p₂, hp₂⟩
    simp only [eqv, Equiv.trans_apply, h₁, h₂]
    change dist (|a| • (eQ ⟨p₁, hp₁⟩).val) (|a| • (eQ ⟨p₂, hp₂⟩).val) = dist (a • p₁) (a • p₂)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, ← dist_eq_norm,
      show dist (eQ ⟨p₁, hp₁⟩).val (eQ ⟨p₂, hp₂⟩).val = dist (eQ ⟨p₁, hp₁⟩) (eQ ⟨p₂, hp₂⟩) from rfl,
      eQ.dist_eq, Subtype.dist_eq, dist_eq_norm]
  refine ⟨col, Q', hQ'R', ⟨{ toEquiv := eqv, isometry_toFun := hiso }⟩, ?_⟩
  rintro _ _ ⟨q, hqQ, rfl⟩
  exact hmono q (hQR hqQ) hqQ

/-- A configuration `P` in a real normed space is diameter-Ramsey if and only if its nonzero scalar
dilation `(a • ·) '' P` is diameter-Ramsey. -/
theorem isDiameterRamsey_smul_iff {P : Set V} {a : ℝ} (ha : a ≠ 0) :
    IsDiameterRamsey ((a • ·) '' P) ↔ IsDiameterRamsey P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul ha⟩
  have h' := h.smul (inv_ne_zero ha)
  have himg : (a⁻¹ • ·) '' ((a • ·) '' P) = P := by
    rw [Set.image_image]
    simp [inv_smul_smul₀ ha]
  rwa [himg] at h'

end NormedScaling

/-! ### 2. Corsten–Frankl Circumradius Obstruction Theorem -/

section CircumradiusObstruction

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace E] [NormedAddTorsor V E]

private lemma norm_sq_sum_smul {ι W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (s : Finset ι) (w : ι → ℝ) (f : ι → W) :
    ‖∑ i ∈ s, w i • f i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪f i, f j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

/-- **Corsten–Frankl Circumradius Obstruction Theorem** (Corsten and Frankl, *European J. Combin.*
71, 2018, 51–54): if `P : Set E` lies on a sphere of radius `ρ > Metric.diam P / √2` centered at a
point `o ∈ affineSpan ℝ P`, then `P` is not diameter-Ramsey. -/
theorem not_isDiameterRamsey_of_cospherical_radius_gt {P : Set E} {o : E} {ρ : ℝ}
    (ho : o ∈ affineSpan ℝ P) (hsph : ∀ p ∈ P, dist p o = ρ)
    (hρ : Metric.diam P / Real.sqrt 2 < ρ) : ¬ IsDiameterRamsey P := by
  intro hDR
  rw [← Subtype.range_coe (s := P), mem_affineSpan_iff_eq_affineCombination] at ho
  obtain ⟨s, w, hw_sum, ho_eq⟩ := ho
  have hs_ne : s.Nonempty := by
    by_contra! h_emp
    simp [h_emp] at hw_sum
  obtain ⟨p₀, hp₀⟩ := hs_ne
  let d := Metric.diam P
  have hd_nonneg : 0 ≤ d := Metric.diam_nonneg
  have hρ_pos : 0 < ρ := lt_of_le_of_lt (div_nonneg hd_nonneg (Real.sqrt_nonneg 2)) hρ
  have hd_sq_lt : d ^ 2 / 2 < ρ ^ 2 := by
    have hsq : (d / Real.sqrt 2) ^ 2 < ρ ^ 2 :=
      pow_lt_pow_left₀ hρ (div_nonneg hd_nonneg (Real.sqrt_nonneg 2)) two_ne_zero
    rwa [div_pow, Real.sq_sqrt zero_le_two] at hsq
  let Δ := ρ ^ 2 - d ^ 2 / 2
  have hΔ_pos : 0 < Δ := sub_pos.mpr hd_sq_lt
  let W := 1 + ∑ x ∈ s, |w x|
  have hW_sum_nonneg : 0 ≤ ∑ x ∈ s, |w x| := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hW_pos : 0 < W := by linarith
  let δ := Δ / (2 * W)
  have hδ_pos : 0 < δ := div_pos hΔ_pos (by positivity)
  let r : ℕ := max 2 (Nat.floor ((d ^ 2 / 2) / δ) + 2)
  have hr2 : 2 ≤ r := le_max_left _ _
  have hr_floor : Nat.floor ((d ^ 2 / 2) / δ) + 2 ≤ r := le_max_right _ _
  obtain ⟨D, R, hRne, hdiamR, hcR⟩ := hDR.2.2 r hr2
  let A : Set (EuclideanSpace ℝ (Fin D)) := (R : Set (EuclideanSpace ℝ (Fin D)))
  have hA : A.Nonempty := R.coe_nonempty.mpr hRne
  have hbdd : Bornology.IsBounded A := R.finite_toSet.isBounded
  let z := Metric.circumcenter hA hbdd
  have hjung_norm : ∀ y ∈ R, ‖y - z‖ ^ 2 ≤ d ^ 2 / 2 := by
    intro y hy
    have hmem := Metric.subset_closedBall_circumcenter_jung hA hbdd (R.mem_coe.mpr hy)
    rw [Metric.mem_closedBall, hdiamR, dist_eq_norm] at hmem
    let k : ℝ := Module.finrank ℝ (EuclideanSpace ℝ (Fin D))
    have hk_nonneg : 0 ≤ k := Nat.cast_nonneg _
    have hk_div_le : k / (2 * (k + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    have hsq_le : ‖y - z‖ ^ 2 ≤ (Real.sqrt (k / (2 * (k + 1))) * d) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmem 2
    rw [mul_pow, Real.sq_sqrt (div_nonneg hk_nonneg (by positivity))] at hsq_le
    nlinarith [sq_nonneg d]
  have hc_lt : ∀ y : R, Nat.floor (‖y.val - z‖ ^ 2 / δ) < r := by
    intro y
    have hle : ‖y.val - z‖ ^ 2 / δ ≤ (d ^ 2 / 2) / δ :=
      div_le_div_of_nonneg_right (hjung_norm y.val y.property) hδ_pos.le
    have hfl : Nat.floor (‖y.val - z‖ ^ 2 / δ) ≤ Nat.floor ((d ^ 2 / 2) / δ) := Nat.floor_mono hle
    omega
  let c : R → Fin r := fun y ↦ ⟨Nat.floor (‖y.val - z‖ ^ 2 / δ), hc_lt y⟩
  obtain ⟨col, Q, hQR, ⟨e⟩, hmono⟩ := hcR c
  let q : P → EuclideanSpace ℝ (Fin D) := fun x ↦ (e x).val
  have hq_mem_Q : ∀ x : P, q x ∈ Q := fun x ↦ (e x).property
  have hq_dist : ∀ x y : P, ‖q x - q y‖ = dist x.val y.val := by
    intro x y
    rw [← dist_eq_norm]
    exact e.dist_eq x y
  have hq_shell : ∀ x : P, |‖q x - z‖ ^ 2 - ‖q p₀ - z‖ ^ 2| < δ := by
    intro x
    have hxQ : q x ∈ Q := hq_mem_Q x
    have hp₀Q : q p₀ ∈ Q := hq_mem_Q p₀
    have hcx : c ⟨q x, hQR hxQ⟩ = col := hmono (q x) (hQR hxQ) hxQ
    have hcp₀ : c ⟨q p₀, hQR hp₀Q⟩ = col := hmono (q p₀) (hQR hp₀Q) hp₀Q
    have heq_floor : Nat.floor (‖q x - z‖ ^ 2 / δ) = Nat.floor (‖q p₀ - z‖ ^ 2 / δ) :=
      congr_arg Fin.val (hcx.trans hcp₀.symm)
    let n := Nat.floor (‖q p₀ - z‖ ^ 2 / δ)
    have htx_nonneg : 0 ≤ ‖q x - z‖ ^ 2 / δ := div_nonneg (sq_nonneg _) hδ_pos.le
    have htp_nonneg : 0 ≤ ‖q p₀ - z‖ ^ 2 / δ := div_nonneg (sq_nonneg _) hδ_pos.le
    have hx_lo : (n : ℝ) ≤ ‖q x - z‖ ^ 2 / δ := by
      dsimp [n]; rw [← heq_floor]; exact Nat.floor_le htx_nonneg
    have hx_hi : ‖q x - z‖ ^ 2 / δ < (n : ℝ) + 1 := by
      dsimp [n]; rw [← heq_floor]; exact Nat.lt_floor_add_one _
    have hp_lo : (n : ℝ) ≤ ‖q p₀ - z‖ ^ 2 / δ := Nat.floor_le htp_nonneg
    have hp_hi : ‖q p₀ - z‖ ^ 2 / δ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs_div : |‖q x - z‖ ^ 2 / δ - ‖q p₀ - z‖ ^ 2 / δ| < 1 :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos hδ_pos, div_lt_one hδ_pos] at habs_div
    exact habs_div
  let o' : EuclideanSpace ℝ (Fin D) := ∑ y ∈ s, w y • q y
  have hqo'_norm : ∀ x ∈ s, ‖q x - o'‖ ^ 2 = ρ ^ 2 := by
    intro x _
    have hqx_sub : q x - o' = ∑ y ∈ s, w y • (q x - q y) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, o']
    have hpx_vsub : x.val -ᵥ o = ∑ y ∈ s, w y • (x.val -ᵥ y.val) := by
      rw [ho_eq,
        affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one s w Subtype.val hw_sum x.val,
        weightedVSubOfPoint_apply, vsub_vadd_eq_vsub_sub, vsub_self, zero_sub,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      rw [← smul_neg, neg_vsub_eq_vsub_rev]
    have hinner_eq : ∀ y y' : P, ⟪q x - q y, q x - q y'⟫ = ⟪x.val -ᵥ y.val, x.val -ᵥ y'.val⟫ := by
      intro y y'
      have h₁ : ‖(q x - q y) - (q x - q y')‖ ^ 2 =
          ‖q x - q y‖ ^ 2 - 2 * ⟪q x - q y, q x - q y'⟫ + ‖q x - q y'‖ ^ 2 :=
        norm_sub_sq_real _ _
      have h₂ : ‖(x.val -ᵥ y.val) - (x.val -ᵥ y'.val)‖ ^ 2 =
          ‖x.val -ᵥ y.val‖ ^ 2 - 2 * ⟪x.val -ᵥ y.val, x.val -ᵥ y'.val⟫ + ‖x.val -ᵥ y'.val‖ ^ 2 :=
        norm_sub_sq_real _ _
      have hsub₁ : (q x - q y) - (q x - q y') = q y' - q y := by abel
      have hsub₂ : (x.val -ᵥ y.val) - (x.val -ᵥ y'.val) = y'.val -ᵥ y.val :=
        vsub_sub_vsub_cancel_left y'.val y.val x.val
      rw [hsub₁, hq_dist y' y, hq_dist x y, hq_dist x y'] at h₁
      rw [hsub₂, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub] at h₂
      linarith
    have hnorm_eq : ‖q x - o'‖ ^ 2 = ‖x.val -ᵥ o‖ ^ 2 := by
      rw [hqx_sub, hpx_vsub, norm_sq_sum_smul, norm_sq_sum_smul]
      refine Finset.sum_congr rfl (fun y _ ↦ Finset.sum_congr rfl (fun y' _ ↦ ?_))
      rw [hinner_eq y y']
    rw [hnorm_eq, ← dist_eq_norm_vsub, hsph x.val x.property]
  have hsum_lower : ρ ^ 2 ≤ ∑ x ∈ s, w x * ‖q x - z‖ ^ 2 := by
    have hsum_zero : ∑ x ∈ s, w x • (q x - o') = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, o', sub_self]
    have hexp : ∑ x ∈ s, w x * ‖q x - z‖ ^ 2 = ρ ^ 2 + ‖o' - z‖ ^ 2 := by
      have hstep : ∀ x ∈ s, w x * ‖q x - z‖ ^ 2 =
          w x * ρ ^ 2 + 2 * ⟪w x • (q x - o'), o' - z⟫ + w x * ‖o' - z‖ ^ 2 := by
        intro x hx
        have hsplit : q x - z = (q x - o') + (o' - z) := by abel
        rw [hsplit, norm_add_sq_real, hqo'_norm x hx, real_inner_smul_left]
        ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, hw_sum, one_mul, one_mul, ← Finset.mul_sum,
        ← sum_inner, hsum_zero, inner_zero_left, mul_zero, add_zero]
    linarith [sq_nonneg ‖o' - z‖]
  have hsum_upper : ∑ x ∈ s, w x * ‖q x - z‖ ^ 2 < ρ ^ 2 := by
    have hdecomp : ∑ x ∈ s, w x * ‖q x - z‖ ^ 2 =
        ‖q p₀ - z‖ ^ 2 + ∑ x ∈ s, w x * (‖q x - z‖ ^ 2 - ‖q p₀ - z‖ ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
      ring
    have hdiff_le : ∑ x ∈ s, w x * (‖q x - z‖ ^ 2 - ‖q p₀ - z‖ ^ 2) ≤ (∑ x ∈ s, |w x|) * δ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun x _ ↦ ?_)
      calc
        w x * (‖q x - z‖ ^ 2 - ‖q p₀ - z‖ ^ 2)
          ≤ |w x * (‖q x - z‖ ^ 2 - ‖q p₀ - z‖ ^ 2)| := le_abs_self _
        _ = |w x| * |‖q x - z‖ ^ 2 - ‖q p₀ - z‖ ^ 2| := abs_mul _ _
        _ ≤ |w x| * δ := mul_le_mul_of_nonneg_left (hq_shell x).le (abs_nonneg _)
    have hp₀_jung : ‖q p₀ - z‖ ^ 2 ≤ d ^ 2 / 2 := hjung_norm (q p₀) (hQR (hq_mem_Q p₀))
    have hW_mul : W * δ = Δ / 2 := by
      dsimp [δ]
      field_simp [hW_pos.ne']
    have hsum_lt_W : (∑ x ∈ s, |w x|) * δ < W * δ :=
      mul_lt_mul_of_pos_right (by dsimp [W]; linarith) hδ_pos
    linarith [show d ^ 2 / 2 + Δ / 2 = (d ^ 2 / 2 + ρ ^ 2) / 2 by dsimp [Δ]; ring]
  linarith

/-- Unit-diameter specialization of the Corsten–Frankl circumradius obstruction: a configuration `P`
of diameter `1` lying on a sphere of radius `ρ > 1 / √2` centered in `affineSpan ℝ P` is not
diameter-Ramsey. -/
theorem not_isDiameterRamsey_of_diam_eq_one_of_cospherical_radius_gt {P : Set E} {o : E}
    {ρ : ℝ} (hdiam : Metric.diam P = 1) (ho : o ∈ affineSpan ℝ P)
    (hsph : ∀ p ∈ P, dist p o = ρ) (hρ : 1 / Real.sqrt 2 < ρ) : ¬ IsDiameterRamsey P :=
  not_isDiameterRamsey_of_cospherical_radius_gt ho hsph (hdiam.symm ▸ hρ)

end CircumradiusObstruction

end EuclideanGeometry

/-! ### 3. Simplex Obstruction, Obtuse Triangles, and the Corsten–Frankl Conjecture -/

namespace Affine.Simplex

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace E] [NormedAddTorsor V E]

/-- **Corsten–Frankl Obstruction for Simplices**: if the circumradius of an `n`-simplex `S` exceeds
`Metric.diam (Set.range S.points) / √2`, then the vertex set `Set.range S.points` is not
diameter-Ramsey. -/
theorem not_isDiameterRamsey_of_circumradius_gt {n : ℕ} (S : Affine.Simplex ℝ E n)
    (h : Metric.diam (Set.range S.points) / Real.sqrt 2 < S.circumradius) :
    ¬ EuclideanGeometry.IsDiameterRamsey (Set.range S.points) := by
  refine EuclideanGeometry.not_isDiameterRamsey_of_cospherical_radius_gt
    S.circumcenter_mem_affineSpan ?_ h
  rintro _ ⟨i, rfl⟩
  exact S.dist_circumcenter_eq_circumradius i

end Affine.Simplex

namespace Affine.Triangle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If a Euclidean triangle `T` has an obtuse angle `π / 2 < ∠ (T.points j) (T.points i)
(T.points k)` at vertex `i` (with `i, j, k` pairwise distinct), then `T.circumcenter` lies strictly
outside the convex hull of the vertices `Set.range T.points`. -/
theorem circumcenter_notMem_convexHull_of_pi_div_two_lt_angle (T : Affine.Triangle ℝ E)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hobt : Real.pi / 2 < ∠ (T.points j) (T.points i) (T.points k)) :
    T.circumcenter ∉ convexHull ℝ (Set.range T.points) := by
  intro hmem
  let A := T.points i
  let B := T.points j
  let C := T.points k
  let O := T.circumcenter
  let x : E := B - A
  let y : E := C - A
  have hx_ne : x ≠ 0 := sub_ne_zero.mpr (T.independent.injective.ne hij.symm)
  have hy_ne : y ≠ 0 := sub_ne_zero.mpr (T.independent.injective.ne hik.symm)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
  have hxy_neg : ⟪x, y⟫ < 0 := InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mpr hobt
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  obtain ⟨s, w, hw_nonneg, hw_sum, hO_eq⟩ := hmem
  let w' : Fin 3 → ℝ := fun m ↦ if m ∈ s then w m else 0
  have hw'_nonneg : ∀ m : Fin 3, 0 ≤ w' m := by
    intro m
    dsimp [w']
    split_ifs with hm
    · exact hw_nonneg m hm
    · exact le_rfl
  have hw'_sum : ∑ m : Fin 3, w' m = 1 := by
    simpa [w'] using hw_sum
  have hsum_ijk : ∀ f : Fin 3 → ℝ, ∑ m : Fin 3, f m = f i + f j + f k := by
    intro f
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> ring
  have hsum_v : ∀ f : Fin 3 → E, ∑ m : Fin 3, f m = f i + f j + f k := by
    intro f
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> abel
  have hO_sub : O - A = w' j • x + w' k • y := by
    have hcomb :
        s.affineCombination ℝ T.points w = Finset.univ.affineCombination ℝ T.points w' := by
      simp [affineCombination_apply, weightedVSubOfPoint_apply, w']
    have hvsub : O - A = ∑ m : Fin 3, w' m • (T.points m - A) := by
      change T.circumcenter -ᵥ A = _
      rw [← hO_eq, hcomb,
        affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
          Finset.univ w' T.points hw'_sum A,
        weightedVSubOfPoint_apply, vadd_vsub]
      rfl
    rw [hvsub, hsum_v]
    simp [A, B, C, x, y]
  have hOx : 2 * ⟪O - A, x⟫ = ‖x‖ ^ 2 := by
    have hdist : dist B O = dist A O :=
      (T.dist_circumcenter_eq_circumradius j).trans (T.dist_circumcenter_eq_circumradius i).symm
    have hsq : ‖B - O‖ ^ 2 = ‖O - A‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm O A, hdist]
    have hBO : B - O = x - (O - A) := by dsimp [x]; abel
    rw [hBO, norm_sub_sq_real, real_inner_comm] at hsq
    linarith
  have hOy : 2 * ⟪O - A, y⟫ = ‖y‖ ^ 2 := by
    have hdist : dist C O = dist A O :=
      (T.dist_circumcenter_eq_circumradius k).trans (T.dist_circumcenter_eq_circumradius i).symm
    have hsq : ‖C - O‖ ^ 2 = ‖O - A‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm O A, hdist]
    have hCO : C - O = y - (O - A) := by dsimp [y]; abel
    rw [hCO, norm_sub_sq_real, real_inner_comm] at hsq
    linarith
  rw [hO_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm x y] at hOx
  rw [hO_sub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hOy
  have hwj_half : (1 : ℝ) / 2 ≤ w' j := by
    have hle : w' k * ⟪x, y⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw'_nonneg k) hxy_neg.le
    nlinarith
  have hwk_half : (1 : ℝ) / 2 < w' k := by
    have hlt : w' j * ⟪x, y⟫ < 0 := mul_neg_of_pos_of_neg (by linarith) hxy_neg
    nlinarith
  have hw_tot : w' i + w' j + w' k = 1 := by
    rw [← hsum_ijk w', hw'_sum]
  linarith [hw'_nonneg i]

end Affine.Triangle

namespace EuclideanGeometry

/-- **Corsten–Frankl Simplex Conjecture** (Corsten and Frankl, *European J. Combin.* 71, 2018,
51–54): for every `n ≥ 1` and every `n`-simplex `S` in `EuclideanSpace ℝ (Fin n)`, the vertex set
`Set.range S.points` is diameter-Ramsey if and only if the circumcenter `S.circumcenter` lies in the
convex hull `convexHull ℝ (Set.range S.points)`. -/
def CorstenFranklSimplexConjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
    IsDiameterRamsey (Set.range S.points) ↔ S.circumcenter ∈ convexHull ℝ (Set.range S.points)

/-- Definitional unfolding of `EuclideanGeometry.CorstenFranklSimplexConjecture`. -/
theorem corstenFranklSimplexConjecture_def :
    CorstenFranklSimplexConjecture =
      (∀ (n : ℕ), 1 ≤ n → ∀ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
        IsDiameterRamsey (Set.range S.points) ↔
          S.circumcenter ∈ convexHull ℝ (Set.range S.points)) := by
  rfl

/-- Logical characterization of `EuclideanGeometry.CorstenFranklSimplexConjecture`. -/
theorem corstenFranklSimplexConjecture_iff :
    CorstenFranklSimplexConjecture ↔
      ∀ (n : ℕ), 1 ≤ n → ∀ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
        IsDiameterRamsey (Set.range S.points) ↔
          S.circumcenter ∈ convexHull ℝ (Set.range S.points) := by
  rfl

section SimplexWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unconditional `1`-simplex case of `CorstenFranklSimplexConjecture`: for every `1`-simplex `S`
in a real inner product space `E`, its vertex set `Set.range S.points` is diameter-Ramsey and
`S.circumcenter` lies in `convexHull ℝ (Set.range S.points)`. -/
theorem isDiameterRamsey_and_circumcenter_mem_convexHull_simplex_one
    (S : Affine.Simplex ℝ E 1) :
    IsDiameterRamsey (Set.range S.points) ∧
      S.circumcenter ∈ convexHull ℝ (Set.range S.points) := by
  refine ⟨?_, ?_⟩
  · have hrange : Set.range S.points = {S.points 0, S.points 1} := by
      ext p
      simp [Fin.exists_fin_two, eq_comm]
    rw [hrange]
    exact isDiameterRamsey_pair (S.points 0) (S.points 1)
  · rw [S.circumcenter_eq_centroid, Finset.centroid_def]
    exact affineCombination_mem_convexHull
      (fun _ _ ↦ by simp [Finset.centroidWeights_apply])
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)

/-- Concrete planar obtuse triangle witness (vertices `(0, 0)`, `(3, 1)`, `(-3, 1)` in
`EuclideanSpace ℝ (Fin 2)` with diameter `6` and circumcenter `(0, 5)` at circumradius `5 > 6 / √2`)
certifying that `Affine.Simplex.not_isDiameterRamsey_of_circumradius_gt` and
`Affine.Triangle.circumcenter_notMem_convexHull_of_pi_div_two_lt_angle` apply jointly: its vertex
set is not diameter-Ramsey and its circumcenter lies outside the convex hull of its vertices. -/
theorem exists_triangle_not_isDiameterRamsey :
    ∃ T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      Metric.diam (Set.range T.points) / Real.sqrt 2 < T.circumradius ∧
      Real.pi / 2 < ∠ (T.points 1) (T.points 0) (T.points 2) ∧
      ¬ IsDiameterRamsey (Set.range T.points) ∧
      T.circumcenter ∉ convexHull ℝ (Set.range T.points) := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[3, 1]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[-3, 1]
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![p₀, p₁, p₂]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff]
    intro s w hw hvec i hi
    let u : Fin 3 → ℝ := fun k ↦ if k ∈ s then w k else 0
    have hu_sum : u 0 + u 1 + u 2 = 0 := by
      have : ∑ k : Fin 3, u k = 0 := by simpa [u] using hw
      simpa [Fin.sum_univ_three, add_assoc] using this
    have hu_vec : ∑ k : Fin 3, u k • pts k = 0 := by
      simpa [u] using hvec
    have h0 : 3 * u 1 - 3 * u 2 = 0 := by
      have := congr_fun (congr_arg WithLp.ofLp hu_vec) 0
      simp [Fin.sum_univ_three, pts, p₀, p₁, p₂] at this
      linarith
    have h1 : u 1 + u 2 = 0 := by
      have := congr_fun (congr_arg WithLp.ofLp hu_vec) 1
      simp [Fin.sum_univ_three, pts, p₀, p₁, p₂] at this
      linarith
    have hu0 : u i = 0 := by
      fin_cases i <;> dsimp <;> linarith
    simpa [u, hi] using hu0
  let T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind⟩
  let c : EuclideanSpace ℝ (Fin 2) := !₂[0, 5]
  have hc_mem : c ∈ affineSpan ℝ (Set.range T.points) := by
    let w : Fin 3 → ℝ := ![-4, 5 / 2, 5 / 2]
    have hw : ∑ i : Fin 3, w i = 1 := by
      simp [w, Fin.sum_univ_three]
      norm_num
    have hcomb : Finset.univ.affineCombination ℝ T.points w = c := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]
      ext k
      fin_cases k <;>
        simp [T, pts, p₀, p₁, p₂, c, w, Fin.sum_univ_three]
    rw [← hcomb]
    exact affineCombination_mem_affineSpan hw T.points
  have hdist_c : ∀ i : Fin 3, dist (T.points i) c = 5 := by
    intro i
    rw [EuclideanSpace.dist_eq]
    refine (Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by norm_num)).mpr ?_
    fin_cases i <;>
      norm_num [T, pts, p₀, p₁, p₂, c, Fin.sum_univ_two, Real.dist_eq]
  have hcirc : T.circumradius = 5 :=
    (T.eq_circumradius_of_dist_eq hc_mem hdist_c).symm
  have hd01 : dist p₀ p₁ ≤ 6 := by
    rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    norm_num [p₀, p₁, Fin.sum_univ_two, Real.dist_eq]
  have hd02 : dist p₀ p₂ ≤ 6 := by
    rw [EuclideanSpace.dist_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    norm_num [p₀, p₂, Fin.sum_univ_two, Real.dist_eq]
  have hd12 : dist p₁ p₂ = 6 := by
    rw [EuclideanSpace.dist_eq]
    refine (Real.sqrt_eq_iff_eq_sq (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)) (by norm_num)).mpr ?_
    norm_num [p₁, p₂, Fin.sum_univ_two, Real.dist_eq]
  have hdiam_le : Metric.diam (Set.range T.points) ≤ 6 := by
    refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [T, pts, hd01, hd02, hd12, dist_comm p₁ p₀, dist_comm p₂ p₀, dist_comm p₂ p₁]
  have hdiam_lt : Metric.diam (Set.range T.points) / Real.sqrt 2 < T.circumradius := by
    rw [hcirc]
    have hle : Metric.diam (Set.range T.points) / Real.sqrt 2 ≤ 6 / Real.sqrt 2 :=
      div_le_div_of_nonneg_right hdiam_le (Real.sqrt_nonneg 2)
    refine lt_of_le_of_lt hle ?_
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    have hsq : (6 : ℝ) ^ 2 < (5 * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hobt : Real.pi / 2 < ∠ (T.points 1) (T.points 0) (T.points 2) := by
    refine InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle.mp ?_
    simp [T, pts, p₀, p₁, p₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    norm_num
  exact ⟨T, hdiam_lt, hobt, T.not_isDiameterRamsey_of_circumradius_gt hdiam_lt,
    Affine.Triangle.circumcenter_notMem_convexHull_of_pi_div_two_lt_angle T
      (by decide) (by decide) (by decide) hobt⟩

end SimplexWitnesses

end EuclideanGeometry

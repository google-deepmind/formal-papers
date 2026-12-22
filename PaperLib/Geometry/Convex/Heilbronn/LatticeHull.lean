module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!
# Lattice Convex-Hull Area Lower Bounds and Grid Collinearity Obstructions

Discrete and convex-geometric area bounds in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` in
Lean with standard Lean axioms:

* **Collinear hull nullity**: `EuclideanGeometry.volumeReal_convexHull_eq_zero_of_collinear` shows
  that every collinear subset $S \subseteq \mathbb{R}^2$ has $\lambda^2(\mathrm{conv}(S)) = 0$.
* **Lattice convex-hull area lower bound**:
  `EuclideanGeometry.sub_two_div_two_le_volumeReal_convexHull_intToEuclidean` proves by strong
  induction on cardinality that every non-collinear finite lattice subset $S \subset \mathbb{Z}^2$
  with $|S| \ge 3$ satisfies $\lambda^2(\mathrm{conv}(\iota_2(S))) \ge (|S| - 2) / 2$.
* **Grid collinearity obstructions**: `EuclideanGeometry.exists_collinear_card_eq_in_rectGrid` and
  `EuclideanGeometry.exists_collinear_card_eq_in_intRectGrid` exhibit $k$ collinear points of zero
  convex-hull Lebesgue area inside any $\alpha \times h$ real or integer axis-aligned grid with
  $k \le \alpha$ and $1 \le h$.

## Main declarations

* `EuclideanGeometry.volumeReal_convexHull_eq_zero_of_collinear`
* `EuclideanGeometry.sub_two_div_two_le_volumeReal_convexHull_intToEuclidean`
* `EuclideanGeometry.exists_collinear_card_eq_in_rectGrid`
* `EuclideanGeometry.exists_collinear_card_eq_in_intRectGrid`

## References

* Rishikesh Gajjala, Jayanth Ravi, *Improved upper bounds for the Heilbronn's Problem for
  $k$-gons*, arXiv:2405.12945 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology
open AlgebraicGeometry

namespace EuclideanGeometry

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma inner_fin2 (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private def mkAffine (a b c : ℝ) : E2 →ᵃ[ℝ] ℝ where
  toFun x := a * x 0 + b * x 1 + c
  linear :=
    { toFun := fun x ↦ a * x 0 + b * x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  map_vadd' := fun v x ↦ by simp [vadd_eq_add]; ring

private lemma mkAffine_apply (a b c : ℝ) (x : E2) :
    mkAffine a b c x = a * x 0 + b * x 1 + c := rfl

private lemma volume_mkAffine_eq_zero {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    MeasureTheory.volume {x : E2 | mkAffine a b c x = 0} = 0 := by
  by_cases hne : ({x : E2 | mkAffine a b c x = 0}).Nonempty
  · obtain ⟨P, hP⟩ := hne
    change a * P 0 + b * P 1 + c = 0 at hP
    let L : AffineSubspace ℝ E2 := AffineSubspace.mk' P (LinearMap.ker (mkAffine a b c).linear)
    have hL_eq : (L : Set E2) = {x : E2 | mkAffine a b c x = 0} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mkAffine]
      change a * (x 0 - P 0) + b * (x 1 - P 1) = 0 ↔ a * x 0 + b * x 1 + c = 0
      constructor <;> intro hx <;> linarith
    have hL_ne_top : L ≠ ⊤ := by
      intro htop
      have hall : ∀ x : E2, mkAffine a b c x = 0 := fun x ↦ by
        have hx : x ∈ (L : Set E2) := htop ▸ Set.mem_univ x
        rwa [hL_eq, Set.mem_ofPred_eq] at hx
      have h0 : c = 0 := by simpa [mkAffine_apply] using hall 0
      have h1 : a + c = 0 := by simpa [mkAffine_apply] using hall (planarPoint 1 0)
      have h2 : b + c = 0 := by simpa [mkAffine_apply] using hall (planarPoint 0 1)
      rcases h with ha | hb | hc <;> [exact ha (by linarith); exact hb (by linarith); exact hc h0]
    rw [← hL_eq]
    exact Measure.addHaar_affineSubspace MeasureTheory.volume L hL_ne_top
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma convex_setOf_affine_nonneg (φ : E2 →ᵃ[ℝ] ℝ) : Convex ℝ {x | 0 ≤ φ x} := by
  intro x hx y hy a b ha hb hab
  have hx0 : φ x = φ.linear x + φ 0 := by simpa only [vadd_eq_add, add_zero] using φ.map_vadd 0 x
  have hy0 : φ y = φ.linear y + φ 0 := by simpa only [vadd_eq_add, add_zero] using φ.map_vadd 0 y
  have hxy0 : φ (a • x + b • y) = φ.linear (a • x + b • y) + φ 0 := by
    simpa only [vadd_eq_add, add_zero] using φ.map_vadd 0 (a • x + b • y)
  have hval : φ (a • x + b • y) = a * φ x + b * φ y := by
    rw [hxy0, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx0, hy0]
    linear_combination (φ 0) * hab.symm
  rw [Set.mem_ofPred_eq, hval]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private lemma convex_setOf_affine_nonpos (φ : E2 →ᵃ[ℝ] ℝ) : Convex ℝ {x | φ x ≤ 0} := by
  have h : {x : E2 | φ x ≤ 0} = {x : E2 | 0 ≤ (-φ) x} := by ext x; simp
  rw [h]
  exact convex_setOf_affine_nonneg (-φ)

/-- Every collinear subset of `ℝ²` has convex hull of Lebesgue area zero. -/
theorem volumeReal_convexHull_eq_zero_of_collinear
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : Collinear ℝ S) :
    MeasureTheory.volume.real (convexHull ℝ S) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  · obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp₀).mp hS
    let w : E2 := if v = 0 then planarPoint 1 0 else planarPoint (-v 1) (v 0)
    have hw_ne : w ≠ 0 := by
      dsimp [w]; split_ifs with hv0
      · intro h
        have h0 := congrArg (fun x : E2 ↦ x 0) h
        simp at h0
      · intro h; apply hv0; ext i; fin_cases i
        · have h1 := congrArg (fun x : E2 ↦ x 1) h; simpa using h1
        · have h0 := congrArg (fun x : E2 ↦ x 0) h; simpa using h0
    have hvw : inner ℝ v w = 0 := by
      rw [inner_fin2]; dsimp [w]; split_ifs with hv0 <;> simp [hv0]; ring
    let φ : E2 →ᵃ[ℝ] ℝ := mkAffine (w 0) (w 1) (-(w 0 * p₀ 0 + w 1 * p₀ 1))
    have hS_sub : S ⊆ {x : E2 | φ x = 0} := by
      intro p hp
      obtain ⟨t, rfl⟩ := hv p hp
      simp only [Set.mem_ofPred_eq, φ, mkAffine_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [inner_fin2] at hvw
      linear_combination t * hvw
    have hconv_sub : convexHull ℝ S ⊆ {x : E2 | φ x = 0} := by
      have haff : {x : E2 | φ x = 0} = {x : E2 | 0 ≤ φ x} ∩ {x : E2 | φ x ≤ 0} := by
        ext x; simp only [Set.mem_ofPred_eq, mem_inter_iff]
        exact ⟨fun hx ↦ ⟨hx.ge, hx.le⟩, fun hx ↦ le_antisymm hx.2 hx.1⟩
      rw [haff]
      exact convexHull_min (fun x hx ↦ ⟨(hS_sub hx).ge, (hS_sub hx).le⟩)
        ((convex_setOf_affine_nonneg φ).inter (convex_setOf_affine_nonpos φ))
    have hφ_ne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ -(w 0 * p₀ 0 + w 1 * p₀ 1) ≠ 0 := by
      by_contra h0; push Not at h0
      exact hw_ne (by ext i; fin_cases i <;> simp [h0.1, h0.2.1])
    simp [Measure.real, measure_mono_null hconv_sub (volume_mkAffine_eq_zero hφ_ne)]

private lemma volumeReal_unitSimplex :
    MeasureTheory.volume.real {p : E2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} = 1 / 2 := by
  let Δ : Set E2 := {p : E2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
  let Δ' : Set E2 := {p : E2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ 1 ≤ p 0 + p 1 ∧ p 0 ≤ 1 ∧ p 1 ≤ 1}
  have hQ_union : unitCoordSquare = Δ ∪ Δ' := by
    ext p
    rw [unitCoordSquare_def]
    simp only [Δ, Δ', Set.mem_ofPred_eq, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
      rcases le_total (p 0 + p 1) 1 with hle | hge
      · exact Or.inl ⟨h00, h10, hle⟩
      · exact Or.inr ⟨h00, h10, hge, h01, h11⟩
    · rintro (⟨h0, h1, hsum⟩ | ⟨h0, h1, _, h01, h11⟩)
      · exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
      · exact ⟨⟨h0, h01⟩, ⟨h1, h11⟩⟩
  have hΔ'_meas : MeasurableSet Δ' :=
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1)).inter
        ((isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).add
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))).inter
          ((isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0) continuous_const).inter
            (isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1) continuous_const))))).measurableSet
  have hinter_null : MeasureTheory.volume (Δ ∩ Δ') = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_)
      (volume_mkAffine_eq_zero (a := 1) (b := 1) (c := -1) (Or.inl one_ne_zero))
    simp only [Δ, Δ', mem_inter_iff, Set.mem_ofPred_eq, mkAffine_apply] at hp ⊢
    linarith [hp.1.2.2, hp.2.2.1]
  have hΔ'_eq :
      Δ' = (fun p : E2 ↦ planarPoint 1 1 + (-LinearMap.id : E2 →ₗ[ℝ] E2) p) '' Δ := by
    ext p
    simp only [Δ', Δ, mem_image, Set.mem_ofPred_eq, LinearMap.neg_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨h0, h1, hsum, h01, h11⟩
      refine ⟨planarPoint (1 - p 0) (1 - p 1), ⟨?_, ?_, ?_⟩, ?_⟩
      · simp; linarith
      · simp; linarith
      · simp; linarith
      · ext i; fin_cases i <;> simp
    · rintro ⟨q, ⟨hq0, hq1, hqsum⟩, rfl⟩
      refine ⟨by simp; linarith, by simp; linarith, by simp; linarith,
        by simp; linarith, by simp; linarith⟩
  have hdet_neg_id : LinearMap.det (-LinearMap.id : E2 →ₗ[ℝ] E2) = 1 := by
    rw [show (-LinearMap.id : E2 →ₗ[ℝ] E2) = (-1 : ℝ) • LinearMap.id by ext; simp,
      LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
    norm_num
  have hΔ_vol_eq : MeasureTheory.volume Δ' = MeasureTheory.volume Δ := by
    have hcomp : (fun p : E2 ↦ planarPoint 1 1 + (-LinearMap.id : E2 →ₗ[ℝ] E2) p) '' Δ =
        (fun y : E2 ↦ planarPoint 1 1 + y) '' ((-LinearMap.id : E2 →ₗ[ℝ] E2) '' Δ) :=
      Set.image_comp (fun y : E2 ↦ planarPoint 1 1 + y)
        (fun p : E2 ↦ (-LinearMap.id : E2 →ₗ[ℝ] E2) p) Δ
    rw [hΔ'_eq, hcomp, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
      hdet_neg_id, abs_one, ENNReal.ofReal_one, one_mul]
  have hΔ_ne_top : MeasureTheory.volume Δ ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (hQ_union ▸ Set.subset_union_left))
      (by rw [volume_unitCoordSquare]; exact ENNReal.one_lt_top)).ne
  have hΔ'_ne_top : MeasureTheory.volume Δ' ≠ ⊤ := by rwa [hΔ_vol_eq]
  have hadd := measureReal_union_add_inter₀ hΔ'_meas.nullMeasurableSet hΔ_ne_top hΔ'_ne_top
  simp only [Measure.real] at hadd
  rw [← hQ_union, volume_unitCoordSquare, hinter_null] at hadd
  simp only [ENNReal.toReal_one, ENNReal.toReal_zero, add_zero, hΔ_vol_eq] at hadd
  change MeasureTheory.volume.real Δ = 1 / 2
  change 1 = MeasureTheory.volume.real Δ + MeasureTheory.volume.real Δ at hadd
  linarith

private lemma volumeReal_convexHull_triple (a b c : E2) :
    MeasureTheory.volume.real (convexHull ℝ ({a, b, c} : Set E2)) =
      |(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)| / 2 := by
  let Δ : Set E2 := {p : E2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]
  let L : E2 →ₗ[ℝ] E2 := Matrix.toLin B B M
  have hL_apply : ∀ p : E2, L p = p 0 • (b - a) + p 1 • (c - a) := fun p ↦ by
    ext i
    fin_cases i <;>
      simp [L, B, M, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hdet : LinearMap.det L = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
    rw [LinearMap.det_toLin, Matrix.det_fin_two]
    simp [M]; ring
  have himg : convexHull ℝ ({a, b, c} : Set E2) = (fun p : E2 ↦ a + L p) '' Δ := by
    refine Subset.antisymm ?_ ?_
    · have hconv_Δ : Convex ℝ Δ := by
        rintro p ⟨hp0, hp1, hpsum⟩ q ⟨hq0, hq1, hqsum⟩ r s hr hs _
        simp only [Δ, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          at hp0 hp1 hpsum hq0 hq1 hqsum ⊢
        refine ⟨add_nonneg (mul_nonneg hr hp0) (mul_nonneg hs hq0),
          add_nonneg (mul_nonneg hr hp1) (mul_nonneg hs hq1), ?_⟩
        nlinarith
      let φ : E2 →ᵃ[ℝ] E2 := L.toAffineMap + AffineMap.const ℝ E2 a
      have hφ_eq : ∀ p : E2, a + L p = φ p := fun p ↦ by simp [φ, add_comm]
      simp_rw [hφ_eq]
      refine convexHull_min ?_ (hconv_Δ.affine_image φ)
      rintro x (rfl | rfl | rfl)
      · exact ⟨0, ⟨le_rfl, le_rfl, by norm_num⟩, by simp [φ]⟩
      · exact ⟨planarPoint 1 0, ⟨by norm_num, by simp, by norm_num⟩, by simp [φ, hL_apply]⟩
      · exact ⟨planarPoint 0 1, ⟨by simp, by norm_num, by norm_num⟩, by simp [φ, hL_apply]⟩
    · rintro _ ⟨p, ⟨hp0, hp1, hpsum⟩, rfl⟩
      let w : Fin 3 → ℝ := ![1 - p 0 - p 1, p 0, p 1]
      let v : Fin 3 → E2 := ![a, b, c]
      have hcomb : ∑ i : Fin 3, w i • v i = a + L p := by
        simp [w, v, Fin.sum_univ_three, hL_apply]; module
      change a + L p ∈ convexHull ℝ ({a, b, c} : Set E2)
      rw [← hcomb]
      refine (convex_convexHull ℝ ({a, b, c} : Set E2)).sum_mem (fun i _ ↦ ?_)
        (by simp [w, Fin.sum_univ_three]; ring) (fun i _ ↦ subset_convexHull ℝ _ ?_)
      · fin_cases i <;> simp [w] <;> linarith
      · fin_cases i <;> simp [v]
  have hcomp : (fun p : E2 ↦ a + L p) '' Δ = (fun y : E2 ↦ a + y) '' (L '' Δ) :=
    Set.image_comp (fun y : E2 ↦ a + y) L Δ
  rw [himg, hcomp, image_add_left, Measure.real, measure_preimage_add,
    Measure.addHaar_image_linearMap, hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  change |(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)| * MeasureTheory.volume.real Δ = _
  rw [volumeReal_unitSimplex]
  ring

private lemma collinear_of_det_eq_zero (a b c : E2)
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0) :
    Collinear ℝ ({a, b, c} : Set E2) := by
  by_cases hab : b = a
  · have hpair : ({a, b, c} : Set E2) = {a, c} := by ext x; simp [hab]
    rw [hpair]; exact collinear_pair ℝ a c
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, ?_⟩
    intro y hy
    rcases hy with hy | hy | hy
    · rw [hy]; exact ⟨0, by simp⟩
    · rw [hy]; exact ⟨1, by simp⟩
    · rw [hy]
      have hnorm_pos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
        by_contra hle; push Not at hle
        have h0 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
        have h1 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
        exact hab (by ext i; fin_cases i <;> simp [sub_eq_zero.mp h0, sub_eq_zero.mp h1])
      refine ⟨((b 0 - a 0) * (c 0 - a 0) + (b 1 - a 1) * (c 1 - a 1)) /
        ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩
      ext i
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      · field_simp [hnorm_pos.ne']; linear_combination -(b 1 - a 1) * hdet
      · field_simp [hnorm_pos.ne']; linear_combination (b 0 - a 0) * hdet

private lemma one_half_le_volumeReal_convexHull_intToEuclidean_triple {a b c : Fin 2 → ℤ}
    (hnc : ¬ Collinear ℝ ({intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c} : Set E2)) :
    (1 : ℝ) / 2 ≤
      MeasureTheory.volume.real
        (convexHull ℝ ({intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c} : Set E2)) := by
  rw [volumeReal_convexHull_triple]
  let D : ℤ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
  have hD_ne : D ≠ 0 := fun h0 ↦ hnc (collinear_of_det_eq_zero (intToEuclidean 2 a)
    (intToEuclidean 2 b) (intToEuclidean 2 c)
    (by simpa [D] using congrArg (Int.cast (R := ℝ)) h0))
  have h1 : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD_ne
  rw [show (intToEuclidean 2 b 0 - intToEuclidean 2 a 0) *
      (intToEuclidean 2 c 1 - intToEuclidean 2 a 1) -
      (intToEuclidean 2 b 1 - intToEuclidean 2 a 1) *
      (intToEuclidean 2 c 0 - intToEuclidean 2 a 0) = (D : ℝ) by simp [D]]
  linarith

private lemma sub_vadd_eq_sub_smul {p q x : E2} {r s : ℝ} {d : E2}
    (hp : p = r • d +ᵥ x) (hq : q = s • d +ᵥ x) : p - q = (r - s) • d := by
  rw [hp, hq, vadd_eq_add, vadd_eq_add, sub_smul]; abel

private lemma sub_two_div_two_le_of_collinear_erase {S : Finset (Fin 2 → ℤ)} (hk : 4 ≤ S.card)
    (hnc : ¬ Collinear ℝ (intToEuclidean 2 '' (S : Set (Fin 2 → ℤ))))
    {v : Fin 2 → ℤ} (hv : v ∈ S)
    (hcol : Collinear ℝ (intToEuclidean 2 '' ((S.erase v : Finset _) : Set _))) :
    ((S.card : ℝ) - 2) / 2 ≤
      MeasureTheory.volume.real (convexHull ℝ (intToEuclidean 2 '' (S : Set (Fin 2 → ℤ)))) := by
  classical
  have hS'_card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.erase v).card)
  let u : Fin 2 → ℤ := b - a
  have hu_ne : u ≠ 0 := fun h0 ↦ hab (sub_eq_zero.mp h0).symm
  let g : ℕ := Int.gcd (u 0) (u 1)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ hu_ne (funext fun i ↦ by
    have h0 := Int.gcd_eq_zero_iff.mp hg0; fin_cases i <;> simp [u, h0.1, h0.2])
  have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  let e : Fin 2 → ℤ := fun i ↦ u i / (g : ℤ)
  have hge : ∀ i : Fin 2, (g : ℤ) * e i = u i := fun i ↦ by
    fin_cases i
    · exact Int.mul_ediv_cancel' (Int.gcd_dvd_left _ _)
    · exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
  have hcop : Int.gcd (e 0) (e 1) = 1 := by
    set d := Int.gcd (e 0) (e 1)
    have hgd : g * d ∣ g := Int.dvd_gcd
      (by rw [Nat.cast_mul, ← hge 0]; exact mul_dvd_mul_left (g : ℤ) (Int.gcd_dvd_left _ _))
      (by rw [Nat.cast_mul, ← hge 1]; exact mul_dvd_mul_left (g : ℤ) (Int.gcd_dvd_right _ _))
    obtain ⟨m, hm⟩ := hgd
    exact Nat.dvd_one.mp ⟨m, Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)⟩
  have hbez : (1 : ℤ) = e 0 * Int.gcdA (e 0) (e 1) + e 1 * Int.gcdB (e 0) (e 1) := by
    have := Int.gcd_eq_gcd_ab (e 0) (e 1); rwa [hcop, Nat.cast_one] at this
  obtain ⟨dir, hdir⟩ := (collinear_iff_of_mem (Set.mem_image_of_mem (intToEuclidean 2) ha)).mp hcol
  obtain ⟨ta, hta⟩ := hdir (intToEuclidean 2 a) (Set.mem_image_of_mem (intToEuclidean 2) ha)
  obtain ⟨tb, htb⟩ := hdir (intToEuclidean 2 b) (Set.mem_image_of_mem (intToEuclidean 2) hb)
  let t : (Fin 2 → ℤ) → ℤ := fun z ↦
    (z 0 - a 0) * Int.gcdA (e 0) (e 1) + (z 1 - a 1) * Int.gcdB (e 0) (e 1)
  have hz_eq : ∀ z ∈ S.erase v, ∀ i : Fin 2, z i - a i = t z * e i := fun z hz ↦ by
    obtain ⟨tz, htz⟩ := hdir (intToEuclidean 2 z) (Set.mem_image_of_mem (intToEuclidean 2) hz)
    have hdet_r : (intToEuclidean 2 b 0 - intToEuclidean 2 a 0) *
        (intToEuclidean 2 z 1 - intToEuclidean 2 a 1) -
        (intToEuclidean 2 b 1 - intToEuclidean 2 a 1) *
        (intToEuclidean 2 z 0 - intToEuclidean 2 a 0) = 0 := by
      have hba := sub_vadd_eq_sub_smul htb hta
      have hza := sub_vadd_eq_sub_smul htz hta
      have hb0 := congrArg (fun x : E2 ↦ x 0) hba; have hb1 := congrArg (fun x : E2 ↦ x 1) hba
      have hz0 := congrArg (fun x : E2 ↦ x 0) hza; have hz1 := congrArg (fun x : E2 ↦ x 1) hza
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hb0 hb1 hz0 hz1
      rw [hb0, hb1, hz0, hz1]; ring
    have hdet_z : (g : ℤ) * (e 0 * (z 1 - a 1) - e 1 * (z 0 - a 0)) = 0 := by
      apply Int.cast_injective (α := ℝ); push_cast
      rw [mul_sub, ← mul_assoc, ← mul_assoc,
        show (g : ℝ) * (e 0 : ℝ) = (u 0 : ℝ) by exact_mod_cast hge 0,
        show (g : ℝ) * (e 1 : ℝ) = (u 1 : ℝ) by exact_mod_cast hge 1]
      simpa [u] using hdet_r
    have hdet0 := (mul_eq_zero.mp hdet_z).resolve_left hg_ne
    intro i; fin_cases i
    · change z 0 - a 0 = t z * e 0; dsimp [t]
      linear_combination (z 0 - a 0) * hbez - Int.gcdB (e 0) (e 1) * hdet0
    · change z 1 - a 1 = t z * e 1; dsimp [t]
      linear_combination (z 1 - a 1) * hbez + Int.gcdA (e 0) (e 1) * hdet0
  have ht_inj : Set.InjOn t (S.erase v) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    ext i; have h1 := hz_eq z₁ hz₁ i; have h2 := hz_eq z₂ hz₂ i; rw [heq] at h1; omega
  let T : Finset ℤ := (S.erase v).image t
  have hT_card : T.card = (S.erase v).card := Finset.card_image_of_injOn ht_inj
  have hT_ne : T.Nonempty := Finset.Nonempty.image ⟨a, ha⟩ t
  let tmin : ℤ := T.min' hT_ne
  let tmax : ℤ := T.max' hT_ne
  have hcard_le : T.card ≤ (Finset.Icc tmin tmax).card := Finset.card_le_card fun x hx ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le T x hx, Finset.le_max' T x hx⟩
  rw [Int.card_Icc] at hcard_le
  have hpos : 0 ≤ tmax + 1 - tmin := by
    by_contra h
    have h0 : (tmax + 1 - tmin).toNat = 0 := Int.toNat_of_nonpos (by omega)
    omega
  have hdiff_ge : (S.card : ℤ) - 2 ≤ tmax - tmin := by omega
  obtain ⟨pmin, hpmin, htmin⟩ := Finset.mem_image.mp (Finset.min'_mem T hT_ne)
  obtain ⟨pmax, hpmax, htmax⟩ := Finset.mem_image.mp (Finset.max'_mem T hT_ne)
  have hpmax_sub : ∀ i : Fin 2, pmax i - pmin i = (tmax - tmin) * e i := fun i ↦ by
    have h1 := hz_eq pmax hpmax i; have h2 := hz_eq pmin hpmin i
    rw [htmax] at h1; rw [htmin] at h2
    calc
      pmax i - pmin i = (pmax i - a i) - (pmin i - a i) := by ring
      _ = tmax * e i - tmin * e i := by rw [h1, h2]
      _ = (tmax - tmin) * e i := by ring
  have hv_ncoll : ¬ Collinear ℝ
      ({intToEuclidean 2 pmin, intToEuclidean 2 pmax, intToEuclidean 2 v} : Set E2) := by
    intro hcol_tri; apply hnc
    have hpmin_ne : intToEuclidean 2 pmin ≠ intToEuclidean 2 pmax := fun heq ↦ by
      have : tmin = tmax := htmin.symm.trans (intToEuclidean_injective 2 heq ▸ htmax)
      omega
    obtain ⟨d₁, hd₁⟩ := (collinear_iff_of_mem
      (by simp : intToEuclidean 2 pmin ∈
        ({intToEuclidean 2 pmin, intToEuclidean 2 pmax, intToEuclidean 2 v} : Set E2))).mp hcol_tri
    obtain ⟨tpmin, htpmin⟩ := hd₁ (intToEuclidean 2 pmin) (by simp)
    obtain ⟨tpmax, htpmax⟩ := hd₁ (intToEuclidean 2 pmax) (by simp)
    obtain ⟨tv, htv⟩ := hd₁ (intToEuclidean 2 v) (by simp)
    have htp_ne : tpmax - tpmin ≠ 0 := fun h0 ↦ hpmin_ne (by
      rw [htpmin, htpmax, show tpmax = tpmin from sub_eq_zero.mp h0])
    have hpmin_pmax := sub_vadd_eq_sub_smul htpmax htpmin
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨intToEuclidean 2 pmin, d₁, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    by_cases hzv : z = v
    · subst hzv
      have htpmin_zero : tpmin • d₁ = 0 := by
        have h := htpmin.symm
        rw [vadd_eq_add, add_eq_right] at h
        exact h
      refine ⟨tv - tpmin, ?_⟩
      rw [htv, vadd_eq_add, vadd_eq_add, sub_smul, htpmin_zero, sub_zero]
    · have hz' := Finset.mem_erase.mpr ⟨hzv, hz⟩
      have hdiff_r : ((tmax - tmin : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : tmax - tmin ≠ 0)
      have hz_scale : intToEuclidean 2 z - intToEuclidean 2 pmin =
          (((t z - tmin : ℤ) : ℝ) / ((tmax - tmin : ℤ) : ℝ)) •
            (intToEuclidean 2 pmax - intToEuclidean 2 pmin) := by
        have hcoord : ∀ j : Fin 2, intToEuclidean 2 z j - intToEuclidean 2 pmin j =
            (((t z - tmin : ℤ) : ℝ) / ((tmax - tmin : ℤ) : ℝ)) *
              (intToEuclidean 2 pmax j - intToEuclidean 2 pmin j) := fun j ↦ by
          have h1 := hz_eq z hz' j; have h2 := hz_eq pmin hpmin j; have h3 := hpmax_sub j
          rw [htmin] at h2
          have hz_int : (tmax - tmin) * (z j - pmin j) = (t z - tmin) * (pmax j - pmin j) := by
            rw [h3]; linear_combination (tmax - tmin) * (h1 - h2)
          have hz_real : ((tmax - tmin : ℤ) : ℝ) * ((z j : ℝ) - (pmin j : ℝ)) =
              ((t z - tmin : ℤ) : ℝ) * ((pmax j : ℝ) - (pmin j : ℝ)) := by exact_mod_cast hz_int
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
            simp only [intToEuclidean_apply] <;> field_simp [hdiff_r] <;> linarith
        ext j; exact hcoord j
      refine ⟨(((t z - tmin : ℤ) : ℝ) / ((tmax - tmin : ℤ) : ℝ)) * (tpmax - tpmin), ?_⟩
      rw [vadd_eq_add, ← sub_eq_iff_eq_add, hz_scale, hpmin_pmax, smul_smul]
  have hsub_hull :
      convexHull ℝ ({intToEuclidean 2 pmin, intToEuclidean 2 pmax, intToEuclidean 2 v} : Set E2) ⊆
        convexHull ℝ (intToEuclidean 2 '' (S : Set (Fin 2 → ℤ))) := by
    refine convexHull_mono ?_
    rintro x (rfl | rfl | rfl)
    · exact Set.mem_image_of_mem (intToEuclidean 2) (Finset.erase_subset v S hpmin)
    · exact Set.mem_image_of_mem (intToEuclidean 2) (Finset.erase_subset v S hpmax)
    · exact Set.mem_image_of_mem (intToEuclidean 2) hv
  have hmono_vol := measureReal_mono hsub_hull
    (((S.finite_toSet.image (intToEuclidean 2)).isCompact_convexHull ℝ).measure_lt_top
      (μ := MeasureTheory.volume)).ne
  rw [volumeReal_convexHull_triple] at hmono_vol
  let Dv : ℤ := e 0 * (v 1 - pmin 1) - e 1 * (v 0 - pmin 0)
  have hDv_ne : Dv ≠ 0 := fun h0 ↦ hv_ncoll (collinear_of_det_eq_zero (intToEuclidean 2 pmin)
    (intToEuclidean 2 pmax) (intToEuclidean 2 v) (by
      have hdet_z : (pmax 0 - pmin 0) * (v 1 - pmin 1) -
          (pmax 1 - pmin 1) * (v 0 - pmin 0) = 0 := by
        rw [hpmax_sub 0, hpmax_sub 1]; linear_combination (tmax - tmin) * h0
      simpa using congrArg (Int.cast (R := ℝ)) hdet_z))
  have hDv_abs : (1 : ℝ) ≤ |(Dv : ℝ)| := by exact_mod_cast Int.one_le_abs hDv_ne
  have hdiff_r : ((S.card : ℝ) - 2) ≤ ((tmax - tmin : ℤ) : ℝ) := by exact_mod_cast hdiff_ge
  have hdet_eq : (intToEuclidean 2 pmax 0 - intToEuclidean 2 pmin 0) *
      (intToEuclidean 2 v 1 - intToEuclidean 2 pmin 1) -
      (intToEuclidean 2 pmax 1 - intToEuclidean 2 pmin 1) *
      (intToEuclidean 2 v 0 - intToEuclidean 2 pmin 0) =
      ((tmax - tmin : ℤ) : ℝ) * (Dv : ℝ) := by
    have hfull : (pmax 0 - pmin 0) * (v 1 - pmin 1) -
        (pmax 1 - pmin 1) * (v 0 - pmin 0) = (tmax - tmin) * Dv := by
      rw [hpmax_sub 0, hpmax_sub 1]; dsimp [Dv]; ring
    simpa [Dv] using congrArg (Int.cast (R := ℝ)) hfull
  rw [hdet_eq, abs_mul] at hmono_vol
  have hprod : ((S.card : ℝ) - 2) ≤ |((tmax - tmin : ℤ) : ℝ)| * |(Dv : ℝ)| := calc
    (S.card : ℝ) - 2 ≤ ((tmax - tmin : ℤ) : ℝ) := hdiff_r
    _ ≤ |((tmax - tmin : ℤ) : ℝ)| := le_abs_self _
    _ = |((tmax - tmin : ℤ) : ℝ)| * 1 := (mul_one _).symm
    _ ≤ |((tmax - tmin : ℤ) : ℝ)| * |(Dv : ℝ)| := mul_le_mul_of_nonneg_left hDv_abs (abs_nonneg _)
  have hprod2 : ((S.card : ℝ) - 2) / 2 ≤ |((tmax - tmin : ℤ) : ℝ)| * |(Dv : ℝ)| / 2 := by
    linarith
  linarith

private lemma sub_two_div_two_le_of_not_collinear_erase {S : Finset (Fin 2 → ℤ)} (hk : 4 ≤ S.card)
    {v : Fin 2 → ℤ} (hv : v ∈ S)
    (hv_ext : intToEuclidean 2 v ∈
      (convexHull ℝ (intToEuclidean 2 '' (S : Set (Fin 2 → ℤ)))).extremePoints ℝ)
    (hnc' : ¬ Collinear ℝ (intToEuclidean 2 '' ((S.erase v : Finset _) : Set _)))
    (ih : (((S.erase v).card : ℝ) - 2) / 2 ≤
      MeasureTheory.volume.real
        (convexHull ℝ (intToEuclidean 2 '' ((S.erase v : Finset _) : Set _)))) :
    ((S.card : ℝ) - 2) / 2 ≤
      MeasureTheory.volume.real (convexHull ℝ (intToEuclidean 2 '' (S : Set (Fin 2 → ℤ)))) := by
  classical
  let S' : Finset (Fin 2 → ℤ) := S.erase v
  let K : Set E2 := convexHull ℝ (intToEuclidean 2 '' (S : Set (Fin 2 → ℤ)))
  let K' : Set E2 := convexHull ℝ (intToEuclidean 2 '' (S' : Set (Fin 2 → ℤ)))
  have hK'_sub_sdiff : K' ⊆ K \ {intToEuclidean 2 v} := by
    refine convexHull_min ?_ (IsExtreme.convex_sdiff (convex_convexHull ℝ _)
      (isExtreme_singleton.mpr hv_ext))
    rintro x ⟨z, hz, rfl⟩
    exact ⟨subset_convexHull ℝ _
      (Set.mem_image_of_mem (intToEuclidean 2) (Finset.erase_subset v S hz)),
      fun heq ↦ (Finset.mem_erase.mp hz).1 (intToEuclidean_injective 2 heq)⟩
  obtain ⟨f, u, hfK', hfv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((S'.finite_toSet.image (intToEuclidean 2)).isCompact_convexHull ℝ).isClosed
    (fun hvK' ↦ (hK'_sub_sdiff hvK').2 rfl)
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hv
  obtain ⟨p₁, hp₁, hp₁_max⟩ :=
    Finset.exists_max_image S' (fun z ↦ f (intToEuclidean 2 z)) (Finset.card_pos.mp (by omega))
  let e₁ : E2 := intToEuclidean 2 v - intToEuclidean 2 p₁
  have hfe₁_pos : 0 < f e₁ := by
    have hsub : f e₁ = f (intToEuclidean 2 v) - f (intToEuclidean 2 p₁) := by simp [e₁, map_sub]
    linarith [hfK' (intToEuclidean 2 p₁)
      (subset_convexHull ℝ _ (Set.mem_image_of_mem (intToEuclidean 2) hp₁))]
  let w₀ : ℝ := f (planarPoint 1 0)
  let w₁ : ℝ := f (planarPoint 0 1)
  have hf_coord : ∀ x : E2, f x = w₀ * x 0 + w₁ * x 1 := fun x ↦ by
    have hx : x = x 0 • planarPoint 1 0 + x 1 • planarPoint 0 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp [w₀, w₁]; ring
  let a : (Fin 2 → ℤ) → ℝ := fun z ↦
    w₀ * (intToEuclidean 2 z 0 - intToEuclidean 2 p₁ 0) +
      w₁ * (intToEuclidean 2 z 1 - intToEuclidean 2 p₁ 1)
  have ha_eq : ∀ z : Fin 2 → ℤ, a z = f (intToEuclidean 2 z) - f (intToEuclidean 2 p₁) := fun z ↦ by
    rw [hf_coord (intToEuclidean 2 z), hf_coord (intToEuclidean 2 p₁)]; dsimp [a]; ring
  have ha_nonpos : ∀ z ∈ S', a z ≤ 0 := fun z hz ↦ by rw [ha_eq z]; linarith [hp₁_max z hz]
  let b₀ : (Fin 2 → ℤ) → ℝ := fun z ↦
    e₁ 0 * (intToEuclidean 2 z 1 - intToEuclidean 2 p₁ 1) -
      e₁ 1 * (intToEuclidean 2 z 0 - intToEuclidean 2 p₁ 0)
  have hex_b₀ : ∃ z₀ ∈ S', b₀ z₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; apply hnc'
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨intToEuclidean 2 p₁, e₁, ?_⟩
    rintro x ⟨z, hz, rfl⟩
    refine ⟨a z / f e₁, ?_⟩
    have hfe₁_coord := hf_coord e₁
    have hbz := hnone z hz
    ext i
    fin_cases i <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · field_simp [hfe₁_pos.ne']; rw [hfe₁_coord]; dsimp [a, b₀] at hbz ⊢
      linear_combination -w₁ * hbz
    · field_simp [hfe₁_pos.ne']; rw [hfe₁_coord]; dsimp [a, b₀] at hbz ⊢
      linear_combination w₀ * hbz
  obtain ⟨z₀, hz₀, hbz₀⟩ := hex_b₀
  let s : ℝ := if 0 < b₀ z₀ then 1 else -1
  let b : (Fin 2 → ℤ) → ℝ := fun z ↦ s * b₀ z
  have hbz₀_pos : 0 < b z₀ := by
    dsimp [b, s]; split_ifs with hlt
    · simpa using hlt
    · linarith [lt_of_le_of_ne (not_lt.mp hlt) hbz₀]
  let S'_pos : Finset (Fin 2 → ℤ) := S'.filter (fun z ↦ 0 < b z)
  obtain ⟨p₂, hp₂_mem, hp₂_max⟩ := Finset.exists_max_image S'_pos (fun z ↦ a z / b z)
    ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, hbz₀_pos⟩⟩
  obtain ⟨hp₂, hbp₂_pos⟩ := Finset.mem_filter.mp hp₂_mem
  have hp₁₂_ne : p₁ ≠ p₂ := fun heq ↦ by
    have hbp₁ : b p₁ = 0 := by simp [b, b₀]
    rw [← heq, hbp₁] at hbp₂_pos; exact lt_irrefl 0 hbp₂_pos
  let c₀ : ℝ := b p₂ * w₀ + a p₂ * s * e₁ 1
  let c₁ : ℝ := b p₂ * w₁ - a p₂ * s * e₁ 0
  let c₂ : ℝ := -(c₀ * intToEuclidean 2 p₁ 0 + c₁ * intToEuclidean 2 p₁ 1)
  let φ : E2 →ᵃ[ℝ] ℝ := mkAffine c₀ c₁ c₂
  have hφ_sub : ∀ x : E2, φ x =
      b p₂ * (w₀ * (x 0 - intToEuclidean 2 p₁ 0) + w₁ * (x 1 - intToEuclidean 2 p₁ 1)) -
        a p₂ * s * (e₁ 0 * (x 1 - intToEuclidean 2 p₁ 1) -
          e₁ 1 * (x 0 - intToEuclidean 2 p₁ 0)) := fun x ↦ by
    simp only [φ, mkAffine_apply, c₀, c₁, c₂]; ring
  have hφ_pt : ∀ z : Fin 2 → ℤ, φ (intToEuclidean 2 z) = b p₂ * a z - a p₂ * b z := fun z ↦ by
    rw [hφ_sub (intToEuclidean 2 z)]; dsimp [a, b, b₀]; ring
  have hφ_p₁ : φ (intToEuclidean 2 p₁) = 0 := by
    rw [hφ_pt]; have ha1 : a p₁ = 0 := by simp [a]
    rw [ha1]; simp [b, b₀]
  have hφ_p₂ : φ (intToEuclidean 2 p₂) = 0 := by rw [hφ_pt]; ring
  have hφ_v : 0 < φ (intToEuclidean 2 v) := by
    rw [hφ_sub (intToEuclidean 2 v)]
    have hmul : b p₂ * (w₀ * (intToEuclidean 2 v 0 - intToEuclidean 2 p₁ 0) +
        w₁ * (intToEuclidean 2 v 1 - intToEuclidean 2 p₁ 1)) -
        a p₂ * s * (e₁ 0 * (intToEuclidean 2 v 1 - intToEuclidean 2 p₁ 1) -
          e₁ 1 * (intToEuclidean 2 v 0 - intToEuclidean 2 p₁ 0)) =
        b p₂ * f e₁ := by
      rw [hf_coord e₁]; dsimp [e₁]; ring
    rw [hmul]; exact mul_pos hbp₂_pos hfe₁_pos
  have hK'_sub : K' ⊆ {x : E2 | φ x ≤ 0} := by
    refine convexHull_min ?_ (convex_setOf_affine_nonpos φ)
    rintro x ⟨z, hz, rfl⟩
    rw [Set.mem_ofPred_eq, hφ_pt z]
    rcases le_or_gt (b z) 0 with hbz_le | hbz_pos
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hbp₂_pos.le (ha_nonpos z hz)
      have h2 := mul_nonneg_of_nonpos_of_nonpos (ha_nonpos p₂ hp₂) hbz_le
      linarith
    · have hmul := (div_le_div_iff₀ hbz_pos hbp₂_pos).mp
        (hp₂_max z (Finset.mem_filter.mpr ⟨hz, hbz_pos⟩))
      linarith
  let T : Set E2 :=
    convexHull ℝ ({intToEuclidean 2 p₁, intToEuclidean 2 p₂, intToEuclidean 2 v} : Set E2)
  have hT_sub : T ⊆ {x : E2 | 0 ≤ φ x} := by
    refine convexHull_min ?_ (convex_setOf_affine_nonneg φ)
    rintro x (rfl | rfl | rfl)
    exacts [le_of_eq hφ_p₁.symm, le_of_eq hφ_p₂.symm, hφ_v.le]
  have hinter_null : MeasureTheory.volume (K' ∩ T) = 0 := by
    refine measure_mono_null (fun x ⟨hxK', hxT⟩ ↦ le_antisymm (hK'_sub hxK') (hT_sub hxT))
      (volume_mkAffine_eq_zero (a := c₀) (b := c₁) (c := c₂) ?_)
    by_contra h0; push Not at h0
    have hzero : φ (intToEuclidean 2 v) = 0 := by
      simp [φ, mkAffine_apply, h0.1, h0.2.1, h0.2.2]
    linarith
  have hT_ncoll :
      ¬ Collinear ℝ ({intToEuclidean 2 p₁, intToEuclidean 2 p₂, intToEuclidean 2 v} : Set E2) := by
    intro hcol
    obtain ⟨d, hd⟩ := (collinear_iff_of_mem
      (by simp : intToEuclidean 2 p₁ ∈
        ({intToEuclidean 2 p₁, intToEuclidean 2 p₂, intToEuclidean 2 v} : Set E2))).mp hcol
    obtain ⟨t₁, ht₁⟩ := hd (intToEuclidean 2 p₁) (by simp)
    obtain ⟨t₂, ht₂⟩ := hd (intToEuclidean 2 p₂) (by simp)
    obtain ⟨tv, htv⟩ := hd (intToEuclidean 2 v) (by simp)
    have ht_ne : t₂ - t₁ ≠ 0 := fun h0 ↦ hp₁₂_ne (intToEuclidean_injective 2 (by
      rw [ht₁, ht₂, show t₂ = t₁ from sub_eq_zero.mp h0]))
    let α : ℝ := (tv - t₁) / (t₂ - t₁)
    have hv_comb : intToEuclidean 2 v =
        (1 - α) • intToEuclidean 2 p₁ + α • intToEuclidean 2 p₂ := by
      have hv_sub : intToEuclidean 2 v - intToEuclidean 2 p₁ =
          α • (intToEuclidean 2 p₂ - intToEuclidean 2 p₁) := by
        rw [sub_vadd_eq_sub_smul htv ht₁, sub_vadd_eq_sub_smul ht₂ ht₁, smul_smul]
        dsimp [α]; rw [div_mul_cancel₀ _ ht_ne]
      rw [← sub_eq_zero]
      calc
        intToEuclidean 2 v - ((1 - α) • intToEuclidean 2 p₁ + α • intToEuclidean 2 p₂)
            = (intToEuclidean 2 v - intToEuclidean 2 p₁) -
                α • (intToEuclidean 2 p₂ - intToEuclidean 2 p₁) := by module
        _ = 0 := sub_eq_zero.mpr hv_sub
    have hlin : ∀ y : E2, φ y = φ.linear y + φ 0 := fun y ↦ by
      simpa [vadd_eq_add] using φ.map_vadd 0 y
    have hφv_eq : φ (intToEuclidean 2 v) =
        (1 - α) * φ (intToEuclidean 2 p₁) + α * φ (intToEuclidean 2 p₂) := by
      rw [hv_comb, hlin]
      simp only [map_add, map_smul, smul_eq_mul,
        hlin (intToEuclidean 2 p₁), hlin (intToEuclidean 2 p₂)]
      ring
    rw [hφ_p₁, hφ_p₂, mul_zero, mul_zero, add_zero] at hφv_eq; linarith
  have hT_vol := one_half_le_volumeReal_convexHull_intToEuclidean_triple hT_ncoll
  have hT_sub_K : T ⊆ K := by
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x (rfl | rfl | rfl)
    · exact subset_convexHull ℝ _
        (Set.mem_image_of_mem (intToEuclidean 2) (Finset.erase_subset v S hp₁))
    · exact subset_convexHull ℝ _
        (Set.mem_image_of_mem (intToEuclidean 2) (Finset.erase_subset v S hp₂))
    · exact subset_convexHull ℝ _ (Set.mem_image_of_mem (intToEuclidean 2) hv)
  have hK'_sub_K : K' ⊆ K :=
    convexHull_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset v S)))
  have hK_ne_top : MeasureTheory.volume K ≠ ⊤ :=
    ((S.finite_toSet.image (intToEuclidean 2)).isCompact_convexHull ℝ).measure_lt_top.ne
  have hT_comp : IsCompact T := (Set.Finite.insert (intToEuclidean 2 p₁)
    (Set.Finite.insert (intToEuclidean 2 p₂)
      (Set.finite_singleton (intToEuclidean 2 v)))).isCompact_convexHull ℝ
  have hadd := measureReal_union_add_inter₀ hT_comp.isClosed.measurableSet.nullMeasurableSet
    (measure_ne_top_of_subset hK'_sub_K hK_ne_top) (measure_ne_top_of_subset hT_sub_K hK_ne_top)
  have hinter_real : MeasureTheory.volume.real (K' ∩ T) = 0 := by simp [Measure.real, hinter_null]
  rw [hinter_real, add_zero] at hadd
  have hunion_vol := measureReal_mono (Set.union_subset hK'_sub_K hT_sub_K) hK_ne_top
  have hcard_r : ((S'.card : ℝ) - 2) / 2 + 1 / 2 = ((S.card : ℝ) - 2) / 2 := by
    rw [hS'_card, Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]; ring
  linarith

/-- **Lattice Convex-Hull Area Lower Bound**: for every non-collinear finite subset `S ⊂ ℤ²`
with `3 ≤ S.card`, the Lebesgue area of `convexHull ℝ (intToEuclidean 2 '' S)` is at least
`(S.card - 2) / 2`. -/
theorem sub_two_div_two_le_volumeReal_convexHull_intToEuclidean
    {S : Finset (Fin 2 → ℤ)} (hS_card : 3 ≤ S.card)
    (hS_nc : ¬ Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 '' (S : Set (Fin 2 → ℤ)))) :
    ((S.card : ℝ) - 2) / 2 ≤
      MeasureTheory.volume.real
        (convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' (S : Set (Fin 2 → ℤ)))) := by
  induction hk : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    rcases eq_or_lt_of_le (hk ▸ hS_card : 3 ≤ k) with rfl | hk4
    · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hk
      have himg : intToEuclidean 2 '' (({a, b, c} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) =
          {intToEuclidean 2 a, intToEuclidean 2 b, intToEuclidean 2 c} := by ext x; simp
      rw [himg]
      have htri :=
        one_half_le_volumeReal_convexHull_intToEuclidean_triple (by rwa [himg] at hS_nc)
      have hcard3 : (({a, b, c} : Finset (Fin 2 → ℤ)).card : ℝ) = 3 := by exact_mod_cast hk
      rw [← hk, hcard3]; linarith
    · have hk4' : 4 ≤ S.card := by omega
      let K : Set E2 := convexHull ℝ (intToEuclidean 2 '' (S : Set (Fin 2 → ℤ)))
      have hK_comp : IsCompact K :=
        (S.finite_toSet.image (intToEuclidean 2)).isCompact_convexHull ℝ
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨xext, hxext⟩ := hK_comp.extremePoints_nonempty
        ⟨intToEuclidean 2 v₀, subset_convexHull ℝ _ (Set.mem_image_of_mem (intToEuclidean 2) hv₀)⟩
      obtain ⟨v, hv, rfl⟩ := extremePoints_convexHull_subset hxext
      by_cases hcol : Collinear ℝ (intToEuclidean 2 '' ((S.erase v : Finset _) : Set _))
      · rw [← hk]; exact sub_two_div_two_le_of_collinear_erase hk4' hS_nc hv hcol
      · have hS'_lt : (S.erase v).card < k := by rw [Finset.card_erase_of_mem hv]; omega
        have hS'_ge : 3 ≤ (S.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
        rw [← hk]
        exact sub_two_div_two_le_of_not_collinear_erase hk4' hv hxext hcol
          (ih (S.erase v).card hS'_lt hS'_ge hcol rfl)

/-- Any `α × h` axis-aligned grid in `ℝ²` with `k ≤ α`, `1 ≤ h`, and nonzero horizontal step
`dx ≠ 0` contains `k` collinear points whose convex hull has Lebesgue area zero. -/
theorem exists_collinear_card_eq_in_rectGrid {α h k : ℕ} (hk : k ≤ α) (hh : 1 ≤ h)
    (x₀ y₀ : ℝ) {dx : ℝ} (hdx : dx ≠ 0) (dy : ℝ) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      T.card = k ∧
      (∀ p ∈ T, ∃ (i : Fin α) (j : Fin h),
        p = planarPoint (x₀ + (i : ℝ) * dx) (y₀ + (j : ℝ) * dy)) ∧
      Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2))) ∧
      MeasureTheory.volume.real (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  let j₀ : Fin h := ⟨0, hh⟩
  let g : Fin k → E2 := fun i ↦ planarPoint (x₀ + (i : ℝ) * dx) (y₀ + (j₀ : ℝ) * dy)
  have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ by
    have h0 := congrArg (fun x : E2 ↦ x 0) heq; simp only [g, planarPoint_apply_zero] at h0
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hdx (add_left_cancel h0)))
  have hcol : Collinear ℝ ((Finset.univ.image g : Finset _) : Set E2) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨planarPoint x₀ (y₀ + (j₀ : ℝ) * dy), planarPoint 1 0, ?_⟩
    intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    refine ⟨(i : ℝ) * dx, ?_⟩; ext r; fin_cases r <;> simp [g, add_comm]
  refine ⟨Finset.univ.image g, ?_, ?_, hcol, volumeReal_convexHull_eq_zero_of_collinear hcol⟩
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  · intro p hp; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hk⟩, j₀, rfl⟩

/-- Any `α × h` integer lattice rectangle `[x₀, x₀ + α) × [y₀, y₀ + h)` with `k ≤ α` and
`1 ≤ h` contains `k` collinear lattice points whose convex hull has Lebesgue area zero. -/
theorem exists_collinear_card_eq_in_intRectGrid {α h k : ℕ} (hk : k ≤ α) (hh : 1 ≤ h)
    (x₀ y₀ : ℤ) :
    ∃ T : Finset (Fin 2 → ℤ),
      T.card = k ∧
      (∀ z ∈ T, x₀ ≤ z 0 ∧ z 0 < x₀ + α ∧ y₀ ≤ z 1 ∧ z 1 < y₀ + h) ∧
      Collinear ℝ (AlgebraicGeometry.intToEuclidean 2 '' (T : Set (Fin 2 → ℤ))) ∧
      MeasureTheory.volume.real
        (convexHull ℝ (AlgebraicGeometry.intToEuclidean 2 '' (T : Set (Fin 2 → ℤ)))) = 0 := by
  let g : Fin k → Fin 2 → ℤ := fun i ↦ ![x₀ + i, y₀]
  have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ by
    have h0 := congrFun heq 0; simp only [g, Matrix.cons_val_zero] at h0; exact Fin.ext (by omega)
  have hcol :
      Collinear ℝ (intToEuclidean 2 '' ((Finset.univ.image g : Finset _) : Set (Fin 2 → ℤ))) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨planarPoint (x₀ : ℝ) (y₀ : ℝ), planarPoint 1 0, ?_⟩
    rintro x ⟨z, hz, rfl⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    refine ⟨(i : ℝ), ?_⟩; ext r; fin_cases r <;> simp [g, add_comm]
  refine ⟨Finset.univ.image g, ?_, ?_, hcol, volumeReal_convexHull_eq_zero_of_collinear hcol⟩
  · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  · intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

end EuclideanGeometry

module

public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.AvoidanceDefect
public import PaperLib.Combinatorics.SimpleGraph.GeometricGraph.DualTestSet
public import PaperLib.Geometry.Convex.PolyhedralCutting.PlanarCutting
public import PaperLib.Geometry.Euclidean.OrderType.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Card

/-!
# Matoušek Low-Crossing Partitions in the Plane

This module establishes Matoušek's $O(\sqrt{r})$ low-crossing partition theorem
(`PaperLib.EuclideanGeometry.exists_lowCrossing_partition`) for finite point sets in general
position in $\mathbb{R}^2$, combining the dual test-set lemma
(`PaperLib.EuclideanGeometry.exists_dual_testLines`), the weighted planar $(1/s)$-cutting theorem
(`Convex.exists_weighted_planarLineCutting`), and multiplicative weight updates.

## Main declarations

- `PaperLib.EuclideanGeometry.lowCrossingConst`, `PaperLib.EuclideanGeometry.lowCrossingConst_def`:
  explicit constant factor $2 \cdot 10^{11}$ in the $O(\sqrt{r})$ crossing bound.
- `PaperLib.EuclideanGeometry.exists_lowCrossing_partition`: partition of $r$ pairwise disjoint
  $k$-point subsets of a general-position planar set $P$ with $|P| \ge (r + K_{\mathrm{cut}}) k$
  such that every line meets at most $K_{\mathrm{cross}} \sqrt{r}$ parts.

## References

* Tim Gehrunger, *Linear crossing families via dual levels*, arXiv:2609.29449 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set Finset

namespace PaperLib.EuclideanGeometry

open _root_.EuclideanGeometry
open scoped _root_.EuclideanGeometry

/-! ### Matoušek Low-Crossing Partition via Multiplicative Weight Updates -/

section LowCrossingPartition

private lemma inner_fin_two (v q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v q = v 0 * q 0 + v 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private noncomputable def planeRotation2D (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let a : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  let b : ℝ := 2 * t / (1 + t ^ 2)
  have hdenom : 1 + t ^ 2 ≠ 0 := by positivity
  have hab : a ^ 2 + b ^ 2 = 1 := by dsimp [a, b]; field_simp; ring
  { toFun := fun z ↦ !₂[a * z 0 + b * z 1, -b * z 0 + a * z 1]
    invFun := fun w ↦ !₂[a * w 0 - b * w 1, b * w 0 + a * w 1]
    left_inv := fun z ↦ by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc a * (a * z 0 + b * z 1) - b * (-b * z 0 + a * z 1)
            = (a ^ 2 + b ^ 2) * z 0 := by ring
          _ = z 0 := by rw [hab, one_mul]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc b * (a * z 0 + b * z 1) + a * (-b * z 0 + a * z 1)
            = (a ^ 2 + b ^ 2) * z 1 := by ring
          _ = z 1 := by rw [hab, one_mul]
    right_inv := fun w ↦ by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc a * (a * w 0 - b * w 1) + b * (b * w 0 + a * w 1)
            = (a ^ 2 + b ^ 2) * w 0 := by ring
          _ = w 0 := by rw [hab, one_mul]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc -b * (a * w 0 - b * w 1) + a * (b * w 0 + a * w 1)
            = (a ^ 2 + b ^ 2) * w 1 := by ring
          _ = w 1 := by rw [hab, one_mul]
    map_add' := fun z w ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c z ↦ by ext i; fin_cases i <;> simp <;> ring
    norm_map' := fun z ↦ by
      change ‖(!₂[a * z 0 + b * z 1, -b * z 0 + a * z 1] : EuclideanSpace ℝ (Fin 2))‖ = ‖z‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; refine congrArg Real.sqrt ?_
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      calc (a * z 0 + b * z 1) ^ 2 + (-b * z 0 + a * z 1) ^ 2
          = (a ^ 2 + b ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by ring
        _ = z 0 ^ 2 + z 1 ^ 2 := by rw [hab, one_mul] }

private lemma card_quad_roots_le_two (dx dy : ℝ) (hxy : dx ≠ 0 ∨ dy ≠ 0) (M : ℕ) :
    ((Finset.range M).filter fun t : ℕ ↦
      (1 - (t : ℝ) ^ 2) * dx + 2 * (t : ℝ) * dy = 0).card ≤ 2 := by
  by_contra hgt
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h13, h23⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
  have hlin {t : ℕ} (ht : (1 - (t : ℝ) ^ 2) * dx + 2 * (t : ℝ) * dy = 0) (hne : t₁ ≠ t) :
      -((t₁ : ℝ) + t) * dx + 2 * dy = 0 := by
    have hfac : ((t₁ : ℝ) - t) * (-((t₁ : ℝ) + t) * dx + 2 * dy) = 0 := by
      have h1 := (Finset.mem_filter.mp ht₁).2
      calc ((t₁ : ℝ) - t) * (-((t₁ : ℝ) + t) * dx + 2 * dy)
          = ((1 - (t₁ : ℝ) ^ 2) * dx + 2 * (t₁ : ℝ) * dy) -
              ((1 - (t : ℝ) ^ 2) * dx + 2 * (t : ℝ) * dy) := by ring
        _ = 0 := by rw [h1, ht, sub_zero]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
  have hl12 := hlin (Finset.mem_filter.mp ht₂).2 h12
  have hl13 := hlin (Finset.mem_filter.mp ht₃).2 h13
  have hdx : dx = 0 := by
    have hfac : ((t₃ : ℝ) - t₂) * dx = 0 := by
      calc ((t₃ : ℝ) - t₂) * dx = (-((t₁ : ℝ) + t₂) * dx + 2 * dy) -
            (-((t₁ : ℝ) + t₃) * dx + 2 * dy) := by ring
        _ = 0 := by rw [hl12, hl13, sub_zero]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne h23.symm))
  have hdy : dy = 0 := by rw [hdx] at hl12; linarith
  rcases hxy with h | h <;> contradiction

private lemma exists_rot_nonvert (T : Finset (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hT : ∀ vc ∈ T, vc.1 ≠ 0) :
    ∃ R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ vc ∈ T, (R vc.1) 1 ≠ 0 := by
  classical
  let M : ℕ := 2 * T.card + 1
  let badT : Finset ℕ := T.biUnion fun vc ↦
    (Finset.range M).filter fun t : ℕ ↦ (1 - (t : ℝ) ^ 2) * vc.1 1 + 2 * (t : ℝ) * (-vc.1 0) = 0
  have hbad_lt : badT.card < M := by
    have h1 : badT.card ≤ ∑ vc ∈ T, ((Finset.range M).filter fun t : ℕ ↦
        (1 - (t : ℝ) ^ 2) * vc.1 1 + 2 * (t : ℝ) * (-vc.1 0) = 0).card := Finset.card_biUnion_le
    have h2 : ∑ vc ∈ T, ((Finset.range M).filter fun t : ℕ ↦
        (1 - (t : ℝ) ^ 2) * vc.1 1 + 2 * (t : ℝ) * (-vc.1 0) = 0).card ≤ ∑ _vc ∈ T, 2 := by
      refine Finset.sum_le_sum fun vc hvc ↦ card_quad_roots_le_two _ _ ?_ M
      by_contra h0; push Not at h0
      apply hT vc hvc
      ext i; fin_cases i
      · exact neg_eq_zero.mp h0.2
      · exact h0.1
    have h3 : (∑ _vc ∈ T, 2) = 2 * T.card := by simp [mul_comm]
    omega
  have hdiff : ((Finset.range M) \ badT).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hem
    have hsub : Finset.range M ⊆ badT := Finset.sdiff_eq_empty_iff_subset.mp hem
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    omega
  obtain ⟨t₀, ht₀⟩ := hdiff
  rcases Finset.mem_sdiff.mp ht₀ with ⟨ht₀_M, ht₀_not⟩
  refine ⟨planeRotation2D (t₀ : ℝ), fun vc hvc hzero ↦ ?_⟩
  apply ht₀_not
  refine Finset.mem_biUnion.mpr ⟨vc, hvc, Finset.mem_filter.mpr ⟨ht₀_M, ?_⟩⟩
  simp only [planeRotation2D, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_one] at hzero
  have hdenom : (1 + (t₀ : ℝ) ^ 2) ≠ 0 := by positivity
  have hscaled := congrArg ((1 + (t₀ : ℝ) ^ 2) * ·) hzero
  rw [mul_zero] at hscaled
  simp only [Matrix.cons_val_zero] at hscaled
  field_simp at hscaled
  linarith

private noncomputable def toRotLine (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (vc : EuclideanSpace ℝ (Fin 2) × ℝ) : Convex.AffineLine2D :=
  ⟨-(R vc.1) 0 / (R vc.1) 1, vc.2 / (R vc.1) 1⟩

private lemma toRotLine_eval (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {vc : EuclideanSpace ℝ (Fin 2) × ℝ} (hv1 : (R vc.1) 1 ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (R q) 1 - (toRotLine R vc).eval ((R q) 0) = (inner ℝ vc.1 q - vc.2) / (R vc.1) 1 := by
  have hin : inner ℝ (R vc.1) (R q) = inner ℝ vc.1 q := R.inner_map_map vc.1 q
  rw [← hin, inner_fin_two]
  simp only [toRotLine, Convex.AffineLine2D.eval_apply]
  field_simp; ring

private lemma affineLine_nonCrossing_constant_sign (L : Convex.AffineLine2D)
    {B : Convex.PlanarBand} (hne : B.openSet.Nonempty) (hno : ¬ L.Crosses B.openSet) :
    (∀ u ∈ B.closedSet, 0 ≤ u 1 - L.eval (u 0)) ∨
      (∀ u ∈ B.closedSet, u 1 - L.eval (u 0) ≤ 0) := by
  obtain ⟨z, hz⟩ := hne
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u 1 - L.eval (u 0)
  have hf_comb : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      f ((1 - t) • u + t • z) = (1 - t) * f u + t * f z := fun t u ↦ by
    simp only [f, Convex.AffineLine2D.eval_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  by_contra hboth; push Not at hboth
  rcases hboth with ⟨⟨u₁, hu₁, hneg₁⟩, ⟨u₂, hu₂, hpos₂⟩⟩
  have hex_neg : ∃ w₁ ∈ B.openSet, f w₁ < 0 := by
    by_cases hfz : f z ≤ f u₁
    · refine ⟨(1 - (1 / 2 : ℝ)) • u₁ + (1 / 2 : ℝ) • z,
        Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet hu₁ hz (by norm_num) (by norm_num),
        ?_⟩
      rw [hf_comb]; linarith
    · push Not at hfz
      let t : ℝ := min 1 ((-f u₁) / (2 * (f z - f u₁)))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg₁) (by linarith))
      refine ⟨(1 - t) • u₁ + t • z,
        Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet hu₁ hz ht0 (min_le_left _ _), ?_⟩
      have ht_le : t * (f z - f u₁) ≤ (-f u₁) / 2 := by
        calc t * (f z - f u₁)
            ≤ ((-f u₁) / (2 * (f z - f u₁))) * (f z - f u₁) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
          _ = (-f u₁) / 2 := by
              have hnz : f z - f u₁ ≠ 0 := by linarith
              field_simp
      rw [hf_comb]; linarith
  have hex_pos : ∃ w₂ ∈ B.openSet, 0 < f w₂ := by
    by_cases hfz : f u₂ ≤ f z
    · refine ⟨(1 - (1 / 2 : ℝ)) • u₂ + (1 / 2 : ℝ) • z,
        Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet hu₂ hz (by norm_num) (by norm_num),
        ?_⟩
      rw [hf_comb]; linarith
    · push Not at hfz
      let t : ℝ := min 1 ((f u₂) / (2 * (f u₂ - f z)))
      have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos₂ (by linarith))
      refine ⟨(1 - t) • u₂ + t • z,
        Convex.PlanarBand.mem_openSet_lineMap_of_mem_closedSet hu₂ hz ht0 (min_le_left _ _), ?_⟩
      have ht_le : t * (f u₂ - f z) ≤ f u₂ / 2 := by
        calc t * (f u₂ - f z)
            ≤ (f u₂ / (2 * (f u₂ - f z))) * (f u₂ - f z) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
          _ = f u₂ / 2 := by
              have hnz : f u₂ - f z ≠ 0 := by linarith
              field_simp
      rw [hf_comb]; linarith
  obtain ⟨w₁, hw₁, hw₁_neg⟩ := hex_neg
  obtain ⟨w₂, hw₂, hw₂_pos⟩ := hex_pos
  exact hno (Convex.AffineLine2D.crosses_of_mem_convex
    (Convex.PlanarBand.convex_openSet B) hw₁ hw₂ (mul_neg_of_neg_of_pos hw₁_neg hw₂_pos))

private lemma nonCrossing_closedSet_boundary
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    {B : Convex.PlanarBand} (hB_ne : B.openSet.Nonempty)
    {vc : EuclideanSpace ℝ (Fin 2) × ℝ} (hv1 : (R vc.1) 1 ≠ 0)
    (hno : ¬ (toRotLine R vc).Crosses B.openSet)
    {Q : Finset (EuclideanSpace ℝ (Fin 2))} (hQ : ∀ q ∈ Q, R q ∈ B.closedSet)
    (hmeet : lineFunctionalMeets vc Q) :
    ∃ q ∈ Q, inner ℝ vc.1 q = vc.2 := by
  have hconst : (∀ q ∈ Q, 0 ≤ inner ℝ vc.1 q - vc.2) ∨
      (∀ q ∈ Q, inner ℝ vc.1 q - vc.2 ≤ 0) := by
    have hmul : ∀ q ∈ Q, inner ℝ vc.1 q - vc.2 =
        (R vc.1) 1 * ((R q) 1 - (toRotLine R vc).eval ((R q) 0)) := fun q _ ↦ by
      rw [toRotLine_eval R hv1 q]; field_simp
    rcases affineLine_nonCrossing_constant_sign (toRotLine R vc) hB_ne hno with hpos | hneg <;>
    rcases lt_or_gt_of_ne hv1 with hv_neg | hv_pos
    · right; intro q hq; rw [hmul q hq]
      exact mul_nonpos_of_nonpos_of_nonneg hv_neg.le (hpos (R q) (hQ q hq))
    · left; intro q hq; rw [hmul q hq]
      exact mul_nonneg hv_pos.le (hpos (R q) (hQ q hq))
    · left; intro q hq; rw [hmul q hq]
      exact mul_nonneg_of_nonpos_of_nonpos hv_neg.le (hneg (R q) (hQ q hq))
    · right; intro q hq; rw [hmul q hq]
      exact mul_nonpos_of_nonneg_of_nonpos hv_pos.le (hneg (R q) (hQ q hq))
  rcases (lineFunctionalMeets_iff.mp hmeet) with ⟨⟨q₁, hq₁, hle₁⟩, ⟨q₂, hq₂, hge₂⟩⟩
  rcases hconst with hge | hle
  · exact ⟨q₁, hq₁, by linarith [hge q₁ hq₁]⟩
  · exact ⟨q₂, hq₂, by linarith [hle q₂ hq₂]⟩

private lemma card_collinear_filter_le_two {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : PaperLib.EuclideanSpace.IsInGeneralPositionSet P)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (c : ℝ) :
    (P.filter fun q ↦ inner ℝ v q = c).card ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨q₀, hq₀, q₁, hq₁, q₂, hq₂, h01, h02, h12⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_not_ge hgt)
  rcases Finset.mem_filter.mp hq₀ with ⟨hq₀P, hq₀_eq⟩
  rcases Finset.mem_filter.mp hq₁ with ⟨hq₁P, hq₁_eq⟩
  rcases Finset.mem_filter.mp hq₂ with ⟨hq₂P, hq₂_eq⟩
  let s : Finset (EuclideanSpace ℝ (Fin 2)) := {q₀, q₁, q₂}
  have hs_sub : s ⊆ P := fun q hq ↦ by
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hs_card : s.card ≤ 2 + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le q₁ ({q₂} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp only [Finset.card_singleton] at this
    omega
  have haf_s := (PaperLib.EuclideanSpace.isInGeneralPositionSet_iff.mp hP) s hs_sub hs_card
  let f : Fin 3 → s := fun i ↦ match i with
    | 0 => ⟨q₀, by simp [s]⟩
    | 1 => ⟨q₁, by simp [s]⟩
    | 2 => ⟨q₂, by simp [s]⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (Subtype.mk.inj hij) h01
    · exact absurd (Subtype.mk.inj hij) h02
    · exact absurd (Subtype.mk.inj hij).symm h01
    · rfl
    · exact absurd (Subtype.mk.inj hij) h12
    · exact absurd (Subtype.mk.inj hij).symm h02
    · exact absurd (Subtype.mk.inj hij).symm h12
    · rfl
  have haf_tuple : AffineIndependent ℝ ![q₀, q₁, q₂] := by
    have hcomp : ((↑) : s → EuclideanSpace ℝ (Fin 2)) ∘ f = ![q₀, q₁, q₂] := by
      ext i k; fin_cases i <;> rfl
    simpa [hcomp] using haf_s.comp_embedding ⟨f, hf_inj⟩
  have hdet_nz : PaperLib.EuclideanSpace.orientationDet ![q₀, q₁, q₂] ≠ 0 :=
    PaperLib.EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent.mpr haf_tuple
  have hdet_eq : PaperLib.EuclideanSpace.orientationDet ![q₀, q₁, q₂] =
      (q₁ 0 - q₀ 0) * (q₂ 1 - q₀ 1) - (q₁ 1 - q₀ 1) * (q₂ 0 - q₀ 0) := by
    rw [PaperLib.EuclideanSpace.orientationDet_eq_det_sub, Matrix.det_fin_two]
    rfl
  have h10 : v 0 * (q₁ 0 - q₀ 0) + v 1 * (q₁ 1 - q₀ 1) = 0 := by
    have := congrArg₂ (· - ·) hq₁_eq hq₀_eq
    rw [inner_fin_two, inner_fin_two] at this; linarith
  have h20 : v 0 * (q₂ 0 - q₀ 0) + v 1 * (q₂ 1 - q₀ 1) = 0 := by
    have := congrArg₂ (· - ·) hq₂_eq hq₀_eq
    rw [inner_fin_two, inner_fin_two] at this; linarith
  have hdet0 : PaperLib.EuclideanSpace.orientationDet ![q₀, q₁, q₂] = 0 := by
    rw [hdet_eq]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      rw [hv0, zero_mul, zero_add] at h10 h20
      have hq11 : q₁ 1 - q₀ 1 = 0 := (mul_eq_zero.mp h10).resolve_left hv1
      have hq21 : q₂ 1 - q₀ 1 = 0 := (mul_eq_zero.mp h20).resolve_left hv1
      rw [hq11, hq21]; ring
    · have hprod : v 0 * ((q₁ 0 - q₀ 0) * (q₂ 1 - q₀ 1) - (q₁ 1 - q₀ 1) * (q₂ 0 - q₀ 0)) = 0 :=
        calc v 0 * ((q₁ 0 - q₀ 0) * (q₂ 1 - q₀ 1) - (q₁ 1 - q₀ 1) * (q₂ 0 - q₀ 0))
            = (v 0 * (q₁ 0 - q₀ 0)) * (q₂ 1 - q₀ 1) -
                (q₁ 1 - q₀ 1) * (v 0 * (q₂ 0 - q₀ 0)) := by ring
          _ = (-v 1 * (q₁ 1 - q₀ 1)) * (q₂ 1 - q₀ 1) -
                (q₁ 1 - q₀ 1) * (-v 1 * (q₂ 1 - q₀ 1)) := by
              rw [show v 0 * (q₁ 0 - q₀ 0) = -v 1 * (q₁ 1 - q₀ 1) by linarith,
                show v 0 * (q₂ 0 - q₀ 0) = -v 1 * (q₂ 1 - q₀ 1) by linarith]
          _ = 0 := by ring
      exact (mul_eq_zero.mp hprod).resolve_left hv0
  exact hdet_nz hdet0

private lemma lowCrossing_step {P_rem : Finset (EuclideanSpace ℝ (Fin 2))} {m k : ℕ}
    (hk : 1 ≤ k) (hrem : (m + 1 + Convex.cuttingConst) * k ≤ P_rem.card)
    (T : Finset (EuclideanSpace ℝ (Fin 2) × ℝ))
    (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (w : (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ) (hw : ∀ vc ∈ T, 0 ≤ w vc) :
    ∃ part ⊆ P_rem, ∃ B : Convex.PlanarBand,
      part.card = k ∧ B.openSet.Nonempty ∧ (∀ q ∈ part, R q ∈ B.closedSet) ∧
      ∑ vc ∈ T, (@ite ℝ ((toRotLine R vc).Crosses B.openSet) (Classical.propDecidable _)
        (2 * w vc) (w vc)) ≤
        (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((m : ℝ) + 1))) * ∑ vc ∈ T, w vc := by
  classical
  let S : Finset Convex.AffineLine2D := T.image (toRotLine R)
  let wL : Convex.AffineLine2D → ℝ := fun L ↦ ∑ vc ∈ T with toRotLine R vc = L, w vc
  have hwL : ∀ L ∈ S, 0 ≤ wL L := fun L _ ↦
    Finset.sum_nonneg fun vc hvc ↦ hw vc (Finset.filter_subset _ _ hvc)
  have hsum_wL : ∑ L ∈ S, wL L = ∑ vc ∈ T, w vc := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := T) (t := S) (f := w) (g := toRotLine R)
      (fun vc hvc ↦ Finset.mem_image_of_mem _ hvc)
    simpa [wL] using hfib
  have hKpos : (0 : ℝ) < (Convex.cuttingConst : ℝ) * (k : ℝ) := by
    simp only [Convex.cuttingConst_def]; positivity
  have hrem_base : Convex.cuttingConst * k ≤ P_rem.card := by nlinarith
  have hu : 1 ≤ Real.sqrt ((P_rem.card : ℝ) / ((Convex.cuttingConst : ℝ) * (k : ℝ))) := by
    rw [Real.one_le_sqrt, one_le_div hKpos]
    exact_mod_cast hrem_base
  let u : ℝ := Real.sqrt ((P_rem.card : ℝ) / ((Convex.cuttingConst : ℝ) * (k : ℝ)))
  obtain ⟨C, hC_card, hC_ne, hC_cov, hC_wt⟩ :=
    Convex.exists_weighted_planarLineCutting S wL hwL hu
  have hC_card_le : C.card * k ≤ P_rem.card := by
    have hsq : u ^ 2 = (P_rem.card : ℝ) / ((Convex.cuttingConst : ℝ) * (k : ℝ)) :=
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hKpos.le)
    have hreal : (C.card : ℝ) * (k : ℝ) ≤ (P_rem.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hC_card (Nat.cast_nonneg k)
      rw [hsq] at h1
      have hK_nz : (Convex.cuttingConst : ℝ) ≠ 0 := by simp [Convex.cuttingConst_def]
      have hk_nz : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      calc (C.card : ℝ) * (k : ℝ)
          ≤ (Convex.cuttingConst : ℝ) * ((P_rem.card : ℝ) / ((Convex.cuttingConst : ℝ) * k)) *
              k := h1
        _ = (P_rem.card : ℝ) := by field_simp
    exact_mod_cast hreal
  have hP_pos : 0 < P_rem.card := by
    have h1 : 0 < Convex.cuttingConst * k := by simp [Convex.cuttingConst_def]; omega
    omega
  have hex_B : ∃ B ∈ C, k ≤ (P_rem.filter fun q ↦ R q ∈ B.closedSet).card := by
    by_contra hno; push Not at hno
    have hcov : P_rem ⊆ C.biUnion fun B ↦ P_rem.filter fun q ↦ R q ∈ B.closedSet := by
      intro q hq
      obtain ⟨B, hBC, hqB⟩ := hC_cov (R q)
      exact Finset.mem_biUnion.mpr ⟨B, hBC, Finset.mem_filter.mpr ⟨hq, hqB⟩⟩
    have hle : P_rem.card ≤ C.card * (k - 1) := by
      calc P_rem.card
          ≤ (C.biUnion fun B ↦ P_rem.filter fun q ↦ R q ∈ B.closedSet).card :=
            Finset.card_le_card hcov
        _ ≤ ∑ B ∈ C, (P_rem.filter fun q ↦ R q ∈ B.closedSet).card := Finset.card_biUnion_le
        _ ≤ ∑ _B ∈ C, (k - 1) := Finset.sum_le_sum fun B hBC ↦ Nat.le_pred_of_lt (hno B hBC)
        _ = C.card * (k - 1) := by simp
    have hC_pos : 0 < C.card := by
      obtain ⟨q, _⟩ := Finset.card_pos.mp hP_pos
      obtain ⟨B, hBC, _⟩ := hC_cov (R q)
      exact Finset.card_pos.mpr ⟨B, hBC⟩
    have hlt : C.card * (k - 1) < C.card * k := by
      have : k - 1 < k := by omega
      exact Nat.mul_lt_mul_of_pos_left this hC_pos
    omega
  obtain ⟨B, hBC, hkB⟩ := hex_B
  obtain ⟨part, hpart_sub, hpart_card⟩ := Finset.exists_subset_card_eq hkB
  refine ⟨part, hpart_sub.trans (Finset.filter_subset _ _), B, hpart_card, hC_ne B hBC,
    fun q hq ↦ (Finset.mem_filter.mp (hpart_sub hq)).2, ?_⟩
  have hwt_eq : ∑ vc ∈ T with (toRotLine R vc).Crosses B.openSet, w vc =
      ∑ L ∈ S with L.Crosses B.openSet, wL L := by
    have hL : ∑ vc ∈ T with (toRotLine R vc).Crosses B.openSet, w vc =
        ∑ vc ∈ T, if (toRotLine R vc).Crosses B.openSet then w vc else 0 := Finset.sum_filter _ _
    have hR : ∑ L ∈ S with L.Crosses B.openSet, wL L =
        ∑ L ∈ S, if L.Crosses B.openSet then ∑ vc ∈ T with toRotLine R vc = L, w vc else 0 :=
      Finset.sum_filter _ _
    rw [hL, hR]
    have hR2 : ∑ L ∈ S, (if L.Crosses B.openSet then
          ∑ vc ∈ T with toRotLine R vc = L, w vc else 0) =
        ∑ L ∈ S, ∑ vc ∈ T,
          if toRotLine R vc = L ∧ (toRotLine R vc).Crosses B.openSet then w vc else 0 := by
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      split_ifs with hLcr
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun vc _ ↦ ?_
        by_cases h1 : toRotLine R vc = L
        · simp only [h1, hLcr, and_self, ↓reduceIte]
        · simp only [h1, false_and, ↓reduceIte]
      · rw [Finset.sum_eq_zero]
        intro vc _
        split_ifs with h1
        · exact absurd (h1.1 ▸ h1.2) hLcr
        · rfl
    rw [hR2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun vc hvc ↦ ?_
    have himg : toRotLine R vc ∈ S := Finset.mem_image_of_mem _ hvc
    by_cases hcr : (toRotLine R vc).Crosses B.openSet
    · simp only [hcr, and_true, ↓reduceIte]
      rw [← Finset.sum_filter]
      have hfilt : (S.filter fun L ↦ toRotLine R vc = L) = {toRotLine R vc} := by
        ext L; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨h ▸ himg, h.symm⟩⟩
      rw [hfilt, Finset.sum_singleton]
    · simp only [hcr, and_false, ↓reduceIte, Finset.sum_const_zero]
  have hcross_le : ∑ vc ∈ T with (toRotLine R vc).Crosses B.openSet, w vc ≤
      (∑ vc ∈ T, w vc) / u := by
    rw [hwt_eq, ← hsum_wL]
    exact hC_wt B hBC
  have h1_inv_u : 1 / u ≤ Real.sqrt ((Convex.cuttingConst : ℝ) / ((m : ℝ) + 1)) := by
    have hrem_m1 : ((m : ℝ) + 1) * (k : ℝ) ≤ (P_rem.card : ℝ) := by
      have : (m + 1) * k ≤ P_rem.card := by nlinarith
      exact_mod_cast this
    have hu_pos : 0 < u := by linarith
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv_sq : (1 / u) ^ 2 ≤ (Convex.cuttingConst : ℝ) / ((m : ℝ) + 1) := by
      have hsq : u ^ 2 = (P_rem.card : ℝ) / ((Convex.cuttingConst : ℝ) * (k : ℝ)) :=
        Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hKpos.le)
      rw [div_pow, one_pow, hsq, one_div_div]
      rw [div_le_div_iff₀ (by exact_mod_cast hP_pos) hm1_pos]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      calc (Convex.cuttingConst : ℝ) * k * ((m : ℝ) + 1)
          = (Convex.cuttingConst : ℝ) * (((m : ℝ) + 1) * k) := by ring
        _ ≤ (Convex.cuttingConst : ℝ) * (P_rem.card : ℝ) := by gcongr
    calc 1 / u = Real.sqrt ((1 / u) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt ((Convex.cuttingConst : ℝ) / ((m : ℝ) + 1)) := Real.sqrt_le_sqrt hinv_sq
  have hsum_upd : ∑ vc ∈ T, (if (toRotLine R vc).Crosses B.openSet then 2 * w vc else w vc) =
      (∑ vc ∈ T, w vc) + ∑ vc ∈ T with (toRotLine R vc).Crosses B.openSet, w vc := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun vc _ ↦ ?_
    split_ifs <;> ring
  have hW_nn : 0 ≤ ∑ vc ∈ T, w vc := Finset.sum_nonneg hw
  calc ∑ vc ∈ T, (if (toRotLine R vc).Crosses B.openSet then 2 * w vc else w vc)
      = (∑ vc ∈ T, w vc) + ∑ vc ∈ T with (toRotLine R vc).Crosses B.openSet, w vc := hsum_upd
    _ ≤ (∑ vc ∈ T, w vc) + (∑ vc ∈ T, w vc) / u := add_le_add_right hcross_le _
    _ = (1 + 1 / u) * ∑ vc ∈ T, w vc := by ring
    _ ≤ (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((m : ℝ) + 1))) * ∑ vc ∈ T, w vc :=
        mul_le_mul_of_nonneg_right (add_le_add_right h1_inv_u 1) hW_nn

private lemma exists_lowCrossing_iter (m : ℕ) :
    ∀ (P_rem : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (_hk : 1 ≤ k)
      (_hrem : (m + Convex.cuttingConst) * k ≤ P_rem.card)
      (T : Finset (EuclideanSpace ℝ (Fin 2) × ℝ))
      (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (w₀ : (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ) (_hw₀ : ∀ vc ∈ T, 0 ≤ w₀ vc),
    ∃ (parts : Fin m → Finset (EuclideanSpace ℝ (Fin 2))) (bands : Fin m → Convex.PlanarBand),
      (∀ i, parts i ⊆ P_rem ∧ (parts i).card = k) ∧
      (Pairwise fun i j ↦ Disjoint (parts i) (parts j)) ∧
      (∀ i, (bands i).openSet.Nonempty ∧ ∀ q ∈ parts i, R q ∈ (bands i).closedSet) ∧
      ∑ vc ∈ T, w₀ vc *
          (2 : ℝ) ^ (@Finset.filter _ (fun i : Fin m ↦ (toRotLine R vc).Crosses (bands i).openSet)
            (Classical.decPred _) Finset.univ).card ≤
        (∑ vc ∈ T, w₀ vc) *
          ∏ j ∈ Finset.range m, (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1))) := by
  induction m with
  | zero =>
    intro P_rem k _ _ T R w₀ _
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, ?_⟩
    simp
  | succ m ih =>
    intro P_rem k hk hrem T R w₀ hw₀
    classical
    obtain ⟨part₀, hpart₀_sub, B₀, hpart₀_card, hB₀_ne, hB₀_cov, hstep_sum⟩ :=
      lowCrossing_step hk hrem T R w₀ hw₀
    let P_next := P_rem \ part₀
    have hP_next_card : (m + Convex.cuttingConst) * k ≤ P_next.card := by
      have hsdiff : P_next.card = P_rem.card - part₀.card := Finset.card_sdiff_of_subset hpart₀_sub
      rw [hsdiff, hpart₀_card]
      have h1 : (m + 1 + Convex.cuttingConst) * k = (m + Convex.cuttingConst) * k + k := by ring
      omega
    let w₁ : (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ := fun vc ↦
      if (toRotLine R vc).Crosses B₀.openSet then 2 * w₀ vc else w₀ vc
    have hw₁ : ∀ vc ∈ T, 0 ≤ w₁ vc := fun vc hvc ↦ by
      dsimp [w₁]; split_ifs <;> linarith [hw₀ vc hvc]
    obtain ⟨parts, bands, hparts_sub, hparts_disj, hbands, hih_sum⟩ :=
      ih P_next k hk hP_next_card T R w₁ hw₁
    let parts' : Fin (m + 1) → Finset (EuclideanSpace ℝ (Fin 2)) := Fin.cases part₀ parts
    let bands' : Fin (m + 1) → Convex.PlanarBand := Fin.cases B₀ bands
    refine ⟨parts', bands', fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · refine Fin.cases ⟨hpart₀_sub, hpart₀_card⟩ (fun j ↦ ?_) i
      exact ⟨(hparts_sub j).1.trans Finset.sdiff_subset, (hparts_sub j).2⟩
    · intro i j hij
      refine Fin.cases (fun j hij ↦ Fin.cases (fun h ↦ absurd rfl h) (fun j' _ ↦ ?_) j hij)
        (fun i' j hij ↦ Fin.cases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hij) i j hij
      · exact Finset.disjoint_of_subset_right (hparts_sub j').1 disjoint_sdiff_self_right
      · exact (Finset.disjoint_of_subset_right (hparts_sub i').1 disjoint_sdiff_self_right).symm
      · exact hparts_disj fun heq ↦ hij' (congrArg Fin.succ heq)
    · refine Fin.cases ⟨hB₀_ne, hB₀_cov⟩ hbands i
    · have hterm : ∀ vc ∈ T,
          w₀ vc * (2 : ℝ) ^ (@Finset.filter _
            (fun i : Fin (m + 1) ↦ (toRotLine R vc).Crosses (bands' i).openSet)
            (Classical.decPred _) Finset.univ).card =
          w₁ vc * (2 : ℝ) ^ (@Finset.filter _
            (fun i : Fin m ↦ (toRotLine R vc).Crosses (bands i).openSet)
            (Classical.decPred _) Finset.univ).card := by
        intro vc _
        let L := toRotLine R vc
        let F := @Finset.filter _ (fun i : Fin (m + 1) ↦ L.Crosses (bands' i).openSet)
          (Classical.decPred _) Finset.univ
        let G := @Finset.filter _ (fun i : Fin m ↦ L.Crosses (bands i).openSet)
          (Classical.decPred _) Finset.univ
        have hcard_eq : F.card = (if L.Crosses B₀.openSet then 1 else 0) + G.card := by
          let G' := G.map ⟨Fin.succ, Fin.succ_injective m⟩
          have h0 : 0 ∉ G' := by simp [G']
          have hG'_card : G'.card = G.card := Finset.card_map _
          have hF_eq : F = if L.Crosses B₀.openSet then insert 0 G' else G' := by
            ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp only [F, bands', L, Fin.cases_zero, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs with hc
              · simp only [Finset.mem_insert, true_or, iff_true]
                exact hc
              · simp only [h0, iff_false]
                exact hc
            · split_ifs <;> simp [F, G', G, bands', L]
          rw [hF_eq]
          split_ifs
          · rw [Finset.card_insert_of_notMem h0, hG'_card]; omega
          · rw [zero_add, hG'_card]
        rw [hcard_eq]
        dsimp [w₁]
        by_cases hc : L.Crosses B₀.openSet
        · have hc' : (toRotLine R vc).Crosses B₀.openSet := hc
          simp only [hc, hc', ↓reduceIte, pow_add, pow_one]; ring
        · have hc' : ¬ (toRotLine R vc).Crosses B₀.openSet := hc
          simp only [hc, hc', ↓reduceIte, zero_add]; rfl
      rw [Finset.sum_congr rfl hterm]
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m,
          (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1))) :=
        Finset.prod_nonneg fun j _ ↦ by positivity
      calc ∑ vc ∈ T, w₁ vc * (2 : ℝ) ^ (@Finset.filter _
            (fun i : Fin m ↦ (toRotLine R vc).Crosses (bands i).openSet)
            (Classical.decPred _) Finset.univ).card
          ≤ (∑ vc ∈ T, w₁ vc) * ∏ j ∈ Finset.range m,
              (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1))) := hih_sum
        _ ≤ ((1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((m : ℝ) + 1))) * ∑ vc ∈ T, w₀ vc) *
              ∏ j ∈ Finset.range m,
                (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right hstep_sum hprod_nn
        _ = (∑ vc ∈ T, w₀ vc) * ∏ j ∈ Finset.range (m + 1),
              (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1))) := by
            rw [Finset.prod_range_succ]; ring

private lemma sum_inv_sqrt_le (r : ℕ) :
    ∑ j ∈ Finset.range r, 1 / Real.sqrt ((j : ℝ) + 1) ≤ 2 * Real.sqrt r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hstep : 2 * Real.sqrt r + 1 / Real.sqrt ((r : ℝ) + 1) ≤ 2 * Real.sqrt ((r : ℝ) + 1) := by
      have hr1 : 0 < Real.sqrt ((r : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [← sub_nonneg]
      have hmul : 2 * Real.sqrt r * Real.sqrt ((r : ℝ) + 1) ≤ 2 * (r : ℝ) + 1 := by
        have hsq : (2 * Real.sqrt r * Real.sqrt ((r : ℝ) + 1)) ^ 2 ≤ (2 * (r : ℝ) + 1) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), Real.sq_sqrt (by positivity)]
          nlinarith
        nlinarith [Real.sqrt_nonneg r, hr1]
      have hdiff : 2 * Real.sqrt ((r : ℝ) + 1) - (2 * Real.sqrt r + 1 / Real.sqrt ((r : ℝ) + 1)) =
          (2 * ((r : ℝ) + 1) - 2 * Real.sqrt r * Real.sqrt ((r : ℝ) + 1) - 1) /
            Real.sqrt ((r : ℝ) + 1) := by
        have hr1_nz : Real.sqrt ((r : ℝ) + 1) ≠ 0 := hr1.ne'
        field_simp
        rw [Real.sq_sqrt (by positivity)]; ring
      rw [hdiff]
      exact div_nonneg (by linarith) hr1.le
    linarith

/-- Universal constant factor in `PaperLib.EuclideanGeometry.exists_lowCrossing_partition`. -/
def lowCrossingConst : ℕ := 2 * 10 ^ 11

/-- Definitional value of `PaperLib.EuclideanGeometry.lowCrossingConst`. -/
theorem lowCrossingConst_def : lowCrossingConst = 2 * 10 ^ 11 := by rfl

/-- **Matoušek low-crossing partition**: for any finite planar set `P` in general position and
positive integers `r, k ≥ 1` with `(r + Convex.cuttingConst) * k ≤ P.card`, there exist `r`
pairwise disjoint `k`-element subsets `part : Fin r → Finset (EuclideanSpace ℝ (Fin 2))` of `P`
such that every line in `ℝ²` meets `convexHull ℝ (part i)` for at most
`lowCrossingConst * Real.sqrt r` indices `i : Fin r`. -/
theorem exists_lowCrossing_partition (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (hP : PaperLib.EuclideanSpace.IsInGeneralPositionSet P) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hcard : (r + Convex.cuttingConst) * k ≤ P.card) :
    ∃ part : Fin r → Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ i, part i ⊆ P ∧ (part i).card = k) ∧
      (Pairwise fun i j ↦ Disjoint (part i) (part j)) ∧
      ∀ {a₁ a₂ : EuclideanSpace ℝ (Fin 2)}, a₁ ≠ a₂ →
        ((@Finset.filter _ (fun i : Fin r ↦ lineMeetsConvexHull a₁ a₂ (part i))
          (Classical.decPred _) Finset.univ).card : ℝ) ≤
          (lowCrossingConst : ℝ) * Real.sqrt r := by
  classical
  obtain ⟨P', hP'_sub, hP'_card⟩ := Finset.exists_subset_card_eq hcard
  have hP'_gp : PaperLib.EuclideanSpace.IsInGeneralPositionSet P' := hP.subset hP'_sub
  let s : ℕ := Nat.ceil (Real.sqrt r)
  have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsq_ge : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr_real
  have hs : 1 ≤ s := Nat.one_le_ceil_iff.mpr (by linarith)
  obtain ⟨T, hT_card, hT_nz, hT_cov⟩ := exists_dual_testLines P' hs
  obtain ⟨R, hR_nz⟩ := exists_rot_nonvert T hT_nz
  obtain ⟨parts, bands, hparts_sub, hparts_disj, hbands, hsum_w⟩ :=
    exists_lowCrossing_iter r P' k hk hP'_card.ge T R (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
  refine ⟨parts, fun i ↦ ⟨(hparts_sub i).1.trans hP'_sub, (hparts_sub i).2⟩, hparts_disj,
    fun {a₁ a₂} hne ↦ ?_⟩
  let Iall := @Finset.filter _ (fun i : Fin r ↦ lineMeetsConvexHull a₁ a₂ (parts i))
    (Classical.decPred _) Finset.univ
  by_cases hmeetP' : lineMeetsConvexHull a₁ a₂ P'
  · obtain ⟨T₀, hT₀_sub, bad, hbad_sub, hT₀_card, hbad_card, hcov⟩ := hT_cov hne hmeetP'
    let Ibad : Finset (Fin r) := Finset.univ.filter fun i ↦ parts i ⊆ bad
    let Ivc (vc : EuclideanSpace ℝ (Fin 2) × ℝ) : Finset (Fin r) :=
      @Finset.filter _ (fun i : Fin r ↦ lineFunctionalMeets vc (parts i))
        (Classical.decPred _) Finset.univ
    let Iint (vc : EuclideanSpace ℝ (Fin 2) × ℝ) : Finset (Fin r) :=
      @Finset.filter _ (fun i : Fin r ↦ (toRotLine R vc).Crosses (bands i).openSet)
        (Classical.decPred _) Finset.univ
    let Ibdry (vc : EuclideanSpace ℝ (Fin 2) × ℝ) : Finset (Fin r) :=
      Finset.univ.filter fun i ↦ ∃ q ∈ parts i, inner ℝ vc.1 q = vc.2
    have hIall_sub : Iall ⊆ Ibad ∪ T₀.biUnion fun vc ↦ Iint vc ∪ Ibdry vc := by
      intro i hi
      have hmi : lineMeetsConvexHull a₁ a₂ (parts i) := (Finset.mem_filter.mp hi).2
      rcases hcov (parts i) (hparts_sub i).1 hmi with ⟨vc, hvcT₀, hfn⟩ | hsub
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨vc, hvcT₀, ?_⟩)
        by_cases hcr : (toRotLine R vc).Crosses (bands i).openSet
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcr⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            nonCrossing_closedSet_boundary R (hbands i).1 (hR_nz vc (hT₀_sub hvcT₀))
              hcr (hbands i).2 hfn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
    have hIbad_le : (Ibad.card : ℝ) ≤ (1 + (Convex.cuttingConst : ℝ)) * Real.sqrt r := by
      have hbiU_sub : Ibad.biUnion parts ⊆ bad := by
        intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨i, hi, hqi⟩
        exact (Finset.mem_filter.mp hi).2 hqi
      have hcard_biU : Ibad.card * k ≤ bad.card := by
        have hdisj_I : (Ibad : Set (Fin r)).PairwiseDisjoint parts :=
          fun i _ j _ hij ↦ hparts_disj hij
        have heq : (Ibad.biUnion parts).card = ∑ i ∈ Ibad, (parts i).card :=
          Finset.card_biUnion hdisj_I
        have hsum : ∑ _i ∈ Ibad, k = Ibad.card * k := by simp
        calc Ibad.card * k = ∑ _i ∈ Ibad, k := hsum.symm
          _ = ∑ i ∈ Ibad, (parts i).card := Finset.sum_congr rfl fun i _ ↦ (hparts_sub i).2.symm
          _ = (Ibad.biUnion parts).card := heq.symm
          _ ≤ bad.card := Finset.card_le_card hbiU_sub
      have hbad_le : (bad.card : ℝ) ≤
          ((r : ℝ) + (Convex.cuttingConst : ℝ)) * (k : ℝ) / Real.sqrt r := by
        have hs_ge : Real.sqrt r ≤ (s : ℝ) := Nat.le_ceil _
        have hP'_real : (P'.card : ℝ) = ((r : ℝ) + (Convex.cuttingConst : ℝ)) * (k : ℝ) := by
          exact_mod_cast hP'_card
        calc (bad.card : ℝ) ≤ (P'.card : ℝ) / (s : ℝ) := hbad_card
          _ ≤ (P'.card : ℝ) / Real.sqrt r :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hs_ge
          _ = ((r : ℝ) + (Convex.cuttingConst : ℝ)) * (k : ℝ) / Real.sqrt r := by rw [hP'_real]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hmul_le : (Ibad.card : ℝ) * k ≤
          ((1 + (Convex.cuttingConst : ℝ)) * Real.sqrt r) * k := by
        have hdiv : ((r : ℝ) + (Convex.cuttingConst : ℝ)) / Real.sqrt r ≤
            (1 + (Convex.cuttingConst : ℝ)) * Real.sqrt r := by
          have hsq_r : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt (by linarith)
          rw [div_le_iff₀ (by linarith)]
          calc (r : ℝ) + (Convex.cuttingConst : ℝ)
              = Real.sqrt r * Real.sqrt r + (Convex.cuttingConst : ℝ) := by rw [hsq_r]
            _ ≤ Real.sqrt r * Real.sqrt r +
                  (Convex.cuttingConst : ℝ) * (Real.sqrt r * Real.sqrt r) := by
                have h1 : 1 ≤ Real.sqrt r * Real.sqrt r := by nlinarith
                have hK : (0 : ℝ) ≤ Convex.cuttingConst := Nat.cast_nonneg _
                nlinarith
            _ = (1 + (Convex.cuttingConst : ℝ)) * Real.sqrt r * Real.sqrt r := by ring
        calc (Ibad.card : ℝ) * k ≤ (bad.card : ℝ) := by exact_mod_cast hcard_biU
          _ ≤ ((r : ℝ) + (Convex.cuttingConst : ℝ)) * (k : ℝ) / Real.sqrt r := hbad_le
          _ = (((r : ℝ) + (Convex.cuttingConst : ℝ)) / Real.sqrt r) * k := by ring
          _ ≤ ((1 + (Convex.cuttingConst : ℝ)) * Real.sqrt r) * k :=
              mul_le_mul_of_nonneg_right hdiv hk_pos.le
      exact le_of_mul_le_mul_right hmul_le hk_pos
    have hprod_exp :
        ∏ j ∈ Finset.range r, (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1))) ≤
          Real.exp (2 * Real.sqrt (Convex.cuttingConst : ℝ) * Real.sqrt r) := by
      have hprod_le : ∀ s : Finset ℕ,
          ∏ j ∈ s, (1 + Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1))) ≤
          ∏ j ∈ s, Real.exp (Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1))) := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hle := Real.add_one_le_exp (Real.sqrt ((Convex.cuttingConst : ℝ) / ((a : ℝ) + 1)))
          exact mul_le_mul (by linarith) ih (Finset.prod_nonneg fun j _ ↦ by positivity)
            (by positivity)
      have h1 := hprod_le (Finset.range r)
      rw [← Real.exp_sum] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hsum_eq : ∑ j ∈ Finset.range r,
            Real.sqrt ((Convex.cuttingConst : ℝ) / ((j : ℝ) + 1)) =
          Real.sqrt (Convex.cuttingConst : ℝ) *
            ∑ j ∈ Finset.range r, 1 / Real.sqrt ((j : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.sqrt_div (Nat.cast_nonneg _), mul_one_div]
      rw [hsum_eq]
      calc Real.sqrt (Convex.cuttingConst : ℝ) *
              ∑ j ∈ Finset.range r, 1 / Real.sqrt ((j : ℝ) + 1)
          ≤ Real.sqrt (Convex.cuttingConst : ℝ) * (2 * Real.sqrt r) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le r) (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (Convex.cuttingConst : ℝ) * Real.sqrt r := by ring
    have hT_exp : (T.card : ℝ) ≤ Real.exp (46 * Real.sqrt r) := by
      have hs_lt : (s : ℝ) < Real.sqrt r + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg r)
      have hs_le : (s : ℝ) ≤ 2 * Real.sqrt r := by linarith
      have hr_exp : (r : ℝ) ≤ Real.exp (2 * Real.sqrt r) := by
        have hsq : (r : ℝ) = (Real.sqrt r) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        have h1 : Real.sqrt r ≤ Real.exp (Real.sqrt r) := by
          linarith [Real.add_one_le_exp (Real.sqrt r)]
        conv_lhs => rw [hsq]
        calc (Real.sqrt r) ^ 2 ≤ (Real.exp (Real.sqrt r)) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          _ = Real.exp (2 * Real.sqrt r) := by rw [← Real.exp_natCast_mul]; ring_nf
      have h4T : 4 * (dualTestSetConst : ℝ) ≤ Real.exp (44 * Real.sqrt r) := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hnum : 4 * (dualTestSetConst : ℝ) ≤ (2 : ℝ) ^ 44 := by
          simp only [dualTestSetConst_def, Convex.cuttingConst_def]; norm_num
        have hpow : (2 : ℝ) ^ 44 ≤ Real.exp 44 := by
          calc (2 : ℝ) ^ 44 ≤ (Real.exp 1) ^ 44 := pow_le_pow_left₀ (by norm_num) h2e 44
            _ = Real.exp ((44 : ℕ) * (1 : ℝ)) := (Real.exp_natCast_mul 44 1).symm
            _ = Real.exp 44 := by norm_num
        exact hnum.trans (hpow.trans (Real.exp_le_exp.mpr (by linarith)))
      calc (T.card : ℝ) ≤ (dualTestSetConst : ℝ) * (s : ℝ) ^ 2 := hT_card
        _ ≤ (dualTestSetConst : ℝ) * (2 * Real.sqrt r) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le 2)
              (Nat.cast_nonneg _)
        _ = 4 * (dualTestSetConst : ℝ) * (r : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
        _ ≤ Real.exp (44 * Real.sqrt r) * Real.exp (2 * Real.sqrt r) :=
            mul_le_mul h4T hr_exp (by positivity) (Real.exp_pos _).le
        _ = Real.exp (46 * Real.sqrt r) := by rw [← Real.exp_add]; ring_nf
    have hIint_le : ∀ vc ∈ T, ((Iint vc).card : ℝ) ≤ 1300000 * Real.sqrt r := fun vc hvc ↦ by
      have hexp_half : Real.exp (((Iint vc).card : ℝ) / 2) ≤ (2 : ℝ) ^ (Iint vc).card := by
        have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have h_inv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
            rw [← Real.exp_neg]
            linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
          calc Real.exp (1 / 2 : ℝ)
              = ((Real.exp (1 / 2 : ℝ))⁻¹)⁻¹ := (inv_inv _).symm
            _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by positivity) h_inv
            _ = 2 := by norm_num
        calc Real.exp (((Iint vc).card : ℝ) / 2)
            = Real.exp (((Iint vc).card : ℕ) * (1 / 2 : ℝ)) := by ring_nf
          _ = (Real.exp (1 / 2 : ℝ)) ^ (Iint vc).card := Real.exp_natCast_mul _ (1 / 2)
          _ ≤ (2 : ℝ) ^ (Iint vc).card := pow_le_pow_left₀ (Real.exp_pos _).le h12 _
      have h2_le_sum : (2 : ℝ) ^ (Iint vc).card ≤
          ∑ vc' ∈ T, (1 : ℝ) * (2 : ℝ) ^ (Iint vc').card := by
        have hsingle := Finset.single_le_sum (f := fun vc' ↦ (1 : ℝ) * (2 : ℝ) ^ (Iint vc').card)
          (fun _ _ ↦ by positivity) hvc
        simpa [Iint] using hsingle
      have hsum_le : ∑ vc' ∈ T, (1 : ℝ) * (2 : ℝ) ^ (Iint vc').card ≤
          (T.card : ℝ) * Real.exp (2 * Real.sqrt (Convex.cuttingConst : ℝ) * Real.sqrt r) := by
        refine hsum_w.trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact mul_le_mul_of_nonneg_left hprod_exp (Nat.cast_nonneg _)
      have hcomb : Real.exp (((Iint vc).card : ℝ) / 2) ≤
          Real.exp ((46 + 2 * Real.sqrt (Convex.cuttingConst : ℝ)) * Real.sqrt r) := by
        calc Real.exp (((Iint vc).card : ℝ) / 2) ≤ (2 : ℝ) ^ (Iint vc).card := hexp_half
          _ ≤ ∑ vc' ∈ T, (1 : ℝ) * (2 : ℝ) ^ (Iint vc').card := h2_le_sum
          _ ≤ (T.card : ℝ) * Real.exp (2 * Real.sqrt (Convex.cuttingConst : ℝ) * Real.sqrt r) :=
              hsum_le
          _ ≤ Real.exp (46 * Real.sqrt r) *
                Real.exp (2 * Real.sqrt (Convex.cuttingConst : ℝ) * Real.sqrt r) :=
              mul_le_mul_of_nonneg_right hT_exp (Real.exp_pos _).le
          _ = Real.exp ((46 + 2 * Real.sqrt (Convex.cuttingConst : ℝ)) * Real.sqrt r) := by
              rw [← Real.exp_add]; ring_nf
      have hlog := Real.exp_le_exp.mp hcomb
      have hsqrtK : Real.sqrt (Convex.cuttingConst : ℝ) ≤ 316228 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        simp only [Convex.cuttingConst_def]; norm_num
      have hmul : Real.sqrt (Convex.cuttingConst : ℝ) * Real.sqrt r ≤ 316228 * Real.sqrt r :=
        mul_le_mul_of_nonneg_right hsqrtK (Real.sqrt_nonneg _)
      linarith
    have hIbdry_le : ∀ vc ∈ T, ((Ibdry vc).card : ℝ) ≤ 2 * Real.sqrt r := fun vc hvc ↦ by
      have hinj_map : (Ibdry vc).card ≤ (P'.filter fun q ↦ inner ℝ vc.1 q = vc.2).card := by
        have hmem_ibdry : ∀ {i : Fin r}, i ∈ Ibdry vc →
            ∃ q ∈ parts i, inner ℝ vc.1 q = vc.2 := fun hi ↦ (Finset.mem_filter.mp hi).2
        let wit : Fin r → EuclideanSpace ℝ (Fin 2) := fun i ↦
          if h : i ∈ Ibdry vc then (hmem_ibdry h).choose else 0
        refine Finset.card_le_card_of_injOn wit (fun i hi ↦ ?_) (fun i hi j hj heq ↦ ?_)
        · have hi' : i ∈ Ibdry vc := hi
          have hspec := (hmem_ibdry hi').choose_spec
          have hwit : wit i = (hmem_ibdry hi').choose := dite_eq_left_of_eq_true (eq_true hi')
          rw [Finset.mem_coe, Finset.mem_filter, hwit]
          exact ⟨(hparts_sub i).1 hspec.1, hspec.2⟩
        · by_contra hij
          have hi' : i ∈ Ibdry vc := hi
          have hj' : j ∈ Ibdry vc := hj
          have hi_mem : wit i ∈ parts i := by
            rw [show wit i = (hmem_ibdry hi').choose from dite_eq_left_of_eq_true (eq_true hi')]
            exact (hmem_ibdry hi').choose_spec.1
          have hj_mem : wit j ∈ parts j := by
            rw [show wit j = (hmem_ibdry hj').choose from dite_eq_left_of_eq_true (eq_true hj')]
            exact (hmem_ibdry hj').choose_spec.1
          exact Finset.disjoint_left.mp (hparts_disj hij) hi_mem (heq ▸ hj_mem)
      have hle2 := hinj_map.trans (card_collinear_filter_le_two hP'_gp (hT_nz vc hvc) vc.2)
      have hle2_real : ((Ibdry vc).card : ℝ) ≤ 2 := by exact_mod_cast hle2
      linarith
    have hIall_nat : Iall.card ≤ Ibad.card + ∑ vc ∈ T₀, ((Iint vc).card + (Ibdry vc).card) := by
      calc Iall.card
          ≤ (Ibad ∪ T₀.biUnion fun vc ↦ Iint vc ∪ Ibdry vc).card := Finset.card_le_card hIall_sub
        _ ≤ Ibad.card + (T₀.biUnion fun vc ↦ Iint vc ∪ Ibdry vc).card := Finset.card_union_le _ _
        _ ≤ Ibad.card + ∑ vc ∈ T₀, (Iint vc ∪ Ibdry vc).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ Ibad.card + ∑ vc ∈ T₀, ((Iint vc).card + (Ibdry vc).card) :=
            Nat.add_le_add_left (Finset.sum_le_sum fun vc _ ↦ Finset.card_union_le _ _) _
    have hIall_real : (Iall.card : ℝ) ≤
        (Ibad.card : ℝ) + ∑ vc ∈ T₀, (((Iint vc).card : ℝ) + ((Ibdry vc).card : ℝ)) := by
      exact_mod_cast hIall_nat
    have hT₀_sum : ∑ vc ∈ T₀, (((Iint vc).card : ℝ) + ((Ibdry vc).card : ℝ)) ≤
        4 * (1300002 * Real.sqrt r) := by
      calc ∑ vc ∈ T₀, (((Iint vc).card : ℝ) + ((Ibdry vc).card : ℝ))
          ≤ ∑ _vc ∈ T₀, (1300002 * Real.sqrt r) := by
            refine Finset.sum_le_sum fun vc hvc ↦ ?_
            linarith [hIint_le vc (hT₀_sub hvc), hIbdry_le vc (hT₀_sub hvc)]
        _ = (T₀.card : ℝ) * (1300002 * Real.sqrt r) := by simp
        _ ≤ 4 * (1300002 * Real.sqrt r) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hT₀_card) (by positivity)
    calc (Iall.card : ℝ)
        ≤ (1 + (Convex.cuttingConst : ℝ)) * Real.sqrt r + 4 * (1300002 * Real.sqrt r) := by
          linarith
      _ = ((Convex.cuttingConst : ℝ) + 5200009) * Real.sqrt r := by ring
      _ ≤ (lowCrossingConst : ℝ) * Real.sqrt r := by
          simp only [lowCrossingConst_def, Convex.cuttingConst_def, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_ofNat]
          nlinarith [Real.sqrt_nonneg r]
  · have hIall_empty : Iall = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      apply hmeetP'
      obtain ⟨x, hxspan, hxhull⟩ := lineMeetsConvexHull_iff.mp (Finset.mem_filter.mp hi).2
      exact lineMeetsConvexHull_iff.mpr
        ⟨x, hxspan, convexHull_mono (Finset.coe_subset.mpr (hparts_sub i).1) hxhull⟩
    change (Iall.card : ℝ) ≤ (lowCrossingConst : ℝ) * Real.sqrt r
    rw [hIall_empty, Finset.card_empty, Nat.cast_zero]
    positivity

end LowCrossingPartition

end PaperLib.EuclideanGeometry

end

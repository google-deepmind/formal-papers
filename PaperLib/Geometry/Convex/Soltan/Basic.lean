module

public import PaperLib.Geometry.Convex.Soltan.Pyramid
public import PaperLib.Geometry.Convex.Soltan.SmoothNormal
public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Soltan's Homothetic Intersection Theorem

This module completes the proof of Soltan's theorem characterizing pairs of positively homothetic
simplices via homothetic translate intersections in finite-dimensional real inner product spaces,
building on `PaperLib.Geometry.Convex.Soltan.SmoothNormal` and
`PaperLib.Geometry.Convex.Soltan.Pyramid`:

- **Converse Soltan theorem** (`Convex.forall_inter_homothetic_of_simplex_homothetic`): every
  nonempty-interior translate intersection of positively homothetic full-dimensional $n$-simplices
  is positively homothetic to their intersection.
- **Compactness lower bound on smooth normals** (`Convex.ncard_smoothNormals_ge_finrank_add_one`):
  a compact convex body `K` with `0 ∈ interior K` in positive finite dimension cannot have fewer
  than `Module.finrank ℝ E + 1` smooth unit normals.
- **Soltan's homothetic intersection theorem**: unconditional proofs in both addition form
  (`Convex.exists_simplex_and_homothetic_of_forall_inter_homothetic`) and subtraction form
  (`Convex.exists_simplex_and_homothetic_of_forall_inter_vsub_homothetic`).
- **Witnesses**: the standard $d$-simplex satisfies the homothetic intersection property
  (`Convex.forall_inter_homothetic_fullSimplex`), whereas the unit square `[0, 1]^2 ⊆ ℝ²` fails
  both being a $2$-simplex and having all nonempty-interior translate intersections homothetic to
  itself (`Convex.unitSquare_not_simplex_and_not_forall_inter_homothetic`).
-/

public section

open Filter Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### Shared helpers for affine coordinates, homotheties, and dimension zero -/

section HelpersStep01

private noncomputable def simplexBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) :
    AffineBasis (Fin (Module.finrank ℝ E + 1)) ℝ E :=
  ⟨s.points, s.independent, s.affineSpan_eq_top rfl⟩

private lemma mem_vadd_smul_iff {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (d : E) {α : ℝ} (hα : α ≠ 0) (S : Set E) (y : E) :
    y ∈ d +ᵥ α • S ↔ α⁻¹ • (y - d) ∈ S := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, Set.mem_smul_set_iff_inv_smul_mem₀ hα, vadd_eq_add,
    neg_add_eq_sub]

private lemma vadd_smul_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v₁ v₂ : E) (r₁ r₂ : ℝ) (S : Set E) :
    v₁ +ᵥ r₁ • (v₂ +ᵥ r₂ • S) = (v₁ + r₁ • v₂) +ᵥ (r₁ * r₂) • S := by
  ext y
  simp only [Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(r₁ * r₂) • s, ⟨s, hs, rfl⟩, by rw [smul_add, smul_smul]; abel⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨r₁ • (v₂ + r₂ • s), ⟨v₂ + r₂ • s, ⟨r₂ • s, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩,
      by rw [smul_add, smul_smul]; abel⟩

private lemma bddAbove_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_cpt : IsCompact S) (u : E) : BddAbove ((fun x : E ↦ ⟪x, u⟫) '' S) :=
  (hS_cpt.image (continuous_id.inner continuous_const)).bddAbove

private lemma vadd_smul_closedSimplex_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (s : Affine.Simplex ℝ E n) (v : E) {r : ℝ} (hr : 0 < r) :
    ∃ s' : Affine.Simplex ℝ E n, v +ᵥ r • s.closedSimplex = s'.closedSimplex := by
  have hli : LinearIndependent ℝ
      (fun i : Fin n ↦ (v + r • s.points i.succ) - (v + r • s.points 0)) := by
    have hfun : (fun i : Fin n ↦ (v + r • s.points i.succ) - (v + r • s.points 0)) =
        fun i : Fin n ↦ r • (s.points i.succ - s.points 0) := by
      ext i
      rw [add_sub_add_left_eq_sub, smul_sub]
    rw [hfun]
    exact s.linearIndependent_points_succ_sub_zero.units_smul (fun _ ↦ Units.mk0 r hr.ne')
  refine ⟨Affine.Simplex.ofLinearIndependentSubZero (fun i ↦ v + r • s.points i) hli, ?_⟩
  rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def,
    Affine.Simplex.ofLinearIndependentSubZero_points]
  have himg : v +ᵥ r • Set.range s.points = Set.range (fun i ↦ v + r • s.points i) := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_smul_set, Set.mem_range, vadd_eq_add]
    refine ⟨?_, fun ⟨i, hy⟩ ↦ ⟨r • s.points i, ⟨s.points i, ⟨i, rfl⟩, rfl⟩, hy ▸ rfl⟩⟩
    rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  have hsmul : r • convexHull ℝ (Set.range s.points) = convexHull ℝ (r • Set.range s.points) := by
    have h1 := ((LinearMap.lsmul ℝ E r).image_convexHull (Set.range s.points)).symm
    have h2 : (r • convexHull ℝ (Set.range s.points)) =
        ⇑(LinearMap.lsmul ℝ E r) '' convexHull ℝ (Set.range s.points) := rfl
    have h3 : (r • Set.range s.points) = ⇑(LinearMap.lsmul ℝ E r) '' Set.range s.points := rfl
    rw [h2, h3, h1]
  rw [← himg, convexHull_vadd, hsmul]

private lemma exists_simplex_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h0 : Module.finrank ℝ E = 0)
    {K M : Set E} (hKM : (interior (K ∩ M)).Nonempty) :
    (∃ s₁ : Affine.Simplex ℝ E (Module.finrank ℝ E), K = s₁.closedSimplex) ∧
      (∃ s₂ : Affine.Simplex ℝ E (Module.finrank ℝ E), M = s₂.closedSimplex) ∧
      (∃ v : E, ∃ r : ℝ, 0 < r ∧ M = v +ᵥ r • K) := by
  have : Subsingleton E := Module.finrank_zero_iff.mp h0
  obtain ⟨c, hc⟩ := hKM
  have hsing (A : Set E) (hcA : c ∈ A) : A = {0} := by
    ext x
    simp only [Set.mem_singleton_iff]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun hx ↦ hx ▸ (Subsingleton.elim c 0 ▸ hcA)⟩
  have hK_eq := hsing K (interior_subset hc).1
  have hM_eq := hsing M (interior_subset hc).2
  have : Subsingleton (Fin (Module.finrank ℝ E + 1)) :=
    ⟨fun i j ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega)⟩
  let s : Affine.Simplex ℝ E (Module.finrank ℝ E) :=
    ⟨fun _ ↦ 0, affineIndependent_of_subsingleton ℝ _⟩
  have hs : s.closedSimplex = {0} := by
    rw [Affine.Simplex.closedSimplex_def]
    have hr : Set.range s.points = ({0} : Set E) := by ext x; simp [s]
    rw [hr, convexHull_singleton]
  refine ⟨⟨s, hK_eq.trans hs.symm⟩, ⟨s, hM_eq.trans hs.symm⟩, 0, 1, zero_lt_one, ?_⟩
  simp [hK_eq, hM_eq]

private lemma inter_vadd_homothetic_shift {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K M : Set E} (c : E)
    (h_hom : ∀ z : E, (interior (K ∩ (z +ᵥ M))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ M) = v +ᵥ r • (K ∩ M)) :
    ∀ z : E, (interior (((-c) +ᵥ K) ∩ (z +ᵥ ((-c) +ᵥ M)))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧
        ((-c) +ᵥ K) ∩ (z +ᵥ ((-c) +ᵥ M)) = v +ᵥ r • (((-c) +ᵥ K) ∩ ((-c) +ᵥ M)) := by
  intro z hz
  have hcomm : z +ᵥ ((-c) +ᵥ M) = (-c) +ᵥ (z +ᵥ M) := by
    rw [vadd_vadd, vadd_vadd, add_comm z (-c)]
  have hinter : ((-c) +ᵥ K) ∩ (z +ᵥ ((-c) +ᵥ M)) = (-c) +ᵥ (K ∩ (z +ᵥ M)) := by
    rw [hcomm, Set.vadd_set_inter]
  rw [hinter, interior_vadd] at hz
  obtain ⟨_, w, hw, rfl⟩ := hz
  obtain ⟨v, r, hr, heq⟩ := h_hom z ⟨w, hw⟩
  refine ⟨-c + v + r • c, r, hr, ?_⟩
  rw [hinter, heq, vadd_vadd, ← Set.vadd_set_inter]
  have hcomp := vadd_smul_comp (-c + v + r • c) (-c) r 1 (K ∩ M)
  rw [one_smul, mul_one, smul_neg, add_neg_cancel_right] at hcomp
  exact hcomp.symm

end HelpersStep01

/-! ### Converse Soltan theorem for positively homothetic simplices -/

section ConverseSoltan

private lemma vadd_smul_closedSimplex_eq_coord_set {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : Affine.Simplex ℝ E (Module.finrank ℝ E))
    (v : E) {r : ℝ} (hr : 0 < r) :
    let b := simplexBasis s
    v +ᵥ r • s.closedSimplex =
      {y : E | ∀ j, (b.coord j).linear v - r * b.coord j 0 ≤ (b.coord j).linear y} := by
  intro b
  have hcoord_mem (x : E) : x ∈ s.closedSimplex ↔ ∀ j, 0 ≤ b.coord j x := by
    rw [s.mem_closedSimplex_iff]
    refine ⟨fun ⟨α, hα0, hα1, hαx⟩ j ↦ ?_, fun h0 ↦
      ⟨fun j ↦ b.coord j x, h0, b.sum_coord_apply_eq_one x,
        b.linear_combination_coord_eq_self x⟩⟩
    have hb : b.coord j (∑ i, α i • b i) = α j := by
      simpa [Finset.univ.affineCombination_eq_linear_combination _ _ hα1] using
        b.coord_apply_combination_of_mem (Finset.mem_univ j) hα1
    exact (hαx ▸ hb) ▸ hα0 j
  have hcoord_eq (x : E) (j : Fin (Module.finrank ℝ E + 1)) :
      b.coord j x = b.coord j 0 + (b.coord j).linear x := by
    have h := (b.coord j).map_vadd 0 x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h.trans (add_comm _ _)
  ext y
  rw [mem_vadd_smul_iff v hr.ne', sub_eq_neg_add, hcoord_mem, Set.mem_ofPred_eq]
  refine forall_congr' fun j ↦ ?_
  rw [hcoord_eq, map_smul, smul_eq_mul, map_add, map_neg]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hr.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at hmul
    linarith
  · intro h
    have h1 : 0 ≤ r * b.coord j 0 + (-(b.coord j).linear v + (b.coord j).linear y) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
    rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at h2
    exact h2

/-- **Converse of Soltan's Theorem**: if `K = s.closedSimplex` is a full-dimensional $n$-simplex in
`E` and `M = v₀ +ᵥ r₀ • K` ($r₀ > 0$) is a positive homothet of `K`, then every translate
intersection `K ∩ (z +ᵥ M)` with nonempty interior is itself a positive homothet of `K`. In
particular, if `(interior (K ∩ M)).Nonempty`, then every nonempty-interior intersection
`K ∩ (z +ᵥ M)` is positively homothetic to `K ∩ M`. -/
theorem forall_inter_homothetic_of_simplex_homothetic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K M : Set E} (s : Affine.Simplex ℝ E (Module.finrank ℝ E)) (hK : K = s.closedSimplex)
    {v₀ : E} {r₀ : ℝ} (hr₀ : 0 < r₀) (hM : M = v₀ +ᵥ r₀ • K)
    (hKM_int : (interior (K ∩ M)).Nonempty) :
    ∀ z : E, (interior (K ∩ (z +ᵥ M))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ M) = v +ᵥ r • (K ∩ M) := by
  have hinter_hom (w : E) {r₁ : ℝ} (hr₁ : 0 < r₁)
      (hw : (interior (K ∩ (w +ᵥ r₁ • K))).Nonempty) :
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (w +ᵥ r₁ • K) = v +ᵥ r • K := by
    by_cases hsub : Module.finrank ℝ E = 0
    · have : Subsingleton E := Module.finrank_zero_iff.mp hsub
      obtain ⟨c, hc⟩ := hw
      have hK_sing : K = {0} := by
        ext x
        simp only [Set.mem_singleton_iff]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun hx ↦ hx ▸ (Subsingleton.elim c 0 ▸
          (interior_subset hc).1)⟩
      refine ⟨0, 1, zero_lt_one, ?_⟩
      rw [one_smul, zero_vadd, hK_sing]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_vadd_set, Set.mem_smul_set, Set.mem_singleton_iff,
        vadd_eq_add]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, 0, ⟨0, rfl, smul_zero r₁⟩, Subsingleton.elim _ _⟩⟩
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hsub)
    let b := simplexBasis s
    have hK_rep : K =
        {y : E | ∀ j, (b.coord j).linear 0 - 1 * b.coord j 0 ≤ (b.coord j).linear y} := by
      have h := vadd_smul_closedSimplex_eq_coord_set s 0 zero_lt_one
      rwa [one_smul, zero_vadd, ← hK] at h
    have hM_rep : w +ᵥ r₁ • K =
        {y : E | ∀ j, (b.coord j).linear w - r₁ * b.coord j 0 ≤ (b.coord j).linear y} := by
      rw [hK]
      exact vadd_smul_closedSimplex_eq_coord_set s w hr₁
    let m : Fin (Module.finrank ℝ E + 1) → ℝ := fun j ↦
      max ((b.coord j).linear 0 - 1 * b.coord j 0) ((b.coord j).linear w - r₁ * b.coord j 0)
    have hinter_rep : K ∩ (w +ᵥ r₁ • K) = {y : E | ∀ j, m j ≤ (b.coord j).linear y} := by
      rw [hM_rep, hK_rep]
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, m, max_le_iff]
      exact ⟨fun ⟨h1, h2⟩ j ↦ ⟨h1 j, h2 j⟩, fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩
    have hcoord_eq (y : E) (j : Fin (Module.finrank ℝ E + 1)) :
        b.coord j y = b.coord j 0 + (b.coord j).linear y := by
      have h := (b.coord j).map_vadd 0 y
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h.trans (add_comm _ _)
    have hsum_lin (y : E) : ∑ j, (b.coord j).linear y = 0 := by
      have h0 := b.sum_coord_apply_eq_one 0
      have hy := b.sum_coord_apply_eq_one y
      have hdiff (j : Fin _) : (b.coord j).linear y = b.coord j y - b.coord j 0 := by
        linarith [hcoord_eq y j]
      simp_rw [hdiff, Finset.sum_sub_distrib, hy, h0, sub_self]
    let σ : ℝ := -∑ j, m j
    obtain ⟨c, hc⟩ := hw
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    let c' : E := c + (ε / (2 * ‖u‖)) • u
    have hne_cc' : c ≠ c' := fun heq ↦ hu <| by
      have hsm : (ε / (2 * ‖u‖)) • u = 0 := by simpa [c'] using sub_eq_zero.mpr heq.symm
      exact (smul_eq_zero.mp hsm).resolve_left
        (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hu))).ne'
    have hc_mem : c ∈ {y : E | ∀ j, m j ≤ (b.coord j).linear y} :=
      hinter_rep ▸ interior_subset hc
    have hc'_mem : c' ∈ {y : E | ∀ j, m j ≤ (b.coord j).linear y} := hinter_rep ▸ hball (by
      rw [Metric.mem_ball, dist_eq_norm, (show c' - c = (ε / (2 * ‖u‖)) • u by simp [c']),
        norm_smul, Real.norm_of_nonneg (div_nonneg hε.le (by positivity)),
        div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hu)]
      linarith)
    have hσ_pos : 0 < σ := by
      have hge0 : 0 ≤ σ := by
        have hsum : ∑ j, m j ≤ ∑ j, (b.coord j).linear c := Finset.sum_le_sum fun j _ ↦ hc_mem j
        rw [hsum_lin c] at hsum
        dsimp [σ]
        linarith
      refine hge0.lt_of_ne' fun hσ0 ↦ hne_cc' ?_
      have hsum_m : ∑ j, m j = 0 := by dsimp [σ] at hσ0; linarith
      have heq_coord (y : E) (hy : ∀ j, m j ≤ (b.coord j).linear y) (j : Fin _) :
          (b.coord j).linear y = m j := by
        have hsum_zero : ∑ i, ((b.coord i).linear y - m i) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_lin y, hsum_m, sub_zero]
        exact sub_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          sub_nonneg.mpr (hy i)).mp hsum_zero j (Finset.mem_univ j)
      refine b.ext_elem fun j ↦ ?_
      rw [hcoord_eq c j, hcoord_eq c' j, heq_coord c hc_mem j, heq_coord c' hc'_mem j]
    let w_v : Fin (Module.finrank ℝ E + 1) → ℝ := fun j ↦ m j + (σ + 1) * b.coord j 0
    have hw_v_sum : ∑ j, w_v j = 1 := by
      simp only [w_v, Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one 0]
      dsimp [σ]
      ring
    let v : E := Finset.univ.affineCombination ℝ b w_v
    have hv_lin (j : Fin (Module.finrank ℝ E + 1)) :
        (b.coord j).linear v = m j + σ * b.coord j 0 := by
      have hcoord := b.coord_apply_combination_of_mem (Finset.mem_univ j) hw_v_sum
      dsimp [w_v] at hcoord
      linarith [hcoord_eq v j]
    refine ⟨v, σ, hσ_pos, ?_⟩
    rw [hinter_rep, hK, vadd_smul_closedSimplex_eq_coord_set s v hσ_pos]
    ext y
    simp only [Set.mem_ofPred_eq]
    exact forall_congr' fun j ↦ by simp only [b, hv_lin j]; constructor <;> intro h <;> linarith
  rw [hM] at hKM_int
  obtain ⟨v₁, r₁, hr₁, hKM_eq⟩ := hinter_hom v₀ hr₀ hKM_int
  intro z hz
  have hcomm : z +ᵥ (v₀ +ᵥ r₀ • K) = (z + v₀) +ᵥ r₀ • K := vadd_vadd z v₀ (r₀ • K)
  have hz' : (interior (K ∩ ((z + v₀) +ᵥ r₀ • K))).Nonempty := by rwa [hM, hcomm] at hz
  obtain ⟨v₂, r₂, hr₂, hKz_eq⟩ := hinter_hom (z + v₀) hr₀ hz'
  refine ⟨v₂ - (r₂ / r₁) • v₁, r₂ / r₁, div_pos hr₂ hr₁, ?_⟩
  rw [hM, hcomm, hKz_eq, hKM_eq, vadd_smul_comp, div_mul_cancel₀ _ hr₁.ne', sub_add_cancel]

end ConverseSoltan

/-! ### Compactness lower bound on smooth normals -/

section SmoothNormalsLowerStep5

/-- **Compactness lower bound on smooth unit normals**: in a space `E` of positive finite
dimension, a compact convex body `K ⊆ E` with `0 ∈ interior K` whose smooth unit normals form a
finite set must satisfy `Module.finrank ℝ E + 1 ≤ (Convex.SmoothNormals K).ncard`. -/
theorem ncard_smoothNormals_ge_finrank_add_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 0 < Module.finrank ℝ E)
    {K : Set E} (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    (hfin : (SmoothNormals K).Finite) :
    Module.finrank ℝ E + 1 ≤ (SmoothNormals K).ncard := by
  by_contra! hlt
  have hle : hfin.toFinset.card ≤ Module.finrank ℝ E := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; omega
  let Φ : E →ₗ[ℝ] (hfin.toFinset → ℝ) :=
    { toFun := fun x u ↦ ⟪x, u.val⟫
      map_add' := fun x y ↦ funext fun _ ↦ inner_add_left _ _ _
      map_smul' := fun c x ↦ funext fun _ ↦ real_inner_smul_left _ _ _ }
  have hex_ray : ∃ v : E, v ≠ 0 ∧ ∀ u ∈ SmoothNormals K, ⟪v, u⟫ ≤ 0 := by
    by_cases hker : LinearMap.ker Φ = ⊥
    · have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp hker
      have hrank_le := Φ.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_pi, Fintype.card_coe] at hrank_le
      have hrank_eq : Module.finrank ℝ E = Module.finrank ℝ (hfin.toFinset → ℝ) := by
        rw [Module.finrank_pi, Fintype.card_coe]; omega
      have hsurj : Function.Surjective Φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mp hinj
      obtain ⟨v, hv⟩ := hsurj (fun _ ↦ -1)
      have hne_empty : hfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u₀, hu₀⟩ := hne_empty
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        have h1 := congrFun hv ⟨u₀, hu₀⟩
        simp [Φ, hv0] at h1
      refine ⟨v, hv_ne, fun u hu ↦ ?_⟩
      have h1 := congrFun hv ⟨u, hfin.mem_toFinset.mpr hu⟩
      dsimp [Φ] at h1
      linarith
    · obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      refine ⟨v, hv_ne, fun u hu ↦ ?_⟩
      have h1 := congrFun (LinearMap.mem_ker.mp hv_ker) ⟨u, hfin.mem_toFinset.mpr hu⟩
      dsimp [Φ] at h1
      linarith
  obtain ⟨v, hv_ne, hv_le⟩ := hex_ray
  have hray_K (t : ℝ) (ht : 0 ≤ t) : t • v ∈ K := by
    rw [eq_iInter_smoothNormals_halfspace hK_cpt hK_conv h0]
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro u hu
    have h0_le : 0 ≤ sSup ((fun y : E ↦ ⟪y, u⟫) '' K) := by
      simpa using le_csSup (bddAbove_inner hK_cpt u) ⟨0, interior_subset h0, rfl⟩
    have htv_le : ⟪t • v, u⟫ ≤ 0 := by
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos ht (hv_le u hu)
    exact htv_le.trans h0_le
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall 0
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have hmem := hray_K t (by positivity)
  have hnorm := Metric.mem_closedBall.mp (hR hmem)
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hvn.ne'] at hnorm
  linarith [le_max_left R 0, le_max_right R 0]

end SmoothNormalsLowerStep5

/-! ### Main theorems: Soltan's homothetic intersection theorem -/

section MainSoltan

/-- **Soltan's Homothetic Intersection Theorem (addition form)**: if `K, M ⊆ E` are compact convex
sets in a finite-dimensional real inner product space such that `interior (K ∩ M)` is nonempty and
every translate intersection `K ∩ (z +ᵥ M)` with nonempty interior is positively homothetic to
`K ∩ M`, then `K` and `M` are positively homothetic `n`-simplices (`n = Module.finrank ℝ E`). -/
theorem exists_simplex_and_homothetic_of_forall_inter_homothetic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K M : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hM_cpt : IsCompact M) (hM_conv : Convex ℝ M)
    (hKM_int : (interior (K ∩ M)).Nonempty)
    (h_hom : ∀ z : E, (interior (K ∩ (z +ᵥ M))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ M) = v +ᵥ r • (K ∩ M)) :
    (∃ s₁ : Affine.Simplex ℝ E (Module.finrank ℝ E), K = s₁.closedSimplex) ∧
      (∃ s₂ : Affine.Simplex ℝ E (Module.finrank ℝ E), M = s₂.closedSimplex) ∧
      (∃ v : E, ∃ r : ℝ, 0 < r ∧ M = v +ᵥ r • K) := by
  by_cases hdim0 : Module.finrank ℝ E = 0
  · exact exists_simplex_of_subsingleton hdim0 hKM_int
  have hdim : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hdim0
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨c, hc⟩ := hKM_int
  let K' : Set E := (-c) +ᵥ K
  let M' : Set E := (-c) +ᵥ M
  let S : Set E := K' ∩ M'
  have hK'_cpt : IsCompact K' := hK_cpt.vadd (-c)
  have hK'_conv : Convex ℝ K' := hK_conv.vadd (-c)
  have hM'_cpt : IsCompact M' := hM_cpt.vadd (-c)
  have hM'_conv : Convex ℝ M' := hM_conv.vadd (-c)
  have hS_cpt : IsCompact S := hK'_cpt.inter hM'_cpt
  have hS_conv : Convex ℝ S := hK'_conv.inter hM'_conv
  have h0_S : (0 : E) ∈ interior S := by
    have hS_eq : S = (-c) +ᵥ (K ∩ M) := Set.vadd_set_inter.symm
    rw [hS_eq, interior_vadd]
    exact ⟨c, hc, by simp⟩
  have h0_K' : (0 : E) ∈ interior K' := interior_mono inter_subset_left h0_S
  have h0_M' : (0 : E) ∈ interior M' := interior_mono inter_subset_right h0_S
  have h_hom' := inter_vadd_homothetic_shift c h_hom
  obtain ⟨hsub_K, hsub_M⟩ := smoothNormals_subset_isPyramidDirection hK'_cpt hK'_conv hM'_cpt
    hM'_conv h0_S h_hom'
  obtain ⟨hU₀_fin, hU₀_le⟩ := finite_isPyramidDirection_and_ncard_le hS_cpt hS_conv ⟨0, h0_S⟩
  have hK'_fin : (SmoothNormals K').Finite := hU₀_fin.subset hsub_K
  have hM'_fin : (SmoothNormals M').Finite := hU₀_fin.subset hsub_M
  have hK'_ge := ncard_smoothNormals_ge_finrank_add_one hdim hK'_cpt hK'_conv h0_K' hK'_fin
  have hM'_ge := ncard_smoothNormals_ge_finrank_add_one hdim hM'_cpt hM'_conv h0_M' hM'_fin
  have hU₀_card : Set.ncard {u | IsPyramidDirection S u} = Module.finrank ℝ E + 1 := by
    have hle1 : (SmoothNormals K').ncard ≤ {u | IsPyramidDirection S u}.ncard :=
      Set.ncard_le_ncard hsub_K hU₀_fin
    omega
  have hU_eq_K : SmoothNormals K' = {u | IsPyramidDirection S u} :=
    Set.eq_of_subset_of_ncard_le hsub_K (by omega) hU₀_fin
  have hU_eq_M : SmoothNormals M' = {u | IsPyramidDirection S u} :=
    Set.eq_of_subset_of_ncard_le hsub_M (by omega) hU₀_fin
  let U₀ : Finset E := hU₀_fin.toFinset
  have hU₀_toFinset_card : U₀.card = Module.finrank ℝ E + 1 := by
    rw [← Set.ncard_eq_toFinset_card _ hU₀_fin, hU₀_card]
  let e : Fin (Module.finrank ℝ E + 1) ≃ U₀ :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe U₀).trans hU₀_toFinset_card)).symm
  let u : Fin (Module.finrank ℝ E + 1) → E := fun j ↦ (e j).val
  have hu_inj : Function.Injective u := Subtype.coe_injective.comp e.injective
  have hu_mem (j : Fin (Module.finrank ℝ E + 1)) : IsPyramidDirection S (u j) :=
    hU₀_fin.mem_toFinset.mp (e j).property
  have hu_range : Set.range u = {v | IsPyramidDirection S v} := by
    ext x
    simp only [Set.mem_range, Set.mem_ofPred_eq, u]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ hu_mem j, fun hx ↦ ?_⟩
    exact ⟨e.symm ⟨x, hU₀_fin.mem_toFinset.mpr hx⟩, by simp⟩
  choose a ha_spec using fun j ↦ (hu_mem j).2
  obtain ⟨ha_indep, ha_cross⟩ :=
    IsPyramidDirection.affineIndependent_apices_of_injective
      hS_cpt hS_conv ⟨0, h0_S⟩ hu_inj hu_mem ha_spec
  let s : Affine.Simplex ℝ E (Module.finrank ℝ E) := ⟨a, ha_indep⟩
  let b := simplexBasis s
  let H_S : E → ℝ := fun v ↦ sSup ((fun x : E ↦ ⟪x, v⟫) '' S)
  let Δ : Fin (Module.finrank ℝ E + 1) → ℝ := fun j ↦ H_S (u j) - ⟪a j, u j⟫
  have hΔ_pos (j : Fin _) : 0 < Δ j := sub_pos.mpr (ha_spec j).2.2.2.1
  have hinner_sum (w : Fin (Module.finrank ℝ E + 1) → ℝ) (hw : ∑ i, w i = 1) (j : Fin _) :
      ⟪∑ i, w i • a i, u j⟫ = H_S (u j) - w j * Δ j := by
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have herase : ∑ i ∈ Finset.univ.erase j, w i * ⟪a i, u j⟫ =
        (∑ i ∈ Finset.univ.erase j, w i) * H_S (u j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [ha_cross i j (Finset.ne_of_mem_erase hi)]
    have hsum_er : ∑ i ∈ Finset.univ.erase j, w i = 1 - w j := by
      have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)
      linarith
    rw [herase, hsum_er]
    dsimp [Δ]
    ring
  have hinner_coord (x : E) (j : Fin _) : ⟪x, u j⟫ = H_S (u j) - b.coord j x * Δ j := by
    have hx_eq : ∑ i, b.coord i x • a i = x := b.linear_combination_coord_eq_self x
    have hx_sum := b.sum_coord_apply_eq_one x
    have h := hinner_sum (fun i ↦ b.coord i x) hx_sum j
    rwa [hx_eq] at h
  have hS_eq : S = s.closedSimplex := by
    refine Subset.antisymm ?_ ?_
    · intro x hx
      rw [s.mem_closedSimplex_iff]
      refine ⟨fun i ↦ b.coord i x, fun j ↦ ?_, b.sum_coord_apply_eq_one x,
        b.linear_combination_coord_eq_self x⟩
      have hle : ⟪x, u j⟫ ≤ H_S (u j) := le_csSup (bddAbove_inner hS_cpt (u j)) ⟨x, hx, rfl⟩
      rw [hinner_coord x j] at hle
      exact nonneg_of_mul_nonneg_left (by linarith) (hΔ_pos j)
    · rw [Affine.Simplex.closedSimplex_def]
      exact hS_conv.convexHull_subset_iff.mpr (Set.range_subset_iff.mpr fun j ↦ (ha_spec j).1)
  have hhom_body (C : Set E) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
      (h0_C : (0 : E) ∈ interior C) (hU_C : SmoothNormals C = {v | IsPyramidDirection S v}) :
      ∃ v_C : E, ∃ r_C : ℝ, 0 < r_C ∧ C = v_C +ᵥ r_C • S := by
    let H_C : E → ℝ := fun v ↦ sSup ((fun x : E ↦ ⟪x, v⟫) '' C)
    have hC_iInter (y : E) : y ∈ C ↔ ∀ j, ⟪y, u j⟫ ≤ H_C (u j) := by
      nth_rw 1 [eq_iInter_smoothNormals_halfspace hC_cpt hC_conv h0_C]
      simp only [hU_C, ← hu_range, Set.mem_iInter, Set.mem_range, forall_exists_index,
        forall_apply_eq_imp_iff, Set.mem_ofPred_eq]
      rfl
    have hHC_pos (j : Fin _) : 0 < H_C (u j) := by
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_C)
      have hmem : (δ / 2) • u j ∈ C := hball <| by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (half_pos hδ).le,
          (hu_mem j).1, mul_one]
        linarith
      have hle : ⟪(δ / 2) • u j, u j⟫ ≤ H_C (u j) :=
        le_csSup (bddAbove_inner hC_cpt (u j)) ⟨_, hmem, rfl⟩
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, (hu_mem j).1, one_pow, mul_one] at hle
      linarith
    let μ : Fin (Module.finrank ℝ E + 1) → ℝ := fun j ↦ (H_S (u j) - H_C (u j)) / Δ j
    have hμ_lt (j : Fin _) : μ j < b.coord j 0 := by
      have h0_eq := hinner_coord 0 j
      rw [inner_zero_left] at h0_eq
      dsimp [μ]
      rw [div_lt_iff₀ (hΔ_pos j)]
      linarith [hHC_pos j]
    have hsum_μ : ∑ j, μ j < 1 := by
      rw [← b.sum_coord_apply_eq_one 0]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hμ_lt j
    let r_C : ℝ := 1 - ∑ j, μ j
    have hr_C : 0 < r_C := sub_pos.mpr hsum_μ
    let v_C : E := ∑ j, μ j • a j
    refine ⟨v_C, r_C, hr_C, ?_⟩
    have himg_eq (x : E) : v_C + r_C • x ∈ C ↔ x ∈ S := by
      have hsum_w : ∑ i, (μ i + r_C * b.coord i x) = 1 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one x]
        dsimp [r_C]; ring
      have hcomb_eq : v_C + r_C • x = ∑ i, (μ i + r_C * b.coord i x) • a i := by
        have hx_eq : ∑ i, b.coord i x • a i = x := b.linear_combination_coord_eq_self x
        nth_rw 1 [← hx_eq]
        dsimp [v_C]
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, add_smul]
      have hpair (j : Fin _) : ⟪v_C + r_C • x, u j⟫ =
          H_S (u j) - (μ j + r_C * b.coord j x) * Δ j := by
        rw [hcomb_eq]; exact hinner_sum _ hsum_w j
      rw [hC_iInter, hS_eq, s.mem_closedSimplex_iff]
      constructor
      · intro h
        refine ⟨fun i ↦ b.coord i x, fun j ↦ ?_, b.sum_coord_apply_eq_one x,
          b.linear_combination_coord_eq_self x⟩
        have hj := h j
        rw [hpair j] at hj
        have hμΔ : μ j * Δ j = H_S (u j) - H_C (u j) := div_mul_cancel₀ _ (hΔ_pos j).ne'
        have hnonneg : 0 ≤ r_C * b.coord j x * Δ j := by nlinarith
        exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hnonneg (hΔ_pos j)) hr_C
      · rintro ⟨α, hα0, hα1, hαx⟩ j
        rw [hpair j]
        have hcoord_x : b.coord j x = α j := by
          have hb : b.coord j (∑ i, α i • b i) = α j := by
            simpa [Finset.univ.affineCombination_eq_linear_combination _ _ hα1]
              using b.coord_apply_combination_of_mem (Finset.mem_univ j) hα1
          exact hαx ▸ hb
        have hμΔ : μ j * Δ j = H_S (u j) - H_C (u j) := div_mul_cancel₀ _ (hΔ_pos j).ne'
        have hmul : 0 ≤ r_C * b.coord j x * Δ j :=
          mul_nonneg (mul_nonneg hr_C.le (hcoord_x ▸ hα0 j)) (hΔ_pos j).le
        linarith
    ext y
    rw [mem_vadd_smul_iff v_C hr_C.ne']
    have hy_eq : v_C + r_C • (r_C⁻¹ • (y - v_C)) = y := by
      rw [smul_inv_smul₀ hr_C.ne', add_sub_cancel]
    have h := himg_eq (r_C⁻¹ • (y - v_C))
    rwa [hy_eq] at h
  obtain ⟨v_K, r_K, hr_K, hK'_eq⟩ := hhom_body K' hK'_cpt hK'_conv h0_K' hU_eq_K
  obtain ⟨v_M, r_M, hr_M, hM'_eq⟩ := hhom_body M' hM'_cpt hM'_conv h0_M' hU_eq_M
  have hK_eq : K = (c + v_K) +ᵥ r_K • S := by
    have : K = c +ᵥ K' := by rw [vadd_vadd, add_neg_cancel, zero_vadd]
    rw [this, hK'_eq, vadd_vadd]
  have hM_eq : M = (c + v_M) +ᵥ r_M • S := by
    have : M = c +ᵥ M' := by rw [vadd_vadd, add_neg_cancel, zero_vadd]
    rw [this, hM'_eq, vadd_vadd]
  rw [hS_eq] at hK_eq hM_eq
  obtain ⟨s₁, hs₁⟩ := vadd_smul_closedSimplex_eq s (c + v_K) hr_K
  obtain ⟨s₂, hs₂⟩ := vadd_smul_closedSimplex_eq s (c + v_M) hr_M
  refine ⟨⟨s₁, hK_eq.trans hs₁⟩, ⟨s₂, hM_eq.trans hs₂⟩,
    (c + v_M) - (r_M / r_K) • (c + v_K), r_M / r_K, div_pos hr_M hr_K, ?_⟩
  rw [hM_eq, hK_eq, vadd_smul_comp, div_mul_cancel₀ _ hr_K.ne', sub_add_cancel]

/-- **Soltan's Homothetic Intersection Theorem (subtraction form)**: if `K, L ⊆ E` are compact
convex sets with `(interior (K ∩ (-L))).Nonempty` such that every nonempty-interior intersection
`K ∩ (z +ᵥ (-L))` is positively homothetic to `K ∩ (-L)`, then `K` and `-L` are positively
homothetic `n`-simplices in `E`. -/
theorem exists_simplex_and_homothetic_of_forall_inter_vsub_homothetic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K L : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) (hL_cpt : IsCompact L) (hL_conv : Convex ℝ L)
    (hKL_int : (interior (K ∩ (-L))).Nonempty)
    (h_hom : ∀ z : E, (interior (K ∩ (z +ᵥ (-L)))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ (-L)) = v +ᵥ r • (K ∩ (-L))) :
    (∃ s₁ : Affine.Simplex ℝ E (Module.finrank ℝ E), K = s₁.closedSimplex) ∧
      (∃ s₂ : Affine.Simplex ℝ E (Module.finrank ℝ E), (-L) = s₂.closedSimplex) ∧
      (∃ v : E, ∃ r : ℝ, 0 < r ∧ (-L) = v +ᵥ r • K) :=
  exists_simplex_and_homothetic_of_forall_inter_homothetic hK_cpt hK_conv hL_cpt.neg hL_conv.neg
    hKL_int h_hom

end MainSoltan

/-! ### Positive and negative Soltan witnesses -/

section SoltanWitnesses

/-- Positive witness for Soltan's theorem: in `ℝ^d`, every nonempty-interior intersection of the
standard $d$-simplex `TauCeti.fullSimplex d` with a translate is positively homothetic to it. -/
theorem forall_inter_homothetic_fullSimplex (d : ℕ) :
    ∀ z : EuclideanSpace ℝ (Fin d),
      (interior (TauCeti.fullSimplex d ∩ (z +ᵥ TauCeti.fullSimplex d))).Nonempty →
      ∃ v : EuclideanSpace ℝ (Fin d), ∃ r : ℝ, 0 < r ∧
        TauCeti.fullSimplex d ∩ (z +ᵥ TauCeti.fullSimplex d) =
          v +ᵥ r • TauCeti.fullSimplex d := by
  let s0 := Affine.Simplex.stdEuclideanSimplex d
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1) ≃ Fin (d + 1) :=
    finCongr (congrArg (· + 1) finrank_euclideanSpace_fin)
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨s0.points ∘ e, s0.independent.comp_embedding e.toEmbedding⟩
  have hs : TauCeti.fullSimplex d = s.closedSimplex := by
    rw [← Affine.Simplex.stdEuclideanSimplex_closedSimplex d, Affine.Simplex.closedSimplex_def,
      Affine.Simplex.closedSimplex_def]
    exact congrArg (convexHull ℝ) (e.surjective.range_comp s0.points).symm
  have hinter : (interior (TauCeti.fullSimplex d ∩ TauCeti.fullSimplex d)).Nonempty := by
    simpa using TauCeti.nonempty_interior_fullSimplex d
  have hhom := forall_inter_homothetic_of_simplex_homothetic
    (K := TauCeti.fullSimplex d) (M := TauCeti.fullSimplex d) s hs
    (v₀ := 0) (r₀ := 1) zero_lt_one (by simp) hinter
  simpa using hhom

/-- Negative witness for Soltan's theorem: the unit square `[0, 1]^2 ⊆ ℝ²` is a compact convex body
with nonempty interior that fails both being a $2$-simplex and having all nonempty-interior
translate intersections homothetic to itself. -/
theorem unitSquare_not_simplex_and_not_forall_inter_homothetic :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    IsCompact Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty ∧
      ¬ (∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))), Q = s.closedSimplex) ∧
      ¬ (∀ z : EuclideanSpace ℝ (Fin 2), (interior (Q ∩ (z +ᵥ Q))).Nonempty →
          ∃ v : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, 0 < r ∧ Q ∩ (z +ᵥ Q) = v +ᵥ r • Q) := by
  intro Q
  have hQ_eq : Q = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹'
      (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Q, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    rfl
  have hQ_cpt : IsCompact Q := by
    rw [hQ_eq]
    have hc : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr hc
  have hQ_conv : Convex ℝ Q := by
    rw [hQ_eq]
    exact (convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1).linear_preimage
      (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap
  have hQ_int : (interior Q).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    have hball_sub : Metric.ball p (1 / 4 : ℝ) ⊆ Q := by
      intro x hx i
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : |x i - (1 / 2 : ℝ)| ≤ 1 / 4 := by
        calc |x i - (1 / 2 : ℝ)| = ‖(x - p) i‖ := rfl
          _ ≤ ‖x - p‖ := PiLp.norm_apply_le _ i
          _ ≤ 1 / 4 := hx.le
      obtain ⟨h1, h2⟩ := abs_le.mp hcoord
      exact ⟨by linarith, by linarith⟩
    exact ⟨p, interior_maximal hball_sub Metric.isOpen_ball
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))⟩
  have hnot_hom : ¬ (∀ z : EuclideanSpace ℝ (Fin 2), (interior (Q ∩ (z +ᵥ Q))).Nonempty →
      ∃ v : EuclideanSpace ℝ (Fin 2), ∃ r : ℝ, 0 < r ∧ Q ∩ (z +ᵥ Q) = v +ᵥ r • Q) := by
    intro hhom
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    have hint : (interior (Q ∩ (z +ᵥ Q))).Nonempty := by
      let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 2]
      have hball_sub : Metric.ball p (1 / 8 : ℝ) ⊆ Q ∩ (z +ᵥ Q) := by
        intro x hx
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hc0 : |x 0 - 3 / 4| ≤ 1 / 8 := by
          calc |x 0 - 3 / 4| = ‖(x - p) 0‖ := by simp [p]
            _ ≤ ‖x - p‖ := PiLp.norm_apply_le _ 0
            _ ≤ 1 / 8 := hx.le
        have hc1 : |x 1 - 1 / 2| ≤ 1 / 8 := by
          calc |x 1 - 1 / 2| = ‖(x - p) 1‖ := by simp [p]
            _ ≤ ‖x - p‖ := PiLp.norm_apply_le _ 1
            _ ≤ 1 / 8 := hx.le
        obtain ⟨a0, b0⟩ := abs_le.mp hc0
        obtain ⟨a1, b1⟩ := abs_le.mp hc1
        refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i
          · exact ⟨by dsimp; linarith, by dsimp; linarith⟩
          · exact ⟨by dsimp; linarith, by dsimp; linarith⟩
        · rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
          intro i
          fin_cases i
          · have h0 : (-z + x) 0 = x 0 - 1 / 2 := by simp [z]; ring
            rw [Fin.zero_eta, h0]
            exact ⟨by linarith, by linarith⟩
          · have h1 : (-z + x) 1 = x 1 := by simp [z]
            rw [Fin.mk_one, h1]
            exact ⟨by linarith, by linarith⟩
      exact ⟨p, interior_maximal hball_sub Metric.isOpen_ball
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))⟩
    obtain ⟨v, r, hr, heq⟩ := hhom z hint
    have h0_mem : v ∈ Q ∩ (z +ᵥ Q) := by
      rw [heq]
      refine ⟨0, ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, smul_zero r⟩, ?_⟩
      simp [vadd_eq_add]
    have he0_mem : v + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Q ∩ (z +ᵥ Q) := by
      rw [heq]
      refine ⟨_, ⟨EuclideanSpace.single 0 1, fun i ↦ by fin_cases i <;> simp, rfl⟩, rfl⟩
    have hv0_ge : 1 / 2 ≤ v 0 := by
      have h := (Set.mem_vadd_set_iff_neg_vadd_mem.mp h0_mem.2) 0
      simpa [z, vadd_eq_add] using h.1
    have hvr_le : v 0 + r ≤ 1 := by
      have h := he0_mem.1 0
      simpa using h.2
    have h_p0 : WithLp.toLp 2 ![1 / 2, 0] ∈ Q ∩ (z +ᵥ Q) := by
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      intro i; fin_cases i <;> simp [z]
    have h_p1 : WithLp.toLp 2 ![1 / 2, 1] ∈ Q ∩ (z +ᵥ Q) := by
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      intro i; fin_cases i <;> simp [z]
    rw [heq, mem_vadd_smul_iff v hr.ne'] at h_p0 h_p1
    have hv1_le : v 1 ≤ 0 := by
      have h := (h_p0 1).1
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      have := mul_le_mul_of_nonneg_left h hr.le
      rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
      linarith
    have hv1r_ge : 1 ≤ v 1 + r := by
      have h := (h_p1 1).2
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at h
      have := mul_le_mul_of_nonneg_left h hr.le
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] at this
      linarith
    linarith
  refine ⟨hQ_cpt, hQ_conv, hQ_int, ?_, hnot_hom⟩
  rintro ⟨s, hs⟩
  have hQ_self : (interior (Q ∩ Q)).Nonempty := by simpa using hQ_int
  have hhom_Q := forall_inter_homothetic_of_simplex_homothetic (K := Q) (M := Q) s hs
    (v₀ := 0) (r₀ := 1) zero_lt_one (by simp) hQ_self
  exact hnot_hom (by simpa using hhom_Q)

end SoltanWitnesses

end Convex

module

public import PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanierHomotopy
public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.MetricSpace.GromovBoundary.FloydCompletion

/-!
# Gromov Compactification Pair Functoriality and Bestvina–Mess Boundary Cohomology

This module extends the Alexander–Spanier cohomology infrastructure of
`PaperLib.AlgebraicTopology.Cohomology.AlexanderSpanier` to Gromov compactifications of roughly
geodesic Gromov hyperbolic spaces and formalizes the canonical Bestvina–Mess boundary cohomology
predicate:
1. **Gromov boundary and compactification functoriality**: using Morse stability
   (`Metric.IsGromovHyperbolicWith.exists_morse_bound`) and rough geodesics
   (`Metric.IsRoughlyGeodesic`), any quasi-isometric embedding $\Phi : X \to Y$ induces a
   continuous map `Metric.gromovBoundaryMap` on sequential Gromov boundaries; quasi-isometries
   induce homeomorphisms `Metric.gromovBoundaryHomeomorph` (preserving `coveringDim`); and
   continuous quasi-isometric embeddings induce continuous pair maps
   `Metric.gromovCompactificationMap : C(GromovCompactification o_X, GromovCompactification o_Y)`.
2. **Compact-support neighborhood bridge and compactness on proper spaces**: when `ProperSpace Y`
   and `IsRoughlyGeodesicFrom o_Y` hold, every open neighborhood of `Set.range (inr o_Y)` in
   `GromovCompactification o_Y` contains `inl o_Y '' (Metric.ball o_Y ξ)ᶜ` for some $\xi > 0$,
   and `GromovCompactification o_Y` is compact (`Metric.compactSpace_gromovCompactification`).
3. **Bestvina–Mess boundary cohomology and compactification (`[BM91, Thm. 1.2 & Cor. 1.4]`)**:
   defines `Metric.HasBestvinaMessBoundaryCohomology` and
   `Metric.HasBestvinaMessCompactification` cleanly as (under standard Lean axioms) `Prop`
   predicates
   with `_def`
   and `@[simp, grind =] _iff` lemmas, together with unconditional witnesses in Lean with standard
   axioms on
   $\mathbb{Z}$ (`∂ℤ ≃ₜ Bool`, `coveringDim (GromovBoundary (0 : ℤ)) = 0`,
   `HasBestvinaMessBoundaryCohomology ℤ 0 1`, `¬ HasBestvinaMessBoundaryCohomology ℤ 0 2`,
   `¬ HasBestvinaMessCompactification ℤ 0 1`) and $\mathbb{R}$
   (`GromovCompactification (0 : ℝ) ≃ₜ unitInterval`,
   `HasBestvinaMessCompactification ℝ 0 m` for all $m \ge 1$).

## Main declarations

- `Metric.gromovBoundaryMap`, `Metric.continuous_gromovBoundaryMap`,
  `Metric.gromovBoundaryHomeomorph`, `Metric.gromovBoundaryHomeomorph_coveringDim`:
  functorial boundary maps, homeomorphisms from quasi-isometries, and covering-dimension
  preservation.
- `Metric.gromovCompactificationMap`, `Metric.gromovCompactificationMap_inl`,
  `Metric.gromovCompactificationMap_inr`,
  `Metric.exists_ball_compl_subset_of_isOpen_gromovCompactification`,
  `Metric.compactSpace_gromovCompactification`, `Metric.instCompactSpaceGromovCompactification`:
  continuous compactification pair extensions, properness neighborhood escape, and compactness.
- `Metric.HasBestvinaMessBoundaryCohomology`, `Metric.hasBestvinaMessBoundaryCohomology_def`,
  `Metric.hasBestvinaMessBoundaryCohomology_iff`,
  `Metric.HasBestvinaMessCompactification`, `Metric.hasBestvinaMessCompactification_def`,
  `Metric.hasBestvinaMessCompactification_iff`:
  canonical Bestvina–Mess boundary cohomology and compactification acyclicity predicates.
- `Metric.gromovBoundaryIntHomeomorphBool`, `Metric.coveringDim_gromovBoundary_int`,
  `Metric.nontrivial_reducedASCohomology_gromovBoundary_int`,
  `Metric.hasBestvinaMessBoundaryCohomology_int`,
  `Metric.not_hasBestvinaMessBoundaryCohomology_int_two`,
  `Metric.gromovCompactificationRealHomeomorph`,
  `Metric.subsingleton_reducedASCohomology_gromovCompactification_real`,
  `Metric.hasBestvinaMessCompactification_real`,
  `Metric.nontrivial_reducedASCohomology_gromovCompactification_int`,
  `Metric.not_hasBestvinaMessCompactification_int_one`:
  unconditional $\mathbb{Z}$ and $\mathbb{R}$ positive and negative witnesses.
-/

@[expose] public section

open Filter Set Topology AlgebraicTopology
open scoped ENNReal

namespace Metric

universe u v

/-! ### 1. Gromov Product Lower Bound Under Quasi-Isometric Embeddings -/

section GromovQI

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [IsGromovHyperbolic X] [IsGromovHyperbolic Y] [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y]

private lemma gromovProduct_add_basepoint_le {W : Type*} [PseudoMetricSpace W] (o₁ o₂ a b : W) :
    gromovProduct o₁ a b ≤ gromovProduct o₂ a b + dist o₁ o₂ := by
  linarith [gromovProduct_eq o₁ a b, gromovProduct_eq o₂ a b,
    dist_triangle o₁ o₂ a, dist_triangle o₁ o₂ b]

private lemma rough_geodesic_zero' {c : ℝ} {W : Type*} [PseudoMetricSpace W] {N t : ℕ} {a : W}
    {γ : ℕ → W} (h0 : γ 0 = a) (ht : t ≤ N)
    (hγ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (γ i) (γ j)| ≤ c) :
    (t : ℝ) - c ≤ dist a (γ t) ∧ dist a (γ t) ≤ (t : ℝ) + c := by
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp (hγ (Nat.zero_le t) ht)
  rw [h0, Nat.cast_zero, sub_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

private lemma rough_triangle_slim_half' {δ c : ℝ} {W : Type*} [PseudoMetricSpace W]
    (hW : IsGromovHyperbolicWith δ W) (hc : 0 ≤ c) {a b e : W} {Nab Nae : ℕ}
    {γab γae : ℕ → W} (hab0 : γab 0 = a) (habN : γab Nab = b)
    (hae0 : γae 0 = a) (haeN : γae Nae = e)
    (hγab : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nab → |(j : ℝ) - (i : ℝ) - dist (γab i) (γab j)| ≤ c)
    (hγae : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ Nae → |(j : ℝ) - (i : ℝ) - dist (γae i) (γae j)| ≤ c)
    {t : ℕ} (ht : t ≤ Nae) (ht_gp : (t : ℝ) ≤ gromovProduct a b e + c) :
    ∃ s ≤ Nab, dist (γae t) (γab s) ≤ 4 * δ + 9 * c := by
  let s : ℕ := min t Nab
  have hs_le : s ≤ Nab := min_le_right t Nab
  have hdab := rough_geodesic_zero' hab0 le_rfl hγab
  have hdae := rough_geodesic_zero' hae0 le_rfl hγae
  have hdau := rough_geodesic_zero' hae0 ht hγae
  have hdav := rough_geodesic_zero' hab0 hs_le hγab
  rw [habN] at hdab; rw [haeN] at hdae
  have hs_lo : (t : ℝ) - 2 * c ≤ (s : ℝ) := by
    rcases le_total t Nab with hle | hle
    · rw [show s = t from min_eq_left hle]; linarith
    · rw [show s = Nab from min_eq_right hle]; linarith [gromovProduct_le_dist_left a b e]
  have hs_hi : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast min_le_left t Nab
  have hgp_aue : (t : ℝ) - (3 / 2) * c ≤ gromovProduct a (γae t) e := by
    have h3 := (abs_sub_le_iff.mp (hγae ht le_rfl)).2
    rw [haeN] at h3; linarith [gromovProduct_eq a (γae t) e]
  have hgp_avb : (t : ℝ) - (7 / 2) * c ≤ gromovProduct a (γab s) b := by
    have h3 := (abs_sub_le_iff.mp (hγab hs_le le_rfl)).2
    rw [habN] at h3; linarith [gromovProduct_eq a (γab s) b]
  have hgp_ave : (t : ℝ) - (7 / 2) * c - δ ≤ gromovProduct a (γab s) e := by
    linarith [hW.le_gromovProduct a (γab s) b e,
      le_min hgp_avb (show (t : ℝ) - (7 / 2) * c ≤ gromovProduct a b e by linarith)]
  have hgp_avu : (t : ℝ) - (7 / 2) * c - 2 * δ ≤ gromovProduct a (γab s) (γae t) := by
    have h := hW.le_gromovProduct a (γab s) e (γae t); rw [gromovProduct_comm a e (γae t)] at h
    linarith [le_min hgp_ave (show (t : ℝ) - (7 / 2) * c - δ ≤ gromovProduct a (γae t) e by
      linarith [hW.nonneg])]
  exact ⟨s, hs_le, by linarith [gromovProduct_eq a (γab s) (γae t), dist_comm (γab s) (γae t)]⟩

/-- Quantitative Gromov product transfer under a quasi-isometric embedding between roughly geodesic
Gromov hyperbolic spaces: there exist constants $A > 0$ and $B \ge 0$ depending only on $(L, C)$
and the hyperbolicity / rough-geodesic constants of $X, Y$ such that for all $o, a, b \in X$,
$A \cdot (a \mid b)_o - B \le (f(a) \mid f(b))_{f(o)}$. -/
theorem IsQuasiIsometricEmbedding.exists_gromovProduct_linear_lower_bound
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometricEmbedding L C f) :
    ∃ (A B : ℝ), 0 < A ∧ 0 ≤ B ∧
      ∀ o a b : X, A * gromovProduct o a b - B ≤ gromovProduct (f o) (f a) (f b) := by
  obtain ⟨cX, hcX⟩ := IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := X)
  obtain ⟨cY, hcY⟩ := IsRoughlyGeodesic.exists_isRoughlyGeodesicWith (X := Y)
  obtain ⟨δX, hδX⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨δY, hδY⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := Y)
  have hcX0 : 0 ≤ cX := hcX.1
  have hcY0 : 0 ≤ cY := hcY.1
  have hδY0 : 0 ≤ δY := hδY.nonneg
  have hL : 1 ≤ L := hf.one_le
  have hLpos : 0 < L := hf.pos
  have hC : 0 ≤ C := hf.nonneg
  let C' : ℝ := L * cX + C
  have hC' : 0 ≤ C' := by positivity
  obtain ⟨H, hH, hmorse⟩ := hδY.exists_morse_bound hcY0 hL hC'
  let K : ℝ := 8 * δY + 23 * cY + 1
  have hK : 0 ≤ K := by positivity
  let B : ℝ := K + H + C + L⁻¹ * (3 / 2 * cX)
  have hB : 0 ≤ B := by positivity
  refine ⟨L⁻¹, B, inv_pos.mpr hLpos, hB, fun o a b ↦ ?_⟩
  obtain ⟨NX, σ, hσ0, hσN, hσ⟩ := hcX.2 a b
  obtain ⟨Nab, γab, hab0, habN, hγab⟩ := hcY.2 (f a) (f b)
  obtain ⟨Nao, γao, hao0, haoN, hγao⟩ := hcY.2 (f a) (f o)
  let t : ℕ := min ⌊gromovProduct (f a) (f o) (f b)⌋₊ Nab
  have ht_le : t ≤ Nab := min_le_right _ _
  have hgp_nn : 0 ≤ gromovProduct (f a) (f o) (f b) := gromovProduct_nonneg _ _ _
  have hgp_le_Nab : gromovProduct (f a) (f o) (f b) ≤ (Nab : ℝ) + cY := by
    have hdist : dist (f a) (f b) ≤ (Nab : ℝ) + cY :=
      (rough_geodesic_zero' hab0 le_rfl hγab).2 |> fun h ↦ by simpa only [habN] using h
    exact (gromovProduct_le_dist_right (f a) (f o) (f b)).trans hdist
  have ht_hi : (t : ℝ) ≤ gromovProduct (f a) (f o) (f b) + cY := by
    have h1 : (t : ℝ) ≤ ⌊gromovProduct (f a) (f o) (f b)⌋₊ :=
      Nat.cast_le.mpr (min_le_left _ _)
    have h2 : (⌊gromovProduct (f a) (f o) (f b)⌋₊ : ℝ) ≤ gromovProduct (f a) (f o) (f b) :=
      Nat.floor_le hgp_nn
    linarith
  have ht_lo : gromovProduct (f a) (f o) (f b) - cY - 1 ≤ (t : ℝ) := by
    rcases le_total ⌊gromovProduct (f a) (f o) (f b)⌋₊ Nab with hle | hle
    · rw [show t = ⌊gromovProduct (f a) (f o) (f b)⌋₊ from min_eq_left hle]
      linarith [Nat.lt_floor_add_one (gromovProduct (f a) (f o) (f b))]
    · rw [show t = Nab from min_eq_right hle]
      linarith
  obtain ⟨s, hs, hdist_ts⟩ :=
    rough_triangle_slim_half' hδY hcY0 hao0 haoN hab0 habN hγao hγab ht_le ht_hi
  have hd_fa_t : (t : ℝ) - cY ≤ dist (f a) (γab t) := (rough_geodesic_zero' hab0 ht_le hγab).1
  have hd_fa_s : dist (f a) (γao s) + dist (γao s) (f o) ≤ dist (f a) (f o) + 3 * cY := by
    have h1 := (abs_sub_le_iff.mp (hγao (Nat.zero_le s) hs)).2
    have h2 := (abs_sub_le_iff.mp (hγao hs le_rfl)).2
    have h3 := (abs_sub_le_iff.mp (hγao (Nat.zero_le Nao) le_rfl)).1
    rw [hao0, Nat.cast_zero, sub_zero] at h1 h3
    rw [haoN] at h2 h3
    linarith
  have hdist_fo_t : dist (f o) (γab t) ≤ gromovProduct (f o) (f a) (f b) + K := by
    have hd_s_t : dist (f a) (γab t) ≤ dist (f a) (γao s) + dist (γab t) (γao s) := by
      linarith [dist_triangle (f a) (γao s) (γab t), dist_comm (γab t) (γao s)]
    have hd_fo_ts : dist (f o) (γab t) ≤ dist (f o) (γao s) + dist (γab t) (γao s) := by
      linarith [dist_triangle (f o) (γao s) (γab t), dist_comm (γab t) (γao s)]
    have hgp_id : gromovProduct (f o) (f a) (f b) =
        dist (f a) (f o) - gromovProduct (f a) (f o) (f b) := by
      linarith [gromovProduct_eq (f o) (f a) (f b), gromovProduct_eq (f a) (f o) (f b),
        dist_comm (f o) (f a), dist_comm (f o) (f b)]
    linarith [dist_comm (γao s) (f o), dist_comm (f o) (γao s)]
  have hfσ : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ NX →
      L⁻¹ * ((j : ℝ) - (i : ℝ)) - C' ≤ dist (f (σ i)) (f (σ j)) ∧
        dist (f (σ i)) (f (σ j)) ≤ L * ((j : ℝ) - (i : ℝ)) + C' := fun i j hij hjN ↦ by
    obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp (hσ hij hjN)
    have hq1 := hf.le_dist (σ i) (σ j)
    have hq2 := hf.dist_le (σ i) (σ j)
    have hinv_le : L⁻¹ * ((j : ℝ) - (i : ℝ)) - L⁻¹ * cX ≤ L⁻¹ * dist (σ i) (σ j) := by
      have := mul_le_mul_of_nonneg_left (show (j : ℝ) - (i : ℝ) - cX ≤ dist (σ i) (σ j) by
        linarith) (inv_nonneg.mpr hLpos.le)
      linarith
    have hinv_c : L⁻¹ * cX ≤ L * cX := by
      have hinvL : L⁻¹ ≤ L := (inv_le_one_of_one_le₀ hL).trans hL
      exact mul_le_mul_of_nonneg_right hinvL hcX0
    constructor
    · simp only [C']; linarith
    · simp only [C']; nlinarith [hf.pos]
  obtain ⟨u, hu, hdist_morse⟩ :=
    hmorse Nab NX γab (f ∘ σ) (by simp [hab0, hσ0]) (by simp [habN, hσN]) hγab hfσ t ht_le
  have hd_o_u : dist o (σ u) ≤ L * (dist (f o) (γab t) + H + C) := by
    have h1 : L⁻¹ * dist o (σ u) - C ≤ dist (f o) (f (σ u)) := hf.le_dist o (σ u)
    have h2 : dist (f o) (f (σ u)) ≤ dist (f o) (γab t) + dist (γab t) (f (σ u)) :=
      dist_triangle _ _ _
    have h3 : dist (γab t) (f (σ u)) ≤ H := hdist_morse
    have hmul := mul_le_mul_of_nonneg_left (show L⁻¹ * dist o (σ u) ≤ dist (f o) (γab t) + H + C by
      linarith) hLpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at hmul
  have hgp_X : gromovProduct o a b ≤ dist o (σ u) + (3 / 2) * cX := by
    have h1 := (abs_sub_le_iff.mp (hσ (Nat.zero_le u) hu)).2
    have h2 := (abs_sub_le_iff.mp (hσ hu le_rfl)).2
    have h3 := (abs_sub_le_iff.mp (hσ (Nat.zero_le NX) le_rfl)).1
    rw [hσ0, Nat.cast_zero, sub_zero] at h1 h3
    rw [hσN] at h2 h3
    have hd_ab : dist a (σ u) + dist (σ u) b ≤ dist a b + 3 * cX := by linarith
    linarith [gromovProduct_eq o a b, dist_triangle o (σ u) a, dist_triangle o (σ u) b,
      dist_comm (σ u) a, dist_comm o a, dist_comm o b]
  have hinv_mul : L⁻¹ * dist o (σ u) ≤ dist (f o) (γab t) + H + C := by
    have hmul := mul_le_mul_of_nonneg_left hd_o_u (inv_nonneg.mpr hLpos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul] at hmul
  have hinv_gp : L⁻¹ * gromovProduct o a b ≤ L⁻¹ * (dist o (σ u) + (3 / 2) * cX) :=
    mul_le_mul_of_nonneg_left hgp_X (inv_nonneg.mpr hLpos.le)
  rw [mul_add] at hinv_gp
  dsimp only [B] at *
  linarith

/-- Basepoint-shifted Gromov product lower bound under a quasi-isometric embedding between roughly
geodesic Gromov hyperbolic spaces. -/
theorem IsQuasiIsometricEmbedding.exists_gromovProduct_linear_lower_bound_at
    {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) :
    ∃ (A B : ℝ), 0 < A ∧ 0 ≤ B ∧
      ∀ a b : X, A * gromovProduct oX a b - B ≤ gromovProduct oY (f a) (f b) := by
  obtain ⟨A, B, hA, hB, hbd⟩ := hf.exists_gromovProduct_linear_lower_bound
  refine ⟨A, B + dist (f oX) oY, hA, by positivity, fun a b ↦ ?_⟩
  have hshift := gromovProduct_add_basepoint_le (f oX) oY (f a) (f b)
  linarith [hbd oX a b]

end GromovQI

/-! ### 2. Gromov Boundary and Compactification Pair Functoriality -/

section BoundaryAndCompactificationMaps

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [IsGromovHyperbolic X] [IsGromovHyperbolic Y] [IsRoughlyGeodesic X] [IsRoughlyGeodesic Y]

/-- A quasi-isometric embedding between roughly geodesic Gromov hyperbolic spaces preserves
Gromov-convergent sequences. -/
theorem IsQuasiIsometricEmbedding.isGromovSeq_comp {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) {u : ℕ → X}
    (hu : IsGromovSeq oX u) : IsGromovSeq oY (f ∘ u) := by
  obtain ⟨A, B, hA, _, hbd⟩ := hf.exists_gromovProduct_linear_lower_bound_at oX oY
  intro M
  obtain ⟨N, hN⟩ := hu ((M + B) / A)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hN m hm n hn) hA.le
  rw [mul_div_cancel₀ _ hA.ne'] at h1
  exact (show M ≤ A * gromovProduct oX (u m) (u n) - B by linarith).trans (hbd (u m) (u n))

/-- A quasi-isometric embedding between roughly geodesic Gromov hyperbolic spaces preserves
Gromov-equivalence of sequences. -/
theorem IsQuasiIsometricEmbedding.gromovSeqEquiv_comp {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) {u v : ℕ → X}
    (huv : GromovSeqEquiv oX u v) : GromovSeqEquiv oY (f ∘ u) (f ∘ v) := by
  obtain ⟨A, B, hA, _, hbd⟩ := hf.exists_gromovProduct_linear_lower_bound_at oX oY
  intro M
  obtain ⟨N, hN⟩ := huv ((M + B) / A)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hN m hm n hn) hA.le
  rw [mul_div_cancel₀ _ hA.ne'] at h1
  exact (show M ≤ A * gromovProduct oX (u m) (v n) - B by linarith).trans (hbd (u m) (v n))

/-- Induced map on sequential Gromov boundaries `∂f : GromovBoundary oX → GromovBoundary oY`
for a quasi-isometric embedding `f : X → Y` between roughly geodesic Gromov hyperbolic spaces. -/
noncomputable def gromovBoundaryMap {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) :
    GromovBoundary oX → GromovBoundary oY :=
  Quotient.lift
    (fun u ↦ GromovBoundary.mk (f ∘ u.val) (hf.isGromovSeq_comp oX oY u.property))
    (fun _ _ h ↦ (GromovBoundary.mk_eq_mk_iff _ _).mpr (hf.gromovSeqEquiv_comp oX oY h))

@[simp, grind =]
theorem gromovBoundaryMap_mk {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometricEmbedding L C f)
    (oX : X) (oY : Y) {u : ℕ → X} (hu : IsGromovSeq oX u) :
    gromovBoundaryMap hf oX oY (GromovBoundary.mk u hu) =
      GromovBoundary.mk (f ∘ u) (hf.isGromovSeq_comp oX oY hu) := rfl

private lemma seqPairLiminf_linear_lower_bound {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) (u v : ℕ → X) :
    ∃ (A B : ℝ), 0 < A ∧ 0 ≤ B ∧ ∀ M : ℝ,
      ENNReal.ofReal M ≤ seqPairLiminf oX u v →
        ENNReal.ofReal (A * M - B) ≤ seqPairLiminf oY (f ∘ u) (f ∘ v) := by
  obtain ⟨A, B, hA, hB, hbd⟩ := hf.exists_gromovProduct_linear_lower_bound_at oX oY
  refine ⟨A, B + 1, hA, by positivity, fun M hM ↦ ?_⟩
  by_cases hM0 : A * M - (B + 1) ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hM0]; exact zero_le
  · push Not at hM0
    have hM_pos : 0 < M := by nlinarith
    have hlt : ENNReal.ofReal (M - 1 / A) < seqPairLiminf oX u v := by
      refine lt_of_lt_of_le ?_ hM
      rw [ENNReal.ofReal_lt_ofReal_iff hM_pos]
      have : 0 < 1 / A := one_div_pos.mpr hA
      linarith
    obtain ⟨N, hN⟩ := exists_nat_of_lt_seqPairLiminf hlt
    refine le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦ ?_⟩
    have hm1 : M - 1 / A ≤ gromovProduct oX (u m) (v n) := by
      by_contra hlt'
      have hlt'' := lt_of_not_ge hlt'
      have := hN m hm n hn
      exact this.not_ge (ENNReal.ofReal_le_ofReal hlt''.le)
    have hmul : A * (M - 1 / A) ≤ A * gromovProduct oX (u m) (v n) :=
      mul_le_mul_of_nonneg_left hm1 hA.le
    rw [mul_sub, mul_one_div_cancel hA.ne'] at hmul
    exact ENNReal.ofReal_le_ofReal (by
      have hsub := hbd (u m) (v n)
      change A * gromovProduct oX (u m) (v n) - B ≤ gromovProduct oY ((f ∘ u) m) ((f ∘ v) n)
        at hsub
      linarith)

private lemma boundaryGromovProduct_linear_lower_bound {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) :
    ∃ (A B : ℝ), 0 < A ∧ 0 ≤ B ∧ ∀ (ξ η : GromovBoundary oX) (M : ℝ),
      ENNReal.ofReal M ≤ boundaryGromovProduct oX ξ η →
        ENNReal.ofReal (A * M - B) ≤
          boundaryGromovProduct oY (gromovBoundaryMap hf oX oY ξ)
            (gromovBoundaryMap hf oX oY η) := by
  obtain ⟨δX, hδX⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨A, B, hA, hB, hbd⟩ := hf.exists_gromovProduct_linear_lower_bound_at oX oY
  let B' : ℝ := A * (2 * δX + 1) + B
  have hB' : 0 ≤ B' := add_nonneg (mul_nonneg hA.le (by linarith [hδX.nonneg])) hB
  refine ⟨A, B', hA, hB', fun ξ η M hM ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
  obtain ⟨v, hv, rfl⟩ := η.exists_rep
  have hlow := boundaryGromovProduct_le_seqPairLiminf_add hδX hu hv
  have hle : ENNReal.ofReal (M - (2 * δX)) ≤ seqPairLiminf oX u v := by
    by_cases h0 : M - 2 * δX ≤ 0
    · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
    · push Not at h0
      refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (2 * δX))
        ENNReal.ofReal_ne_top).mp ?_
      rw [← ENNReal.ofReal_add h0.le (by linarith [hδX.nonneg]), sub_add_cancel]
      exact hM.trans hlow
  by_cases h0 : A * M - B' ≤ 0
  · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
  · push Not at h0
    have hM2 : 0 < M - 2 * δX := by
      have : A * (2 * δX + 1) ≤ B' := by simp [B', hB]
      nlinarith
    have hlt2 : ENNReal.ofReal (M - 2 * δX - 1) < seqPairLiminf oX u v := by
      refine lt_of_lt_of_le ?_ hle
      rw [ENNReal.ofReal_lt_ofReal_iff hM2]
      linarith
    obtain ⟨N, hN⟩ := exists_nat_of_lt_seqPairLiminf hlt2
    refine le_trans ?_ (seqPairLiminf_le_boundaryGromovProduct
      (hf.isGromovSeq_comp oX oY hu) (hf.isGromovSeq_comp oX oY hv))
    refine le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn : M - 2 * δX - 1 ≤ gromovProduct oX (u m) (v n) := by
      by_contra hlt'
      exact (hN m hm n hn).not_ge (ENNReal.ofReal_le_ofReal (lt_of_not_ge hlt').le)
    have hmul := mul_le_mul_of_nonneg_left hmn hA.le
    exact ENNReal.ofReal_le_ofReal (by
      have hsub := hbd (u m) (v n)
      change A * gromovProduct oX (u m) (v n) - B ≤ gromovProduct oY ((f ∘ u) m) ((f ∘ v) n)
        at hsub
      simp only [B'] at *
      linarith)

/-- Continuity of `Metric.gromovBoundaryMap` for any quasi-isometric embedding between roughly
geodesic Gromov hyperbolic spaces. -/
theorem continuous_gromovBoundaryMap {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) :
    Continuous (gromovBoundaryMap hf oX oY) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  rw [ContinuousAt, tendsto_gromovBoundary_iff, ENNReal.tendsto_nhds_top_iff_nnreal]
  intro r
  obtain ⟨A, B, hA, hB, hbd⟩ := boundaryGromovProduct_linear_lower_bound hf oX oY
  let M : ℝ := ((r : ℝ) + B + 1) / A
  have hM0 : 0 ≤ M := by positivity
  let Mnn : NNReal := ⟨M, hM0⟩
  have htend : Tendsto (fun η ↦ boundaryGromovProduct oX η ξ) (𝓝 ξ) (𝓝 ⊤) :=
    tendsto_gromovBoundary_iff.mp tendsto_id
  have hev := (ENNReal.tendsto_nhds_top_iff_nnreal.mp htend) Mnn
  filter_upwards [hev] with η hη
  have hη' : ENNReal.ofReal M ≤ boundaryGromovProduct oX η ξ := by
    change ENNReal.ofReal (Mnn : ℝ) ≤ _; rw [ENNReal.ofReal_coe_nnreal]; exact hη.le
  have hbound := hbd η ξ M hη'
  have hAM : (r : ℝ) < A * M - B := by
    simp only [M]; rw [mul_div_cancel₀ _ hA.ne']; linarith
  refine lt_of_lt_of_le ?_ hbound
  rw [← ENNReal.ofReal_coe_nnreal (p := r)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [NNReal.coe_nonneg r])).mpr hAM

/-- A quasi-isometric embedding `g : Y → X` that is at bounded distance from `id` relative to `f`
induces the inverse map on Gromov boundaries. -/
theorem gromovBoundaryMap_comp_eq_id {L₁ C₁ L₂ C₂ : ℝ} {f : X → Y} {g : Y → X}
    (hf : IsQuasiIsometricEmbedding L₁ C₁ f) (hg : IsQuasiIsometricEmbedding L₂ C₂ g)
    (oX : X) (oY : Y) {K : ℝ} (hfg : ∀ x : X, dist (g (f x)) x ≤ K) :
    gromovBoundaryMap hg oY oX ∘ gromovBoundaryMap hf oX oY = id := by
  ext ξ
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
  simp only [Function.comp_apply, id_eq, gromovBoundaryMap_mk, GromovBoundary.mk_eq_mk_iff]
  intro M
  obtain ⟨N, hN⟩ := hu (M + K)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h1 := gromovProduct_sub_le_dist oX (u m) (g (f (u m))) (u n)
  have h2 := hfg (u m)
  rw [dist_comm (u m) (g (f (u m)))] at h1
  change M ≤ gromovProduct oX (g (f (u m))) (u n)
  linarith [hN m hm n hn]

/-- A quasi-isometry `f : X → Y` between roughly geodesic Gromov hyperbolic spaces induces a
canonical homeomorphism
`Metric.gromovBoundaryHomeomorph : GromovBoundary oX ≃ₜ GromovBoundary oY`. -/
noncomputable def gromovBoundaryHomeomorph {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) (oX : X) (oY : Y) :
    GromovBoundary oX ≃ₜ GromovBoundary oY :=
  let hinv := hf.exists_quasiInverse
  have hg_spec := Classical.choose_spec hinv
  { toFun := gromovBoundaryMap hf.isQuasiIsometricEmbedding oX oY
    invFun := gromovBoundaryMap hg_spec.1.isQuasiIsometricEmbedding oY oX
    left_inv := fun ξ ↦ congrFun (gromovBoundaryMap_comp_eq_id hf.isQuasiIsometricEmbedding
      hg_spec.1.isQuasiIsometricEmbedding oX oY hg_spec.2.2) ξ
    right_inv := fun η ↦ congrFun (gromovBoundaryMap_comp_eq_id hg_spec.1.isQuasiIsometricEmbedding
      hf.isQuasiIsometricEmbedding oY oX hg_spec.2.1) η
    continuous_toFun := continuous_gromovBoundaryMap hf.isQuasiIsometricEmbedding oX oY
    continuous_invFun := continuous_gromovBoundaryMap hg_spec.1.isQuasiIsometricEmbedding oY oX }

@[simp, grind =]
theorem gromovBoundaryHomeomorph_apply {L C : ℝ} {f : X → Y} (hf : IsQuasiIsometry L C f)
    (oX : X) (oY : Y) (ξ : GromovBoundary oX) :
    gromovBoundaryHomeomorph hf oX oY ξ =
      gromovBoundaryMap hf.isQuasiIsometricEmbedding oX oY ξ := by
  change gromovBoundaryMap hf.isQuasiIsometricEmbedding oX oY ξ = _; rfl

/-- A quasi-isometry between roughly geodesic Gromov hyperbolic spaces preserves the covering
dimension of the Gromov boundary. -/
theorem gromovBoundaryHomeomorph_coveringDim {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometry L C f) (oX : X) (oY : Y) :
    coveringDim (GromovBoundary oX) = coveringDim (GromovBoundary oY) :=
  (gromovBoundaryHomeomorph hf oX oY).coveringDim_congr

private lemma extGromovProduct_inl_inr_linear_lower_bound {L C : ℝ} {f : X → Y}
    (hf : IsQuasiIsometricEmbedding L C f) (oX : X) (oY : Y) :
    ∃ (A B : ℝ), 0 < A ∧ 0 ≤ B ∧ ∀ (z : GromovCompactification oX) (ξ : GromovBoundary oX) (M : ℝ),
      ENNReal.ofReal M ≤ extGromovProduct oX z (.inr oX ξ) →
        ENNReal.ofReal (A * M - B) ≤
          extGromovProduct oY
            (Sum.elim (GromovCompactification.inl oY ∘ f)
              (GromovCompactification.inr oY ∘ gromovBoundaryMap hf oX oY)
              (GromovCompactification.equivSum oX z))
            (.inr oY (gromovBoundaryMap hf oX oY ξ)) := by
  obtain ⟨δX, hδX⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨A, B, hA, hB, hbd⟩ := hf.exists_gromovProduct_linear_lower_bound_at oX oY
  let B' : ℝ := A * (2 * δX + 1) + B
  have hB' : 0 ≤ B' := add_nonneg (mul_nonneg hA.le (by linarith [hδX.nonneg])) hB
  refine ⟨A, B', hA, hB', fun z ξ M hM ↦ ?_⟩
  by_cases h0 : A * M - B' ≤ 0
  · rw [ENNReal.ofReal_of_nonpos h0]; exact zero_le
  · push Not at h0
    have hM2 : 0 < M - 2 * δX := by
      have : A * (2 * δX + 1) ≤ B' := by simp [B', hB]
      nlinarith
    have hM1 : 0 < M - δX := by linarith [hδX.nonneg]
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
      have hlow := extGromovProduct_inl_inr_le_seqPairLiminf_add hδX x hu
      have hle : ENNReal.ofReal (M - δX) ≤ seqPairLiminf oX (fun _ ↦ x) u := by
        refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal δX)
          ENNReal.ofReal_ne_top).mp ?_
        rw [← ENNReal.ofReal_add hM1.le hδX.nonneg, sub_add_cancel]
        exact hM.trans hlow
      have hlt : ENNReal.ofReal (M - δX - 1) < seqPairLiminf oX (fun _ ↦ x) u := by
        refine lt_of_lt_of_le ?_ hle
        rw [ENNReal.ofReal_lt_ofReal_iff hM1]
        linarith
      obtain ⟨N, hN⟩ := exists_nat_of_lt_seqPairLiminf hlt
      change ENNReal.ofReal (A * M - B') ≤
        extGromovProduct oY (.inl oY (f x)) (.inr oY (GromovBoundary.mk (f ∘ u) _))
      refine le_trans ?_ (seqPairLiminf_le_extGromovProduct
        (GromovCompactification.isRep_inl_iff (f x) _ |>.mpr rfl)
        ⟨hf.isGromovSeq_comp oX oY hu, rfl⟩)
      refine le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn : M - δX - 1 ≤ gromovProduct oX x (u n) := by
        by_contra hlt'
        exact (hN m hm n hn).not_ge (ENNReal.ofReal_le_ofReal (lt_of_not_ge hlt').le)
      exact ENNReal.ofReal_le_ofReal (by
        have hsub := hbd x (u n)
        change A * gromovProduct oX x (u n) - B ≤ gromovProduct oY (f x) ((f ∘ u) n) at hsub
        have hmul := mul_le_mul_of_nonneg_left hmn hA.le
        have hδn : 0 ≤ A * δX := mul_nonneg hA.le hδX.nonneg
        simp only [B'] at *
        linarith)
    · obtain ⟨u, hu, rfl⟩ := η.exists_rep
      obtain ⟨v, hv, rfl⟩ := ξ.exists_rep
      simp only [extGromovProduct_inr_inr] at hM
      have hlow := boundaryGromovProduct_le_seqPairLiminf_add hδX hu hv
      have hle : ENNReal.ofReal (M - 2 * δX) ≤ seqPairLiminf oX u v := by
        refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (2 * δX))
          ENNReal.ofReal_ne_top).mp ?_
        rw [← ENNReal.ofReal_add hM2.le (by linarith [hδX.nonneg]), sub_add_cancel]
        exact hM.trans hlow
      have hlt : ENNReal.ofReal (M - 2 * δX - 1) < seqPairLiminf oX u v := by
        refine lt_of_lt_of_le ?_ hle
        rw [ENNReal.ofReal_lt_ofReal_iff hM2]
        linarith
      obtain ⟨N, hN⟩ := exists_nat_of_lt_seqPairLiminf hlt
      change ENNReal.ofReal (A * M - B') ≤
        extGromovProduct oY (.inr oY (GromovBoundary.mk (f ∘ u) _))
          (.inr oY (GromovBoundary.mk (f ∘ v) _))
      rw [extGromovProduct_inr_inr]
      refine le_trans ?_ (seqPairLiminf_le_boundaryGromovProduct
        (hf.isGromovSeq_comp oX oY hu) (hf.isGromovSeq_comp oX oY hv))
      refine le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn : M - 2 * δX - 1 ≤ gromovProduct oX (u m) (v n) := by
        by_contra hlt'
        exact (hN m hm n hn).not_ge (ENNReal.ofReal_le_ofReal (lt_of_not_ge hlt').le)
      exact ENNReal.ofReal_le_ofReal (by
        have hsub := hbd (u m) (v n)
        change A * gromovProduct oX (u m) (v n) - B ≤ gromovProduct oY ((f ∘ u) m) ((f ∘ v) n)
          at hsub
        have hmul := mul_le_mul_of_nonneg_left hmn hA.le
        simp only [B'] at *
        linarith)

/-- Continuous pair map `GromovCompactification oX → GromovCompactification oY` extending a
continuous quasi-isometric embedding `F : C(X, Y)` and `gromovBoundaryMap`. -/
noncomputable def gromovCompactificationMap {L C : ℝ} (F : C(X, Y))
    (hF : IsQuasiIsometricEmbedding L C F) (oX : X) (oY : Y) :
    C(GromovCompactification oX, GromovCompactification oY) where
  toFun z :=
    Sum.elim (GromovCompactification.inl oY ∘ F)
      (GromovCompactification.inr oY ∘ gromovBoundaryMap hF oX oY)
      (GromovCompactification.equivSum oX z)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · have hc : Continuous (fun w : X ↦ GromovCompactification.inl oY (F w)) :=
        (isOpenEmbedding_inl oY).continuous.comp F.continuous
      change Tendsto _ (𝓝 (GromovCompactification.inl oX x))
        (𝓝 (GromovCompactification.inl oY (F x)))
      rw [_root_.tendsto_nhds]
      intro U hUo hUfx
      have hpre : IsOpen (F ⁻¹' (GromovCompactification.inl oY ⁻¹' U)) :=
        hUo.preimage hc
      refine mem_of_superset ((isOpenEmbedding_inl oX).isOpenMap _ hpre |>.mem_nhds
        ⟨x, hUfx, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    · change Tendsto _ (𝓝 (GromovCompactification.inr oX ξ))
        (𝓝 (GromovCompactification.inr oY (gromovBoundaryMap hF oX oY ξ)))
      rw [tendsto_inr_iff, ENNReal.tendsto_nhds_top_iff_nnreal]
      intro r
      obtain ⟨A, B, hA, hB, hbd⟩ := extGromovProduct_inl_inr_linear_lower_bound hF oX oY
      let M : ℝ := ((r : ℝ) + B + 1) / A
      have hM0 : 0 ≤ M := by positivity
      let Mnn : NNReal := ⟨M, hM0⟩
      have hev : ∀ᶠ w in 𝓝 (.inr oX ξ),
          (Mnn : ℝ≥0∞) < extGromovProduct oX w (.inr oX ξ) :=
        (ENNReal.tendsto_nhds_top_iff_nnreal.mp (tendsto_inr_iff.mp tendsto_id)) Mnn
      filter_upwards [hev] with w hw
      have hw' : ENNReal.ofReal M ≤ extGromovProduct oX w (.inr oX ξ) := by
        change ENNReal.ofReal (Mnn : ℝ) ≤ _; rw [ENNReal.ofReal_coe_nnreal]; exact hw.le
      have hAM : (r : ℝ) < A * M - B := by
        simp only [M]; rw [mul_div_cancel₀ _ hA.ne']; linarith
      refine lt_of_lt_of_le ?_ (hbd w ξ M hw')
      rw [← ENNReal.ofReal_coe_nnreal (p := r)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [NNReal.coe_nonneg r])).mpr hAM

@[simp, grind =]
theorem gromovCompactificationMap_inl {L C : ℝ} (F : C(X, Y))
    (hF : IsQuasiIsometricEmbedding L C F) (oX : X) (oY : Y) (x : X) :
    gromovCompactificationMap F hF oX oY (.inl oX x) = .inl oY (F x) := rfl

@[simp, grind =]
theorem gromovCompactificationMap_inr {L C : ℝ} (F : C(X, Y))
    (hF : IsQuasiIsometricEmbedding L C F) (oX : X) (oY : Y) (ξ : GromovBoundary oX) :
    gromovCompactificationMap F hF oX oY (.inr oX ξ) =
      .inr oY (gromovBoundaryMap hF oX oY ξ) := rfl

end BoundaryAndCompactificationMaps

/-! ### 3. Proper-Space Boundary Escape and Bestvina–Mess Boundary Cohomology -/

section ProperEscapeAndBestvinaMess

/-- In a proper Gromov hyperbolic space with rough radial geodesics from $o_Y$, any open
neighborhood $U \subseteq \overline{Y}$ of the boundary $\partial_\infty Y$ contains the image of
the complement of some open ball `Metric.ball oY ξ` ($\xi > 0$). -/
theorem exists_ball_compl_subset_of_isOpen_gromovCompactification {Y : Type u} [PseudoMetricSpace Y]
    [ProperSpace Y] [IsGromovHyperbolic Y] (oY : Y) [IsRoughlyGeodesicFrom oY]
    {U : Set (GromovCompactification oY)} (hUo : IsOpen U)
    (hU : Set.range (GromovCompactification.inr oY) ⊆ U) :
    ∃ ξ : ℝ, 0 < ξ ∧ GromovCompactification.inl oY '' (Metric.ball oY ξ)ᶜ ⊆ U := by
  by_contra! hnot
  have hex : ∀ n : ℕ, ∃ y : Y,
      (n : ℝ) + 1 ≤ dist oY y ∧ GromovCompactification.inl oY y ∉ U := fun n ↦ by
    have hsub := hnot ((n : ℝ) + 1) (by positivity)
    rw [Set.not_subset] at hsub
    obtain ⟨_, ⟨y, hy, rfl⟩, hyU⟩ := hsub
    simp only [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm y oY] at hy
    exact ⟨y, hy, hyU⟩
  let y : ℕ → Y := fun n ↦ Classical.choose (hex n)
  have hy_dist : ∀ n : ℕ, (n : ℝ) + 1 ≤ dist oY (y n) := fun n ↦ (Classical.choose_spec (hex n)).1
  have hy_notU : ∀ n : ℕ, GromovCompactification.inl oY (y n) ∉ U :=
    fun n ↦ (Classical.choose_spec (hex n)).2
  obtain ⟨z, _, φ, hφ, hlim⟩ :=
    (instSeqCompactSpaceGromovCompactification oY).isSeqCompact_univ
      (x := fun n ↦ GromovCompactification.inl oY (y n)) (fun _ ↦ Set.mem_univ _)
  rcases z.eq_inl_or_eq_inr with ⟨w, rfl⟩ | ⟨η, rfl⟩
  · have hlim' : Tendsto (GromovCompactification.inl oY ∘ fun n ↦ y (φ n)) atTop
        (𝓝 (GromovCompactification.inl oY w)) := hlim
    have hlimX : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 w) :=
      (isOpenEmbedding_inl oY).isInducing.tendsto_nhds_iff.mpr hlim'
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlimX 1 zero_lt_one)
    obtain ⟨K, hK⟩ := exists_nat_gt (dist oY w + 1)
    let m := max N K
    have hm1 := hN m (le_max_left N K)
    have hm2 := hy_dist (φ m)
    have hm3 : (m : ℝ) ≤ (φ m : ℝ) := Nat.cast_le.mpr (hφ.id_le m)
    have hm4 : (K : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right N K)
    linarith [dist_triangle oY w (y (φ m)), dist_comm (y (φ m)) w]
  · have hev := hlim (hUo.mem_nhds (hU ⟨η, rfl⟩))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact hy_notU (φ N) (hN N le_rfl)

/-- Compactness of `Metric.GromovCompactification oY` when `Y` is proper and roughly radially
geodesic from `oY`. -/
theorem compactSpace_gromovCompactification {Y : Type u} [PseudoMetricSpace Y]
    [ProperSpace Y] [IsGromovHyperbolic Y] (oY : Y) [IsRoughlyGeodesicFrom oY] :
    CompactSpace (GromovCompactification oY) := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
  have hinr_comp : IsCompact (Set.range (GromovCompactification.inr oY)) := by
    rw [← Set.image_univ]
    exact isCompact_univ.image (isClosedEmbedding_inr oY).continuous
  obtain ⟨t₁, ht₁⟩ := hinr_comp.elim_finite_subcover U hUo
    fun z _ ↦ hUcov (Set.mem_univ z)
  let W : Set (GromovCompactification oY) := ⋃ i ∈ t₁, U i
  have hWo : IsOpen W := isOpen_biUnion fun i _ ↦ hUo i
  obtain ⟨ξ, _, hξ⟩ := exists_ball_compl_subset_of_isOpen_gromovCompactification oY hWo ht₁
  have hball_comp : IsCompact (GromovCompactification.inl oY '' Metric.closedBall oY ξ) :=
    (isCompact_closedBall oY ξ).image (isOpenEmbedding_inl oY).continuous
  obtain ⟨t₂, ht₂⟩ := hball_comp.elim_finite_subcover U hUo
    fun z _ ↦ hUcov (Set.mem_univ z)
  refine ⟨t₁ ∪ t₂, fun z _ ↦ ?_⟩
  rcases z.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨η, rfl⟩
  · by_cases hy : y ∈ Metric.closedBall oY ξ
    · obtain ⟨i, hi, hyU⟩ := Set.mem_iUnion₂.mp (ht₂ ⟨y, hy, rfl⟩)
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_right t₁ hi, hyU⟩
    · simp only [Metric.mem_closedBall, not_le] at hy
      have hyW : GromovCompactification.inl oY y ∈ W :=
        hξ ⟨y, by simpa [Metric.mem_ball, not_lt] using hy.le, rfl⟩
      obtain ⟨i, hi, hyU⟩ := Set.mem_iUnion₂.mp hyW
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left t₂ hi, hyU⟩
  · obtain ⟨i, hi, hηU⟩ := Set.mem_iUnion₂.mp (ht₁ ⟨η, rfl⟩)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left t₂ hi, hηU⟩

/-- `CompactSpace` instance for `Metric.GromovCompactification` on proper roughly radially geodesic
Gromov hyperbolic spaces. -/
instance instCompactSpaceGromovCompactification {Y : Type u} [PseudoMetricSpace Y]
    [ProperSpace Y] [IsGromovHyperbolic Y] (oY : Y) [IsRoughlyGeodesicFrom oY] :
    CompactSpace (GromovCompactification oY) :=
  compactSpace_gromovCompactification oY

/-- **Bestvina–Mess Boundary Cohomology Predicate** (`[BM91, Thm. 1.2 & Cor. 1.4]`):
for a Gromov hyperbolic space $X$ with basepoint $o \in X$ and cohomological dimension $m \ge 1$,
$\dim(\partial_\infty X) = m - 1$,
$\widetilde{H}^{m-1}_{\mathrm{AS}}(\partial_\infty X; \mathbb{Z}) \neq 0$,
and $\widetilde{H}^k_{\mathrm{AS}}(\partial_\infty X; \mathbb{Z}) = 0$ for all $k > m - 1$. -/
def HasBestvinaMessBoundaryCohomology (X : Type u) [PseudoMetricSpace X] [IsGromovHyperbolic X]
    (o : X) (m : ℕ) : Prop :=
  1 ≤ m ∧ coveringDim (GromovBoundary o) = ((m - 1 : ℕ) : WithBot ℕ∞) ∧
    Nontrivial (ReducedASCohomology (GromovBoundary o) (m - 1)) ∧
    ∀ k : ℕ, m - 1 < k → Subsingleton (ReducedASCohomology (GromovBoundary o) k)

/-- Equational unfolding of `Metric.HasBestvinaMessBoundaryCohomology`. -/
theorem hasBestvinaMessBoundaryCohomology_def (X : Type u) [PseudoMetricSpace X]
    [IsGromovHyperbolic X] (o : X) (m : ℕ) :
    HasBestvinaMessBoundaryCohomology X o m =
      (1 ≤ m ∧ coveringDim (GromovBoundary o) = ((m - 1 : ℕ) : WithBot ℕ∞) ∧
        Nontrivial (ReducedASCohomology (GromovBoundary o) (m - 1)) ∧
        ∀ k : ℕ, m - 1 < k → Subsingleton (ReducedASCohomology (GromovBoundary o) k)) := rfl

/-- Logical characterization of `Metric.HasBestvinaMessBoundaryCohomology`. -/
@[simp, grind =]
theorem hasBestvinaMessBoundaryCohomology_iff {X : Type u} [PseudoMetricSpace X]
    [IsGromovHyperbolic X] {o : X} {m : ℕ} :
    HasBestvinaMessBoundaryCohomology X o m ↔
      1 ≤ m ∧ coveringDim (GromovBoundary o) = ((m - 1 : ℕ) : WithBot ℕ∞) ∧
        Nontrivial (ReducedASCohomology (GromovBoundary o) (m - 1)) ∧
        ∀ k : ℕ, m - 1 < k → Subsingleton (ReducedASCohomology (GromovBoundary o) k) := Iff.rfl

/-- **Bestvina–Mess Compactification Acyclicity Predicate** (`[BM91, Thm. 1.2]`):
for a Gromov hyperbolic space $Y$ with basepoint $o \in Y$ and dimension $m \ge 1$, the Gromov
compactification $\overline{Y}$ has vanishing $(m-1)$-st reduced Alexander–Spanier cohomology,
$\widetilde{H}^{m-1}_{\mathrm{AS}}(\overline{Y}; \mathbb{Z}) = 0$. -/
def HasBestvinaMessCompactification (Y : Type u) [PseudoMetricSpace Y] [IsGromovHyperbolic Y]
    (o : Y) (m : ℕ) : Prop :=
  1 ≤ m ∧ Subsingleton (ReducedASCohomology (GromovCompactification o) (m - 1))

/-- Equational unfolding of `Metric.HasBestvinaMessCompactification`. -/
theorem hasBestvinaMessCompactification_def (Y : Type u) [PseudoMetricSpace Y]
    [IsGromovHyperbolic Y] (o : Y) (m : ℕ) :
    HasBestvinaMessCompactification Y o m =
      (1 ≤ m ∧ Subsingleton (ReducedASCohomology (GromovCompactification o) (m - 1))) := rfl

/-- Logical characterization of `Metric.HasBestvinaMessCompactification`. -/
@[simp, grind =]
theorem hasBestvinaMessCompactification_iff {Y : Type u} [PseudoMetricSpace Y]
    [IsGromovHyperbolic Y] {o : Y} {m : ℕ} :
    HasBestvinaMessCompactification Y o m ↔
      1 ≤ m ∧ Subsingleton (ReducedASCohomology (GromovCompactification o) (m - 1)) := Iff.rfl

/-- Canonical homeomorphism `GromovBoundary (0 : ℤ) ≃ₜ Bool` sending $+\infty \mapsto \mathrm{true}$
and $-\infty \mapsto \mathrm{false}$. -/
noncomputable def gromovBoundaryIntHomeomorphBool : GromovBoundary (0 : ℤ) ≃ₜ Bool :=
  (floydBoundaryHomeomorph isGromovHyperbolicWith_zero_int (0 : ℤ)
    (a := 1) zero_lt_one (by simpa only [mul_zero] using (Real.log_pos one_lt_two).le)).symm.trans
    (floydBoundaryIntHomeomorphBool zero_lt_one)

/-- Covering dimension of `GromovBoundary (0 : ℤ)` equals $0$. -/
theorem coveringDim_gromovBoundary_int : coveringDim (GromovBoundary (0 : ℤ)) = 0 := by
  rw [gromovBoundaryIntHomeomorphBool.coveringDim_congr]
  exact coveringDim_eq_zero_of_discreteTopology Bool

/-- Reduced $0$-th Alexander–Spanier cohomology of `GromovBoundary (0 : ℤ)` is nontrivial. -/
theorem nontrivial_reducedASCohomology_gromovBoundary_int :
    Nontrivial (ReducedASCohomology (GromovBoundary (0 : ℤ)) 0) := by
  have : Nontrivial (ReducedASCohomology Bool 0) := nontrivial_reducedASCohomology_bool_zero
  exact (gromovBoundaryIntHomeomorphBool.reducedASCohomologyEquiv 0).injective.nontrivial

/-- Unconditional witness under standard Lean axioms: $\mathbb{Z}$ satisfies Bestvina–Mess
boundary cohomology at
$m = 1$ ($\dim \partial_\infty \mathbb{Z} = 0$,
$\widetilde{H}^0_{\mathrm{AS}}(\partial_\infty \mathbb{Z}) \neq 0$,
and $\widetilde{H}^k_{\mathrm{AS}}(\partial_\infty \mathbb{Z}) = 0$ for $k > 0$). -/
theorem hasBestvinaMessBoundaryCohomology_int :
    HasBestvinaMessBoundaryCohomology ℤ (0 : ℤ) 1 := by
  refine ⟨le_rfl, ?_, nontrivial_reducedASCohomology_gromovBoundary_int, fun k hk ↦ ?_⟩
  · simpa using coveringDim_gromovBoundary_int
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hdis : DiscreteTopology (GromovBoundary (0 : ℤ)) :=
      gromovBoundaryIntHomeomorphBool.symm.discreteTopology
    exact subsingleton_reducedASCohomology_succ_of_discreteTopology k'

/-- Negative witness: $\mathbb{Z}$ does not satisfy Bestvina–Mess boundary cohomology at
$m = 2$ (since $\dim \partial_\infty \mathbb{Z} = 0 \neq 1$). -/
theorem not_hasBestvinaMessBoundaryCohomology_int_two :
    ¬ HasBestvinaMessBoundaryCohomology ℤ (0 : ℤ) 2 := by
  intro h
  have hdim := h.2.1
  rw [coveringDim_gromovBoundary_int] at hdim
  simp at hdim

private lemma real_gromovProduct_eq_min' {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gromovProduct (0 : ℝ) x y = min x y := by
  simp only [gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hx, abs_of_nonneg hy]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring

private lemma real_gromovProduct_eq_zero_of_opp {x y : ℝ} (hx : x ≤ 0) (hy : 0 ≤ y) :
    gromovProduct (0 : ℝ) x y = 0 := by
  simp only [gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos hx, abs_of_nonneg hy,
    abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
  ring

private lemma real_gromovProduct_neg_neg {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    gromovProduct (0 : ℝ) x y = min (-x) (-y) := by
  simp only [gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonpos hx, abs_of_nonpos hy]
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_right (neg_le_neg h)]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_left (neg_le_neg h)]; ring

private lemma realPosInf_ne_realNegInf :
    GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) isGromovSeq_nat_real ≠
      GromovBoundary.mk (fun n : ℕ ↦ -(n : ℝ)) isGromovSeq_neg_nat_real := fun h ↦
  not_gromovSeqEquiv_nat_neg_nat_real ((GromovBoundary.mk_eq_mk_iff _ _).mp h)

private lemma gromovBoundary_real_eq_pos_or_neg (ξ : GromovBoundary (0 : ℝ)) :
    ξ = GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) isGromovSeq_nat_real ∨
      ξ = GromovBoundary.mk (fun n : ℕ ↦ -(n : ℝ)) isGromovSeq_neg_nat_real := by
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
  obtain ⟨N, hN⟩ := hu 1
  rcases lt_trichotomy (u N) 0 with hneg | hzero | hpos
  · right
    have hall : ∀ n ≥ N, u n ≤ 0 := fun n hn ↦ by
      by_contra hlt; push Not at hlt
      have h1 := hN N le_rfl n hn
      rw [real_gromovProduct_eq_zero_of_opp hneg.le hlt.le] at h1; linarith
    refine (GromovBoundary.mk_eq_mk_iff hu isGromovSeq_neg_nat_real).mpr fun M ↦ ?_
    obtain ⟨K, hK⟩ := hu (max M 0)
    obtain ⟨K', hK'⟩ := exists_nat_ge (max M 0)
    refine ⟨max N (max K K'), fun m hm n hn ↦ ?_⟩
    have hmN : N ≤ m := (le_max_left _ _).trans hm
    have hmK : K ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    have hnK' : K' ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hself := hK m hmK m hmK
    rw [real_gromovProduct_neg_neg (hall m hmN) (hall m hmN), min_self] at hself
    rw [real_gromovProduct_neg_neg (hall m hmN) (neg_nonpos.mpr (Nat.cast_nonneg n)), neg_neg]
    exact le_min ((le_max_left M 0).trans hself)
      ((le_max_left M 0).trans (hK'.trans (Nat.cast_le.mpr hnK')))
  · exfalso
    have h1 := hN N le_rfl N le_rfl
    rw [hzero, gromovProduct_self, dist_self] at h1; linarith
  · left
    have hall : ∀ n ≥ N, 0 ≤ u n := fun n hn ↦ by
      by_contra hlt; push Not at hlt
      have h1 := hN N le_rfl n hn
      rw [gromovProduct_comm, real_gromovProduct_eq_zero_of_opp hlt.le hpos.le] at h1; linarith
    refine (GromovBoundary.mk_eq_mk_iff hu isGromovSeq_nat_real).mpr fun M ↦ ?_
    obtain ⟨K, hK⟩ := hu (max M 0)
    obtain ⟨K', hK'⟩ := exists_nat_ge (max M 0)
    refine ⟨max N (max K K'), fun m hm n hn ↦ ?_⟩
    have hmN : N ≤ m := (le_max_left _ _).trans hm
    have hmK : K ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
    have hnK' : K' ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hself := hK m hmK m hmK
    rw [real_gromovProduct_eq_min' (hall m hmN) (hall m hmN), min_self] at hself
    rw [real_gromovProduct_eq_min' (hall m hmN) (Nat.cast_nonneg n)]
    exact le_min ((le_max_left M 0).trans hself)
      ((le_max_left M 0).trans (hK'.trans (Nat.cast_le.mpr hnK')))

private lemma boundaryGromovProduct_negInf_posInf_real :
    boundaryGromovProduct (0 : ℝ)
      (GromovBoundary.mk (fun n : ℕ ↦ -(n : ℝ)) isGromovSeq_neg_nat_real)
      (GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) isGromovSeq_nat_real) = 0 := by
  have hle := boundaryGromovProduct_le_seqPairLiminf_add isGromovHyperbolicWith_zero_real
    isGromovSeq_neg_nat_real isGromovSeq_nat_real
  have h0 : seqPairLiminf (0 : ℝ) (fun n : ℕ ↦ -(n : ℝ)) (fun n : ℕ ↦ (n : ℝ)) = 0 :=
    le_antisymm (iSup_le fun N ↦ (iInf_le_of_le N (iInf_le _ le_rfl)).trans
      ((iInf_le_of_le N (iInf_le _ le_rfl)).trans (by
        rw [real_gromovProduct_eq_zero_of_opp (neg_nonpos.mpr (Nat.cast_nonneg N))
          (Nat.cast_nonneg N)]
        simp))) bot_le
  rw [h0, mul_zero, ENNReal.ofReal_zero, add_zero] at hle
  exact le_antisymm hle bot_le

private lemma extGromovProduct_inl_posInfReal_le (x : ℝ) :
    extGromovProduct (0 : ℝ) (.inl (0 : ℝ) x)
      (.inr (0 : ℝ) (GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) isGromovSeq_nat_real)) ≤
      ENNReal.ofReal (max x 0) := by
  refine (extGromovProduct_inl_inr_le_seqPairLiminf_add isGromovHyperbolicWith_zero_real x
    isGromovSeq_nat_real).trans ?_
  rw [ENNReal.ofReal_zero, add_zero]
  refine iSup_le fun N ↦ (iInf_le_of_le N (iInf_le _ le_rfl)).trans
    ((iInf_le_of_le N (iInf_le _ le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_))
  rcases le_total x 0 with hx | hx
  · rw [real_gromovProduct_eq_zero_of_opp hx (Nat.cast_nonneg N)]; exact le_max_right x 0
  · rw [real_gromovProduct_eq_min' hx (Nat.cast_nonneg N)]
    exact (min_le_left _ _).trans (le_max_left x 0)

private lemma extGromovProduct_inl_negInfReal_le (x : ℝ) :
    extGromovProduct (0 : ℝ) (.inl (0 : ℝ) x)
      (.inr (0 : ℝ) (GromovBoundary.mk (fun n : ℕ ↦ -(n : ℝ)) isGromovSeq_neg_nat_real)) ≤
      ENNReal.ofReal (max (-x) 0) := by
  refine (extGromovProduct_inl_inr_le_seqPairLiminf_add isGromovHyperbolicWith_zero_real x
    isGromovSeq_neg_nat_real).trans ?_
  rw [ENNReal.ofReal_zero, add_zero]
  refine iSup_le fun N ↦ (iInf_le_of_le N (iInf_le _ le_rfl)).trans
    ((iInf_le_of_le N (iInf_le _ le_rfl)).trans (ENNReal.ofReal_le_ofReal ?_))
  rcases le_total x 0 with hx | hx
  · rw [real_gromovProduct_neg_neg hx (neg_nonpos.mpr (Nat.cast_nonneg N))]
    exact (min_le_left _ _).trans (le_max_left (-x) 0)
  · rw [gromovProduct_comm, real_gromovProduct_eq_zero_of_opp
      (neg_nonpos.mpr (Nat.cast_nonneg N)) hx]
    exact le_max_right (-x) 0

private lemma realToUnit_bounds (x : ℝ) :
    0 < 1 / 2 + x / (2 * (1 + |x|)) ∧ 1 / 2 + x / (2 * (1 + |x|)) < 1 := by
  have hden : 0 < 2 * (1 + |x|) := by positivity
  have hlo : -(1 / 2) < x / (2 * (1 + |x|)) := by
    rw [lt_div_iff₀ hden]; linarith [neg_le_abs x]
  have hhi : x / (2 * (1 + |x|)) < 1 / 2 := by
    rw [div_lt_iff₀ hden]; linarith [le_abs_self x]
  exact ⟨by linarith, by linarith⟩

/-- Canonical homeomorphism `GromovCompactification (0 : ℝ) ≃ₜ unitInterval`. -/
noncomputable def gromovCompactificationRealHomeomorph :
    GromovCompactification (0 : ℝ) ≃ₜ unitInterval :=
  let posInf : GromovBoundary (0 : ℝ) :=
    GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) isGromovSeq_nat_real
  let negInf : GromovBoundary (0 : ℝ) :=
    GromovBoundary.mk (fun n : ℕ ↦ -(n : ℝ)) isGromovSeq_neg_nat_real
  let realToUnit : ℝ → unitInterval := fun x ↦
    ⟨1 / 2 + x / (2 * (1 + |x|)), by
      have hden : 0 < 2 * (1 + |x|) := by positivity
      have hlo : -(1 / 2) ≤ x / (2 * (1 + |x|)) := by
        rw [le_div_iff₀ hden]; linarith [neg_le_abs x]
      have hhi : x / (2 * (1 + |x|)) ≤ 1 / 2 := by
        rw [div_le_iff₀ hden]; linarith [le_abs_self x]
      exact ⟨by linarith, by linarith⟩⟩
  let toFun : GromovCompactification (0 : ℝ) → unitInterval := fun z ↦
    Sum.elim realToUnit (fun ξ ↦ @ite _ (ξ = posInf) (Classical.propDecidable _) 1 0)
      (GromovCompactification.equivSum (0 : ℝ) z)
  let invFun : unitInterval → GromovCompactification (0 : ℝ) := fun t ↦
    @ite _ ((t : ℝ) = 0) (Classical.propDecidable _) (.inr (0 : ℝ) negInf)
      (@ite _ ((t : ℝ) = 1) (Classical.propDecidable _) (.inr (0 : ℝ) posInf)
        (.inl (0 : ℝ) ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|))))
  Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z ↦ by
        classical
        rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
        · obtain ⟨hpos, hlt⟩ := realToUnit_bounds x
          change invFun (realToUnit x) = .inl 0 x
          simp only [invFun, realToUnit, hpos.ne', hlt.ne, ↓reduceIte]
          congr 1
          have hy : 2 * (1 / 2 + x / (2 * (1 + |x|))) - 1 = x / (1 + |x|) := by field_simp; ring
          rw [hy, abs_div, abs_of_pos (by positivity : 0 < 1 + |x|)]
          have h1 : 1 - |x| / (1 + |x|) = 1 / (1 + |x|) := by field_simp; ring
          rw [h1]; field_simp
        · rcases gromovBoundary_real_eq_pos_or_neg ξ with rfl | rfl
          · change invFun (if posInf = posInf then 1 else 0) = .inr 0 posInf
            simp [invFun, posInf]
          · change invFun (if negInf = posInf then 1 else 0) = .inr 0 negInf
            have hne : negInf ≠ posInf := realPosInf_ne_realNegInf.symm
            simp [invFun, hne]
      right_inv := fun t ↦ by
        classical
        by_cases ht0 : (t : ℝ) = 0
        · have hteq : t = 0 := Subtype.ext ht0; subst hteq
          have hinv : invFun 0 = .inr (0 : ℝ) negInf := by simp [invFun]
          rw [hinv]
          change (if negInf = posInf then (1 : unitInterval) else 0) = 0
          split_ifs with h
          · exact absurd h realPosInf_ne_realNegInf.symm
          · rfl
        · by_cases ht1 : (t : ℝ) = 1
          · have hteq : t = 1 := Subtype.ext ht1; subst hteq
            have hinv : invFun 1 = .inr (0 : ℝ) posInf := by simp [invFun]
            rw [hinv]
            change (if posInf = posInf then (1 : unitInterval) else 0) = 1
            split_ifs with h
            · rfl
            · exact absurd rfl h
          · have habs : |2 * (t : ℝ) - 1| < 1 := by
              have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
              have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 ht1
              exact abs_lt.mpr ⟨by linarith, by linarith⟩
            have h1m : 0 < 1 - |2 * (t : ℝ) - 1| := sub_pos.mpr habs
            have hinv : invFun t =
                .inl (0 : ℝ) ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)) := by
              simp only [invFun, ht0, ht1, ↓reduceIte]
            rw [hinv]
            change realToUnit ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)) = t
            apply Subtype.ext
            change 1 / 2 + ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)) /
              (2 * (1 + |(2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)|)) = (t : ℝ)
            rw [abs_div, abs_of_pos h1m]
            have hden : 1 + |2 * (t : ℝ) - 1| / (1 - |2 * (t : ℝ) - 1|) =
                1 / (1 - |2 * (t : ℝ) - 1|) := by field_simp; ring
            rw [hden]; field_simp; ring }) (by
    classical
    rw [continuous_iff_continuousAt]
    intro z
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · change Tendsto toFun (𝓝 (.inl (0 : ℝ) x)) (𝓝 (realToUnit x))
      rw [_root_.tendsto_nhds]
      intro U hUo hUx
      have hcont : Continuous realToUnit := Continuous.subtype_mk
        (continuous_const.add (continuous_id.div
          (continuous_const.mul (continuous_const.add continuous_abs))
          fun x ↦ by dsimp; positivity)) _
      refine Filter.mem_of_superset ((isOpenEmbedding_inl (0 : ℝ)).isOpenMap _
        (hUo.preimage hcont) |>.mem_nhds ⟨x, hUx, rfl⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    · rcases gromovBoundary_real_eq_pos_or_neg ξ with rfl | rfl
      · dsimp only [ContinuousAt]
        have hpos_eq : toFun (.inr (0 : ℝ) posInf) = 1 := by
          change (if posInf = posInf then (1 : unitInterval) else 0) = 1
          split_ifs with h
          · rfl
          · exact absurd rfl h
        change Tendsto toFun (𝓝 (.inr (0 : ℝ) posInf)) (𝓝 (toFun (.inr (0 : ℝ) posInf)))
        rw [hpos_eq, Metric.tendsto_nhds]
        intro ε hε
        let M : ℝ := max 1 (1 / ε)
        have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        filter_upwards [gromovNbhd_mem_nhds (0 : ℝ) posInf M] with w hw
        rw [mem_gromovNbhd_iff] at hw
        rcases w.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
        · have hlt : ENNReal.ofReal M < ENNReal.ofReal (max x 0) :=
            hw.trans_le (extGromovProduct_inl_posInfReal_le x)
          have hMx : M < x := by
            by_contra hle; push Not at hle
            exact hlt.not_ge (ENNReal.ofReal_le_ofReal (max_le hle hM.le))
          have hx0 : 0 ≤ x := (hM.trans hMx).le
          have hval : (realToUnit x : ℝ) = 1 / 2 + x / (2 * (1 + x)) := by
            change 1 / 2 + x / (2 * (1 + |x|)) = _; rw [abs_of_nonneg hx0]
          change dist (realToUnit x) 1 < ε
          rw [Subtype.dist_eq, Real.dist_eq, show ((1 : unitInterval) : ℝ) = 1 from rfl, hval]
          have hsub : 1 / 2 + x / (2 * (1 + x)) - 1 = -(1 / (2 * (1 + x))) := by field_simp; ring
          rw [hsub, abs_neg, abs_of_pos (by positivity)]
          have h1 : 1 / (2 * (1 + x)) < 1 / (2 * M) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          have h2 : 1 / (2 * M) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have h1e : 1 ≤ M * ε := (div_le_iff₀ hε).mp (le_max_right 1 (1 / ε))
            linarith
          exact h1.trans h2
        · rcases gromovBoundary_real_eq_pos_or_neg η with rfl | rfl
          · change dist (toFun (.inr (0 : ℝ) posInf)) 1 < ε
            rw [hpos_eq, dist_self]; exact hε
          · exfalso
            rw [extGromovProduct_inr_inr, boundaryGromovProduct_negInf_posInf_real] at hw
            exact not_lt_of_ge zero_le hw
      · dsimp only [ContinuousAt]
        have hneg_eq : toFun (.inr (0 : ℝ) negInf) = 0 := by
          change (if negInf = posInf then (1 : unitInterval) else 0) = 0
          split_ifs with h
          · exact absurd h realPosInf_ne_realNegInf.symm
          · rfl
        change Tendsto toFun (𝓝 (.inr (0 : ℝ) negInf)) (𝓝 (toFun (.inr (0 : ℝ) negInf)))
        rw [hneg_eq, Metric.tendsto_nhds]
        intro ε hε
        let M : ℝ := max 1 (1 / ε)
        have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        filter_upwards [gromovNbhd_mem_nhds (0 : ℝ) negInf M] with w hw
        rw [mem_gromovNbhd_iff] at hw
        rcases w.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
        · have hlt : ENNReal.ofReal M < ENNReal.ofReal (max (-x) 0) :=
            hw.trans_le (extGromovProduct_inl_negInfReal_le x)
          have hMx : M < -x := by
            by_contra hle; push Not at hle
            exact hlt.not_ge (ENNReal.ofReal_le_ofReal (max_le hle hM.le))
          have hx0 : x ≤ 0 := by linarith
          have h1x : 0 < 1 - x := by linarith
          have hval : (realToUnit x : ℝ) = 1 / 2 + x / (2 * (1 - x)) := by
            change 1 / 2 + x / (2 * (1 + |x|)) = _; rw [abs_of_nonpos hx0, sub_eq_add_neg]
          change dist (realToUnit x) 0 < ε
          rw [Subtype.dist_eq, Real.dist_eq, show ((0 : unitInterval) : ℝ) = 0 from rfl,
            sub_zero, hval]
          have hadd : 1 / 2 + x / (2 * (1 - x)) = 1 / (2 * (1 - x)) := by field_simp; ring
          rw [hadd, abs_of_pos (by positivity)]
          have h1 : 1 / (2 * (1 - x)) < 1 / (2 * M) :=
            one_div_lt_one_div_of_lt (by positivity) (by linarith)
          have h2 : 1 / (2 * M) < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have h1e : 1 ≤ M * ε := (div_le_iff₀ hε).mp (le_max_right 1 (1 / ε))
            linarith
          exact h1.trans h2
        · rcases gromovBoundary_real_eq_pos_or_neg η with rfl | rfl
          · exfalso
            rw [extGromovProduct_inr_inr, boundaryGromovProduct_comm,
              boundaryGromovProduct_negInf_posInf_real] at hw
            exact not_lt_of_ge zero_le hw
          · change dist (toFun (.inr (0 : ℝ) negInf)) 0 < ε
            rw [hneg_eq, dist_self]; exact hε)

/-- Vanishing of reduced Alexander–Spanier cohomology on `GromovCompactification (0 : ℝ)`
in all degrees. -/
theorem subsingleton_reducedASCohomology_gromovCompactification_real (k : ℕ) :
    Subsingleton (ReducedASCohomology (GromovCompactification (0 : ℝ)) k) := by
  have : Subsingleton (ReducedASCohomology unitInterval k) :=
    subsingleton_reducedASCohomology_unitInterval k
  exact
    (gromovCompactificationRealHomeomorph.reducedASCohomologyEquiv k).symm.injective.subsingleton

/-- Positive witness: $\mathbb{R}$ satisfies Bestvina–Mess compactification acyclicity in every
dimension $m \ge 1$. -/
theorem hasBestvinaMessCompactification_real {m : ℕ} (hm : 1 ≤ m) :
    HasBestvinaMessCompactification ℝ (0 : ℝ) m :=
  ⟨hm, subsingleton_reducedASCohomology_gromovCompactification_real (m - 1)⟩

/-- Nontriviality of reduced $0$-th Alexander–Spanier cohomology on
`GromovCompactification (0 : ℤ)` (witnessed by the clopen singleton $\{\mathrm{inl}(0)\}$). -/
theorem nontrivial_reducedASCohomology_gromovCompactification_int :
    Nontrivial (ReducedASCohomology (GromovCompactification (0 : ℤ)) 0) := by
  classical
  let ι : C(Bool, GromovCompactification (0 : ℤ)) :=
    ⟨fun b ↦ if b then .inl (0 : ℤ) (0 : ℤ) else .inl (0 : ℤ) (1 : ℤ),
      continuous_of_discreteTopology⟩
  have hopen_pt : IsOpen ({GromovCompactification.inl (0 : ℤ) (0 : ℤ)} :
      Set (GromovCompactification (0 : ℤ))) := by
    rw [← Set.image_singleton]
    exact (isOpenEmbedding_inl (0 : ℤ)).isOpenMap _ (isOpen_discrete _)
  have hclosed_pt : IsClosed ({GromovCompactification.inl (0 : ℤ) (0 : ℤ)} :
      Set (GromovCompactification (0 : ℤ))) := isClosed_singleton
  let r : C(GromovCompactification (0 : ℤ), Bool) :=
    ⟨fun z ↦ if z = .inl (0 : ℤ) (0 : ℤ) then true else false, by
      rw [continuous_discrete_rng]
      rintro (_ | _)
      · have hpre : (fun z : GromovCompactification (0 : ℤ) ↦
            if z = .inl (0 : ℤ) (0 : ℤ) then true else false) ⁻¹' {false} =
            ({GromovCompactification.inl (0 : ℤ) (0 : ℤ)} :
              Set (GromovCompactification (0 : ℤ)))ᶜ := by
          ext z; simp
        rw [hpre]; exact hclosed_pt.isOpen_compl
      · have hpre : (fun z : GromovCompactification (0 : ℤ) ↦
            if z = .inl (0 : ℤ) (0 : ℤ) then true else false) ⁻¹' {true} =
            ({GromovCompactification.inl (0 : ℤ) (0 : ℤ)} :
              Set (GromovCompactification (0 : ℤ))) := by
          ext z; simp
        rw [hpre]; exact hopen_pt⟩
  have hri : r.comp ι = ContinuousMap.id Bool := by
    ext b; cases b <;> simp [ι, r]
  have : Nontrivial (ReducedASCohomology Bool 0) := nontrivial_reducedASCohomology_bool_zero
  exact (reducedASCohomologyMap_injective_of_retraction hri 0).nontrivial

/-- Negative witness: $\mathbb{Z}$ fails Bestvina–Mess compactification acyclicity at $m = 1$
(since $\widetilde{H}^0_{\mathrm{AS}}(\overline{\mathbb{Z}}; \mathbb{Z}) \neq 0$). -/
theorem not_hasBestvinaMessCompactification_int_one :
    ¬ HasBestvinaMessCompactification ℤ (0 : ℤ) 1 := fun h ↦
  not_subsingleton_iff_nontrivial.mpr nontrivial_reducedASCohomology_gromovCompactification_int
    h.2

end ProperEscapeAndBestvinaMess

end Metric

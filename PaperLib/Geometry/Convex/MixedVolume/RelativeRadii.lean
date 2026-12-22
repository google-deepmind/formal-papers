module

public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Convex.SmoothBody

/-!
# Relative Radii and Dilation Position of Convex Bodies

This module develops the classical relative inradius $r(K, L)$ and relative outradius $R(K, L)$ of
two convex bodies in a real normed space, together with the notion of a *dilation position*
($0 \in K \cap L$ and $r(K, L) L \subseteq K \subseteq R(K, L) L$). It establishes positivity,
duality $r(K, L) = R(L, K)^{-1}$, translation invariance, positive homogeneity, attainment in
proper normed spaces, existence of a dilation position after suitable translations (Xi--Leng 2016,
Lemma 2.1), and automatic dilation position for origin-symmetric bodies.

## Main declarations

- `ConvexBody.relativeInradius`, `ConvexBody.relativeOutradius`: relative inradius $r(K, L)$ and
  relative outradius $R(K, L)$ of two convex bodies.
- `ConvexBody.relativeInradius_pos`, `ConvexBody.relativeOutradius_pos`,
  `ConvexBody.relativeInradius_le_relativeOutradius`,
  `ConvexBody.relativeInradius_eq_inv_relativeOutradius`,
  `ConvexBody.relativeOutradius_eq_inv_relativeInradius`: positivity, ordering, and duality.
- `ConvexBody.relativeInradius_vadd_left`, `ConvexBody.relativeInradius_vadd_right`,
  `ConvexBody.relativeOutradius_vadd_left`, `ConvexBody.relativeOutradius_vadd_right`,
  `ConvexBody.relativeInradius_smul_left`, `ConvexBody.relativeInradius_smul_right`,
  `ConvexBody.relativeOutradius_smul_left`, `ConvexBody.relativeInradius_self`,
  `ConvexBody.relativeOutradius_self`: translation invariance and scaling.
- `ConvexBody.exists_vadd_smul_le_of_relativeInradius`,
  `ConvexBody.exists_le_vadd_smul_of_relativeOutradius`: attainment in proper normed spaces.
- `ConvexBody.InDilationPosition`, `ConvexBody.exists_vadd_inDilationPosition`,
  `ConvexBody.inDilationPosition_of_isOriginSymmetric`: dilation position, existence under
  translations, and automatic holding for origin-symmetric bodies.
- `ConvexBody.inDilationPosition_smul_unitBall`,
  `ConvexBody.relativeInradius_smul_self`, `ConvexBody.relativeOutradius_smul_self`: explicit
  witnesses and scaling evaluations.

## References

* Dongmeng Xi, *A very short unified proof of Dar's conjecture and Log-Brunn--Minkowski in the
  plane*, arXiv:2609.08495 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped Pointwise

namespace ConvexBody

section RelativeRadiiDefs

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

/-- The *relative inradius* of a convex body $K$ with respect to $L$:
$$r(K, L) = \sup \{ t > 0 : \exists x \in E,\ x + t L \subseteq K \}.$$ -/
def relativeInradius (K L : ConvexBody E) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ ∃ x : E, x +ᵥ (t • (L : Set E)) ⊆ (K : Set E)}

/-- Definitional unfolding of `ConvexBody.relativeInradius`. -/
theorem relativeInradius_def (K L : ConvexBody E) :
    relativeInradius K L =
      sSup {t : ℝ | 0 < t ∧ ∃ x : E, x +ᵥ (t • (L : Set E)) ⊆ (K : Set E)} := by
  unfold relativeInradius; rfl

/-- The *relative outradius* of a convex body $K$ with respect to $L$:
$$R(K, L) = \inf \{ t > 0 : \exists x \in E,\ K \subseteq x + t L \}.$$ -/
def relativeOutradius (K L : ConvexBody E) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ ∃ x : E, (K : Set E) ⊆ x +ᵥ (t • (L : Set E))}

/-- Definitional unfolding of `ConvexBody.relativeOutradius`. -/
theorem relativeOutradius_def (K L : ConvexBody E) :
    relativeOutradius K L =
      sInf {t : ℝ | 0 < t ∧ ∃ x : E, (K : Set E) ⊆ x +ᵥ (t • (L : Set E))} := by
  unfold relativeOutradius; rfl

/-- Two convex bodies $K$ and $L$ are at a *dilation position* if $0 \in K \cap L$ and
$r(K, L) L \subseteq K \subseteq R(K, L) L$. -/
def InDilationPosition (K L : ConvexBody E) : Prop :=
  (0 : E) ∈ (K : Set E) ∧ (0 : E) ∈ (L : Set E) ∧
    relativeInradius K L • (L : Set E) ⊆ (K : Set E) ∧
    (K : Set E) ⊆ relativeOutradius K L • (L : Set E)

/-- Definitional unfolding of `ConvexBody.InDilationPosition`. -/
theorem inDilationPosition_def (K L : ConvexBody E) :
    InDilationPosition K L ↔
      (0 : E) ∈ (K : Set E) ∧ (0 : E) ∈ (L : Set E) ∧
        relativeInradius K L • (L : Set E) ⊆ (K : Set E) ∧
        (K : Set E) ⊆ relativeOutradius K L • (L : Set E) := Iff.rfl

@[simp]
theorem inDilationPosition_iff {K L : ConvexBody E} :
    InDilationPosition K L ↔
      (0 : E) ∈ K ∧ (0 : E) ∈ L ∧
        relativeInradius K L • (L : Set E) ⊆ (K : Set E) ∧
        (K : Set E) ⊆ relativeOutradius K L • (L : Set E) := Iff.rfl

end RelativeRadiiDefs

section RelativeRadiiNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_pos_smul_subset_of_nonempty_interior {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    ∃ t : ℝ, 0 < t ∧ ∃ x : E, x +ᵥ (t • (L : Set E)) ⊆ (K : Set E) := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  obtain ⟨R, hR⟩ := L.isBounded.subset_closedBall (0 : E)
  let M : ℝ := max R 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hδM : 0 < δ / (2 * M) := div_pos hδ (by linarith)
  refine ⟨δ / (2 * M), hδM, x₀, ?_⟩
  rintro z hz
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, vadd_eq_add, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hδM.le]
  have hyM : ‖y‖ ≤ M := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 1)
  calc (δ / (2 * M)) * ‖y‖ ≤ (δ / (2 * M)) * M :=
        mul_le_mul_of_nonneg_left hyM hδM.le
    _ = δ / 2 := by field_simp
    _ < δ := half_lt_self hδ

private lemma inradiusSet_nonempty {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    {t : ℝ | 0 < t ∧ ∃ x : E, x +ᵥ (t • (L : Set E)) ⊆ (K : Set E)}.Nonempty := by
  obtain ⟨t, ht, x, hx⟩ := exists_pos_smul_subset_of_nonempty_interior (L := L) hK
  exact ⟨t, ht, x, hx⟩

private lemma diam_pos_of_nonempty_interior [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    0 < Metric.diam (K : Set E) := by
  obtain ⟨x₀, hx₀⟩ := hK
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hc_pos : 0 < δ / (2 * ‖u‖) := div_pos hδ (by positivity)
  let v : E := (δ / (2 * ‖u‖)) • u
  have hv_norm : ‖v‖ = δ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    field_simp [hu_pos.ne']
  have hx₀K : x₀ ∈ (K : Set E) := interior_subset hx₀
  have hxvK : x₀ + v ∈ (K : Set E) := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; exact half_lt_self hδ
  calc 0 < δ / 2 := half_pos hδ
    _ = dist (x₀ + v) x₀ := by rw [dist_eq_norm, add_sub_cancel_left, hv_norm]
    _ ≤ Metric.diam (K : Set E) := Metric.dist_le_diam_of_mem K.isBounded hxvK hx₀K

private lemma isBounded_vadd_smul {L : ConvexBody E} (x : E) (t : ℝ) :
    Bornology.IsBounded (x +ᵥ (t • (L : Set E))) := by
  obtain ⟨R, hR⟩ := L.isBounded.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := ‖x‖ + |t| * max R 0)).subset ?_
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
  have hyR : ‖y‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
  rw [mem_closedBall_zero_iff]
  calc ‖x +ᵥ (t • y)‖ = ‖x + t • y‖ := rfl
    _ ≤ ‖x‖ + ‖t • y‖ := norm_add_le x (t • y)
    _ = ‖x‖ + |t| * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖x‖ + |t| * max R 0 := by
      gcongr

private lemma diam_vadd_smul {L : ConvexBody E} (x : E) {t : ℝ} (ht : 0 ≤ t) :
    Metric.diam (x +ᵥ (t • (L : Set E))) = t * Metric.diam (L : Set E) := by
  have h1 : x +ᵥ (t • (L : Set E)) = (fun y : E ↦ x + t • y) '' (L : Set E) := by
    ext z; simp [Set.mem_vadd_set, Set.mem_smul_set]
  rw [h1]
  have h2 : Metric.diam ((fun y : E ↦ x + t • y) '' (L : Set E)) =
      Metric.diam ((fun y : E ↦ t • y) '' (L : Set E)) := by
    have : (fun y : E ↦ x + t • y) '' (L : Set E) =
        (fun z : E ↦ x + z) '' ((fun y : E ↦ t • y) '' (L : Set E)) := by
      rw [Set.image_image]
    rw [this, Isometry.diam_image (isometry_add_left x)]
  rw [h2]
  by_cases ht0 : t = 0
  · subst ht0
    have hsub : ((fun y : E ↦ (0 : ℝ) • y) '' (L : Set E)).Subsingleton := by
      rintro a ⟨_, _, rfl⟩ b ⟨_, _, rfl⟩; simp
    rw [zero_mul]
    exact le_antisymm
      (Metric.diam_le_of_forall_dist_le le_rfl fun a ha b hb ↦ by
        have hEq : a = b := hsub ha hb
        rw [hEq, dist_self])
      Metric.diam_nonneg
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hbdd_smul : Bornology.IsBounded ((fun y : E ↦ t • y) '' (L : Set E)) := by
      have hEq : (fun y : E ↦ t • y) '' (L : Set E) = (0 : E) +ᵥ (t • (L : Set E)) := by
        ext z; simp [Set.mem_smul_set]
      rw [hEq]
      exact isBounded_vadd_smul 0 t
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (mul_nonneg ht Metric.diam_nonneg) ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [dist_smul₀, Real.norm_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem L.isBounded ha hb) ht
    · rw [← le_div_iff₀' htpos]
      refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg ht) fun a ha b hb ↦ ?_
      rw [le_div_iff₀' htpos]
      calc t * dist a b = ‖t‖ * dist a b := by rw [Real.norm_of_nonneg ht]
        _ = dist (t • a) (t • b) := (dist_smul₀ t a b).symm
        _ ≤ Metric.diam ((fun y : E ↦ t • y) '' (L : Set E)) :=
          Metric.dist_le_diam_of_mem hbdd_smul ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

private lemma inradiusSet_bddAbove [Nontrivial E] {K L : ConvexBody E}
    (hL : (interior (L : Set E)).Nonempty) :
    BddAbove {t : ℝ | 0 < t ∧ ∃ x : E, x +ᵥ (t • (L : Set E)) ⊆ (K : Set E)} := by
  have hdL : 0 < Metric.diam (L : Set E) := diam_pos_of_nonempty_interior hL
  refine ⟨Metric.diam (K : Set E) / Metric.diam (L : Set E), ?_⟩
  rintro t ⟨ht, x, hsub⟩
  rw [le_div_iff₀ hdL, ← diam_vadd_smul x ht.le]
  exact Metric.diam_mono hsub K.isBounded

private lemma outradiusSet_nonempty {K L : ConvexBody E}
    (hL : (interior (L : Set E)).Nonempty) :
    {t : ℝ | 0 < t ∧ ∃ x : E, (K : Set E) ⊆ x +ᵥ (t • (L : Set E))}.Nonempty := by
  obtain ⟨s, hs, x, hx⟩ := exists_pos_smul_subset_of_nonempty_interior (L := K) hL
  refine ⟨s⁻¹, inv_pos.mpr hs, -(s⁻¹ • x), ?_⟩
  intro y hy
  have hmem : x + s • y ∈ (L : Set E) := hx (Set.mem_vadd_set.mpr ⟨s • y, ⟨y, hy, rfl⟩, rfl⟩)
  refine Set.mem_vadd_set.mpr ⟨s⁻¹ • (x + s • y), ⟨x + s • y, hmem, rfl⟩, ?_⟩
  rw [vadd_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, neg_add_cancel_left]

private lemma outradiusSet_bddBelow {K L : ConvexBody E} :
    BddBelow {t : ℝ | 0 < t ∧ ∃ x : E, (K : Set E) ⊆ x +ᵥ (t • (L : Set E))} :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- Duality between relative inradius and relative outradius: $r(K, L) = R(L, K)^{-1}$. -/
theorem relativeInradius_eq_inv_relativeOutradius [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    relativeInradius K L = (relativeOutradius L K)⁻¹ := by
  have hset : ∀ t : ℝ, 0 < t → ((∃ x : E, x +ᵥ (t • (L : Set E)) ⊆ (K : Set E)) ↔
      (∃ y : E, (L : Set E) ⊆ y +ᵥ (t⁻¹ • (K : Set E)))) := fun t ht ↦ by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨-(t⁻¹ • x), fun z hz ↦ ?_⟩
      have hmem : x + t • z ∈ (K : Set E) :=
        hx (Set.mem_vadd_set.mpr ⟨t • z, ⟨z, hz, rfl⟩, rfl⟩)
      refine Set.mem_vadd_set.mpr ⟨t⁻¹ • (x + t • z), ⟨x + t • z, hmem, rfl⟩, ?_⟩
      rw [vadd_eq_add, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_add_cancel_left]
    · rintro ⟨y, hy⟩
      refine ⟨-(t • y), ?_⟩
      rintro z hz
      obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
      obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hw
      obtain ⟨v, hv, hvu⟩ := Set.mem_vadd_set.mp (hy hu)
      obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.mp hv
      have hEq : -(t • y) +ᵥ (t • u) = k := by
        rw [vadd_eq_add] at hvu ⊢
        rw [← hvu, smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, neg_add_cancel_left]
      rwa [hEq]
  have hR_pos : 0 < relativeOutradius L K := by
    have hdL : 0 < Metric.diam (L : Set E) := diam_pos_of_nonempty_interior hL
    have hdK : 0 < Metric.diam (K : Set E) := diam_pos_of_nonempty_interior hK
    have hlb : Metric.diam (L : Set E) / Metric.diam (K : Set E) ≤ relativeOutradius L K := by
      refine le_csInf (outradiusSet_nonempty hK) ?_
      rintro t ⟨ht, y, hsub⟩
      rw [div_le_iff₀ hdK, ← diam_vadd_smul y ht.le]
      exact Metric.diam_mono hsub (isBounded_vadd_smul y t)
    exact lt_of_lt_of_le (div_pos hdL hdK) hlb
  have hr_pos : 0 < relativeInradius K L := by
    obtain ⟨t, ht, hx⟩ := inradiusSet_nonempty (L := L) hK
    exact lt_of_lt_of_le ht (le_csSup (inradiusSet_bddAbove hL) ⟨ht, hx⟩)
  refine le_antisymm ?_ ?_
  · refine csSup_le (inradiusSet_nonempty hK) ?_
    rintro t ⟨ht, hx⟩
    have ht_inv : t⁻¹ ∈ {s : ℝ | 0 < s ∧ ∃ y : E, (L : Set E) ⊆ y +ᵥ (s • (K : Set E))} :=
      ⟨inv_pos.mpr ht, (hset t ht).mp hx⟩
    have hle : relativeOutradius L K ≤ t⁻¹ := csInf_le outradiusSet_bddBelow ht_inv
    exact (le_inv_comm₀ hR_pos ht).mp hle
  · rw [inv_le_comm₀ hR_pos hr_pos]
    refine le_csInf (outradiusSet_nonempty hK) ?_
    rintro s ⟨hs, hy⟩
    have hs_inv : s⁻¹ ∈ {t : ℝ | 0 < t ∧ ∃ x : E, x +ᵥ (t • (L : Set E)) ⊆ (K : Set E)} :=
      ⟨inv_pos.mpr hs, (hset s⁻¹ (inv_pos.mpr hs)).mpr (by simpa using hy)⟩
    have hle : s⁻¹ ≤ relativeInradius K L := le_csSup (inradiusSet_bddAbove hL) hs_inv
    exact (inv_le_comm₀ hs hr_pos).mp hle

/-- The relative inradius of two convex bodies with nonempty interiors is strictly positive. -/
theorem relativeInradius_pos [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    0 < relativeInradius K L := by
  obtain ⟨t, ht, hx⟩ := inradiusSet_nonempty (L := L) hK
  exact lt_of_lt_of_le ht (le_csSup (inradiusSet_bddAbove hL) ⟨ht, hx⟩)

/-- The relative outradius of two convex bodies with nonempty interiors is strictly positive. -/
theorem relativeOutradius_pos [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    0 < relativeOutradius K L := by
  have h := relativeInradius_eq_inv_relativeOutradius hL hK
  have hpos := relativeInradius_pos hL hK
  rw [h] at hpos
  exact inv_pos.mp hpos

/-- Duality in reciprocal form: $R(K, L) = r(L, K)^{-1}$. -/
theorem relativeOutradius_eq_inv_relativeInradius [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    relativeOutradius K L = (relativeInradius L K)⁻¹ := by
  rw [relativeInradius_eq_inv_relativeOutradius hL hK, inv_inv]

/-- The relative inradius is bounded above by the relative outradius: $r(K, L) \le R(K, L)$. -/
theorem relativeInradius_le_relativeOutradius [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    relativeInradius K L ≤ relativeOutradius K L := by
  have hdL : 0 < Metric.diam (L : Set E) := diam_pos_of_nonempty_interior hL
  refine csSup_le (inradiusSet_nonempty hK) ?_
  rintro r ⟨hr, x₁, hsub₁⟩
  refine le_csInf (outradiusSet_nonempty hL) ?_
  rintro R ⟨hR, x₂, hsub₂⟩
  have h1 : r * Metric.diam (L : Set E) ≤ Metric.diam (K : Set E) := by
    rw [← diam_vadd_smul x₁ hr.le]
    exact Metric.diam_mono hsub₁ K.isBounded
  have h2 : Metric.diam (K : Set E) ≤ R * Metric.diam (L : Set E) := by
    rw [← diam_vadd_smul x₂ hR.le]
    exact Metric.diam_mono hsub₂ (isBounded_vadd_smul x₂ R)
  exact le_of_mul_le_mul_right (h1.trans h2) hdL

/-- If $x + t L \subseteq K$ with $t > 0$, then $t \le r(K, L)$. -/
theorem le_relativeInradius [Nontrivial E] {K L : ConvexBody E}
    (hL : (interior (L : Set E)).Nonempty) {t : ℝ} (ht : 0 < t) {x : E}
    (hsub : x +ᵥ (t • (L : Set E)) ⊆ (K : Set E)) :
    t ≤ relativeInradius K L :=
  le_csSup (inradiusSet_bddAbove hL) ⟨ht, x, hsub⟩

/-- If $K \subseteq x + t L$ with $t > 0$, then $R(K, L) \le t$. -/
theorem relativeOutradius_le {K L : ConvexBody E} {t : ℝ} (ht : 0 < t) {x : E}
    (hsub : (K : Set E) ⊆ x +ᵥ (t • (L : Set E))) :
    relativeOutradius K L ≤ t :=
  csInf_le outradiusSet_bddBelow ⟨ht, x, hsub⟩

/-- Translation invariance of relative inradius in the first argument. -/
theorem relativeInradius_vadd_left (a : E) (K L : ConvexBody E) :
    relativeInradius (a +ᵥ K) L = relativeInradius K L := by
  rw [relativeInradius_def, relativeInradius_def]
  congr 1; ext t; constructor
  · rintro ⟨ht, x, hsub⟩
    refine ⟨ht, -a + x, ?_⟩
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    have hmem : x +ᵥ w ∈ ((a +ᵥ K : ConvexBody E) : Set E) :=
      hsub (Set.mem_vadd_set.mpr ⟨w, hw, rfl⟩)
    rw [ConvexBody.coe_vadd] at hmem
    obtain ⟨k, hk, hkEq⟩ := Set.mem_vadd_set.mp hmem
    have : (-a + x) +ᵥ w = k := by
      simp only [vadd_eq_add] at hkEq ⊢
      rw [add_assoc, ← hkEq]; abel
    rwa [this]
  · rintro ⟨ht, x, hsub⟩
    refine ⟨ht, a + x, ?_⟩
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    have hmem : x +ᵥ w ∈ (K : Set E) := hsub (Set.mem_vadd_set.mpr ⟨w, hw, rfl⟩)
    rw [ConvexBody.coe_vadd]
    exact Set.mem_vadd_set.mpr ⟨x +ᵥ w, hmem, by simp [vadd_eq_add, add_assoc]⟩

/-- Translation invariance of relative inradius in the second argument. -/
theorem relativeInradius_vadd_right (K : ConvexBody E) (b : E) (L : ConvexBody E) :
    relativeInradius K (b +ᵥ L) = relativeInradius K L := by
  rw [relativeInradius_def, relativeInradius_def]
  congr 1; ext t; constructor
  · rintro ⟨ht, x, hsub⟩
    refine ⟨ht, x + t • b, ?_⟩
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
    have hmem : b +ᵥ y ∈ ((b +ᵥ L : ConvexBody E) : Set E) := by
      rw [ConvexBody.coe_vadd]; exact Set.mem_vadd_set.mpr ⟨y, hy, rfl⟩
    have hK := hsub (Set.mem_vadd_set.mpr ⟨t • (b +ᵥ y), ⟨b +ᵥ y, hmem, rfl⟩, rfl⟩)
    convert hK using 1
    simp only [vadd_eq_add, smul_add]; abel
  · rintro ⟨ht, x, hsub⟩
    refine ⟨ht, x - t • b, ?_⟩
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hw
    rw [ConvexBody.coe_vadd] at hu
    obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hu
    have hK := hsub (Set.mem_vadd_set.mpr ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩)
    convert hK using 1
    simp only [vadd_eq_add, smul_add]; abel

private lemma nonempty_interior_vadd {K : ConvexBody E} (a : E)
    (hK : (interior (K : Set E)).Nonempty) :
    (interior ((a +ᵥ K : ConvexBody E) : Set E)).Nonempty := by
  obtain ⟨x, hx⟩ := hK
  refine ⟨a + x, ?_⟩
  rw [ConvexBody.coe_vadd]
  have hImg : a +ᵥ (K : Set E) = (Homeomorph.addLeft a) '' (K : Set E) := by
    ext z
    constructor
    · intro hz; obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hz; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact Set.mem_vadd_set.mpr ⟨y, hy, rfl⟩
  rw [hImg, ← (Homeomorph.addLeft a).image_interior]
  exact ⟨x, hx, rfl⟩

private lemma nonempty_interior_smul {K : ConvexBody E} {c : ℝ} (hc : 0 < c)
    (hK : (interior (K : Set E)).Nonempty) :
    (interior ((c • K : ConvexBody E) : Set E)).Nonempty := by
  obtain ⟨x, hx⟩ := hK
  refine ⟨c • x, ?_⟩
  rw [ConvexBody.coe_smul]
  have hImg : c • (K : Set E) = (Homeomorph.smulOfNeZero c hc.ne') '' (K : Set E) := by
    ext z; simp [Set.mem_smul_set]
  rw [hImg, ← (Homeomorph.smulOfNeZero c hc.ne').image_interior]
  exact ⟨x, hx, rfl⟩

/-- Translation invariance of relative outradius in the first argument. -/
theorem relativeOutradius_vadd_left [Nontrivial E] (a : E) {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    relativeOutradius (a +ᵥ K) L = relativeOutradius K L := by
  rw [relativeOutradius_eq_inv_relativeInradius (nonempty_interior_vadd a hK) hL,
    relativeOutradius_eq_inv_relativeInradius hK hL, relativeInradius_vadd_right]

/-- Translation invariance of relative outradius in the second argument. -/
theorem relativeOutradius_vadd_right [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) (b : E) :
    relativeOutradius K (b +ᵥ L) = relativeOutradius K L := by
  rw [relativeOutradius_eq_inv_relativeInradius hK (nonempty_interior_vadd b hL),
    relativeOutradius_eq_inv_relativeInradius hK hL, relativeInradius_vadd_left]

/-- Scaling of relative inradius in the second argument:
$r(K, c L) = c^{-1} r(K, L)$ for $c > 0$. -/
theorem relativeInradius_smul_right [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty)
    {c : ℝ} (hc : 0 < c) :
    relativeInradius K (c • L) = c⁻¹ * relativeInradius K L := by
  have hcL : (interior ((c • L : ConvexBody E) : Set E)).Nonempty := nonempty_interior_smul hc hL
  refine le_antisymm ?_ ?_
  · refine csSup_le (inradiusSet_nonempty hK) ?_
    rintro t ⟨ht, x, hsub⟩
    rw [le_inv_mul_iff₀ hc]
    refine le_relativeInradius hL (mul_pos hc ht) (x := x) ?_
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
    have hEq : (c * t) • y = t • (c • y) := by rw [smul_smul, mul_comm]
    rw [hEq]
    have hcy : c • y ∈ ((c • L : ConvexBody E) : Set E) := by
      rw [ConvexBody.coe_smul]; exact ⟨y, hy, rfl⟩
    exact hsub (Set.mem_vadd_set.mpr ⟨t • (c • y), ⟨c • y, hcy, rfl⟩, rfl⟩)
  · rw [inv_mul_le_iff₀ hc]
    refine csSup_le (inradiusSet_nonempty hK) ?_
    rintro t ⟨ht, x, hsub⟩
    rw [← div_le_iff₀' hc]
    refine le_relativeInradius hcL (div_pos ht hc) (x := x) ?_
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hw
    rw [ConvexBody.coe_smul] at hu
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu
    have hEq : (t / c) • (c • y) = t • y := by rw [smul_smul, div_mul_cancel₀ _ hc.ne']
    rw [hEq]
    exact hsub (Set.mem_vadd_set.mpr ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩)

/-- Scaling of relative inradius in the first argument:
$r(c K, L) = c r(K, L)$ for $c > 0$. -/
theorem relativeInradius_smul_left [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty)
    {c : ℝ} (hc : 0 < c) :
    relativeInradius (c • K) L = c * relativeInradius K L := by
  have hcK : (interior ((c • K : ConvexBody E) : Set E)).Nonempty := nonempty_interior_smul hc hK
  refine le_antisymm ?_ ?_
  · refine csSup_le (inradiusSet_nonempty hcK) ?_
    rintro t ⟨ht, x, hsub⟩
    rw [← div_le_iff₀' hc]
    refine le_relativeInradius hL (div_pos ht hc) (x := c⁻¹ • x) ?_
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
    have hmem : x +ᵥ (t • y) ∈ ((c • K : ConvexBody E) : Set E) :=
      hsub (Set.mem_vadd_set.mpr ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩)
    rw [ConvexBody.coe_smul] at hmem
    obtain ⟨k, hk, hkEq⟩ := Set.mem_smul_set.mp hmem
    have hEq : c⁻¹ • x +ᵥ (t / c) • y = k := by
      have h1 : c • (c⁻¹ • x +ᵥ (t / c) • y) = c • k := by
        simp only [vadd_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
          mul_div_cancel₀ _ hc.ne']
        exact hkEq.symm
      exact smul_right_injective E hc.ne' h1
    rwa [hEq]
  · rw [← le_div_iff₀' hc]
    refine csSup_le (inradiusSet_nonempty hK) ?_
    rintro t ⟨ht, x, hsub⟩
    rw [le_div_iff₀' hc]
    refine le_relativeInradius hL (mul_pos hc ht) (x := c • x) ?_
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
    rw [ConvexBody.coe_smul]
    have hmem : x +ᵥ (t • y) ∈ (K : Set E) := hsub (Set.mem_vadd_set.mpr ⟨t • y, ⟨y, hy, rfl⟩, rfl⟩)
    refine ⟨x +ᵥ (t • y), hmem, ?_⟩
    simp only [vadd_eq_add, smul_add, smul_smul]

/-- Scaling of relative outradius in the first argument:
$R(c K, L) = c R(K, L)$ for $c > 0$. -/
theorem relativeOutradius_smul_left [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty)
    {c : ℝ} (hc : 0 < c) :
    relativeOutradius (c • K) L = c * relativeOutradius K L := by
  have hcK : (interior ((c • K : ConvexBody E) : Set E)).Nonempty := nonempty_interior_smul hc hK
  rw [relativeOutradius_eq_inv_relativeInradius hcK hL,
    relativeOutradius_eq_inv_relativeInradius hK hL,
    relativeInradius_smul_right hL hK hc, mul_inv, inv_inv]

/-- Scaling of relative outradius in the second argument:
$R(K, c L) = c^{-1} R(K, L)$ for $c > 0$. -/
theorem relativeOutradius_smul_right [Nontrivial E] {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty)
    {c : ℝ} (hc : 0 < c) :
    relativeOutradius K (c • L) = c⁻¹ * relativeOutradius K L := by
  have hcL : (interior ((c • L : ConvexBody E) : Set E)).Nonempty := nonempty_interior_smul hc hL
  rw [relativeOutradius_eq_inv_relativeInradius hK hcL,
    relativeOutradius_eq_inv_relativeInradius hK hL,
    relativeInradius_smul_left hL hK hc, mul_inv]

/-- For any convex body with nonempty interior, $r(K, K) = 1$. -/
theorem relativeInradius_self [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    relativeInradius K K = 1 := by
  refine le_antisymm ?_ ?_
  · exact (relativeInradius_le_relativeOutradius hK hK).trans
      (relativeOutradius_le zero_lt_one (x := 0) (by simp))
  · exact le_relativeInradius hK zero_lt_one (x := 0) (by simp)

/-- For any convex body with nonempty interior, $R(K, K) = 1$. -/
theorem relativeOutradius_self [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    relativeOutradius K K = 1 := by
  rw [relativeOutradius_eq_inv_relativeInradius hK hK, relativeInradius_self hK, inv_one]

/-- For $c > 0$ and any convex body $K$ with nonempty interior, $r(c K, K) = c$. -/
theorem relativeInradius_smul_self [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {c : ℝ} (hc : 0 < c) :
    relativeInradius (c • K) K = c := by
  rw [relativeInradius_smul_left hK hK hc, relativeInradius_self hK, mul_one]

/-- For $c > 0$ and any convex body $K$ with nonempty interior, $R(c K, K) = c$. -/
theorem relativeOutradius_smul_self [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {c : ℝ} (hc : 0 < c) :
    relativeOutradius (c • K) K = c := by
  rw [relativeOutradius_smul_left hK hK hc, relativeOutradius_self hK, mul_one]

section ProperSpaceAttainment

variable [ProperSpace E] [Nontrivial E]

/-- In a proper normed space, the relative inradius is attained: there exists $x \in E$ such that
$x + r(K, L) L \subseteq K$. -/
theorem exists_vadd_smul_le_of_relativeInradius {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    ∃ x : E, x +ᵥ (relativeInradius K L • (L : Set E)) ⊆ (K : Set E) := by
  let r := relativeInradius K L
  have hr_pos : 0 < r := relativeInradius_pos hK hL
  have hseq : ∀ n : ℕ, ∃ t : ℝ, ∃ x : E,
      0 < t ∧ r - (n + 1 : ℝ)⁻¹ < t ∧ t ≤ r ∧
        x +ᵥ (t • (L : Set E)) ⊆ (K : Set E) := fun n ↦ by
    have hlt : r - (n + 1 : ℝ)⁻¹ < relativeInradius K L := by
      have : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      linarith
    obtain ⟨t, ⟨ht, x, hx⟩, htr⟩ := exists_lt_of_lt_csSup (inradiusSet_nonempty hK) hlt
    exact ⟨t, x, ht, htr, le_csSup (inradiusSet_bddAbove hL) ⟨ht, x, hx⟩, hx⟩
  choose t x ht_pos ht_gt ht_le hx_sub using hseq
  have ht_tend : Tendsto t atTop (𝓝 r) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hsub : Tendsto (fun n : ℕ ↦ r - (n + 1 : ℝ)⁻¹) atTop (𝓝 r) := by
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds
      (fun n ↦ (ht_gt n).le) ht_le
  obtain ⟨y₀, hy₀⟩ := L.nonempty
  obtain ⟨M, hM⟩ := K.isBounded.subset_closedBall (0 : E)
  have hx_bdd : ∀ n : ℕ, x n ∈ Metric.closedBall (0 : E) (M + (|r| + 1) * ‖y₀‖) := fun n ↦ by
    have hmem : x n + t n • y₀ ∈ (K : Set E) :=
      hx_sub n (Set.mem_vadd_set.mpr ⟨t n • y₀, ⟨y₀, hy₀, rfl⟩, rfl⟩)
    have h1 : ‖x n + t n • y₀‖ ≤ M := mem_closedBall_zero_iff.mp (hM hmem)
    have ht_abs : |t n| ≤ |r| + 1 := by
      rw [abs_of_pos (ht_pos n), abs_of_pos hr_pos]; linarith [ht_le n]
    rw [mem_closedBall_zero_iff]
    calc ‖x n‖ = ‖(x n + t n • y₀) - t n • y₀‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x n + t n • y₀‖ + ‖t n • y₀‖ := norm_sub_le _ _
      _ = ‖x n + t n • y₀‖ + |t n| * ‖y₀‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ M + (|r| + 1) * ‖y₀‖ :=
        add_le_add h1 (mul_le_mul_of_nonneg_right ht_abs (norm_nonneg y₀))
  obtain ⟨x₀, _, φ, hφ_mono, hx_tend⟩ :=
    (isCompact_closedBall (0 : E) (M + (|r| + 1) * ‖y₀‖)).tendsto_subseq hx_bdd
  refine ⟨x₀, ?_⟩
  rintro z hz
  obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hz
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
  have hlim : Tendsto (fun n ↦ x (φ n) + t (φ n) • y) atTop (𝓝 (x₀ + r • y)) :=
    hx_tend.add ((ht_tend.comp hφ_mono.tendsto_atTop).smul_const y)
  exact K.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦
    hx_sub (φ n) (Set.mem_vadd_set.mpr ⟨t (φ n) • y, ⟨y, hy, rfl⟩, rfl⟩))

/-- In a proper normed space, the relative outradius is attained: there exists $x \in E$ such that
$K \subseteq x + R(K, L) L$. -/
theorem exists_le_vadd_smul_of_relativeOutradius {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    ∃ x : E, (K : Set E) ⊆ x +ᵥ (relativeOutradius K L • (L : Set E)) := by
  obtain ⟨y, hy⟩ := exists_vadd_smul_le_of_relativeInradius hL hK
  have hR_pos : 0 < relativeOutradius K L := relativeOutradius_pos hK hL
  have hr_eq : relativeInradius L K = (relativeOutradius K L)⁻¹ :=
    relativeInradius_eq_inv_relativeOutradius hL hK
  refine ⟨-(relativeOutradius K L • y), fun z hz ↦ ?_⟩
  have hmem : y + (relativeOutradius K L)⁻¹ • z ∈ (L : Set E) := by
    rw [← hr_eq]; exact hy (Set.mem_vadd_set.mpr ⟨_, ⟨z, hz, rfl⟩, rfl⟩)
  refine Set.mem_vadd_set.mpr ⟨relativeOutradius K L • (y + (relativeOutradius K L)⁻¹ • z),
    ⟨_, hmem, rfl⟩, ?_⟩
  rw [vadd_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, neg_add_cancel_left]

/-- Every pair of convex bodies with nonempty interiors in a proper normed space can be placed at
a dilation position by suitable translations (Xi--Leng 2016, Lemma 2.1). -/
theorem exists_vadd_inDilationPosition {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty) :
    ∃ a b : E, InDilationPosition (a +ᵥ K) (b +ᵥ L) := by
  let r := relativeInradius K L
  let R := relativeOutradius K L
  have hr_pos : 0 < r := relativeInradius_pos hK hL
  have hR_pos : 0 < R := relativeOutradius_pos hK hL
  have hrR : r ≤ R := relativeInradius_le_relativeOutradius hK hL
  obtain ⟨x₁, hx₁⟩ := exists_vadd_smul_le_of_relativeInradius hK hL
  obtain ⟨x₂, hx₂⟩ := exists_le_vadd_smul_of_relativeOutradius hK hL
  by_cases hEq : r = R
  · -- When r = R, x₁ + r L ⊆ x₂ + r L forces x₁ = x₂ by boundedness of r L.
    have hxEq : x₁ = x₂ := by
      have hshift : ∀ k : ℕ, ∀ y ∈ (L : Set E),
          (k : ℝ) • (x₁ - x₂) + r • y ∈ r • (L : Set E) := fun k ↦ by
        induction k with
        | zero =>
          intro y hy
          simp only [CharP.cast_eq_zero, zero_smul, zero_add]
          exact ⟨y, hy, rfl⟩
        | succ k ih =>
          intro y hy
          obtain ⟨z, hz, hzEq⟩ := ih y hy
          have hmem : x₁ + r • z ∈ x₂ +ᵥ (R • (L : Set E)) :=
            hx₂ (hx₁ (Set.mem_vadd_set.mpr ⟨r • z, ⟨z, hz, rfl⟩, rfl⟩))
          obtain ⟨w, hw, hwEq⟩ := Set.mem_vadd_set.mp hmem
          have hw' : w ∈ r • (L : Set E) := hEq ▸ hw
          have hstep : (x₁ - x₂) + r • z = w := by
            rw [vadd_eq_add] at hwEq
            exact (eq_sub_of_add_eq' hwEq).symm ▸ by abel
          have hadd : ((k + 1 : ℕ) : ℝ) • (x₁ - x₂) + r • y = (x₁ - x₂) + r • z := by
            push_cast
            dsimp only at hzEq
            rw [add_smul, one_smul]
            calc (k : ℝ) • (x₁ - x₂) + (x₁ - x₂) + r • y
                = (x₁ - x₂) + ((k : ℝ) • (x₁ - x₂) + r • y) := by abel
              _ = (x₁ - x₂) + r • z := by rw [← hzEq]
          rw [hadd, hstep]; exact hw'
      obtain ⟨y₀, hy₀⟩ := L.nonempty
      have hbdd : Bornology.IsBounded (r • (L : Set E)) := by
        simpa using isBounded_vadd_smul (L := L) 0 r
      obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : E)
      by_contra hne
      have hdpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      obtain ⟨k, hk⟩ := exists_nat_gt ((M + ‖r • y₀‖) / ‖x₁ - x₂‖)
      have hmem := hM (hshift k y₀ hy₀)
      rw [mem_closedBall_zero_iff] at hmem
      have hbound : (k : ℝ) * ‖x₁ - x₂‖ - ‖r • y₀‖ ≤ ‖(k : ℝ) • (x₁ - x₂) + r • y₀‖ := by
        have := norm_sub_norm_le ((k : ℝ) • (x₁ - x₂)) (-(r • y₀))
        rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k)] at this
        exact this
      have hk' : M + ‖r • y₀‖ < (k : ℝ) * ‖x₁ - x₂‖ := (div_lt_iff₀ hdpos).mp hk
      linarith
    subst hxEq
    obtain ⟨y₀, hy₀⟩ := L.nonempty
    refine ⟨-(x₁ + r • y₀), -y₀, ?_⟩
    rw [inDilationPosition_def, relativeInradius_vadd_left, relativeInradius_vadd_right,
      relativeOutradius_vadd_right (nonempty_interior_vadd _ hK) hL,
      relativeOutradius_vadd_left _ hK hL]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ConvexBody.coe_vadd]
      exact Set.mem_vadd_set.mpr ⟨x₁ + r • y₀,
        hx₁ (Set.mem_vadd_set.mpr ⟨r • y₀, ⟨y₀, hy₀, rfl⟩, rfl⟩), by simp [vadd_eq_add]⟩
    · rw [ConvexBody.coe_vadd]
      exact Set.mem_vadd_set.mpr ⟨y₀, hy₀, by simp [vadd_eq_add]⟩
    · rintro z hz
      obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hz
      rw [ConvexBody.coe_vadd] at hu ⊢
      obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hu
      refine Set.mem_vadd_set.mpr ⟨x₁ + r • y,
        hx₁ (Set.mem_vadd_set.mpr ⟨r • y, ⟨y, hy, rfl⟩, rfl⟩), ?_⟩
      simp only [vadd_eq_add, smul_add, smul_neg]; abel
    · intro z hz
      rw [ConvexBody.coe_vadd] at hz
      obtain ⟨k, hk, rfl⟩ := Set.mem_vadd_set.mp hz
      obtain ⟨w, hw, hkEq⟩ := Set.mem_vadd_set.mp (hx₂ hk)
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
      refine ⟨-y₀ +ᵥ y, by rw [ConvexBody.coe_vadd]; exact Set.mem_vadd_set.mpr ⟨y, hy, rfl⟩, ?_⟩
      simp only [vadd_eq_add] at hkEq ⊢
      rw [← hkEq]
      change R • (-y₀ + y) = -(x₁ + r • y₀) + (x₁ + R • y)
      rw [← hEq, smul_add, smul_neg]; abel
  · -- When r < R, use the contraction fixed point b₀ = (R - r)⁻¹ • (x₁ - x₂) ∈ L.
    have hrltR : r < R := lt_of_le_of_ne hrR hEq
    have hRr_pos : 0 < R - r := sub_pos.mpr hrltR
    let b₀ : E := (R - r)⁻¹ • (x₁ - x₂)
    let a₀ : E := x₁ + r • b₀
    have hb₀_mem : b₀ ∈ (L : Set E) := by
      obtain ⟨y₀, hy₀⟩ := L.nonempty
      let seq : ℕ → E := fun k ↦ Nat.rec y₀ (fun _ y ↦ R⁻¹ • (x₁ - x₂) + (r / R) • y) k
      have hseq_mem : ∀ k, seq k ∈ (L : Set E) := fun k ↦ by
        induction k with
        | zero => exact hy₀
        | succ k ih =>
          have h1 : x₁ + r • seq k ∈ x₂ +ᵥ (R • (L : Set E)) :=
            hx₂ (hx₁ (Set.mem_vadd_set.mpr ⟨r • seq k, ⟨seq k, ih, rfl⟩, rfl⟩))
          obtain ⟨u, hu, huEq⟩ := Set.mem_vadd_set.mp h1
          obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hu
          have hstep : seq (k + 1) = w := by
            have hmul : R • seq (k + 1) = R • w := by
              change R • (R⁻¹ • (x₁ - x₂) + (r / R) • seq k) = R • w
              rw [smul_add, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, smul_smul,
                mul_div_cancel₀ _ hR_pos.ne']
              rw [vadd_eq_add] at huEq
              exact (eq_sub_of_add_eq' huEq).symm ▸ by abel
            exact smul_right_injective E hR_pos.ne' hmul
          rwa [hstep]
      have hseq_diff : ∀ k, seq k - b₀ = (r / R) ^ k • (y₀ - b₀) := fun k ↦ by
        induction k with
        | zero => simp [seq]
        | succ k ih =>
          have hfix : R⁻¹ • (x₁ - x₂) + (r / R) • b₀ = b₀ := by
            have hmul : R • (R⁻¹ • (x₁ - x₂) + (r / R) • b₀) = R • b₀ := by
              rw [smul_add, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul, smul_smul,
                mul_div_cancel₀ _ hR_pos.ne']
              have : (R - r) • b₀ = x₁ - x₂ := by
                simp only [b₀, smul_smul, mul_inv_cancel₀ hRr_pos.ne', one_smul]
              rw [← this, sub_smul]; abel
            exact smul_right_injective E hR_pos.ne' hmul
          have hsucc : seq (k + 1) = R⁻¹ • (x₁ - x₂) + (r / R) • seq k := rfl
          calc seq (k + 1) - b₀
              = (R⁻¹ • (x₁ - x₂) + (r / R) • seq k) -
                  (R⁻¹ • (x₁ - x₂) + (r / R) • b₀) := by rw [hsucc, hfix]
            _ = (r / R) • (seq k - b₀) := by module
            _ = (r / R) ^ (k + 1) • (y₀ - b₀) := by rw [ih, smul_smul, pow_succ']
      have hseq_tend : Tendsto seq atTop (𝓝 b₀) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hlt1 : r / R < 1 := (div_lt_one hR_pos).mpr hrltR
        have hpow : Tendsto (fun k : ℕ ↦ (r / R) ^ k * ‖y₀ - b₀‖) atTop (𝓝 (0 * ‖y₀ - b₀‖)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr_pos.le hR_pos.le) hlt1).mul_const _
        rw [zero_mul] at hpow
        refine hpow.congr fun k ↦ ?_
        have hnn : 0 ≤ (r / R) ^ k := pow_nonneg (div_nonneg hr_pos.le hR_pos.le) k
        rw [hseq_diff k, norm_smul, Real.norm_of_nonneg hnn]
      exact L.isClosed.mem_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)
    have ha₀_mem : a₀ ∈ (K : Set E) :=
      hx₁ (Set.mem_vadd_set.mpr ⟨r • b₀, ⟨b₀, hb₀_mem, rfl⟩, rfl⟩)
    have ha₀_sub : a₀ - x₂ = R • b₀ := by
      have h1 : (R - r) • b₀ = x₁ - x₂ := by
        simp only [b₀, smul_smul, mul_inv_cancel₀ hRr_pos.ne', one_smul]
      calc a₀ - x₂ = (x₁ - x₂) + r • b₀ := by simp only [a₀]; abel
        _ = (R - r) • b₀ + r • b₀ := by rw [h1]
        _ = R • b₀ := by rw [sub_smul]; abel
    refine ⟨-a₀, -b₀, ?_⟩
    rw [inDilationPosition_def, relativeInradius_vadd_left, relativeInradius_vadd_right,
      relativeOutradius_vadd_right (nonempty_interior_vadd _ hK) hL,
      relativeOutradius_vadd_left _ hK hL]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ConvexBody.coe_vadd]
      exact Set.mem_vadd_set.mpr ⟨a₀, ha₀_mem, by simp [vadd_eq_add]⟩
    · rw [ConvexBody.coe_vadd]
      exact Set.mem_vadd_set.mpr ⟨b₀, hb₀_mem, by simp [vadd_eq_add]⟩
    · rintro z hz
      obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hz
      rw [ConvexBody.coe_vadd] at hu ⊢
      obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hu
      refine Set.mem_vadd_set.mpr ⟨x₁ + r • y,
        hx₁ (Set.mem_vadd_set.mpr ⟨r • y, ⟨y, hy, rfl⟩, rfl⟩), ?_⟩
      simp only [vadd_eq_add, a₀, smul_add, smul_neg]; abel
    · intro z hz
      rw [ConvexBody.coe_vadd] at hz
      obtain ⟨k, hk, rfl⟩ := Set.mem_vadd_set.mp hz
      obtain ⟨w, hw, hkEq⟩ := Set.mem_vadd_set.mp (hx₂ hk)
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hw
      refine ⟨-b₀ +ᵥ y, by rw [ConvexBody.coe_vadd]; exact Set.mem_vadd_set.mpr ⟨y, hy, rfl⟩, ?_⟩
      simp only [vadd_eq_add] at hkEq ⊢
      rw [← hkEq, smul_add, smul_neg, ← ha₀_sub]; abel

/-- Two origin-symmetric convex bodies with nonempty interiors are already at a
dilation position. -/
theorem inDilationPosition_of_isOriginSymmetric {K L : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) (hL : (interior (L : Set E)).Nonempty)
    (hKsym : K.IsOriginSymmetric) (hLsym : L.IsOriginSymmetric) :
    InDilationPosition K L := by
  obtain ⟨x₁, hx₁⟩ := exists_vadd_smul_le_of_relativeInradius hK hL
  obtain ⟨x₂, hx₂⟩ := exists_le_vadd_smul_of_relativeOutradius hK hL
  refine ⟨hKsym.zero_mem, hLsym.zero_mem, ?_, ?_⟩
  · rintro z hz
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hz
    have hpos : x₁ + relativeInradius K L • y ∈ (K : Set E) :=
      hx₁ (Set.mem_vadd_set.mpr ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    have hneg : x₁ + relativeInradius K L • (-y) ∈ (K : Set E) :=
      hx₁ (Set.mem_vadd_set.mpr ⟨_, ⟨-y, hLsym.neg_mem hy, rfl⟩, rfl⟩)
    have hneg' : -(x₁ + relativeInradius K L • (-y)) ∈ (K : Set E) := hKsym.neg_mem hneg
    have hmid := K.convex hpos hneg' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hmid using 1
    simp only [smul_neg, neg_add, neg_neg, smul_add, smul_smul]
    module
  · intro z hz
    have hpos : z ∈ x₂ +ᵥ (relativeOutradius K L • (L : Set E)) := hx₂ hz
    have hneg : -z ∈ x₂ +ᵥ (relativeOutradius K L • (L : Set E)) := hx₂ (hKsym.neg_mem hz)
    obtain ⟨w₁, hw₁, hz₁⟩ := Set.mem_vadd_set.mp hpos
    obtain ⟨y₁, hy₁, rfl⟩ := Set.mem_smul_set.mp hw₁
    obtain ⟨w₂, hw₂, hz₂⟩ := Set.mem_vadd_set.mp hneg
    obtain ⟨y₂, hy₂, rfl⟩ := Set.mem_smul_set.mp hw₂
    have hmid : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • (-y₂) ∈ (L : Set E) :=
      L.convex hy₁ (hLsym.neg_mem hy₂) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨(1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • (-y₂), hmid, ?_⟩
    rw [vadd_eq_add] at hz₁ hz₂
    have hsum : relativeOutradius K L • y₁ + relativeOutradius K L • (-y₂) = (2 : ℝ) • z := by
      rw [smul_neg]
      have h1 : relativeOutradius K L • y₁ = z - x₂ := eq_sub_of_add_eq' hz₁
      have h2 : relativeOutradius K L • y₂ = -z - x₂ := eq_sub_of_add_eq' hz₂
      rw [h1, h2, two_smul]; abel
    calc relativeOutradius K L • ((1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • (-y₂))
        = (1 / 2 : ℝ) • (relativeOutradius K L • y₁ + relativeOutradius K L • (-y₂)) := by module
      _ = (1 / 2 : ℝ) • ((2 : ℝ) • z) := by rw [hsum]
      _ = z := by rw [smul_smul]; norm_num

end ProperSpaceAttainment

end RelativeRadiiNormed

/-- Explicit non-vacuity witness: for any $c > 0$, the dilated planar unit disk $c B^2$ and $B^2$
are in dilation position with $r(c B^2, B^2) = R(c B^2, B^2) = c$. -/
theorem inDilationPosition_smul_unitBall_fin_two {c : ℝ} (hc : 0 < c) :
    InDilationPosition (c • closedUnitBall (EuclideanSpace ℝ (Fin 2)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 2))) ∧
      relativeInradius (c • closedUnitBall (EuclideanSpace ℝ (Fin 2)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 2))) = c ∧
      relativeOutradius (c • closedUnitBall (EuclideanSpace ℝ (Fin 2)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 2))) = c := by
  let B := closedUnitBall (EuclideanSpace ℝ (Fin 2))
  have hB : (interior (B : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    interior_closedUnitBall_nonempty
  have hr : relativeInradius (c • B) B = c :=
    relativeInradius_smul_self hB hc
  have hR : relativeOutradius (c • B) B = c :=
    relativeOutradius_smul_self hB hc
  refine ⟨?_, hr, hR⟩
  rw [inDilationPosition_def, hr, hR, ConvexBody.coe_smul]
  have h0B : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (B : Set _) := by
    rw [coe_closedUnitBall]; simp
  exact ⟨⟨0, h0B, smul_zero c⟩, h0B, Subset.rfl, Subset.rfl⟩

end ConvexBody

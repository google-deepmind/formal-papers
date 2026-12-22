module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Topology.MetricSpace.Length

/-!
# Induced Length Metrics on Subsets and Hausdorff Measure Compatibility

This module develops the intrinsic induced length distance `GromovHausdorff.inducedLengthEDist` and
`GromovHausdorff.inducedLengthDist` on subsets of pseudometric spaces, the canonical carrier
`GromovHausdorff.WithInducedLength`, local isometry on convex balls, homeomorphism and open
embedding properties on open subsets of real normed spaces, pushforward compatibility with Euclidean
Hausdorff measure `μHE[n]` and Lebesgue volume, and bi-Lipschitz preimage measure bounds.

## Main declarations

- `GromovHausdorff.inducedLengthEDist`, `GromovHausdorff.inducedLengthDist`,
  `GromovHausdorff.WithInducedLength`, `GromovHausdorff.pseudoMetricSpaceInducedLength`: induced
  length distances on subsets and canonical metric and length-space instances.
- `GromovHausdorff.inducedLengthDist_eq_dist_of_segment_subset`,
  `GromovHausdorff.inducedLengthDist_eq_dist_of_ball_subset`,
  `GromovHausdorff.WithInducedLength.dist_eq_of_ball_subset`: agreement with the ambient metric on
  segments and balls contained in `U`.
- `GromovHausdorff.WithInducedLength.homeomorphSubtype`,
  `GromovHausdorff.WithInducedLength.isOpenEmbedding_val`,
  `GromovHausdorff.WithInducedLength.measurable_val`: homeomorphism onto `↥U`, open embedding, and
  measurability for open subsets of real normed spaces.
- `GromovHausdorff.WithInducedLength.map_euclideanHausdorffMeasure_val`,
  `GromovHausdorff.WithInducedLength.map_euclideanHausdorffMeasure_val_euclidean`: pushforward
  identity `(μHE[n]).map (Subtype.val ∘ toSubtype U) = volume.restrict U` on open Euclidean sets.
- `GromovHausdorff.WithInducedLength.euclideanHausdorffMeasure_preimage_biLipschitz_bounds`:
  bi-Lipschitz preimage Hausdorff measure sandwich against Euclidean volume on open sets.
- `GromovHausdorff.inducedLengthDist_Icc_eq_dist`,
  `GromovHausdorff.inducedLengthEDist_compl_zero_eq_top`: positive and negative witnesses.

## References

* Conghan Dong, Antoine Song, *Stability of Euclidean 3-space for the positive mass theorem*,
  arXiv:2302.07414 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace GromovHausdorff

section InducedLength

/-- Extended length distance on $U \subseteq X$ via curves staying inside $U$. -/
noncomputable def inducedLengthEDist {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y : U) :
    ℝ≥0∞ :=
  ⨅ (γ : ℝ → X) (_ : TauCeti.IsCurveJoining γ x.val y.val) (_ : MapsTo γ (Icc 0 1) U),
    eVariationOn γ (Icc 0 1)

lemma inducedLengthEDist_def {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y : U) :
    inducedLengthEDist U x y =
      ⨅ (γ : ℝ → X) (_ : TauCeti.IsCurveJoining γ x.val y.val) (_ : MapsTo γ (Icc 0 1) U),
        eVariationOn γ (Icc 0 1) := rfl

/-- Real-valued induced length distance on $U \subseteq X$. -/
noncomputable def inducedLengthDist {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y : U) : ℝ :=
  (inducedLengthEDist U x y).toReal

lemma inducedLengthDist_def {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y : U) :
    inducedLengthDist U x y = (inducedLengthEDist U x y).toReal := rfl

/-- The ambient extended distance is bounded above by `inducedLengthEDist`. -/
lemma edist_le_inducedLengthEDist {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y : U) :
    edist x y ≤ inducedLengthEDist U x y :=
  le_iInf fun _ ↦ le_iInf fun hγ ↦ le_iInf fun _ ↦ hγ.edist_le

/-- When finite, ambient real distance is bounded above by `inducedLengthDist`. -/
lemma dist_le_inducedLengthDist {X : Type*} [PseudoMetricSpace X] {U : Set X} {x y : U}
    (hfin : inducedLengthEDist U x y ≠ ⊤) : dist x y ≤ inducedLengthDist U x y := by
  have hle := ENNReal.toReal_mono hfin (edist_le_inducedLengthEDist U x y)
  rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ← inducedLengthDist_def] at hle

@[simp, grind =]
lemma inducedLengthEDist_self {X : Type*} [PseudoMetricSpace X] (U : Set X) (x : U) :
    inducedLengthEDist U x x = 0 := by
  refine le_antisymm (iInf₂_le_of_le (fun _ : ℝ ↦ x.val) ⟨continuousOn_const, rfl, rfl⟩
    (iInf_le_of_le (fun _ _ ↦ x.property) ?_)) bot_le
  rw [eVariationOn.constant_on]; rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl

@[simp, grind =]
lemma inducedLengthDist_self {X : Type*} [PseudoMetricSpace X] (U : Set X) (x : U) :
    inducedLengthDist U x x = 0 := by simp [inducedLengthDist_def]

private lemma inducedLengthEDist_symm_le {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y : U) :
    inducedLengthEDist U x y ≤ inducedLengthEDist U y x := by
  refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hm ↦ ?_
  let φ : ℝ → ℝ := fun t ↦ 1 - t
  have hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 1) := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hφ_img : φ '' Icc 0 1 = Icc 0 1 := hφ_maps.image_subset.antisymm fun t ht ↦
    ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by dsimp only [φ]; ring⟩
  have hjoin : TauCeti.IsCurveJoining (γ ∘ φ) x.val y.val :=
    ⟨hγ.continuousOn.comp (by fun_prop : Continuous φ).continuousOn hφ_maps,
      by simpa [φ] using hγ.target, by simpa [φ] using hγ.source⟩
  refine iInf₂_le_of_le (γ ∘ φ) hjoin (iInf_le_of_le (hm.comp hφ_maps) ?_)
  rw [eVariationOn.comp_eq_of_antitoneOn γ φ (fun s _ t _ hst ↦ by dsimp only [φ]; linarith),
    hφ_img]

/-- Symmetry of `inducedLengthEDist`. -/
lemma inducedLengthEDist_symm {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y : U) :
    inducedLengthEDist U x y = inducedLengthEDist U y x :=
  le_antisymm (inducedLengthEDist_symm_le U x y) (inducedLengthEDist_symm_le U y x)

/-- Symmetry of `inducedLengthDist`. -/
lemma inducedLengthDist_symm {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y : U) :
    inducedLengthDist U x y = inducedLengthDist U y x := by
  rw [inducedLengthDist_def, inducedLengthDist_def, inducedLengthEDist_symm]

/-- Triangle inequality for `inducedLengthEDist`. -/
theorem inducedLengthEDist_triangle {X : Type*} [PseudoMetricSpace X] (U : Set X) (x y z : U) :
    inducedLengthEDist U x z ≤ inducedLengthEDist U x y + inducedLengthEDist U y z := by
  by_cases hxy : inducedLengthEDist U x y = ⊤; · simp [hxy]
  by_cases hyz : inducedLengthEDist U y z = ⊤; · simp [hyz]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofNat_ne_top
  have hlt1 := ENNReal.lt_add_right hxy hhalf.ne'
  have hlt2 := ENNReal.lt_add_right hyz hhalf.ne'
  simp only [inducedLengthEDist_def, iInf_lt_iff] at hlt1 hlt2
  obtain ⟨γ₁, hγ₁, hm₁, hv₁⟩ := hlt1
  obtain ⟨γ₂, hγ₂, hm₂, hv₂⟩ := hlt2
  let φ₁ : ℝ → ℝ := fun t ↦ 2 * t
  let φ₂ : ℝ → ℝ := fun t ↦ 2 * t - 1
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (φ₁ t) else γ₂ (φ₂ t)
  have hm₁' : MapsTo φ₁ (Icc 0 (1 / 2)) (Icc 0 1) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm₂' : MapsTo φ₂ (Icc (1 / 2) 1) (Icc 0 1) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heq₁ : EqOn γ (γ₁ ∘ φ₁) (Icc 0 (1 / 2)) := fun t ht ↦ by
    dsimp only [γ, Function.comp_apply]; split_ifs with h; exacts [rfl, False.elim (h ht.2)]
  have heq₂ : EqOn γ (γ₂ ∘ φ₂) (Icc (1 / 2) 1) := fun t ht ↦ by
    dsimp only [γ, Function.comp_apply]; split_ifs with hle
    · rw [le_antisymm hle ht.1, show φ₁ (1 / 2) = 1 by norm_num [φ₁],
        show φ₂ (1 / 2) = 0 by norm_num [φ₂], hγ₁.target, hγ₂.source]
    · rfl
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hcont : ContinuousOn γ (Icc 0 1) := by
    rw [hunion, continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    exact ⟨(hγ₁.continuousOn.comp (by fun_prop : Continuous φ₁).continuousOn hm₁').congr heq₁,
      (hγ₂.continuousOn.comp (by fun_prop : Continuous φ₂).continuousOn hm₂').congr heq₂⟩
  have hjoin : TauCeti.IsCurveJoining γ x.val z.val :=
    ⟨hcont, (heq₁ ⟨le_rfl, by norm_num⟩).trans (by simp [φ₁, hγ₁.source]),
      (heq₂ ⟨by norm_num, le_rfl⟩).trans
        (by dsimp only [Function.comp_apply, φ₂]; norm_num; exact hγ₂.target)⟩
  have hmγ : MapsTo γ (Icc 0 1) U := fun t ht ↦ by
    dsimp only [γ]; split_ifs with hle
    exacts [hm₁ (hm₁' ⟨ht.1, hle⟩), hm₂ (hm₂' ⟨le_of_not_ge hle, ht.2⟩)]
  have hvar₁ : eVariationOn γ (Icc 0 (1 / 2)) = eVariationOn γ₁ (Icc 0 1) := by
    have himg : φ₁ '' Icc 0 (1 / 2) = Icc 0 1 := hm₁'.image_subset.antisymm fun s hs ↦
      ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by dsimp only [φ₁]; ring⟩
    rw [eVariationOn.congr heq₁,
      eVariationOn.comp_eq_of_monotoneOn γ₁ φ₁ (fun _ _ _ _ h ↦ by dsimp only [φ₁]; linarith), himg]
  have hvar₂ : eVariationOn γ (Icc (1 / 2) 1) = eVariationOn γ₂ (Icc 0 1) := by
    have himg : φ₂ '' Icc (1 / 2) 1 = Icc 0 1 := hm₂'.image_subset.antisymm fun s hs ↦
      ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, by dsimp only [φ₂]; ring⟩
    rw [eVariationOn.congr heq₂,
      eVariationOn.comp_eq_of_monotoneOn γ₂ φ₂ (fun _ _ _ _ h ↦ by dsimp only [φ₂]; linarith), himg]
  have hg1 : IsGreatest (Icc (0 : ℝ) (1 / 2)) (1 / 2) := ⟨⟨by norm_num, le_rfl⟩, fun _ h ↦ h.2⟩
  have hl2 : IsLeast (Icc (1 / 2 : ℝ) 1) (1 / 2) := ⟨⟨le_rfl, by norm_num⟩, fun _ h ↦ h.1⟩
  have hvar : eVariationOn γ (Icc 0 1) = eVariationOn γ₁ (Icc 0 1) + eVariationOn γ₂ (Icc 0 1) := by
    conv_lhs => rw [hunion, eVariationOn.union γ hg1 hl2, hvar₁, hvar₂]
  calc
    inducedLengthEDist U x z ≤ eVariationOn γ (Icc 0 1) := iInf₂_le_of_le γ hjoin (iInf_le _ hmγ)
    _ ≤ (inducedLengthEDist U x y + (ε : ℝ≥0∞) / 2) +
          (inducedLengthEDist U y z + (ε : ℝ≥0∞) / 2) := hvar ▸ add_le_add hv₁.le hv₂.le
    _ = inducedLengthEDist U x y + inducedLengthEDist U y z + ε := by
        rw [add_assoc, add_left_comm ((ε : ℝ≥0∞) / 2), add_assoc, ENNReal.add_halves]

/-- Triangle inequality for finite-valued `inducedLengthDist`. -/
lemma inducedLengthDist_triangle {X : Type*} [PseudoMetricSpace X] {U : Set X} {x y z : U}
    (hxy : inducedLengthEDist U x y ≠ ⊤) (hyz : inducedLengthEDist U y z ≠ ⊤) :
    inducedLengthDist U x z ≤ inducedLengthDist U x y + inducedLengthDist U y z := by
  rw [inducedLengthDist_def, inducedLengthDist_def, inducedLengthDist_def,
    ← ENNReal.toReal_add hxy hyz]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hxy, hyz⟩) (inducedLengthEDist_triangle U x y z)

/-- Enlarging $U \subseteq V$ decreases (or preserves) `inducedLengthEDist`. -/
lemma inducedLengthEDist_mono {X : Type*} [PseudoMetricSpace X] {U V : Set X} (hUV : U ⊆ V)
    (x y : U) : inducedLengthEDist V ⟨x.val, hUV x.property⟩ ⟨y.val, hUV y.property⟩ ≤
      inducedLengthEDist U x y :=
  le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hm ↦
    iInf₂_le_of_le γ hγ (iInf_le _ (hm.mono_right hUV))

/-- In a real seminormed space, if $[x, y] \subseteq U$, `inducedLengthEDist` equals `edist`. -/
theorem inducedLengthEDist_eq_edist_of_segment_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {x y : U} (hseg : segment ℝ x.val y.val ⊆ U) :
    inducedLengthEDist U x y = edist x y := by
  have hgeo := TauCeti.isGeodesicSegment_lineMap x.val y.val
  have hm : MapsTo (AffineMap.lineMap x.val y.val) (Icc (0 : ℝ) 1) U := by
    rwa [mapsTo_iff_image_subset, ← segment_eq_image_lineMap]
  exact le_antisymm (hgeo.eVariationOn_eq ▸ iInf₂_le_of_le _ hgeo.isCurveJoining (iInf_le _ hm))
    (edist_le_inducedLengthEDist U x y)

/-- Real-valued form of `inducedLengthEDist_eq_edist_of_segment_subset`. -/
theorem inducedLengthDist_eq_dist_of_segment_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {x y : U} (hseg : segment ℝ x.val y.val ⊆ U) :
    inducedLengthDist U x y = dist x y := by
  rw [inducedLengthDist_def, inducedLengthEDist_eq_edist_of_segment_subset hseg, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]

/-- On any ball $B(y, r) \subseteq U$ in a real seminormed space, `inducedLengthDist` agrees with
the ambient distance. -/
theorem inducedLengthDist_eq_dist_of_ball_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {y : E} {r : ℝ} (hball : ball y r ⊆ U)
    {x₁ x₂ : U} (hx₁ : x₁.val ∈ ball y r) (hx₂ : x₂.val ∈ ball y r) :
    inducedLengthDist U x₁ x₂ = dist x₁ x₂ :=
  inducedLengthDist_eq_dist_of_segment_subset
    (((convex_ball y r).segment_subset hx₁ hx₂).trans hball)

/-- Lipschitz functoriality of `inducedLengthEDist`. -/
theorem inducedLengthEDist_le_mul_of_lipschitzOn {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {U : Set X} {V : Set Y} {f : X → Y} {K : ℝ≥0}
    (hmaps : MapsTo f U V) (hf : LipschitzOnWith K f U) (x y : U) :
    inducedLengthEDist V ⟨f x.val, hmaps x.property⟩ ⟨f y.val, hmaps y.property⟩ ≤
      (K : ℝ≥0∞) * inducedLengthEDist U x y := by
  by_cases hK : K = 0
  · subst hK
    have hed : edist (f x.val) (f y.val) = 0 :=
      le_antisymm (by simpa using hf x.property y.property) bot_le
    let σ : ℝ → Y := fun t ↦ if t ≤ 0 then f x.val else f y.val
    have hlip0 : LipschitzWith 0 σ := fun s t ↦ by
      simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero, σ]
      split_ifs <;> simp [hed, edist_comm]
    have hjoin : TauCeti.IsCurveJoining σ (f x.val) (f y.val) :=
      ⟨hlip0.continuous.continuousOn, by simp [σ],
        by dsimp only [σ]; split_ifs with h; exacts [False.elim (by linarith), rfl]⟩
    have hmσ : MapsTo σ (Icc 0 1) V := fun t _ ↦ by
      dsimp only [σ]; split_ifs; exacts [hmaps x.property, hmaps y.property]
    have hvar0 : eVariationOn σ (Icc 0 1) = 0 :=
      (eVariationOn.eq_zero_iff σ).2 fun s _ t _ ↦ by simpa using hlip0 s t
    exact (iInf₂_le_of_le σ hjoin (iInf_le _ hmσ)).trans (by simp [hvar0])
  · by_cases htop : inducedLengthEDist U x y = ⊤
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hK)]; exact le_top
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / K
      have hlt := ENNReal.lt_add_right (b := δ) htop
        (ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' (ENNReal.coe_ne_top (r := K))).ne'
      simp only [inducedLengthEDist_def, iInf_lt_iff] at hlt
      obtain ⟨γ, hγ, hm, hv⟩ := hlt
      have hjoin : TauCeti.IsCurveJoining (f ∘ γ) (f x.val) (f y.val) :=
        ⟨hf.continuousOn.comp hγ.continuousOn hm, congrArg f hγ.source, congrArg f hγ.target⟩
      calc
        inducedLengthEDist V ⟨f x.val, hmaps x.property⟩ ⟨f y.val, hmaps y.property⟩
          ≤ eVariationOn (f ∘ γ) (Icc 0 1) :=
            iInf₂_le_of_le (f ∘ γ) hjoin (iInf_le _ (hmaps.comp hm))
        _ ≤ (K : ℝ≥0∞) * (inducedLengthEDist U x y + δ) :=
              (hf.comp_eVariationOn_le hm).trans (mul_le_mul_of_nonneg_left hv.le bot_le)
        _ = (K : ℝ≥0∞) * inducedLengthEDist U x y + ε := by
              rw [mul_add, ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hK) ENNReal.coe_ne_top]

/-- Type synonym for a subset $U \subseteq X$ equipped with its induced length metric. -/
def WithInducedLength {X : Type*} (U : Set X) : Type _ := ↥U

/-- Canonical equivalence from `WithInducedLength U` to `↥U`. -/
def WithInducedLength.toSubtype {X : Type*} (U : Set X) : WithInducedLength U ≃ ↥U := Equiv.refl _

/-- Canonical equivalence from `↥U` to `WithInducedLength U`. -/
def WithInducedLength.ofSubtype {X : Type*} (U : Set X) : ↥U ≃ WithInducedLength U := Equiv.refl _

@[simp, grind =]
lemma WithInducedLength.toSubtype_ofSubtype {X : Type*} (U : Set X) (x : ↥U) :
    WithInducedLength.toSubtype U (WithInducedLength.ofSubtype U x) = x := rfl

@[simp, grind =]
lemma WithInducedLength.ofSubtype_toSubtype {X : Type*} (U : Set X) (x : WithInducedLength U) :
    WithInducedLength.ofSubtype U (WithInducedLength.toSubtype U x) = x := rfl

/-- `PseudoMetricSpace` structure on `WithInducedLength U` when `inducedLengthEDist` is finite. -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceInducedLength {X : Type*} [PseudoMetricSpace X] (U : Set X)
    (hfin : ∀ x y : U, inducedLengthEDist U x y ≠ ⊤) :
    PseudoMetricSpace (WithInducedLength U) where
  dist x y := inducedLengthDist U (WithInducedLength.toSubtype U x)
    (WithInducedLength.toSubtype U y)
  dist_self x := inducedLengthDist_self U (WithInducedLength.toSubtype U x)
  dist_comm x y := inducedLengthDist_symm U (WithInducedLength.toSubtype U x)
    (WithInducedLength.toSubtype U y)
  dist_triangle _ _ _ := inducedLengthDist_triangle (hfin _ _) (hfin _ _)

noncomputable instance instPseudoMetricSpaceWithInducedLength {X : Type*} [PseudoMetricSpace X]
    (U : Set X) [hfin : Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    PseudoMetricSpace (WithInducedLength U) :=
  pseudoMetricSpaceInducedLength U hfin.out

@[simp, grind =]
lemma WithInducedLength.dist_eq {X : Type*} [PseudoMetricSpace X] (U : Set X)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] (x y : WithInducedLength U) :
    dist x y = inducedLengthDist U (WithInducedLength.toSubtype U x)
      (WithInducedLength.toSubtype U y) := rfl

/-- Agreement of `edist` on `WithInducedLength U` with `inducedLengthEDist U`. -/
lemma WithInducedLength.edist_eq {X : Type*} [PseudoMetricSpace X] (U : Set X)
    [hfin : Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] (x y : WithInducedLength U) :
    edist x y = inducedLengthEDist U (WithInducedLength.toSubtype U x)
      (WithInducedLength.toSubtype U y) := by
  rw [edist_dist, WithInducedLength.dist_eq, inducedLengthDist_def,
    ENNReal.ofReal_toReal (hfin.out _ _)]

noncomputable instance instMetricSpaceWithInducedLength {X : Type*} [MetricSpace X]
    (U : Set X) [hfin : Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    MetricSpace (WithInducedLength U) where
  eq_of_dist_eq_zero hxy := (WithInducedLength.toSubtype U).injective
    (dist_le_zero.1 (hxy ▸ dist_le_inducedLengthDist (hfin.out _ _)))

noncomputable instance instMeasurableSpaceWithInducedLength {X : Type*} [PseudoMetricSpace X]
    (U : Set X) [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    MeasurableSpace (WithInducedLength U) :=
  borel _

instance instBorelSpaceWithInducedLength {X : Type*} [PseudoMetricSpace X]
    (U : Set X) [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    BorelSpace (WithInducedLength U) :=
  ⟨rfl⟩

instance instIsLengthSpaceWithInducedLength {X : Type*} [PseudoMetricSpace X] (U : Set X)
    [hfin : Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    TauCeti.IsLengthSpace (WithInducedLength U) := by
  refine TauCeti.IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc ↦ ?_
  rw [WithInducedLength.edist_eq] at hc; simp only [inducedLengthEDist_def, iInf_lt_iff] at hc
  obtain ⟨γ, hγ, hm, hlen⟩ := hc
  have hBV : BoundedVariationOn γ (Icc 0 1) := (hlen.trans_le le_top).ne
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  let γ' : ℝ → WithInducedLength U := fun t ↦ WithInducedLength.ofSubtype U
    ⟨γ (clamp t), hm ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hseg_le : ∀ {a b : ℝ}, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
      edist (γ' a) (γ' b) ≤ eVariationOn γ (Icc 0 1 ∩ Icc a b) := fun {a b} ha hb hab ↦ by
    let φ : ℝ → ℝ := fun t ↦ (b - a) * t + a
    have hφ_maps : MapsTo φ (Icc 0 1) (Icc a b) := fun t ht ↦
      ⟨by dsimp only [φ]; nlinarith [ht.1], by dsimp only [φ]; nlinarith [ht.2]⟩
    have hφ_img : φ '' Icc 0 1 = Icc a b := hφ_maps.image_subset.antisymm <| by
      simpa [φ] using intermediate_value_Icc zero_le_one (by fun_prop : Continuous φ).continuousOn
    have hjoin : TauCeti.IsCurveJoining (γ ∘ φ) (γ a) (γ b) :=
      ⟨(hγ.continuousOn.mono (Icc_subset_Icc ha.1 hb.2)).comp
        (by fun_prop : Continuous φ).continuousOn hφ_maps,
        congrArg γ (by dsimp only [φ]; ring), congrArg γ (by dsimp only [φ]; ring)⟩
    rw [WithInducedLength.edist_eq]
    simp only [γ', WithInducedLength.toSubtype_ofSubtype, clamp, min_eq_right ha.2,
      max_eq_right ha.1, min_eq_right hb.2, max_eq_right hb.1]
    have hle : inducedLengthEDist U ⟨γ a, hm ha⟩ ⟨γ b, hm hb⟩ ≤
        eVariationOn (γ ∘ φ) (Icc 0 1) := iInf₂_le_of_le (γ ∘ φ) hjoin
      (iInf_le _ ((hm.mono_left (Icc_subset_Icc ha.1 hb.2)).comp hφ_maps))
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ
      (fun s _ t _ hst ↦ by dsimp only [φ]; nlinarith), hφ_img] at hle
    rwa [inter_eq_right.2 (Icc_subset_Icc ha.1 hb.2)]
  have hcont : ContinuousOn γ' (Icc 0 1) := fun t₀ ht₀ ↦ EMetric.tendsto_nhds.2 fun ε hε ↦ by
    have hsum : Tendsto (fun t ↦ eVariationOn γ (Icc 0 1 ∩ Icc t t₀) +
        eVariationOn γ (Icc 0 1 ∩ Icc t₀ t)) (𝓝[Icc 0 1] t₀) (𝓝 0) := by
      simpa using (hBV.tendsto_eVariationOn_Icc_zero_left
        ((hγ.continuousOn t₀ ht₀).mono inter_subset_left)).add
        (hBV.tendsto_eVariationOn_Icc_zero_right ((hγ.continuousOn t₀ ht₀).mono inter_subset_left))
    filter_upwards [self_mem_nhdsWithin, hsum.eventually (gt_mem_nhds hε)] with t ht hlt
    rcases le_total t t₀ with htt₀ | ht₀t
    · exact (hseg_le ht ht₀ htt₀).trans_lt (le_self_add.trans_lt hlt)
    · rw [edist_comm]; exact (hseg_le ht₀ ht ht₀t).trans_lt (le_add_self.trans_lt hlt)
  refine ⟨γ', ⟨hcont, (WithInducedLength.toSubtype U).injective (by simp [γ', clamp, hγ.source]),
    (WithInducedLength.toSubtype U).injective (by simp [γ', clamp, hγ.target])⟩,
    (iSup_le fun ⟨n, u, hu, u_mem⟩ ↦ ?_).trans_lt hlen⟩
  calc
    ∑ i ∈ Finset.range n, edist (γ' (u (i + 1))) (γ' (u i))
      ≤ ∑ i ∈ Finset.range n, eVariationOn γ (Icc 0 1 ∩ Icc (u i) (u (i + 1))) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [edist_comm]; exact hseg_le (u_mem i) (u_mem (i + 1)) (hu (Nat.le_succ i))
    _ ≤ eVariationOn γ (Icc 0 1) := (eVariationOn.sum γ hu fun i _ _ ↦ u_mem i).trans_le
        (eVariationOn.mono γ inter_subset_left)

/-- On any ball $B(y, r) \subseteq U$ in a real seminormed space, the metric of
`WithInducedLength U` agrees with the ambient metric. -/
theorem WithInducedLength.dist_eq_of_ball_subset {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)]
    {y : E} {r : ℝ} (hball : ball y r ⊆ U) {x₁ x₂ : WithInducedLength U}
    (hx₁ : (WithInducedLength.toSubtype U x₁).val ∈ ball y r)
    (hx₂ : (WithInducedLength.toSubtype U x₂).val ∈ ball y r) :
    dist x₁ x₂ =
      dist (WithInducedLength.toSubtype U x₁).val (WithInducedLength.toSubtype U x₂).val :=
  inducedLengthDist_eq_dist_of_ball_subset hball hx₁ hx₂

/-- `WithInducedLength.toSubtype U` is $1$-Lipschitz. -/
lemma WithInducedLength.lipschitzWith_one_toSubtype {X : Type*} [PseudoMetricSpace X] (U : Set X)
    [hfin : Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    LipschitzWith 1 (WithInducedLength.toSubtype U) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, WithInducedLength.dist_eq] using
      dist_le_inducedLengthDist (hfin.out (WithInducedLength.toSubtype U x)
        (WithInducedLength.toSubtype U y))

/-- Continuity of `WithInducedLength.toSubtype U`. -/
lemma WithInducedLength.toSubtype_continuous {X : Type*} [PseudoMetricSpace X] (U : Set X)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    Continuous (WithInducedLength.toSubtype U) :=
  (WithInducedLength.lipschitzWith_one_toSubtype U).continuous

/-- Measurability of `Subtype.val ∘ WithInducedLength.toSubtype U`. -/
theorem WithInducedLength.measurable_val {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (U : Set X)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    Measurable (Subtype.val ∘ WithInducedLength.toSubtype U) :=
  (continuous_subtypeVal.comp (WithInducedLength.toSubtype_continuous U)).measurable

/-- When $U$ is open in a real seminormed space, `WithInducedLength.ofSubtype U` is continuous. -/
lemma WithInducedLength.ofSubtype_continuous_of_isOpen {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    Continuous (WithInducedLength.ofSubtype U) :=
  Metric.continuous_iff.2 fun x₀ ε hε ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀.val x₀.property
    refine ⟨min ε r, lt_min hε hr, fun x hx ↦ ?_⟩
    have hx_ball : x.val ∈ ball x₀.val r := mem_ball.2 (hx.trans_le (min_le_right _ _))
    rw [WithInducedLength.dist_eq, WithInducedLength.toSubtype_ofSubtype,
      WithInducedLength.toSubtype_ofSubtype,
      inducedLengthDist_eq_dist_of_ball_subset hball hx_ball (mem_ball_self hr)]
    exact hx.trans_le (min_le_left _ _)

/-- Canonical homeomorphism `WithInducedLength U ≃ₜ ↥U` for an open subset $U$ of a real
seminormed space. -/
noncomputable def WithInducedLength.homeomorphSubtype {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    WithInducedLength U ≃ₜ ↥U where
  toEquiv := WithInducedLength.toSubtype U
  continuous_toFun := WithInducedLength.toSubtype_continuous U
  continuous_invFun := WithInducedLength.ofSubtype_continuous_of_isOpen hU

@[simp]
lemma WithInducedLength.homeomorphSubtype_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] (x : WithInducedLength U) :
    WithInducedLength.homeomorphSubtype hU x = WithInducedLength.toSubtype U x := rfl

@[simp]
lemma WithInducedLength.homeomorphSubtype_symm_apply {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] (x : ↥U) :
    (WithInducedLength.homeomorphSubtype hU).symm x = WithInducedLength.ofSubtype U x := rfl

/-- When $U$ is open in a real seminormed space, `Subtype.val ∘ WithInducedLength.toSubtype U` is an
open embedding. -/
theorem WithInducedLength.isOpenEmbedding_val {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    Topology.IsOpenEmbedding (Subtype.val ∘ WithInducedLength.toSubtype U) :=
  hU.isOpenEmbedding_subtypeVal.comp (WithInducedLength.homeomorphSubtype hU).isOpenEmbedding

private lemma euclideanHausdorffMeasure_preimage_val_of_subset_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d : ℕ) {U : Set E} [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)]
    {y : E} {r : ℝ} (hball : ball y r ⊆ U) {T : Set E} (hT : T ⊆ ball y r) :
    (μHE[d] : Measure (WithInducedLength U))
      ((Subtype.val ∘ WithInducedLength.toSubtype U) ⁻¹' T) = (μHE[d] : Measure E) T := by
  let ι : WithInducedLength U → E := Subtype.val ∘ WithInducedLength.toSubtype U
  let S : Set (WithInducedLength U) := ι ⁻¹' ball y r
  let T' : Set ↥S := (Subtype.val : ↥S → WithInducedLength U) ⁻¹' (ι ⁻¹' T)
  have hj_img : (Subtype.val : ↥S → WithInducedLength U) '' T' = ι ⁻¹' T := by
    ext x
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz, fun hx ↦ ⟨⟨x, hT hx⟩, hx, rfl⟩⟩
  have hg_img : (ι ∘ (Subtype.val : ↥S → WithInducedLength U)) '' T' = T := by
    ext z
    refine ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ?_⟩
    have hzU : z ∈ U := hball (hT hz)
    refine ⟨⟨WithInducedLength.ofSubtype U ⟨z, hzU⟩, ?_⟩, ?_, rfl⟩
    · change z ∈ ball y r; exact hT hz
    · change z ∈ T; exact hz
  have hg_iso : Isometry (ι ∘ (Subtype.val : ↥S → WithInducedLength U)) :=
    Isometry.of_dist_eq fun a b ↦
      (WithInducedLength.dist_eq_of_ball_subset hball a.property b.property).symm
  rw [← hj_img, isometry_subtypeVal.euclideanHausdorffMeasure_image T',
    ← hg_img, hg_iso.euclideanHausdorffMeasure_image T']

/-- Pushforward of `μHE[d]` along `Subtype.val ∘ WithInducedLength.toSubtype U` for an open subset
$U$ of a second-countable real normed space equals `(μHE[d] : Measure E).restrict U`. -/
theorem WithInducedLength.map_euclideanHausdorffMeasure_val {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ) {U : Set E} (hU : IsOpen U)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    (μHE[d] : Measure (WithInducedLength U)).map
      (Subtype.val ∘ WithInducedLength.toSubtype U) =
      (μHE[d] : Measure E).restrict U := by
  classical
  let ι : WithInducedLength U → E := Subtype.val ∘ WithInducedLength.toSubtype U
  have hι_meas : Measurable ι := WithInducedLength.measurable_val U
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · ext A hA
    rw [Measure.map_apply hι_meas hA, Measure.restrict_empty, FunLike.coe_zero, Pi.zero_apply]
    simp [eq_empty_of_forall_notMem fun x _ ↦ (WithInducedLength.toSubtype ∅ x).property]
  · have hrad : ∀ x : E, ∃ r > 0, x ∈ U → ball x r ⊆ U := fun x ↦ by
      by_cases hx : x ∈ U
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx; exact ⟨r, hr, fun _ ↦ hball⟩
      · exact ⟨1, zero_lt_one, fun h ↦ False.elim (hx h)⟩
    let r : E → ℝ := fun x ↦ (hrad x).choose
    obtain ⟨S, hSU, hSc, hUcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U)
      (f := fun x ↦ ball x (r x))
      fun x _ ↦ mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hrad x).choose_spec.1)
    have hSne : S.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hUne; obtain ⟨y, hyS, _⟩ := mem_iUnion₂.1 (hUcov hx₀); exact ⟨y, hyS⟩
    obtain ⟨s, hs_surj⟩ := hSc.exists_surjective hSne
    let B : ℕ → Set E := fun k ↦ ball (s k).val (r (s k).val)
    have hB_sub : ∀ k, B k ⊆ U := fun k ↦ (hrad (s k).val).choose_spec.2 (hSU (s k).property)
    have hU_eq : U = ⋃ k : ℕ, B k := by
      refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset hB_sub)
      obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.1 (hUcov hx)
      obtain ⟨k, hk⟩ := hs_surj ⟨y, hyS⟩
      exact mem_iUnion.2 ⟨k, show x ∈ B k by dsimp only [B]; rw [hk]; exact hxy⟩
    let D : ℕ → Set E := disjointed B
    have hD_meas : ∀ k, MeasurableSet (D k) := MeasurableSet.disjointed fun _ ↦ measurableSet_ball
    have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed B
    have hU_eq_D : U = ⋃ k : ℕ, D k := hU_eq.trans (iUnion_disjointed (f := B)).symm
    ext A hA
    rw [Measure.map_apply hι_meas hA, Measure.restrict_apply hA]
    have hA_U : A ∩ U = ⋃ k : ℕ, A ∩ D k := by rw [hU_eq_D, inter_iUnion]
    have hpre_eq : ι ⁻¹' A = ⋃ k : ℕ, ι ⁻¹' (A ∩ D k) := by
      rw [← preimage_iUnion, ← hA_U]; ext x
      exact ⟨fun hx ↦ ⟨hx, (WithInducedLength.toSubtype U x).property⟩, fun hx ↦ hx.1⟩
    rw [hpre_eq, hA_U,
      measure_iUnion (fun _ _ hij ↦ ((hD_disj hij).mono inter_subset_right
        inter_subset_right).preimage ι) (fun k ↦ (hA.inter (hD_meas k)).preimage hι_meas),
      measure_iUnion (fun _ _ hij ↦ (hD_disj hij).mono inter_subset_right inter_subset_right)
        (fun k ↦ hA.inter (hD_meas k))]
    exact tsum_congr fun k ↦ euclideanHausdorffMeasure_preimage_val_of_subset_ball d
      (hB_sub k) (inter_subset_right.trans (disjointed_subset B k))

/-- On an open subset $U \subseteq \mathbb{R}^n$, pushing forward
`(μHE[n] : Measure (WithInducedLength U))` along `Subtype.val ∘ WithInducedLength.toSubtype U`
equals `volume.restrict U`. -/
theorem WithInducedLength.map_euclideanHausdorffMeasure_val_euclidean {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)] :
    (μHE[n] : Measure (WithInducedLength U)).map
      (Subtype.val ∘ WithInducedLength.toSubtype U) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict U := by
  rw [WithInducedLength.map_euclideanHausdorffMeasure_val n hU,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]

/-- A $K$-Lipschitz map scales Euclidean Hausdorff measure `μHE[d]` on images by at most $K^d$. -/
theorem euclideanHausdorffMeasure_image_le_of_lipschitzWith {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (d : ℕ) {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (s : Set X) :
    (μHE[d] : Measure Y) (f '' s) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure X) s := by
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [← ENNReal.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left (hf.hausdorffMeasure_image_le (Nat.cast_nonneg d) s)
    bot_le).trans_eq (mul_left_comm _ _ _)

/-- A $K$-antilipschitz map scales `μHE[d]` on preimages by at most $K^d$. -/
theorem euclideanHausdorffMeasure_preimage_le_of_antilipschitzWith {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (d : ℕ) {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) (s : Set Y) :
    (μHE[d] : Measure X) (f ⁻¹' s) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure Y) s := by
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [← ENNReal.rpow_natCast]
  exact (mul_le_mul_of_nonneg_left (hf.hausdorffMeasure_preimage_le (Nat.cast_nonneg d) s)
    bot_le).trans_eq (mul_left_comm _ _ _)

/-- A surjective $K$-Lipschitz map ($K > 0$) satisfies
$K^{-d} \muHE[d](s) \le \muHE[d](f^{-1}(s))$. -/
theorem le_euclideanHausdorffMeasure_preimage_of_lipschitzWith_surjective {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (d : ℕ) {K : ℝ≥0} (hK : 0 < K) {f : X → Y} (hf : LipschitzWith K f)
    (hsurj : Function.Surjective f) (s : Set Y) :
    (K : ℝ≥0∞)⁻¹ ^ d * (μHE[d] : Measure Y) s ≤ (μHE[d] : Measure X) (f ⁻¹' s) := by
  have hle : (μHE[d] : Measure Y) s ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure X) (f ⁻¹' s) := by
    simpa only [hsurj.image_preimage] using
      euclideanHausdorffMeasure_image_le_of_lipschitzWith d hf (f ⁻¹' s)
  have hKd0 : (K : ℝ≥0∞) ^ d ≠ 0 := pow_ne_zero d (ENNReal.coe_ne_zero.2 hK.ne')
  refine (mul_le_mul_of_nonneg_left hle bot_le).trans_eq ?_
  rw [← ENNReal.inv_pow, ← mul_assoc,
    ENNReal.inv_mul_cancel hKd0 (ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul]

/-- Measurability and sharp Hausdorff-measure preimage sandwich for a $(1 \pm \alpha)$-bi-Lipschitz
equivalence onto `WithInducedLength U` of an open Euclidean subset $U \subseteq \mathbb{R}^n$. -/
theorem WithInducedLength.euclideanHausdorffMeasure_preimage_biLipschitz_bounds {n : ℕ}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    [Fact (∀ x y : U, inducedLengthEDist U x y ≠ ⊤)]
    {f : X ≃ WithInducedLength U} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlo : ∀ x₁ x₂ : X, (1 - α) * dist x₁ x₂ ≤ dist (f x₁) (f x₂))
    (hhi : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) ≤ (1 + α) * dist x₁ x₂) :
    Measurable (Subtype.val ∘ WithInducedLength.toSubtype U ∘ f) ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A →
        ENNReal.ofReal ((1 - α) ^ n) * volume (A ∩ U) ≤
          (μHE[n] : Measure X) ((Subtype.val ∘ WithInducedLength.toSubtype U ∘ f) ⁻¹' A) ∧
        ENNReal.ofReal (((1 + α)⁻¹) ^ n) * volume (A ∩ U) ≤
          (μHE[n] : Measure X) ((Subtype.val ∘ WithInducedLength.toSubtype U ∘ f) ⁻¹' A) ∧
        (μHE[n] : Measure X) ((Subtype.val ∘ WithInducedLength.toSubtype U ∘ f) ⁻¹' A) ≤
          ENNReal.ofReal (((1 - α)⁻¹) ^ n) * volume (A ∩ U) := by
  let K_hi : ℝ≥0 := ⟨1 + α, by linarith⟩
  let K_lo : ℝ≥0 := ⟨(1 - α)⁻¹, inv_nonneg.2 (sub_pos.2 hα1).le⟩
  have hf_lip : LipschitzWith K_hi f := LipschitzWith.of_dist_le_mul hhi
  have hf_anti : AntilipschitzWith K_lo f := AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦
    (le_inv_mul_iff₀ (sub_pos.2 hα1)).2 (hlo x₁ x₂)
  refine ⟨(WithInducedLength.measurable_val U).comp hf_lip.continuous.measurable, fun A hA ↦ ?_⟩
  let ι : WithInducedLength U → EuclideanSpace ℝ (Fin n) :=
    Subtype.val ∘ WithInducedLength.toSubtype U
  have hvol : (μHE[n] : Measure (WithInducedLength U)) (ι ⁻¹' A) = volume (A ∩ U) := by
    rw [← Measure.map_apply (WithInducedLength.measurable_val U) hA,
      WithInducedLength.map_euclideanHausdorffMeasure_val_euclidean hU, Measure.restrict_apply hA]
  have h_lo_inv : ENNReal.ofReal (((1 + α)⁻¹) ^ n) * volume (A ∩ U) ≤
      (μHE[n] : Measure X) (f ⁻¹' (ι ⁻¹' A)) := by
    have hK_hi_pos : 0 < K_hi := by change (0 : ℝ) < 1 + α; linarith
    have hpre := le_euclideanHausdorffMeasure_preimage_of_lipschitzWith_surjective n hK_hi_pos
      hf_lip f.surjective (ι ⁻¹' A)
    rw [hvol] at hpre
    rwa [show ((K_hi : ℝ≥0∞)⁻¹ ^ n) = ENNReal.ofReal (((1 + α)⁻¹) ^ n) by
      rw [← ENNReal.coe_inv hK_hi_pos.ne', ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
      push_cast; rfl] at hpre
  have h_lo_sub : ENNReal.ofReal ((1 - α) ^ n) * volume (A ∩ U) ≤
      (μHE[n] : Measure X) (f ⁻¹' (ι ⁻¹' A)) := by
    refine (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (sub_nonneg.2 hα1.le) ?_ n)) bot_le).trans h_lo_inv
    rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 + α)]; nlinarith [sq_nonneg α]
  have h_hi : (μHE[n] : Measure X) (f ⁻¹' (ι ⁻¹' A)) ≤
      ENNReal.ofReal (((1 - α)⁻¹) ^ n) * volume (A ∩ U) := by
    have hpre := euclideanHausdorffMeasure_preimage_le_of_antilipschitzWith n hf_anti (ι ⁻¹' A)
    rw [hvol] at hpre
    rwa [show (K_lo : ℝ≥0∞) ^ n = ENNReal.ofReal (((1 - α)⁻¹) ^ n) by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]; push_cast; rfl] at hpre
  exact ⟨h_lo_sub, h_lo_inv, h_hi⟩

end InducedLength

section Witnesses

/-- Positive witness on $[0, 1] \subseteq \mathbb{R}$: `inducedLengthDist` agrees with Euclidean
distance on $[0, 1]$. -/
theorem inducedLengthDist_Icc_eq_dist (x y : Icc (0 : ℝ) 1) :
    inducedLengthDist (Icc (0 : ℝ) 1) x y = dist x y :=
  inducedLengthDist_eq_dist_of_segment_subset ((convex_Icc
    (0 : ℝ) 1).segment_subset x.property y.property)

/-- Negative sharpness witness on $\mathbb{R} \setminus \{0\}$: induced length extended distance
between $-1$ and $1$ is $\infty$. -/
theorem inducedLengthEDist_compl_zero_eq_top :
    inducedLengthEDist ({(0 : ℝ)}ᶜ) ⟨-1, by norm_num⟩ ⟨1, by norm_num⟩ = ⊤ := by
  simp only [inducedLengthEDist_def, iInf_eq_top]; intro γ hγ hm
  obtain ⟨t, ht, h0⟩ := intermediate_value_Icc zero_le_one hγ.continuousOn
    (by rw [hγ.source, hγ.target]; norm_num : (0 : ℝ) ∈ Icc (γ 0) (γ 1))
  exact False.elim (hm ht h0)

end Witnesses

end GromovHausdorff

end

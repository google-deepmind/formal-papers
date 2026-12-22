module

public import PaperLib.MeasureTheory.Geometric.Varifold

import Mathlib.Analysis.Real.Cardinality
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Strictly Countably Rectifiable Sets, Canonical Approximate Tangents, and Product Rectifiability

Foundational API for strictly countably `k`-rectifiable sets
(`MeasureTheory.IsCountableLipschitzImage`), canonical approximate tangent planes and orthogonal
projections (`MeasureTheory.approxTangentPlane`, `MeasureTheory.approxTangentProjection`),
Euclidean null-product vanishing
(`MeasureTheory.euclideanHausdorffMeasure_prod_euclideanSpace_eq_zero`), and product rectifiability
for both `X × Y` and `WithLp 2 (E × F)`.

## Main declarations

- `MeasureTheory.IsCountableLipschitzImage`, `MeasureTheory.isCountableLipschitzImage_def`,
  `MeasureTheory.isCountableLipschitzImage_iff`: strict countable `k`-rectifiability without an
  exceptional null remainder, together with closure under subsets, countable unions, Lipschitz
  images, isometric embeddings, and witnesses on `ℝ` and `ℝ²`.
- `MeasureTheory.approxTangentPlane`, `MeasureTheory.approxTangentProjection`: canonical
  approximate tangent `k`-plane (defaulting to `⊥`) and its orthogonal projection, with uniqueness
  and fallback API.
- `MeasureTheory.euclideanHausdorffMeasure_prod_euclideanSpace_eq_zero`: Euclidean null-product
  vanishing `μHE[j] N = 0 → μHE[j + k] (N ×ˢ univ) = 0`.
- `MeasureTheory.IsCountableLipschitzImage.prod`,
  `MeasureTheory.IsCountableLipschitzImage.prodWithLp`,
  `TauCeti.CountablyRectifiable.prod_right_of_isCountableLipschitzImage`,
  `TauCeti.CountablyRectifiable.prod_left_of_isCountableLipschitzImage`,
  `TauCeti.CountablyRectifiable.prodWithLp_right_of_isCountableLipschitzImage`,
  `TauCeti.CountablyRectifiable.prodWithLp_left_of_isCountableLipschitzImage`: product
  rectifiability in `X × Y` and `WithLp 2 (E × F)`.
-/

@[expose] public section
open Set Filter Metric Module Topology MeasureTheory Measure
open scoped InnerProductSpace ENNReal NNReal

namespace MeasureTheory
/-! ### Strictly Countably `k`-Rectifiable Sets and Canonical Approximate Tangents -/
section CountableLipschitzImage
variable {X : Type*} [EMetricSpace X] {k : ℕ} {s t : Set X}
/-- A subset `s ⊆ X` is *strictly countably `k`-rectifiable* if countably many Lipschitz maps on
subsets of `EuclideanSpace ℝ (Fin k)` cover `s` everywhere without exceptional remainder. -/
def IsCountableLipschitzImage (k : ℕ) (s : Set X) : Prop :=
  ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin k))) (f : ∀ i, A i → X),
    (∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) ∧ s ⊆ ⋃ i, range (f i)

/-- Unfolding definition of `MeasureTheory.IsCountableLipschitzImage`. -/
theorem isCountableLipschitzImage_def (k : ℕ) (s : Set X) : IsCountableLipschitzImage k s =
    (∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin k))) (f : ∀ i, A i → X),
      (∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) ∧ s ⊆ ⋃ i, range (f i)) := rfl

/-- Characterization of `IsCountableLipschitzImage` via countable Lipschitz covers. -/
@[grind =] theorem isCountableLipschitzImage_iff : IsCountableLipschitzImage k s ↔
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin k))) (f : ∀ i, A i → X),
      (∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) ∧ s ⊆ ⋃ i, range (f i) := Iff.rfl

namespace IsCountableLipschitzImage
/-- Strict countable `k`-rectifiability implies countable `k`-rectifiability on Borel spaces. -/
theorem countablyRectifiable [MeasurableSpace X] [BorelSpace X]
    (hs : IsCountableLipschitzImage k s) : TauCeti.CountablyRectifiable k s :=
  let ⟨A, f, hf, hcov⟩ := hs
  TauCeti.countablyRectifiable_iff.mpr ⟨A, f, hf, by rw [sdiff_eq_empty.mpr hcov, measure_empty]⟩

/-- The empty set is strictly countably `k`-rectifiable in every dimension `k`. -/
@[simp, grind .] theorem empty : IsCountableLipschitzImage k (∅ : Set X) :=
  ⟨fun _ ↦ ∅, fun _ u ↦ False.elim u.property, fun _ ↦ ⟨0, fun u ↦ False.elim u.property⟩,
      empty_subset _⟩

/-- Every singleton is strictly countably `k`-rectifiable in every dimension `k`. -/
@[simp, grind .] theorem singleton (x : X) : IsCountableLipschitzImage k ({x} : Set X) :=
  ⟨fun _ ↦ {0}, fun _ _ ↦ x, fun _ ↦ ⟨0, LipschitzWith.const x⟩,
    singleton_subset_iff.mpr (mem_iUnion.mpr ⟨0, ⟨0, rfl⟩, rfl⟩)⟩

/-- Strict countable `k`-rectifiability is monotone under set inclusion. -/
theorem mono (hs : IsCountableLipschitzImage k s) (ht : t ⊆ s) : IsCountableLipschitzImage k t :=
  let ⟨A, f, hf, hcov⟩ := hs; ⟨A, f, hf, ht.trans hcov⟩

/-- Range of a Lipschitz map on `A ⊆ EuclideanSpace ℝ (Fin k)` is strictly `k`-rectifiable. -/
theorem of_lipschitzWith {A : Set (EuclideanSpace ℝ (Fin k))} {f : A → X} {K : ℝ≥0}
    (hf : LipschitzWith K f) : IsCountableLipschitzImage k (range f) :=
  ⟨fun _ ↦ A, fun _ ↦ f, fun _ ↦ ⟨K, hf⟩, subset_iUnion (fun _ : ℕ ↦ range f) 0⟩

/-- A `K`-Lipschitz image of `A ⊆ EuclideanSpace ℝ (Fin k)` is strictly `k`-rectifiable. -/
theorem of_lipschitzOnWith {A : Set (EuclideanSpace ℝ (Fin k))} {f : EuclideanSpace ℝ (Fin k) → X}
    {K : ℝ≥0} (hf : LipschitzOnWith K f A) : IsCountableLipschitzImage k (f '' A) := by
  simpa only [range_domRestrict] using of_lipschitzWith hf.to_restrict

/-- Every subset of `EuclideanSpace ℝ (Fin k)` is strictly countably `k`-rectifiable. -/
theorem euclidean {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin k))) : IsCountableLipschitzImage k A := by
  simpa only [image_id] using of_lipschitzOnWith (f := id) (K := 1) LipschitzWith.id.lipschitzOnWith

private theorem iUnion_nat {s : ℕ → Set X} (hs : ∀ n, IsCountableLipschitzImage k (s n)) :
    IsCountableLipschitzImage k (⋃ n, s n) := by
  classical choose A f hf hcov using hs
  refine ⟨fun n ↦ A (Nat.unpair n).1 (Nat.unpair n).2, fun n ↦ f (Nat.unpair n).1 (Nat.unpair n).2,
    fun n ↦ hf (Nat.unpair n).1 (Nat.unpair n).2, ?_⟩
  rw [Set.iUnion_unpair (fun n i ↦ range (f n i))]; exact iUnion_mono hcov

/-- Countable set-system unions preserve strict countable `k`-rectifiability. -/
theorem sUnion {S : Set (Set X)} (hS : S.Countable) (hs : ∀ s ∈ S, IsCountableLipschitzImage k s) :
    IsCountableLipschitzImage k (⋃₀ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne; · simp
  obtain ⟨u, rfl⟩ := hS.exists_eq_range hne
  simpa only [sUnion_range] using iUnion_nat fun n ↦ hs (u n) (mem_range_self n)

/-- Countably indexed unions preserve strict countable `k`-rectifiability. -/
theorem iUnion {ι : Type*} [Countable ι] {s : ι → Set X}
    (hs : ∀ i, IsCountableLipschitzImage k (s i)) : IsCountableLipschitzImage k (⋃ i, s i) := by
  simpa only [sUnion_range] using sUnion (countable_range s) (by rintro _ ⟨i, rfl⟩; exact hs i)

/-- Binary unions preserve strict countable `k`-rectifiability. -/
theorem union (hs : IsCountableLipschitzImage k s) (ht : IsCountableLipschitzImage k t) :
    IsCountableLipschitzImage k (s ∪ t) := by
  simpa only [sUnion_pair] using
    sUnion (to_countable {s, t}) (by simp only [mem_insert_iff, mem_singleton_iff]; aesop)

/-- Every countable subset of `X` is strictly countably `k`-rectifiable in every dimension `k`. -/
theorem of_countable (hs : s.Countable) : IsCountableLipschitzImage k s := by
  rw [← biUnion_of_singleton s]; have := hs.to_subtype
  simpa only [iUnion_coe_set] using iUnion fun x : s ↦ singleton (x : X)

/-- A subset of `X` is strictly countably `0`-rectifiable if and only if it is countable. -/
@[simp, grind =] theorem zero_iff_countable : IsCountableLipschitzImage 0 s ↔ s.Countable :=
  ⟨fun ⟨_, f, _, hcov⟩ ↦ (countable_iUnion fun i ↦ countable_range (f i)).mono hcov, of_countable⟩

/-- Images under maps that are `K`-Lipschitz on `s` preserve strict countable `k`-rectifiability. -/
theorem image {Y : Type*} [EMetricSpace Y] {g : X → Y} {K : ℝ≥0}
    (hs : IsCountableLipschitzImage k s) (hg : LipschitzOnWith K g s) :
    IsCountableLipschitzImage k (g '' s) := by
  classical obtain ⟨A, f, hf, hcov⟩ := hs; choose L hL using hf
  let B (i : ℕ) := {u : EuclideanSpace ℝ (Fin k) | ∃ hu : u ∈ A i, f i ⟨u, hu⟩ ∈ s}
  refine ⟨B, fun i u ↦ g (f i ⟨u, u.property.choose⟩), fun i ↦ ⟨K * L i, ?_⟩, ?_⟩
  · have hpi := (LipschitzWith.subtypeVal (B i)).subtype_mk fun u ↦ u.property.choose
    simpa only [mul_one, Function.comp_def, domRestrict_apply] using
      hg.to_restrict.comp (((hL i).comp hpi).subtype_mk fun u ↦ u.property.choose_spec)
  · rintro _ ⟨x, hxs, rfl⟩; obtain ⟨i, u, rfl⟩ := mem_iUnion.mp (hcov hxs)
    exact mem_iUnion.mpr ⟨i, ⟨u.val, u.property, hxs⟩, rfl⟩

/-- Strict countable `k`-rectifiability is invariant under isometric embeddings. -/
theorem isometry_image_iff {Y : Type*} [EMetricSpace Y] {f : X → Y} (hf : Isometry f) :
    IsCountableLipschitzImage k (f '' s) ↔ IsCountableLipschitzImage k s := by
  classical refine ⟨fun hs ↦ ?_, fun hs ↦ hs.image hf.lipschitzWith.lipschitzOnWith⟩
  rcases isEmpty_or_nonempty X with hX | hX; · simp [eq_empty_of_isEmpty s]
  have hLip : LipschitzOnWith 1 (Function.invFun f) (f '' s) := lipschitzOnWith_iff_restrict.mpr
    (hf.antilipschitzWith.to_rightInvOn fun _ hy ↦ Function.invFun_eq (image_subset_range f s hy))
  simpa only [← image_comp, Function.invFun_comp hf.injective, image_id] using hs.image hLip

/-- Strict countable `k`-rectifiability is invariant under isometric equivalences. -/
@[simp] theorem isometryEquiv_image_iff {Y : Type*} [EMetricSpace Y] {e : X ≃ᵢ Y} :
    IsCountableLipschitzImage k (e '' s) ↔ IsCountableLipschitzImage k s :=
  isometry_image_iff e.isometry
end IsCountableLipschitzImage

/-- Positive witness on `ℝ`: `univ : Set ℝ` is strictly countably `1`-rectifiable. -/
theorem isCountableLipschitzImage_one_univ_real : IsCountableLipschitzImage 1 (univ : Set ℝ) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ u 0
  have hf : LipschitzWith 1 f := lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
    simpa [f, dist_eq_norm] using PiLp.norm_apply_le (u - v) 0
  exact (eq_univ_of_forall fun t ↦ ⟨EuclideanSpace.single 0 t, trivial, by simp [f]⟩ :
    f '' univ = univ) ▸ IsCountableLipschitzImage.of_lipschitzOnWith hf.lipschitzOnWith

/-- Negative witness on `ℝ`: `univ : Set ℝ` is not strictly countably `0`-rectifiable. -/
theorem not_isCountableLipschitzImage_zero_univ_real :
    ¬ IsCountableLipschitzImage 0 (univ : Set ℝ) :=
  IsCountableLipschitzImage.zero_iff_countable.not.mpr Cardinal.not_countable_real

/-- Negative witness: `univ : Set (EuclideanSpace ℝ (Fin 2))` is not strictly `1`-rectifiable. -/
theorem not_isCountableLipschitzImage_one_univ_fin_two :
    ¬ IsCountableLipschitzImage 1 (univ : Set (EuclideanSpace ℝ (Fin 2))) := fun h ↦
  (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
    (measure_mono_null (subset_univ _) (volume_eq_zero_of_countablyRectifiable_of_lt_finrank
      (by rw [finrank_euclideanSpace_fin]; decide) h.countablyRectifiable))
end CountableLipschitzImage

section CanonicalApproxTangent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Canonical approximate tangent `k`-plane `Tan^k(M, x) ≤ E` (defaulting to `⊥`). -/
noncomputable def approxTangentPlane (k : ℕ) (M : Set E) (x : E) : Submodule ℝ E := by
  classical
  exact if h : ∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P then h.choose else ⊥

/-- Canonical orthogonal projection `(approxTangentPlane k M x).starProjection`. -/
noncomputable def approxTangentProjection (k : ℕ) (M : Set E) (x : E) : E →L[ℝ] E :=
  (approxTangentPlane k M x).starProjection

/-- Unfolding definition of `MeasureTheory.approxTangentPlane`. -/
theorem approxTangentPlane_def (k : ℕ) (M : Set E) (x : E) : approxTangentPlane k M x =
    by classical exact if h : ∃! P, IsApproximateTangentPlaneAt k M x P then h.choose else ⊥ := rfl

/-- Unfolding definition of `MeasureTheory.approxTangentProjection`. -/
theorem approxTangentProjection_def (k : ℕ) (M : Set E) (x : E) :
    approxTangentProjection k M x = (approxTangentPlane k M x).starProjection := rfl

/-- Pointwise evaluation of `MeasureTheory.approxTangentProjection`. -/
@[simp, grind =] theorem approxTangentProjection_apply (k : ℕ) (M : Set E) (x v : E) :
    approxTangentProjection k M x v = (approxTangentPlane k M x).starProjection v := rfl

/-- `approxTangentPlane k M x` is an approximate tangent `k`-plane when unique existence holds. -/
theorem isApproximateTangentPlaneAt_approxTangentPlane_of_existsUnique {k : ℕ} {M : Set E} {x : E}
    (h : ∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P) :
    IsApproximateTangentPlaneAt k M x (approxTangentPlane k M x) := by
  classical rw [approxTangentPlane_def, dite_eq_left h]; exact h.choose_spec.1

/-- Identification of `approxTangentPlane k M x` under unique existence. -/
theorem approxTangentPlane_eq_of_existsUnique {k : ℕ} {M : Set E} {x : E} {P : Submodule ℝ E}
    (h : ∃! Q : Submodule ℝ E, IsApproximateTangentPlaneAt k M x Q)
    (hP : IsApproximateTangentPlaneAt k M x P) : approxTangentPlane k M x = P := by
  classical rw [approxTangentPlane_def, dite_eq_left h]; exact (h.choose_spec.2 P hP).symm

/-- Explicit uniqueness characterization of `approxTangentPlane k M x`. -/
theorem approxTangentPlane_eq_of_unique {k : ℕ} {M : Set E} {x : E} {P : Submodule ℝ E}
    (hP : IsApproximateTangentPlaneAt k M x P)
    (huniq : ∀ Q, IsApproximateTangentPlaneAt k M x Q → Q = P) : approxTangentPlane k M x = P :=
  approxTangentPlane_eq_of_existsUnique ⟨P, hP, huniq⟩ hP

/-- Fallback identity `approxTangentPlane k M x = ⊥` when existence or uniqueness fails. -/
theorem approxTangentPlane_eq_bot_of_not_existsUnique {k : ℕ} {M : Set E} {x : E}
    (h : ¬ ∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P) :
    approxTangentPlane k M x = ⊥ := by classical rw [approxTangentPlane_def, dite_eq_right h]

/-- The empty set has canonical approximate tangent `k`-plane `⊥` at every point. -/
@[simp] theorem approxTangentPlane_empty (k : ℕ) (x : E) : approxTangentPlane k (∅ : Set E) x = ⊥ :=
  approxTangentPlane_eq_bot_of_not_existsUnique fun ⟨P, hP, _⟩ ↦
    not_isApproximateTangentPlaneAt_empty k x P hP

/-- The empty set has canonical approximate tangent projection `0` at every point. -/
@[simp] theorem approxTangentProjection_empty (k : ℕ) (x : E) :
    approxTangentProjection k (∅ : Set E) x = 0 := by simp [approxTangentProjection_def]

/-- Under unique existence, `approxTangentPlane k M x` has dimension `k`. -/
theorem finrank_approxTangentPlane_of_existsUnique {k : ℕ} {M : Set E} {x : E}
    (h : ∃! P : Submodule ℝ E, IsApproximateTangentPlaneAt k M x P) :
    Module.finrank ℝ (approxTangentPlane k M x) = k :=
  (isApproximateTangentPlaneAt_iff.mp
    (isApproximateTangentPlaneAt_approxTangentPlane_of_existsUnique h)).1

/-- Under unique existence, `approxTangentProjection k M x` lies in `projectionGrassmannian E k`. -/
theorem approxTangentProjection_eq_of_existsUnique {k : ℕ} {M : Set E} {x : E} {P : Submodule ℝ E}
    (h : ∃! Q : Submodule ℝ E, IsApproximateTangentPlaneAt k M x Q)
    (hP : IsApproximateTangentPlaneAt k M x P) :
    approxTangentProjection k M x = P.starProjection ∧
      approxTangentProjection k M x ∈ projectionGrassmannian E k := by
  have heq := approxTangentPlane_eq_of_existsUnique h hP; rw [approxTangentProjection_def, heq]
  exact ⟨rfl, starProjection_mem_projectionGrassmannian_iff.mpr
    (isApproximateTangentPlaneAt_iff.mp hP).1⟩
end CanonicalApproxTangent

/-! ### Euclidean Null-Product Vanishing and Product Rectifiability -/
section ProductRectifiability
private lemma exists_unit_interval_subcover {X : Type*} [EMetricSpace X] {j : ℕ} (hj : 1 ≤ j)
    {N : Set X} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ε : ℝ≥0} (hε : 0 < ε) (U : ℕ → Set X)
    (hUN : N ⊆ ⋃ n, U n) (hUd : ∀ n, ediam (U n) ≤ ENNReal.ofReal δ)
    (hUs : (∑' n, ⨆ _ : (U n).Nonempty, ediam (U n) ^ (j : ℝ)) < (ε : ℝ≥0∞)) :
    ∃ (ι : Type) (_ : Countable ι) (W : ι → Set (X × ℝ)), (∀ p, ediam (W p) ≤ ENNReal.ofReal δ) ∧
      (N ×ˢ Icc (0 : ℝ) 1 ⊆ ⋃ p, W p) ∧
      (∑' p, ediam (W p) ^ ((j + 1 : ℕ) : ℝ)) ≤ 4 * (ε : ℝ≥0∞) := by
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨η, hη, hηs⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
  let ρ (n : ℕ) : ℝ := min δ (max (ediam (U n)).toReal ((η n : ℝ) ^ ((j : ℝ)⁻¹)))
  have hρ (n : ℕ) : 0 < ρ n := lt_min hδ0 (lt_of_lt_of_le
    (Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (hη n)) _) (le_max_right _ _))
  have hUρ (n : ℕ) : ediam (U n) ≤ ENNReal.ofReal (ρ n) :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hUd n)) ▸
      ENNReal.ofReal_le_ofReal (le_min
        (ENNReal.toReal_le_of_le_ofReal hδ0.le (hUd n)) (le_max_left _ _))
  let m (n : ℕ) : ℕ := ⌈(ρ n)⁻¹⌉₊
  have hm1 (n : ℕ) : 1 ≤ m n := Nat.ceil_pos.mpr (inv_pos.mpr (hρ n))
  have hlen (n : ℕ) : (1 : ℝ) / m n ≤ ρ n := (div_le_iff₀ (by exact_mod_cast hm1 n)).mpr
    ((inv_le_iff_one_le_mul₀' (hρ n)).mp (Nat.le_ceil _))
  have hm_le (n : ℕ) : (m n : ℝ) ≤ 2 * (ρ n)⁻¹ := by
    have := (one_le_inv₀ (hρ n)).mpr ((min_le_left _ _).trans hδ1)
    linarith [(Nat.ceil_lt_add_one (inv_nonneg.mpr (hρ n).le)).le]
  let V (n : ℕ) (i : Fin (m n)) : Set (X × ℝ) := U n ×ˢ Icc ((i : ℝ) / m n) (((i : ℝ) + 1) / m n)
  have hVd (n : ℕ) (i : Fin (m n)) : ediam (V n i) ≤ ENNReal.ofReal (ρ n) :=
    ediam_le fun p hp q hq ↦ max_le ((edist_le_ediam_of_mem hp.1 hq.1).trans (hUρ n)) <| by
      rw [edist_dist, Real.dist_eq]
      have hl : ((i : ℝ) + 1) / m n - (i : ℝ) / m n = 1 / m n := by ring
      exact ENNReal.ofReal_le_ofReal ((abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2],
        by linarith [hp.2.2, hq.2.1]⟩).trans (hlen n))
  refine ⟨Σ n : ℕ, Fin (m n), inferInstance, fun p ↦ V p.1 p.2,
    fun ⟨n, i⟩ ↦ (hVd n i).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)), ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩; obtain ⟨n, hxn⟩ := mem_iUnion.mp (hUN hx)
    let i : Fin (m n) :=
      ⟨min (m n - 1) ⌊y * m n⌋₊, (min_le_left _ _).trans_lt (Nat.sub_lt (hm1 n) zero_lt_one)⟩
    refine mem_iUnion.mpr ⟨⟨n, i⟩, hxn, (div_le_iff₀ (by exact_mod_cast hm1 n)).mpr
      ((Nat.cast_le.mpr (min_le_right _ _)).trans
        (Nat.floor_le (mul_nonneg hy.1 (Nat.cast_nonneg _)))), (le_div_iff₀
          (by exact_mod_cast hm1 n)).mpr ?_⟩
    rcases le_total (m n - 1) ⌊y * m n⌋₊ with hc | hc
    · rw [show ((i : ℕ) : ℝ) + 1 = m n by
        rw [show (i : ℕ) = m n - 1 from min_eq_left hc, Nat.cast_sub (hm1 n),
          Nat.cast_one, sub_add_cancel]]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hy.2
    · rw [show (i : ℕ) = ⌊y * m n⌋₊ from min_eq_right hc]; exact (Nat.lt_floor_add_one _).le
  · rw [tsum_sigma (fun n i ↦ ediam (V n i) ^ ((j + 1 : ℕ) : ℝ))]
    refine (tsum_le_tsum (g := fun n ↦ 2 * ((⨆ _ : (U n).Nonempty, ediam (U n) ^ (j : ℝ)) +
        (η n : ℝ≥0∞))) fun n ↦ ?_).trans
      (by rw [ENNReal.tsum_mul_left, tsum_add, show (4 : ℝ≥0∞) * ε = 2 * (ε + ε) by ring]; gcongr)
    rw [tsum_fintype]; by_cases hne : (U n).Nonempty
    · refine (Finset.sum_le_sum (g := fun _ ↦ ENNReal.ofReal (ρ n) ^ (j + 1)) fun i _ ↦
        ENNReal.rpow_natCast _ (j + 1) ▸
          ENNReal.rpow_le_rpow (hVd n i) (Nat.cast_nonneg _)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (hρ n).le,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hr : (m n : ℝ) * (ρ n) ^ (j + 1) ≤ 2 * (ρ n) ^ j := by
        have := (hρ n).ne'
        calc (m n : ℝ) * (ρ n) ^ (j + 1) ≤ (2 * (ρ n)⁻¹) * ((ρ n) ^ j * ρ n) := by
              rw [pow_succ]; gcongr; exact hm_le n
          _ = 2 * (ρ n) ^ j := by field_simp
      refine (ENNReal.ofReal_le_ofReal hr).trans ?_
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (hρ n).le,
        ← ENNReal.rpow_natCast]; dsimp only; gcongr
      rcases le_max_iff.mp (min_le_right _ _ : ρ n ≤ _) with hc | hc
      · rw [iSup_pos hne, ← ENNReal.ofReal_toReal
          (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hUd n))]
        exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hc) hj_pos.le).trans le_self_add
      · refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hc) hj_pos.le).trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hj_pos.le,
          ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hj_pos.ne', Real.rpow_one,
          ENNReal.ofReal_coe_nnreal]; exact le_add_self
    · simp_rw [show ∀ i : Fin (m n), ediam (V n i) ^ ((j + 1 : ℕ) : ℝ) = 0 from fun _ ↦ by
        dsimp only [V]; rw [not_nonempty_iff_eq_empty.mp hne, empty_prod, ediam_empty]
        exact ENNReal.zero_rpow_of_pos (by exact_mod_cast Nat.add_pos_left hj 1)]; simp

private lemma euclideanHausdorffMeasure_prod_real_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {j : ℕ} {N : Set X} (hN : μHE[j] N = 0) :
    μHE[j + 1] (N ×ˢ (univ : Set ℝ)) = 0 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · have hN0 : N = ∅ := eq_empty_of_forall_notMem fun x hx ↦ zero_lt_one.not_ge <| by
      rw [← count_singleton x, ← TauCeti.hausdorffMeasure_zero_eq_count,
        ← Measure.euclideanHausdorffMeasure_zero, ← hN]
      exact measure_mono (singleton_subset_iff.mpr hx)
    simp [hN0]
  have hj : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
  rw [Measure.euclideanHausdorffMeasure_eq_zero_iff] at hN ⊢
  have hunit : μH[(j + 1 : ℕ)] (N ×ˢ Icc (0 : ℝ) 1) = 0 := by
    have h_eps (ε : ℝ≥0) (hε : 0 < ε) : μH[(j + 1 : ℕ)] (N ×ˢ Icc (0 : ℝ) 1) ≤ 4 * (ε : ℝ≥0∞) := by
      have h_sc (m : ℕ) : ∃ (ι : Type) (_ : Countable ι) (W : ι → Set (X × ℝ)),
          (∀ p, ediam (W p) ≤ ENNReal.ofReal (1 / (m + 1 : ℝ))) ∧ (N ×ˢ Icc (0 : ℝ) 1 ⊆ ⋃ p, W p) ∧
          (∑' p, ediam (W p) ^ ((j + 1 : ℕ) : ℝ)) ≤ 4 * (ε : ℝ≥0∞) := by
        let δ : ℝ := 1 / (m + 1 : ℝ); have hδ0 : 0 < δ := Nat.one_div_pos_of_nat
        have hδ1 : δ ≤ 1 := by simpa [δ] using inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ m + 1)
        have h0 : μH[(j : ℝ)] N = 0 := hN; rw [hausdorffMeasure_apply] at h0
        have hle : (⨅ (t : ℕ → Set X) (_ : N ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ ENNReal.ofReal δ),
            ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (j : ℝ)) < (ε : ℝ≥0∞) :=
          lt_of_le_of_lt (h0 ▸ le_iSup₂ (f := fun r (_ : 0 < r) ↦ ⨅ (t : ℕ → Set X)
            (_ : N ⊆ ⋃ n, t n) (_ : ∀ n, ediam (t n) ≤ r),
            ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (j : ℝ))
            (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ0)) (ENNReal.coe_pos.mpr hε)
        obtain ⟨U, h1⟩ := iInf_lt_iff.mp hle; obtain ⟨hUN, h2⟩ := iInf_lt_iff.mp h1
        obtain ⟨hUd, h3⟩ := iInf_lt_iff.mp h2
        exact exists_unit_interval_subcover hj hδ0 hδ1 hε U hUN hUd h3
      choose ι hι W hWd hWc hWs using h_sc
      have hr : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / (m + 1 : ℝ))) atTop (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      exact (hausdorffMeasure_le_liminf_tsum _ _ _ hr W (Eventually.of_forall hWd)
        (Eventually.of_forall hWc)).trans
        ((liminf_le_liminf (Eventually.of_forall hWs)).trans_eq (liminf_const _))
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le; rw [zero_add]
    exact (h_eps (ε / 4) (div_pos hε (by norm_num))).trans_eq <| by
      rw [ENNReal.coe_div (by norm_num), ENNReal.coe_ofNat,
        ENNReal.mul_div_cancel (by norm_num) (by simp)]
  refine measure_mono_null (t := ⋃ z : ℤ, (fun p : X × ℝ ↦ (p.1, p.2 + z)) ''
      (N ×ˢ Icc (0 : ℝ) 1)) (by
    rintro ⟨x, t⟩ ⟨hx, -⟩; exact mem_iUnion.mpr ⟨⌊t⌋, (x, t - ⌊t⌋),
      ⟨hx, sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩, by simp⟩)
    (measure_iUnion_null fun z ↦ ?_)
  have htr : LipschitzWith 1 (fun p : X × ℝ ↦ (p.1, p.2 + (z : ℝ))) := fun p q ↦ by
    change max (edist p.1 q.1) (edist (p.2 + (z : ℝ)) (q.2 + (z : ℝ))) ≤ ((1 : ℝ≥0) : ℝ≥0∞) * _
    rw [ENNReal.coe_one, one_mul, Prod.edist_eq, edist_add_right]
  exact nonpos_iff_eq_zero.mp ((htr.lipschitzOnWith.hausdorffMeasure_image_le
    (Nat.cast_nonneg _)).trans_eq (by rw [hunit, mul_zero]))

/-- **Euclidean null-product vanishing.** If `N ⊆ X` is `μHE[j]`-null in an extended metric Borel
space `X`, then `N ×ˢ univ` is `μHE[j + k]`-null in `X × EuclideanSpace ℝ (Fin k)`. -/
theorem euclideanHausdorffMeasure_prod_euclideanSpace_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {j : ℕ} (k : ℕ) {N : Set X} (hN : μHE[j] N = 0) :
    μHE[j + k] (N ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k)))) = 0 := by
  induction k generalizing X j with
  | zero =>
    let ι : X → X × EuclideanSpace ℝ (Fin 0) := fun x ↦ (x, 0)
    have hι : Isometry ι := fun x y ↦ by simp [ι, Prod.edist_eq]
    rw [Nat.add_zero, show N ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 0))) = ι '' N by
      ext ⟨x, v⟩; simp [ι, Subsingleton.elim v 0], hι.euclideanHausdorffMeasure_image, hN]
  | succ k ih =>
    have hstep := ih (euclideanHausdorffMeasure_prod_real_eq_zero hN)
    let ψ : ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      { toFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
        map_add' := fun p q ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        map_smul' := fun c p ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    have hAssoc : Isometry (Equiv.prodAssoc X ℝ (EuclideanSpace ℝ (Fin k))) :=
      fun _ _ ↦ by simp [Prod.edist_eq, max_assoc]
    have hΦ := ((LipschitzWith.prod_fst (α := X)).prodMk
      (ψ.toContinuousLinearMap.lipschitzWith.comp LipschitzWith.prod_snd)).comp hAssoc.lipschitzWith
    rw [show j + (k + 1) = (j + 1) + k by omega]
    refine measure_mono_null (t := ((Prod.map id ψ) ∘ Equiv.prodAssoc X ℝ _) ''
      ((N ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin k))))) (by
        rintro ⟨x, v⟩ ⟨hx, -⟩
        exact ⟨((x, v 0), WithLp.toLp 2 (Fin.tail v.ofLp)), ⟨⟨hx, trivial⟩, trivial⟩,
          Prod.ext rfl (by ext i; exact congrFun (Fin.cons_self_tail v.ofLp) i)⟩)
      (nonpos_iff_eq_zero.mp ((hΦ.lipschitzOnWith.euclideanHausdorffMeasure_image_le _).trans_eq
        (by rw [hstep, mul_zero])))

/-- Cartesian products of strictly countably `j`- and `k`-rectifiable sets are `(j + k)`. -/
theorem IsCountableLipschitzImage.prod {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {j k : ℕ} {S : Set X} {T : Set Y}
    (hS : IsCountableLipschitzImage j S) (hT : IsCountableLipschitzImage k T) :
    IsCountableLipschitzImage (j + k) (S ×ˢ T) := by
  classical obtain ⟨A, f, hf, hcovS⟩ := hS; obtain ⟨B, g, hg, hcovT⟩ := hT
  choose Kf hKf using hf; choose Kg hKg using hg
  let π₁ : EuclideanSpace ℝ (Fin (j + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin j) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ w (Fin.castAdd k i)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let π₂ : EuclideanSpace ℝ (Fin (j + k)) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ w (Fin.natAdd j i)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let C (a b : ℕ) := {w : EuclideanSpace ℝ (Fin (j + k)) | π₁ w ∈ A a ∧ π₂ w ∈ B b}
  let F (a b : ℕ) (w : C a b) : X × Y :=
      (f a ⟨π₁ w.val, w.property.1⟩, g b ⟨π₂ w.val, w.property.2⟩)
  have hF (a b : ℕ) : ∃ K, LipschitzWith K (F a b) :=
    ⟨_, (((hKf a).comp ((π₁.toContinuousLinearMap.lipschitzWith.comp
      (LipschitzWith.subtypeVal (C a b))).subtype_mk fun w ↦ w.property.1)).prodMk
      ((hKg b).comp ((π₂.toContinuousLinearMap.lipschitzWith.comp
        (LipschitzWith.subtypeVal (C a b))).subtype_mk fun w ↦ w.property.2)))⟩
  refine ⟨fun n ↦ C (Nat.unpair n).1 (Nat.unpair n).2, fun n ↦ F (Nat.unpair n).1 (Nat.unpair n).2,
    fun n ↦ hF (Nat.unpair n).1 (Nat.unpair n).2, ?_⟩
  rw [Set.iUnion_unpair (fun a b ↦ range (F a b))]; rintro ⟨x, y⟩ ⟨hxS, hyT⟩
  obtain ⟨a, ua, rfl⟩ := mem_iUnion.mp (hcovS hxS); obtain ⟨b, vb, rfl⟩ := mem_iUnion.mp (hcovT hyT)
  let w : EuclideanSpace ℝ (Fin (j + k)) := WithLp.toLp 2 (Fin.append ua.val.ofLp vb.val.ofLp)
  have hw1 : π₁ w = ua.val := by ext i; exact Fin.append_left ua.val.ofLp vb.val.ofLp i
  have hw2 : π₂ w = vb.val := by ext i; exact Fin.append_right ua.val.ofLp vb.val.ofLp i
  exact mem_iUnion₂.mpr ⟨a, b, ⟨w, hw1 ▸ ua.property, hw2 ▸ vb.property⟩,
    Prod.ext (congrArg (f a) (Subtype.ext hw1)) (congrArg (g b) (Subtype.ext hw2))⟩

private lemma image_prodEquivSymm_withLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Set E) (T : Set F) :
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm '' (S ×ˢ T) =
      (WithLp.ofLp ⁻¹' (S ×ˢ T) : Set (WithLp 2 (E × F))) := by
  ext p; exact ⟨by rintro ⟨q, hq, rfl⟩; exact hq, fun hp ↦ ⟨p.ofLp, hp, rfl⟩⟩

/-- `WithLp 2 (E × F)` products of strictly countably rectifiable sets. -/
theorem IsCountableLipschitzImage.prodWithLp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j k : ℕ} {S : Set E} {T : Set F}
    (hS : IsCountableLipschitzImage j S) (hT : IsCountableLipschitzImage k T) :
    IsCountableLipschitzImage (j + k) (WithLp.ofLp ⁻¹' (S ×ˢ T) : Set (WithLp 2 (E × F))) :=
  image_prodEquivSymm_withLp S T ▸ (hS.prod hT).image
    ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm :
      E × F →L[ℝ] WithLp 2 (E × F)).lipschitzWith.lipschitzOnWith
end ProductRectifiability
end MeasureTheory

namespace TauCeti.CountablyRectifiable
section ProductRectifiability
/-- **Product rectifiability (right strict factor).** Assuming at least one of `X` or `Y` is
second-countable, if `S ⊆ X` is countably `j`-rectifiable and `T ⊆ Y` is strictly countably
`k`-rectifiable, then `S ×ˢ T` is countably `(j + k)`-rectifiable. -/
theorem prod_right_of_isCountableLipschitzImage {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither X Y] {j k : ℕ} {S : Set X} {T : Set Y}
    (hS : TauCeti.CountablyRectifiable j S) (hT : MeasureTheory.IsCountableLipschitzImage k T) :
    TauCeti.CountablyRectifiable (j + k) (S ×ˢ T) := by
  obtain ⟨A, f, hf, hnullS⟩ := TauCeti.countablyRectifiable_iff.mp hS
  let S₀ : Set X := S ∩ ⋃ a, range (f a); let N : Set X := S \ ⋃ a, range (f a)
  have hS₀ : MeasureTheory.IsCountableLipschitzImage j S₀ := ⟨A, f, hf, inter_subset_right⟩
  have hNT_null : μHE[j + k] (N ×ˢ T) = 0 := by
    rcases hT with ⟨B, g, hg, hcovT⟩; choose Kg hKg using hg
    refine measure_mono_null (t := ⋃ b, (fun p : X × B b ↦ (p.1, g b p.2)) ''
      (N ×ˢ (univ : Set (B b)))) (by
        rintro ⟨x, y⟩ ⟨hxN, hyT⟩; obtain ⟨b, vb, hvb⟩ := mem_iUnion.mp (hcovT hyT)
        exact mem_iUnion.mpr ⟨b, (x, vb), ⟨hxN, trivial⟩, Prod.ext rfl hvb⟩)
      (measure_iUnion_null fun b ↦ ?_)
    have hφ : LipschitzWith (max 1 (Kg b)) (fun p : X × B b ↦ (p.1, g b p.2)) :=
      (LipschitzWith.prod_fst (α := X) (β := B b)).prodMk
        (by simpa only [mul_one, Function.comp_def] using
          (hKg b).comp (LipschitzWith.prod_snd (α := X) (β := B b)))
    let ι : X × B b → X × EuclideanSpace ℝ (Fin k) := fun p ↦ (p.1, p.2.val)
    have hι : Isometry ι := fun _ _ ↦ rfl
    have hNB : μHE[j + k] (N ×ˢ (univ : Set (B b))) = 0 := by
      rw [← hι.euclideanHausdorffMeasure_image]
      exact measure_mono_null (by rintro _ ⟨⟨x, _⟩, ⟨hx, -⟩, rfl⟩; exact ⟨hx, trivial⟩)
        (MeasureTheory.euclideanHausdorffMeasure_prod_euclideanSpace_eq_zero k hnullS)
    exact nonpos_iff_eq_zero.mp
      ((hφ.lipschitzOnWith.euclideanHausdorffMeasure_image_le (j + k)).trans_eq
        (by rw [hNB, mul_zero]))
  have hunion : S ×ˢ T = (S₀ ×ˢ T) ∪ (N ×ˢ T) := by
    ext ⟨x, y⟩; simp only [mem_prod, mem_union, S₀, N, mem_inter_iff, Set.mem_sdiff]
    by_cases hx : x ∈ ⋃ a, range (f a) <;> tauto
  exact hunion ▸ (hS₀.prod hT).countablyRectifiable.union (of_null hNT_null)

/-- **Product rectifiability (left strict factor).** Assuming at least one of `X` or `Y` is
second-countable, if `S ⊆ X` is strictly countably `j`-rectifiable and `T ⊆ Y` is countably
`k`-rectifiable, then `S ×ˢ T` is countably `(j + k)`-rectifiable. -/
theorem prod_left_of_isCountableLipschitzImage {X Y : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither X Y] {j k : ℕ} {S : Set X} {T : Set Y}
    (hS : MeasureTheory.IsCountableLipschitzImage j S) (hT : TauCeti.CountablyRectifiable k T) :
    TauCeti.CountablyRectifiable (j + k) (S ×ˢ T) := by
  have : SecondCountableTopologyEither Y X :=
    ‹SecondCountableTopologyEither X Y›.out.elim (⟨Or.inr ·⟩) (⟨Or.inl ·⟩)
  have hswap : Isometry (Prod.swap : Y × X → X × Y) := fun _ _ ↦ by simp [Prod.edist_eq, max_comm]
  rw [← image_swap_prod T S, Nat.add_comm]
  exact (hT.prod_right_of_isCountableLipschitzImage hS).image hswap.lipschitzWith.lipschitzOnWith

/-- `WithLp 2 (E × F)` product rectifiability (right strict factor) when at least one of `E` or `F`
is second-countable. -/
theorem prodWithLp_right_of_isCountableLipschitzImage {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopologyEither E F] {j k : ℕ} {S : Set E}
    {T : Set F} (hS : TauCeti.CountablyRectifiable j S)
    (hT : MeasureTheory.IsCountableLipschitzImage k T) :
    TauCeti.CountablyRectifiable (j + k) (WithLp.ofLp ⁻¹' (S ×ˢ T) : Set (WithLp 2 (E × F))) :=
  MeasureTheory.image_prodEquivSymm_withLp S T ▸ (hS.prod_right_of_isCountableLipschitzImage
    hT).image ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm :
      E × F →L[ℝ] WithLp 2 (E × F)).lipschitzWith.lipschitzOnWith

/-- `WithLp 2 (E × F)` product rectifiability (left strict factor) when at least one of `E` or `F`
is second-countable. -/
theorem prodWithLp_left_of_isCountableLipschitzImage {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopologyEither E F] {j k : ℕ} {S : Set E}
    {T : Set F} (hS : MeasureTheory.IsCountableLipschitzImage j S)
    (hT : TauCeti.CountablyRectifiable k T) :
    TauCeti.CountablyRectifiable (j + k) (WithLp.ofLp ⁻¹' (S ×ˢ T) : Set (WithLp 2 (E × F))) :=
  MeasureTheory.image_prodEquivSymm_withLp S T ▸ (prod_left_of_isCountableLipschitzImage hS
    hT).image ((WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm :
      E × F →L[ℝ] WithLp 2 (E × F)).lipschitzWith.lipschitzOnWith
end ProductRectifiability
end TauCeti.CountablyRectifiable

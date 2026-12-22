module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Normed.Module.CoveringNumber
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Conformal Iterated Function Systems

Foundational theory of countable conformal iterated function systems (CIFSs) on finite-dimensional
real inner product spaces, following Mauldin–Urbański: conformal derivative norm multiplicativity,
finite word maps and the Open Set Condition, uniform bi-Lipschitz distortion bounds on compact
subsets of the ambient neighborhood, the symbolic coding map and limit set, cylinder diameter
bounds, non-degeneracy for nontrivial index sets, finiteness of words with large derivative,
bounded overlap of incomparable cylinders, and uniform covering number scaling bounds.

## Main declarations

- `IsConformalMap.norm_apply_eq`, `IsConformalMap.norm_comp_eq`: conformal norm scaling and
  operator-norm multiplicativity.
- `Dynamics.derivSupNorm`, `Dynamics.IsConformalIFS`: derivative supremum norm and CIFS axioms.
- `Dynamics.IsConformalIFS.exists_dist_bounds_on_compact`, `IsConformalIFS.exists_dist_bounds`:
  uniform bi-Lipschitz distortion bounds on compact subsets of `V`.
- `Dynamics.IsConformalIFS.codingMap`, `Dynamics.IsConformalIFS.limitSet`: symbolic coding map,
  semiconjugacy, continuity, and self-conformal limit set.
- `Dynamics.IsConformalIFS.exists_diam_image_X_bounds`, `exists_diam_image_limitSet_bounds`,
  `diam_limitSet_pos_of_nontrivial`: cylinder diameter bounds and non-degeneracy of the limit set.
- `Dynamics.IsConformalIFS.finite_derivSupNorm_ge`, `IsConformalIFS.exists_bounded_overlap`:
  large-derivative finiteness and bounded overlap of incomparable cylinders.
- `Dynamics.IsConformalIFS.exists_coveringNumber_wordMap_bounds`,
  `exists_coveringNumber_wordMap_diam_X_bounds`,
  `exists_coveringNumber_wordMap_diam_limitSet_bounds`: uniform covering number scaling bounds.
- `Dynamics.isConformalIFS_cantor`, `Dynamics.not_isConformalIFS_id`: non-vacuity witnesses on `ℝ`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Conformal Linear Map Norm Multiplicativity and CIFS Definition -/

section ConformalNorm

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Every conformal continuous linear map `L : E →L[ℝ] F` scales every vector's norm by `‖L‖`:
`‖L v‖ = ‖L‖ * ‖v‖`. -/
theorem _root_.IsConformalMap.norm_apply_eq {L : E →L[ℝ] F} (hL : IsConformalMap L) (v : E) :
    ‖L v‖ = ‖L‖ * ‖v‖ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [Subsingleton.elim v 0]
  · rcases hL with ⟨c, _, li, rfl⟩; simp [norm_smul]

/-- Operator norm multiplicativity `‖L₁.comp L₂‖ = ‖L₁‖ * ‖L₂‖` when `L₁` is conformal. -/
theorem _root_.IsConformalMap.norm_comp_eq {L₁ : F →L[ℝ] G} {L₂ : E →L[ℝ] F}
    (h₁ : IsConformalMap L₁) : ‖L₁.comp L₂‖ = ‖L₁‖ * ‖L₂‖ := by
  rcases subsingleton_or_nontrivial F with _ | _
  · simp [Subsingleton.elim L₁ 0, show L₂ = 0 by ext x; exact Subsingleton.elim _ _]
  · refine (L₁.comp L₂).opNorm_eq_of_bounds (by positivity)
      (fun x ↦ by
        rw [ContinuousLinearMap.comp_apply, h₁.norm_apply_eq, mul_assoc]
        exact mul_le_mul_of_nonneg_left (L₂.le_opNorm x) (norm_nonneg L₁))
      (fun N hN hbound ↦ ?_)
    have hpos : 0 < ‖L₁‖ := norm_pos_iff.mpr h₁.ne_zero
    rw [← le_div_iff₀' hpos]
    refine L₂.opNorm_le_bound (div_nonneg hN hpos.le) fun x ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hpos, ← h₁.norm_apply_eq]; exact hbound x

end ConformalNorm

section DerivSupNormDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The supremum derivative norm `‖S_w'‖ = ⨆ x : V, ‖fderiv ℝ (wordMap S w) x‖` over `V`. -/
noncomputable def derivSupNorm (S : ι → E → E) (V : Set E) (w : Word ι) : ℝ :=
  ⨆ x : V, ‖fderiv ℝ (wordMap S w) x‖

/-- Definitional unfolding of `Dynamics.derivSupNorm`. -/
lemma derivSupNorm_def (S : ι → E → E) (V : Set E) (w : Word ι) :
    derivSupNorm S V w = ⨆ x : V, ‖fderiv ℝ (wordMap S w) x‖ := rfl

/-- Over the empty word, `derivSupNorm S V [] = 1` when `V` is nonempty and `E` is nontrivial. -/
@[simp]
lemma derivSupNorm_nil [Nontrivial E] (S : ι → E → E) {V : Set E} (hV : V.Nonempty) :
    derivSupNorm S V [] = 1 := by have _ : Nonempty V := hV.to_subtype; simp [derivSupNorm]

/-- Every derivative norm on `V` is nonnegative, so `0 ≤ derivSupNorm S V w`. -/
lemma derivSupNorm_nonneg (S : ι → E → E) (V : Set E) (w : Word ι) :
    0 ≤ derivSupNorm S V w := Real.iSup_nonneg fun _ ↦ norm_nonneg _

end DerivSupNormDef

section CIFSDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*}

/-- A conformal iterated function system (CIFS) `S : ι → E → E` on a compact connected seed set
`X ⊆ E` with open bounded connected ambient neighborhood `V ⊇ X`, following Mauldin–Urbański
(1996) and Banaji–Fraser. -/
class IsConformalIFS (S : ι → E → E) (X V : Set E) : Prop where
  /-- The index set `ι` is countable. -/
  countable_index : Countable ι
  /-- The index set `ι` is nonempty. -/
  nonempty_index : Nonempty ι
  /-- The seed set `X` is compact. -/
  isCompact_X : IsCompact X
  /-- The seed set `X` is connected. -/
  isConnected_X : IsConnected X
  /-- The interior of `X` is nonempty. -/
  nonempty_interior_X : (interior X).Nonempty
  /-- Every branch maps `X` into `X`. -/
  mapsTo_X : ∀ i : ι, MapsTo (S i) X X
  /-- Open Set Condition invariance: every branch maps `interior X` into `interior X`. -/
  osc_mapsTo : ∀ i : ι, MapsTo (S i) (interior X) (interior X)
  /-- Open Set Condition disjointness: images `S i '' interior X` are pairwise disjoint. -/
  osc_pairwise : Pairwise fun i j ↦ Disjoint (S i '' interior X) (S j '' interior X)
  /-- Cone condition: uniform positive lower density of `interior X` at points of `X`. -/
  cone_pos : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ X, ∀ r ∈ Ioo (0 : ℝ) 1,
    c₀ * r ^ (Module.finrank ℝ E) ≤ (volume (ball x r ∩ interior X)).toReal
  /-- The ambient neighborhood `V` is open. -/
  isOpen_V : IsOpen V
  /-- The ambient neighborhood `V` is bounded. -/
  isBounded_V : Bornology.IsBounded V
  /-- The ambient neighborhood `V` is connected. -/
  isConnected_V : IsConnected V
  /-- The seed set `X` is contained in `V`. -/
  X_subset_V : X ⊆ V
  /-- Every branch maps `V` into `V`. -/
  mapsTo_V : ∀ i : ι, MapsTo (S i) V V
  /-- Every branch maps `V` onto an open subset of `E`. -/
  isOpen_image_V : ∀ i : ι, IsOpen (S i '' V)
  /-- Every branch is injective on `V`. -/
  injOn_V : ∀ i : ι, InjOn (S i) V
  /-- Every branch is continuously differentiable (`C¹`) on `V`. -/
  contDiffOn_V : ∀ i : ι, ContDiffOn ℝ 1 (S i) V
  /-- Uniform Hölder exponent `α > 0` for the Fréchet derivatives on `V`. -/
  holder_fderiv_V : ∃ α : ℝ, 0 < α ∧ ∀ i : ι, ∃ C : ℝ≥0,
    HolderOnWith C (Real.toNNReal α) (fun x ↦ fderiv ℝ (S i) x) V
  /-- Every branch is conformal at every point of `V`. -/
  conformalAt_V : ∀ i : ι, ∀ x ∈ V, ConformalAt (S i) x
  /-- Uniform strict derivative contraction `‖fderiv ℝ (S i) x‖ < ξ < 1` on `V`. -/
  contraction_lt_one : ∃ ξ ∈ Ioo (0 : ℝ) 1, ∀ i : ι, ∀ x ∈ V, ‖fderiv ℝ (S i) x‖ < ξ
  /-- Bounded Distortion Property (BDP) across all finite words `w` and points `x, y ∈ V`. -/
  bdp : ∃ K : ℝ, 1 ≤ K ∧ ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
    ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖

/-- Logical characterization of `Dynamics.IsConformalIFS` as the conjunction of its axioms. -/
@[grind =]
lemma isConformalIFS_iff {S : ι → E → E} {X V : Set E} :
    IsConformalIFS S X V ↔
      Countable ι ∧ Nonempty ι ∧ IsCompact X ∧ IsConnected X ∧ (interior X).Nonempty ∧
      (∀ i, MapsTo (S i) X X) ∧ (∀ i, MapsTo (S i) (interior X) (interior X)) ∧
      (Pairwise fun i j ↦ Disjoint (S i '' interior X) (S j '' interior X)) ∧
      (∃ c₀ > 0, ∀ x ∈ X, ∀ r ∈ Ioo (0 : ℝ) 1,
        c₀ * r ^ (Module.finrank ℝ E) ≤ (volume (ball x r ∩ interior X)).toReal) ∧
      IsOpen V ∧ Bornology.IsBounded V ∧ IsConnected V ∧ X ⊆ V ∧ (∀ i, MapsTo (S i) V V) ∧
      (∀ i, IsOpen (S i '' V)) ∧ (∀ i, InjOn (S i) V) ∧ (∀ i, ContDiffOn ℝ 1 (S i) V) ∧
      (∃ α > 0, ∀ i, ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal α) (fun x ↦ fderiv ℝ (S i) x) V) ∧
      (∀ i, ∀ x ∈ V, ConformalAt (S i) x) ∧
      (∃ ξ ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ x ∈ V, ‖fderiv ℝ (S i) x‖ < ξ) ∧
      (∃ K : ℝ, 1 ≤ K ∧ ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
        ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖) := by
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21⟩ <;> exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21⟩

/-! ### Section 2: Word Maps and Derivative Supremum Norms -/

variable {S : ι → E → E} {X V : Set E}

/-- The seed set `X` of a CIFS is nonempty. -/
lemma IsConformalIFS.nonempty_X (h : IsConformalIFS S X V) : X.Nonempty :=
  h.nonempty_interior_X.mono interior_subset

/-- The ambient open set `V` of a CIFS is nonempty. -/
lemma IsConformalIFS.nonempty_V (h : IsConformalIFS S X V) : V.Nonempty :=
  h.nonempty_X.mono h.X_subset_V

/-- Under `[Nontrivial E]`, `0 < Metric.diam X` since `interior X` is nonempty. -/
theorem IsConformalIFS.diam_X_pos [Nontrivial E] (h : IsConformalIFS S X V) : 0 < diam X := by
  obtain ⟨x, hx⟩ := h.nonempty_interior_X
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y := x + (r / (2 * ‖v‖)) • v
  have hdist : dist y x = r / 2 := by
    rw [dist_eq_norm, show y - x = (r / (2 * ‖v‖)) • v by simp [y], norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; field_simp
  exact (half_pos hr).trans_le (hdist ▸ dist_le_diam_of_mem h.isCompact_X.isBounded
    (interior_subset (hball (mem_ball.mpr (hdist ▸ half_lt_self hr)))) (interior_subset hx))

/-- Every finite word map preserves `X`. -/
lemma IsConformalIFS.wordMap_mapsTo_X (h : IsConformalIFS S X V) (w : Word ι) :
    MapsTo (wordMap S w) X X := by
  induction w with | nil => exact mapsTo_id X | cons i _ ih => exact (h.mapsTo_X i).comp ih

/-- Every finite word map preserves `interior X`. -/
lemma IsConformalIFS.wordMap_osc_mapsTo (h : IsConformalIFS S X V) (w : Word ι) :
    MapsTo (wordMap S w) (interior X) (interior X) := by
  induction w with | nil => exact mapsTo_id _ | cons i _ ih => exact (h.osc_mapsTo i).comp ih

/-- Every finite word map preserves `V`. -/
lemma IsConformalIFS.wordMap_mapsTo_V (h : IsConformalIFS S X V) (w : Word ι) :
    MapsTo (wordMap S w) V V := by
  induction w with | nil => exact mapsTo_id V | cons i _ ih => exact (h.mapsTo_V i).comp ih

/-- Every finite word map is injective on `V`. -/
theorem IsConformalIFS.wordMap_injOn_V (h : IsConformalIFS S X V) (w : Word ι) :
    InjOn (wordMap S w) V := by
  induction w with
  | nil => exact injOn_id V | cons i u ih => exact (h.injOn_V i).comp ih (h.wordMap_mapsTo_V u)

/-- Every finite word map is `C¹` on `V`. -/
theorem IsConformalIFS.wordMap_contDiffOn_V (h : IsConformalIFS S X V) (w : Word ι) :
    ContDiffOn ℝ 1 (wordMap S w) V := by
  induction w with
  | nil => exact contDiffOn_id
  | cons i u ih => rw [wordMap_cons]; exact (h.contDiffOn_V i).comp ih (h.wordMap_mapsTo_V u)

/-- Every finite word map is continuous on `X`. -/
lemma IsConformalIFS.wordMap_continuousOn_X (h : IsConformalIFS S X V) (w : Word ι) :
    ContinuousOn (wordMap S w) X := (h.wordMap_contDiffOn_V w).continuousOn.mono h.X_subset_V

/-- Every finite word map is conformal at every point of `V`. -/
theorem IsConformalIFS.wordMap_conformalAt_V (h : IsConformalIFS S X V) (w : Word ι) {x : E}
    (hx : x ∈ V) : ConformalAt (wordMap S w) x := by
  induction w generalizing x with
  | nil => exact conformalAt_id x
  | cons i u ih => exact (h.conformalAt_V i _ (h.wordMap_mapsTo_V u hx)).comp x (ih hx)

/-- Every finite word map sends any open subset `U ⊆ V` to an open set. -/
theorem IsConformalIFS.wordMap_isOpen_image_of_subset_V (h : IsConformalIFS S X V) (w : Word ι)
    {U : Set E} (hU : IsOpen U) (hUV : U ⊆ V) : IsOpen (wordMap S w '' U) := by
  induction w with
  | nil => simpa using hU
  | cons i u ih =>
      rw [wordMap_cons, image_comp, isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩
      have hzV : z ∈ V := ((image_mono hUV).trans (h.wordMap_mapsTo_V u).image_subset) hz
      have hstrict := ((h.contDiffOn_V i).contDiffAt
        (h.isOpen_V.mem_nhds hzV)).hasStrictFDerivAt_fderiv one_ne_zero
      have hsurj : LinearMap.range (fderiv ℝ (S i) z : E →ₗ[ℝ] E) = ⊤ :=
        LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
          (conformalAt_iff_isConformalMap_fderiv.mp (h.conformalAt_V i z hzV)).injective)
      rw [← hstrict.map_nhds_eq_of_surj hsurj]; exact Filter.image_mem_map (ih.mem_nhds hz)

/-- Every finite word map sends `V` to an open subset of `E`. -/
theorem IsConformalIFS.wordMap_isOpen_image_V (h : IsConformalIFS S X V) (w : Word ι) :
    IsOpen (wordMap S w '' V) := h.wordMap_isOpen_image_of_subset_V w h.isOpen_V Subset.rfl

/-- Open Set Condition for prefix-incomparable words: if `¬ u <+: v` and `¬ v <+: u`, then
`wordMap S u '' interior X` and `wordMap S v '' interior X` are disjoint. -/
theorem IsConformalIFS.wordMap_osc_pairwise (h : IsConformalIFS S X V) {u v : Word ι}
    (huv : ¬ u <+: v ∧ ¬ v <+: u) :
    Disjoint (wordMap S u '' interior X) (wordMap S v '' interior X) := by
  induction u generalizing v with
  | nil => exact (huv.1 List.nil_prefix).elim
  | cons i u' ih =>
      cases v with
      | nil => exact (huv.2 List.nil_prefix).elim
      | cons j v' =>
          rw [wordMap_cons, image_comp, wordMap_cons, image_comp]
          by_cases hij : i = j
          · subst hij
            have hdisj := ih ⟨fun hp ↦ huv.1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩),
              fun hp ↦ huv.2 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)⟩
            have hV : ∀ w, wordMap S w '' interior X ⊆ V := fun w ↦
              (image_mono (interior_subset.trans h.X_subset_V)).trans
                (h.wordMap_mapsTo_V w).image_subset
            exact disjoint_left.mpr fun _ ⟨a, ha, ha_eq⟩ ⟨b, hb, hb_eq⟩ ↦
              disjoint_left.mp hdisj ha
                (h.injOn_V i (hV v' hb) (hV u' ha) (hb_eq.trans ha_eq.symm) ▸ hb)
          · exact (h.osc_pairwise hij).mono (image_mono (h.wordMap_osc_mapsTo u').image_subset)
              (image_mono (h.wordMap_osc_mapsTo v').image_subset)

/-- Chain rule for `wordMap S (u ++ v)` at any `x ∈ V`. -/
lemma IsConformalIFS.fderiv_wordMap_append (h : IsConformalIFS S X V) (u v : Word ι) {x : E}
    (hx : x ∈ V) : fderiv ℝ (wordMap S (u ++ v)) x =
      (fderiv ℝ (wordMap S u) (wordMap S v x)).comp (fderiv ℝ (wordMap S v) x) := by
  rw [wordMap_append]
  exact fderiv_comp x (h.wordMap_conformalAt_V u (h.wordMap_mapsTo_V v hx)).differentiableAt
    (h.wordMap_conformalAt_V v hx).differentiableAt

/-- Norm multiplicativity for `fderiv ℝ (wordMap S (u ++ v)) x` on `V` via conformality. -/
lemma IsConformalIFS.norm_fderiv_wordMap_append (h : IsConformalIFS S X V) (u v : Word ι) {x : E}
    (hx : x ∈ V) : ‖fderiv ℝ (wordMap S (u ++ v)) x‖ =
      ‖fderiv ℝ (wordMap S u) (wordMap S v x)‖ * ‖fderiv ℝ (wordMap S v) x‖ := by
  rw [h.fderiv_wordMap_append u v hx]
  exact (conformalAt_iff_isConformalMap_fderiv.mp
    (h.wordMap_conformalAt_V u (h.wordMap_mapsTo_V v hx))).norm_comp_eq

/-- Exponential contraction bound `‖fderiv ℝ (wordMap S w) x‖ ≤ ξ ^ w.length` on `V`. -/
lemma IsConformalIFS.norm_fderiv_wordMap_le_pow (h : IsConformalIFS S X V) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hξ : ∀ i, ∀ y ∈ V, ‖fderiv ℝ (S i) y‖ ≤ ξ) (w : Word ι) {x : E} (hx : x ∈ V) :
    ‖fderiv ℝ (wordMap S w) x‖ ≤ ξ ^ w.length := by
  induction w generalizing x with
  | nil => rw [wordMap_nil, List.length_nil, pow_zero, (hasFDerivAt_id x).fderiv]
           exact ContinuousLinearMap.norm_id_le
  | cons i u ih =>
      rw [show i :: u = [i] ++ u from rfl, h.norm_fderiv_wordMap_append [i] u hx,
        List.length_append, List.length_singleton, pow_add, pow_one, wordMap_singleton]
      exact mul_le_mul (hξ i _ (h.wordMap_mapsTo_V u hx)) (ih hx) (norm_nonneg _) hξ0

/-- `fderiv` norms of `wordMap S w` on `V` are bounded above. -/
lemma IsConformalIFS.bddAbove_norm_fderiv_wordMap (h : IsConformalIFS S X V) (w : Word ι) :
    BddAbove (range fun x : V ↦ ‖fderiv ℝ (wordMap S w) x‖) := by
  obtain ⟨ξ, hξI, hξ⟩ := h.contraction_lt_one; refine ⟨ξ ^ w.length, ?_⟩; rintro _ ⟨x, rfl⟩
  exact h.norm_fderiv_wordMap_le_pow hξI.1.le (fun i y hy ↦ (hξ i y hy).le) w x.property

/-- Pointwise upper bound `‖fderiv ℝ (wordMap S w) x‖ ≤ derivSupNorm S V w` for `x ∈ V`. -/
theorem IsConformalIFS.le_derivSupNorm (h : IsConformalIFS S X V) (w : Word ι) {x : E}
    (hx : x ∈ V) : ‖fderiv ℝ (wordMap S w) x‖ ≤ derivSupNorm S V w :=
  le_ciSup (h.bddAbove_norm_fderiv_wordMap w) ⟨x, hx⟩

/-- Exponential decay of `derivSupNorm`: `derivSupNorm S V w ≤ ξ ^ w.length`. -/
theorem IsConformalIFS.derivSupNorm_le_pow (h : IsConformalIFS S X V) {ξ : ℝ} (hξ0 : 0 ≤ ξ)
    (hξ : ∀ i, ∀ y ∈ V, ‖fderiv ℝ (S i) y‖ ≤ ξ) (w : Word ι) :
    derivSupNorm S V w ≤ ξ ^ w.length :=
  have _ : Nonempty V := h.nonempty_V.to_subtype
  ciSup_le fun x ↦ h.norm_fderiv_wordMap_le_pow hξ0 hξ w x.property

/-- Strict positivity `0 < derivSupNorm S V w` over any nontrivial Euclidean space `E`. -/
theorem IsConformalIFS.derivSupNorm_pos [Nontrivial E] (h : IsConformalIFS S X V) (w : Word ι) :
    0 < derivSupNorm S V w :=
  let ⟨_, hx⟩ := h.nonempty_V
  (norm_pos_iff.mpr (conformalAt_iff_isConformalMap_fderiv.mp
    (h.wordMap_conformalAt_V w hx)).ne_zero).trans_le (h.le_derivSupNorm w hx)

/-- Bounded Distortion Property lower bound: `K⁻¹ * derivSupNorm S V w ≤ ‖fderiv ℝ (wordMap S w) x‖`
for every `x ∈ V`. -/
theorem IsConformalIFS.derivSupNorm_bdp_lower (h : IsConformalIFS S X V) {K : ℝ} (hK : 0 < K)
    (hbdp : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖)
    (w : Word ι) {x : E} (hx : x ∈ V) :
    K⁻¹ * derivSupNorm S V w ≤ ‖fderiv ℝ (wordMap S w) x‖ := by
  have _ : Nonempty V := h.nonempty_V.to_subtype
  rw [inv_mul_le_iff₀ hK, derivSupNorm_def]; exact ciSup_le fun y ↦ hbdp w x hx y.val y.property

/-- Submultiplicativity `derivSupNorm S V (u ++ v) ≤ derivSupNorm S V u * derivSupNorm S V v`. -/
theorem IsConformalIFS.derivSupNorm_append_le (h : IsConformalIFS S X V) (u v : Word ι) :
    derivSupNorm S V (u ++ v) ≤ derivSupNorm S V u * derivSupNorm S V v := by
  have _ : Nonempty V := h.nonempty_V.to_subtype
  refine ciSup_le fun x ↦ ?_; rw [h.norm_fderiv_wordMap_append u v x.property]
  exact mul_le_mul (h.le_derivSupNorm u (h.wordMap_mapsTo_V v x.property))
    (h.le_derivSupNorm v x.property) (norm_nonneg _) (derivSupNorm_nonneg S V u)

/-- Quasi-supermultiplicativity of `derivSupNorm` from conformality and BDP:
`K⁻¹ * derivSupNorm S V u * derivSupNorm S V v ≤ derivSupNorm S V (u ++ v)`. -/
theorem IsConformalIFS.le_derivSupNorm_append (h : IsConformalIFS S X V) {K : ℝ} (hK : 0 < K)
    (hbdp : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖) (u v : Word ι) :
    K⁻¹ * derivSupNorm S V u * derivSupNorm S V v ≤ derivSupNorm S V (u ++ v) := by
  have _ : Nonempty V := h.nonempty_V.to_subtype
  rcases eq_or_lt_of_le (derivSupNorm_nonneg S V u) with hu0 | hu_pos
  · simpa [← hu0] using derivSupNorm_nonneg S V (u ++ v)
  · have hKu : 0 < K⁻¹ * derivSupNorm S V u := mul_pos (inv_pos.mpr hK) hu_pos
    rw [← le_inv_mul_iff₀ hKu, derivSupNorm_def]
    refine ciSup_le fun x ↦ (le_inv_mul_iff₀ hKu).mpr ((mul_le_mul_of_nonneg_right
      (h.derivSupNorm_bdp_lower hK hbdp u (h.wordMap_mapsTo_V v x.property)) (norm_nonneg _)).trans
      ((h.norm_fderiv_wordMap_append u v x.property).symm ▸ h.le_derivSupNorm (u ++ v) x.property))

/-! ### Section 3: Compact Distortion Bounds -/

private lemma dist_wordMap_le_on_ball (h : IsConformalIFS S X V) {z : E} {r : ℝ}
    (hball : ball z r ⊆ V) (w : Word ι) {x y : E} (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    dist (wordMap S w x) (wordMap S w y) ≤ derivSupNorm S V w * dist x y := by
  simpa [dist_eq_norm] using (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p hp ↦
      (h.wordMap_conformalAt_V w (hball hp)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (fun p hp ↦ h.le_derivSupNorm w (hball hp)) hy hx

private lemma exists_dist_wordMap_le_on_V (h : IsConformalIFS S X V) {a b : E} (ha : a ∈ V)
    (hb : b ∈ V) : ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ w : Word ι,
      dist (wordMap S w a) (wordMap S w b) ≤ C_p * derivSupNorm S V w := by
  let W : Set E := {y ∈ V | ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ w : Word ι,
    dist (wordMap S w a) (wordMap S w y) ≤ C_p * derivSupNorm S V w}
  have hstep : ∀ {y z : E} {r : ℝ}, 0 < r → ball y r ⊆ V → z ∈ ball y r → ∀ w,
      dist (wordMap S w y) (wordMap S w z) ≤ derivSupNorm S V w * r := fun hr hb hz w ↦
    (dist_wordMap_le_on_ball h hb w (mem_ball_self hr) hz).trans (mul_le_mul_of_nonneg_left
      (by rw [dist_comm]; exact (mem_ball.mp hz).le) (derivSupNorm_nonneg S V w))
  have hW_open : IsOpen W := Metric.isOpen_iff.mpr fun y ⟨hyV, Cy, hCy, hbd⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h.isOpen_V y hyV
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, Cy + r, by linarith, fun w ↦ by
      linarith [dist_triangle (wordMap S w a) (wordMap S w y) (wordMap S w z), hbd w,
        hstep hr hball hz w]⟩⟩
  have hWc_open : IsOpen (V \ W) := Metric.isOpen_iff.mpr fun y ⟨hyV, hynot⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h.isOpen_V y hyV
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, fun ⟨_, Cz, hCz, hbd⟩ ↦ hynot ⟨hyV, Cz + r, by linarith,
      fun w ↦ by
        have hzy := hstep hr hball hz w; rw [dist_comm] at hzy
        linarith [dist_triangle (wordMap S w a) (wordMap S w z) (wordMap S w y), hbd w]⟩⟩⟩
  by_contra hnot
  obtain ⟨_, -, hpW, hpdiff⟩ := h.isConnected_V.isPreconnected W (V \ W) hW_open hWc_open
    (fun x hx ↦ by by_cases hxW : x ∈ W <;> [exact Or.inl hxW; exact Or.inr ⟨hx, hxW⟩])
    ⟨a, ha, ha, 0, le_rfl, fun _ ↦ by simp⟩ ⟨b, hb, hb, fun ⟨_, hC⟩ ↦ hnot hC⟩
  exact hpdiff.2 hpW

private lemma exists_upper_dist_bound_on_compact (h : IsConformalIFS S X V) {K₀ : Set E}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ V) : ∃ D₁ : ℝ, 1 ≤ D₁ ∧ ∀ w : Word ι,
      ∀ x ∈ K₀, ∀ y ∈ K₀,
        dist (wordMap S w x) (wordMap S w y) ≤ D₁ * derivSupNorm S V w * dist x y := by
  classical
  rcases K₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · exact ⟨1, le_rfl, fun _ _ hx ↦ hx.elim⟩
  obtain ⟨δ_K, hδ_pos, hδ_sub⟩ := hK₀_comp.exists_cthickening_subset_open h.isOpen_V hK₀_sub
  let r₁ : ℝ := δ_K / 2; have hr₁ : 0 < r₁ := half_pos hδ_pos
  have hr₁_ball : ∀ z ∈ K₀, ball z r₁ ⊆ V := fun z hz y hy ↦ hδ_sub
    (mem_cthickening_of_dist_le y z δ_K K₀ hz ((mem_ball.mp hy).le.trans (by dsimp [r₁]; linarith)))
  obtain ⟨cs, hcs_sub, hcs_fin, hcs_cov⟩ :=
    exists_finite_isCover_of_isCompact (ne_of_gt (Real.toNNReal_pos.mpr (half_pos hr₁))) hK₀_comp
  let Cfin : Finset E := hcs_fin.toFinset
  have hCf_sub : (Cfin : Set E) ⊆ K₀ := fun c hc ↦ hcs_sub (hcs_fin.mem_toFinset.mp hc)
  have hCf_cov : ∀ x ∈ K₀, ∃ c ∈ Cfin, dist x c < r₁ := fun x hx ↦ by
    obtain ⟨c, hc, hd⟩ := hcs_cov hx; refine ⟨c, hcs_fin.mem_toFinset.mpr hc, ?_⟩
    have htr := (ENNReal.toReal_le_toReal (edist_ne_top x c) ENNReal.coe_ne_top).mpr hd
    simp only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (half_pos hr₁).le] at htr; linarith
  choose C_p _ hC_le using fun p : Cfin × Cfin ↦ exists_dist_wordMap_le_on_V h
    (hK₀_sub (hCf_sub p.1.property)) (hK₀_sub (hCf_sub p.2.property))
  obtain ⟨c₀, hc₀, _⟩ := hCf_cov x₀ hx₀
  let C_max : ℝ := Finset.univ.sup' ⟨(⟨c₀, hc₀⟩, ⟨c₀, hc₀⟩), Finset.mem_univ _⟩ C_p
  let D₁ : ℝ := max 1 ((2 * r₁ + C_max) / r₁)
  refine ⟨D₁, le_max_left _ _, fun w x hx y hy ↦ ?_⟩
  by_cases hxy : dist x y < r₁
  · exact (dist_wordMap_le_on_ball h (hr₁_ball x hx) w (mem_ball_self hr₁)
      (by rwa [mem_ball, dist_comm])).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (derivSupNorm_nonneg S V w) (le_max_left _ _)) dist_nonneg)
  · push Not at hxy
    obtain ⟨c₁, hc₁, hxc₁⟩ := hCf_cov x hx; obtain ⟨c₂, hc₂, hyc₂⟩ := hCf_cov y hy
    have hb : ∀ z ∈ K₀, ∀ c ∈ Cfin, dist z c < r₁ →
        dist (wordMap S w z) (wordMap S w c) ≤ derivSupNorm S V w * r₁ := fun z hz c hc hzc ↦ by
      have := dist_wordMap_le_on_ball h (hr₁_ball c (hCf_sub hc)) w (mem_ball.mpr hzc)
        (mem_ball_self hr₁)
      exact this.trans (mul_le_mul_of_nonneg_left hzc.le (derivSupNorm_nonneg S V w))
    have h1 := hb x hx c₁ hc₁ hxc₁
    have h2 := (hC_le (⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩) w).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' C_p (Finset.mem_univ _)) (derivSupNorm_nonneg S V w))
    have h3 : dist (wordMap S w c₂) (wordMap S w y) ≤ derivSupNorm S V w * r₁ := by
      rw [dist_comm]; exact hb y hy c₂ hc₂ hyc₂
    calc dist (wordMap S w x) (wordMap S w y)
        ≤ ((2 * r₁ + C_max) / r₁) * derivSupNorm S V w * r₁ := by
          have := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
          convert this using 1; field_simp [hr₁.ne']; ring
      _ ≤ D₁ * derivSupNorm S V w * dist x y := mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (derivSupNorm_nonneg S V w)) hxy
          hr₁.le (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (derivSupNorm_nonneg S V w))

private lemma hasFDerivAt_invFunOn_wordMap [Nontrivial E] (h : IsConformalIFS S X V)
    (w : Word ι) {z : E} (hz : z ∈ V) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (Function.invFunOn (wordMap S w) V) L (wordMap S w z) ∧
      ‖L‖ ≤ ‖fderiv ℝ (wordMap S w) z‖⁻¹ := by
  have hstrict := ((h.wordMap_contDiffOn_V w).contDiffAt
    (h.isOpen_V.mem_nhds hz)).hasStrictFDerivAt_fderiv one_ne_zero
  rcases conformalAt_iff_isConformalMap_fderiv.mp (h.wordMap_conformalAt_V w hz) with
    ⟨c, hc, li, hli_eq⟩
  let lie := LinearIsometryEquiv.ofSurjective li
    (LinearMap.injective_iff_surjective.mp li.injective)
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofContinuousLinearMap
    (c • lie.toContinuousLinearMap) (c⁻¹ • lie.symm.toContinuousLinearMap)
    (by ext v; simp [smul_smul, inv_mul_cancel₀ hc])
    (by ext v; simp [smul_smul, mul_inv_cancel₀ hc])
  refine ⟨(e.symm : E →L[ℝ] E),
    (((show (e : E →L[ℝ] E) = fderiv ℝ (wordMap S w) z by ext v; simp [hli_eq, e, lie]).symm
      ▸ hstrict).to_local_left_inverse (eventually_of_mem (h.isOpen_V.mem_nhds hz)
      fun z' hz' ↦ (h.wordMap_injOn_V w).leftInvOn_invFunOn hz')).hasFDerivAt, ?_⟩
  rw [show ‖fderiv ℝ (wordMap S w) z‖ = |c| by
    rw [hli_eq, norm_smul, li.norm_toContinuousLinearMap, mul_one, Real.norm_eq_abs]]
  exact (e.symm : E →L[ℝ] E).opNorm_le_bound (inv_nonneg.mpr (abs_nonneg c)) fun v ↦ by
    change ‖c⁻¹ • lie.symm v‖ ≤ |c|⁻¹ * ‖v‖
    rw [norm_smul, lie.symm.norm_map, Real.norm_eq_abs, abs_inv]

private lemma ball_subset_image_wordMap_ball (h : IsConformalIFS S X V) {K_bdp : ℝ}
    (hK_pos : 0 < K_bdp)
    (hbdp : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K_bdp * ‖fderiv ℝ (wordMap S w) x‖)
    {x : E} {r : ℝ} (hr : 0 < r) (hcball : closedBall x r ⊆ V) (w : Word ι) :
    ball (wordMap S w x) (K_bdp⁻¹ * derivSupNorm S V w * r) ⊆ wordMap S w '' ball x r := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact fun _ _ ↦ ⟨x, mem_ball_self hr, Subsingleton.elim _ _⟩
  let CB := closedBall x r; let U := wordMap S w '' ball x r
  have hU_open : IsOpen U := h.wordMap_isOpen_image_of_subset_V w isOpen_ball
    (ball_subset_closedBall.trans hcball)
  have hcl_sub : closure U ⊆ wordMap S w '' CB :=
    IsClosed.closure_subset_iff ((isCompact_closedBall x r).image_of_continuousOn
      ((h.wordMap_contDiffOn_V w).continuousOn.mono hcball)).isClosed |>.mpr
      (image_mono ball_subset_closedBall)
  by_contra hnot; obtain ⟨z, hz_ball, hz_not⟩ := not_subset.mp hnot
  let Bz := ball (wordMap S w x) (K_bdp⁻¹ * derivSupNorm S V w * r)
  have hpos_c : 0 < K_bdp⁻¹ * derivSupNorm S V w :=
    mul_pos (inv_pos.mpr hK_pos) (h.derivSupNorm_pos w)
  have hwx_U : wordMap S w x ∈ U := ⟨x, mem_ball_self hr, rfl⟩
  have hfr_ne : (Bz ∩ (closure U \ U)).Nonempty := by
    by_contra hfr_emp
    obtain ⟨_, _, hpU, hpnot⟩ := (convex_ball (wordMap S w x) _).isPreconnected U (closure U)ᶜ
      hU_open isClosed_closure.isOpen_compl (fun p hp ↦ (em (p ∈ U)).imp_right fun hpU hc ↦
        hfr_emp ⟨p, hp, hc, hpU⟩) ⟨wordMap S w x, mem_ball_self (mul_pos hpos_c hr), hwx_U⟩
      ⟨z, hz_ball, fun hzcl ↦ hfr_emp ⟨z, hz_ball, hzcl, hz_not⟩⟩
    exact hpnot (subset_closure hpU)
  obtain ⟨_, hq_Bz, hq_cl, hq_notU⟩ := hfr_ne; obtain ⟨y, _, rfl⟩ := hcl_sub hq_cl
  let seg : ℝ → E := AffineMap.lineMap (wordMap S w x) (wordMap S w y)
  obtain ⟨t₁, ⟨ht₁_Icc, hseg_t₁_notU⟩, ht₁_min⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right
      (hU_open.isClosed_compl.preimage AffineMap.lineMap_continuous)).exists_isLeast
      ⟨1, right_mem_Icc.mpr zero_le_one, by simpa [seg] using hq_notU⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_Icc.1 fun h0 ↦
    hseg_t₁_notU (by rw [← h0]; simpa [seg] using hwx_U)
  have hseg_U : ∀ s ∈ Ico (0 : ℝ) t₁, seg s ∈ U := fun s hs ↦ by
    by_contra hsnot; exact hs.2.not_ge (ht₁_min ⟨⟨hs.1, hs.2.le.trans ht₁_Icc.2⟩, hsnot⟩)
  obtain ⟨y₁, hy₁_CB, hy₁_eq⟩ := hcl_sub (closure_mono (s := seg '' Ico 0 t₁)
    (fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hseg_U s hs)
    (image_closure_subset_closure_image (f := seg) AffineMap.lineMap_continuous
      (mem_image_of_mem seg (by rw [closure_Ico ht₁_pos.ne]; exact right_mem_Icc.mpr ht₁_pos.le))))
  have hy₁_sphere : dist y₁ x = r := le_antisymm (mem_closedBall.mp hy₁_CB)
    (not_lt.mp (mem_ball.not.mp fun hy₁B ↦
      hseg_t₁_notU (show seg t₁ ∈ U by rw [← hy₁_eq]; exact ⟨y₁, hy₁B, rfl⟩)))
  have hseg_CB : ∀ s ∈ Icc (0 : ℝ) t₁, seg s ∈ wordMap S w '' CB := fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h_eq ↦ h_eq ▸ ⟨y₁, hy₁_CB, hy₁_eq⟩)
      fun hlt ↦ image_mono ball_subset_closedBall (hseg_U s ⟨hs.1, hlt⟩)
  let g : E → E := Function.invFunOn (wordMap S w) V
  let M_lip : ℝ := (K_bdp⁻¹ * derivSupNorm S V w)⁻¹ * dist (wordMap S w y) (wordMap S w x)
  choose d hd hd_norm using fun s : Icc (0 : ℝ) t₁ ↦ show ∃ d : E,
      HasDerivAt (g ∘ seg) d s.val ∧ ‖d‖ ≤ M_lip from by
    obtain ⟨z', hz'_CB, hz'_eq⟩ := hseg_CB s.val s.property
    obtain ⟨L, hL, hL_norm⟩ := hasFDerivAt_invFunOn_wordMap h w (hcball hz'_CB)
    refine ⟨L (wordMap S w y - wordMap S w x), ?_, (L.le_opNorm _).trans (by
      rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hL_norm.trans
        (inv_anti₀ hpos_c (h.derivSupNorm_bdp_lower hK_pos hbdp w (hcball hz'_CB)))) dist_nonneg)⟩
    convert ((hz'_eq ▸ hL).comp s.val AffineMap.hasDerivAt_lineMap.hasFDerivAt).hasDerivAt using 1
    simp
  have hsub_le := norm_image_sub_le_of_norm_deriv_le_segment' (f := g ∘ seg)
    (f' := fun s ↦ if hs : s ∈ Icc (0 : ℝ) t₁ then d ⟨s, hs⟩ else 0)
    (fun s hs ↦ by rw [dite_eq_left hs]; exact (hd ⟨s, hs⟩).hasDerivWithinAt)
    (fun s hs ↦ by rw [dite_eq_left ⟨hs.1, hs.2.le⟩]; exact hd_norm ⟨s, ⟨hs.1, hs.2.le⟩⟩)
    t₁ (right_mem_Icc.mpr ht₁_pos.le)
  rw [(show (g ∘ seg) 0 = x by
        simpa [seg, g] using
          (h.wordMap_injOn_V w).leftInvOn_invFunOn (hcball (mem_closedBall_self hr.le))),
      (show (g ∘ seg) t₁ = y₁ by
        simp only [Function.comp_apply, g]
        rw [← hy₁_eq, (h.wordMap_injOn_V w).leftInvOn_invFunOn (hcball hy₁_CB)]),
      ← dist_eq_norm, hy₁_sphere, sub_zero] at hsub_le
  linarith [(inv_mul_lt_iff₀ hpos_c).mpr (mem_ball.mp hq_Bz),
    mul_le_mul_of_nonneg_left ht₁_Icc.2 (show 0 ≤ M_lip by positivity)]

private lemma exists_lower_dist_bound_on_compact (h : IsConformalIFS S X V) {K₀ : Set E}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ V) : ∃ D₂ : ℝ, 1 ≤ D₂ ∧ ∀ w : Word ι,
      ∀ x ∈ K₀, ∀ y ∈ K₀,
        D₂⁻¹ * derivSupNorm S V w * dist x y ≤ dist (wordMap S w x) (wordMap S w y) := by
  rcases K₀.eq_empty_or_nonempty with rfl | _; · exact ⟨1, le_rfl, fun _ _ hx ↦ hx.elim⟩
  obtain ⟨K_bdp, hK_ge1, hbdp⟩ := h.bdp; have hK_pos : 0 < K_bdp := zero_lt_one.trans_le hK_ge1
  obtain ⟨δ_K, hδ_pos, hδ_sub⟩ := hK₀_comp.exists_cthickening_subset_open h.isOpen_V hK₀_sub
  let r₀ : ℝ := δ_K / 2; have hr₀ : 0 < r₀ := half_pos hδ_pos
  have hr₀_cball : ∀ x ∈ K₀, closedBall x r₀ ⊆ V := fun x hx y hy ↦ hδ_sub
    (mem_cthickening_of_dist_le y x δ_K K₀ hx
      ((mem_closedBall.mp hy).trans (by dsimp [r₀]; linarith)))
  let M_K : ℝ := max r₀ (diam K₀); have hM_pos : 0 < M_K := hr₀.trans_le (le_max_left _ _)
  let D₂ : ℝ := max 1 (K_bdp * (M_K / r₀))
  refine ⟨D₂, le_max_left _ _, fun w x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne; · simp
  let r : ℝ := min r₀ (dist x y); have hr : 0 < r := lt_min hr₀ (dist_pos.mpr hne)
  have hcball : closedBall x r ⊆ V :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hr₀_cball x hx)
  have hlow_r : K_bdp⁻¹ * derivSupNorm S V w * r ≤ dist (wordMap S w x) (wordMap S w y) := by
    rw [dist_comm]; refine not_lt.mp (mem_ball.not.mp fun hmem ↦ ?_)
    obtain ⟨z, hz, hzy⟩ := ball_subset_image_wordMap_ball h hK_pos hbdp hr hcball w hmem
    exact (by rw [mem_ball, dist_comm]; exact not_lt.mpr (min_le_right _ _) : y ∉ ball x r)
      (h.wordMap_injOn_V w (ball_subset_closedBall.trans hcball hz) (hK₀_sub hy) hzy ▸ hz)
  have hr_ge : (M_K / r₀)⁻¹ * dist x y ≤ r := by
    dsimp [r]; rw [inv_div]
    rcases le_total (dist x y) r₀ with hle | hge
    · rw [min_eq_right hle]; exact mul_le_of_le_one_left dist_nonneg
        (div_le_one_of_le₀ (le_max_left _ _) hM_pos.le)
    · rw [min_eq_left hge, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      exact mul_le_mul_of_nonneg_left
        ((dist_le_diam_of_mem hK₀_comp.isBounded hx hy).trans (le_max_right r₀ _)) hr₀.le
  have hD₂_inv : D₂⁻¹ * dist x y ≤ K_bdp⁻¹ * r := (mul_le_mul_of_nonneg_right
    (inv_anti₀ (mul_pos hK_pos (div_pos hM_pos hr₀)) (le_max_right _ _)) dist_nonneg).trans
    (by rw [mul_inv, mul_assoc]; exact mul_le_mul_of_nonneg_left hr_ge (inv_nonneg.mpr hK_pos.le))
  linarith [mul_le_mul_of_nonneg_left hD₂_inv (derivSupNorm_nonneg S V w)]

/-- **Uniform Compact Distortion Bounds**: for any compact `K₀ ⊆ V`, there exists `D ≥ 1` such
that every finite word map `wordMap S w` is bi-Lipschitz on `K₀` with lower factor
`D⁻¹ * derivSupNorm S V w` and upper factor `D * derivSupNorm S V w`. -/
theorem IsConformalIFS.exists_dist_bounds_on_compact (h : IsConformalIFS S X V) {K₀ : Set E}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ V) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w : Word ι, ∀ x ∈ K₀, ∀ y ∈ K₀,
      D⁻¹ * derivSupNorm S V w * dist x y ≤ dist (wordMap S w x) (wordMap S w y) ∧
        dist (wordMap S w x) (wordMap S w y) ≤ D * derivSupNorm S V w * dist x y := by
  obtain ⟨D₁, hD₁, hup⟩ := exists_upper_dist_bound_on_compact h hK₀_comp hK₀_sub
  obtain ⟨D₂, hD₂, hlow⟩ := exists_lower_dist_bound_on_compact h hK₀_comp hK₀_sub
  exact ⟨max D₁ D₂, hD₁.trans (le_max_left _ _), fun w x hx y hy ↦
    ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hD₂)
      (le_max_right _ _)) (derivSupNorm_nonneg S V w)) dist_nonneg).trans (hlow w x hx y hy),
    (hup w x hx y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (derivSupNorm_nonneg S V w)) dist_nonneg)⟩⟩

/-- **Uniform Seed Distortion Bounds**: there exists `D ≥ 1` such that for all finite words `w`
and `x, y ∈ X`, `D⁻¹ * derivSupNorm S V w * dist x y ≤ dist (wordMap S w x) (wordMap S w y) ≤
D * derivSupNorm S V w * dist x y`. -/
theorem IsConformalIFS.exists_dist_bounds (h : IsConformalIFS S X V) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w : Word ι, ∀ x ∈ X, ∀ y ∈ X,
      D⁻¹ * derivSupNorm S V w * dist x y ≤ dist (wordMap S w x) (wordMap S w y) ∧
        dist (wordMap S w x) (wordMap S w y) ≤ D * derivSupNorm S V w * dist x y :=
  h.exists_dist_bounds_on_compact h.isCompact_X h.X_subset_V

/-! ### Section 4: Symbolic Coding Map and Limit Set -/

/-- Every finite-word seed cylinder `wordMap S w '' X` of a CIFS is compact. -/
lemma IsConformalIFS.isCompact_wordMap_image_X (h : IsConformalIFS S X V) (w : Word ι) :
    IsCompact (wordMap S w '' X) := h.isCompact_X.image_of_continuousOn (h.wordMap_continuousOn_X w)

/-- Diameter contraction of finite-word seed cylinders along infinite sequences. -/
lemma IsConformalIFS.exists_diam_wordMap_le_pow (h : IsConformalIFS S X V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ξ ∈ Ioo (0 : ℝ) 1, ∀ w : Word ι,
      diam (wordMap S w '' X) ≤ C * ξ ^ w.length := by
  obtain ⟨D, hD, hdist⟩ := h.exists_dist_bounds; obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  refine ⟨D * diam X, mul_nonneg (zero_le_one.trans hD) diam_nonneg, ξ, hξ, fun w ↦
    diam_le_of_forall_dist_le (mul_nonneg (mul_nonneg (zero_le_one.trans hD) diam_nonneg)
      (pow_nonneg hξ.1.le _)) fun _ hx' _ hy' ↦ ?_⟩
  rcases hx' with ⟨x, hx, rfl⟩; rcases hy' with ⟨y, hy, rfl⟩
  exact (hdist w x hx y hy).2.trans (by
    calc D * derivSupNorm S V w * dist x y ≤ D * ξ ^ w.length * diam X := mul_le_mul
          (mul_le_mul_of_nonneg_left (h.derivSupNorm_le_pow hξ.1.le (fun i y hy ↦ (hξ_lt i y hy).le)
            w) (zero_le_one.trans hD)) (dist_le_diam_of_mem h.isCompact_X.isBounded hx hy)
          dist_nonneg (mul_nonneg (zero_le_one.trans hD) (pow_nonneg hξ.1.le _))
      _ = D * diam X * ξ ^ w.length := by ring)

/-- For every infinite coding sequence `ω : ℕ → ι`, the decreasing sequence of compact cylinders
`wordMap S (seqRestrict ω n) '' X` intersects in a unique point. -/
theorem IsConformalIFS.existsUnique_mem_iInter_wordMap_seqRestrict (h : IsConformalIFS S X V)
    (ω : ℕ → ι) : ∃! x : E, x ∈ ⋂ n : ℕ, wordMap S (seqRestrict ω n) '' X := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ wordMap S (seqRestrict ω n) '' X)
    (fun n ↦ by rw [seqRestrict_succ_append, wordMap_append, image_comp]
                exact image_mono (h.mapsTo_X _).image_subset)
    (fun _ ↦ h.nonempty_X.image _) (h.isCompact_wordMap_image_X _)
    (fun _ ↦ (h.isCompact_wordMap_image_X _).isClosed)
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  obtain ⟨C, _, ξ, hξ, hdiam⟩ := h.exists_diam_wordMap_le_pow
  have htend : Tendsto (fun n : ℕ ↦ C * ξ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦
    (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded
      (mem_iInter.mp hy n) (mem_iInter.mp hx n)).trans
      (by simpa [length_seqRestrict] using hdiam (seqRestrict ω n)))

/-- The symbolic coding map `π : (ℕ → ι) → E` sending `ω` to the unique point in
`⋂ n : ℕ, wordMap S (seqRestrict ω n) '' X`. -/
noncomputable def IsConformalIFS.codingMap (h : IsConformalIFS S X V) (ω : ℕ → ι) : E :=
  (h.existsUnique_mem_iInter_wordMap_seqRestrict ω).choose

/-- For every `ω : ℕ → ι` and `n : ℕ`, `h.codingMap ω ∈ wordMap S (seqRestrict ω n) '' X`. -/
lemma IsConformalIFS.codingMap_mem_wordMap_image (h : IsConformalIFS S X V) (ω : ℕ → ι) (n : ℕ) :
    h.codingMap ω ∈ wordMap S (seqRestrict ω n) '' X :=
  mem_iInter.mp (h.existsUnique_mem_iInter_wordMap_seqRestrict ω).choose_spec.1 n

/-- Every coded point lies in `X`. -/
lemma IsConformalIFS.codingMap_mem_X (h : IsConformalIFS S X V) (ω : ℕ → ι) :
    h.codingMap ω ∈ X := by simpa using h.codingMap_mem_wordMap_image ω 0

/-- The intersection `⋂ n : ℕ, wordMap S (seqRestrict ω n) '' X` equals `{h.codingMap ω}`. -/
theorem IsConformalIFS.iInter_wordMap_seqRestrict_eq_singleton (h : IsConformalIFS S X V)
    (ω : ℕ → ι) : (⋂ n : ℕ, wordMap S (seqRestrict ω n) '' X) = {h.codingMap ω} := by
  ext y; exact ⟨(h.existsUnique_mem_iInter_wordMap_seqRestrict ω).choose_spec.2 y,
    fun hy ↦ hy.symm ▸ (h.existsUnique_mem_iInter_wordMap_seqRestrict ω).choose_spec.1⟩

/-- Shifting the intersection index by `1` (`⋂_{n ≥ 1}`) yields the same singleton. -/
theorem IsConformalIFS.iInter_succ_wordMap_seqRestrict_eq_singleton (h : IsConformalIFS S X V)
    (ω : ℕ → ι) : (⋂ n : ℕ, wordMap S (seqRestrict ω (n + 1)) '' X) = {h.codingMap ω} := by
  rw [← h.iInter_wordMap_seqRestrict_eq_singleton ω]; ext y; simp only [mem_iInter]
  exact ⟨fun hy n ↦ match n with
    | 0 => let ⟨_, hz, hz_eq⟩ := hy 0; hz_eq ▸ by simpa using h.mapsTo_X (ω 0) hz
    | m + 1 => hy m, fun hy n ↦ hy (n + 1)⟩

/-- Semiconjugacy of `codingMap` with `seqPrepend`: `π (i :: ω) = S i (π ω)`. -/
@[simp]
theorem IsConformalIFS.codingMap_seqPrepend (h : IsConformalIFS S X V) (i : ι) (ω : ℕ → ι) :
    h.codingMap (seqPrepend i ω) = S i (h.codingMap ω) := by
  symm; refine (h.existsUnique_mem_iInter_wordMap_seqRestrict (seqPrepend i ω)).choose_spec.2 _
    (mem_iInter.mpr fun n ↦ ?_)
  cases n with
  | zero => simpa using h.mapsTo_X i (h.codingMap_mem_X ω)
  | succ m => rw [seqRestrict_seqPrepend_succ, wordMap_cons, image_comp]
              exact mem_image_of_mem (S i) (h.codingMap_mem_wordMap_image ω m)

/-- Semiconjugacy of `codingMap` with finite-word prepending `seqAppendWord`. -/
@[simp]
theorem IsConformalIFS.codingMap_seqAppendWord (h : IsConformalIFS S X V) (w : Word ι)
    (ω : ℕ → ι) : h.codingMap (seqAppendWord w ω) = wordMap S w (h.codingMap ω) := by
  induction w with | nil => rfl | cons i _ ih => simp [ih]

/-- Continuity of `IsConformalIFS.codingMap` for the product topology over discrete `ι`. -/
theorem IsConformalIFS.continuous_codingMap (h : IsConformalIFS S X V) [TopologicalSpace ι]
    [DiscreteTopology ι] : Continuous h.codingMap :=
  continuous_iff_continuousAt.mpr fun ω ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨C, _, ξ, hξ, hdiam⟩ := h.exists_diam_wordMap_le_pow
    obtain ⟨N, hN⟩ := (((tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2)).eventually (gt_mem_nhds
      (by simpa [mul_zero] using hε))).exists
    have hopen : IsOpen {ω' : ℕ → ι | ∀ k < N, ω' k = ω k} :=
      (show {ω' : ℕ → ι | ∀ k < N, ω' k = ω k} =
          ⋂ k ∈ Finset.range N, (fun f : ℕ → ι ↦ f k) ⁻¹' {ω k} by ext; simp) ▸
        isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage (continuous_apply k)
    refine mem_of_superset (hopen.mem_nhds fun _ _ ↦ rfl) fun ω' hω' ↦ ?_
    have haux : ∀ m (f g : ℕ → ι), (∀ k < m, f k = g k) → seqRestrict f m = seqRestrict g m :=
      fun m ↦ Nat.rec (fun _ _ _ ↦ rfl) (fun m ih f g hfg ↦ by
        rw [seqRestrict_succ, seqRestrict_succ, hfg 0 m.zero_lt_succ]
        exact congr_arg _ (ih _ _ fun k hk ↦ hfg (k + 1) (Nat.succ_lt_succ hk))) m
    have hdiamN : diam (wordMap S (seqRestrict ω N) '' X) ≤ C * ξ ^ N := by
      simpa [length_seqRestrict] using hdiam (seqRestrict ω N)
    exact (dist_le_diam_of_mem (h.isCompact_wordMap_image_X _).isBounded
      (haux N ω' ω hω' ▸ h.codingMap_mem_wordMap_image ω' N)
      (h.codingMap_mem_wordMap_image ω N)).trans_lt (hdiamN.trans_lt hN)

/-- The limit set (attractor) `F` of a conformal IFS `S`, defined as `Set.range h.codingMap`. -/
noncomputable def IsConformalIFS.limitSet (h : IsConformalIFS S X V) : Set E :=
  range h.codingMap

/-- Definitional unfolding of `IsConformalIFS.limitSet`. -/
lemma IsConformalIFS.limitSet_def (h : IsConformalIFS S X V) :
    h.limitSet = range h.codingMap := rfl

/-- Characterization of `h.limitSet` as
`⋃ ω : ℕ → ι, ⋂ n : ℕ, wordMap S (seqRestrict ω n) '' X`. -/
theorem IsConformalIFS.limitSet_eq_iUnion_iInter (h : IsConformalIFS S X V) :
    h.limitSet = ⋃ ω : ℕ → ι, ⋂ n : ℕ, wordMap S (seqRestrict ω n) '' X := by
  ext x; simp [IsConformalIFS.limitSet, h.iInter_wordMap_seqRestrict_eq_singleton, eq_comm]

/-- Positive-index variant `⋃ ω : ℕ → ι, ⋂ n : ℕ, wordMap S (seqRestrict ω (n + 1)) '' X`. -/
theorem IsConformalIFS.limitSet_eq_iUnion_iInter_succ (h : IsConformalIFS S X V) :
    h.limitSet = ⋃ ω : ℕ → ι, ⋂ n : ℕ, wordMap S (seqRestrict ω (n + 1)) '' X := by
  rw [h.limitSet_eq_iUnion_iInter]; exact iUnion_congr fun ω ↦ by
    rw [h.iInter_wordMap_seqRestrict_eq_singleton, h.iInter_succ_wordMap_seqRestrict_eq_singleton]

/-- The limit set of a CIFS is nonempty. -/
theorem IsConformalIFS.limitSet_nonempty (h : IsConformalIFS S X V) : h.limitSet.Nonempty :=
  let ⟨i₀⟩ := h.nonempty_index; ⟨h.codingMap (fun _ ↦ i₀), mem_range_self _⟩

/-- The limit set of a CIFS is contained in the seed set `X`. -/
theorem IsConformalIFS.limitSet_subset_X (h : IsConformalIFS S X V) : h.limitSet ⊆ X :=
  fun _ ⟨ω, hω⟩ ↦ hω ▸ h.codingMap_mem_X ω

/-- The limit set of a CIFS is bounded. -/
theorem IsConformalIFS.isBounded_limitSet (h : IsConformalIFS S X V) :
    Bornology.IsBounded h.limitSet := h.isCompact_X.isBounded.subset h.limitSet_subset_X

/-- Self-conformal invariance of the limit set: `F = ⋃ i : ι, S i '' F`. -/
theorem IsConformalIFS.limitSet_eq_iUnion (h : IsConformalIFS S X V) :
    h.limitSet = ⋃ i : ι, S i '' h.limitSet := by
  ext x; simp only [IsConformalIFS.limitSet, mem_range, mem_iUnion, mem_image]
  exact ⟨fun ⟨ω, hω⟩ ↦ ⟨ω 0, h.codingMap (seqShift ω), ⟨seqShift ω, rfl⟩,
    by rw [← h.codingMap_seqPrepend, seqPrepend_zero_seqShift, hω]⟩,
    fun ⟨i, y, ⟨ω, hy⟩, hyx⟩ ↦ ⟨seqPrepend i ω, by rw [h.codingMap_seqPrepend, hy, hyx]⟩⟩

/-- Every finite-word cylinder of `h.limitSet` is contained in `h.limitSet`. -/
lemma IsConformalIFS.image_wordMap_limitSet_subset (h : IsConformalIFS S X V) (w : Word ι) :
    wordMap S w '' h.limitSet ⊆ h.limitSet :=
  fun _ ⟨_, ⟨ω, hω⟩, h'⟩ ↦ ⟨seqAppendWord w ω, by rw [h.codingMap_seqAppendWord, hω, h']⟩

/-- Every finite-word cylinder of `h.limitSet` is contained in `wordMap S w '' X`. -/
lemma IsConformalIFS.image_wordMap_limitSet_subset_image_X (h : IsConformalIFS S X V)
    (w : Word ι) : wordMap S w '' h.limitSet ⊆ wordMap S w '' X := image_mono h.limitSet_subset_X

/-! ### Section 5: Cylinder Diameters, Non-Degeneracy, Finiteness, and Bounded Overlap -/

private lemma exists_diam_image_subset_bounds (h : IsConformalIFS S X V) {Y : Set E}
    (hYX : Y ⊆ X) (hdiamY : 0 < diam Y) : ∃ D : ℝ, 1 ≤ D ∧ ∀ w : Word ι,
      D⁻¹ * derivSupNorm S V w ≤ diam (wordMap S w '' Y) ∧
        diam (wordMap S w '' X) ≤ D * derivSupNorm S V w := by
  obtain ⟨D₀, hD₀, hdist⟩ := h.exists_dist_bounds; have hD₀p : 0 < D₀ := zero_lt_one.trans_le hD₀
  obtain ⟨x₁, hx₁, x₂, hx₂, hdx⟩ : ∃ x₁ ∈ Y, ∃ x₂ ∈ Y, diam Y / 2 ≤ dist x₁ x₂ := by
    by_contra hnot; push Not at hnot
    linarith [diam_le_of_forall_dist_le (half_pos hdiamY).le fun x hx y hy ↦ (hnot x hx y hy).le]
  let D : ℝ := max 1 (max (D₀ * diam X) (2 * D₀ / diam Y))
  refine ⟨D, le_max_left _ _, fun w ↦ ⟨?_, diam_le_of_forall_dist_le
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (derivSupNorm_nonneg S V w))
    fun _ hx' _ hy' ↦ by
      rcases hx' with ⟨x, hx, rfl⟩; rcases hy' with ⟨y, hy, rfl⟩
      exact (hdist w x hx y hy).2.trans (by
        rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
          (dist_le_diam_of_mem h.isCompact_X.isBounded hx hy) hD₀p.le).trans
          ((le_max_left _ _).trans (le_max_right _ _))) (derivSupNorm_nonneg S V w))⟩⟩
  have hinv_le : D⁻¹ ≤ diam Y / (2 * D₀) := by
    simpa [inv_div] using inv_anti₀ (div_pos (by positivity) hdiamY)
      ((le_max_right _ _).trans (le_max_right _ _))
  calc D⁻¹ * derivSupNorm S V w ≤ D₀⁻¹ * derivSupNorm S V w * (diam Y / 2) := by
        have := mul_le_mul_of_nonneg_right hinv_le (derivSupNorm_nonneg S V w)
        convert this using 1; field_simp [hD₀p.ne']
    _ ≤ dist (wordMap S w x₁) (wordMap S w x₂) := (mul_le_mul_of_nonneg_left hdx
        (mul_nonneg (inv_nonneg.mpr hD₀p.le) (derivSupNorm_nonneg S V w))).trans
        (hdist w x₁ (hYX hx₁) x₂ (hYX hx₂)).1
    _ ≤ diam (wordMap S w '' Y) := dist_le_diam_of_mem
        ((h.isCompact_wordMap_image_X w).isBounded.subset (image_mono hYX))
        (mem_image_of_mem _ hx₁) (mem_image_of_mem _ hx₂)

/-- **Seed Cylinder Diameter Bounds**: under `[Nontrivial E]`, there exists `D ≥ 1` such that
`D⁻¹ * derivSupNorm S V w ≤ diam (wordMap S w '' X) ≤ D * derivSupNorm S V w` for every `w`. -/
theorem IsConformalIFS.exists_diam_image_X_bounds [Nontrivial E] (h : IsConformalIFS S X V) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w : Word ι,
      D⁻¹ * derivSupNorm S V w ≤ diam (wordMap S w '' X) ∧
        diam (wordMap S w '' X) ≤ D * derivSupNorm S V w :=
  exists_diam_image_subset_bounds h Subset.rfl h.diam_X_pos

/-- **Limit-Set Cylinder Diameter Bounds**: when `0 < Metric.diam h.limitSet`, there exists
`D ≥ 1` such that `D⁻¹ * derivSupNorm S V w ≤ diam (wordMap S w '' h.limitSet) ≤
diam (wordMap S w '' X) ≤ D * derivSupNorm S V w` for every finite word `w`. -/
theorem IsConformalIFS.exists_diam_image_limitSet_bounds (h : IsConformalIFS S X V)
    (hdiamF : 0 < diam h.limitSet) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w : Word ι,
      D⁻¹ * derivSupNorm S V w ≤ diam (wordMap S w '' h.limitSet) ∧
        diam (wordMap S w '' h.limitSet) ≤ diam (wordMap S w '' X) ∧
        diam (wordMap S w '' X) ≤ D * derivSupNorm S V w :=
  let ⟨D, hD, hbds⟩ := exists_diam_image_subset_bounds h h.limitSet_subset_X hdiamF
  ⟨D, hD, fun w ↦ ⟨(hbds w).1, diam_mono (h.image_wordMap_limitSet_subset_image_X w)
    (h.isCompact_wordMap_image_X w).isBounded, (hbds w).2⟩⟩

/-- If `Metric.diam h.limitSet = 0`, then `h.limitSet` is a singleton `{x}` (degenerate CIFS). -/
theorem IsConformalIFS.exists_eq_singleton_of_diam_limitSet_eq_zero (h : IsConformalIFS S X V)
    (hdiam : diam h.limitSet = 0) : ∃ x : E, h.limitSet = {x} :=
  let ⟨x, hx⟩ := h.limitSet_nonempty
  ⟨x, Subset.antisymm (fun _ hy ↦ mem_singleton_iff.mpr (dist_le_zero.mp
    ((dist_le_diam_of_mem h.isBounded_limitSet hy hx).trans_eq hdiam)))
    (singleton_subset_iff.mpr hx)⟩

/-- Sufficient condition for `0 < Metric.diam h.limitSet`: if two branches map `X` into disjoint
subsets, the limit set has strictly positive diameter. -/
theorem IsConformalIFS.diam_limitSet_pos_of_disjoint_X (h : IsConformalIFS S X V) {i j : ι}
    (hdisj : Disjoint (S i '' X) (S j '' X)) : 0 < diam h.limitSet := by
  have hfix : ∀ k, h.codingMap (fun _ ↦ k) = S k (h.codingMap (fun _ ↦ k)) := fun k ↦ by
    conv_lhs => rw [← seqPrepend_zero_seqShift (fun _ : ℕ ↦ k)]
    exact h.codingMap_seqPrepend k _
  have hne : h.codingMap (fun _ ↦ i) ≠ h.codingMap (fun _ ↦ j) := fun heq ↦
    disjoint_left.mp hdisj ⟨_, h.codingMap_mem_X _, (hfix i).symm⟩
      (heq.symm ▸ ⟨_, h.codingMap_mem_X _, (hfix j).symm⟩)
  exact (dist_pos.mpr hne).trans_le
    (dist_le_diam_of_mem h.isBounded_limitSet (mem_range_self _) (mem_range_self _))

/-- **Finiteness of Words with Large Derivative**: for any threshold `lam > 0`, only finitely
many finite words `w : Word ι` satisfy `lam ≤ derivSupNorm S V w`. -/
theorem IsConformalIFS.finite_derivSupNorm_ge (h : IsConformalIFS S X V) {lam : ℝ}
    (hlam : 0 < lam) : {w : Word ι | lam ≤ derivSupNorm S V w}.Finite := by
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one; obtain ⟨K_bdp, hK_ge1, hbdp⟩ := h.bdp
  have hK_pos : 0 < K_bdp := zero_lt_one.trans_le hK_ge1
  obtain ⟨x₀, hx₀⟩ := h.nonempty_interior_X
  obtain ⟨r_int, hr_int, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let r₀ : ℝ := r_int / 2; have hr₀ : 0 < r₀ := half_pos hr_int
  have hcball_int : closedBall x₀ r₀ ⊆ interior X :=
    (closedBall_subset_ball (half_lt_self hr_int)).trans hball_int
  obtain ⟨N, hN⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hξ.1.le hξ.2).eventually (gt_mem_nhds hlam)).exists
  refine Set.Finite.subset (s := ⋃ n ∈ Finset.range N,
      {w : Word ι | w.length = n ∧ lam ≤ derivSupNorm S V w})
    (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ ↦ ?_)
    (fun w (hw : lam ≤ derivSupNorm S V w) ↦ mem_biUnion (Finset.mem_range.mpr (by
      by_contra hge; push Not at hge
      linarith [h.derivSupNorm_le_pow hξ.1.le (fun i y hy ↦ (hξ_lt i y hy).le) w,
        pow_le_pow_of_le_one hξ.1.le hξ.2.le hge])) ⟨rfl, hw⟩)
  let Ln := {w : Word ι | w.length = n ∧ lam ≤ derivSupNorm S V w}
  let ρ : ℝ := K_bdp⁻¹ * lam * r₀; have hρ : 0 < ρ := by positivity
  have hdisj_balls : Ln.PairwiseDisjoint (fun w ↦ ball (wordMap S w x₀) ρ) := fun u hu v hv huv ↦
    have hsub : ∀ w, lam ≤ derivSupNorm S V w →
        ball (wordMap S w x₀) ρ ⊆ wordMap S w '' interior X := fun w hw ↦
      (ball_subset_ball (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
        (inv_nonneg.mpr hK_pos.le)) hr₀.le)).trans ((ball_subset_image_wordMap_ball h hK_pos hbdp
        hr₀ (hcball_int.trans (interior_subset.trans h.X_subset_V)) w).trans
        (image_mono (ball_subset_closedBall.trans hcball_int)))
    have hpre : ∀ {a b : Word ι}, a.length = n → b.length = n → a <+: b → a = b :=
      fun ha hb ⟨t, ht⟩ ↦ by
        have : t = [] := List.length_eq_zero_iff.mp (by simpa [← ht, ha] using hb)
        simp [← ht, this]
    (h.wordMap_osc_pairwise ⟨fun hp ↦ huv (hpre hu.1 hv.1 hp),
      fun hp ↦ huv (hpre hv.1 hu.1 hp).symm⟩).mono (hsub u hu.2) (hsub v hv.2)
  have hsep : IsSeparated (Real.toNNReal (ρ / 2)) ((fun w ↦ wordMap S w x₀) '' Ln) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    have hge_ρ : ρ ≤ dist (wordMap S u x₀) (wordMap S v x₀) := by
      by_contra hlt; push Not at hlt
      exact disjoint_left.mp (hdisj_balls hu hv fun heq ↦ hne (congr_arg (fun w ↦ wordMap S w x₀)
        heq)) (mem_ball_self hρ) (mem_ball.mpr hlt)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (half_pos hρ).le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  refine Set.Finite.of_finite_image (by
    by_contra hinf
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 + 2 * (Real.toNNReal (diam X) : ℝ) /
      (Real.toNNReal (ρ / 2) : ℝ)) ^ Module.finrank ℝ E)
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hcard_le := TauCeti.card_le_of_isSeparated_of_subset_closedBall (x := x₀)
      (r := Real.toNNReal (diam X)) (ne_of_gt (Real.toNNReal_pos.mpr (half_pos hρ)))
      (hsep.subset hs_sub) (hs_sub.trans fun _ ⟨w, _, hw⟩ ↦ by
        rw [← hw, mem_closedBall, Real.coe_toNNReal _ diam_nonneg]
        exact dist_le_diam_of_mem h.isCompact_X.isBounded
          (h.wordMap_mapsTo_X w (interior_subset hx₀)) (interior_subset hx₀))
    rw [hs_card] at hcard_le; exact hM.not_ge hcard_le) fun u hu v hv heq ↦ by
      by_contra huv
      exact disjoint_left.mp (hdisj_balls hu hv huv) (mem_ball_self hρ)
        (by rw [heq]; exact mem_ball_self hρ)

private lemma volume_image_le_of_lipschitzOnWith {g : E → E} {K : ℝ≥0} {s : Set E}
    (hg : LipschitzOnWith K g s) :
    volume (g '' s) ≤ (K : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * volume s := by
  let d : ℕ := Module.finrank ℝ E
  let α_H : ℝ≥0 := Measure.addHaarScalarFactor (μH[d] : Measure E) (volume : Measure E)
  let α_inv : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure E) (μH[d] : Measure E)
  have hμH : ∀ A, μH[d] A = (α_H : ℝ≥0∞) * volume A := fun A ↦ by
    rw [Measure.isAddLeftInvariant_eq_smul (μH[d] : Measure E) volume, smul_apply,
      ENNReal.smul_def, smul_eq_mul]
  have hvol : ∀ A, volume A = (α_inv : ℝ≥0∞) * μH[d] A := fun A ↦ by
    rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure E) (μH[d] : Measure E),
      smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hα : (α_inv : ℝ≥0∞) * (α_H : ℝ≥0∞) = 1 := by
    have hV₁ : 0 < (volume (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
    have htr := congr_arg ENNReal.toReal ((hvol (ball (0 : E) 1)).trans (congr_arg _ (hμH _)))
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← mul_assoc] at htr
    rw [← ENNReal.coe_mul, show α_inv * α_H = 1 by ext; push_cast; nlinarith, ENNReal.coe_one]
  calc volume (g '' s) = (α_inv : ℝ≥0∞) * μH[d] (g '' s) := hvol _
    _ ≤ (α_inv : ℝ≥0∞) * ((K : ℝ≥0∞) ^ (d : ℝ) * μH[d] s) :=
        mul_le_mul_of_nonneg_left (hg.hausdorffMeasure_image_le (Nat.cast_nonneg d)) zero_le
    _ = (K : ℝ≥0∞) ^ (d : ℝ) * volume s := by
        rw [hμH, ← mul_assoc, mul_left_comm, mul_assoc, ← mul_assoc, mul_comm (α_H : ℝ≥0∞), hα,
          one_mul]

private lemma toReal_volume_le_of_invFunOn_lipschitz (h : IsConformalIFS S X V) {w : Word ι}
    {A : Set E} (hAV : A ⊆ V) {C : ℝ} (hC : 0 ≤ C) (hA_fin : volume A ≠ ⊤)
    (hU_fin : volume (wordMap S w '' A) ≠ ⊤)
    (hg : LipschitzOnWith (Real.toNNReal C) (Function.invFunOn (wordMap S w) V)
      (wordMap S w '' A)) :
    (volume A).toReal ≤ C ^ Module.finrank ℝ E * (volume (wordMap S w '' A)).toReal := by
  have h1 := (ENNReal.toReal_le_toReal hA_fin
    (ENNReal.mul_ne_top (ENNReal.rpow_natCast _ _ ▸ ENNReal.pow_ne_top ENNReal.coe_ne_top)
      hU_fin)).mpr (((h.wordMap_injOn_V w).invFunOn_image hAV) ▸
        volume_image_le_of_lipschitzOnWith hg)
  rwa [ENNReal.toReal_mul, ENNReal.rpow_natCast, ENNReal.toReal_pow, ENNReal.coe_toReal,
    Real.coe_toNNReal _ hC] at h1

private lemma exists_local_volume_expansion_at_fixpoint [Nontrivial E] (h : IsConformalIFS S X V)
    {p : E} (hpV : p ∈ V) {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) (hη1 : η < 1)
    {w : Word ι} (hw_fix : wordMap S w p = p) (hw_lam : ‖fderiv ℝ (wordMap S w) p‖ = lam) :
    ∃ r_w > 0, ∀ r ∈ Ioo (0 : ℝ) r_w,
      wordMap S w '' (ball p r ∩ interior X) ⊆ ball p ((1 + η) * lam * r) ∧
      ((1 - η) * lam) ^ Module.finrank ℝ E * (volume (ball p r ∩ interior X)).toReal ≤
        (volume (wordMap S w '' (ball p r ∩ interior X))).toReal := by
  classical
  let d : ℕ := Module.finrank ℝ E; let q : ℝ := (1 + η) * lam; have hq : 0 < q := by positivity
  have hlow : 0 < (1 - η) * lam := mul_pos (sub_pos.mpr hη1) hlam
  have hcfd : ContinuousAt (fun x ↦ ‖fderiv ℝ (wordMap S w) x‖) p :=
    (((h.wordMap_contDiffOn_V w).continuousOn_fderiv_of_isOpen h.isOpen_V le_rfl).continuousAt
      (h.isOpen_V.mem_nhds hpV)).norm
  have hev_V : ∀ᶠ x in 𝓝 p, x ∈ V := h.isOpen_V.mem_nhds hpV
  have hlow_ev : ∀ᶠ x in 𝓝 p, (1 - η) * lam < ‖fderiv ℝ (wordMap S w) x‖ :=
    hcfd.eventually (Ioi_mem_nhds (by dsimp only; rw [hw_lam]; nlinarith))
  have hhigh_ev : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ (wordMap S w) x‖ < q :=
    hcfd.eventually (Iio_mem_nhds (by dsimp only; rw [hw_lam]; dsimp [q]; nlinarith))
  obtain ⟨δ₁, hδ₁p, hδ₁⟩ := Metric.mem_nhds_iff.mp (hev_V.and (hlow_ev.and hhigh_ev))
  obtain ⟨δ₂, hδ₂p, hδ₂_sub⟩ := Metric.isOpen_iff.mp
    (h.wordMap_isOpen_image_of_subset_V w isOpen_ball fun _ hy ↦ (hδ₁ hy).1) p
    ⟨p, mem_ball_self hδ₁p, hw_fix⟩
  let g : E → E := Function.invFunOn (wordMap S w) V
  choose Lg hLg hLg_le using fun u : ball p δ₂ ↦ show ∃ L : E →L[ℝ] E,
      HasFDerivAt g L u.val ∧ ‖L‖ ≤ ((1 - η) * lam)⁻¹ from by
    obtain ⟨y, hy_b, hy_eq⟩ := hδ₂_sub u.property
    obtain ⟨L, hL, hL_le⟩ := hasFDerivAt_invFunOn_wordMap h w (hδ₁ hy_b).1
    exact ⟨L, hy_eq ▸ hL, hL_le.trans (inv_anti₀ hlow (hδ₁ hy_b).2.1.le)⟩
  refine ⟨min δ₁ (δ₂ / q), lt_min hδ₁p (div_pos hδ₂p hq), fun r hr ↦ ?_⟩
  have hr_δ₁ : r < δ₁ := hr.2.trans_le (min_le_left _ _)
  have hqr_δ₂ : q * r < δ₂ := (lt_div_iff₀' hq).mp (hr.2.trans_le (min_le_right _ _))
  have hsub_qr : wordMap S w '' (ball p r ∩ interior X) ⊆ ball p (q * r) := by
    rintro _ ⟨y, ⟨hy_r, _⟩, rfl⟩; rw [mem_ball, ← hw_fix]
    exact (show dist (wordMap S w y) (wordMap S w p) ≤ q * dist y p by
      simpa [dist_eq_norm] using (convex_ball p r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz ↦ (h.wordMap_conformalAt_V w (hδ₁ (ball_subset_ball hr_δ₁.le hz)).1)
          |>.differentiableAt.hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ (hδ₁ (ball_subset_ball hr_δ₁.le hz)).2.2.le)
        (mem_ball_self hr.1) hy_r).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hy_r) hq)
  refine ⟨hsub_qr, ?_⟩
  have hg_lip : LipschitzOnWith (Real.toNNReal ((1 - η) * lam)⁻¹) g
      (wordMap S w '' (ball p r ∩ interior X)) :=
    LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hlow.le), dist_eq_norm, dist_eq_norm]
      exact (convex_ball p δ₂).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f' := fun z ↦ if hz : z ∈ ball p δ₂ then Lg ⟨z, hz⟩ else 0)
        (fun z hz ↦ by rw [dite_eq_left hz]; exact (hLg ⟨z, hz⟩).hasFDerivWithinAt)
        (fun z hz ↦ by rw [dite_eq_left hz]; exact hLg_le ⟨z, hz⟩)
        (ball_subset_ball hqr_δ₂.le (hsub_qr hv)) (ball_subset_ball hqr_δ₂.le (hsub_qr hu))
  have htr := toReal_volume_le_of_invFunOn_lipschitz h
    ((inter_subset_right.trans interior_subset).trans h.X_subset_V) (inv_nonneg.mpr hlow.le)
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
    (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub_qr)) hg_lip
  rw [inv_pow] at htr; exact (le_inv_mul_iff₀ (pow_pos hlow d)).mp htr

/-- Every conformal IFS on a nontrivial Euclidean space with at least two contractions has a limit
set of strictly positive diameter. -/
theorem IsConformalIFS.diam_limitSet_pos_of_nontrivial [Nontrivial E] [Nontrivial ι]
    (h : IsConformalIFS S X V) : 0 < diam h.limitSet := by
  by_contra hnot
  obtain ⟨p, hp⟩ := h.exists_eq_singleton_of_diam_limitSet_eq_zero
    (le_antisymm (not_lt.mp hnot) diam_nonneg)
  have hpX : p ∈ X := h.limitSet_subset_X (hp ▸ mem_singleton p)
  have hpV : p ∈ V := h.X_subset_V hpX
  have hfix : ∀ i, S i p = p := fun i ↦ mem_singleton_iff.mp <| hp ▸ by
    rw [h.limitSet_eq_iUnion]; exact mem_iUnion.mpr ⟨i, p, hp ▸ mem_singleton p, rfl⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι; let w₁ : Word ι := [i, j]; let w₂ : Word ι := [j, i]
  let lam : ℝ := ‖fderiv ℝ (S i) p‖ * ‖fderiv ℝ (S j) p‖
  have hlam₁ : ‖fderiv ℝ (wordMap S w₁) p‖ = lam := by
    simpa [w₁, hfix, lam] using h.norm_fderiv_wordMap_append [i] [j] hpV
  have hlam₂ : ‖fderiv ℝ (wordMap S w₂) p‖ = lam := by
    simpa [w₂, hfix, lam, mul_comm] using h.norm_fderiv_wordMap_append [j] [i] hpV
  have hlam_pos : 0 < lam := hlam₁ ▸ norm_pos_iff.mpr
    (conformalAt_iff_isConformalMap_fderiv.mp (h.wordMap_conformalAt_V w₁ hpV)).ne_zero
  have hlam_lt1 : lam < 1 := by
    obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
    have hi := hξ_lt i p hpV; have hj := hξ_lt j p hpV
    nlinarith [norm_nonneg (fderiv ℝ (S i) p), norm_nonneg (fderiv ℝ (S j) p), hξ.1, hξ.2]
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨δη, hδη_pos, hδη⟩ := Metric.mem_nhds_iff.mp
    (((continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num)).pow d)).eventually
      (Ioi_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2 * ((1 - (0 : ℝ)) / (1 + 0)) ^ d))).and
    ((((continuousAt_const.add continuousAt_id).mul continuousAt_const).eventually
      (Iio_mem_nhds (by simp; linarith : (1 + (0 : ℝ)) * lam < 1))).and
      (Iio_mem_nhds zero_lt_one)))
  let η : ℝ := δη / 2; have hη_pos : 0 < η := half_pos hδη_pos
  obtain ⟨hη_ratio, hη_q, hη_lt1⟩ := hδη (a := η) (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]; exact half_lt_self hδη_pos)
  dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply, Pi.sub_apply, Pi.add_apply, id_eq]
    at hη_ratio hη_q
  let q : ℝ := (1 + η) * lam; have hq_pos : 0 < q := by positivity
  obtain ⟨r₁, hr₁, hstep₁⟩ := exists_local_volume_expansion_at_fixpoint h hpV hlam_pos hη_pos
    hη_lt1 (by simp [w₁, hfix]) hlam₁
  obtain ⟨r₂, hr₂, hstep₂⟩ := exists_local_volume_expansion_at_fixpoint h hpV hlam_pos hη_pos
    hη_lt1 (by simp [w₂, hfix]) hlam₂
  obtain ⟨c₀, hc₀_pos, hcone⟩ := h.cone_pos; let V₁ : ℝ := (volume (ball (0 : E) 1)).toReal
  have hV₁_pos : 0 < V₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  let r_max : ℝ := min 1 (min r₁ r₂); have hr_max : 0 < r_max := lt_min zero_lt_one (lt_min hr₁ hr₂)
  let D : ℝ → ℝ := fun r ↦ (volume (ball p r ∩ interior X)).toReal / (r ^ d * V₁)
  have hD_step : ∀ r ∈ Ioo (0 : ℝ) r_max, (3 / 2 : ℝ) * D r ≤ D (q * r) := fun r hr ↦ by
    obtain ⟨hsub₁, hvol₁⟩ := hstep₁ r
      ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    obtain ⟨hsub₂, hvol₂⟩ := hstep₂ r
      ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    let U₁ := wordMap S w₁ '' (ball p r ∩ interior X)
    let U₂ := wordMap S w₂ '' (ball p r ∩ interior X)
    have hfin₁ : volume U₁ ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub₁)
    have hfin₂ : volume U₂ ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub₂)
    have hvol_sum : (volume U₁).toReal + (volume U₂).toReal ≤
        (volume (ball p (q * r) ∩ interior X)).toReal := by
      rw [← ENNReal.toReal_add hfin₁ hfin₂]
      refine (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
        (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))).mpr ?_
      rw [← measure_union ((h.wordMap_osc_pairwise ⟨fun hp ↦ hij (List.cons_prefix_cons.mp hp).1,
          fun hp ↦ hij.symm (List.cons_prefix_cons.mp hp).1⟩).mono
          (image_mono inter_subset_right) (image_mono inter_subset_right))
        (h.wordMap_isOpen_image_of_subset_V w₂ (isOpen_ball.inter isOpen_interior)
          ((inter_subset_right.trans interior_subset).trans h.X_subset_V)).measurableSet]
      exact measure_mono (union_subset
        (subset_inter hsub₁ ((image_mono inter_subset_right).trans
          (h.wordMap_osc_mapsTo w₁).image_subset))
        (subset_inter hsub₂ ((image_mono inter_subset_right).trans
          (h.wordMap_osc_mapsTo w₂).image_subset)))
    have hr_pos : 0 < r := hr.1
    rw [show D (q * r) = (volume (ball p (q * r) ∩ interior X)).toReal / ((q * r) ^ d * V₁)
      from rfl, le_div_iff₀ (by positivity)]
    calc (3 / 2 : ℝ) * D r * ((q * r) ^ d * V₁)
        ≤ (2 * ((1 - η) / (1 + η)) ^ d) * D r * ((q * r) ^ d * V₁) := by gcongr
      _ = 2 * ((1 - η) * lam) ^ d * (volume (ball p r ∩ interior X)).toReal := by
          dsimp only [D]; rw [div_pow, mul_pow, mul_pow,
            show ((1 - η) * lam) ^ d = (1 - η) ^ d * lam ^ d from mul_pow _ _ _]
          field_simp [(by linarith : (1 + η : ℝ) ≠ 0), (pow_pos hr_pos d).ne', hV₁_pos.ne']
      _ ≤ (volume (ball p (q * r) ∩ interior X)).toReal := by linarith
  let r₀ : ℝ := r_max / 2; have hr₀ : 0 < r₀ := half_pos hr_max
  have hD_iter : ∀ n : ℕ, (3 / 2 : ℝ) ^ n * D r₀ ≤ D (q ^ n * r₀) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        have hqn : q ^ n * r₀ ∈ Ioo (0 : ℝ) r_max := ⟨by positivity,
          (mul_le_of_le_one_left hr₀.le (pow_le_one₀ hq_pos.le hη_q.le)).trans_lt
            (half_lt_self hr_max)⟩
        exact ((show (3 / 2 : ℝ) ^ (n + 1) * D r₀ = (3 / 2) * ((3 / 2) ^ n * D r₀) by ring) ▸
          mul_le_mul_of_nonneg_left ih (by norm_num)).trans
          (by convert hD_step _ hqn using 2; ring)
  have hDr₀_ge : c₀ / V₁ ≤ D r₀ := by
    dsimp [D]; rw [div_le_div_iff₀ hV₁_pos (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (hcone p hpX r₀
      ⟨hr₀, (half_lt_self hr_max).trans_le (min_le_left _ _)⟩) hV₁_pos.le]
  have hD_le_one : ∀ r : ℝ, 0 < r → D r ≤ 1 := fun r hr ↦ by
    dsimp [D]; rw [div_le_one (by positivity), ← show (volume (ball p r)).toReal = r ^ d * V₁ by
      rw [Measure.addHaar_ball volume p hr.le, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]]
    exact (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
      measure_ball_lt_top.ne).mpr (measure_mono inter_subset_left)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (V₁ / c₀))
  have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) n; norm_num at hb
  have hle_one : (3 / 2 : ℝ) ^ n * (c₀ / V₁) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hDr₀_ge (by positivity)).trans
      ((hD_iter n).trans (hD_le_one _ (by positivity)))
  have h2 := mul_lt_mul_of_pos_right (show V₁ / c₀ < (3 / 2 : ℝ) ^ n by linarith)
    (div_pos hc₀_pos hV₁_pos)
  rw [show (V₁ / c₀) * (c₀ / V₁) = 1 by field_simp [hc₀_pos.ne', hV₁_pos.ne']] at h2; linarith

/-- **Bounded Overlap of Incomparable Cylinders**: under `[Nontrivial E]`, there exists `M ≥ 1`
such that for any `z : E`, `r > 0`, and any finite pairwise prefix-incomparable set
`s : Finset (Word ι)` whose seed cylinders intersect `ball z r` and have diameter `≥ r / 2`,
we have `s.card ≤ M`. -/
theorem IsConformalIFS.exists_bounded_overlap [Nontrivial E] (h : IsConformalIFS S X V) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (z : E) {r : ℝ}, 0 < r → ∀ s : Finset (Word ι),
      ((s : Set (Word ι)).Pairwise fun u v ↦ ¬ u <+: v ∧ ¬ v <+: u) →
      (∀ w ∈ s, (ball z r ∩ (wordMap S w '' X)).Nonempty ∧ r / 2 ≤ diam (wordMap S w '' X)) →
      s.card ≤ M := by
  classical
  let d : ℕ := Module.finrank ℝ E; obtain ⟨c₀, hc₀_pos, hcone⟩ := h.cone_pos
  obtain ⟨D₀, hD₀_ge1, hdist⟩ := h.exists_dist_bounds
  obtain ⟨D₁, hD₁_ge1, hdiamX⟩ := h.exists_diam_image_X_bounds
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le hD₀_ge1
  have hD₁_pos : 0 < D₁ := zero_lt_one.trans_le hD₁_ge1
  let V₁ : ℝ := (volume (ball (0 : E) 1)).toReal
  let c_scale : ℝ := min (1 / (2 * D₀)) (1 / (4 * D₁))
  let c_vol : ℝ := c₀ * (c_scale / D₀) ^ d; have hc_vol : 0 < c_vol := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((2 : ℝ) ^ d * V₁ / c_vol)
  refine ⟨max 1 M, le_max_left _ _, fun z {r} hr s hpair hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | _; · simp
  choose U hU_open hU_int hU_ball hU_vol using fun w : s ↦ show ∃ U_w : Set E,
      IsOpen U_w ∧ U_w ⊆ wordMap S w.val '' interior X ∧ U_w ⊆ ball z (2 * r) ∧
        c_vol * r ^ d ≤ (volume U_w).toReal from by
    obtain ⟨⟨_, hp_ball, x_w, hx_w, rfl⟩, hdiam_ge⟩ := hs w.val w.property
    have hsn : 0 < derivSupNorm S V w.val := h.derivSupNorm_pos w.val
    let ρ_w : ℝ := min (1 / 2) (r / (2 * D₀ * derivSupNorm S V w.val))
    let A_w : Set E := ball x_w ρ_w ∩ interior X
    have hAw_X : A_w ⊆ X := inter_subset_right.trans interior_subset
    let U_w : Set E := wordMap S w.val '' A_w
    have hUw_ball : U_w ⊆ ball z (2 * r) := by
      rintro _ ⟨y, ⟨hy_ball, hy_int⟩, rfl⟩; rw [mem_ball]
      have hdist_yw : dist (wordMap S w.val y) (wordMap S w.val x_w) ≤ r / 2 :=
        (((hdist w.val y (interior_subset hy_int) x_w hx_w).2).trans
          (mul_le_mul_of_nonneg_left ((mem_ball.mp hy_ball).le.trans (min_le_right _ _))
            (by positivity))).trans_eq (by field_simp [hD₀_pos.ne', hsn.ne'])
      linarith [dist_triangle (wordMap S w.val y) (wordMap S w.val x_w) z, mem_ball.mp hp_ball]
    have hprod_ge : c_scale * r ≤ derivSupNorm S V w.val * ρ_w := by
      rcases le_total (r / (2 * D₀ * derivSupNorm S V w.val)) (1 / 2) with hle | hge
      · exact (show derivSupNorm S V w.val * ρ_w = (1 / (2 * D₀)) * r by
          dsimp [ρ_w]; rw [min_eq_right hle]; field_simp [hD₀_pos.ne', hsn.ne']) ▸
          mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      · have hsn_ge : r / (2 * D₁) ≤ derivSupNorm S V w.val := by
          rw [div_le_iff₀ (by positivity)]; linarith [(hdiamX w.val).2]
        have hcs : c_scale * r ≤ (r / (2 * D₁)) / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq (by ring)
        have : derivSupNorm S V w.val * ρ_w = derivSupNorm S V w.val / 2 := by
          dsimp [ρ_w]; rw [min_eq_left hge]; ring
        linarith [div_le_div_of_nonneg_right hsn_ge zero_le_two]
    have hgw_lip : LipschitzOnWith (Real.toNNReal (D₀ / derivSupNorm S V w.val))
        (Function.invFunOn (wordMap S w.val) V) U_w :=
      LipschitzOnWith.of_dist_le_mul fun _ ⟨y₁, hy₁, hu_eq⟩ _ ⟨y₂, hy₂, hv_eq⟩ ↦ by
        subst hu_eq hv_eq
        rw [(h.wordMap_injOn_V w.val).leftInvOn_invFunOn (h.X_subset_V (hAw_X hy₁)),
          (h.wordMap_injOn_V w.val).leftInvOn_invFunOn (h.X_subset_V (hAw_X hy₂)),
          Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hsn,
          show dist y₁ y₂ * derivSupNorm S V w.val =
            D₀ * (D₀⁻¹ * derivSupNorm S V w.val * dist y₁ y₂) by field_simp [hD₀_pos.ne']]
        exact mul_le_mul_of_nonneg_left (hdist w.val y₁ (hAw_X hy₁) y₂ (hAw_X hy₂)).1 hD₀_pos.le
    have htr_rel := toReal_volume_le_of_invFunOn_lipschitz h (hAw_X.trans h.X_subset_V)
      (by positivity) (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hUw_ball)) hgw_lip
    refine ⟨U_w, h.wordMap_isOpen_image_of_subset_V w.val (isOpen_ball.inter isOpen_interior)
      (hAw_X.trans h.X_subset_V), image_mono inter_subset_right, hUw_ball, ?_⟩
    calc c_vol * r ^ d = c₀ * ((c_scale * r) / D₀) ^ d := by dsimp [c_vol]; ring
      _ ≤ (c₀ * ρ_w ^ d) / (D₀ / derivSupNorm S V w.val) ^ d := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hprod_ge hD₀_pos.le) d) hc₀_pos.le
          convert this using 1; rw [div_pow, div_pow, mul_pow]; field_simp [hD₀_pos.ne', hsn.ne']
      _ ≤ (volume A_w).toReal / (D₀ / derivSupNorm S V w.val) ^ d := div_le_div_of_nonneg_right
          (hcone x_w hx_w ρ_w ⟨lt_min (by norm_num) (by positivity),
            (min_le_left _ _).trans_lt (by norm_num)⟩) (by positivity)
      _ ≤ (volume U_w).toReal := (div_le_iff₀' (by positivity)).mpr htr_rel
  let U_ext : Word ι → Set E := fun w ↦ if hw : w ∈ s then U ⟨w, hw⟩ else ∅
  have hiUnion_sub : (⋃ w ∈ s, U_ext w) ⊆ ball z (2 * r) :=
    iUnion₂_subset fun w hw ↦ by simpa [U_ext, hw] using hU_ball ⟨w, hw⟩
  have hsum_le : (s.card : ℝ) * (c_vol * r ^ d) ≤ (2 * r) ^ d * V₁ :=
    calc (s.card : ℝ) * (c_vol * r ^ d) = ∑ _w ∈ s, (c_vol * r ^ d) := by simp
      _ ≤ ∑ w ∈ s, (volume (U_ext w)).toReal :=
          Finset.sum_le_sum fun w hw ↦ by simpa [U_ext, hw] using hU_vol ⟨w, hw⟩
      _ = (volume (⋃ w ∈ s, U_ext w)).toReal := by
          rw [← ENNReal.toReal_sum fun w hw ↦ ne_top_of_le_ne_top measure_ball_lt_top.ne
            (measure_mono (by simpa [U_ext, hw] using hU_ball ⟨w, hw⟩)),
            measure_biUnion_finset (fun u hu v hv huv ↦ by
              dsimp only [Function.onFun, U_ext]
              rw [dite_eq_left (Finset.mem_coe.mp hu), dite_eq_left (Finset.mem_coe.mp hv)]
              exact (h.wordMap_osc_pairwise (hpair hu hv huv)).mono (hU_int ⟨u, hu⟩)
                (hU_int ⟨v, hv⟩))
            (fun w hw ↦ by dsimp only [U_ext]; rw [dite_eq_left hw]
                           exact (hU_open ⟨w, hw⟩).measurableSet)]
      _ ≤ (volume (ball z (2 * r))).toReal := (ENNReal.toReal_le_toReal
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hiUnion_sub))
          measure_ball_lt_top.ne).mpr (measure_mono hiUnion_sub)
      _ = (2 * r) ^ d * V₁ := by
          rw [Measure.addHaar_ball volume z (by positivity : 0 ≤ 2 * r), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity)]
  have hcard_real : (s.card : ℝ) ≤ (2 : ℝ) ^ d * V₁ / c_vol := (le_div_iff₀ hc_vol).mpr
    (le_of_mul_le_mul_right (by convert hsum_le using 1 <;> [ring; (rw [mul_pow]; ring)])
      (by positivity : 0 < r ^ d))
  exact (Nat.cast_lt.mp (hcard_real.trans_lt hM_gt)).le.trans (le_max_right _ _)

end CIFSDef

/-! ### Section 6: Covering Number Scaling Bounds -/

section CoveringNumberHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma coveringNumber_image_le_of_dist_le {A : Set E} {f : E → E} {C_lip : ℝ}
    (hC_nn : 0 ≤ C_lip) {M_cov : ℕ}
    (hM_ge : (1 + 4 * C_lip) ^ Module.finrank ℝ E ≤ M_cov) {L r : ℝ≥0} (hL : 0 < L) (hr : 0 < r)
    (hf_lip : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) ≤ C_lip * (L : ℝ) * dist x y) :
    coveringNumber (L * r) (f '' A) ≤ (M_cov : ℕ∞) * externalCoveringNumber r A := by
  classical
  by_cases htop : externalCoveringNumber r A = ⊤
  · rw [htop, ENat.mul_top (Nat.cast_ne_zero.mpr (by
      exact_mod_cast (zero_lt_one.trans_le ((one_le_pow₀ (by linarith)).trans hM_ge)).ne'))]
    exact le_top
  have hcov2_ne : coveringNumber (2 * r) A ≠ ⊤ :=
    ne_top_of_le_ne_top htop (coveringNumber_two_mul_le_externalCoveringNumber r A)
  let C := minimalCover (2 * r) A; have hC_fin : C.Finite := finite_minimalCover
  let ε : ℝ≥0 := L * r; have hε_pos : 0 < ε := mul_pos hL hr
  let R_ball : ℝ≥0 := Real.toNNReal (2 * C_lip) * ε
  choose Nc hNc_sub hNc_cov hNc_card using fun c : hC_fin.toFinset ↦ show ∃ Nc : Finset E,
      (Nc : Set E) ⊆ f '' (A ∩ closedBall c.val (2 * (r : ℝ))) ∧
        IsCover ε (f '' (A ∩ closedBall c.val (2 * (r : ℝ)))) Nc ∧ Nc.card ≤ M_cov from by
    obtain ⟨Nc, hNc_sub, hNc_cov, hNc_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
      hε_pos.ne' (show f '' (A ∩ closedBall c.val (2 * (r : ℝ))) ⊆ closedBall (f c.val) R_ball by
        rintro _ ⟨x, ⟨hxA, hxc⟩, rfl⟩
        rw [mem_closedBall, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
        have := (hf_lip x hxA c.val (minimalCover_subset (hC_fin.mem_toFinset.mp c.property))).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall.mp hxc) (by positivity))
        convert this using 1; dsimp [ε]; ring)
    have heq : 1 + 2 * (R_ball : ℝ) / (ε : ℝ) = 1 + 4 * C_lip := by
      dsimp only [R_ball]; rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
      field_simp [NNReal.coe_ne_zero.mpr hε_pos.ne']; ring
    exact ⟨Nc, hNc_sub, hNc_cov, by exact_mod_cast hNc_card.trans (heq.symm ▸ hM_ge)⟩
  let Ntot : Finset E := hC_fin.toFinset.attach.biUnion Nc
  have hNtot_cov : IsCover ε (f '' A) Ntot := by
    rintro _ ⟨x, hxA, rfl⟩
    obtain ⟨c, hcC, hxc⟩ := isCover_minimalCover hcov2_ne hxA
    let c_sub : hC_fin.toFinset := ⟨c, hC_fin.mem_toFinset.mpr hcC⟩
    obtain ⟨z, hzNc, hxz⟩ := hNc_cov c_sub (mem_image_of_mem f ⟨hxA, mem_closedBall.mpr (by
      have htr := (ENNReal.toReal_le_toReal (edist_ne_top x c) ENNReal.coe_ne_top).mpr hxc
      simpa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using htr)⟩)
    exact ⟨z, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨c_sub, Finset.mem_attach _ _, hzNc⟩), hxz⟩
  calc coveringNumber ε (f '' A) ≤ (Ntot : Set E).encard := hNtot_cov.coveringNumber_le_encard
        fun _ hz ↦ by
          obtain ⟨c, _, hzc⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
          exact image_mono inter_subset_left (hNc_sub c hzc)
    _ ≤ ((M_cov * hC_fin.toFinset.card : ℕ) : ℕ∞) := by
        rw [encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.mpr (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul _ _ M_cov fun c _ ↦ hNc_card c).trans_eq
            (by rw [Finset.card_attach, smul_eq_mul, mul_comm])))
    _ = (M_cov : ℕ∞) * coveringNumber (2 * r) A := by
        rw [Nat.cast_mul, ← hC_fin.encard_eq_coe_toFinset_card, encard_minimalCover hcov2_ne]
    _ ≤ (M_cov : ℕ∞) * externalCoveringNumber r A :=
        mul_le_mul_right (coveringNumber_two_mul_le_externalCoveringNumber r A) _

end CoveringNumberHelper

section CoveringNumberBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

private lemma exists_coveringNumber_scale_bounds [Nontrivial E] (h : IsConformalIFS S X V)
    {s : Word ι → ℝ} {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hs_bounds : ∀ w, C₀⁻¹ * derivSupNorm S V w ≤ s w ∧ s w ≤ C₀ * derivSupNorm S V w) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {Y : Set E}, Y ⊆ X → ∀ (w : Word ι) {r : ℝ≥0}, 0 < r →
      externalCoveringNumber (Real.toNNReal (s w) * r) (wordMap S w '' Y) ≤
        (M : ℕ∞) * externalCoveringNumber r Y ∧
      externalCoveringNumber r Y ≤
        (M : ℕ∞) * externalCoveringNumber (Real.toNNReal (s w) * r) (wordMap S w '' Y) ∧
      coveringNumber (Real.toNNReal (s w) * r) (wordMap S w '' Y) ≤
        (M : ℕ∞) * coveringNumber r Y ∧
      coveringNumber r Y ≤
        (M : ℕ∞) * coveringNumber (Real.toNNReal (s w) * r) (wordMap S w '' Y) := by
  obtain ⟨D₀, hD₀, hdist⟩ := h.exists_dist_bounds
  have hD₀p : 0 < D₀ := zero_lt_one.trans_le hD₀; have hC₀p : 0 < C₀ := zero_lt_one.trans_le hC₀
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((1 + 4 * (D₀ * C₀)) ^ Module.finrank ℝ E)
  let M : ℕ := max 1 M₀
  have hM_bound : (1 + 4 * (D₀ * C₀)) ^ Module.finrank ℝ E ≤ M :=
    hM₀.le.trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨M, le_max_left _ _, fun {Y} hYX w {r} hr ↦ ?_⟩
  have hsw : 0 < s w := (mul_pos (inv_pos.mpr hC₀p) (h.derivSupNorm_pos w)).trans_le (hs_bounds w).1
  let L : ℝ≥0 := Real.toNNReal (s w); have hL_pos : 0 < L := Real.toNNReal_pos.mpr hsw
  have hL_coe : (L : ℝ) = s w := Real.coe_toNNReal _ hsw.le
  have hfwd : coveringNumber (L * r) (wordMap S w '' Y) ≤ (M : ℕ∞) * externalCoveringNumber r Y :=
    coveringNumber_image_le_of_dist_le (mul_pos hD₀p hC₀p).le hM_bound hL_pos hr fun x hx y hy ↦ by
      rw [hL_coe, show D₀ * C₀ * s w * dist x y = D₀ * (C₀ * s w) * dist x y by ring]
      exact ((hdist w x (hYX hx) y (hYX hy)).2).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hC₀p).mp (hs_bounds w).1) hD₀p.le) dist_nonneg)
  have hbwd_raw := coveringNumber_image_le_of_dist_le (f := Function.invFunOn (wordMap S w) V)
    (A := wordMap S w '' Y) (mul_pos hD₀p hC₀p).le hM_bound (inv_pos.mpr hL_pos)
    (mul_pos hL_pos hr) fun _ ⟨x, hx, hu⟩ _ ⟨y, hy, hv⟩ ↦ by
      subst hu hv; rw [(h.wordMap_injOn_V w).leftInvOn_invFunOn (h.X_subset_V (hYX hx)),
        (h.wordMap_injOn_V w).leftInvOn_invFunOn (h.X_subset_V (hYX hy)), NNReal.coe_inv, hL_coe]
      have h2 : s w * dist x y ≤ D₀ * C₀ * dist (wordMap S w x) (wordMap S w y) :=
        (mul_le_mul_of_nonneg_right (hs_bounds w).2 dist_nonneg).trans
          ((by field_simp [hD₀p.ne'] : C₀ * derivSupNorm S V w * dist x y = D₀ * C₀ *
              (D₀⁻¹ * derivSupNorm S V w * dist x y)) ▸ mul_le_mul_of_nonneg_left
            (hdist w x (hYX hx) y (hYX hy)).1 (mul_pos hD₀p hC₀p).le)
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hsw.le)
      rw [inv_mul_cancel_left₀ hsw.ne'] at this; linarith
  have hbwd : coveringNumber r Y ≤ (M : ℕ∞) * externalCoveringNumber (L * r) (wordMap S w '' Y) :=
    by rwa [inv_mul_cancel_left₀ hL_pos.ne',
      (h.wordMap_injOn_V w).invFunOn_image (hYX.trans h.X_subset_V)] at hbwd_raw
  exact ⟨(externalCoveringNumber_le_coveringNumber _ _).trans hfwd,
    (externalCoveringNumber_le_coveringNumber _ _).trans hbwd,
    hfwd.trans (mul_le_mul_right (externalCoveringNumber_le_coveringNumber _ _) _),
    hbwd.trans (mul_le_mul_right (externalCoveringNumber_le_coveringNumber _ _) _)⟩

/-- **Uniform Covering Number Scaling Bounds** (derivative-norm scale): under `[Nontrivial E]`,
there exists `M ≥ 1` such that for every `Y ⊆ X`, finite word `w`, and `r > 0`, both external and
internal covering numbers of `wordMap S w '' Y` at scale `Real.toNNReal (derivSupNorm S V w) * r`
are within factor `M` of those of `Y` at scale `r`. -/
theorem IsConformalIFS.exists_coveringNumber_wordMap_bounds [Nontrivial E]
    (h : IsConformalIFS S X V) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {Y : Set E}, Y ⊆ X → ∀ (w : Word ι) {r : ℝ≥0}, 0 < r →
      externalCoveringNumber (Real.toNNReal (derivSupNorm S V w) * r) (wordMap S w '' Y) ≤
        (M : ℕ∞) * externalCoveringNumber r Y ∧
      externalCoveringNumber r Y ≤ (M : ℕ∞) *
        externalCoveringNumber (Real.toNNReal (derivSupNorm S V w) * r) (wordMap S w '' Y) ∧
      coveringNumber (Real.toNNReal (derivSupNorm S V w) * r) (wordMap S w '' Y) ≤
        (M : ℕ∞) * coveringNumber r Y ∧
      coveringNumber r Y ≤ (M : ℕ∞) *
        coveringNumber (Real.toNNReal (derivSupNorm S V w) * r) (wordMap S w '' Y) :=
  exists_coveringNumber_scale_bounds h le_rfl fun w ↦ by simp

/-- **Seed-Cylinder-Diameter Covering Number Scaling Bounds**: under `[Nontrivial E]`, there exists
`M ≥ 1` such that for every `Y ⊆ X`, finite word `w`, and `r > 0`, the external and internal
covering numbers of `wordMap S w '' Y` at scale `Real.toNNReal (diam (wordMap S w '' X)) * r`
are within factor `M` of those of `Y`. -/
theorem IsConformalIFS.exists_coveringNumber_wordMap_diam_X_bounds [Nontrivial E]
    (h : IsConformalIFS S X V) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {Y : Set E}, Y ⊆ X → ∀ (w : Word ι) {r : ℝ≥0}, 0 < r →
      externalCoveringNumber (Real.toNNReal (diam (wordMap S w '' X)) * r) (wordMap S w '' Y) ≤
        (M : ℕ∞) * externalCoveringNumber r Y ∧
      externalCoveringNumber r Y ≤ (M : ℕ∞) *
        externalCoveringNumber (Real.toNNReal (diam (wordMap S w '' X)) * r) (wordMap S w '' Y) ∧
      coveringNumber (Real.toNNReal (diam (wordMap S w '' X)) * r) (wordMap S w '' Y) ≤
        (M : ℕ∞) * coveringNumber r Y ∧
      coveringNumber r Y ≤ (M : ℕ∞) *
        coveringNumber (Real.toNNReal (diam (wordMap S w '' X)) * r) (wordMap S w '' Y) :=
  let ⟨_, hD₁, hdiamX⟩ := h.exists_diam_image_X_bounds
  exists_coveringNumber_scale_bounds h hD₁ hdiamX

/-- **Limit-Set-Cylinder-Diameter Covering Number Scaling Bounds**: when `0 < diam h.limitSet`,
there exists `M ≥ 1` such that for every `Y ⊆ X`, finite word `w`, and `r > 0`, the external and
internal covering numbers of `wordMap S w '' Y` at scale
`Real.toNNReal (diam (wordMap S w '' h.limitSet)) * r` are within factor `M` of those of `Y`. -/
theorem IsConformalIFS.exists_coveringNumber_wordMap_diam_limitSet_bounds [Nontrivial E]
    (h : IsConformalIFS S X V) (hdiamF : 0 < diam h.limitSet) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {Y : Set E}, Y ⊆ X → ∀ (w : Word ι) {r : ℝ≥0}, 0 < r →
      externalCoveringNumber (Real.toNNReal (diam (wordMap S w '' h.limitSet)) * r)
        (wordMap S w '' Y) ≤ (M : ℕ∞) * externalCoveringNumber r Y ∧
      externalCoveringNumber r Y ≤ (M : ℕ∞) * externalCoveringNumber
        (Real.toNNReal (diam (wordMap S w '' h.limitSet)) * r) (wordMap S w '' Y) ∧
      coveringNumber (Real.toNNReal (diam (wordMap S w '' h.limitSet)) * r)
        (wordMap S w '' Y) ≤ (M : ℕ∞) * coveringNumber r Y ∧
      coveringNumber r Y ≤ (M : ℕ∞) * coveringNumber
        (Real.toNNReal (diam (wordMap S w '' h.limitSet)) * r) (wordMap S w '' Y) :=
  let ⟨_, hD₁, hbds⟩ := h.exists_diam_image_limitSet_bounds hdiamF
  exists_coveringNumber_scale_bounds h hD₁ fun w ↦ ⟨(hbds w).1, (hbds w).2.1.trans (hbds w).2.2⟩

end CoveringNumberBounds

/-! ### Section 7: Non-Vacuity Witnesses -/

section NonVacuity

/-- Positive non-vacuity witness: the middle-thirds Cantor IFS on `[0, 1]` with ambient open
interval `(-1/2, 3/2)` satisfies `IsConformalIFS`. -/
theorem isConformalIFS_cantor :
    IsConformalIFS (fun b : Bool ↦ fun x : ℝ ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Icc (0 : ℝ) 1) (Ioo (-1 / 2 : ℝ) (3 / 2)) := by
  let S : Bool → ℝ → ℝ := fun b x ↦ if b then x / 3 + 2 / 3 else x / 3
  let c : Bool → ℝ := fun b ↦ if b then 2 / 3 else 0
  have hSc : ∀ b x, S b x = x / 3 + c b := fun b x ↦ by cases b <;> simp [S, c]
  let L : ℝ →L[ℝ] ℝ := (3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hSf : ∀ b x, HasFDerivAt (S b) L x := fun b x ↦
    (((hasFDerivAt_id x).const_smul (3⁻¹ : ℝ)).add_const (c b)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [hSc]; simp [div_eq_inv_mul])
  have hSe : ∀ b x, fderiv ℝ (S b) x = L := fun b x ↦ (hSf b x).fderiv
  have hWf : ∀ w : Word Bool, ∀ x : ℝ,
      HasFDerivAt (wordMap S w) (((3⁻¹ : ℝ) ^ w.length) • ContinuousLinearMap.id ℝ ℝ) x := by
    intro w; induction w with
    | nil => intro x; simpa using hasFDerivAt_id x
    | cons b u ih =>
      intro x; rw [wordMap_cons]; exact (show L.comp
        (((3⁻¹ : ℝ) ^ u.length) • ContinuousLinearMap.id ℝ ℝ) = ((3⁻¹ : ℝ) ^ (b :: u).length) •
          ContinuousLinearMap.id ℝ ℝ by ext; simp [L, pow_succ']; ring) ▸
        (hSf b (wordMap S u x)).comp x (ih x)
  refine ⟨inferInstance, ⟨false⟩, isCompact_Icc, isConnected_Icc zero_le_one,
    ⟨1 / 2, by rw [interior_Icc]; norm_num⟩,
    fun b x hx ↦ by cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2],
    fun b x hx ↦ by
      rw [interior_Icc] at hx ⊢; cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2],
    fun i j hij ↦ by
      dsimp only; rw [interior_Icc, disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      cases i <;> cases j
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hx hy hxy hij
      all_goals first | exact (hij rfl).elim | linarith,
    ⟨1 / 2, by norm_num, fun x hx r hr ↦ by
      rw [Module.finrank_self, pow_one, interior_Icc]
      have hvol : ∀ a b : ℝ, Ioo a b ⊆ ball x r ∩ Ioo (0 : ℝ) 1 → b - a = r / 2 →
          (1 / 2 : ℝ) * r ≤ (volume (ball x r ∩ Ioo (0 : ℝ) 1)).toReal := fun a b hs hba ↦ by
        have htr : (volume (Ioo a b)).toReal ≤ (volume (ball x r ∩ Ioo (0 : ℝ) 1)).toReal :=
          ENNReal.toReal_mono (ne_top_of_le_ne_top measure_ball_lt_top.ne
            (measure_mono inter_subset_left)) (measure_mono hs)
        rw [Real.volume_Ioo, hba, ENNReal.toReal_ofReal (by linarith [hr.1])] at htr; linarith
      rcases le_or_gt x (1 / 2) with hx_le | hx_gt
      · exact hvol x (x + r / 2) (fun y hy ↦ ⟨by
          rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
          ⟨by linarith [hx.1, hy.1], by linarith [hy.2, hr.2]⟩⟩) (by ring)
      · exact hvol (x - r / 2) x (fun y hy ↦ ⟨by
          rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2, hr.1],
          ⟨by linarith [hy.1, hr.2], by linarith [hx.2, hy.2]⟩⟩) (by ring)⟩,
    isOpen_Ioo, isBounded_Ioo _ _, isConnected_Ioo (by norm_num),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun b _ hx ↦ by cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2],
    fun b ↦ by
      convert isOpen_Ioo (a := -1 / 6 + c b) (b := 1 / 2 + c b) using 1
      ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨3 * (y - c b), ⟨by linarith [hy.1],
        by linarith [hy.2]⟩, by change S b _ = _; rw [hSc]; ring⟩⟩
      have : y = x / 3 + c b := hxy.symm.trans (hSc b x)
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun b x _ y _ hxy ↦ by change S b x = S b y at hxy; rw [hSc, hSc] at hxy; linarith,
    fun b ↦ (contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hSf b x).differentiableAt, by
      change Continuous (fun x ↦ fderiv ℝ (S b) x); simpa [hSe] using continuous_const⟩).contDiffOn,
    ⟨1, zero_lt_one, fun b ↦ ⟨0, fun x _ y _ ↦ by
      change edist (fderiv ℝ (S b) x) (fderiv ℝ (S b) y) ≤ _; simp [hSe]⟩⟩,
    fun b x _ ↦ ⟨L, hSf b x, 3⁻¹, by norm_num, LinearIsometry.id, rfl⟩,
    ⟨1 / 2, by norm_num, fun b x _ ↦ by
      change ‖fderiv ℝ (S b) x‖ < 1 / 2; rw [hSe]; simp [L, norm_smul]; norm_num⟩,
    ⟨1, le_rfl, fun w x _ y _ ↦ by rw [(hWf w y).fderiv, (hWf w x).fderiv, one_mul]⟩⟩

/-- Negative non-vacuity witness: the constant identity system on `[0, 1]` fails `IsConformalIFS`
because its derivative has norm `1`, violating uniform strict contraction. -/
theorem not_isConformalIFS_id :
    ¬ IsConformalIFS (fun _ : Bool ↦ (id : ℝ → ℝ))
      (Icc (0 : ℝ) 1) (Ioo (-1 / 2 : ℝ) (3 / 2)) := by
  intro h; obtain ⟨ξ, hξ, hlt⟩ := h.contraction_lt_one
  have h0 := hlt false 0 (by norm_num); simp [fderiv_id] at h0; linarith [hξ.2]

end NonVacuity

end Dynamics

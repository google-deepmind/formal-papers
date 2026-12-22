module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.EReal.Operations

/-!
# Vertical Projection Graph Decomposition of Open Convex Sets

Given a normed real vector space `E` and a set `Ω ⊆ WithLp 2 (ℝ × E)`, the vertical fibers of
`closure Ω` over each base point `x' : E` define extended-real lower and upper graph functions
`ConvexBoundary.lowerGraph Ω : E → EReal` and `ConvexBoundary.upperGraph Ω : E → EReal`.
This module develops the structural theory of these graph functions for open convex sets together
with the coordinate-axis splitting linear isometry equivalence `ConvexBoundary.coordSplitEquiv` on
`EuclideanSpace ℝ (Fin (n + 1))`:

- **Extended-real vertical graph functions**: `ConvexBoundary.lowerGraph` and
  `ConvexBoundary.upperGraph`, their order and domain characterizations, monotonicity, and
  membership of finite graph points in `closure Ω` and `frontier Ω`.
- **Finiteness dichotomy**: for convex `Ω`, `lowerGraph Ω` is either finite on the entire
  projected closure `K := WithLp.snd '' closure Ω` or identically `⊥` on `K`
  (`ConvexBoundary.lowerGraph_ne_bot_iff_forall`,
  `ConvexBoundary.lowerGraph_eq_bot_or_forall_ne_bot`), and dually for `upperGraph Ω`
  (`ConvexBoundary.upperGraph_ne_top_iff_forall`,
  `ConvexBoundary.upperGraph_eq_top_or_forall_ne_top`).
- **Repaired open-set graph characterization**: for open convex `Ω`, the projection of `Ω` equals
  the interior of the projection of `closure Ω`
  (`ConvexBoundary.snd_image_eq_interior_snd_image_closure`), and
  `p ∈ Ω ↔ p.snd ∈ WithLp.snd '' Ω ∧ lowerGraph Ω p.snd < p.fst ∧ p.fst < upperGraph Ω p.snd`
  (`ConvexBoundary.mem_iff_mem_snd_image_and_lowerGraph_lt_lt_upperGraph`).
- **Convexity and concavity**: whenever `lowerGraph Ω` (resp. `upperGraph Ω`) is finite on
  `K := WithLp.snd '' closure Ω`, its real part `fun x' ↦ (lowerGraph Ω x').toReal` is convex
  (resp. concave) on `K` (`ConvexBoundary.convexOn_toReal_lowerGraph`,
  `ConvexBoundary.concaveOn_toReal_upperGraph`).
- **Supporting-hyperplane finiteness and frontier membership**: in a real inner product space,
  a supporting half-space `∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0` with `ν.fst < 0` (resp. `0 < ν.fst`) yields
  an explicit affine lower bound for `lowerGraph Ω` (resp. upper bound for `upperGraph Ω`), forces
  finiteness on `K`, identifies `lowerGraph Ω x₀.snd = x₀.fst` when `x₀ ∈ closure Ω`, and places
  every graph point over `K` in `frontier Ω` when `Ω` is open.
- **Coordinate-axis splitting**: `ConvexBoundary.coordSplitEquiv n i` isometrically splits
  `EuclideanSpace ℝ (Fin (n + 1))` into `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))` by extracting
  coordinate `i` via `Fin.removeNth` and reinserting it via `Fin.insertNth`.
- **Non-vacuity and sharpness witnesses**: finite two-sided graphs for the open unit ball in
  `EuclideanSpace ℝ (Fin 2)`, one-sided infinite lower graph for an open lower half-space, and the
  open-square counterexample certifying the `P(Ω)` versus `P(closure Ω)` repair.

## Main declarations

- `ConvexBoundary.lowerGraph`, `ConvexBoundary.upperGraph`, `ConvexBoundary.lowerGraph_def`,
  `ConvexBoundary.upperGraph_def`, `ConvexBoundary.lowerGraph_ne_top_of_mem_snd_closure`,
  `ConvexBoundary.upperGraph_ne_bot_of_mem_snd_closure`: extended-real vertical graph functions.
- `ConvexBoundary.lowerGraph_ne_bot_iff_forall`, `ConvexBoundary.upperGraph_ne_top_iff_forall`,
  `ConvexBoundary.lowerGraph_eq_bot_or_forall_ne_bot`,
  `ConvexBoundary.upperGraph_eq_top_or_forall_ne_top`: finiteness dichotomy on
  `WithLp.snd '' closure Ω`.
- `ConvexBoundary.snd_image_eq_interior_snd_image_closure`,
  `ConvexBoundary.mem_iff_mem_snd_image_and_lowerGraph_lt_lt_upperGraph`: repaired open-set graph
  characterization.
- `ConvexBoundary.convexOn_toReal_lowerGraph`, `ConvexBoundary.concaveOn_toReal_upperGraph`:
  convexity of the real lower graph and concavity of the real upper graph on
  `WithLp.snd '' closure Ω`.
- `ConvexBoundary.lowerGraph_ge_of_inner_le`, `ConvexBoundary.lowerGraph_ne_bot_of_inner_le`,
  `ConvexBoundary.lowerGraph_eq_of_mem_closure_of_inner_le`,
  `ConvexBoundary.toLp_toReal_lowerGraph_mem_frontier_of_inner_le`,
  `ConvexBoundary.upperGraph_le_of_inner_le`, `ConvexBoundary.upperGraph_ne_top_of_inner_le`,
  `ConvexBoundary.upperGraph_eq_of_mem_closure_of_inner_le`,
  `ConvexBoundary.toLp_toReal_upperGraph_mem_frontier_of_inner_le`: supporting-hyperplane
  finiteness and frontier membership criteria.
- `ConvexBoundary.coordSplitEquiv`, `ConvexBoundary.coordSplitEquiv_apply_fst`,
  `ConvexBoundary.coordSplitEquiv_apply_snd`, `ConvexBoundary.coordSplitEquiv_symm_toLp`:
  coordinate-axis splitting linear isometry equivalence.
- `ConvexBoundary.unitBall_lowerGraph_zero`,
  `ConvexBoundary.lowerHalfSpace_lowerGraph_and_upperGraph`,
  `ConvexBoundary.openSquare_mem_closure_projection_not_mem`: non-vacuity and sharpness witnesses.

## References

* Gyula Csató, Prosenjit Roy, *A fractional Hardy-Sobolev inequality of Michael-Simon type on
  convex hypersurfaces*, arXiv:2407.12439 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace ConvexBoundary

/-! ### Vertical lower and upper graph functions -/

private lemma toLp_fst_snd_eq {E : Type*} (p : WithLp 2 (ℝ × E)) :
    WithLp.toLp 2 (p.fst, p.snd) = p :=
  WithLp.ofLp_injective 2 rfl

section Basic

variable {E : Type*} [TopologicalSpace E] {Ω Ω₁ Ω₂ : Set (WithLp 2 (ℝ × E))} {x' : E}

private lemma continuous_toLp_mk_left (x' : E) :
    Continuous (fun t : ℝ ↦ WithLp.toLp 2 (t, x')) :=
  (WithLp.prod_continuous_toLp 2 ℝ E).comp (continuous_id.prodMk continuous_const)

private lemma continuous_toLp_mk_right (t : ℝ) :
    Continuous (fun y' : E ↦ WithLp.toLp 2 (t, y')) :=
  (WithLp.prod_continuous_toLp 2 ℝ E).comp (continuous_const.prodMk continuous_id)

/-- The extended-real vertical lower graph function of `Ω ⊆ WithLp 2 (ℝ × E)`, sending `x' : E` to
the infimum in `EReal` of the vertical fiber `{t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω}`.
It evaluates to `⊤` when `x' ∉ WithLp.snd '' closure Ω`. -/
noncomputable def lowerGraph (Ω : Set (WithLp 2 (ℝ × E))) (x' : E) : EReal :=
  sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω})

/-- The extended-real vertical upper graph function of `Ω ⊆ WithLp 2 (ℝ × E)`, sending `x' : E` to
the supremum in `EReal` of the vertical fiber `{t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω}`.
It evaluates to `⊥` when `x' ∉ WithLp.snd '' closure Ω`. -/
noncomputable def upperGraph (Ω : Set (WithLp 2 (ℝ × E))) (x' : E) : EReal :=
  sSup ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω})

theorem lowerGraph_def (Ω : Set (WithLp 2 (ℝ × E))) (x' : E) :
    lowerGraph Ω x' =
      sInf ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω}) := by
  rfl

theorem upperGraph_def (Ω : Set (WithLp 2 (ℝ × E))) (x' : E) :
    upperGraph Ω x' =
      sSup ((fun t : ℝ ↦ (t : EReal)) '' {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω}) := by
  rfl

private lemma isOpen_snd_image (hopen : IsOpen Ω) : IsOpen (WithLp.snd '' Ω) :=
  (isOpenMap_snd.comp (WithLp.homeomorphProd 2 ℝ E).isOpenMap) _ hopen

@[simp, grind =]
theorem lowerGraph_empty (x' : E) : lowerGraph (∅ : Set (WithLp 2 (ℝ × E))) x' = ⊤ := by
  simp [lowerGraph_def]

@[simp, grind =]
theorem upperGraph_empty (x' : E) : upperGraph (∅ : Set (WithLp 2 (ℝ × E))) x' = ⊥ := by
  simp [upperGraph_def]

/-- Any vertical height `(t, x')` in `closure Ω` bounds `lowerGraph Ω x'` from above. -/
theorem lowerGraph_le_of_mem_closure {t : ℝ} (ht : WithLp.toLp 2 (t, x') ∈ closure Ω) :
    lowerGraph Ω x' ≤ (t : EReal) :=
  sInf_le ⟨t, ht, rfl⟩

/-- Any vertical height `(t, x')` in `closure Ω` bounds `upperGraph Ω x'` from below. -/
theorem le_upperGraph_of_mem_closure {t : ℝ} (ht : WithLp.toLp 2 (t, x') ∈ closure Ω) :
    (t : EReal) ≤ upperGraph Ω x' :=
  le_sSup ⟨t, ht, rfl⟩

theorem le_lowerGraph_iff {a : EReal} :
    a ≤ lowerGraph Ω x' ↔ ∀ t : ℝ, WithLp.toLp 2 (t, x') ∈ closure Ω → a ≤ (t : EReal) := by
  simp [lowerGraph_def, le_sInf_iff]

theorem upperGraph_le_iff {a : EReal} :
    upperGraph Ω x' ≤ a ↔ ∀ t : ℝ, WithLp.toLp 2 (t, x') ∈ closure Ω → (t : EReal) ≤ a := by
  simp [upperGraph_def, sSup_le_iff]

theorem lowerGraph_lt_iff {a : EReal} :
    lowerGraph Ω x' < a ↔ ∃ t : ℝ, WithLp.toLp 2 (t, x') ∈ closure Ω ∧ (t : EReal) < a := by
  simp [lowerGraph_def, sInf_lt_iff]

theorem lt_upperGraph_iff {a : EReal} :
    a < upperGraph Ω x' ↔ ∃ t : ℝ, WithLp.toLp 2 (t, x') ∈ closure Ω ∧ a < (t : EReal) := by
  simp [upperGraph_def, lt_sSup_iff]

/-- Outside the projected closure `WithLp.snd '' closure Ω`, `lowerGraph Ω x'` equals `⊤`. -/
theorem lowerGraph_eq_top_of_notMem_snd_closure (hx' : x' ∉ WithLp.snd '' closure Ω) :
    lowerGraph Ω x' = ⊤ := by
  have hempty : {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro ht
    exact hx' ⟨WithLp.toLp 2 (t, x'), ht, rfl⟩
  simp [lowerGraph_def, hempty]

/-- Outside the projected closure `WithLp.snd '' closure Ω`, `upperGraph Ω x'` equals `⊥`. -/
theorem upperGraph_eq_bot_of_notMem_snd_closure (hx' : x' ∉ WithLp.snd '' closure Ω) :
    upperGraph Ω x' = ⊥ := by
  have hempty : {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro ht
    exact hx' ⟨WithLp.toLp 2 (t, x'), ht, rfl⟩
  simp [upperGraph_def, hempty]

/-- Over any point in the projected closure `WithLp.snd '' closure Ω`, the lower graph function
never takes the value `⊤`. -/
theorem lowerGraph_ne_top_of_mem_snd_closure (hx' : x' ∈ WithLp.snd '' closure Ω) :
    lowerGraph Ω x' ≠ ⊤ := by
  obtain ⟨p, hp, rfl⟩ := hx'
  have hp' : WithLp.toLp 2 (p.fst, p.snd) ∈ closure Ω := by rwa [toLp_fst_snd_eq]
  exact ne_top_of_le_ne_top (EReal.coe_ne_top p.fst) (lowerGraph_le_of_mem_closure hp')

/-- Over any point in the projected closure `WithLp.snd '' closure Ω`, the upper graph function
never takes the value `⊥`. -/
theorem upperGraph_ne_bot_of_mem_snd_closure (hx' : x' ∈ WithLp.snd '' closure Ω) :
    upperGraph Ω x' ≠ ⊥ := by
  obtain ⟨p, hp, rfl⟩ := hx'
  have hp' : WithLp.toLp 2 (p.fst, p.snd) ∈ closure Ω := by rwa [toLp_fst_snd_eq]
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot p.fst) (le_upperGraph_of_mem_closure hp')

theorem lowerGraph_ne_top_iff : lowerGraph Ω x' ≠ ⊤ ↔ x' ∈ WithLp.snd '' closure Ω := by
  refine ⟨fun h ↦ ?_, lowerGraph_ne_top_of_mem_snd_closure⟩
  by_contra hx'
  exact h (lowerGraph_eq_top_of_notMem_snd_closure hx')

theorem upperGraph_ne_bot_iff : upperGraph Ω x' ≠ ⊥ ↔ x' ∈ WithLp.snd '' closure Ω := by
  refine ⟨fun h ↦ ?_, upperGraph_ne_bot_of_mem_snd_closure⟩
  by_contra hx'
  exact h (upperGraph_eq_bot_of_notMem_snd_closure hx')

/-- Over any point `x' ∈ WithLp.snd '' closure Ω`, `lowerGraph Ω x' ≤ upperGraph Ω x'`. -/
theorem lowerGraph_le_upperGraph_of_mem_snd_closure (hx' : x' ∈ WithLp.snd '' closure Ω) :
    lowerGraph Ω x' ≤ upperGraph Ω x' := by
  obtain ⟨p, hp, rfl⟩ := hx'
  have hp' : WithLp.toLp 2 (p.fst, p.snd) ∈ closure Ω := by rwa [toLp_fst_snd_eq]
  exact (lowerGraph_le_of_mem_closure hp').trans (le_upperGraph_of_mem_closure hp')

/-- `lowerGraph` is antitone with respect to set inclusion `Ω₁ ⊆ Ω₂`. -/
theorem lowerGraph_anti (hsub : Ω₁ ⊆ Ω₂) (x' : E) : lowerGraph Ω₂ x' ≤ lowerGraph Ω₁ x' :=
  le_lowerGraph_iff.2 fun _ ht ↦ lowerGraph_le_of_mem_closure (closure_mono hsub ht)

/-- `upperGraph` is monotone with respect to set inclusion `Ω₁ ⊆ Ω₂`. -/
theorem upperGraph_mono (hsub : Ω₁ ⊆ Ω₂) (x' : E) : upperGraph Ω₁ x' ≤ upperGraph Ω₂ x' :=
  upperGraph_le_iff.2 fun _ ht ↦ le_upperGraph_of_mem_closure (closure_mono hsub ht)

/-- Whenever `lowerGraph Ω x'` is finite, the point `((lowerGraph Ω x').toReal, x')` lies in
`closure Ω`. -/
theorem toLp_toReal_lowerGraph_mem_closure (hbot : lowerGraph Ω x' ≠ ⊥)
    (htop : lowerGraph Ω x' ≠ ⊤) :
    WithLp.toLp 2 ((lowerGraph Ω x').toReal, x') ∈ closure Ω := by
  set t₀ : ℝ := (lowerGraph Ω x').toReal
  have ht₀ : (t₀ : EReal) = lowerGraph Ω x' := EReal.coe_toReal htop hbot
  have hclosed : IsClosed {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω} :=
    isClosed_closure.preimage (continuous_toLp_mk_left x')
  suffices hmem : t₀ ∈ closure {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω} by
    rwa [hclosed.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : lowerGraph Ω x' < ((t₀ + ε : ℝ) : EReal) := by
    rw [← ht₀]
    exact EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right t₀ hε)
  obtain ⟨t, ht, htlt⟩ := lowerGraph_lt_iff.1 hlt
  have hle : t₀ ≤ t := by
    rw [← EReal.coe_le_coe_iff, ht₀]
    exact lowerGraph_le_of_mem_closure ht
  refine ⟨t, ht, ?_⟩
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hle), neg_sub]
  linarith [EReal.coe_lt_coe_iff.1 htlt]

/-- Whenever `upperGraph Ω x'` is finite, the point `((upperGraph Ω x').toReal, x')` lies in
`closure Ω`. -/
theorem toLp_toReal_upperGraph_mem_closure (hbot : upperGraph Ω x' ≠ ⊥)
    (htop : upperGraph Ω x' ≠ ⊤) :
    WithLp.toLp 2 ((upperGraph Ω x').toReal, x') ∈ closure Ω := by
  set t₀ : ℝ := (upperGraph Ω x').toReal
  have ht₀ : (t₀ : EReal) = upperGraph Ω x' := EReal.coe_toReal htop hbot
  have hclosed : IsClosed {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω} :=
    isClosed_closure.preimage (continuous_toLp_mk_left x')
  suffices hmem : t₀ ∈ closure {t : ℝ | WithLp.toLp 2 (t, x') ∈ closure Ω} by
    rwa [hclosed.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : ((t₀ - ε : ℝ) : EReal) < upperGraph Ω x' := by
    rw [← ht₀]
    exact EReal.coe_lt_coe_iff.2 (sub_lt_self t₀ hε)
  obtain ⟨t, ht, htlt⟩ := lt_upperGraph_iff.1 hlt
  have hle : t ≤ t₀ := by
    rw [← EReal.coe_le_coe_iff, ht₀]
    exact le_upperGraph_of_mem_closure ht
  refine ⟨t, ht, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hle)]
  linarith [EReal.coe_lt_coe_iff.1 htlt]

/-- For an open set `Ω`, every finite value of `lowerGraph Ω` produces a point of `frontier Ω`. -/
theorem toLp_toReal_lowerGraph_mem_frontier (hopen : IsOpen Ω) (hbot : lowerGraph Ω x' ≠ ⊥)
    (htop : lowerGraph Ω x' ≠ ⊤) :
    WithLp.toLp 2 ((lowerGraph Ω x').toReal, x') ∈ frontier Ω := by
  refine ⟨toLp_toReal_lowerGraph_mem_closure hbot htop, ?_⟩
  rw [hopen.interior_eq]
  intro hmem
  set t₀ : ℝ := (lowerGraph Ω x').toReal
  have ht₀ : (t₀ : EReal) = lowerGraph Ω x' := EReal.coe_toReal htop hbot
  have hslice : IsOpen {t : ℝ | WithLp.toLp 2 (t, x') ∈ Ω} :=
    hopen.preimage (continuous_toLp_mk_left x')
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hslice t₀ hmem
  have hbelow : WithLp.toLp 2 (t₀ - ε / 2, x') ∈ closure Ω :=
    subset_closure <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith
  have hle := lowerGraph_le_of_mem_closure hbelow
  rw [← ht₀, EReal.coe_le_coe_iff] at hle
  linarith

/-- For an open set `Ω`, every finite value of `upperGraph Ω` produces a point of `frontier Ω`. -/
theorem toLp_toReal_upperGraph_mem_frontier (hopen : IsOpen Ω) (hbot : upperGraph Ω x' ≠ ⊥)
    (htop : upperGraph Ω x' ≠ ⊤) :
    WithLp.toLp 2 ((upperGraph Ω x').toReal, x') ∈ frontier Ω := by
  refine ⟨toLp_toReal_upperGraph_mem_closure hbot htop, ?_⟩
  rw [hopen.interior_eq]
  intro hmem
  set t₀ : ℝ := (upperGraph Ω x').toReal
  have ht₀ : (t₀ : EReal) = upperGraph Ω x' := EReal.coe_toReal htop hbot
  have hslice : IsOpen {t : ℝ | WithLp.toLp 2 (t, x') ∈ Ω} :=
    hopen.preimage (continuous_toLp_mk_left x')
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hslice t₀ hmem
  have habove : WithLp.toLp 2 (t₀ + ε / 2, x') ∈ closure Ω :=
    subset_closure <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      linarith
  have hle := le_upperGraph_of_mem_closure habove
  rw [← ht₀, EReal.coe_le_coe_iff] at hle
  linarith

end Basic

/-! ### Finiteness dichotomy, open-set characterization, and convexity/concavity -/

section ConvexProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set (WithLp 2 (ℝ × E))}

private lemma tendsto_const_div_nat_add_one (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
  exact h.congr fun n ↦ by simp [Function.comp_apply]

private lemma tendsto_one_sub_smul_add_smul {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 0))
    (x' y' : E) :
    Tendsto (fun n ↦ (1 - lam n) • x' + lam n • y') atTop (𝓝 x') := by
  have h1 : Tendsto (fun n ↦ (1 - lam n) • x') atTop (𝓝 ((1 - (0 : ℝ)) • x')) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hlam).smul_const x'
  have h2 : Tendsto (fun n ↦ lam n • y') atTop (𝓝 ((0 : ℝ) • y')) :=
    hlam.smul_const y'
  simpa using h1.add h2

/-- The projection of a convex set onto the second factor is convex. -/
theorem convex_snd_image (hconv : Convex ℝ Ω) : Convex ℝ (WithLp.snd '' Ω) :=
  hconv.linear_image (WithLp.sndₗ 2 ℝ ℝ E)

/-- The projection of the closure of a convex set onto the second factor is convex. -/
theorem convex_snd_image_closure (hconv : Convex ℝ Ω) : Convex ℝ (WithLp.snd '' closure Ω) :=
  hconv.closure.linear_image (WithLp.sndₗ 2 ℝ ℝ E)

/-- If `Ω` is convex and `lowerGraph Ω y' = ⊥` at some point `y'`, then `lowerGraph Ω x' = ⊥` at
every point `x' ∈ WithLp.snd '' closure Ω`. -/
theorem lowerGraph_eq_bot_of_exists_eq_bot (hconv : Convex ℝ Ω) {x' y' : E}
    (hx' : x' ∈ WithLp.snd '' closure Ω) (hy' : lowerGraph Ω y' = ⊥) :
    lowerGraph Ω x' = ⊥ := by
  obtain ⟨p₀, hp₀, rfl⟩ := hx'
  set t₀ : ℝ := p₀.fst
  set x' : E := p₀.snd
  have hp₀' : WithLp.toLp 2 (t₀, x') ∈ closure Ω := by rwa [toLp_fst_snd_eq]
  have hray : ∀ t : ℝ, t < t₀ → WithLp.toLp 2 (t, x') ∈ closure Ω := by
    intro t ht
    have hseq : ∀ n : ℕ, ∃ r : ℝ, WithLp.toLp 2 (r, y') ∈ closure Ω ∧ r < t - (n + 1 : ℝ) := by
      intro n
      have hlt : lowerGraph Ω y' < ((t - (n + 1 : ℝ) : ℝ) : EReal) := by
        rw [hy']
        exact EReal.bot_lt_coe _
      obtain ⟨r, hr, hrlt⟩ := lowerGraph_lt_iff.1 hlt
      exact ⟨r, hr, EReal.coe_lt_coe_iff.1 hrlt⟩
    choose r hr hrlt using hseq
    let lam : ℕ → ℝ := fun n ↦ (t₀ - t) / (t₀ - r n)
    have hden_pos : ∀ n : ℕ, 0 < t₀ - r n := fun n ↦ by
      have : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      linarith [hrlt n]
    have hlam_mem : ∀ n : ℕ, 0 ≤ lam n ∧ lam n ≤ 1 := fun n ↦ by
      have hden := hden_pos n
      have hlt_r : r n < t := by
        have : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        linarith [hrlt n]
      refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
    let q : ℕ → WithLp 2 (ℝ × E) := fun n ↦
      (1 - lam n) • WithLp.toLp 2 (t₀, x') + lam n • WithLp.toLp 2 (r n, y')
    have hq_mem : ∀ n : ℕ, q n ∈ closure Ω := fun n ↦
      hconv.closure hp₀' (hr n) (sub_nonneg.2 (hlam_mem n).2) (hlam_mem n).1 (sub_add_cancel _ _)
    have hq_eq : ∀ n : ℕ, q n = WithLp.toLp 2 (t, (1 - lam n) • x' + lam n • y') := by
      intro n
      have hden : t₀ - r n ≠ 0 := (hden_pos n).ne'
      apply WithLp.ofLp_injective
      ext
      · change (1 - (t₀ - t) / (t₀ - r n)) * t₀ + ((t₀ - t) / (t₀ - r n)) * r n = t
        field_simp [hden]
        ring
      · rfl
    have hlam_tendsto : Tendsto lam atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ (hlam_mem n).1) (fun n ↦ ?_)
        (tendsto_const_div_nat_add_one (t₀ - t))
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_left (by linarith) hpos (by linarith [hrlt n])
    have hq_tendsto : Tendsto q atTop (𝓝 (WithLp.toLp 2 (t, x'))) := by
      have hcomb := tendsto_one_sub_smul_add_smul hlam_tendsto x' y'
      have htoLp : Tendsto (fun n ↦ WithLp.toLp 2 (t, (1 - lam n) • x' + lam n • y'))
          atTop (𝓝 (WithLp.toLp 2 (t, x'))) :=
        (continuous_toLp_mk_right t).continuousAt.tendsto.comp hcomb
      exact htoLp.congr fun n ↦ (hq_eq n).symm
    exact isClosed_closure.mem_of_tendsto hq_tendsto (Eventually.of_forall hq_mem)
  rw [eq_bot_iff]
  refine le_of_forall_gt fun a ha ↦ ?_
  cases a using EReal.rec with
  | bot => exact (not_lt_of_ge le_rfl ha).elim
  | top => exact (lowerGraph_le_of_mem_closure hp₀').trans_lt (EReal.coe_lt_top t₀)
  | coe r =>
    have hlt : min (r - 1) (t₀ - 1) < t₀ := (min_le_right _ _).trans_lt (by linarith)
    have hle := lowerGraph_le_of_mem_closure (hray _ hlt)
    have hlt_r : ((min (r - 1) (t₀ - 1) : ℝ) : EReal) < (r : EReal) :=
      EReal.coe_lt_coe_iff.2 ((min_le_left _ _).trans_lt (by linarith))
    exact hle.trans_lt hlt_r

/-- **Lower finiteness dichotomy**: for a convex set `Ω`, `lowerGraph Ω` is finite (not `⊥`) at
one point of `K := WithLp.snd '' closure Ω` if and only if it is finite at every point of `K`. -/
theorem lowerGraph_ne_bot_iff_forall (hconv : Convex ℝ Ω) {x' : E}
    (hx' : x' ∈ WithLp.snd '' closure Ω) :
    lowerGraph Ω x' ≠ ⊥ ↔ ∀ y' ∈ WithLp.snd '' closure Ω, lowerGraph Ω y' ≠ ⊥ := by
  refine ⟨fun hx y' hy' hy_bot ↦ hx (lowerGraph_eq_bot_of_exists_eq_bot hconv hx' hy_bot),
    fun h ↦ h x' hx'⟩

/-- **Lower dichotomy on the projected closure**: for a convex set `Ω`, either `lowerGraph Ω` is
identically `⊥` on `WithLp.snd '' closure Ω`, or it never takes the value `⊥` there. -/
theorem lowerGraph_eq_bot_or_forall_ne_bot (hconv : Convex ℝ Ω) :
    (∀ x' ∈ WithLp.snd '' closure Ω, lowerGraph Ω x' = ⊥) ∨
      (∀ x' ∈ WithLp.snd '' closure Ω, lowerGraph Ω x' ≠ ⊥) := by
  by_cases h : ∃ y' ∈ WithLp.snd '' closure Ω, lowerGraph Ω y' = ⊥
  · obtain ⟨y', _, hy'⟩ := h
    exact Or.inl fun x' hx' ↦ lowerGraph_eq_bot_of_exists_eq_bot hconv hx' hy'
  · push Not at h
    exact Or.inr h

/-- If `Ω` is convex and `upperGraph Ω y' = ⊤` at some point `y'`, then `upperGraph Ω x' = ⊤` at
every point `x' ∈ WithLp.snd '' closure Ω`. -/
theorem upperGraph_eq_top_of_exists_eq_top (hconv : Convex ℝ Ω) {x' y' : E}
    (hx' : x' ∈ WithLp.snd '' closure Ω) (hy' : upperGraph Ω y' = ⊤) :
    upperGraph Ω x' = ⊤ := by
  obtain ⟨p₀, hp₀, rfl⟩ := hx'
  set t₀ : ℝ := p₀.fst
  set x' : E := p₀.snd
  have hp₀' : WithLp.toLp 2 (t₀, x') ∈ closure Ω := by rwa [toLp_fst_snd_eq]
  have hray : ∀ t : ℝ, t₀ < t → WithLp.toLp 2 (t, x') ∈ closure Ω := by
    intro t ht
    have hseq : ∀ n : ℕ, ∃ r : ℝ, WithLp.toLp 2 (r, y') ∈ closure Ω ∧ t + (n + 1 : ℝ) < r := by
      intro n
      have hlt : ((t + (n + 1 : ℝ) : ℝ) : EReal) < upperGraph Ω y' := by
        rw [hy']
        exact EReal.coe_lt_top _
      obtain ⟨r, hr, hrlt⟩ := lt_upperGraph_iff.1 hlt
      exact ⟨r, hr, EReal.coe_lt_coe_iff.1 hrlt⟩
    choose r hr hrlt using hseq
    let lam : ℕ → ℝ := fun n ↦ (t - t₀) / (r n - t₀)
    have hden_pos : ∀ n : ℕ, 0 < r n - t₀ := fun n ↦ by
      have : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      linarith [hrlt n]
    have hlam_mem : ∀ n : ℕ, 0 ≤ lam n ∧ lam n ≤ 1 := fun n ↦ by
      have hden := hden_pos n
      have hlt_r : t < r n := by
        have : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        linarith [hrlt n]
      refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
    let q : ℕ → WithLp 2 (ℝ × E) := fun n ↦
      (1 - lam n) • WithLp.toLp 2 (t₀, x') + lam n • WithLp.toLp 2 (r n, y')
    have hq_mem : ∀ n : ℕ, q n ∈ closure Ω := fun n ↦
      hconv.closure hp₀' (hr n) (sub_nonneg.2 (hlam_mem n).2) (hlam_mem n).1 (sub_add_cancel _ _)
    have hq_eq : ∀ n : ℕ, q n = WithLp.toLp 2 (t, (1 - lam n) • x' + lam n • y') := by
      intro n
      have hden : r n - t₀ ≠ 0 := (hden_pos n).ne'
      apply WithLp.ofLp_injective
      ext
      · change (1 - (t - t₀) / (r n - t₀)) * t₀ + ((t - t₀) / (r n - t₀)) * r n = t
        field_simp [hden]
        ring
      · rfl
    have hlam_tendsto : Tendsto lam atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ (hlam_mem n).1) (fun n ↦ ?_)
        (tendsto_const_div_nat_add_one (t - t₀))
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact div_le_div_of_nonneg_left (by linarith) hpos (by linarith [hrlt n])
    have hq_tendsto : Tendsto q atTop (𝓝 (WithLp.toLp 2 (t, x'))) := by
      have hcomb := tendsto_one_sub_smul_add_smul hlam_tendsto x' y'
      have htoLp : Tendsto (fun n ↦ WithLp.toLp 2 (t, (1 - lam n) • x' + lam n • y'))
          atTop (𝓝 (WithLp.toLp 2 (t, x'))) :=
        (continuous_toLp_mk_right t).continuousAt.tendsto.comp hcomb
      exact htoLp.congr fun n ↦ (hq_eq n).symm
    exact isClosed_closure.mem_of_tendsto hq_tendsto (Eventually.of_forall hq_mem)
  rw [eq_top_iff]
  refine le_of_forall_lt fun a ha ↦ ?_
  cases a using EReal.rec with
  | bot => exact (EReal.bot_lt_coe t₀).trans_le (le_upperGraph_of_mem_closure hp₀')
  | top => exact (not_lt_of_ge le_rfl ha).elim
  | coe r =>
    have hlt : t₀ < max (r + 1) (t₀ + 1) := (by linarith : t₀ < t₀ + 1).trans_le (le_max_right _ _)
    have hle := le_upperGraph_of_mem_closure (hray _ hlt)
    have hr_lt : (r : EReal) < ((max (r + 1) (t₀ + 1) : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.2 ((by linarith : r < r + 1).trans_le (le_max_left _ _))
    exact hr_lt.trans_le hle

/-- **Upper finiteness dichotomy**: for a convex set `Ω`, `upperGraph Ω` is finite (not `⊤`) at
one point of `K := WithLp.snd '' closure Ω` if and only if it is finite at every point of `K`. -/
theorem upperGraph_ne_top_iff_forall (hconv : Convex ℝ Ω) {x' : E}
    (hx' : x' ∈ WithLp.snd '' closure Ω) :
    upperGraph Ω x' ≠ ⊤ ↔ ∀ y' ∈ WithLp.snd '' closure Ω, upperGraph Ω y' ≠ ⊤ := by
  refine ⟨fun hx y' hy' hy_top ↦ hx (upperGraph_eq_top_of_exists_eq_top hconv hx' hy_top),
    fun h ↦ h x' hx'⟩

/-- **Upper dichotomy on the projected closure**: for a convex set `Ω`, either `upperGraph Ω` is
identically `⊤` on `WithLp.snd '' closure Ω`, or it never takes the value `⊤` there. -/
theorem upperGraph_eq_top_or_forall_ne_top (hconv : Convex ℝ Ω) :
    (∀ x' ∈ WithLp.snd '' closure Ω, upperGraph Ω x' = ⊤) ∨
      (∀ x' ∈ WithLp.snd '' closure Ω, upperGraph Ω x' ≠ ⊤) := by
  by_cases h : ∃ y' ∈ WithLp.snd '' closure Ω, upperGraph Ω y' = ⊤
  · obtain ⟨y', _, hy'⟩ := h
    exact Or.inl fun x' hx' ↦ upperGraph_eq_top_of_exists_eq_top hconv hx' hy'
  · push Not at h
    exact Or.inr h

/-- For an open convex set `Ω ⊆ WithLp 2 (ℝ × E)`, the projection of `Ω` onto `E` coincides with
the interior of the projection of `closure Ω`. -/
theorem snd_image_eq_interior_snd_image_closure (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) :
    WithLp.snd '' Ω = interior (WithLp.snd '' closure Ω) := by
  refine Subset.antisymm
    (interior_maximal (image_mono subset_closure) (isOpen_snd_image hopen)) ?_
  intro x' hx'
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp at hx'
  have hcont : Continuous (fun t : ℝ ↦ x' + t • (x' - y.snd)) := by fun_prop
  have hpre : IsOpen
      ((fun t : ℝ ↦ x' + t • (x' - y.snd)) ⁻¹' interior (WithLp.snd '' closure Ω)) :=
    isOpen_interior.preimage hcont
  have hzero : (0 : ℝ) ∈ (fun t : ℝ ↦ x' + t • (x' - y.snd)) ⁻¹'
      interior (WithLp.snd '' closure Ω) := by
    simpa using hx'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hpre 0 hzero
  set ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hmem_cl : x' + ε • (x' - y.snd) ∈ WithLp.snd '' closure Ω :=
    interior_subset <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
      dsimp [ε]
      linarith
  obtain ⟨z, hz, hzsnd⟩ := hmem_cl
  set a : ℝ := ε / (1 + ε)
  set b : ℝ := 1 / (1 + ε)
  have hden : (0 : ℝ) < 1 + ε := by linarith
  have ha : 0 < a := div_pos hε hden
  have hb : 0 < b := div_pos one_pos hden
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hw : a • y + b • z ∈ Ω := by
    rw [← hopen.interior_eq]
    exact hconv.combo_interior_closure_mem_interior (hopen.interior_eq.symm ▸ hy) hz ha hb.le hab
  refine ⟨a • y + b • z, hw, ?_⟩
  change a • y.snd + b • z.snd = x'
  rw [hzsnd]
  have hcomb : a • y.snd + b • (x' + ε • (x' - y.snd)) =
      (b + b * ε) • x' + (a - b * ε) • y.snd := by
    rw [smul_add, smul_smul, smul_sub, add_smul, sub_smul]
    abel
  rw [hcomb]
  have h1 : b + b * ε = 1 := by
    dsimp [b]
    field_simp [hden.ne']
  have h2 : a - b * ε = 0 := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  rw [h1, h2, one_smul, zero_smul, add_zero]

/-- **Repaired vertical graph characterization of an open convex set**: a point
`p : WithLp 2 (ℝ × E)` belongs to an open convex set `Ω` if and only if `p.snd ∈ WithLp.snd '' Ω`
and `lowerGraph Ω p.snd < p.fst < upperGraph Ω p.snd`. -/
theorem mem_iff_mem_snd_image_and_lowerGraph_lt_lt_upperGraph (hopen : IsOpen Ω)
    (hconv : Convex ℝ Ω) (p : WithLp 2 (ℝ × E)) :
    p ∈ Ω ↔ p.snd ∈ WithLp.snd '' Ω ∧ lowerGraph Ω p.snd < (p.fst : EReal) ∧
      (p.fst : EReal) < upperGraph Ω p.snd := by
  constructor
  · intro hp
    have hslice : IsOpen {t : ℝ | WithLp.toLp 2 (t, p.snd) ∈ Ω} :=
      hopen.preimage (continuous_toLp_mk_left p.snd)
    have hp' : p.fst ∈ {t : ℝ | WithLp.toLp 2 (t, p.snd) ∈ Ω} := by
      change WithLp.toLp 2 (p.fst, p.snd) ∈ Ω
      rwa [toLp_fst_snd_eq]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hslice p.fst hp'
    refine ⟨⟨p, hp, rfl⟩, ?_, ?_⟩
    · have hbelow : WithLp.toLp 2 (p.fst - ε / 2, p.snd) ∈ closure Ω :=
        subset_closure <| hball <| by
          rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
            abs_of_pos (half_pos hε)]
          linarith
      exact (lowerGraph_le_of_mem_closure hbelow).trans_lt
        (EReal.coe_lt_coe_iff.2 (by linarith))
    · have habove : WithLp.toLp 2 (p.fst + ε / 2, p.snd) ∈ closure Ω :=
        subset_closure <| hball <| by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
          linarith
      exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le (le_upperGraph_of_mem_closure habove)
  · rintro ⟨⟨q₀, hq₀, hq₀snd⟩, hlow, hhigh⟩
    obtain ⟨t₁, ht₁, ht₁lt⟩ := lowerGraph_lt_iff.1 hlow
    obtain ⟨t₂, ht₂, ht₂gt⟩ := lt_upperGraph_iff.1 hhigh
    have ht₁' : t₁ < p.fst := EReal.coe_lt_coe_iff.1 ht₁lt
    have ht₂' : p.fst < t₂ := EReal.coe_lt_coe_iff.1 ht₂gt
    rcases lt_trichotomy p.fst q₀.fst with hlt | heq | hgt
    · set a : ℝ := (q₀.fst - p.fst) / (q₀.fst - t₁)
      set b : ℝ := (p.fst - t₁) / (q₀.fst - t₁)
      have hden : 0 < q₀.fst - t₁ := by linarith
      have ha : 0 < a := div_pos (by linarith) hden
      have hb : 0 < b := div_pos (by linarith) hden
      have hab : a + b = 1 := by
        dsimp [a, b]
        field_simp [hden.ne']
        ring
      have hmem : a • WithLp.toLp 2 (t₁, p.snd) + b • q₀ ∈ Ω := by
        rw [← hopen.interior_eq]
        exact hconv.combo_closure_interior_mem_interior ht₁
          (hopen.interior_eq.symm ▸ hq₀) ha.le hb hab
      have hpeq : a • WithLp.toLp 2 (t₁, p.snd) + b • q₀ = p := by
        apply WithLp.ofLp_injective
        ext
        · change a * t₁ + b * q₀.fst = p.fst
          dsimp [a, b]
          field_simp [hden.ne']
          ring
        · change a • p.snd + b • q₀.snd = p.snd
          rw [hq₀snd, ← add_smul, hab, one_smul]
      rwa [← hpeq]
    · have hpeq : q₀ = p := by
        apply WithLp.ofLp_injective
        exact Prod.ext heq.symm hq₀snd
      rwa [← hpeq]
    · set a : ℝ := (t₂ - p.fst) / (t₂ - q₀.fst)
      set b : ℝ := (p.fst - q₀.fst) / (t₂ - q₀.fst)
      have hden : 0 < t₂ - q₀.fst := by linarith
      have ha : 0 < a := div_pos (by linarith) hden
      have hb : 0 < b := div_pos (by linarith) hden
      have hab : a + b = 1 := by
        dsimp [a, b]
        field_simp [hden.ne']
        ring
      have hmem : a • q₀ + b • WithLp.toLp 2 (t₂, p.snd) ∈ Ω := by
        rw [← hopen.interior_eq]
        exact hconv.combo_interior_closure_mem_interior
          (hopen.interior_eq.symm ▸ hq₀) ht₂ ha hb.le hab
      have hpeq : a • q₀ + b • WithLp.toLp 2 (t₂, p.snd) = p := by
        apply WithLp.ofLp_injective
        ext
        · change a * q₀.fst + b * t₂ = p.fst
          dsimp [a, b]
          field_simp [hden.ne']
          ring
        · change a • q₀.snd + b • p.snd = p.snd
          rw [hq₀snd, ← add_smul, hab, one_smul]
      rwa [← hpeq]

/-- Equivalent form of `mem_iff_mem_snd_image_and_lowerGraph_lt_lt_upperGraph` using
`interior (WithLp.snd '' closure Ω)`. -/
theorem mem_iff_mem_interior_snd_image_closure_and_lowerGraph_lt_lt_upperGraph
    (hopen : IsOpen Ω) (hconv : Convex ℝ Ω) (p : WithLp 2 (ℝ × E)) :
    p ∈ Ω ↔ p.snd ∈ interior (WithLp.snd '' closure Ω) ∧
      lowerGraph Ω p.snd < (p.fst : EReal) ∧ (p.fst : EReal) < upperGraph Ω p.snd := by
  rw [← snd_image_eq_interior_snd_image_closure hopen hconv]
  exact mem_iff_mem_snd_image_and_lowerGraph_lt_lt_upperGraph hopen hconv p

/-- If `Ω` is convex and `lowerGraph Ω` never takes the value `⊥` on `K := WithLp.snd '' closure Ω`,
then `fun x' ↦ (lowerGraph Ω x').toReal` is convex on `K`. -/
theorem convexOn_toReal_lowerGraph (hconv : Convex ℝ Ω)
    (hfin : ∀ x' ∈ WithLp.snd '' closure Ω, lowerGraph Ω x' ≠ ⊥) :
    ConvexOn ℝ (WithLp.snd '' closure Ω) (fun x' ↦ (lowerGraph Ω x').toReal) := by
  have hK : Convex ℝ (WithLp.snd '' closure Ω) := convex_snd_image_closure hconv
  refine ⟨hK, fun x' hx' y' hy' a b ha hb hab ↦ ?_⟩
  have hpx : WithLp.toLp 2 ((lowerGraph Ω x').toReal, x') ∈ closure Ω :=
    toLp_toReal_lowerGraph_mem_closure (hfin x' hx') (lowerGraph_ne_top_of_mem_snd_closure hx')
  have hpy : WithLp.toLp 2 ((lowerGraph Ω y').toReal, y') ∈ closure Ω :=
    toLp_toReal_lowerGraph_mem_closure (hfin y' hy') (lowerGraph_ne_top_of_mem_snd_closure hy')
  have hcomb_eq : a • WithLp.toLp 2 ((lowerGraph Ω x').toReal, x') +
      b • WithLp.toLp 2 ((lowerGraph Ω y').toReal, y') =
      WithLp.toLp 2 (a * (lowerGraph Ω x').toReal + b * (lowerGraph Ω y').toReal,
        a • x' + b • y') :=
    WithLp.ofLp_injective 2 rfl
  have hcomb : WithLp.toLp 2 (a * (lowerGraph Ω x').toReal + b * (lowerGraph Ω y').toReal,
      a • x' + b • y') ∈ closure Ω := by
    rw [← hcomb_eq]
    exact hconv.closure hpx hpy ha hb hab
  have hle : lowerGraph Ω (a • x' + b • y') ≤
      ((a * (lowerGraph Ω x').toReal + b * (lowerGraph Ω y').toReal : ℝ) : EReal) :=
    lowerGraph_le_of_mem_closure hcomb
  simpa only [EReal.toReal_coe, smul_eq_mul] using
    EReal.toReal_le_toReal hle (hfin _ (hK hx' hy' ha hb hab)) (EReal.coe_ne_top _)

/-- If `Ω` is convex and `upperGraph Ω` never takes the value `⊤` on `K := WithLp.snd '' closure Ω`,
then `fun x' ↦ (upperGraph Ω x').toReal` is concave on `K`. -/
theorem concaveOn_toReal_upperGraph (hconv : Convex ℝ Ω)
    (hfin : ∀ x' ∈ WithLp.snd '' closure Ω, upperGraph Ω x' ≠ ⊤) :
    ConcaveOn ℝ (WithLp.snd '' closure Ω) (fun x' ↦ (upperGraph Ω x').toReal) := by
  have hK : Convex ℝ (WithLp.snd '' closure Ω) := convex_snd_image_closure hconv
  refine ⟨hK, fun x' hx' y' hy' a b ha hb hab ↦ ?_⟩
  have hpx : WithLp.toLp 2 ((upperGraph Ω x').toReal, x') ∈ closure Ω :=
    toLp_toReal_upperGraph_mem_closure (upperGraph_ne_bot_of_mem_snd_closure hx') (hfin x' hx')
  have hpy : WithLp.toLp 2 ((upperGraph Ω y').toReal, y') ∈ closure Ω :=
    toLp_toReal_upperGraph_mem_closure (upperGraph_ne_bot_of_mem_snd_closure hy') (hfin y' hy')
  have hcomb_eq : a • WithLp.toLp 2 ((upperGraph Ω x').toReal, x') +
      b • WithLp.toLp 2 ((upperGraph Ω y').toReal, y') =
      WithLp.toLp 2 (a * (upperGraph Ω x').toReal + b * (upperGraph Ω y').toReal,
        a • x' + b • y') :=
    WithLp.ofLp_injective 2 rfl
  have hcomb : WithLp.toLp 2 (a * (upperGraph Ω x').toReal + b * (upperGraph Ω y').toReal,
      a • x' + b • y') ∈ closure Ω := by
    rw [← hcomb_eq]
    exact hconv.closure hpx hpy ha hb hab
  have hle : ((a * (upperGraph Ω x').toReal + b * (upperGraph Ω y').toReal : ℝ) : EReal) ≤
      upperGraph Ω (a • x' + b • y') :=
    le_upperGraph_of_mem_closure hcomb
  simpa only [EReal.toReal_coe, smul_eq_mul] using
    EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) (hfin _ (hK hx' hy' ha hb hab))

end ConvexProjection

/-! ### Supporting-hyperplane finiteness and frontier membership -/

section SupportingHyperplane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω : Set (WithLp 2 (ℝ × E))} {x₀ ν : WithLp 2 (ℝ × E)}

private lemma inner_sub_le_zero_of_mem_closure
    (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) {y : WithLp 2 (ℝ × E)} (hy : y ∈ closure Ω) :
    ⟪y - x₀, ν⟫_ℝ ≤ 0 := by
  have hcont : Continuous (fun z : WithLp 2 (ℝ × E) ↦ ⟪z - x₀, ν⟫_ℝ) :=
    (continuous_id.sub continuous_const).inner continuous_const
  exact closure_minimal (fun z hz ↦ hsupp z hz) (isClosed_Iic.preimage hcont) hy

/-- A supporting hyperplane with strictly negative first normal component `ν.fst < 0` yields an
explicit affine lower bound for `lowerGraph Ω`. -/
theorem lowerGraph_ge_of_inner_le (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : ν.fst < 0) (x' : E) :
    ((x₀.fst - ⟪x' - x₀.snd, ν.snd⟫_ℝ / ν.fst : ℝ) : EReal) ≤ lowerGraph Ω x' := by
  rw [le_lowerGraph_iff]
  intro t ht
  rw [EReal.coe_le_coe_iff]
  have hinner := inner_sub_le_zero_of_mem_closure hsupp ht
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    RCLike.inner_apply, conj_trivial] at hinner
  have hinner' : ν.fst * (t - x₀.fst) + ⟪x' - x₀.snd, ν.snd⟫_ℝ ≤ 0 := hinner
  have hdiv : -⟪x' - x₀.snd, ν.snd⟫_ℝ / ν.fst ≤ t - x₀.fst :=
    (div_le_iff_of_neg hν).2 (by linarith)
  rw [neg_div] at hdiv
  linarith

/-- A supporting hyperplane with strictly negative first normal component `ν.fst < 0` ensures that
`lowerGraph Ω` never takes the value `⊥`. -/
theorem lowerGraph_ne_bot_of_inner_le (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : ν.fst < 0)
    (x' : E) : lowerGraph Ω x' ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (lowerGraph_ge_of_inner_le hsupp hν x')

/-- Real-valued affine lower bound on `(lowerGraph Ω x').toReal` over `WithLp.snd '' closure Ω`
from a supporting hyperplane with `ν.fst < 0`. -/
theorem toReal_lowerGraph_ge_of_inner_le (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : ν.fst < 0)
    {x' : E} (hx' : x' ∈ WithLp.snd '' closure Ω) :
    x₀.fst - ⟪x' - x₀.snd, ν.snd⟫_ℝ / ν.fst ≤ (lowerGraph Ω x').toReal := by
  simpa only [EReal.toReal_coe] using
    EReal.toReal_le_toReal (lowerGraph_ge_of_inner_le hsupp hν x') (EReal.coe_ne_bot _)
      (lowerGraph_ne_top_of_mem_snd_closure hx')

/-- If `x₀ ∈ closure Ω` admits a supporting hyperplane with `ν.fst < 0`, then `lowerGraph Ω`
attains the value `x₀.fst` at `x₀.snd`. -/
theorem lowerGraph_eq_of_mem_closure_of_inner_le (hx₀ : x₀ ∈ closure Ω)
    (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : ν.fst < 0) :
    lowerGraph Ω x₀.snd = (x₀.fst : EReal) := by
  refine le_antisymm ?_ ?_
  · exact lowerGraph_le_of_mem_closure (by rwa [toLp_fst_snd_eq])
  · simpa using lowerGraph_ge_of_inner_le hsupp hν x₀.snd

/-- Under a supporting hyperplane with `ν.fst < 0`, every point of `WithLp.snd '' closure Ω`
lifts via `lowerGraph Ω` into `frontier Ω` whenever `Ω` is open. -/
theorem toLp_toReal_lowerGraph_mem_frontier_of_inner_le (hopen : IsOpen Ω)
    (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : ν.fst < 0) {x' : E}
    (hx' : x' ∈ WithLp.snd '' closure Ω) :
    WithLp.toLp 2 ((lowerGraph Ω x').toReal, x') ∈ frontier Ω :=
  toLp_toReal_lowerGraph_mem_frontier hopen (lowerGraph_ne_bot_of_inner_le hsupp hν x')
    (lowerGraph_ne_top_of_mem_snd_closure hx')

/-- A supporting hyperplane with strictly positive first normal component `0 < ν.fst` yields an
explicit affine upper bound for `upperGraph Ω`. -/
theorem upperGraph_le_of_inner_le (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : 0 < ν.fst) (x' : E) :
    upperGraph Ω x' ≤ ((x₀.fst - ⟪x' - x₀.snd, ν.snd⟫_ℝ / ν.fst : ℝ) : EReal) := by
  rw [upperGraph_le_iff]
  intro t ht
  rw [EReal.coe_le_coe_iff]
  have hinner := inner_sub_le_zero_of_mem_closure hsupp ht
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    RCLike.inner_apply, conj_trivial] at hinner
  have hinner' : ν.fst * (t - x₀.fst) + ⟪x' - x₀.snd, ν.snd⟫_ℝ ≤ 0 := hinner
  have hdiv : t - x₀.fst ≤ -⟪x' - x₀.snd, ν.snd⟫_ℝ / ν.fst :=
    (le_div_iff₀ hν).2 (by linarith)
  rw [neg_div] at hdiv
  linarith

/-- A supporting hyperplane with strictly positive first normal component `0 < ν.fst` ensures that
`upperGraph Ω` never takes the value `⊤`. -/
theorem upperGraph_ne_top_of_inner_le (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : 0 < ν.fst)
    (x' : E) : upperGraph Ω x' ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (upperGraph_le_of_inner_le hsupp hν x')

/-- Real-valued affine upper bound on `(upperGraph Ω x').toReal` over `WithLp.snd '' closure Ω`
from a supporting hyperplane with `0 < ν.fst`. -/
theorem toReal_upperGraph_le_of_inner_le (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : 0 < ν.fst)
    {x' : E} (hx' : x' ∈ WithLp.snd '' closure Ω) :
    (upperGraph Ω x').toReal ≤ x₀.fst - ⟪x' - x₀.snd, ν.snd⟫_ℝ / ν.fst := by
  simpa only [EReal.toReal_coe] using
    EReal.toReal_le_toReal (upperGraph_le_of_inner_le hsupp hν x')
      (upperGraph_ne_bot_of_mem_snd_closure hx') (EReal.coe_ne_top _)

/-- If `x₀ ∈ closure Ω` admits a supporting hyperplane with `0 < ν.fst`, then `upperGraph Ω`
attains the value `x₀.fst` at `x₀.snd`. -/
theorem upperGraph_eq_of_mem_closure_of_inner_le (hx₀ : x₀ ∈ closure Ω)
    (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : 0 < ν.fst) :
    upperGraph Ω x₀.snd = (x₀.fst : EReal) := by
  refine le_antisymm ?_ ?_
  · simpa using upperGraph_le_of_inner_le hsupp hν x₀.snd
  · exact le_upperGraph_of_mem_closure (by rwa [toLp_fst_snd_eq])

/-- Under a supporting hyperplane with `0 < ν.fst`, every point of `WithLp.snd '' closure Ω`
lifts via `upperGraph Ω` into `frontier Ω` whenever `Ω` is open. -/
theorem toLp_toReal_upperGraph_mem_frontier_of_inner_le (hopen : IsOpen Ω)
    (hsupp : ∀ y ∈ Ω, ⟪y - x₀, ν⟫_ℝ ≤ 0) (hν : 0 < ν.fst) {x' : E}
    (hx' : x' ∈ WithLp.snd '' closure Ω) :
    WithLp.toLp 2 ((upperGraph Ω x').toReal, x') ∈ frontier Ω :=
  toLp_toReal_upperGraph_mem_frontier hopen (upperGraph_ne_bot_of_mem_snd_closure hx')
    (upperGraph_ne_top_of_inner_le hsupp hν x')

end SupportingHyperplane

/-! ### Coordinate-axis splitting on Euclidean space -/

section CoordSplit

/-- Isometric splitting of `EuclideanSpace ℝ (Fin (n + 1))` along coordinate `i : Fin (n + 1)`,
mapping `x` to `(x i, i.removeNth x)` in `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))` and inverting
via `Fin.insertNth`. -/
noncomputable def coordSplitEquiv (n : ℕ) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) where
  toFun x := WithLp.toLp 2 (x i, WithLp.toLp 2 (i.removeNth x.ofLp))
  invFun p := WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) p.fst p.snd.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective
    ext
    · rfl
    · simp [Fin.removeNth]
  map_smul' c x := by
    apply WithLp.ofLp_injective
    ext
    · rfl
    · simp [Fin.removeNth]
  left_inv x := by
    apply WithLp.ofLp_injective
    exact Fin.insertNth_self_removeNth (α := fun _ ↦ ℝ) i x.ofLp
  right_inv p := by
    apply WithLp.ofLp_injective
    ext
    · exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i p.fst p.snd.ofLp
    · simp [Fin.removeNth_insertNth]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs, Fin.removeNth] using
      (Fin.sum_univ_succAbove (fun k : Fin (n + 1) ↦ (x k) ^ 2) i).symm

theorem coordSplitEquiv_def (n : ℕ) (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    coordSplitEquiv n i x = WithLp.toLp 2 (x i, WithLp.toLp 2 (i.removeNth x.ofLp)) := by
  rfl

@[simp, grind =]
theorem coordSplitEquiv_apply_fst (n : ℕ) (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (coordSplitEquiv n i x).fst = x i := by
  rfl

@[simp, grind =]
theorem coordSplitEquiv_apply_snd (n : ℕ) (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (coordSplitEquiv n i x).snd = WithLp.toLp 2 (i.removeNth x.ofLp) := by
  rfl

theorem coordSplitEquiv_apply_snd_apply (n : ℕ) (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    (coordSplitEquiv n i x).snd j = x (i.succAbove j) := by
  rfl

theorem coordSplitEquiv_symm_apply (n : ℕ) (i : Fin (n + 1))
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (coordSplitEquiv n i).symm p =
      WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) p.fst p.snd.ofLp) := by
  rfl

@[simp, grind =]
theorem coordSplitEquiv_symm_toLp (n : ℕ) (i : Fin (n + 1)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (coordSplitEquiv n i).symm (WithLp.toLp 2 (t, y)) =
      WithLp.toLp 2 (i.insertNth (α := fun _ ↦ ℝ) t y.ofLp) := by
  rfl

@[simp, grind =]
theorem coordSplitEquiv_symm_apply_same (n : ℕ) (i : Fin (n + 1))
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    (coordSplitEquiv n i).symm p i = p.fst := by
  rw [coordSplitEquiv_symm_apply]
  exact Fin.insertNth_apply_same (α := fun _ ↦ ℝ) i p.fst p.snd.ofLp

@[simp, grind =]
theorem coordSplitEquiv_symm_apply_succAbove (n : ℕ) (i : Fin (n + 1))
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    (coordSplitEquiv n i).symm p (i.succAbove j) = p.snd j := by
  rw [coordSplitEquiv_symm_apply]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) i p.fst p.snd.ofLp j

end CoordSplit

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive two-sided finite witness: the image of the open unit ball in
`EuclideanSpace ℝ (Fin 2)` under `coordSplitEquiv 1 0` has `lowerGraph = -1` and
`upperGraph = 1` over `0`. -/
theorem unitBall_lowerGraph_zero :
    let B : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
      coordSplitEquiv 1 0 '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    IsOpen B ∧ Convex ℝ B ∧ lowerGraph B 0 = ((-1 : ℝ) : EReal) ∧
      upperGraph B 0 = ((1 : ℝ) : EReal) := by
  set B : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) :=
    coordSplitEquiv 1 0 '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hBeq : B = Metric.ball (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) 1 := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      simpa using hx
    · intro hp
      refine ⟨(coordSplitEquiv 1 0).symm p, ?_, (coordSplitEquiv 1 0).apply_symm_apply p⟩
      rw [Metric.mem_ball, dist_zero_right] at hp ⊢
      simpa using hp
  have hcl : closure B = Metric.closedBall (0 : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) 1 := by
    rw [hBeq, closure_ball _ one_ne_zero]
  have hfiber : ∀ t : ℝ, WithLp.toLp 2 (t, (0 : EuclideanSpace ℝ (Fin 1))) ∈ closure B ↔
      -1 ≤ t ∧ t ≤ 1 := by
    intro t
    rw [hcl, Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs, one_pow]
    exact ⟨fun h ↦ abs_le_of_sq_le_sq' (by nlinarith) zero_le_one,
      fun h ↦ by nlinarith [h.1, h.2]⟩
  refine ⟨hBeq ▸ Metric.isOpen_ball, hBeq ▸ convex_ball _ _, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · exact lowerGraph_le_of_mem_closure ((hfiber (-1)).2 ⟨le_rfl, by norm_num⟩)
    · exact le_lowerGraph_iff.2 fun t ht ↦ EReal.coe_le_coe_iff.2 ((hfiber t).1 ht).1
  · refine le_antisymm ?_ ?_
    · exact upperGraph_le_iff.2 fun t ht ↦ EReal.coe_le_coe_iff.2 ((hfiber t).1 ht).2
    · exact le_upperGraph_of_mem_closure ((hfiber 1).2 ⟨by norm_num, le_rfl⟩)

/-- One-sided infinite witness: the open lower half-space `{p | p.fst < 0}` in
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))` is open and convex, with `lowerGraph = ⊥` and
`upperGraph = 0` everywhere. -/
theorem lowerHalfSpace_lowerGraph_and_upperGraph :
    let H : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) := {p | p.fst < 0}
    IsOpen H ∧ Convex ℝ H ∧ (∀ x', lowerGraph H x' = ⊥) ∧
      (∀ x', upperGraph H x' = ((0 : ℝ) : EReal)) := by
  set H : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1))) := {p | p.fst < 0}
  have hopen : IsOpen H := isOpen_lt (WithLp.continuous_fst 2 ℝ _) continuous_const
  have hconv : Convex ℝ H := by
    intro p hp q hq a b ha hb hab
    change a * p.fst + b * q.fst < 0
    have hp' : p.fst < 0 := hp
    have hq' : q.fst < 0 := hq
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      subst hb'
      linarith
    · nlinarith
  have hcl : closure H = {p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 1)) | p.fst ≤ 0} := by
    refine Subset.antisymm
      (closure_minimal (fun p (hp : p.fst < 0) ↦ le_of_lt hp)
        (isClosed_le (WithLp.continuous_fst 2 ℝ _) continuous_const)) ?_
    intro p hp
    have hseq : Tendsto (fun n : ℕ ↦ WithLp.toLp 2 (p.fst - 1 / ((n : ℝ) + 1), p.snd))
        atTop (𝓝 p) := by
      have h1 : Tendsto (fun n : ℕ ↦ p.fst - 1 / ((n : ℝ) + 1)) atTop (𝓝 p.fst) := by
        simpa using (tendsto_const_nhds (x := p.fst)).sub (tendsto_const_div_nat_add_one 1)
      have h2 : Tendsto (fun n : ℕ ↦ WithLp.toLp 2 (p.fst - 1 / ((n : ℝ) + 1), p.snd))
          atTop (𝓝 (WithLp.toLp 2 (p.fst, p.snd))) :=
        (continuous_toLp_mk_left p.snd).continuousAt.tendsto.comp h1
      rwa [toLp_fst_snd_eq] at h2
    refine mem_closure_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    change p.fst - 1 / ((n : ℝ) + 1) < 0
    linarith [show p.fst ≤ 0 from hp]
  refine ⟨hopen, hconv, fun x' ↦ ?_, fun x' ↦ ?_⟩
  · have hzero_mem : WithLp.toLp 2 ((0 : ℝ), x') ∈ closure H := by
      rw [hcl]
      exact le_rfl (a := (0 : ℝ))
    rw [eq_bot_iff]
    refine le_of_forall_gt fun a ha ↦ ?_
    cases a using EReal.rec with
    | bot => exact (not_lt_of_ge le_rfl ha).elim
    | top => exact (lowerGraph_le_of_mem_closure hzero_mem).trans_lt (EReal.coe_lt_top 0)
    | coe r =>
      have hmem : WithLp.toLp 2 (min (r - 1) 0, x') ∈ closure H := by
        rw [hcl]
        exact min_le_right (r - 1) 0
      have hle := lowerGraph_le_of_mem_closure hmem
      have hlt_r : ((min (r - 1) 0 : ℝ) : EReal) < (r : EReal) :=
        EReal.coe_lt_coe_iff.2 ((min_le_left _ _).trans_lt (by linarith))
      exact hle.trans_lt hlt_r
  · refine le_antisymm ?_ ?_
    · exact upperGraph_le_iff.2 fun t ht ↦ by
        rw [hcl] at ht
        exact EReal.coe_le_coe_iff.2 ht
    · exact le_upperGraph_of_mem_closure (by rw [hcl]; exact le_rfl (a := (0 : ℝ)))

/-- Erratum counterexample witness: for the open unit square `(0, 1) × (0, 1)` in
`WithLp 2 (ℝ × ℝ)`, the boundary point `(1 / 2, 0)` satisfies
`p.snd ∈ WithLp.snd '' closure Q` and `lowerGraph Q p.snd < p.fst < upperGraph Q p.snd`, yet
`p ∉ Q`. This certifies that the open-set characterization requires `WithLp.snd '' Q` rather than
`WithLp.snd '' closure Q`. -/
theorem openSquare_mem_closure_projection_not_mem :
    let Q : Set (WithLp 2 (ℝ × ℝ)) := {p | p.fst ∈ Ioo (0 : ℝ) 1 ∧ p.snd ∈ Ioo (0 : ℝ) 1}
    let p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1 / 2, 0)
    IsOpen Q ∧ Convex ℝ Q ∧ p₀.snd ∈ WithLp.snd '' closure Q ∧
      lowerGraph Q p₀.snd < (p₀.fst : EReal) ∧ (p₀.fst : EReal) < upperGraph Q p₀.snd ∧
      p₀ ∉ Q := by
  set Q : Set (WithLp 2 (ℝ × ℝ)) := {p | p.fst ∈ Ioo (0 : ℝ) 1 ∧ p.snd ∈ Ioo (0 : ℝ) 1}
  set p₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1 / 2, 0)
  have hQeq : Q = (WithLp.homeomorphProd 2 ℝ ℝ) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := rfl
  have hopen : IsOpen Q := (isOpen_Ioo.prod isOpen_Ioo).preimage
    (WithLp.homeomorphProd 2 ℝ ℝ).continuous
  have hconv : Convex ℝ Q := by
    intro p hp q hq a b ha hb hab
    exact ⟨convex_Ioo (0 : ℝ) 1 hp.1 hq.1 ha hb hab, convex_Ioo (0 : ℝ) 1 hp.2 hq.2 ha hb hab⟩
  have hcl :
      closure Q = {p : WithLp 2 (ℝ × ℝ) | p.fst ∈ Icc (0 : ℝ) 1 ∧ p.snd ∈ Icc (0 : ℝ) 1} := by
    rw [hQeq, ← (WithLp.homeomorphProd 2 ℝ ℝ).preimage_closure, closure_prod_eq,
      closure_Ioo zero_ne_one]
    rfl
  have h00 : WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)) ∈ closure Q := by
    rw [hcl]
    exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h10 : WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) ∈ closure Q := by
    rw [hcl]
    exact ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  refine ⟨hopen, hconv, ⟨WithLp.toLp 2 (0, 0), h00, rfl⟩, ?_, ?_, ?_⟩
  · exact (lowerGraph_le_of_mem_closure h00).trans_lt
      (EReal.coe_lt_coe_iff.2 (show (0 : ℝ) < 1 / 2 by norm_num))
  · exact (EReal.coe_lt_coe_iff.2 (show (1 / 2 : ℝ) < 1 by norm_num)).trans_le
      (le_upperGraph_of_mem_closure h10)
  · intro hp₀
    exact lt_irrefl (0 : ℝ) hp₀.2.1

end Witnesses

end ConvexBoundary

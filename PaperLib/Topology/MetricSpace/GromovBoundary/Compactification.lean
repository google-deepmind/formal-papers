module

public import PaperLib.Topology.MetricSpace.GromovHyperbolic

/-!
# Sequential Gromov Boundary and Compactification

This module develops the sequential Gromov boundary $\partial_\infty X$ and sequential Gromov
compactification $\overline{X} = X \sqcup \partial_\infty X$ of a Gromov hyperbolic pseudometric
space $(X, d)$ with basepoint $o \in X$, reusing `Metric.IsGromovHyperbolicWith` and
`Metric.IsGromovHyperbolic` from `PaperLib.Topology.MetricSpace.GromovHyperbolic`.

## Main declarations

- `Metric.IsBasepointHyperbolic`, `Metric.IsBasepointHyperbolic.isGromovHyperbolicWith`,
  `Metric.IsGromovHyperbolicWith.isBasepointHyperbolic`: single-basepoint $\delta$-hyperbolicity
  and its upgrade to global $(2\delta)$-hyperbolicity.
- `Metric.properSpace_of_finite_closedBall`: properness from finiteness of all closed balls.
- `Metric.IsGromovSeq`, `Metric.GromovSeqEquiv`, `Metric.isGromovSeq_iff_tendsto`,
  `Metric.gromovSeqEquiv_iff_tendsto`, `Metric.equivalence_gromovSeqEquiv`,
  `Metric.gromovSeqSetoid`: Gromov-convergent sequences and their equivalence relation.
- `Metric.GromovBoundary`, `Metric.GromovBoundary.mk`, `Metric.seqPairLiminf`,
  `Metric.boundaryGromovProduct`: sequential boundary independent of $\delta$, representative
  sandwich bounds, and $2\delta$-defect inequality `Metric.min_boundaryGromovProduct_le`.
- `Metric.GromovCompactification`, `Metric.GromovCompactification.inl`,
  `Metric.GromovCompactification.inr`, `Metric.extGromovProduct`, `Metric.gromovNbhd`:
  compactification $\overline{X} = X \sqcup \partial_\infty X$, extended Gromov product, and
  natural topology (with induced subspace topology on `GromovBoundary o`).
- `Metric.isOpenEmbedding_inl`, `Metric.isClosedEmbedding_inr`, `Metric.denseRange_inl`:
  embeddings, density, and `T2Space` instances for both spaces.
- `Metric.tendsto_inr_iff`, `Metric.tendsto_gromovBoundary_iff`, `Metric.tendsto_inl_mk`,
  `Metric.tendsto_inl_inr_iff`: convergence characterizations via the extended Gromov product.
- `Metric.IsRoughlyGeodesicFromWith`, `Metric.IsRoughlyGeodesicFrom`,
  `Metric.seqCompactSpace_gromovCompactification`, `Metric.seqCompactSpace_gromovBoundary`:
  sequential compactness of $\overline{X}$ and $\partial_\infty X$ under properness and rough
  radial geodesics from $o$.
- `Metric.nontrivial_gromovBoundary_real`, `Metric.isEmpty_gromovBoundary_of_boundedSpace`,
  `Metric.isEmpty_gromovBoundary_bool`, `Metric.exists_metricSpace_bool_isEmpty_gromovBoundary`,
  `Metric.exists_properSpace_isGromovHyperbolicWith_zero_not_seqCompactSpace`: nontrivial witnesses
  and sharpness counterexample refuting sequential compactness without rough star-geodesicity.

## Source correspondence

- `Metric.IsBasepointHyperbolic`,
  `Metric.properSpace_of_finite_closedBall`, `Metric.IsGromovSeq`, `Metric.GromovSeqEquiv`,
  `Metric.GromovBoundary`, `Metric.seqPairLiminf`, `Metric.boundaryGromovProduct`,
  `Metric.GromovCompactification`, `Metric.extGromovProduct`, `Metric.gromovNbhd`,
  `Metric.isOpenEmbedding_inl`, `Metric.isClosedEmbedding_inr`, `Metric.denseRange_inl`,
  `Metric.tendsto_inr_iff`, `Metric.tendsto_gromovBoundary_iff`, `Metric.tendsto_inl_mk`,
  `Metric.tendsto_inl_inr_iff`
- `Metric.IsGromovSeq`, `Metric.GromovSeqEquiv`,
  `Metric.equivalence_gromovSeqEquiv`, `Metric.gromovSeqSetoid`, `Metric.GromovBoundary`,
  `Metric.GromovBoundary.mk`, `Metric.boundaryGromovProduct`, `Metric.boundaryGromovProduct_self`,
  `Metric.boundaryGromovProduct_eq_top_iff`, `Metric.boundaryGromovProduct_comm`,
  `Metric.seqPairLiminf_le_boundaryGromovProduct`,
  `Metric.boundaryGromovProduct_le_seqPairLiminf_add`, `Metric.min_boundaryGromovProduct_le`
- `Metric.IsRoughlyGeodesicFromWith`,
  `Metric.IsRoughlyGeodesicFrom`, `Metric.seqCompactSpace_gromovCompactification`,
  `Metric.seqCompactSpace_gromovBoundary`,
  `Metric.exists_properSpace_isGromovHyperbolicWith_zero_not_seqCompactSpace`
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace Metric

/-! ### Basepoint hyperbolicity and properness -/

section BasepointAndProperness

variable {X : Type*} [PseudoMetricSpace X]

/-- Single-basepoint $\delta$-hyperbolicity at $o \in X$. -/
def IsBasepointHyperbolic (o : X) (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x y z : X,
    min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z

/-- Equational unfolding of `Metric.IsBasepointHyperbolic`. -/
theorem isBasepointHyperbolic_def (o : X) (δ : ℝ) :
    IsBasepointHyperbolic o δ = (0 ≤ δ ∧ ∀ x y z : X,
      min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z) := rfl

@[simp, grind =]
theorem isBasepointHyperbolic_iff {o : X} {δ : ℝ} :
    IsBasepointHyperbolic o δ ↔ 0 ≤ δ ∧ ∀ x y z : X,
      min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z := Iff.rfl

theorem IsBasepointHyperbolic.nonneg {o : X} {δ : ℝ} (h : IsBasepointHyperbolic o δ) :
    0 ≤ δ := h.1

theorem IsBasepointHyperbolic.le_gromovProduct {o : X} {δ : ℝ} (h : IsBasepointHyperbolic o δ)
    (x y z : X) : min (gromovProduct o x y) (gromovProduct o y z) - δ ≤ gromovProduct o x z :=
  h.2 x y z

/-- Single-basepoint $\delta$-hyperbolicity upgrades to global $(2\delta)$-hyperbolicity. -/
theorem IsBasepointHyperbolic.isGromovHyperbolicWith {o : X} {δ : ℝ}
    (h : IsBasepointHyperbolic o δ) : IsGromovHyperbolicWith (2 * δ) X :=
  IsGromovHyperbolicWith.of_basepoint h.1 o h.2

/-- Single-basepoint hyperbolicity implies qualitative Gromov hyperbolicity. -/
theorem IsBasepointHyperbolic.isGromovHyperbolic {o : X} {δ : ℝ}
    (h : IsBasepointHyperbolic o δ) : IsGromovHyperbolic X :=
  h.isGromovHyperbolicWith.isGromovHyperbolic

/-- Global $\delta$-hyperbolicity restricts to $\delta$-hyperbolicity at any basepoint $o \in X$. -/
theorem IsGromovHyperbolicWith.isBasepointHyperbolic {δ : ℝ}
    (h : IsGromovHyperbolicWith δ X) (o : X) : IsBasepointHyperbolic o δ :=
  ⟨h.nonneg, fun x y z ↦ h.le_gromovProduct o x y z⟩

/-- A pseudometric space in which every closed ball is finite is a proper space. -/
theorem properSpace_of_finite_closedBall
    (h : ∀ (x : X) (r : ℝ), (closedBall x r).Finite) : ProperSpace X where
  isCompact_closedBall x r := (h x r).isCompact

/-- The Gromov product $(x \mid z)_o$ is $1$-Lipschitz in $x$ uniformly in $o$ and $z$. -/
theorem gromovProduct_sub_le_dist (o x y z : X) :
    gromovProduct o x z - gromovProduct o y z ≤ dist x y := by
  have h1 : dist o x ≤ dist o y + dist x y := by simpa [dist_comm x y] using dist_triangle o y x
  have h2 : dist y z ≤ dist x y + dist x z := by simpa [dist_comm y x] using dist_triangle y x z
  linarith [gromovProduct_eq o x z, gromovProduct_eq o y z]

end BasepointAndProperness

/-! ### Gromov-convergent sequences and equivalence -/

section GromovSequences

variable {X : Type*} [PseudoMetricSpace X]

/-- A sequence $u : \mathbb{N} \to X$ is *Gromov-convergent* with respect to $o \in X$ if
$(u_m \mid u_n)_o \to +\infty$ as $m, n \to \infty$. -/
def IsGromovSeq (o : X) (u : ℕ → X) : Prop :=
  ∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, M ≤ gromovProduct o (u m) (u n)

theorem isGromovSeq_def (o : X) (u : ℕ → X) :
    IsGromovSeq o u =
      (∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, M ≤ gromovProduct o (u m) (u n)) := rfl

@[simp, grind =] theorem isGromovSeq_iff {o : X} {u : ℕ → X} :
    IsGromovSeq o u ↔
      ∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, M ≤ gromovProduct o (u m) (u n) := Iff.rfl

/-- Two sequences $u, v : \mathbb{N} \to X$ are *Gromov-equivalent* with respect to $o \in X$ if
$(u_m \mid v_n)_o \to +\infty$ as $m, n \to \infty$. -/
def GromovSeqEquiv (o : X) (u v : ℕ → X) : Prop :=
  ∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, M ≤ gromovProduct o (u m) (v n)

theorem gromovSeqEquiv_def (o : X) (u v : ℕ → X) :
    GromovSeqEquiv o u v =
      (∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, M ≤ gromovProduct o (u m) (v n)) := rfl

@[simp, grind =] theorem gromovSeqEquiv_iff {o : X} {u v : ℕ → X} :
    GromovSeqEquiv o u v ↔
      ∀ M : ℝ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, M ≤ gromovProduct o (u m) (v n) := Iff.rfl

/-- Filter characterization of `Metric.GromovSeqEquiv`. -/
theorem gromovSeqEquiv_iff_tendsto {o : X} {u v : ℕ → X} :
    GromovSeqEquiv o u v ↔
      Tendsto (fun p : ℕ × ℕ ↦ gromovProduct o (u p.1) (v p.2)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact ⟨fun h M ↦ let ⟨N, hN⟩ := h M; ⟨(N, N), fun p hp ↦ hN p.1 hp.1 p.2 hp.2⟩,
    fun h M ↦ let ⟨⟨N₁, N₂⟩, hN⟩ := h M; ⟨max N₁ N₂, fun m hm n hn ↦
      hN (m, n) ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩⟩⟩

/-- Filter characterization of `Metric.IsGromovSeq`. -/
theorem isGromovSeq_iff_tendsto {o : X} {u : ℕ → X} :
    IsGromovSeq o u ↔
      Tendsto (fun p : ℕ × ℕ ↦ gromovProduct o (u p.1) (u p.2)) atTop atTop :=
  gromovSeqEquiv_iff_tendsto

/-- Every Gromov-convergent sequence escapes to infinity from the basepoint $o$. -/
theorem IsGromovSeq.tendsto_dist_atTop {o : X} {u : ℕ → X} (hu : IsGromovSeq o u) :
    Tendsto (fun n ↦ dist o (u n)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ let ⟨N, hN⟩ := hu M
    ⟨N, fun n hn ↦ by simpa only [gromovProduct_self] using hN n hn n hn⟩

/-- Every extraction along `Tendsto φ atTop atTop` preserves `Metric.IsGromovSeq`. -/
theorem IsGromovSeq.comp_tendsto {o : X} {u : ℕ → X} (hu : IsGromovSeq o u)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : IsGromovSeq o (u ∘ φ) := fun M ↦
  let ⟨N, hN⟩ := hu M; let ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hφ) N
  ⟨K, fun m hm n hn ↦ hN (φ m) (hK m hm) (φ n) (hK n hn)⟩

theorem GromovSeqEquiv.symm {o : X} {u v : ℕ → X} (h : GromovSeqEquiv o u v) :
    GromovSeqEquiv o v u := fun M ↦
  let ⟨N, hN⟩ := h M; ⟨N, fun m hm n hn ↦ by rw [gromovProduct_comm]; exact hN n hn m hm⟩

/-- In a Gromov hyperbolic space, `Metric.GromovSeqEquiv` is transitive. -/
theorem GromovSeqEquiv.trans [IsGromovHyperbolic X] {o : X} {u v w : ℕ → X}
    (huv : GromovSeqEquiv o u v) (hvw : GromovSeqEquiv o v w) : GromovSeqEquiv o u w := fun M ↦ by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨N₁, hN₁⟩ := huv (M + δ); obtain ⟨N₂, hN₂⟩ := hvw (M + δ)
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have h1 := hN₁ m ((le_max_left _ _).trans hm) (max N₁ N₂) (le_max_left _ _)
  have h2 := hN₂ (max N₁ N₂) (le_max_right _ _) n ((le_max_right _ _).trans hn)
  linarith [hδ.le_gromovProduct o (u m) (v (max N₁ N₂)) (w n), le_min h1 h2]

theorem GromovSeqEquiv.isGromovSeq_left [IsGromovHyperbolic X] {o : X} {u v : ℕ → X}
    (h : GromovSeqEquiv o u v) : IsGromovSeq o u := h.trans h.symm

theorem GromovSeqEquiv.isGromovSeq_right [IsGromovHyperbolic X] {o : X} {u v : ℕ → X}
    (h : GromovSeqEquiv o u v) : IsGromovSeq o v := h.symm.isGromovSeq_left

/-- Equivalence relation witness for `Metric.GromovSeqEquiv` on Gromov-convergent sequences. -/
theorem equivalence_gromovSeqEquiv (o : X) [IsGromovHyperbolic X] :
    Equivalence (fun a b : {u : ℕ → X // IsGromovSeq o u} ↦ GromovSeqEquiv o a.val b.val) :=
  ⟨fun a ↦ a.property, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The `Setoid` of Gromov-convergent sequences modulo `Metric.GromovSeqEquiv`. -/
def gromovSeqSetoid (o : X) [IsGromovHyperbolic X] : Setoid {u : ℕ → X // IsGromovSeq o u} :=
  ⟨fun a b ↦ GromovSeqEquiv o a.val b.val, equivalence_gromovSeqEquiv o⟩

end GromovSequences

/-! ### Sequential Gromov boundary and boundary Gromov product -/

section Boundary

variable {X : Type*} [PseudoMetricSpace X]

/-- Sequential Gromov boundary $\partial_\infty X$ with basepoint $o \in X$, independent of any
hyperbolicity constant $\delta$. -/
def GromovBoundary (o : X) [IsGromovHyperbolic X] : Type _ := Quotient (gromovSeqSetoid o)

namespace GromovBoundary

/-- Canonical quotient map sending a Gromov-convergent sequence to its boundary point. -/
def mk [IsGromovHyperbolic X] {o : X} (u : ℕ → X) (hu : IsGromovSeq o u) : GromovBoundary o :=
  Quotient.mk (gromovSeqSetoid o) ⟨u, hu⟩

@[simp] theorem mk_eq_mk_iff [IsGromovHyperbolic X] {o : X} {u v : ℕ → X}
    (hu : IsGromovSeq o u) (hv : IsGromovSeq o v) : mk u hu = mk v hv ↔ GromovSeqEquiv o u v :=
  Quotient.eq (r := gromovSeqSetoid o)

/-- Every boundary point admits a representing Gromov-convergent sequence. -/
theorem exists_rep [IsGromovHyperbolic X] {o : X} (ξ : GromovBoundary o) :
    ∃ (u : ℕ → X) (hu : IsGromovSeq o u), mk u hu = ξ :=
  let ⟨⟨u, hu⟩, h⟩ := Quotient.exists_rep ξ; ⟨u, hu, h⟩

/-- Induction principle on `Metric.GromovBoundary`. -/
@[elab_as_elim]
theorem ind [IsGromovHyperbolic X] {o : X} {p : GromovBoundary o → Prop}
    (h : ∀ (u : ℕ → X) (hu : IsGromovSeq o u), p (mk u hu)) (ξ : GromovBoundary o) : p ξ :=
  let ⟨u, hu, heq⟩ := ξ.exists_rep; heq ▸ h u hu

end GromovBoundary

/-- Double-index lower limit of `ENNReal.ofReal (gromovProduct o (u m) (v n))`. -/
noncomputable def seqPairLiminf (o : X) (u v : ℕ → X) : ℝ≥0∞ :=
  ⨆ N : ℕ, ⨅ m ≥ N, ⨅ n ≥ N, ENNReal.ofReal (gromovProduct o (u m) (v n))

theorem seqPairLiminf_def (o : X) (u v : ℕ → X) :
    seqPairLiminf o u v =
      ⨆ N : ℕ, ⨅ m ≥ N, ⨅ n ≥ N, ENNReal.ofReal (gromovProduct o (u m) (v n)) := rfl

private lemma iInf_tail_le {f : ℕ → ℕ → ℝ≥0∞} {N m n : ℕ} (hm : m ≥ N) (hn : n ≥ N) :
    (⨅ m' ≥ N, ⨅ n' ≥ N, f m' n') ≤ f m n :=
  (iInf_le_of_le m (iInf_le _ hm)).trans (iInf_le_of_le n (iInf_le _ hn))

/-- Lower bound criterion for `Metric.seqPairLiminf`. -/
theorem le_seqPairLiminf_of_exists {o : X} {u v : ℕ → X} {r : ℝ≥0∞}
    (h : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, r ≤ ENNReal.ofReal (gromovProduct o (u m) (v n))) :
    r ≤ seqPairLiminf o u v :=
  let ⟨N, hN⟩ := h
  le_iSup_of_le N (le_iInf fun m ↦ le_iInf fun hm ↦ le_iInf fun n ↦ le_iInf fun hn ↦ hN m hm n hn)

/-- Extraction of a uniform tail threshold from a strict lower bound on `Metric.seqPairLiminf`. -/
theorem exists_nat_of_lt_seqPairLiminf {o : X} {u v : ℕ → X} {r : ℝ≥0∞}
    (hr : r < seqPairLiminf o u v) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, r < ENNReal.ofReal (gromovProduct o (u m) (v n)) :=
  let ⟨N, hN⟩ := lt_iSup_iff.mp hr
  ⟨N, fun _ hm _ hn ↦ lt_of_lt_of_le hN (iInf_tail_le hm hn)⟩

theorem seqPairLiminf_comm (o : X) (u v : ℕ → X) : seqPairLiminf o u v = seqPairLiminf o v u := by
  refine le_antisymm ?_ ?_ <;>
  · refine iSup_le fun N ↦ le_iSup_of_le N <|
      le_iInf fun m ↦ le_iInf fun hm ↦ le_iInf fun n ↦ le_iInf fun hn ↦ ?_
    rw [gromovProduct_comm]; exact iInf_tail_le hn hm

@[simp] theorem seqPairLiminf_const_const (o x y : X) :
    seqPairLiminf o (fun _ ↦ x) (fun _ ↦ y) = ENNReal.ofReal (gromovProduct o x y) :=
  le_antisymm (iSup_le fun N ↦ iInf_tail_le (N := N) le_rfl le_rfl)
    (le_seqPairLiminf_of_exists ⟨0, fun _ _ _ _ ↦ le_rfl⟩)

theorem seqPairLiminf_const_le_dist (o x : X) (v : ℕ → X) :
    seqPairLiminf o (fun _ ↦ x) v ≤ ENNReal.ofReal (dist o x) :=
  iSup_le fun N ↦ (iInf_tail_le (N := N) le_rfl le_rfl).trans
    (ENNReal.ofReal_le_ofReal (gromovProduct_le_dist_left o x (v N)))

theorem seqPairLiminf_const_le_add_dist (o x y : X) (v : ℕ → X) :
    seqPairLiminf o (fun _ ↦ x) v ≤
      seqPairLiminf o (fun _ ↦ y) v + ENNReal.ofReal (dist x y) :=
  le_of_forall_lt_imp_le_of_dense fun _ hs ↦ by
    obtain ⟨N, hN⟩ := exists_nat_of_lt_seqPairLiminf hs
    refine tsub_le_iff_right.mp (le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦
      tsub_le_iff_right.mpr ((hN m hm n hn).le.trans ?_)⟩)
    rw [← ENNReal.ofReal_add (gromovProduct_nonneg o y (v n)) dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith [gromovProduct_sub_le_dist o x y (v n)])

@[simp] theorem seqPairLiminf_eq_top_iff {o : X} {u v : ℕ → X} :
    seqPairLiminf o u v = ⊤ ↔ GromovSeqEquiv o u v := by
  refine ⟨fun htop M ↦ ?_, fun heq ↦ eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun s hs ↦ ?_)⟩
  · obtain ⟨N, hN⟩ := exists_nat_of_lt_seqPairLiminf
      (show ENNReal.ofReal M < seqPairLiminf o u v from htop ▸ ENNReal.ofReal_lt_top)
    exact ⟨N, fun m hm n hn ↦ by_contra fun hlt ↦
      (hN m hm n hn).not_ge (ENNReal.ofReal_le_ofReal (le_of_not_ge hlt))⟩
  · obtain ⟨N, hN⟩ := heq s.toReal
    simpa only [ENNReal.ofReal_toReal (ne_top_of_lt hs)] using
      le_seqPairLiminf_of_exists ⟨N, fun m hm n hn ↦ ENNReal.ofReal_le_ofReal (hN m hm n hn)⟩

/-- Defect inequality for `Metric.seqPairLiminf` in a $\delta$-hyperbolic space. -/
theorem min_seqPairLiminf_le {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) (u v w : ℕ → X) :
    min (seqPairLiminf o u v) (seqPairLiminf o v w) ≤ seqPairLiminf o u w + ENNReal.ofReal δ :=
  le_of_forall_lt_imp_le_of_dense fun s hs ↦ by
    have hs₁ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs₂ := lt_of_lt_of_le hs (min_le_right _ _)
    have hs_ne : s ≠ ⊤ := ne_top_of_lt hs₁
    obtain ⟨N₁, hN₁⟩ := exists_nat_of_lt_seqPairLiminf hs₁
    obtain ⟨N₂, hN₂⟩ := exists_nat_of_lt_seqPairLiminf hs₂
    refine tsub_le_iff_right.mp (le_seqPairLiminf_of_exists ⟨max N₁ N₂, fun m hm n hn ↦
      tsub_le_iff_right.mpr ?_⟩)
    have toR : ∀ {r : ℝ}, s < ENNReal.ofReal r → s.toReal ≤ r := fun h ↦ by_contra fun hlt ↦
      h.not_ge (ENNReal.ofReal_toReal hs_ne ▸ ENNReal.ofReal_le_ofReal (le_of_not_ge hlt))
    have h1 := toR (hN₁ m ((le_max_left _ _).trans hm) (max N₁ N₂) (le_max_left _ _))
    have h2 := toR (hN₂ (max N₁ N₂) (le_max_right _ _) n ((le_max_right _ _).trans hn))
    rw [← ENNReal.ofReal_add (gromovProduct_nonneg o (u m) (w n)) hδ.nonneg,
      ← ENNReal.ofReal_toReal hs_ne]
    exact ENNReal.ofReal_le_ofReal
      (by linarith [hδ.le_gromovProduct o (u m) (v (max N₁ N₂)) (w n), le_min h1 h2])

theorem seqPairLiminf_le_of_gromovSeqEquiv_left {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {u u' v : ℕ → X} (hu : GromovSeqEquiv o u u') :
    seqPairLiminf o u v ≤ seqPairLiminf o u' v + ENNReal.ofReal δ := by
  have h := min_seqPairLiminf_le hδ o u' u v
  rwa [seqPairLiminf_eq_top_iff.mpr hu.symm, min_eq_right le_top] at h

theorem seqPairLiminf_le_of_gromovSeqEquiv_right {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {u v v' : ℕ → X} (hv : GromovSeqEquiv o v v') :
    seqPairLiminf o u v ≤ seqPairLiminf o u v' + ENNReal.ofReal δ := by
  rw [seqPairLiminf_comm o u v, seqPairLiminf_comm o u v']
  exact seqPairLiminf_le_of_gromovSeqEquiv_left hδ hv

/-- Defect invariance of `Metric.seqPairLiminf` under `Metric.GromovSeqEquiv` in both slots. -/
theorem seqPairLiminf_le_of_gromovSeqEquiv {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {u u' v v' : ℕ → X} (hu : GromovSeqEquiv o u u') (hv : GromovSeqEquiv o v v') :
    seqPairLiminf o u v ≤ seqPairLiminf o u' v' + ENNReal.ofReal (2 * δ) :=
  (seqPairLiminf_le_of_gromovSeqEquiv_left hδ hu).trans
    ((add_le_add (seqPairLiminf_le_of_gromovSeqEquiv_right hδ hv) le_rfl).trans_eq
      (by rw [add_assoc, ← ENNReal.ofReal_add hδ.nonneg hδ.nonneg, two_mul]))

variable [IsGromovHyperbolic X]

/-- The Gromov product $(\xi \mid \eta)_o \in [0, \infty]$ on $\partial_\infty X$. -/
noncomputable def boundaryGromovProduct (o : X) (ξ η : GromovBoundary o) : ℝ≥0∞ :=
  ⨆ (u : ℕ → X) (hu : IsGromovSeq o u) (_ : GromovBoundary.mk u hu = ξ)
    (v : ℕ → X) (hv : IsGromovSeq o v) (_ : GromovBoundary.mk v hv = η), seqPairLiminf o u v

theorem boundaryGromovProduct_def (o : X) (ξ η : GromovBoundary o) :
    boundaryGromovProduct o ξ η =
      ⨆ (u : ℕ → X) (hu : IsGromovSeq o u) (_ : GromovBoundary.mk u hu = ξ)
        (v : ℕ → X) (hv : IsGromovSeq o v) (_ : GromovBoundary.mk v hv = η),
        seqPairLiminf o u v := rfl

theorem boundaryGromovProduct_comm (o : X) (ξ η : GromovBoundary o) :
    boundaryGromovProduct o ξ η = boundaryGromovProduct o η ξ := by
  refine le_antisymm ?_ ?_ <;>
  · refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hξ ↦
      iSup_le fun v ↦ iSup_le fun hv ↦ iSup_le fun hη ↦ ?_
    rw [seqPairLiminf_comm]
    exact le_iSup_of_le v <| le_iSup_of_le hv <| le_iSup_of_le hη <|
      le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le hξ le_rfl

/-- Lower half of the representative sandwich for `Metric.boundaryGromovProduct`. -/
theorem seqPairLiminf_le_boundaryGromovProduct {o : X} {u v : ℕ → X}
    (hu : IsGromovSeq o u) (hv : IsGromovSeq o v) :
    seqPairLiminf o u v ≤
      boundaryGromovProduct o (GromovBoundary.mk u hu) (GromovBoundary.mk v hv) :=
  le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le rfl <|
    le_iSup_of_le v <| le_iSup_of_le hv <| le_iSup_of_le rfl le_rfl

/-- Upper half of the representative sandwich for `Metric.boundaryGromovProduct`. -/
theorem boundaryGromovProduct_le_seqPairLiminf_add {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} {u v : ℕ → X} (hu : IsGromovSeq o u) (hv : IsGromovSeq o v) :
    boundaryGromovProduct o (GromovBoundary.mk u hu) (GromovBoundary.mk v hv) ≤
      seqPairLiminf o u v + ENNReal.ofReal (2 * δ) :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hξ ↦ iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hη ↦
    seqPairLiminf_le_of_gromovSeqEquiv hδ ((GromovBoundary.mk_eq_mk_iff _ _).mp hξ)
      ((GromovBoundary.mk_eq_mk_iff _ _).mp hη)

@[simp] theorem boundaryGromovProduct_self (o : X) (ξ : GromovBoundary o) :
    boundaryGromovProduct o ξ ξ = ⊤ :=
  let ⟨_, hu, h⟩ := ξ.exists_rep
  h ▸ (top_le_iff.mp <| (seqPairLiminf_eq_top_iff.mpr hu).symm.trans_le
    (seqPairLiminf_le_boundaryGromovProduct hu hu))

@[simp] theorem boundaryGromovProduct_eq_top_iff (o : X) (ξ η : GromovBoundary o) :
    boundaryGromovProduct o ξ η = ⊤ ↔ ξ = η := by
  refine ⟨fun htop ↦ ?_, by rintro rfl; exact boundaryGromovProduct_self o ξ⟩
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep; obtain ⟨v, hv, rfl⟩ := η.exists_rep
  have hle := boundaryGromovProduct_le_seqPairLiminf_add hδ hu hv
  rw [htop, top_le_iff, ENNReal.add_eq_top] at hle
  rcases hle with huv | habs
  · exact (GromovBoundary.mk_eq_mk_iff hu hv).mpr (seqPairLiminf_eq_top_iff.mp huv)
  · exact absurd habs ENNReal.ofReal_ne_top

end Boundary

/-! ### Sequential compactification, extended Gromov product, and topology -/

section Compactification

variable {X : Type*} [PseudoMetricSpace X] [IsGromovHyperbolic X]

/-- Sequential Gromov compactification $\overline{X} = X \sqcup \partial_\infty X$. Declared as a
`def` (not `abbrev`) so its topology does not collide with `Sum`'s disjoint-union topology. -/
def GromovCompactification (o : X) : Type _ := X ⊕ GromovBoundary o

namespace GromovCompactification

/-- Canonical inclusion of the interior space $X$ into $\overline{X}$. -/
def inl (o : X) : X → GromovCompactification o := Sum.inl

/-- Canonical inclusion of the Gromov boundary $\partial_\infty X$ into $\overline{X}$. -/
def inr (o : X) : GromovBoundary o → GromovCompactification o := Sum.inr

/-- Underlying equivalence `GromovCompactification o ≃ X ⊕ GromovBoundary o`. -/
def equivSum (o : X) : GromovCompactification o ≃ X ⊕ GromovBoundary o := Equiv.refl _

theorem inl_injective (o : X) : Function.Injective (inl o) := Sum.inl_injective

theorem inr_injective (o : X) : Function.Injective (inr o) := Sum.inr_injective

@[simp] theorem inl_inj {o : X} {x y : X} : inl o x = inl o y ↔ x = y := (inl_injective o).eq_iff

@[simp] theorem inr_inj {o : X} {ξ η : GromovBoundary o} : inr o ξ = inr o η ↔ ξ = η :=
  (inr_injective o).eq_iff

@[simp] theorem inl_ne_inr {o : X} (x : X) (ξ : GromovBoundary o) : inl o x ≠ inr o ξ :=
  Sum.inl_ne_inr

@[simp] theorem inr_ne_inl {o : X} (ξ : GromovBoundary o) (x : X) : inr o ξ ≠ inl o x :=
  Sum.inr_ne_inl

theorem eq_inl_or_eq_inr {o : X} (z : GromovCompactification o) :
    (∃ x : X, z = inl o x) ∨ (∃ ξ : GromovBoundary o, z = inr o ξ) := by
  cases z with | inl x => exact Or.inl ⟨x, rfl⟩ | inr ξ => exact Or.inr ⟨ξ, rfl⟩

/-- Representing-sequence predicate on `GromovCompactification o`: interior points are represented
by constant sequences and boundary points by their Gromov-convergent sequences. -/
def IsRep (o : X) : GromovCompactification o → (ℕ → X) → Prop
  | Sum.inl x, u => u = fun _ ↦ x
  | Sum.inr ξ, u => ∃ hu : IsGromovSeq o u, GromovBoundary.mk u hu = ξ

@[simp] theorem isRep_inl_iff {o : X} (x : X) (u : ℕ → X) :
    IsRep o (inl o x) u ↔ u = fun _ ↦ x := Iff.rfl

@[simp] theorem isRep_inr_iff {o : X} (ξ : GromovBoundary o) (u : ℕ → X) :
    IsRep o (inr o ξ) u ↔ ∃ hu : IsGromovSeq o u, GromovBoundary.mk u hu = ξ := Iff.rfl

end GromovCompactification

open GromovCompactification (inl inr IsRep)

/-- Extended Gromov product $(z \mid w)_o \in [0, \infty]$ on $\overline{X} \times \overline{X}$. -/
noncomputable def extGromovProduct (o : X) (z w : GromovCompactification o) : ℝ≥0∞ :=
  ⨆ (u : ℕ → X) (_ : IsRep o z u) (v : ℕ → X) (_ : IsRep o w v), seqPairLiminf o u v

theorem extGromovProduct_def (o : X) (z w : GromovCompactification o) :
    extGromovProduct o z w =
      ⨆ (u : ℕ → X) (_ : IsRep o z u) (v : ℕ → X) (_ : IsRep o w v), seqPairLiminf o u v := rfl

theorem extGromovProduct_comm (o : X) (z w : GromovCompactification o) :
    extGromovProduct o z w = extGromovProduct o w z := by
  refine le_antisymm ?_ ?_ <;>
  · refine iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun v ↦ iSup_le fun hv ↦ ?_
    rw [seqPairLiminf_comm]
    exact le_iSup_of_le v <| le_iSup_of_le hv <| le_iSup_of_le u <| le_iSup_of_le hu le_rfl

theorem seqPairLiminf_le_extGromovProduct {o : X} {z w : GromovCompactification o}
    {u v : ℕ → X} (hu : IsRep o z u) (hv : IsRep o w v) :
    seqPairLiminf o u v ≤ extGromovProduct o z w :=
  le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le v <| le_iSup_of_le hv le_rfl

@[simp] theorem extGromovProduct_inl_inl (o : X) (x y : X) :
    extGromovProduct o (inl o x) (inl o y) = ENNReal.ofReal (gromovProduct o x y) := by
  refine le_antisymm (iSup_le fun _ ↦ iSup_le fun hu ↦ iSup_le fun _ ↦ iSup_le fun hv ↦ ?_) ?_
  · rw [GromovCompactification.isRep_inl_iff] at hu hv; subst hu; subst hv
    exact (seqPairLiminf_const_const o x y).le
  · rw [← seqPairLiminf_const_const o x y]
    exact seqPairLiminf_le_extGromovProduct (GromovCompactification.isRep_inl_iff x _ |>.mpr rfl)
      (GromovCompactification.isRep_inl_iff y _ |>.mpr rfl)

@[simp] theorem extGromovProduct_inr_inr (o : X) (ξ η : GromovBoundary o) :
    extGromovProduct o (inr o ξ) (inr o η) = boundaryGromovProduct o ξ η :=
  le_antisymm
    (iSup_le fun u ↦ iSup_le fun ⟨hu, hξ⟩ ↦ iSup_le fun v ↦ iSup_le fun ⟨hv, hη⟩ ↦
      le_iSup_of_le u <| le_iSup_of_le hu <| le_iSup_of_le hξ <|
        le_iSup_of_le v <| le_iSup_of_le hv <| le_iSup_of_le hη le_rfl)
    (iSup_le fun _ ↦ iSup_le fun hu ↦ iSup_le fun hξ ↦ iSup_le fun _ ↦ iSup_le fun hv ↦
      iSup_le fun hη ↦
        seqPairLiminf_le_extGromovProduct (z := inr o ξ) (w := inr o η) ⟨hu, hξ⟩ ⟨hv, hη⟩)

theorem extGromovProduct_inl_le_dist (o : X) (x : X) (z : GromovCompactification o) :
    extGromovProduct o (inl o x) z ≤ ENNReal.ofReal (dist o x) :=
  iSup_le fun _ ↦ iSup_le fun hu ↦ iSup_le fun v ↦ iSup_le fun _ ↦ by
    rw [GromovCompactification.isRep_inl_iff] at hu; subst hu
    exact seqPairLiminf_const_le_dist o x v

theorem extGromovProduct_inl_le_add_dist (o : X) (x y : X) (z : GromovCompactification o) :
    extGromovProduct o (inl o x) z ≤
      extGromovProduct o (inl o y) z + ENNReal.ofReal (dist x y) :=
  iSup_le fun _ ↦ iSup_le fun hu ↦ iSup_le fun v ↦ iSup_le fun hv ↦ by
    rw [GromovCompactification.isRep_inl_iff] at hu; subst hu
    exact (seqPairLiminf_const_le_add_dist o x y v).trans
      (add_le_add (seqPairLiminf_le_extGromovProduct
        (GromovCompactification.isRep_inl_iff y _ |>.mpr rfl) hv) le_rfl)

/-- Upper representative sandwich for the mixed extended Gromov product. -/
theorem extGromovProduct_inl_inr_le_seqPairLiminf_add {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    {o : X} (x : X) {v : ℕ → X} (hv : IsGromovSeq o v) :
    extGromovProduct o (inl o x) (inr o (GromovBoundary.mk v hv)) ≤
      seqPairLiminf o (fun _ ↦ x) v + ENNReal.ofReal δ :=
  iSup_le fun _ ↦ iSup_le fun hu ↦ iSup_le fun _ ↦ iSup_le fun ⟨hv', heq⟩ ↦ by
    rw [GromovCompactification.isRep_inl_iff] at hu; subst hu
    exact seqPairLiminf_le_of_gromovSeqEquiv_right hδ
      ((GromovBoundary.mk_eq_mk_iff hv' hv).mp heq)

@[simp] theorem extGromovProduct_inr_eq_top_iff (o : X) (z : GromovCompactification o)
    (ξ : GromovBoundary o) : extGromovProduct o z (inr o ξ) = ⊤ ↔ z = inr o ξ := by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
  · exact ⟨fun htop ↦ absurd (top_le_iff.mp (htop ▸ extGromovProduct_inl_le_dist o x (inr o ξ)))
      ENNReal.ofReal_ne_top, fun h ↦ absurd h (GromovCompactification.inl_ne_inr x ξ)⟩
  · simp only [extGromovProduct_inr_inr, boundaryGromovProduct_eq_top_iff,
      GromovCompactification.inr_inj]

/-- Unified $2\delta$-defect inequality for `Metric.extGromovProduct` on $\overline{X}$. -/
theorem min_extGromovProduct_le {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) (z w t : GromovCompactification o) :
    min (extGromovProduct o z w) (extGromovProduct o w t) ≤
      extGromovProduct o z t + ENNReal.ofReal (2 * δ) :=
  le_of_forall_lt_imp_le_of_dense fun s hs ↦ by
    have hs₁ := lt_of_lt_of_le hs (min_le_left _ _)
    have hs₂ := lt_of_lt_of_le hs (min_le_right _ _)
    simp only [extGromovProduct_def, lt_iSup_iff] at hs₁ hs₂
    obtain ⟨u, hu, v₁, hv₁, h₁⟩ := hs₁; obtain ⟨v₂, hv₂, r, hr, h₂⟩ := hs₂
    rcases w.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨η, rfl⟩
    · rw [GromovCompactification.isRep_inl_iff] at hv₁ hv₂; subst hv₁; subst hv₂
      exact (le_min h₁.le h₂.le).trans ((min_seqPairLiminf_le hδ o u _ r).trans
        (add_le_add (seqPairLiminf_le_extGromovProduct hu hr)
          (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg]))))
    · obtain ⟨hv₁', hη₁⟩ := hv₁; obtain ⟨hv₂', hη₂⟩ := hv₂
      have hv := (GromovBoundary.mk_eq_mk_iff hv₁' hv₂').mp (hη₁.trans hη₂.symm)
      have hsub := le_min
        (tsub_le_iff_right.mpr (h₁.le.trans (seqPairLiminf_le_of_gromovSeqEquiv_right hδ hv)))
        (tsub_le_self.trans h₂.le)
      calc s ≤ (s - ENNReal.ofReal δ) + ENNReal.ofReal δ := le_tsub_add
        _ ≤ (seqPairLiminf o u r + ENNReal.ofReal δ) + ENNReal.ofReal δ :=
            add_le_add (hsub.trans (min_seqPairLiminf_le hδ o u v₂ r)) le_rfl
        _ = seqPairLiminf o u r + ENNReal.ofReal (2 * δ) := by
            rw [add_assoc, ← ENNReal.ofReal_add hδ.nonneg hδ.nonneg, two_mul]
        _ ≤ extGromovProduct o z t + ENNReal.ofReal (2 * δ) :=
            add_le_add (seqPairLiminf_le_extGromovProduct hu hr) le_rfl

/-- Gromov-product $2\delta$-defect inequality on `Metric.GromovBoundary`. -/
theorem min_boundaryGromovProduct_le {δ : ℝ} (hδ : IsGromovHyperbolicWith δ X)
    (o : X) (ξ η ζ : GromovBoundary o) :
    min (boundaryGromovProduct o ξ η) (boundaryGromovProduct o η ζ) ≤
      boundaryGromovProduct o ξ ζ + ENNReal.ofReal (2 * δ) := by
  simpa only [extGromovProduct_inr_inr] using
    min_extGromovProduct_le hδ o (inr o ξ) (inr o η) (inr o ζ)

/-- Basic Gromov-product threshold neighborhood around $\xi \in \partial_\infty X$. -/
def gromovNbhd (o : X) (ξ : GromovBoundary o) (r : ℝ) : Set (GromovCompactification o) :=
  {z | ENNReal.ofReal r < extGromovProduct o z (inr o ξ)}

theorem mem_gromovNbhd_iff {o : X} {ξ : GromovBoundary o} {r : ℝ}
    {z : GromovCompactification o} :
    z ∈ gromovNbhd o ξ r ↔ ENNReal.ofReal r < extGromovProduct o z (inr o ξ) := Iff.rfl

theorem inr_mem_gromovNbhd (o : X) (ξ : GromovBoundary o) (r : ℝ) :
    inr o ξ ∈ gromovNbhd o ξ r := by
  simp only [mem_gromovNbhd_iff, extGromovProduct_inr_inr, boundaryGromovProduct_self,
    ENNReal.ofReal_lt_top]

theorem gromovNbhd_anti {o : X} (ξ : GromovBoundary o) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    gromovNbhd o ξ r₂ ⊆ gromovNbhd o ξ r₁ :=
  fun _ hz ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h) hz

/-- Topology on `GromovCompactification o`: $U$ is open if `inl o ⁻¹' U` is open in $X$ and every
boundary point `inr o ξ ∈ U` admits $r \in \mathbb{R}$ with `gromovNbhd o ξ r ⊆ U`. -/
instance instTopologicalSpaceGromovCompactification (o : X) :
    TopologicalSpace (GromovCompactification o) where
  IsOpen U :=
    IsOpen (inl o ⁻¹' U) ∧ ∀ ξ : GromovBoundary o, inr o ξ ∈ U → ∃ r : ℝ, gromovNbhd o ξ r ⊆ U
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ ⟨0, Set.subset_univ _⟩⟩
  isOpen_inter s t hs ht := ⟨hs.1.inter ht.1, fun ξ hξ ↦
    let ⟨r₁, hr₁⟩ := hs.2 ξ hξ.1; let ⟨r₂, hr₂⟩ := ht.2 ξ hξ.2
    ⟨max r₁ r₂, fun _ hz ↦ ⟨hr₁ (gromovNbhd_anti ξ (le_max_left _ _) hz),
      hr₂ (gromovNbhd_anti ξ (le_max_right _ _) hz)⟩⟩⟩
  isOpen_sUnion S hS := ⟨by rw [Set.preimage_sUnion]; exact isOpen_biUnion fun s hs ↦ (hS s hs).1,
    fun ξ hξ ↦ let ⟨s, hsS, hξs⟩ := Set.mem_sUnion.mp hξ; let ⟨r, hr⟩ := (hS s hsS).2 ξ hξs
      ⟨r, hr.trans (Set.subset_sUnion_of_mem hsS)⟩⟩

/-- Subspace topology on `GromovBoundary o` induced by `inr o`. -/
instance instTopologicalSpaceGromovBoundary (o : X) : TopologicalSpace (GromovBoundary o) :=
  TopologicalSpace.induced (inr o) inferInstance

theorem isOpen_gromovCompactification_iff {o : X} {U : Set (GromovCompactification o)} :
    IsOpen U ↔ IsOpen (inl o ⁻¹' U) ∧
      ∀ ξ : GromovBoundary o, inr o ξ ∈ U → ∃ r : ℝ, gromovNbhd o ξ r ⊆ U := Iff.rfl

/-- The interior trace `inl o ⁻¹' gromovNbhd o ξ r` is open in $X$. -/
theorem isOpen_preimage_inl_gromovNbhd (o : X) (ξ : GromovBoundary o) (r : ℝ) :
    IsOpen (inl o ⁻¹' gromovNbhd o ξ r) := Metric.isOpen_iff.mpr fun x hx ↦ by
  have hfin : extGromovProduct o (inl o x) (inr o ξ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (extGromovProduct_inl_le_dist o x _)
  let a := (extGromovProduct o (inl o x) (inr o ξ)).toReal
  have hr' : ENNReal.ofReal (max r 0) = ENNReal.ofReal r := by
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos hr]
    · rw [max_eq_left hr]
  have hr'lt : max r 0 < a := by_contra fun hle ↦
    (hr' ▸ ENNReal.ofReal_toReal hfin ▸ hx : ENNReal.ofReal (max r 0) < ENNReal.ofReal a).not_ge
      (ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
  refine ⟨a - max r 0, sub_pos.mpr hr'lt, fun y hy ↦ ?_⟩
  rw [Set.mem_preimage, mem_gromovNbhd_iff, ← hr']
  have hdy : dist x y < a - max r 0 := by simpa [Metric.mem_ball, dist_comm] using hy
  refine (ENNReal.add_lt_add_iff_right (a := ENNReal.ofReal (dist x y)) ENNReal.ofReal_ne_top).mp ?_
  rw [← ENNReal.ofReal_add (le_max_right r 0) dist_nonneg]
  exact ((ENNReal.ofReal_lt_ofReal_iff (by linarith [le_max_right r 0])).mpr
    (by linarith)).trans_le
    ((ENNReal.ofReal_toReal hfin).le.trans (extGromovProduct_inl_le_add_dist o x y (inr o ξ)))

/-- Every `Metric.gromovNbhd o ξ r` is a neighborhood of `inr o ξ` in `GromovCompactification o`
(even though `gromovNbhd o ξ r` itself need not be open when $\delta > 0$). -/
theorem gromovNbhd_mem_nhds (o : X) (ξ : GromovBoundary o) (r : ℝ) :
    gromovNbhd o ξ r ∈ 𝓝 (inr o ξ) := by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  let U : Set (GromovCompactification o) :=
    {z | (∀ x : X, z = inl o x → z ∈ gromovNbhd o ξ r) ∧
      (∀ η : GromovBoundary o, z = inr o η → ∃ s : ℝ, gromovNbhd o η s ⊆ gromovNbhd o ξ r)}
  have hU_open : IsOpen U := by
    refine isOpen_gromovCompactification_iff.mpr ⟨?_, fun η hη ↦ ?_⟩
    · have hpre : inl o ⁻¹' U = inl o ⁻¹' gromovNbhd o ξ r := by
        ext x; exact ⟨fun hx ↦ hx.1 x rfl, fun hx ↦
          ⟨fun _ _ ↦ hx, fun η hη ↦ absurd hη (GromovCompactification.inl_ne_inr x η)⟩⟩
      exact hpre ▸ isOpen_preimage_inl_gromovNbhd o ξ r
    · obtain ⟨s, hs⟩ := hη.2 η rfl
      have hs' := (gromovNbhd_anti η (le_max_left s 0)).trans hs
      refine ⟨max s 0 + 2 * δ, fun z hz ↦ ?_⟩
      rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ζ, rfl⟩
      · exact ⟨fun _ _ ↦ hs' (gromovNbhd_anti η (by linarith [hδ.nonneg]) hz),
          fun _ h ↦ absurd h (GromovCompactification.inl_ne_inr x _)⟩
      · refine ⟨fun x h ↦ absurd h (GromovCompactification.inr_ne_inl ζ x), fun ζ' hζ' ↦ ?_⟩
        rw [← GromovCompactification.inr_inj.mp hζ']
        refine ⟨max s 0 + 2 * δ, fun w hw ↦ hs' <| (ENNReal.add_lt_add_iff_right
          (a := ENNReal.ofReal (2 * δ)) ENNReal.ofReal_ne_top).mp ?_⟩
        rw [← ENNReal.ofReal_add (le_max_right s 0) (by linarith [hδ.nonneg])]
        exact lt_of_lt_of_le (lt_min hw hz) (min_extGromovProduct_le hδ o w (inr o ζ) (inr o η))
  have hξU : inr o ξ ∈ U := ⟨fun x h ↦ absurd h (GromovCompactification.inr_ne_inl ξ x),
    fun η hη ↦ ⟨r, by rw [← GromovCompactification.inr_inj.mp hη]⟩⟩
  refine Filter.mem_of_superset (hU_open.mem_nhds hξU) fun z hz ↦ ?_
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨η, rfl⟩
  · exact hz.1 x rfl
  · exact let ⟨s, hs⟩ := hz.2 η rfl; hs (inr_mem_gromovNbhd o η s)

/-- Neighborhood characterization at a boundary point `inr o ξ`. -/
theorem mem_nhds_inr_iff {o : X} {ξ : GromovBoundary o} {s : Set (GromovCompactification o)} :
    s ∈ 𝓝 (inr o ξ) ↔ ∃ r : ℝ, gromovNbhd o ξ r ⊆ s :=
  ⟨fun hs ↦ let ⟨_, hUs, hUo, hξU⟩ := _root_.mem_nhds_iff.mp hs; let ⟨r, hr⟩ := hUo.2 ξ hξU
    ⟨r, hr.trans hUs⟩, fun ⟨r, hr⟩ ↦ Filter.mem_of_superset (gromovNbhd_mem_nhds o ξ r) hr⟩

/-- The canonical inclusion `inl o : X → GromovCompactification o` is an open embedding. -/
theorem isOpenEmbedding_inl (o : X) : Topology.IsOpenEmbedding (inl o) := by
  have himg : ∀ s : Set X, IsOpen s → IsOpen (inl o '' s) := fun s hs ↦
    ⟨by rwa [Set.preimage_image_eq s (GromovCompactification.inl_injective o)],
      fun ξ ⟨x, _, hx⟩ ↦ absurd hx (GromovCompactification.inl_ne_inr x ξ)⟩
  refine ⟨⟨⟨?_⟩, GromovCompactification.inl_injective o⟩,
    by rw [← Set.image_univ]; exact himg Set.univ isOpen_univ⟩
  ext s
  exact ⟨fun hs ↦ ⟨inl o '' s, himg s hs,
      Set.preimage_image_eq s (GromovCompactification.inl_injective o)⟩,
    fun ⟨_, hU, hs⟩ ↦ hs ▸ hU.1⟩

/-- The canonical inclusion `inr o : GromovBoundary o → GromovCompactification o` is a closed
embedding. -/
theorem isClosedEmbedding_inr (o : X) : Topology.IsClosedEmbedding (inr o) := by
  refine ⟨⟨⟨rfl⟩, GromovCompactification.inr_injective o⟩, ?_⟩
  have hcompl : (Set.range (inr o))ᶜ = Set.range (inl o) := by
    ext z; rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩ <;> simp [Set.mem_range]
  rw [← isOpen_compl_iff, hcompl]; exact (isOpenEmbedding_inl o).isOpen_range

private lemma disjoint_gromovNbhd_of_ne {o : X} {ξ η : GromovBoundary o} (hne : ξ ≠ η) :
    ∃ r : ℝ, Disjoint (gromovNbhd o ξ r) (gromovNbhd o η r) := by
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hfin : boundaryGromovProduct o ξ η ≠ ⊤ := fun htop ↦
    hne ((boundaryGromovProduct_eq_top_iff o ξ η).mp htop)
  refine ⟨(boundaryGromovProduct o ξ η).toReal + 2 * δ + 1,
    Set.disjoint_left.mpr fun z hzξ hzη ↦ ?_⟩
  have hmin : ENNReal.ofReal ((boundaryGromovProduct o ξ η).toReal + 2 * δ + 1) <
      min (extGromovProduct o (inr o ξ) z) (extGromovProduct o z (inr o η)) := by
    rw [extGromovProduct_comm o (inr o ξ) z]; exact lt_min hzξ hzη
  have htri := min_extGromovProduct_le hδ o (inr o ξ) z (inr o η)
  rw [extGromovProduct_inr_inr, ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith [hδ.nonneg])] at htri
  exact (lt_of_lt_of_le hmin htri).not_ge (ENNReal.ofReal_le_ofReal (by linarith))

private lemma sep_inl_inr (o : X) (x : X) (η : GromovBoundary o) :
    ∃ U V : Set (GromovCompactification o),
      IsOpen U ∧ IsOpen V ∧ inl o x ∈ U ∧ inr o η ∈ V ∧ Disjoint U V := by
  obtain ⟨W, hWsub, hWo, hηW⟩ := _root_.mem_nhds_iff.mp (gromovNbhd_mem_nhds o η (dist o x + 1))
  refine ⟨inl o '' ball x 1, W, (isOpenEmbedding_inl o).isOpenMap _ isOpen_ball, hWo,
    Set.mem_image_of_mem _ (mem_ball_self zero_lt_one), hηW,
    Set.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := ht₁
  have hy' : dist x y < 1 := by simpa [mem_ball, dist_comm] using hy
  exact (lt_of_lt_of_le (hWsub ht₂) (extGromovProduct_inl_le_dist o y (inr o η))).not_ge
    (ENNReal.ofReal_le_ofReal (by linarith [dist_triangle o x y]))

/-- The Gromov boundary is Hausdorff for every Gromov hyperbolic pseudometric space. -/
instance instT2SpaceGromovBoundary (o : X) : T2Space (GromovBoundary o) := ⟨fun {ξ η} hne ↦ by
  obtain ⟨r, hdisj⟩ := disjoint_gromovNbhd_of_ne hne
  have hpre : ∀ ζ : GromovBoundary o, inr o ⁻¹' gromovNbhd o ζ r ∈ 𝓝 ζ := fun ζ ↦ by
    rw [(isClosedEmbedding_inr o).isInducing.nhds_eq_comap]
    exact Filter.preimage_mem_comap (gromovNbhd_mem_nhds o ζ r)
  obtain ⟨U, hU, hUo, hξU⟩ := _root_.mem_nhds_iff.mp (hpre ξ)
  obtain ⟨V, hV, hVo, hηV⟩ := _root_.mem_nhds_iff.mp (hpre η)
  exact ⟨U, V, hUo, hVo, hξU, hηV, (hdisj.preimage _).mono hU hV⟩⟩

/-- The Gromov compactification is Hausdorff whenever $X$ is Hausdorff (e.g. a `MetricSpace`). -/
instance instT2SpaceGromovCompactification [T2Space X] (o : X) :
    T2Space (GromovCompactification o) := ⟨fun {z w} hne ↦ by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩ <;>
  rcases w.eq_inl_or_eq_inr with ⟨y, rfl⟩ | ⟨η, rfl⟩
  · obtain ⟨U, V, hUo, hVo, hxU, hyV, hdisj⟩ := t2_separation (fun h ↦ hne (congrArg _ h))
    exact ⟨inl o '' U, inl o '' V, (isOpenEmbedding_inl o).isOpenMap U hUo,
      (isOpenEmbedding_inl o).isOpenMap V hVo, Set.mem_image_of_mem _ hxU,
      Set.mem_image_of_mem _ hyV,
      Set.disjoint_image_of_injective (GromovCompactification.inl_injective o) hdisj⟩
  · exact sep_inl_inr o x η
  · obtain ⟨U, V, hUo, hVo, hyU, hξV, hdisj⟩ := sep_inl_inr o y ξ
    exact ⟨V, U, hVo, hUo, hξV, hyU, hdisj.symm⟩
  · obtain ⟨r, hdisj⟩ := disjoint_gromovNbhd_of_ne (fun h ↦ hne (congrArg _ h))
    obtain ⟨U, hU, hUo, hξU⟩ := _root_.mem_nhds_iff.mp (gromovNbhd_mem_nhds o ξ r)
    obtain ⟨V, hV, hVo, hηV⟩ := _root_.mem_nhds_iff.mp (gromovNbhd_mem_nhds o η r)
    exact ⟨U, V, hUo, hVo, hξU, hηV, hdisj.mono hU hV⟩⟩

/-- Convergence to `inr o ξ` along any filter is equivalent to `extGromovProduct` tending to
$\infty$. -/
theorem tendsto_inr_iff {ι : Type*} {l : Filter ι} {o : X} {z : ι → GromovCompactification o}
    {ξ : GromovBoundary o} :
    Tendsto z l (𝓝 (inr o ξ)) ↔
      Tendsto (fun i ↦ extGromovProduct o (z i) (inr o ξ)) l (𝓝 ⊤) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  refine ⟨fun hz r ↦ ?_, fun hz s hs ↦ ?_⟩
  · filter_upwards [hz (gromovNbhd_mem_nhds o ξ (r : ℝ))] with i hi
    simpa only [Set.mem_preimage, mem_gromovNbhd_iff, ENNReal.ofReal_coe_nnreal] using hi
  · obtain ⟨r, hr⟩ := mem_nhds_inr_iff.mp hs; let r' : NNReal := ⟨max r 0, le_max_right r 0⟩
    rw [Filter.mem_map]
    filter_upwards [hz r'] with i hi
    refine hr (lt_of_le_of_lt ?_ hi)
    rw [← ENNReal.ofReal_coe_nnreal (p := r')]; exact ENNReal.ofReal_le_ofReal (le_max_left r 0)

/-- Convergence in `GromovBoundary o` is equivalent to `boundaryGromovProduct` tending to
$\infty$. -/
theorem tendsto_gromovBoundary_iff {ι : Type*} {l : Filter ι} {o : X}
    {ξs : ι → GromovBoundary o} {ξ : GromovBoundary o} :
    Tendsto ξs l (𝓝 ξ) ↔ Tendsto (fun i ↦ boundaryGromovProduct o (ξs i) ξ) l (𝓝 ⊤) := by
  rw [(isClosedEmbedding_inr o).isInducing.tendsto_nhds_iff, Function.comp_def, tendsto_inr_iff]
  simp only [extGromovProduct_inr_inr]

/-- Every Gromov-convergent sequence $u$ converges in `GromovCompactification o` to its class. -/
theorem tendsto_inl_mk {o : X} {u : ℕ → X} (hu : IsGromovSeq o u) :
    Tendsto (fun n ↦ inl o (u n)) atTop (𝓝 (inr o (GromovBoundary.mk u hu))) :=
  tendsto_inr_iff.mpr <| ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ by
    obtain ⟨N, hN⟩ := hu ((r : ℝ) + 1)
    refine eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩
    have hlt : (r : ℝ≥0∞) < ENNReal.ofReal ((r : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact lt_of_lt_of_le hlt <|
      (le_seqPairLiminf_of_exists ⟨N, fun _ _ n hn ↦ ENNReal.ofReal_le_ofReal (hN m hm n hn)⟩).trans
        (seqPairLiminf_le_extGromovProduct
          (GromovCompactification.isRep_inl_iff (u m) _ |>.mpr rfl) ⟨hu, rfl⟩)

/-- Sequential convergence `inl o (u n) → inr o ξ` is equivalent to $u$ being a Gromov-convergent
sequence representing $\xi$. -/
theorem tendsto_inl_inr_iff {o : X} {u : ℕ → X} {ξ : GromovBoundary o} :
    Tendsto (fun n ↦ inl o (u n)) atTop (𝓝 (inr o ξ)) ↔
      ∃ hu : IsGromovSeq o u, GromovBoundary.mk u hu = ξ := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hξ⟩ ↦ hξ ▸ tendsto_inl_mk hu⟩
  rw [tendsto_inr_iff, ENNReal.tendsto_nhds_top_iff_nnreal] at h
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨v, hv, rfl⟩ := ξ.exists_rep
  have huv : GromovSeqEquiv o u v := fun M ↦ by
    let r' : NNReal := ⟨max M 0 + 2 * δ + 1, by linarith [le_max_right M 0, hδ.nonneg]⟩
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h r'); obtain ⟨N₂, hN₂⟩ := hv (max M 0 + δ + 1)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hlt' : ENNReal.ofReal (max M 0 + δ + 1) + ENNReal.ofReal δ <
        seqPairLiminf o (fun _ ↦ u m) v + ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by linarith [le_max_right M 0, hδ.nonneg]) hδ.nonneg,
        show max M 0 + δ + 1 + δ = (r' : ℝ) by change _ = max M 0 + 2 * δ + 1; ring,
        ENNReal.ofReal_coe_nnreal]
      exact (hN₁ m ((le_max_left _ _).trans hm)).trans_le
        (extGromovProduct_inl_inr_le_seqPairLiminf_add hδ (u m) hv)
    obtain ⟨K, hK⟩ := exists_nat_of_lt_seqPairLiminf
      ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hlt')
    have hk1 : max M 0 + δ + 1 < gromovProduct o (u m) (v (max K N₂)) := by_contra fun hle ↦
      (hK (max K N₂) (le_max_left K N₂) (max K N₂) (le_max_left K N₂)).not_ge
        (ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
    have hk2 := hN₂ (max K N₂) (le_max_right K N₂) n ((le_max_right _ _).trans hn)
    linarith [hδ.le_gromovProduct o (u m) (v (max K N₂)) (v n), le_min hk1.le hk2, le_max_left M 0]
  exact ⟨huv.isGromovSeq_left, (GromovBoundary.mk_eq_mk_iff huv.isGromovSeq_left hv).mpr huv⟩

/-- The interior space $X$ is dense in `GromovCompactification o`. -/
theorem denseRange_inl (o : X) : DenseRange (inl o) := fun z ↦ by
  rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
  · exact subset_closure ⟨x, rfl⟩
  · obtain ⟨u, hu, rfl⟩ := ξ.exists_rep
    exact mem_closure_of_tendsto (tendsto_inl_mk hu) (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)

end Compactification

/-! ### Rough star-geodesicity and sequential compactness -/

section SeqCompactness

variable {X : Type*} [PseudoMetricSpace X]

/-- A pseudometric space $X$ is *roughly star-geodesic from $o$ with defect $c \ge 0$* if for every
$x \in X$ and $r \in [0, \mathrm{dist}(o, x)]$, there exists $p \in X$ with
$\mathrm{dist}(o, p) \le r + c$ and $r - c \le (p \mid x)_o$. Geodesic spaces satisfy this with
$c = 0$, and connected graphs with combinatorial distance satisfy it with $c = 1$. -/
def IsRoughlyGeodesicFromWith (o : X) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (x : X) (r : ℝ), 0 ≤ r → r ≤ dist o x →
    ∃ p : X, dist o p ≤ r + c ∧ r - c ≤ gromovProduct o p x

theorem isRoughlyGeodesicFromWith_def (o : X) (c : ℝ) :
    IsRoughlyGeodesicFromWith o c = (0 ≤ c ∧ ∀ (x : X) (r : ℝ), 0 ≤ r → r ≤ dist o x →
      ∃ p : X, dist o p ≤ r + c ∧ r - c ≤ gromovProduct o p x) := rfl

@[simp, grind =]
theorem isRoughlyGeodesicFromWith_iff {o : X} {c : ℝ} :
    IsRoughlyGeodesicFromWith o c ↔ 0 ≤ c ∧ ∀ (x : X) (r : ℝ), 0 ≤ r → r ≤ dist o x →
      ∃ p : X, dist o p ≤ r + c ∧ r - c ≤ gromovProduct o p x := Iff.rfl

/-- Constructor from exact metric betweenness `dist o p + dist p x = dist o x`. -/
theorem IsRoughlyGeodesicFromWith.of_between {o : X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (x : X) (r : ℝ), 0 ≤ r → r ≤ dist o x →
      ∃ p : X, r - c ≤ dist o p ∧ dist o p ≤ r + c ∧ dist o p + dist p x = dist o x) :
    IsRoughlyGeodesicFromWith o c :=
  ⟨hc, fun x r hr hrx ↦ let ⟨p, _, hhi, heq⟩ := h x r hr hrx
    ⟨p, hhi, by linarith [gromovProduct_eq o p x]⟩⟩

/-- Constructor from approximate metric betweenness `dist o p + dist p x ≤ dist o x + c`. -/
theorem IsRoughlyGeodesicFromWith.of_rough_between {o : X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (x : X) (r : ℝ), 0 ≤ r → r ≤ dist o x →
      ∃ p : X, r - c ≤ dist o p ∧ dist o p ≤ r + c ∧ dist o p + dist p x ≤ dist o x + c) :
    IsRoughlyGeodesicFromWith o (2 * c) :=
  ⟨by linarith, fun x r hr hrx ↦ let ⟨p, _, hhi, _⟩ := h x r hr hrx
    ⟨p, by linarith, by linarith [gromovProduct_eq o p x]⟩⟩

theorem IsRoughlyGeodesicFromWith.mono {o : X} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (h : IsRoughlyGeodesicFromWith o c₁) : IsRoughlyGeodesicFromWith o c₂ :=
  ⟨h.1.trans hc, fun x r hr hrx ↦ let ⟨p, h1, h2⟩ := h.2 x r hr hrx
    ⟨p, by linarith, by linarith⟩⟩

/-- Typeclass asserting that $(X, d)$ has rough radial geodesics from basepoint $o \in X$. -/
class IsRoughlyGeodesicFrom (o : X) : Prop where
  /-- Existence of a rough star-geodesic defect constant $c \ge 0$. -/
  exists_isRoughlyGeodesicFromWith : ∃ c : ℝ, IsRoughlyGeodesicFromWith o c

private structure DiagStep (X : Type*) where
  ψ : ℕ → ℕ
  strictMono : StrictMono ψ
  lim : X

private noncomputable def diagBuild {p : ℕ → ℕ → X} {s : ℕ → Set X}
    (hs : ∀ k, IsSeqCompact (s k)) (hp : ∀ k n, p k n ∈ s k) : ℕ → DiagStep X
  | 0 => let h := hs 0 (hp 0)
      ⟨Classical.choose (Classical.choose_spec h).2,
        (Classical.choose_spec (Classical.choose_spec h).2).1, Classical.choose h⟩
  | k + 1 => let prev := diagBuild hs hp k
      let h := hs (k + 1) (fun n ↦ hp (k + 1) (prev.ψ n))
      ⟨prev.ψ ∘ Classical.choose (Classical.choose_spec h).2,
        prev.strictMono.comp (Classical.choose_spec (Classical.choose_spec h).2).1,
        Classical.choose h⟩

private lemma exists_diag_subseq {p : ℕ → ℕ → X} {s : ℕ → Set X}
    (hs : ∀ k, IsSeqCompact (s k)) (hp : ∀ k n, p k n ∈ s k) :
    ∃ (φ : ℕ → ℕ) (q : ℕ → X),
      StrictMono φ ∧ ∀ k : ℕ, Tendsto (fun n ↦ p k (φ n)) atTop (𝓝 (q k)) := by
  let B := diagBuild hs hp
  have hlim : ∀ k, Tendsto (fun n ↦ p k ((B k).ψ n)) atTop (𝓝 (B k).lim) := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (Classical.choose_spec (hs 0 (hp 0))).2).2
    | succ k => exact (Classical.choose_spec
        (Classical.choose_spec (hs (k + 1) (fun n ↦ hp (k + 1) ((B k).ψ n)))).2).2
  have hstep : ∀ k, ∃ θ : ℕ → ℕ, StrictMono θ ∧ (B (k + 1)).ψ = (B k).ψ ∘ θ := fun k ↦
    ⟨Classical.choose (Classical.choose_spec (hs (k + 1) (fun n ↦ hp (k + 1) ((B k).ψ n)))).2,
      (Classical.choose_spec
        (Classical.choose_spec (hs (k + 1) (fun n ↦ hp (k + 1) ((B k).ψ n)))).2).1, rfl⟩
  have hφ : StrictMono (fun n ↦ (B n).ψ n) := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨θ, hθ, heq⟩ := hstep n; change (B n).ψ n < (B (n + 1)).ψ (n + 1)
    rw [heq, Function.comp_apply]
    exact (B n).strictMono (lt_of_lt_of_le (Nat.lt_succ_self n) (hθ.id_le (n + 1)))
  have hsub : ∀ k d n, ∃ r ≥ n, (B (k + d)).ψ n = (B k).ψ r := fun k d ↦ by
    induction d with
    | zero => exact fun n ↦ ⟨n, le_rfl, rfl⟩
    | succ d ih =>
      intro n; obtain ⟨θ, hθ, heq⟩ := hstep (k + d); obtain ⟨r, hr, hreq⟩ := ih (θ n)
      exact ⟨r, (hθ.id_le n).trans hr, by rw [Nat.add_succ, heq, Function.comp_apply, hreq]⟩
  refine ⟨fun n ↦ (B n).ψ n, fun k ↦ (B k).lim, hφ, fun k ↦
    _root_.tendsto_nhds.mpr fun U hUo hqU ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlim k) (hUo.mem_nhds hqU))
  refine eventually_atTop.mpr ⟨max k N, fun m hm ↦ ?_⟩
  obtain ⟨r, hrm, hreq⟩ := hsub k (m - k) m
  rw [Nat.add_sub_cancel' ((le_max_left k N).trans hm)] at hreq
  change p k ((B m).ψ m) ∈ U; rw [hreq]; exact hN r (((le_max_right k N).trans hm).trans hrm)

variable [ProperSpace X] [IsGromovHyperbolic X]

/-- In a proper, roughly star-geodesic Gromov hyperbolic space, every sequence escaping to infinity
admits a Gromov-convergent subsequence. -/
theorem exists_isGromovSeq_subseq_of_tendsto_dist {o : X} {c : ℝ}
    (hc : IsRoughlyGeodesicFromWith o c) {u : ℕ → X}
    (hu : Tendsto (fun n ↦ dist o (u n)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsGromovSeq o (u ∘ φ) := by
  classical
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  let p : ℕ → ℕ → X := fun k n ↦ if h : (k : ℝ) ≤ dist o (u n) then
    Classical.choose (hc.2 (u n) (k : ℝ) (Nat.cast_nonneg k) h) else o
  have hp_mem : ∀ (k n : ℕ), p k n ∈ closedBall o ((k : ℝ) + c) := fun k n ↦ by
    simp only [p, mem_closedBall, dist_comm _ o]; split_ifs with h
    · exact (Classical.choose_spec (hc.2 (u n) (k : ℝ) (Nat.cast_nonneg k) h)).1
    · rw [dist_self]; linarith [Nat.cast_nonneg (α := ℝ) k, hc.1]
  have hp_gp : ∀ (k n : ℕ), (k : ℝ) ≤ dist o (u n) →
      (k : ℝ) - c ≤ gromovProduct o (p k n) (u n) := fun k n h ↦ by
    simp only [p, h, ↓reduceDIte]
    exact (Classical.choose_spec (hc.2 (u n) (k : ℝ) (Nat.cast_nonneg k) h)).2
  obtain ⟨φ, q, hφ, hlim⟩ := exists_diag_subseq
    (fun k ↦ (isCompact_closedBall o ((k : ℝ) + c)).isSeqCompact) hp_mem
  refine ⟨φ, hφ, fun M ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (M + c + 2 * δ + 1)
  obtain ⟨N₁, hN₁⟩ := (tendsto_atTop_atTop.mp (hu.comp hφ.tendsto_atTop)) (k : ℝ)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp <|
    (_root_.tendsto_nhds.mp (hlim k)) (ball (q k) (1 / 2)) isOpen_ball (mem_ball_self (by norm_num))
  refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
  have hgm := hp_gp k (φ m) (hN₁ m ((le_max_left _ _).trans hm))
  have hgn := hp_gp k (φ n) (hN₁ n ((le_max_left _ _).trans hn))
  have hpm := hgm.trans (gromovProduct_le_dist_left _ _ _)
  have hpn := hgn.trans (gromovProduct_le_dist_left _ _ _)
  have hdist : dist (p k (φ m)) (p k (φ n)) < 1 := by
    have hm' : dist (p k (φ m)) (q k) < 1 / 2 := hN₂ m ((le_max_right _ _).trans hm)
    have hn' : dist (p k (φ n)) (q k) < 1 / 2 := hN₂ n ((le_max_right _ _).trans hn)
    linarith [dist_triangle_right (p k (φ m)) (p k (φ n)) (q k)]
  have hgp_mid : (k : ℝ) - c - 1 / 2 ≤ gromovProduct o (p k (φ m)) (p k (φ n)) := by
    linarith [gromovProduct_eq o (p k (φ m)) (p k (φ n))]
  have h1 := hδ.le_gromovProduct o (u (φ m)) (p k (φ m)) (p k (φ n))
  rw [gromovProduct_comm o (u (φ m)) (p k (φ m))] at h1
  have h1' : (k : ℝ) - c - 1 / 2 - δ ≤ gromovProduct o (u (φ m)) (p k (φ n)) := by
    linarith [le_min (by linarith : (k : ℝ) - c - 1 / 2 ≤ gromovProduct o (p k (φ m)) (u (φ m)))
      hgp_mid]
  have h2 := hδ.le_gromovProduct o (u (φ m)) (p k (φ n)) (u (φ n))
  change M ≤ gromovProduct o (u (φ m)) (u (φ n))
  linarith [le_min h1' (by linarith [hδ.nonneg] : (k : ℝ) - c - 1 / 2 - δ ≤
    gromovProduct o (p k (φ n)) (u (φ n)))]

private lemma exists_subseq_tendsto_of_interior {o : X} {c : ℝ}
    (hc : IsRoughlyGeodesicFromWith o c) (u : ℕ → X) :
    ∃ (a : GromovCompactification o) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun n ↦ GromovCompactification.inl o (u (φ n))) atTop (𝓝 a) := by
  by_cases hbdd : ∃ R : ℝ, ∃ᶠ n in atTop, dist o (u n) ≤ R
  · obtain ⟨R, hR⟩ := hbdd; obtain ⟨φ, hφ, hφR⟩ := extraction_of_frequently_atTop hR
    obtain ⟨a, _, ψ, hψ, hlim⟩ := (isCompact_closedBall o R).isSeqCompact
      (fun n ↦ by simpa only [mem_closedBall, dist_comm] using hφR n)
    exact ⟨.inl o a, φ ∘ ψ, hφ.comp hψ, ((isOpenEmbedding_inl o).continuous.tendsto a).comp hlim⟩
  · push Not at hbdd
    obtain ⟨φ, hφ, hseq⟩ := exists_isGromovSeq_subseq_of_tendsto_dist hc <|
      tendsto_atTop_atTop.mpr fun R ↦
        let ⟨N, hN⟩ := eventually_atTop.mp (hbdd R); ⟨N, fun n hn ↦ (hN n hn).le⟩
    exact ⟨.inr o (GromovBoundary.mk (u ∘ φ) hseq), φ, hφ, tendsto_inl_mk hseq⟩

/-- Sequential compactness of `GromovBoundary o` for proper, roughly star-geodesic Gromov
hyperbolic spaces. -/
theorem seqCompactSpace_gromovBoundary {o : X} {c : ℝ} (hc : IsRoughlyGeodesicFromWith o c) :
    SeqCompactSpace (GromovBoundary o) := ⟨fun ξ _ ↦ by
  classical
  obtain ⟨δ, hδ⟩ := IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  have hex : ∀ n : ℕ, ∃ x : X, ENNReal.ofReal (n : ℝ) <
      extGromovProduct o (.inl o x) (.inr o (ξ n)) := fun n ↦ by
    obtain ⟨u, hu, hrep⟩ := (ξ n).exists_rep
    obtain ⟨k, hk⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_top_iff_nat.mp
      (tendsto_inr_iff.mp (hrep ▸ tendsto_inl_mk hu)) n)
    exact ⟨u k, by simpa only [ENNReal.ofReal_natCast] using hk k le_rfl⟩
  let x : ℕ → X := fun n ↦ Classical.choose (hex n)
  have hx := fun n ↦ Classical.choose_spec (hex n)
  have hdist : Tendsto (fun n ↦ dist o (x n)) atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ⟨N, fun n hn ↦ ?_⟩
    have hnr : (n : ℝ) < dist o (x n) := by_contra fun hle ↦
      (lt_of_lt_of_le (hx n) (extGromovProduct_inl_le_dist o (x n) _)).not_ge
        (ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
    linarith [Nat.cast_le (α := ℝ).mpr hn]
  obtain ⟨φ, hφ, hseq⟩ := exists_isGromovSeq_subseq_of_tendsto_dist hc hdist
  let η : GromovBoundary o := .mk (x ∘ φ) hseq
  refine ⟨η, Set.mem_univ _, φ, hφ,
    tendsto_gromovBoundary_iff.mpr (ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun r ↦ ?_)⟩
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := NNReal.coe_nonneg r
  let r' : NNReal := ⟨(r : ℝ) + 2 * δ + 1, by linarith [hδ.nonneg]⟩
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((ENNReal.tendsto_nhds_top_iff_nnreal.mp (tendsto_inr_iff.mp (tendsto_inl_mk hseq))) r')
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge ((r : ℝ) + 2 * δ + 1)
  refine eventually_atTop.mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 : ENNReal.ofReal ((r : ℝ) + 2 * δ + 1) <
      extGromovProduct o (.inl o (x (φ n))) (.inr o η) := by
    have h := hN₁ n ((le_max_left _ _).trans hn); change (r' : ℝ≥0∞) < _ at h
    rwa [← ENNReal.ofReal_coe_nnreal (p := r')] at h
  have h2 : ENNReal.ofReal ((r : ℝ) + 2 * δ + 1) <
      extGromovProduct o (.inr o (ξ (φ n))) (.inl o (x (φ n))) := by
    rw [extGromovProduct_comm]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
      (hN₂.trans (Nat.cast_le.mpr (((le_max_right N₁ N₂).trans hn).trans (hφ.id_le n))))) (hx (φ n))
  have htri := min_extGromovProduct_le hδ o (.inr o (ξ (φ n))) (.inl o (x (φ n))) (.inr o η)
  rw [extGromovProduct_inr_inr] at htri
  have hmin : ENNReal.ofReal ((r : ℝ) + 1) + ENNReal.ofReal (2 * δ) <
      boundaryGromovProduct o (ξ (φ n)) η + ENNReal.ofReal (2 * δ) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith [hδ.nonneg]),
      show (r : ℝ) + 1 + 2 * δ = (r : ℝ) + 2 * δ + 1 by ring]
    exact lt_of_lt_of_le (lt_min h2 h1) htri
  refine lt_trans ?_ ((ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).mp hmin)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)⟩

/-- Sequential compactness of `GromovCompactification o` for proper, roughly star-geodesic Gromov
hyperbolic spaces. -/
theorem seqCompactSpace_gromovCompactification {o : X} {c : ℝ}
    (hc : IsRoughlyGeodesicFromWith o c) : SeqCompactSpace (GromovCompactification o) :=
  ⟨fun z _ ↦ by
    by_cases hleft : ∃ᶠ n in atTop, ∃ x : X, z n = .inl o x
    · obtain ⟨φ, hφ, hφl⟩ := extraction_of_frequently_atTop hleft
      obtain ⟨a, ψ, hψ, hlim⟩ := exists_subseq_tendsto_of_interior hc (Classical.choose <| hφl ·)
      exact ⟨a, Set.mem_univ _, φ ∘ ψ, hφ.comp hψ,
        hlim.congr fun n ↦ (Classical.choose_spec (hφl (ψ n))).symm⟩
    · push Not at hleft; obtain ⟨N, hN⟩ := eventually_atTop.mp hleft
      have hright : ∀ n : ℕ, ∃ ξ : GromovBoundary o, z (N + n) = .inr o ξ := fun n ↦ by
        rcases (z (N + n)).eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ξ, hξ⟩
        · exact absurd hx (hN (N + n) (Nat.le_add_right _ _) x)
        · exact ⟨ξ, hξ⟩
      obtain ⟨η, _, ψ, hψ, hlim⟩ := (seqCompactSpace_gromovBoundary hc).isSeqCompact_univ
        (x := fun n ↦ Classical.choose (hright n)) (fun _ ↦ Set.mem_univ _)
      exact ⟨.inr o η, Set.mem_univ _, fun n ↦ N + ψ n,
        fun _ _ hab ↦ Nat.add_lt_add_left (hψ hab) N,
        (((isClosedEmbedding_inr o).continuous.tendsto η).comp hlim).congr
          fun n ↦ (Classical.choose_spec (hright (ψ n))).symm⟩⟩

/-- Sequential compactness instance for `Metric.GromovBoundary`. -/
instance instSeqCompactSpaceGromovBoundary (o : X) [IsRoughlyGeodesicFrom o] :
    SeqCompactSpace (GromovBoundary o) :=
  let ⟨_, hc⟩ := IsRoughlyGeodesicFrom.exists_isRoughlyGeodesicFromWith (o := o)
  seqCompactSpace_gromovBoundary hc

/-- Sequential compactness instance for `Metric.GromovCompactification`. -/
instance instSeqCompactSpaceGromovCompactification (o : X) [IsRoughlyGeodesicFrom o] :
    SeqCompactSpace (GromovCompactification o) :=
  let ⟨_, hc⟩ := IsRoughlyGeodesicFrom.exists_isRoughlyGeodesicFromWith (o := o)
  seqCompactSpace_gromovCompactification hc

end SeqCompactness

/-! ### Nontrivial witnesses and sharpness counterexample -/

section Examples

/-- The real line $\mathbb{R}$ is $0$-roughly star-geodesic from $0$. -/
theorem isRoughlyGeodesicFromWith_zero_real : IsRoughlyGeodesicFromWith (0 : ℝ) 0 :=
  IsRoughlyGeodesicFromWith.of_between le_rfl fun x r hr hrx ↦ by
    rcases le_total 0 x with hx | hx
    · refine ⟨r, by simp [abs_of_nonneg hr], by simp [abs_of_nonneg hr], ?_⟩
      simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr, abs_of_nonneg hx] at hrx ⊢
      rw [abs_of_nonpos (sub_nonpos.mpr hrx)]; ring
    · refine ⟨-r, by simp [abs_of_nonneg hr], by simp [abs_of_nonneg hr], ?_⟩
      simp only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr, abs_of_nonpos hx] at hrx ⊢
      rw [abs_of_nonneg (by linarith)]; ring

/-- $\mathbb{R}$ has rough radial geodesics from $0$ (in fact exact geodesics, $c = 0$). -/
instance _root_.Real.instIsRoughlyGeodesicFromZero : IsRoughlyGeodesicFrom (0 : ℝ) :=
  ⟨0, isRoughlyGeodesicFromWith_zero_real⟩

private lemma real_gromovProduct_eq_min {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gromovProduct (0 : ℝ) a b = min a b := by
  simp only [gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring

/-- The sequence $n \mapsto (n : \mathbb{R})$ is Gromov-convergent in $\mathbb{R}$. -/
theorem isGromovSeq_nat_real : IsGromovSeq (0 : ℝ) (fun n : ℕ ↦ (n : ℝ)) := fun M ↦
  let ⟨N, hN⟩ := exists_nat_ge M
  ⟨N, fun m hm n hn ↦ by
    rw [real_gromovProduct_eq_min (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    exact le_min (hN.trans (Nat.cast_le.mpr hm)) (hN.trans (Nat.cast_le.mpr hn))⟩

/-- The sequence $n \mapsto -(n : \mathbb{R})$ is Gromov-convergent in $\mathbb{R}$. -/
theorem isGromovSeq_neg_nat_real : IsGromovSeq (0 : ℝ) (fun n : ℕ ↦ -(n : ℝ)) := fun M ↦
  let ⟨N, hN⟩ := exists_nat_ge M
  ⟨N, fun m hm n hn ↦ by
    have hgp : gromovProduct (0 : ℝ) (-(m : ℝ)) (-(n : ℝ)) = gromovProduct (0 : ℝ) m n := by
      simp [gromovProduct_eq, Real.dist_eq, sub_eq_add_neg, add_comm]
    rw [hgp, real_gromovProduct_eq_min (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    exact le_min (hN.trans (Nat.cast_le.mpr hm)) (hN.trans (Nat.cast_le.mpr hn))⟩

/-- The sequences $n \mapsto n$ and $n \mapsto -n$ are not Gromov-equivalent in $\mathbb{R}$. -/
theorem not_gromovSeqEquiv_nat_neg_nat_real :
    ¬ GromovSeqEquiv (0 : ℝ) (fun n : ℕ ↦ (n : ℝ)) (fun n : ℕ ↦ -(n : ℝ)) := fun h ↦ by
  obtain ⟨N, hN⟩ := h 1; have h0 := hN N le_rfl N le_rfl
  simp only [gromovProduct_eq, Real.dist_eq, zero_sub, abs_neg, sub_neg_eq_add, zero_add,
    Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + N)] at h0
  linarith

/-- The Gromov boundary of $\mathbb{R}$ has at least two distinct points. -/
theorem nontrivial_gromovBoundary_real : Nontrivial (GromovBoundary (0 : ℝ)) :=
  ⟨GromovBoundary.mk (fun n : ℕ ↦ (n : ℝ)) isGromovSeq_nat_real,
   GromovBoundary.mk (fun n : ℕ ↦ -(n : ℝ)) isGromovSeq_neg_nat_real,
   fun h ↦ not_gromovSeqEquiv_nat_neg_nat_real ((GromovBoundary.mk_eq_mk_iff _ _).mp h)⟩

/-- Negative witness for `Metric.IsBasepointHyperbolic`: $\mathbb{R} \times \mathbb{R}$ fails to be
basepoint-hyperbolic at every basepoint and every constant $\delta$. -/
theorem not_isBasepointHyperbolic_prod_real (o : ℝ × ℝ) (δ : ℝ) : ¬ IsBasepointHyperbolic o δ :=
  fun h ↦ not_isGromovHyperbolicWith_prod_real (2 * δ) h.isGromovHyperbolicWith

/-- Every bounded Gromov hyperbolic pseudometric space has an empty Gromov boundary. -/
theorem isEmpty_gromovBoundary_of_boundedSpace {X : Type*} [PseudoMetricSpace X]
    [BoundedSpace X] [IsGromovHyperbolic X] (o : X) : IsEmpty (GromovBoundary o) := ⟨fun ξ ↦ by
  obtain ⟨u, hu, rfl⟩ := ξ.exists_rep; obtain ⟨C, hC⟩ := boundedSpace_iff.mp ‹BoundedSpace X›
  obtain ⟨N, hN⟩ := hu (C + 1); have h1 := hN N le_rfl N le_rfl
  rw [gromovProduct_self] at h1; linarith [hC o (u N)]⟩

/-- On `Bool` equipped with any pseudometric structure, the Gromov boundary is empty. -/
theorem isEmpty_gromovBoundary_bool (m : PseudoMetricSpace Bool)
    (h : @IsGromovHyperbolic Bool m) : IsEmpty (@GromovBoundary Bool m false h) := by
  let _ : PseudoMetricSpace Bool := m
  have : BoundedSpace Bool := ⟨(@Set.Finite.isCompact Bool
    m.toUniformSpace.toTopologicalSpace _ Set.finite_univ).isBounded⟩
  exact isEmpty_gromovBoundary_of_boundedSpace false

/-- Explicit witness on `Bool` equipped with its `{0, 1}` discrete metric showing empty boundary. -/
theorem exists_metricSpace_bool_isEmpty_gromovBoundary :
    ∃ (m : MetricSpace Bool) (h : @IsGromovHyperbolic Bool m.toPseudoMetricSpace),
      IsEmpty (@GromovBoundary Bool m.toPseudoMetricSpace false h) := by
  let m : MetricSpace Bool := MetricSpace.induced (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    (fun a b hab ↦ by cases a <;> cases b <;> simp_all) inferInstance
  let _ : MetricSpace Bool := m
  have : BoundedSpace Bool := ⟨(@Set.Finite.isCompact Bool
    m.toUniformSpace.toTopologicalSpace _ Set.finite_univ).isBounded⟩
  have h : IsGromovHyperbolic Bool := isGromovHyperbolic_of_boundedSpace
  exact ⟨m, h, isEmpty_gromovBoundary_of_boundedSpace false⟩

private abbrev TruncatedRays : Type := Option {p : ℕ × ℕ // p.1 ≤ p.2}

private def trRay : TruncatedRays → ℕ | none => 0 | some p => p.val.1

private def trRad : TruncatedRays → ℝ | none => 0 | some p => (p.val.2 : ℝ) + 1

private lemma trRad_nonneg (x : TruncatedRays) : 0 ≤ trRad x := by
  cases x with | none => exact le_rfl | some p => exact add_nonneg (Nat.cast_nonneg _) zero_le_one

private noncomputable def trDist (x y : TruncatedRays) : ℝ :=
  if trRay x = trRay y then |trRad x - trRad y| else trRad x + trRad y

private lemma trDist_triangle (x y z : TruncatedRays) :
    trDist x z ≤ trDist x y + trDist y z := by
  have hx := trRad_nonneg x; have hy := trRad_nonneg y; have hz := trRad_nonneg z
  have hle : trDist x z ≤ trRad x + trRad z := by
    unfold trDist; split_ifs; exacts [abs_le.mpr ⟨by linarith, by linarith⟩, le_rfl]
  by_cases hxy : trRay x = trRay y <;> by_cases hyz : trRay y = trRay z
  · simp only [trDist, hxy, hyz, ↓reduceIte]; exact abs_sub_le _ _ _
  · simp only [trDist, hxy, hyz, ↓reduceIte]; linarith [le_abs_self (trRad x - trRad y)]
  · have hxz : trRay x ≠ trRay z := fun h ↦ hxy (h.trans hyz.symm)
    simp only [trDist, hyz, hxz, ↓reduceIte]; linarith [neg_le_abs (trRad y - trRad z)]
  · rw [show trDist x y = trRad x + trRad y by simp only [trDist, hxy, ↓reduceIte],
      show trDist y z = trRad y + trRad z by simp only [trDist, hyz, ↓reduceIte]]; linarith

private lemma trDist_eq_zero {x y : TruncatedRays} (h : trDist x y = 0) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some q =>
      unfold trDist at h; split_ifs at h <;> simp only [trRad, zero_sub, zero_add, abs_neg] at h
      · linarith [abs_eq_zero.mp h, Nat.cast_nonneg (α := ℝ) q.val.2]
      · linarith [Nat.cast_nonneg (α := ℝ) q.val.2]
  | some p => cases y with
    | none =>
      unfold trDist at h; split_ifs at h <;> simp only [trRad, sub_zero, add_zero] at h
      · linarith [abs_eq_zero.mp h, Nat.cast_nonneg (α := ℝ) p.val.2]
      · linarith [Nat.cast_nonneg (α := ℝ) p.val.2]
    | some q =>
      unfold trDist at h; split_ifs at h with hid
      · have hrad : (p.val.2 : ℝ) + 1 = (q.val.2 : ℝ) + 1 := sub_eq_zero.mp (abs_eq_zero.mp h)
        exact congrArg some (Subtype.ext (Prod.ext hid
          (Nat.cast_injective (by linarith : (p.val.2 : ℝ) = q.val.2))))
      · simp only [trRad] at h
        linarith [Nat.cast_nonneg (α := ℝ) p.val.2, Nat.cast_nonneg (α := ℝ) q.val.2]

@[instance_reducible]
private noncomputable def truncatedRaysMetricSpace : MetricSpace TruncatedRays where
  dist := trDist
  dist_self x := by simp [trDist]
  dist_comm x y := by
    unfold trDist; by_cases h : trRay x = trRay y
    · simp only [h, ↓reduceIte]; exact abs_sub_comm _ _
    · simp only [h, Ne.symm h, ↓reduceIte]; exact add_comm _ _
  dist_triangle := trDist_triangle
  eq_of_dist_eq_zero h := trDist_eq_zero h

/-- Sharpness counterexample: there exists a proper, $0$-hyperbolic metric space $(X, d)$ with
basepoint $o \in X$ that fails `IsRoughlyGeodesicFromWith o c` for every $c \in \mathbb{R}$, and
for which neither `GromovBoundary o` nor `GromovCompactification o` is sequentially compact. -/
theorem exists_properSpace_isGromovHyperbolicWith_zero_not_seqCompactSpace :
    ∃ (X : Type) (m : MetricSpace X) (h : @IsGromovHyperbolic X m.toPseudoMetricSpace) (o : X),
      @ProperSpace X m.toPseudoMetricSpace ∧
      @IsGromovHyperbolicWith 0 X m.toPseudoMetricSpace ∧
      (∀ c : ℝ, ¬ @IsRoughlyGeodesicFromWith X m.toPseudoMetricSpace o c) ∧
      ¬ @SeqCompactSpace (@GromovBoundary X m.toPseudoMetricSpace o h)
          (@instTopologicalSpaceGromovBoundary X m.toPseudoMetricSpace h o) ∧
      ¬ @SeqCompactSpace (@GromovCompactification X m.toPseudoMetricSpace h o)
          (@instTopologicalSpaceGromovCompactification X m.toPseudoMetricSpace h o) := by
  let _ : MetricSpace TruncatedRays := truncatedRaysMetricSpace
  have hdist_none : ∀ x : TruncatedRays, dist (none : TruncatedRays) x = trRad x := fun x ↦ by
    change trDist none x = trRad x; unfold trDist; split_ifs
    · rw [show trRad none = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg (trRad_nonneg x)]
    · rw [show trRad none = 0 from rfl, zero_add]
  have hgp_formula : ∀ a b : TruncatedRays, gromovProduct (none : TruncatedRays) a b =
      if trRay a = trRay b then min (trRad a) (trRad b) else 0 := fun a b ↦ by
    rw [gromovProduct_eq, hdist_none, hdist_none]
    change (trRad a + trRad b - trDist a b) / 2 = _; unfold trDist; split_ifs
    · rcases le_total (trRad a) (trRad b) with hab | hab
      · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hab), min_eq_right hab]; ring
    · ring
  have hbase : IsBasepointHyperbolic (none : TruncatedRays) 0 := ⟨le_rfl, fun x y z ↦ by
    rw [sub_zero, hgp_formula x y, hgp_formula y z, hgp_formula x z]
    split_ifs with hxy hyz hxz
    · exact le_min ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _))
    · exact absurd (hxy.trans hyz) hxz
    all_goals first
      | exact min_le_left _ _ | exact min_le_right _ _
      | exact (min_le_left _ _).trans (le_min (trRad_nonneg x) (trRad_nonneg z))
      | exact (min_le_right _ _).trans (le_min (trRad_nonneg x) (trRad_nonneg z))⟩
  have hhyp0 : IsGromovHyperbolicWith 0 TruncatedRays := by
    simpa only [mul_zero] using hbase.isGromovHyperbolicWith
  have hhyp : IsGromovHyperbolic TruncatedRays := hhyp0.isGromovHyperbolic
  have hproper : ProperSpace TruncatedRays := properSpace_of_finite_closedBall fun x r ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge (dist (none : TruncatedRays) x + max r 0)
    refine ((Set.finite_singleton none).union (Set.finite_range
      (fun a : {p : Fin (N + 1) × Fin (N + 1) // p.1.val ≤ p.2.val} ↦
        some ⟨(a.val.1.val, a.val.2.val), a.property⟩))).subset fun y hy ↦ ?_
    cases y with
    | none => exact Or.inl rfl
    | some p =>
      right
      have hy' : dist x (some p) ≤ r := by simpa [mem_closedBall, dist_comm] using hy
      have hd : (p.val.2 : ℝ) + 1 ≤ (N : ℝ) := by
        rw [← show dist (none : TruncatedRays) (some p) = (p.val.2 : ℝ) + 1 from hdist_none _]
        linarith [dist_triangle (none : TruncatedRays) x (some p), le_max_left r 0]
      have hlt2 : p.val.2 < N + 1 := Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
      exact ⟨⟨(⟨p.val.1, lt_of_le_of_lt p.property hlt2⟩, ⟨p.val.2, hlt2⟩), p.property⟩, rfl⟩
  have hnot_rg : ∀ c : ℝ, ¬ IsRoughlyGeodesicFromWith (none : TruncatedRays) c := fun c hc ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge (2 * c + 1)
    let x : TruncatedRays := some ⟨(k, k), le_rfl⟩
    obtain ⟨p, hp1, hp2⟩ := hc.2 x (c + 1) (by linarith [hc.1])
      (by rw [hdist_none]; change c + 1 ≤ (k : ℝ) + 1; linarith [hc.1])
    cases p with
    | none => rw [gromovProduct_self_left] at hp2; linarith
    | some q =>
      rw [hgp_formula] at hp2; rw [hdist_none] at hp1
      by_cases hqk : q.val.1 = k
      · have : (k : ℝ) ≤ q.val.2 := by exact_mod_cast (hqk ▸ q.property : k ≤ q.val.2)
        change (q.val.2 : ℝ) + 1 ≤ c + 1 + c at hp1; linarith
      · simp only [trRay, x, hqk, ↓reduceIte] at hp2; linarith
  let ray : ℕ → ℕ → TruncatedRays := fun k n ↦ some ⟨(k, k + n), Nat.le_add_right k n⟩
  have hray_seq : ∀ k : ℕ, IsGromovSeq (none : TruncatedRays) (ray k) := fun k M ↦
    let ⟨N, hN⟩ := exists_nat_ge M
    ⟨N, fun m hm n hn ↦ by
      rw [hgp_formula]; simp only [ray, trRay, trRad, ↓reduceIte]
      exact le_min (by push_cast; linarith [Nat.cast_le (α := ℝ).mpr hm])
        (by push_cast; linarith [Nat.cast_le (α := ℝ).mpr hn])⟩
  let ξ : ℕ → GromovBoundary (none : TruncatedRays) := fun k ↦ .mk (ray k) (hray_seq k)
  have hbgp_zero : ∀ {j k : ℕ}, j ≠ k →
      boundaryGromovProduct (none : TruncatedRays) (ξ j) (ξ k) = 0 := fun {j k} hjk ↦ by
    have hle := boundaryGromovProduct_le_seqPairLiminf_add hhyp0 (hray_seq j) (hray_seq k)
    have h0 : seqPairLiminf (none : TruncatedRays) (ray j) (ray k) = 0 := le_antisymm
      (iSup_le fun N ↦ (iInf_tail_le (N := N) le_rfl le_rfl).trans
        (by rw [hgp_formula]; simp [ray, trRay, hjk])) bot_le
    rw [h0, mul_zero, ENNReal.ofReal_zero, add_zero] at hle; exact le_antisymm hle bot_le
  have hnot_bd : ¬ SeqCompactSpace (GromovBoundary (none : TruncatedRays)) := fun hsc ↦ by
    obtain ⟨η, _, φ, hφ, hlim⟩ := hsc.isSeqCompact_univ (x := ξ) (fun _ ↦ Set.mem_univ _)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((ENNReal.tendsto_nhds_top_iff_nat.mp (tendsto_gromovBoundary_iff.mp hlim)) 1)
    have h1 : (1 : ℝ≥0∞) < boundaryGromovProduct (none : TruncatedRays) (ξ (φ N)) η := by
      simpa using hN N le_rfl
    have h2 : (1 : ℝ≥0∞) < boundaryGromovProduct (none : TruncatedRays) η (ξ (φ (N + 1))) := by
      rw [boundaryGromovProduct_comm]; simpa using hN (N + 1) (Nat.le_succ N)
    have htri := min_boundaryGromovProduct_le hhyp0 (none : TruncatedRays)
      (ξ (φ N)) η (ξ (φ (N + 1)))
    rw [hbgp_zero (hφ (Nat.lt_succ_self N)).ne, mul_zero, ENNReal.ofReal_zero, add_zero] at htri
    exact absurd (lt_of_lt_of_le (lt_min h1 h2) htri) (by simp)
  have hnot_comp : ¬ SeqCompactSpace (GromovCompactification (none : TruncatedRays)) := fun hsc ↦
    hnot_bd ⟨fun a _ ↦ by
      obtain ⟨z, _, φ, hφ, hlim⟩ := hsc.isSeqCompact_univ
        (x := GromovCompactification.inr (none : TruncatedRays) ∘ a) (fun _ ↦ Set.mem_univ _)
      obtain ⟨η, rfl⟩ := (isClosedEmbedding_inr (none : TruncatedRays)).isClosed_range
        |>.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ ⟨a (φ n), rfl⟩)
      exact ⟨η, Set.mem_univ _, φ, hφ,
        (isClosedEmbedding_inr (none : TruncatedRays)).isInducing.tendsto_nhds_iff.mpr hlim⟩⟩
  exact ⟨TruncatedRays, truncatedRaysMetricSpace, hhyp, none, hproper, hhyp0, hnot_rg,
    hnot_bd, hnot_comp⟩

end Examples

end Metric

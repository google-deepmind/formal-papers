module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.Defs
public import TauCeti.Topology.MetricSpace.Length

/-!
# The Metric Quasi-Tree of Spaces

Given metric spaces $(X_i)_{i \in \iota}$ equipped with a coarse projection family $\pi$,
a graph $G$ on $\iota$, and edge length $L$, this module constructs the Bestvina–Bromberg–Fujiwara
metric blowup `Metric.GraphQuasiTreeOfSpaces G π L` by attaching intervals $[0, L]$ along edges
of $G$, and specializes it to `Metric.QuasiTreeOfSpaces π K L` along `Metric.projectionGraph π K`.
It proves the induced `MetricSpace` structure, local isometry and universal path-metric lower bound
for piece inclusions, and isometric geodesic properties for attached edge curves.

## Main declarations

- `Metric.GraphQuasiTreeOfSpaces`, `Metric.GraphQuasiTreeOfSpaces.distFun`,
  `Metric.instDistGraphQuasiTreeOfSpaces`, `Metric.GraphQuasiTreeOfSpaces.metricSpace`:
  graph-parameterized metric blowup and `MetricSpace` instance.
- `Metric.QuasiTreeOfSpaces`, `Metric.QuasiTreeOfSpaces.distFun`,
  `Metric.instDistQuasiTreeOfSpaces`, `Metric.QuasiTreeOfSpaces.metricSpace`,
  `Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces`: metric blowup and `MetricSpace` instances.
- `Metric.QuasiTreeOfSpaces.pieceIncl`, `Metric.QuasiTreeOfSpaces.min_le_dist_pieceIncl`,
  `Metric.QuasiTreeOfSpaces.pieceIncl_dist_eq_of_le`,
  `Metric.QuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle`: piece inclusions, local isometry up to
  scale $2L$, and the universal path-metric lower bound.
- `Metric.QuasiTreeOfSpaces.edgeCurve`, `Metric.QuasiTreeOfSpaces.dist_edgeCurve_eq`,
  `Metric.QuasiTreeOfSpaces.dist_pieceIncl_edgeCurve_eq`,
  `Metric.QuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve`,
  `Metric.QuasiTreeOfSpaces.isGeodesicSegment_edgeCurve`: attached geodesic edge segments and point
  trichotomy.

## References

* Katrin Tent, *On universal‐homogeneous hyperbolic graphs and spaces and their isometry
  groups*, arXiv:2502.14813 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Metric

/-! ### Graph-Parameterized Metric Blowup -/

section GraphQuasiTreeOfSpaces
variable {ι : Type*} {X : ι → Type*}

private inductive PieceChain (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) :
    (Σ i, X i) → (Σ i, X i) → Type _
  | refl (u : Σ i, X i) : PieceChain G π u u
  | intra {i : ι} (p p' : X i) {v : Σ j, X j} (rest : PieceChain G π ⟨i, p'⟩ v) :
      PieceChain G π ⟨i, p⟩ v
  | jump {i j : ι} (hadj : G.Adj i j) {p : X i} (hp : p ∈ π i j)
      {q : X j} (hq : q ∈ π j i) {v : Σ k, X k} (rest : PieceChain G π ⟨j, q⟩ v) :
      PieceChain G π ⟨i, p⟩ v

private def PieceChain.append {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    {u v w : Σ i, X i} : PieceChain G π u v → PieceChain G π v w → PieceChain G π u w
  | .refl _, c₂ => c₂
  | .intra p p' rest, c₂ => .intra p p' (rest.append c₂)
  | .jump hadj hp hq rest, c₂ => .jump hadj hp hq (rest.append c₂)

private def PieceChain.symm {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    {u v : Σ i, X i} : PieceChain G π u v → PieceChain G π v u
  | .refl u => .refl u
  | .intra p p' rest => rest.symm.append (.intra p' p (.refl _))
  | .jump hadj hp hq rest => rest.symm.append (.jump hadj.symm hq hp (.refl _))

private lemma nonempty_pieceChain {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) (u v : Σ i, X i) : Nonempty (PieceChain G π u v) := by
  rcases u with ⟨i, p⟩; rcases v with ⟨j, q⟩; obtain ⟨w⟩ := hconn.preconnected i j
  induction w with
  | nil => exact ⟨.intra p q (.refl _)⟩
  | cons hadj _ ih =>
    obtain ⟨p₀, hp₀⟩ := hπ hadj.ne
    obtain ⟨q₀, hq₀⟩ := hπ hadj.ne.symm
    obtain ⟨rest⟩ := ih q₀ q
    exact ⟨.intra p p₀ (.jump hadj hp₀ hq₀ rest)⟩

private abbrev EdgePair (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) : Type _ :=
  {e : (Σ i, X i) × (Σ i, X i) //
    G.Adj e.1.1 e.2.1 ∧ e.1.2 ∈ π e.1.1 e.2.1 ∧ e.2.2 ∈ π e.2.1 e.1.1}

private def EdgePair.rev {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    (e : EdgePair G π) : EdgePair G π :=
  ⟨(e.val.2, e.val.1), e.property.1.symm, e.property.2.2, e.property.2.1⟩

private lemma EdgePair.rev_rev {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    (e : EdgePair G π) : e.rev.rev = e := rfl

private lemma EdgePair.rev_ne_self {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    (e : EdgePair G π) : e.rev ≠ e :=
  fun h ↦ e.property.1.ne (congrArg (fun d : EdgePair G π ↦ d.val.1.1) h).symm

private abbrev RawPoint (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ) : Type _ :=
  (Σ i, X i) ⊕ (EdgePair G π × Icc (0 : ℝ) L)

private inductive RawStep (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ) :
    RawPoint G π L → RawPoint G π L → Prop
  | attachSrc (e : EdgePair G π) (t : Icc (0 : ℝ) L) (ht : (t : ℝ) = 0) :
      RawStep G π L (.inr (e, t)) (.inl e.val.1)
  | attachTgt (e : EdgePair G π) (t : Icc (0 : ℝ) L) (ht : (t : ℝ) = L) :
      RawStep G π L (.inr (e, t)) (.inl e.val.2)
  | revEdge (e : EdgePair G π) (t s : Icc (0 : ℝ) L) (hts : (s : ℝ) = L - (t : ℝ)) :
      RawStep G π L (.inr (e, t)) (.inr (e.rev, s))

/-- Metric quasi-tree blowup `Metric.GraphQuasiTreeOfSpaces G π L` formed by attaching intervals
`[0, L]` to `Σ i, X i` along edges of `G : SimpleGraph ι` at projection sets `π i j`. -/
def GraphQuasiTreeOfSpaces (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ) : Type _ :=
  Quot (RawStep G π L)

private def mkRaw {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (x : RawPoint G π L) : GraphQuasiTreeOfSpaces G π L := Quot.mk (RawStep G π L) x

private lemma exists_mkRaw {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (z : GraphQuasiTreeOfSpaces G π L) : ∃ r : RawPoint G π L, mkRaw r = z :=
  Quot.inductionOn z fun r ↦ ⟨r, rfl⟩

private def rawAnchor {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} (L : ℝ)
    (x : RawPoint G π L) (a : Bool) : (Σ i, X i) × ℝ :=
  match x, a with
  | .inl u, _ => (u, 0) | .inr (e, t), false => (e.val.1, t) | .inr (e, t), true => (e.val.2, L - t)

private lemma rawAnchor_snd_nonneg {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (x : RawPoint G π L) (a : Bool) : 0 ≤ (rawAnchor L x a).2 := by
  rcases x with _ | ⟨_, t⟩; · exact le_rfl
  cases a <;> [exact t.property.1; exact sub_nonneg.mpr t.property.2]

private def SameUndirEdge {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} :
    RawPoint G π L → RawPoint G π L → Prop
  | .inr (e₁, _), .inr (e₂, _) => e₁ = e₂ ∨ e₁ = e₂.rev | _, _ => False

private lemma sameUndirEdge_symm {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    {x y : RawPoint G π L} (h : SameUndirEdge x y) : SameUndirEdge y x := by
  rcases x with _ | ⟨e₁, _⟩ <;> rcases y with _ | ⟨e₂, _⟩ <;> try exact h
  exact h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (by rw [h2, EdgePair.rev_rev]))

private lemma sameUndirEdge_trans {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    {x y z : RawPoint G π L} (hxy : SameUndirEdge x y) (hyz : SameUndirEdge y z) :
    SameUndirEdge x z := by
  rcases x with _ | ⟨e₁, _⟩ <;> rcases y with _ | ⟨e₂, _⟩ <;> rcases z with _ | ⟨e₃, _⟩ <;>
    try exact False.elim hxy
  · exact False.elim hyz
  · rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl <;>
      simp [SameUndirEdge, EdgePair.rev_rev]

private lemma quot_eq_anchor_of_snd_zero {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (x : RawPoint G π L) (a : Bool) (ha : (rawAnchor L x a).2 = 0) :
    Quot.mk (RawStep G π L) x = Quot.mk (RawStep G π L) (.inl (rawAnchor L x a).1) := by
  rcases x with _ | ⟨e, t⟩; · rfl
  cases a
  · exact Quot.sound (RawStep.attachSrc e t ha)
  · simp only [rawAnchor] at ha; exact Quot.sound (RawStep.attachTgt e t (by linarith))

/-- Canonical inclusion of the `i`-th metric piece `X i` into
`Metric.GraphQuasiTreeOfSpaces G π L`. -/
def GraphQuasiTreeOfSpaces.pieceIncl (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ)
    (i : ι) (p : X i) : GraphQuasiTreeOfSpaces G π L := mkRaw (.inl ⟨i, p⟩)

/-- Unit-interval parametrization `[0, 1] → GraphQuasiTreeOfSpaces G π L` of the attached edge of
length `L` from `p ∈ π i j` to `q ∈ π j i` along an edge `hadj : G.Adj i j`. -/
noncomputable def GraphQuasiTreeOfSpaces.edgeCurve {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    (L : ℝ) {i j : ι} (hadj : G.Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) (s : ℝ) : GraphQuasiTreeOfSpaces G π L := by
  classical
  exact if hL : 0 ≤ L then mkRaw (.inr (⟨(⟨i, p⟩, ⟨j, q⟩), hadj, hp, hq⟩,
    ⟨max 0 (min 1 s) * L, mul_nonneg (le_max_left 0 _) hL,
      mul_le_of_le_one_left hL (max_le zero_le_one (min_le_left 1 s))⟩))
  else pieceIncl G π L i p

private lemma gEdgeCurve_eq_mkRaw {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (hL : 0 ≤ L) {i j : ι} (hadj : G.Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    GraphQuasiTreeOfSpaces.edgeCurve L hadj hp hq s =
      mkRaw (.inr (⟨(⟨i, p⟩, ⟨j, q⟩), hadj, hp, hq⟩,
        ⟨s * L, mul_nonneg hs.1 hL, mul_le_of_le_one_left hL hs.2⟩)) := by
  have hs' : max 0 (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
  simp only [GraphQuasiTreeOfSpaces.edgeCurve, hL, ↓reduceDIte, hs']

/-- At parameter `0`, the attached edge curve starts at `pieceIncl G π L i p`. -/
@[simp] theorem GraphQuasiTreeOfSpaces.edgeCurve_zero {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} (hL : 0 ≤ L) {i j : ι} (hadj : G.Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    edgeCurve L hadj hp hq 0 = pieceIncl G π L i p := by
  rw [gEdgeCurve_eq_mkRaw hL hadj hp hq (left_mem_Icc.mpr zero_le_one)]
  exact Quot.sound (RawStep.attachSrc _ _ (by ring))

/-- At parameter `1`, the attached edge curve ends at `pieceIncl G π L j q`. -/
@[simp] theorem GraphQuasiTreeOfSpaces.edgeCurve_one {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} (hL : 0 ≤ L) {i j : ι} (hadj : G.Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    edgeCurve L hadj hp hq 1 = pieceIncl G π L j q := by
  rw [gEdgeCurve_eq_mkRaw hL hadj hp hq (right_mem_Icc.mpr zero_le_one)]
  exact Quot.sound (RawStep.attachTgt _ _ (by ring))

/-- Reversing the endpoints of `Metric.GraphQuasiTreeOfSpaces.edgeCurve` reparametrizes
$s \mapsto 1 - s$ on $[0, 1]$ when $0 \le L$. -/
theorem GraphQuasiTreeOfSpaces.edgeCurve_symm {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    {L : ℝ} (hL : 0 ≤ L) {i j : ι} (hadj : G.Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeCurve L hadj.symm hq hp s = edgeCurve L hadj hp hq (1 - s) := by
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  rw [gEdgeCurve_eq_mkRaw hL hadj.symm hq hp hs, gEdgeCurve_eq_mkRaw hL hadj hp hq hs']
  exact Quot.sound (RawStep.revEdge _ _ _ (by ring))

/-- Every point of `Metric.GraphQuasiTreeOfSpaces G π L` (with $0 \le L$) lies either in a piece
image `pieceIncl` or on an attached edge curve `edgeCurve` at some parameter $s \in [0, 1]$. -/
theorem GraphQuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} (hL : 0 ≤ L) (z : GraphQuasiTreeOfSpaces G π L) :
    (∃ (i : ι) (p : X i), z = pieceIncl G π L i p) ∨
      (∃ (i j : ι) (hadj : G.Adj i j)
        (p : X i) (hp : p ∈ π i j) (q : X j) (hq : q ∈ π j i)
        (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ z = edgeCurve L hadj hp hq s) := by
  obtain ⟨r, rfl⟩ := exists_mkRaw z
  rcases r with ⟨i, p⟩ | ⟨⟨⟨⟨i, p⟩, ⟨j, q⟩⟩, hadj, hp, hq⟩, t⟩
  · exact Or.inl ⟨i, p, rfl⟩
  · rcases eq_or_lt_of_le hL with rfl | hLpos
    · refine Or.inl ⟨i, p, ?_⟩
      exact Quot.sound (RawStep.attachSrc _ t (le_antisymm t.property.2 t.property.1))
    · have ht : (t : ℝ) / L ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg t.property.1 hL, (div_le_one hLpos).mpr t.property.2⟩
      refine Or.inr ⟨i, j, hadj, p, hp, q, hq, (t : ℝ) / L, ht, ?_⟩
      rw [gEdgeCurve_eq_mkRaw hL hadj hp hq ht]
      exact congrArg mkRaw (congrArg Sum.inr (Prod.ext (Subtype.ext rfl)
        (Subtype.ext (div_mul_cancel₀ (t : ℝ) hLpos.ne').symm)))

private lemma mkRaw_inr_eq_edgeCurve {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (hL : 0 < L) (e : EdgePair G π) (t : Icc (0 : ℝ) L) :
    mkRaw (.inr (e, t)) =
      GraphQuasiTreeOfSpaces.edgeCurve L e.property.1 e.property.2.1 e.property.2.2 ((t : ℝ) / L)
        := by
  have ht : (t : ℝ) / L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.property.1 hL.le, (div_le_one hL).mpr t.property.2⟩
  rw [gEdgeCurve_eq_mkRaw hL.le e.property.1 e.property.2.1 e.property.2.2 ht]
  exact congrArg mkRaw (congrArg Sum.inr (Prod.ext (Subtype.ext rfl)
    (Subtype.ext (div_mul_cancel₀ (t : ℝ) hL.ne').symm)))

/-- Normalized alternating piece-and-jump walk in `Metric.GraphQuasiTreeOfSpaces G π L`,
representing a finite sequence of intra-piece moves separated by attached edges of `G`. -/
inductive GraphQuasiTreeOfSpaces.WalkChain (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) :
    (Σ i, X i) → (Σ i, X i) → Type _
  | single {i : ι} (p q : X i) : WalkChain G π ⟨i, p⟩ ⟨i, q⟩
  | step {i j : ι} (p : X i) {a : X i} (ha : a ∈ π i j)
      (hadj : G.Adj i j) {b : X j} (hb : b ∈ π j i)
      {v : Σ k, X k} (rest : WalkChain G π ⟨j, b⟩ v) : WalkChain G π ⟨i, p⟩ v

private def GraphQuasiTreeOfSpaces.WalkChain.prependIntra {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {i : ι} (p : X i) {p' : X i} {v : Σ k, X k} :
    WalkChain G π ⟨i, p'⟩ v → WalkChain G π ⟨i, p⟩ v
  | .single _ q => .single p q
  | .step _ ha hadj hb rest => .step p ha hadj hb rest

private def PieceChain.toWalkChain {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    {u v : Σ i, X i} : PieceChain G π u v → GraphQuasiTreeOfSpaces.WalkChain G π u v
  | .refl ⟨_, p⟩ => .single p p
  | .intra p _ rest => rest.toWalkChain.prependIntra p
  | .jump hadj hp hq rest => .step _ hp hadj hq rest.toWalkChain

private def GraphQuasiTreeOfSpaces.WalkChain.toPieceChain {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {u v : Σ i, X i} :
    WalkChain G π u v → PieceChain G π u v
  | .single p q => .intra p q (.refl _)
  | .step p ha hadj hb rest => .intra p _ (.jump hadj ha hb rest.toPieceChain)

section GraphMetric
variable [∀ i, MetricSpace (X i)]

private def PieceChain.cost {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} (L : ℝ)
    {u v : Σ i, X i} : PieceChain G π u v → ℝ
  | .refl _ => 0
  | .intra p p' rest => dist p p' + rest.cost L
  | .jump _ _ _ rest => L + rest.cost L

private lemma PieceChain.cost_nonneg {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (hL : 0 ≤ L) {u v : Σ i, X i} (c : PieceChain G π u v) : 0 ≤ c.cost L := by
  induction c with
  | refl _ => exact le_rfl
  | intra p p' _ ih => simp only [PieceChain.cost]; linarith [dist_nonneg (x := p) (y := p')]
  | jump _ _ _ _ ih => simp only [PieceChain.cost]; linarith

private lemma PieceChain.cost_append {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} (L : ℝ)
    {u v w : Σ i, X i} (c₁ : PieceChain G π u v) (c₂ : PieceChain G π v w) :
    (c₁.append c₂).cost L = c₁.cost L + c₂.cost L := by
  induction c₁ with
  | refl _ => simp [PieceChain.append, PieceChain.cost]
  | intra _ _ _ ih => simp only [PieceChain.append, PieceChain.cost, ih]; ring
  | jump _ _ _ _ ih => simp only [PieceChain.append, PieceChain.cost, ih]; ring

private lemma PieceChain.cost_symm {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} (L : ℝ)
    {u v : Σ i, X i} (c : PieceChain G π u v) : c.symm.cost L = c.cost L := by
  induction c with
  | refl _ => rfl
  | intra p p' _ ih =>
    simp only [PieceChain.symm, PieceChain.cost_append, PieceChain.cost, ih, dist_comm p' p]; ring
  | jump _ _ _ _ ih =>
    simp only [PieceChain.symm, PieceChain.cost_append, PieceChain.cost, ih]; ring

private noncomputable def clampDist (L : ℝ) (i₀ : ι) (p₀ : X i₀) (u : Σ i, X i) : ℝ :=
  by classical exact if h : u.1 = i₀ then min (dist p₀ (h ▸ u.2)) (2 * L) else L

private lemma clampDist_same (L : ℝ) (i₀ : ι) (p₀ p : X i₀) :
    clampDist L i₀ p₀ ⟨i₀, p⟩ = min (dist p₀ p) (2 * L) := by simp [clampDist]

private lemma clampDist_ne (L : ℝ) (i₀ : ι) (p₀ : X i₀) {j : ι} (hj : j ≠ i₀) (q : X j) :
    clampDist L i₀ p₀ ⟨j, q⟩ = L := by simp [clampDist, hj]

private lemma clampDist_le_cost {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (hL : 0 ≤ L) (i₀ : ι) (p₀ : X i₀) {v : Σ i, X i} (c : PieceChain G π ⟨i₀, p₀⟩ v) :
    clampDist L i₀ p₀ v ≤ c.cost L := by
  suffices ∀ {u w : Σ i, X i} (d : PieceChain G π u w),
      clampDist L i₀ p₀ w ≤ clampDist L i₀ p₀ u + d.cost L by
    have h := this c; rw [clampDist_same, dist_self, min_eq_left (by linarith)] at h; linarith
  intro u w d; induction d with
  | refl _ => simp [PieceChain.cost]
  | @intra i p p' _ _ ih =>
    by_cases hi : i = i₀
    · subst hi; simp only [clampDist_same, PieceChain.cost] at ih ⊢
      rcases le_total (dist p₀ p) (2 * L) with hle | hge
      · rw [min_eq_left hle]; linarith [min_le_left (dist p₀ p') (2 * L), dist_triangle p₀ p p']
      · rw [min_eq_right hge]
        linarith [min_le_right (dist p₀ p') (2 * L), dist_nonneg (x := p) (y := p')]
    · simp only [clampDist_ne L i₀ p₀ hi, PieceChain.cost] at ih ⊢
      linarith [dist_nonneg (x := p) (y := p')]
  | @jump i j hadj p _ q _ _ _ ih =>
    by_cases hi : i = i₀
    · subst hi
      simp only [clampDist_same, clampDist_ne L i p₀ hadj.ne.symm, PieceChain.cost] at ih ⊢
      linarith [le_min (dist_nonneg (x := p₀) (y := p)) (by linarith : (0 : ℝ) ≤ 2 * L)]
    · by_cases hj : j = i₀
      · subst hj; simp only [clampDist_ne L j p₀ hi, clampDist_same, PieceChain.cost] at ih ⊢
        linarith [min_le_right (dist p₀ q) (2 * L)]
      · simp only [clampDist_ne L i₀ p₀ hi, clampDist_ne L i₀ p₀ hj, PieceChain.cost] at ih ⊢
        linarith

private def pieceCostSet (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ)
    (u v : Σ i, X i) : Set ℝ :=
  {r : ℝ | ∃ c : PieceChain G π u v, c.cost L = r}

private noncomputable def pieceDist (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ)
    (u v : Σ i, X i) : ℝ := sInf (pieceCostSet G π L u v)

section PieceDistLemmas
variable {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}

private lemma bddBelow_pieceCostSet (hL : 0 ≤ L) (u v : Σ i, X i) :
    BddBelow (pieceCostSet G π L u v) := ⟨0, fun _ ⟨c, hc⟩ ↦ hc ▸ c.cost_nonneg hL⟩

private lemma pieceDist_nonneg (hL : 0 ≤ L) (u v : Σ i, X i) : 0 ≤ pieceDist G π L u v :=
  Real.sInf_nonneg fun _ ⟨c, hc⟩ ↦ hc ▸ c.cost_nonneg hL

private lemma pieceDist_self (hL : 0 ≤ L) (u : Σ i, X i) : pieceDist G π L u u = 0 :=
  le_antisymm (csInf_le (bddBelow_pieceCostSet hL u u) ⟨.refl u, rfl⟩) (pieceDist_nonneg hL u u)

private lemma pieceDist_comm (u v : Σ i, X i) : pieceDist G π L u v = pieceDist G π L v u := by
  have hset : pieceCostSet G π L u v = pieceCostSet G π L v u := Set.ext fun _ ↦
    ⟨fun ⟨c, hc⟩ ↦ ⟨c.symm, c.cost_symm L ▸ hc⟩, fun ⟨c, hc⟩ ↦ ⟨c.symm, c.cost_symm L ▸ hc⟩⟩
  rw [pieceDist, pieceDist, hset]

private lemma pieceDist_le_dist (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    pieceDist G π L ⟨i, p⟩ ⟨i, p'⟩ ≤ dist p p' :=
  csInf_le (bddBelow_pieceCostSet hL _ _) ⟨.intra p p' (.refl _), by simp [PieceChain.cost]⟩

private lemma min_le_pieceDist (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    min (dist p p') (2 * L) ≤ pieceDist G π L ⟨i, p⟩ ⟨i, p'⟩ :=
  le_csInf ⟨dist p p', .intra p p' (.refl _), by simp [PieceChain.cost]⟩ fun _ ⟨c, hr⟩ ↦ by
    simpa [← hr, clampDist_same] using clampDist_le_cost hL i p c

private lemma pieceDist_eq_of_adj (hL : 0 ≤ L) {i j : ι} (hadj : G.Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    pieceDist G π L ⟨i, p⟩ ⟨j, q⟩ = L :=
  le_antisymm
    (csInf_le (bddBelow_pieceCostSet hL _ _)
      ⟨.jump hadj hp hq (.refl _), by simp [PieceChain.cost]⟩)
    (le_csInf ⟨L, .jump hadj hp hq (.refl _), by simp [PieceChain.cost]⟩ fun _ ⟨c, hr⟩ ↦ by
      simpa [← hr, clampDist_ne L i p hadj.ne.symm q] using clampDist_le_cost hL i p c)

private lemma pieceDist_jump_le (hL : 0 ≤ L) {i j : ι} (hadj : G.Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) (w : Σ k, X k) :
    pieceDist G π L ⟨i, p⟩ w ≤ L + pieceDist G π L ⟨j, q⟩ w := by
  by_cases hne : (pieceCostSet G π L ⟨j, q⟩ w).Nonempty
  · have hle : pieceDist G π L ⟨i, p⟩ w - L ≤ pieceDist G π L ⟨j, q⟩ w :=
      le_csInf hne fun _ ⟨c, hr⟩ ↦ hr ▸ sub_le_iff_le_add'.mpr
        (csInf_le (bddBelow_pieceCostSet hL ⟨i, p⟩ w) ⟨.jump hadj hp hq c, rfl⟩)
    linarith
  · have hne' : ¬ (pieceCostSet G π L ⟨i, p⟩ w).Nonempty := fun ⟨_, c, _⟩ ↦
      hne ⟨L + c.cost L, .jump hadj.symm hq hp c, rfl⟩
    rw [not_nonempty_iff_eq_empty] at hne hne'; simp [pieceDist, hne, hne', hL]

private lemma pieceDist_triangle (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) (hL : 0 ≤ L) (u v w : Σ i, X i) :
    pieceDist G π L u w ≤ pieceDist G π L u v + pieceDist G π L v w := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨c₁⟩ := nonempty_pieceChain hπ hconn u v; obtain ⟨c₂⟩ := nonempty_pieceChain hπ hconn v w
  obtain ⟨_, ⟨d₁, rfl⟩, hd₁⟩ := exists_lt_of_csInf_lt (s := pieceCostSet G π L u v)
    ⟨c₁.cost L, c₁, rfl⟩ (by linarith : pieceDist G π L u v < pieceDist G π L u v + ε / 2)
  obtain ⟨_, ⟨d₂, rfl⟩, hd₂⟩ := exists_lt_of_csInf_lt (s := pieceCostSet G π L v w)
    ⟨c₂.cost L, c₂, rfl⟩ (by linarith : pieceDist G π L v w < pieceDist G π L v w + ε / 2)
  have hle : pieceDist G π L u w ≤ (d₁.append d₂).cost L :=
    csInf_le (bddBelow_pieceCostSet hL u w) ⟨d₁.append d₂, rfl⟩
  rw [d₁.cost_append] at hle; linarith

private lemma le_pieceDist_of_ne (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) (hL : 0 ≤ L) {i j : ι} (hij : i ≠ j)
    (p : X i) (q : X j) : L ≤ pieceDist G π L ⟨i, p⟩ ⟨j, q⟩ := by
  obtain ⟨c₀⟩ := nonempty_pieceChain hπ hconn ⟨i, p⟩ ⟨j, q⟩
  exact le_csInf ⟨c₀.cost L, c₀, rfl⟩ fun _ ⟨c, hr⟩ ↦ by
    simpa [← hr, clampDist_ne L i p hij.symm q] using clampDist_le_cost hL i p c

private lemma eq_of_pieceDist_eq_zero (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) (hL : 0 < L) {u v : Σ i, X i}
    (hd : pieceDist G π L u v = 0) : u = v := by
  rcases u with ⟨i, p⟩; rcases v with ⟨j, q⟩
  obtain rfl : i = j := by by_contra hne; linarith [le_pieceDist_of_ne hπ hconn hL.le hne p q]
  have hpq : dist p q ≤ 0 :=
    (min_le_iff.mp (hd ▸ min_le_pieceDist hL.le i p q)).elim id fun h ↦ by linarith
  exact congrArg (Sigma.mk i) (eq_of_dist_eq_zero (le_antisymm hpq dist_nonneg))

private lemma pieceDist_edgePair (hL : 0 ≤ L) (e : EdgePair G π) :
    pieceDist G π L e.val.1 e.val.2 = L :=
  pieceDist_eq_of_adj hL e.property.1 e.property.2.1 e.property.2.2

private lemma pieceDist_edgePair_symm (hL : 0 ≤ L) (e : EdgePair G π) :
    pieceDist G π L e.val.2 e.val.1 = L := by
  rw [pieceDist_comm, pieceDist_edgePair hL e]
end PieceDistLemmas

section RawMetric
variable {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}

private lemma pieceDist_rawAnchor_le (hL : 0 ≤ L) (x : RawPoint G π L) (a b : Bool) :
    pieceDist G π L (rawAnchor L x a).1 (rawAnchor L x b).1 ≤
      (rawAnchor L x a).2 + (rawAnchor L x b).2 := by
  rcases x with u | ⟨e, t⟩; · simp [rawAnchor, pieceDist_self hL]
  cases a <;> cases b <;>
    simp only [rawAnchor, pieceDist_self hL, pieceDist_edgePair hL e,
      pieceDist_edgePair_symm hL e] <;> linarith [t.property.1, t.property.2]

private noncomputable def bridgeBranch (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ)
    (x y : RawPoint G π L) (a b : Bool) : ℝ :=
  (rawAnchor L x a).2 + pieceDist G π L (rawAnchor L x a).1 (rawAnchor L y b).1 +
    (rawAnchor L y b).2

private noncomputable def bridgeDist (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ)
    (x y : RawPoint G π L) : ℝ :=
  min (min (bridgeBranch G π L x y false false) (bridgeBranch G π L x y false true))
      (min (bridgeBranch G π L x y true false) (bridgeBranch G π L x y true true))

private lemma bridgeDist_le_branch (x y : RawPoint G π L) (a b : Bool) :
    bridgeDist G π L x y ≤ bridgeBranch G π L x y a b := by
  cases a <;> cases b <;> first
    | exact (min_le_left _ _).trans (min_le_left _ _)
    | exact (min_le_left _ _).trans (min_le_right _ _)
    | exact (min_le_right _ _).trans (min_le_left _ _)
    | exact (min_le_right _ _).trans (min_le_right _ _)

private lemma exists_branch_eq_bridgeDist (x y : RawPoint G π L) :
    ∃ a b : Bool, bridgeDist G π L x y = bridgeBranch G π L x y a b := by
  rcases min_choice (min (bridgeBranch G π L x y false false) (bridgeBranch G π L x y false true))
      (min (bridgeBranch G π L x y true false) (bridgeBranch G π L x y true true)) with h1 | h2
  · rcases min_choice (bridgeBranch G π L x y false false) (bridgeBranch G π L x y false true) with
      h11 | h12 <;> [exact ⟨false, false, by rw [bridgeDist, h1, h11]⟩;
      exact ⟨false, true, by rw [bridgeDist, h1, h12]⟩]
  · rcases min_choice (bridgeBranch G π L x y true false) (bridgeBranch G π L x y true true) with
      h21 | h22 <;> [exact ⟨true, false, by rw [bridgeDist, h2, h21]⟩;
      exact ⟨true, true, by rw [bridgeDist, h2, h22]⟩]

private lemma le_bridgeDist_iff {x y : RawPoint G π L} {c : ℝ} :
    c ≤ bridgeDist G π L x y ↔ ∀ a b : Bool, c ≤ bridgeBranch G π L x y a b :=
  ⟨fun h a b ↦ h.trans (bridgeDist_le_branch x y a b),
    fun h ↦ let ⟨a, b, hab⟩ := exists_branch_eq_bridgeDist x y; hab ▸ h a b⟩

private lemma bridgeDist_comm (x y : RawPoint G π L) :
    bridgeDist G π L x y = bridgeDist G π L y x := by
  have hbr (a b : Bool) : bridgeBranch G π L x y a b = bridgeBranch G π L y x b a := by
    simp only [bridgeBranch, pieceDist_comm (u := (rawAnchor L x a).1)]; ring
  exact le_antisymm (le_bridgeDist_iff.mpr fun a b ↦ hbr b a ▸ bridgeDist_le_branch x y b a)
    (le_bridgeDist_iff.mpr fun a b ↦ hbr a b ▸ bridgeDist_le_branch y x b a)

private noncomputable def rawDist (G : SimpleGraph ι) (π : ∀ i : ι, ι → Set (X i)) (L : ℝ)
    (x y : RawPoint G π L) : ℝ :=
  match x, y with
  | .inr (e₁, s), .inr (e₂, t) => by
      classical exact if e₁ = e₂ then |(s : ℝ) - (t : ℝ)|
        else if e₁ = e₂.rev then |(s : ℝ) - (L - (t : ℝ))|
        else bridgeDist G π L (.inr (e₁, s)) (.inr (e₂, t))
  | x, y => bridgeDist G π L x y

private lemma rawDist_comm (x y : RawPoint G π L) : rawDist G π L x y = rawDist G π L y x := by
  rcases x with u | ⟨e₁, s⟩ <;> rcases y with v | ⟨e₂, t⟩ <;> try exact bridgeDist_comm _ _
  classical simp only [rawDist]
  by_cases h1 : e₁ = e₂; · subst h1; simp only [↓reduceIte]; exact abs_sub_comm _ _
  by_cases h2 : e₁ = e₂.rev
  · subst h2; simp only [e₂.rev_ne_self, Ne.symm e₂.rev_ne_self, EdgePair.rev_rev, ↓reduceIte]
    congr 1; ring
  · have h2' : e₂ ≠ e₁.rev := fun h ↦ h2 (by rw [h, EdgePair.rev_rev])
    simp only [h1, Ne.symm h1, h2, h2', ↓reduceIte]; exact bridgeDist_comm _ _

private lemma bridgeDist_rev_left (e : EdgePair G π) (t s : Icc (0 : ℝ) L)
    (hts : (s : ℝ) = L - (t : ℝ)) (z : RawPoint G π L) :
    bridgeDist G π L (.inr (e, t)) z = bridgeDist G π L (.inr (e.rev, s)) z := by
  have hbr (a b : Bool) :
      bridgeBranch G π L (.inr (e.rev, s)) z a b = bridgeBranch G π L (.inr (e, t)) z (!a) b := by
    cases a <;> simp [bridgeBranch, rawAnchor, EdgePair.rev, hts]
  refine le_antisymm (le_bridgeDist_iff.mpr fun a b ↦ ?_) (le_bridgeDist_iff.mpr fun a b ↦ ?_)
  · rw [hbr a b]; exact bridgeDist_le_branch _ z (!a) b
  · simpa [hbr (!a) b] using bridgeDist_le_branch (.inr (e.rev, s)) z (!a) b

private lemma rawDist_le_bridgeDist (hL : 0 ≤ L) (x y : RawPoint G π L) :
    rawDist G π L x y ≤ bridgeDist G π L x y := by
  rcases x with u | ⟨e₁, s⟩ <;> rcases y with v | ⟨e₂, t⟩ <;> try exact le_rfl
  classical
  have hsame (d : EdgePair G π) (p q : Icc (0 : ℝ) L) :
      |(p : ℝ) - (q : ℝ)| ≤ bridgeDist G π L (.inr (d, p)) (.inr (d, q)) := by
    refine le_bridgeDist_iff.mpr fun a b ↦ ?_
    cases a <;> cases b <;>
      simp only [bridgeBranch, rawAnchor, pieceDist_self hL, pieceDist_edgePair hL d,
        pieceDist_edgePair_symm hL d] <;>
      exact abs_sub_le_iff.mpr ⟨by linarith [p.property.1, p.property.2, q.property.1,
        q.property.2],
        by linarith [p.property.1, p.property.2, q.property.1, q.property.2]⟩
  simp only [rawDist]; split_ifs with h1 h2
  · exact h1 ▸ hsame e₁ s t
  · subst h2
    let t' : Icc (0 : ℝ) L := ⟨L - (t : ℝ), sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩
    rw [bridgeDist_comm, bridgeDist_rev_left e₂ t t' rfl, bridgeDist_comm]; exact hsame e₂.rev s t'
  · exact le_rfl

private lemma rawDist_revEdge_left (e : EdgePair G π) (t s : Icc (0 : ℝ) L)
    (hts : (s : ℝ) = L - (t : ℝ)) (z : RawPoint G π L) :
    rawDist G π L (.inr (e, t)) z = rawDist G π L (.inr (e.rev, s)) z := by
  rcases z with w | ⟨e₂, u⟩; · exact bridgeDist_rev_left e t s hts (.inl w)
  classical simp only [rawDist]
  by_cases h1 : e = e₂
  · subst h1; simp only [e.rev_ne_self, ↓reduceIte, hts]; rw [← abs_neg]; congr 1; ring
  · by_cases h2 : e = e₂.rev
    · subst h2; simp only [e₂.rev_ne_self, EdgePair.rev_rev, ↓reduceIte, hts]
      rw [← abs_neg]; congr 1; ring
    · have hne1 : e.rev ≠ e₂ := fun h ↦ h2 (by rw [← h, EdgePair.rev_rev])
      have hne2 : e.rev ≠ e₂.rev := fun h ↦ h1 (by
        simpa [EdgePair.rev_rev] using congrArg EdgePair.rev h)
      simp only [h1, h2, hne1, hne2, ↓reduceIte]; exact bridgeDist_rev_left e t s hts (.inr (e₂, u))

private lemma rawDist_attachSrc_left (e : EdgePair G π) (t : Icc (0 : ℝ) L)
    (ht : (t : ℝ) = 0) (z : RawPoint G π L) :
    rawDist G π L (.inr (e, t)) z = rawDist G π L (.inl e.val.1) z := by
  have hL : 0 ≤ L := t.property.1.trans t.property.2
  have hbr_eq (y : RawPoint G π L) :
      bridgeDist G π L (.inr (e, t)) y = bridgeDist G π L (.inl e.val.1) y := by
    refine le_antisymm (le_bridgeDist_iff.mpr fun a b ↦ ?_) (le_bridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [bridgeBranch, rawAnchor, ht] using bridgeDist_le_branch (.inr (e, t)) y false b
    · cases a
      · simpa [bridgeBranch, rawAnchor, ht] using bridgeDist_le_branch (.inl e.val.1) y false b
      · have hstep :=
        pieceDist_jump_le hL e.property.1 e.property.2.1 e.property.2.2 (rawAnchor L y b).1
        have hbase := bridgeDist_le_branch (.inl e.val.1) y false b
        dsimp only [bridgeBranch, rawAnchor] at hstep hbase ⊢; linarith [ht]
  have hsrc (d : EdgePair G π) (v : Icc (0 : ℝ) L) :
      bridgeDist G π L (.inl d.val.1) (.inr (d, v)) = (v : ℝ) := by
    refine le_antisymm ?_ (le_bridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [bridgeBranch, rawAnchor, pieceDist_self hL] using
        bridgeDist_le_branch (.inl d.val.1) (.inr (d, v)) false false
    · cases a <;> cases b <;>
        simp only [bridgeBranch, rawAnchor, pieceDist_self hL, pieceDist_edgePair hL d] <;>
        linarith [v.property.2]
  rcases z with w | ⟨e₂, u⟩; · exact hbr_eq (.inl w)
  classical simp only [rawDist]; split_ifs with h1 h2
  · subst h1; rw [ht, zero_sub, abs_neg, abs_of_nonneg u.property.1, hsrc e u]
  · subst h2
    let u' : Icc (0 : ℝ) L := ⟨L - (u : ℝ), sub_nonneg.mpr u.property.2, sub_le_self _ u.property.1⟩
    rw [ht, zero_sub, abs_neg, abs_of_nonneg u'.property.1, bridgeDist_comm,
      bridgeDist_rev_left e₂ u u' rfl, bridgeDist_comm, hsrc e₂.rev u']
  · exact hbr_eq (.inr (e₂, u))

private lemma rawDist_step_left {a b : RawPoint G π L} (hs : RawStep G π L a b)
    (z : RawPoint G π L) : rawDist G π L a z = rawDist G π L b z := by
  rcases hs with ⟨e, t, ht⟩ | ⟨e, t, ht⟩ | ⟨e, t, s, hts⟩
  · exact rawDist_attachSrc_left e t ht z
  · let z0 : Icc (0 : ℝ) L := ⟨0, le_rfl, t.property.1.trans t.property.2⟩
    exact (rawDist_revEdge_left e t z0 (by simp [z0, ht]) z).trans
      (rawDist_attachSrc_left e.rev z0 rfl z)
  · exact rawDist_revEdge_left e t s hts z

private lemma rawDist_step_right {a b : RawPoint G π L} (hs : RawStep G π L a b)
    (z : RawPoint G π L) : rawDist G π L z a = rawDist G π L z b := by
  rw [rawDist_comm z a, rawDist_step_left hs z, rawDist_comm b z]
end RawMetric

/-- Underlying distance function on `Metric.GraphQuasiTreeOfSpaces G π L` lifted from piece chains
and `[0, L]` edge bridges. -/
noncomputable def GraphQuasiTreeOfSpaces.distFun (G : SimpleGraph ι)
    (π : ∀ i : ι, ι → Set (X i)) (L : ℝ) :
    GraphQuasiTreeOfSpaces G π L → GraphQuasiTreeOfSpaces G π L → ℝ :=
  Quot.lift (fun x ↦ Quot.lift (rawDist G π L x) (fun _ _ hs ↦ rawDist_step_right hs x))
    (fun _ _ hs ↦ funext fun y ↦ Quot.inductionOn y fun z ↦ rawDist_step_left hs z)

/-- Canonical `Dist` instance on `Metric.GraphQuasiTreeOfSpaces G π L`. -/
noncomputable instance instDistGraphQuasiTreeOfSpaces (G : SimpleGraph ι)
    (π : ∀ i : ι, ι → Set (X i)) (L : ℝ) : Dist (GraphQuasiTreeOfSpaces G π L) where
  dist := GraphQuasiTreeOfSpaces.distFun G π L

/-- Definitional characterization of `dist` on `Metric.GraphQuasiTreeOfSpaces G π L` in terms of
`distFun`. -/
theorem GraphQuasiTreeOfSpaces.dist_eq_distFun {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    {L : ℝ} (x y : GraphQuasiTreeOfSpaces G π L) : dist x y = distFun G π L x y := rfl

private lemma dist_mkRaw {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (x y : RawPoint G π L) : dist (mkRaw x) (mkRaw y) = rawDist G π L x y := rfl

section MetricProofs
variable {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}

private lemma rawDist_self (hL : 0 ≤ L) (x : RawPoint G π L) : rawDist G π L x x = 0 := by
  rcases x with u | ⟨e, s⟩
  · refine le_antisymm ?_ (le_bridgeDist_iff.mpr fun a b ↦ ?_)
    · simpa [rawDist, bridgeBranch, rawAnchor, pieceDist_self hL] using
        bridgeDist_le_branch (G := G) (π := π) (L := L) (.inl u) (.inl u) false false
    · simp [bridgeBranch, rawAnchor, pieceDist_self hL]
  · classical simp [rawDist]

private lemma bridgeDist_triangle (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) (hL : 0 ≤ L) (x y z : RawPoint G π L) :
    bridgeDist G π L x z ≤ bridgeDist G π L x y + bridgeDist G π L y z := by
  obtain ⟨a, c₁, hxy⟩ := exists_branch_eq_bridgeDist x y
  obtain ⟨c₂, b, hyz⟩ := exists_branch_eq_bridgeDist y z; rw [hxy, hyz]
  have hmid := pieceDist_rawAnchor_le hL y c₁ c₂
  have htri1 := pieceDist_triangle hπ hconn hL (rawAnchor L x a).1
    (rawAnchor L y c₁).1 (rawAnchor L z b).1
  have htri2 := pieceDist_triangle hπ hconn hL (rawAnchor L y c₁).1
    (rawAnchor L y c₂).1 (rawAnchor L z b).1
  have hbr := bridgeDist_le_branch x z a b; simp only [bridgeBranch] at hbr ⊢; linarith

private lemma rawDist_eq_bridgeDist_of_not_same {x y : RawPoint G π L} (h : ¬ SameUndirEdge x y) :
    rawDist G π L x y = bridgeDist G π L x y := by
  rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try rfl
  classical simp [rawDist, show e₁ ≠ e₂ from fun heq ↦ h (Or.inl heq),
    show e₁ ≠ e₂.rev from fun heq ↦ h (Or.inr heq)]

private lemma bridgeDist_le_same_add_bridge {x y : RawPoint G π L} (hxy : SameUndirEdge x y)
    (z : RawPoint G π L) :
    bridgeDist G π L x z ≤ rawDist G π L x y + bridgeDist G π L y z := by
  rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try exact False.elim hxy
  obtain ⟨c, b, hyz⟩ := exists_branch_eq_bridgeDist (.inr (e₂, t)) z; rw [hyz]; classical
  rcases hxy with rfl | rfl
  · simp only [rawDist, ↓reduceIte]; have hbr := bridgeDist_le_branch (.inr (e₁, s)) z c b
    cases c <;> simp only [bridgeBranch, rawAnchor] at hbr ⊢ <;>
      linarith [le_abs_self ((s : ℝ) - (t : ℝ)), neg_le_abs ((s : ℝ) - (t : ℝ))]
  · simp only [rawDist, e₂.rev_ne_self, ↓reduceIte]
    have hbr := bridgeDist_le_branch (.inr (e₂.rev, s)) z (!c) b
    cases c <;> simp only [bridgeBranch, rawAnchor, EdgePair.rev, Bool.not_false,
      Bool.not_true] at hbr ⊢ <;>
      linarith [le_abs_self ((s : ℝ) - (L - (t : ℝ))), neg_le_abs ((s : ℝ) - (L - (t : ℝ)))]

private lemma rawDist_triangle (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) (hL : 0 ≤ L) (x y z : RawPoint G π L) :
    rawDist G π L x z ≤ rawDist G π L x y + rawDist G π L y z := by
  by_cases hxy : SameUndirEdge x y <;> by_cases hyz : SameUndirEdge y z
  · rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> rcases z with _ | ⟨e₃, u⟩ <;>
      try exact False.elim hxy
    · exact False.elim hyz
    · classical
      rcases hxy with rfl | rfl <;> rcases hyz with rfl | rfl
      · simp only [rawDist, ↓reduceIte]; exact abs_sub_le (s : ℝ) (t : ℝ) (u : ℝ)
      · simp only [rawDist, e₃.rev_ne_self, ↓reduceIte]; exact abs_sub_le (s : ℝ) (t : ℝ) (L - u)
      · simp only [rawDist, e₂.rev_ne_self, ↓reduceIte]
        have htri := abs_sub_le (s : ℝ) (L - (t : ℝ)) (L - (u : ℝ))
        rwa [show (L - (t : ℝ)) - (L - (u : ℝ)) = -((t : ℝ) - (u : ℝ)) by ring, abs_neg] at htri
      · simp only [rawDist, e₃.rev_ne_self, Ne.symm e₃.rev_ne_self, EdgePair.rev_rev, ↓reduceIte]
        have htri := abs_sub_le (s : ℝ) (L - (t : ℝ)) (u : ℝ)
        rwa [show (L - (t : ℝ)) - (u : ℝ) = -((t : ℝ) - (L - (u : ℝ))) by ring, abs_neg] at htri
  · have hxz : ¬ SameUndirEdge x z := fun h ↦ hyz (sameUndirEdge_trans (sameUndirEdge_symm hxy) h)
    rw [rawDist_eq_bridgeDist_of_not_same hxz, rawDist_eq_bridgeDist_of_not_same hyz]
    exact bridgeDist_le_same_add_bridge hxy z
  · have hxz : ¬ SameUndirEdge x z := fun h ↦ hxy (sameUndirEdge_trans h (sameUndirEdge_symm hyz))
    rw [rawDist_comm x z, rawDist_comm x y, rawDist_comm y z,
      rawDist_eq_bridgeDist_of_not_same (mt sameUndirEdge_symm hxz),
      rawDist_eq_bridgeDist_of_not_same (mt sameUndirEdge_symm hxy)]
    exact (bridgeDist_le_same_add_bridge (sameUndirEdge_symm hyz) x).trans_eq (add_comm _ _)
  · rw [rawDist_eq_bridgeDist_of_not_same hxy, rawDist_eq_bridgeDist_of_not_same hyz]
    exact (rawDist_le_bridgeDist hL x z).trans (bridgeDist_triangle hπ hconn hL x y z)

private lemma quot_eq_of_rawDist_eq_zero (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) (hL : 0 < L) {x y : RawPoint G π L}
    (hd : rawDist G π L x y = 0) : Quot.mk (RawStep G π L) x = Quot.mk (RawStep G π L) y := by
  by_cases hsame : SameUndirEdge x y
  · rcases x with _ | ⟨e₁, s⟩ <;> rcases y with _ | ⟨e₂, t⟩ <;> try exact False.elim hsame
    classical
    rcases hsame with rfl | rfl
    · simp only [rawDist, ↓reduceIte, abs_eq_zero, sub_eq_zero] at hd; rw [Subtype.ext hd]
    · simp only [rawDist, e₂.rev_ne_self, ↓reduceIte, abs_eq_zero, sub_eq_zero] at hd
      exact (Quot.sound (RawStep.revEdge e₂ t s hd)).symm
  · rw [rawDist_eq_bridgeDist_of_not_same hsame] at hd
    obtain ⟨a, b, hab⟩ := exists_branch_eq_bridgeDist x y
    rw [hab] at hd; simp only [bridgeBranch] at hd
    have hx0 := rawAnchor_snd_nonneg x a; have hy0 := rawAnchor_snd_nonneg y b
    have hp0 := pieceDist_nonneg hL.le (G := G) (π := π) (rawAnchor L x a).1 (rawAnchor L y b).1
    have heq := eq_of_pieceDist_eq_zero hπ hconn hL
      (u := (rawAnchor L x a).1) (v := (rawAnchor L y b).1) (by linarith)
    rw [quot_eq_anchor_of_snd_zero x a (by linarith),
      quot_eq_anchor_of_snd_zero y b (by linarith), heq]
end MetricProofs

/-- Metric space structure on `Metric.GraphQuasiTreeOfSpaces G π L`. -/
@[expose, instance_reducible] noncomputable def GraphQuasiTreeOfSpaces.metricSpace
    {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) {L : ℝ} (hL : 0 < L) :
    MetricSpace (GraphQuasiTreeOfSpaces G π L) where
  dist_self x := by exact Quot.inductionOn x fun r ↦ rawDist_self hL.le r
  dist_comm x y := by
    exact Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦ rawDist_comm r₁ r₂
  dist_triangle x y z := by
    exact Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦
      Quot.inductionOn z fun r₃ ↦ rawDist_triangle hπ hconn hL.le r₁ r₂ r₃
  eq_of_dist_eq_zero {x y} := by
    exact Quot.inductionOn x fun r₁ ↦ Quot.inductionOn y fun r₂ ↦
      quot_eq_of_rawDist_eq_zero hπ hconn hL

private lemma dist_gPieceIncl_eq_pieceDist {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)} {L : ℝ}
    (i j : ι) (p : X i) (q : X j) :
    dist (GraphQuasiTreeOfSpaces.pieceIncl G π L i p)
        (GraphQuasiTreeOfSpaces.pieceIncl G π L j q) =
      pieceDist G π L ⟨i, p⟩ ⟨j, q⟩ := by
  rw [GraphQuasiTreeOfSpaces.pieceIncl, GraphQuasiTreeOfSpaces.pieceIncl, dist_mkRaw]
  dsimp only [rawDist]
  obtain ⟨a, b, hab⟩ := exists_branch_eq_bridgeDist (G := G) (π := π) (L := L)
    (.inl ⟨i, p⟩) (.inl ⟨j, q⟩)
  rw [hab]; simp [bridgeBranch, rawAnchor]

/-- Each piece inclusion `Metric.GraphQuasiTreeOfSpaces.pieceIncl` is $1$-Lipschitz when
$0 \le L$. -/
theorem GraphQuasiTreeOfSpaces.pieceIncl_dist_le {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    {L : ℝ} (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    dist (pieceIncl G π L i p) (pieceIncl G π L i p') ≤ dist p p' := by
  rw [dist_gPieceIncl_eq_pieceDist]; exact pieceDist_le_dist hL i p p'

/-- Intra-piece lower bound $\min(\mathrm{dist}(p, p'), 2L) \le \mathrm{dist}(\iota_i(p),
\iota_i(p'))$ in `Metric.GraphQuasiTreeOfSpaces G π L` when $0 \le L$. -/
theorem GraphQuasiTreeOfSpaces.min_le_dist_pieceIncl {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    min (dist p p') (2 * L) ≤ dist (pieceIncl G π L i p) (pieceIncl G π L i p') := by
  rw [dist_gPieceIncl_eq_pieceDist]; exact min_le_pieceDist hL i p p'

/-- Local isometry up to scale $2L$: points in $X_i$ at distance at most $2L$ have the exact same
distance in `Metric.GraphQuasiTreeOfSpaces G π L`. -/
theorem GraphQuasiTreeOfSpaces.pieceIncl_dist_eq_of_le {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} {i : ι} {p p' : X i} (hd : dist p p' ≤ 2 * L) :
    dist (pieceIncl G π L i p) (pieceIncl G π L i p') = dist p p' := by
  have hL : 0 ≤ L := by linarith [dist_nonneg (x := p) (y := p')]
  exact le_antisymm (pieceIncl_dist_le hL i p p')
    ((le_min le_rfl hd).trans (min_le_dist_pieceIncl hL i p p'))

/-- Distinct pieces $X_i$ and $X_j$ ($i \ne j$) are separated by distance at least $L$. -/
theorem GraphQuasiTreeOfSpaces.le_dist_pieceIncl_of_ne {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) {L : ℝ} (hL : 0 ≤ L) {i j : ι} (hij : i ≠ j)
    (p : X i) (q : X j) : L ≤ dist (pieceIncl G π L i p) (pieceIncl G π L j q) := by
  rw [dist_gPieceIncl_eq_pieceDist]; exact le_pieceDist_of_ne hπ hconn hL hij p q

/-- Attached projection points $p \in \pi_i(j)$ and $q \in \pi_j(i)$ along an edge of `G` sit at
exact distance $L$ when $0 \le L$. -/
theorem GraphQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} (hL : 0 ≤ L) {i j : ι} (hadj : G.Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    dist (pieceIncl G π L i p) (pieceIncl G π L j q) = L := by
  rw [dist_gPieceIncl_eq_pieceDist]; exact pieceDist_eq_of_adj hL hadj hp hq

/-- Universal lower-bound property of the path metric on `Metric.GraphQuasiTreeOfSpaces G π L`. -/
theorem GraphQuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {L : ℝ}
    (hconn : G.Connected) {f : (Σ i, X i) → (Σ i, X i) → ℝ}
    (hdiag : ∀ u, f u u ≤ 0) (htri : ∀ u v w, f u w ≤ f u v + f v w)
    (hintra : ∀ (i : ι) (p p' : X i), f ⟨i, p⟩ ⟨i, p'⟩ ≤ dist p p')
    (hjump : ∀ ⦃i j : ι⦄, G.Adj i j →
      ∀ ⦃p : X i⦄, p ∈ π i j → ∀ ⦃q : X j⦄, q ∈ π j i → f ⟨i, p⟩ ⟨j, q⟩ ≤ L)
    (i j : ι) (p : X i) (q : X j) :
    f ⟨i, p⟩ ⟨j, q⟩ ≤ dist (pieceIncl G π L i p) (pieceIncl G π L j q) := by
  rw [dist_gPieceIncl_eq_pieceDist]
  have hcost : ∀ {u v : Σ k, X k} (c : PieceChain G π u v), f u v ≤ c.cost L := fun c ↦ by
    induction c with
    | refl u => simpa [PieceChain.cost] using hdiag u
    | @intra k r r' w _ ih =>
      simp only [PieceChain.cost]; linarith [htri ⟨k, r⟩ ⟨k, r'⟩ w, hintra k r r']
    | @jump k l hadj r hr s hs w _ ih =>
      simp only [PieceChain.cost]; linarith [htri ⟨k, r⟩ ⟨l, s⟩ w, hjump hadj hr hs]
  obtain ⟨c₀⟩ := nonempty_pieceChain hπ hconn ⟨i, p⟩ ⟨j, q⟩
  exact le_csInf ⟨c₀.cost L, c₀, rfl⟩ fun _ ⟨c, hr⟩ ↦ hr ▸ hcost c

/-- Distance along an attached edge curve for $s, t \in [0, 1]$ and $0 \le L$ is $|s - t| \cdot L$.
-/
theorem GraphQuasiTreeOfSpaces.dist_edgeCurve_eq {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    {L : ℝ} (hL : 0 ≤ L) {i j : ι} (hadj : G.Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (edgeCurve L hadj hp hq s) (edgeCurve L hadj hp hq t) = |s - t| * L := by
  rw [gEdgeCurve_eq_mkRaw hL hadj hp hq hs, gEdgeCurve_eq_mkRaw hL hadj hp hq ht, dist_mkRaw]
  classical simp only [rawDist, ↓reduceIte, ← sub_mul, abs_mul, abs_of_nonneg hL]

/-- Distance from a piece point `pieceIncl` to an interior point of an attached edge curve
`edgeCurve` ($s \in [0, 1]$, $0 \le L$). -/
theorem GraphQuasiTreeOfSpaces.dist_pieceIncl_edgeCurve_eq {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} (hL : 0 ≤ L) (k : ι) (r : X k) {i j : ι}
    (hadj : G.Adj i j) {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (pieceIncl G π L k r) (edgeCurve L hadj hp hq s) =
      min (dist (pieceIncl G π L k r) (pieceIncl G π L i p) + s * L)
        (dist (pieceIncl G π L k r) (pieceIncl G π L j q) + (1 - s) * L) := by
  rw [dist_gPieceIncl_eq_pieceDist, dist_gPieceIncl_eq_pieceDist,
    gEdgeCurve_eq_mkRaw hL hadj hp hq hs, pieceIncl, dist_mkRaw]
  simp only [rawDist, bridgeDist, bridgeBranch, rawAnchor, zero_add, min_self]; congr 2; ring

/-- Every attached edge `Metric.GraphQuasiTreeOfSpaces.edgeCurve` is a `TauCeti.IsGeodesicSegment`
of length $L$ from `pieceIncl G π L i p` to `pieceIncl G π L j q`. -/
theorem GraphQuasiTreeOfSpaces.isGeodesicSegment_edgeCurve {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) {L : ℝ} (hL : 0 < L) {i j : ι} (hadj : G.Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    @TauCeti.IsGeodesicSegment (GraphQuasiTreeOfSpaces G π L)
      (metricSpace hπ hconn hL).toPseudoMetricSpace
      (edgeCurve L hadj hp hq) (pieceIncl G π L i p) (pieceIncl G π L j q) :=
  @TauCeti.isGeodesicSegment_of_dist_le (GraphQuasiTreeOfSpaces G π L)
    (metricSpace hπ hconn hL).toPseudoMetricSpace
    (edgeCurve L hadj hp hq) (pieceIncl G π L i p) (pieceIncl G π L j q)
    (edgeCurve_zero hL.le hadj hp hq) (edgeCurve_one hL.le hadj hp hq) fun s hs t ht hst ↦ by
      change dist (edgeCurve L hadj hp hq s) (edgeCurve L hadj hp hq t) ≤
        (t - s) * dist (pieceIncl G π L i p) (pieceIncl G π L j q)
      rw [dist_edgeCurve_eq hL.le hadj hp hq hs ht, dist_pieceIncl_eq_of_adj hL.le hadj hp hq,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]

/-- Total length (intra-piece distances plus jump edge lengths `L`) of a
`Metric.GraphQuasiTreeOfSpaces.WalkChain`. -/
@[expose] def GraphQuasiTreeOfSpaces.WalkChain.cost {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (L : ℝ) {u v : Σ i, X i} : WalkChain G π u v → ℝ
  | .single p q => dist p q
  | .step p (a := a) _ _ _ rest => dist p a + L + rest.cost L

/-- The cost of a single-piece `WalkChain` equals the intra-piece distance `dist p q`. -/
@[simp] theorem GraphQuasiTreeOfSpaces.WalkChain.cost_single {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (L : ℝ) {i : ι} (p q : X i) :
    (WalkChain.single (G := G) (π := π) p q).cost L = dist p q := rfl

/-- The cost of a jump step adds `dist p a + L` to the cost of the remaining `WalkChain`. -/
@[simp] theorem GraphQuasiTreeOfSpaces.WalkChain.cost_step {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (L : ℝ) {i j : ι} (p : X i) {a : X i} (ha : a ∈ π i j)
    (hadj : G.Adj i j) {b : X j} (hb : b ∈ π j i)
    {v : Σ k, X k} (rest : WalkChain G π ⟨j, b⟩ v) :
    (WalkChain.step p ha hadj hb rest).cost L = dist p a + L + rest.cost L := rfl

private lemma GraphQuasiTreeOfSpaces.WalkChain.cost_prependIntra {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (L : ℝ) {i : ι} (p p' : X i) {v : Σ k, X k}
    (w : WalkChain G π ⟨i, p'⟩ v) : (w.prependIntra p).cost L ≤ dist p p' + w.cost L := by
  cases w with
  | single _ q => exact dist_triangle p p' q
  | @step _ _ _ a ha hadj _ hb _ rest =>
    simp only [prependIntra, cost]
    linarith [dist_triangle p p' a]

private lemma PieceChain.cost_toWalkChain_le {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    (L : ℝ) {u v : Σ i, X i} (c : PieceChain G π u v) :
    c.toWalkChain.cost L ≤ c.cost L := by
  induction c with
  | refl u => rcases u with ⟨i, p⟩; simp [toWalkChain, cost]
  | intra p p' rest ih =>
    simp only [toWalkChain, cost]
    exact (rest.toWalkChain.cost_prependIntra L p p').trans (by linarith)
  | jump hadj hp hq rest ih =>
    simp only [toWalkChain, GraphQuasiTreeOfSpaces.WalkChain.cost_step, dist_self, zero_add,
      cost]
    linarith

private lemma GraphQuasiTreeOfSpaces.WalkChain.cost_toPieceChain {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (L : ℝ) {u v : Σ i, X i} (w : WalkChain G π u v) :
    w.toPieceChain.cost L = w.cost L := by
  induction w with
  | single p q => simp [toPieceChain, PieceChain.cost]
  | step p ha hadj hb rest ih =>
    simp only [toPieceChain, PieceChain.cost, cost_step, ih]; ring

/-- Every `Metric.GraphQuasiTreeOfSpaces.WalkChain` from `⟨i, p⟩` to `⟨j, q⟩` upper-bounds the
distance between their piece inclusions. -/
theorem GraphQuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} {L : ℝ} (hL : 0 ≤ L) {i j : ι} {p : X i} {q : X j}
    (w : WalkChain G π ⟨i, p⟩ ⟨j, q⟩) :
    dist (pieceIncl G π L i p) (pieceIncl G π L j q) ≤ w.cost L := by
  rw [dist_gPieceIncl_eq_pieceDist, ← w.cost_toPieceChain L]
  exact csInf_le (bddBelow_pieceCostSet hL _ _) ⟨w.toPieceChain, rfl⟩

/-- Lower bound on `dist (pieceIncl G π L i p) (pieceIncl G π L j q)` from a uniform lower bound
on the costs of all `WalkChain`s from `⟨i, p⟩` to `⟨j, q⟩`. -/
theorem GraphQuasiTreeOfSpaces.le_dist_pieceIncl_of_walkChain {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) {L r : ℝ} {i j : ι} {p : X i} {q : X j}
    (h : ∀ w : WalkChain G π ⟨i, p⟩ ⟨j, q⟩, r ≤ w.cost L) :
    r ≤ dist (pieceIncl G π L i p) (pieceIncl G π L j q) := by
  rw [dist_gPieceIncl_eq_pieceDist]
  obtain ⟨c₀⟩ := nonempty_pieceChain hπ hconn ⟨i, p⟩ ⟨j, q⟩
  exact le_csInf ⟨c₀.cost L, c₀, rfl⟩ fun _ ⟨c, hc⟩ ↦
    hc ▸ (h c.toWalkChain).trans (c.cost_toWalkChain_le L)

/-- For any `r` strictly greater than `dist (pieceIncl G π L i p) (pieceIncl G π L j q)`, there
exists a `Metric.GraphQuasiTreeOfSpaces.WalkChain` from `⟨i, p⟩` to `⟨j, q⟩` of cost strictly less
than `r`. -/
theorem GraphQuasiTreeOfSpaces.exists_walkChain_cost_lt {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) {L : ℝ} {i j : ι} {p : X i} {q : X j}
    {r : ℝ} (hr : dist (pieceIncl G π L i p) (pieceIncl G π L j q) < r) :
    ∃ w : WalkChain G π ⟨i, p⟩ ⟨j, q⟩, w.cost L < r := by
  rw [dist_gPieceIncl_eq_pieceDist] at hr
  obtain ⟨c₀⟩ := nonempty_pieceChain hπ hconn ⟨i, p⟩ ⟨j, q⟩
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ :=
    exists_lt_of_csInf_lt (s := pieceCostSet G π L ⟨i, p⟩ ⟨j, q⟩) ⟨c₀.cost L, c₀, rfl⟩ hr
  exact ⟨c.toWalkChain, (c.cost_toWalkChain_le L).trans_lt hc⟩

private lemma exists_geodesic_to_rawAnchor {G : SimpleGraph ι} {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) (hconn : G.Connected) {L : ℝ} (hL : 0 < L)
    (r : RawPoint G π L) (a : Bool) :
    ∃ γ : ℝ → GraphQuasiTreeOfSpaces G π L,
      @TauCeti.IsGeodesicSegment _
        (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace
        γ (mkRaw r)
        (GraphQuasiTreeOfSpaces.pieceIncl G π L (rawAnchor L r a).1.1 (rawAnchor L r a).1.2) ∧
      dist (mkRaw r)
        (GraphQuasiTreeOfSpaces.pieceIncl G π L (rawAnchor L r a).1.1 (rawAnchor L r a).1.2) =
        (rawAnchor L r a).2 := by
  rcases r with ⟨i, p⟩ | ⟨e, t⟩
  · refine ⟨fun _ ↦ GraphQuasiTreeOfSpaces.pieceIncl G π L i p,
      @TauCeti.isGeodesicSegment_const _
        (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace _, ?_⟩
    exact @dist_self _ (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace _
  · have hs : (t : ℝ) / L ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.property.1 hL.le, (div_le_one hL).mpr t.property.2⟩
    have hmk := mkRaw_inr_eq_edgeCurve hL e t
    have hseg :=
      GraphQuasiTreeOfSpaces.isGeodesicSegment_edgeCurve hπ hconn hL e.property.1 e.property.2.1
        e.property.2.2
    cases a
    · have hsub := @TauCeti.IsGeodesicSegment.comp_lineMap _
        (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace _ _ _ hseg _ _
        hs (left_mem_Icc.mpr zero_le_one)
      rw [← hmk, GraphQuasiTreeOfSpaces.edgeCurve_zero hL.le] at hsub
      refine ⟨_, hsub, ?_⟩
      dsimp only [rawAnchor]
      rw [hmk,
        ← GraphQuasiTreeOfSpaces.edgeCurve_zero hL.le e.property.1 e.property.2.1 e.property.2.2,
        GraphQuasiTreeOfSpaces.dist_edgeCurve_eq hL.le e.property.1 e.property.2.1 e.property.2.2 hs
          (left_mem_Icc.mpr zero_le_one),
        sub_zero, abs_of_nonneg hs.1, div_mul_cancel₀ _ hL.ne']
    · have hsub := @TauCeti.IsGeodesicSegment.comp_lineMap _
        (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).toPseudoMetricSpace _ _ _ hseg _ _
        hs (right_mem_Icc.mpr zero_le_one)
      rw [← hmk, GraphQuasiTreeOfSpaces.edgeCurve_one hL.le] at hsub
      refine ⟨_, hsub, ?_⟩
      dsimp only [rawAnchor]
      rw [hmk,
        ← GraphQuasiTreeOfSpaces.edgeCurve_one hL.le e.property.1 e.property.2.1 e.property.2.2,
        GraphQuasiTreeOfSpaces.dist_edgeCurve_eq hL.le e.property.1 e.property.2.1 e.property.2.2 hs
          (right_mem_Icc.mpr zero_le_one),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2), sub_mul, one_mul,
        div_mul_cancel₀ _ hL.ne']

/-- Any two points `z₁, z₂` of `Metric.GraphQuasiTreeOfSpaces G π L` (with `0 < L`) either lie on
a common attached edge curve `edgeCurve` or are geodesically anchored to piece points whose
distance decomposes `dist z₁ z₂` additively. -/
theorem GraphQuasiTreeOfSpaces.exists_sameEdge_or_anchor_dist_eq {G : SimpleGraph ι}
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    (hconn : G.Connected) {L : ℝ} (hL : 0 < L) (z₁ z₂ : GraphQuasiTreeOfSpaces G π L) :
    (∃ (i j : ι) (hadj : G.Adj i j)
        (p : X i) (hp : p ∈ π i j) (q : X j) (hq : q ∈ π j i)
        (s t : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
        z₁ = edgeCurve L hadj hp hq s ∧ z₂ = edgeCurve L hadj hp hq t) ∨
    (∃ (i₁ : ι) (p₁ : X i₁) (i₂ : ι) (p₂ : X i₂)
        (γ₁ γ₂ : ℝ → GraphQuasiTreeOfSpaces G π L),
        @TauCeti.IsGeodesicSegment _ (metricSpace hπ hconn hL).toPseudoMetricSpace
          γ₁ z₁ (pieceIncl G π L i₁ p₁) ∧
        @TauCeti.IsGeodesicSegment _ (metricSpace hπ hconn hL).toPseudoMetricSpace
          γ₂ (pieceIncl G π L i₂ p₂) z₂ ∧
        dist z₁ z₂ = dist z₁ (pieceIncl G π L i₁ p₁) +
          dist (pieceIncl G π L i₁ p₁) (pieceIncl G π L i₂ p₂) +
          dist (pieceIncl G π L i₂ p₂) z₂) := by
  obtain ⟨r₁, rfl⟩ := exists_mkRaw z₁
  obtain ⟨r₂, rfl⟩ := exists_mkRaw z₂
  by_cases hsame : SameUndirEdge r₁ r₂
  · left
    rcases r₁ with _ | ⟨e₁, t₁⟩ <;> rcases r₂ with _ | ⟨e₂, t₂⟩ <;> try exact False.elim hsame
    have ht₁ : (t₁ : ℝ) / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t₁.property.1 hL.le, (div_le_one hL).mpr t₁.property.2⟩
    have ht₂ : (t₂ : ℝ) / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg t₂.property.1 hL.le, (div_le_one hL).mpr t₂.property.2⟩
    rcases hsame with rfl | rfl
    · exact ⟨e₁.val.1.1, e₁.val.2.1, e₁.property.1, e₁.val.1.2, e₁.property.2.1, e₁.val.2.2,
      e₁.property.2.2,
        (t₁ : ℝ) / L, (t₂ : ℝ) / L, ht₁, ht₂,
        mkRaw_inr_eq_edgeCurve hL e₁ t₁, mkRaw_inr_eq_edgeCurve hL e₁ t₂⟩
    · refine ⟨e₂.val.1.1, e₂.val.2.1, e₂.property.1, e₂.val.1.2, e₂.property.2.1, e₂.val.2.2,
      e₂.property.2.2,
        1 - (t₁ : ℝ) / L, (t₂ : ℝ) / L, ⟨sub_nonneg.mpr ht₁.2, sub_le_self _ ht₁.1⟩, ht₂, ?_,
        mkRaw_inr_eq_edgeCurve hL e₂ t₂⟩
      rw [mkRaw_inr_eq_edgeCurve hL e₂.rev t₁]
      exact edgeCurve_symm hL.le e₂.property.1 e₂.property.2.1 e₂.property.2.2 ht₁
  · right
    obtain ⟨a, b, hab⟩ := exists_branch_eq_bridgeDist (G := G) (π := π) (L := L) r₁ r₂
    obtain ⟨γ₁, hγ₁, hd₁⟩ := exists_geodesic_to_rawAnchor hπ hconn hL r₁ a
    obtain ⟨γ₂, hγ₂, hd₂⟩ := exists_geodesic_to_rawAnchor hπ hconn hL r₂ b
    refine ⟨(rawAnchor L r₁ a).1.1, (rawAnchor L r₁ a).1.2,
      (rawAnchor L r₂ b).1.1, (rawAnchor L r₂ b).1.2, γ₁, fun t ↦ γ₂ (1 - t), hγ₁,
      @TauCeti.IsGeodesicSegment.reverse _ (metricSpace hπ hconn hL).toPseudoMetricSpace _ _ _ hγ₂,
      ?_⟩
    have hd₂' : dist (pieceIncl G π L (rawAnchor L r₂ b).1.1 (rawAnchor L r₂ b).1.2) (mkRaw r₂) =
        (rawAnchor L r₂ b).2 := by
      rw [@dist_comm _ (metricSpace hπ hconn hL).toPseudoMetricSpace]; exact hd₂
    rw [dist_mkRaw, rawDist_eq_bridgeDist_of_not_same hsame, hab, bridgeBranch,
      ← dist_gPieceIncl_eq_pieceDist, hd₁, hd₂']

end GraphMetric
end GraphQuasiTreeOfSpaces

/-! ### Metric Blowup: The Quasi-Tree of Spaces -/

section QuasiTreeOfSpaces
variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]

/-- The Bestvina–Bromberg–Fujiwara metric quasi-tree of spaces $\mathcal{C}_{K, L}(X, \pi)$
associated to a projection family $\pi$ at threshold $K$ and edge length $L$, formed by attaching
intervals $[0, L]$ to $\bigsqcup_{i \in \iota} X_i$ along edges of `Metric.projectionGraph π K`. -/
def QuasiTreeOfSpaces (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ) : Type _ :=
  GraphQuasiTreeOfSpaces (projectionGraph π K) π L

/-- Underlying distance function on `Metric.QuasiTreeOfSpaces π K L` lifted from piece chains and
$[0, L]$ edge bridges. -/
noncomputable def QuasiTreeOfSpaces.distFun (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ) :
    QuasiTreeOfSpaces π K L → QuasiTreeOfSpaces π K L → ℝ :=
  GraphQuasiTreeOfSpaces.distFun (projectionGraph π K) π L

/-- Canonical `Dist` instance on `Metric.QuasiTreeOfSpaces π K L`. -/
noncomputable instance instDistQuasiTreeOfSpaces (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ) :
    Dist (QuasiTreeOfSpaces π K L) where dist := QuasiTreeOfSpaces.distFun π K L

/-- Definitional characterization of `dist` on `Metric.QuasiTreeOfSpaces π K L` in terms of
`distFun`. -/
theorem QuasiTreeOfSpaces.dist_eq_distFun {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (x y : QuasiTreeOfSpaces π K L) : dist x y = distFun π K L x y := rfl

/-- Given nonempty off-diagonal projections `hπ`, graph connectivity `hconn` of
`Metric.projectionGraph π K`, and positive attached edge length `0 < L`, the blowup
`Metric.QuasiTreeOfSpaces π K L` is a `MetricSpace`. -/
@[expose, instance_reducible] noncomputable def QuasiTreeOfSpaces.metricSpace
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (projectionGraph π K).Connected) {L : ℝ} (hL : 0 < L) :
    MetricSpace (QuasiTreeOfSpaces π K L) where
  dist_self x := by exact (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).dist_self x
  dist_comm x y := by exact (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).dist_comm x y
  dist_triangle x y z := by
    exact (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).dist_triangle x y z
  eq_of_dist_eq_zero {x y} := by
    exact (GraphQuasiTreeOfSpaces.metricSpace hπ hconn hL).eq_of_dist_eq_zero (x := x) (y := y)

/-- Convenience `MetricSpace` constructor on `Metric.QuasiTreeOfSpaces π K L` from
`Metric.IsBBFProjection θ π`. -/
@[expose, instance_reducible] noncomputable def IsBBFProjection.metricSpaceQuasiTreeOfSpaces
    {θ : ℝ} {π : ∀ i : ι, ι → Set (X i)} (hπ : IsBBFProjection θ π) {K : ℝ}
    (hconn : (projectionGraph π K).Connected) {L : ℝ} (hL : 0 < L) :
    MetricSpace (QuasiTreeOfSpaces π K L) :=
  QuasiTreeOfSpaces.metricSpace hπ.nonempty_proj hconn hL

/-- Canonical inclusion of the $i$-th metric piece $X_i$ into `Metric.QuasiTreeOfSpaces π K L`. -/
def QuasiTreeOfSpaces.pieceIncl (π : ∀ i : ι, ι → Set (X i)) (K L : ℝ) (i : ι) (p : X i) :
    QuasiTreeOfSpaces π K L :=
  GraphQuasiTreeOfSpaces.pieceIncl (projectionGraph π K) π L i p

/-- Each piece inclusion `Metric.QuasiTreeOfSpaces.pieceIncl` is $1$-Lipschitz when $0 \le L$. -/
theorem QuasiTreeOfSpaces.pieceIncl_dist_le {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L)
    (i : ι) (p p' : X i) : dist (pieceIncl π K L i p) (pieceIncl π K L i p') ≤ dist p p' :=
  GraphQuasiTreeOfSpaces.pieceIncl_dist_le hL i p p'

/-- Intra-piece lower bound $\min(\mathrm{dist}(p, p'), 2L) \le \mathrm{dist}(\iota_i(p),
\iota_i(p'))$ in `Metric.QuasiTreeOfSpaces π K L` when $0 \le L$. -/
theorem QuasiTreeOfSpaces.min_le_dist_pieceIncl {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) (i : ι) (p p' : X i) :
    min (dist p p') (2 * L) ≤ dist (pieceIncl π K L i p) (pieceIncl π K L i p') :=
  GraphQuasiTreeOfSpaces.min_le_dist_pieceIncl hL i p p'

/-- Local isometry up to scale $2L$: points in $X_i$ at distance at most $2L$ have the exact same
distance in `Metric.QuasiTreeOfSpaces π K L`. -/
theorem QuasiTreeOfSpaces.pieceIncl_dist_eq_of_le {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    {i : ι} {p p' : X i} (hd : dist p p' ≤ 2 * L) :
    dist (pieceIncl π K L i p) (pieceIncl π K L i p') = dist p p' :=
  GraphQuasiTreeOfSpaces.pieceIncl_dist_eq_of_le hd

/-- Distinct pieces $X_i$ and $X_j$ ($i \ne j$) are separated by distance at least $L$. -/
theorem QuasiTreeOfSpaces.le_dist_pieceIncl_of_ne {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (projectionGraph π K).Connected) {L : ℝ} (hL : 0 ≤ L) {i j : ι} (hij : i ≠ j)
    (p : X i) (q : X j) : L ≤ dist (pieceIncl π K L i p) (pieceIncl π K L j q) :=
  GraphQuasiTreeOfSpaces.le_dist_pieceIncl_of_ne hπ hconn hL hij p q

/-- Attached projection points $p \in \pi_i(j)$ and $q \in \pi_j(i)$ along an edge of
`Metric.projectionGraph π K` sit at exact distance $L$ when $0 \le L$. -/
theorem QuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) {i j : ι} (hadj : (projectionGraph π K).Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    dist (pieceIncl π K L i p) (pieceIncl π K L j q) = L :=
  GraphQuasiTreeOfSpaces.dist_pieceIncl_eq_of_adj hL hadj hp hq

/-- Universal lower-bound property of the path metric on `Metric.QuasiTreeOfSpaces π K L`: any
function on $\bigsqcup_{i \in \iota} X_i$ that is nonpositive on the diagonal, obeys the triangle
inequality, is bounded by `dist` within each piece, and is bounded by $L$ across every attached
projection edge bounds the induced distance between piece inclusions from below. -/
theorem QuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K L : ℝ}
    (hconn : (projectionGraph π K).Connected) {f : (Σ i, X i) → (Σ i, X i) → ℝ}
    (hdiag : ∀ u, f u u ≤ 0) (htri : ∀ u v w, f u w ≤ f u v + f v w)
    (hintra : ∀ (i : ι) (p p' : X i), f ⟨i, p⟩ ⟨i, p'⟩ ≤ dist p p')
    (hjump : ∀ ⦃i j : ι⦄, (projectionGraph π K).Adj i j →
      ∀ ⦃p : X i⦄, p ∈ π i j → ∀ ⦃q : X j⦄, q ∈ π j i → f ⟨i, p⟩ ⟨j, q⟩ ≤ L)
    (i j : ι) (p : X i) (q : X j) :
    f ⟨i, p⟩ ⟨j, q⟩ ≤ dist (pieceIncl π K L i p) (pieceIncl π K L j q) :=
  GraphQuasiTreeOfSpaces.le_dist_pieceIncl_of_triangle hπ hconn hdiag htri hintra hjump i j p q

/-- Unit-interval parametrization $[0, 1] \to \mathrm{QuasiTreeOfSpaces}\,\pi\,K\,L$ of the
attached edge of length $L$ from $p \in \pi_i(j)$ to $q \in \pi_j(i)$. -/
noncomputable def QuasiTreeOfSpaces.edgeCurve {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ)
    {i j : ι} (hadj : (projectionGraph π K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) (s : ℝ) : QuasiTreeOfSpaces π K L :=
  GraphQuasiTreeOfSpaces.edgeCurve L hadj hp hq s

/-- At parameter `0`, the attached edge curve starts at `pieceIncl π K L i p`. -/
@[simp] theorem QuasiTreeOfSpaces.edgeCurve_zero {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L)
    {i j : ι} (hadj : (projectionGraph π K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) : edgeCurve L hadj hp hq 0 = pieceIncl π K L i p :=
  GraphQuasiTreeOfSpaces.edgeCurve_zero hL hadj hp hq

/-- At parameter `1`, the attached edge curve ends at `pieceIncl π K L j q`. -/
@[simp] theorem QuasiTreeOfSpaces.edgeCurve_one {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L)
    {i j : ι} (hadj : (projectionGraph π K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) : edgeCurve L hadj hp hq 1 = pieceIncl π K L j q :=
  GraphQuasiTreeOfSpaces.edgeCurve_one hL hadj hp hq

/-- Reversing the endpoints of an attached edge curve `Metric.QuasiTreeOfSpaces.edgeCurve`
reparametrizes $s \mapsto 1 - s$ on $[0, 1]$ when $0 \le L$. -/
theorem QuasiTreeOfSpaces.edgeCurve_symm {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L)
    {i j : ι} (hadj : (projectionGraph π K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgeCurve L hadj.symm hq hp s = edgeCurve L hadj hp hq (1 - s) :=
  GraphQuasiTreeOfSpaces.edgeCurve_symm hL hadj hp hq hs

/-- Distance along an attached edge curve for $s, t \in [0, 1]$ and $0 \le L$ is $|s - t| \cdot L$.
-/
theorem QuasiTreeOfSpaces.dist_edgeCurve_eq {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ} (hL : 0 ≤ L)
    {i j : ι} (hadj : (projectionGraph π K).Adj i j) {p : X i} (hp : p ∈ π i j)
    {q : X j} (hq : q ∈ π j i) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (edgeCurve L hadj hp hq s) (edgeCurve L hadj hp hq t) = |s - t| * L :=
  GraphQuasiTreeOfSpaces.dist_edgeCurve_eq hL hadj hp hq hs ht

/-- Distance from a piece point `Metric.QuasiTreeOfSpaces.pieceIncl` to an interior point of an
attached edge curve `Metric.QuasiTreeOfSpaces.edgeCurve` ($s \in [0, 1]$, $0 \le L$) is the
minimum of the two endpoint-bridge lengths. -/
theorem QuasiTreeOfSpaces.dist_pieceIncl_edgeCurve_eq {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) (k : ι) (r : X k) {i j : ι} (hadj : (projectionGraph π K).Adj i j)
    {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (pieceIncl π K L k r) (edgeCurve L hadj hp hq s) =
      min (dist (pieceIncl π K L k r) (pieceIncl π K L i p) + s * L)
        (dist (pieceIncl π K L k r) (pieceIncl π K L j q) + (1 - s) * L) :=
  GraphQuasiTreeOfSpaces.dist_pieceIncl_edgeCurve_eq hL k r hadj hp hq hs

/-- Every point of `Metric.QuasiTreeOfSpaces π K L` (with $0 \le L$) lies either in a piece
image `Metric.QuasiTreeOfSpaces.pieceIncl` or on an attached edge curve
`Metric.QuasiTreeOfSpaces.edgeCurve` at some parameter $s \in [0, 1]$. -/
theorem QuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve {π : ∀ i : ι, ι → Set (X i)} {K L : ℝ}
    (hL : 0 ≤ L) (z : QuasiTreeOfSpaces π K L) :
    (∃ (i : ι) (p : X i), z = pieceIncl π K L i p) ∨
      (∃ (i j : ι) (hadj : (projectionGraph π K).Adj i j)
        (p : X i) (hp : p ∈ π i j) (q : X j) (hq : q ∈ π j i)
        (s : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ z = edgeCurve L hadj hp hq s) :=
  GraphQuasiTreeOfSpaces.eq_pieceIncl_or_eq_edgeCurve hL z

/-- Every attached edge `Metric.QuasiTreeOfSpaces.edgeCurve` is a `TauCeti.IsGeodesicSegment` of
length $L$ from `pieceIncl π K L i p` to `pieceIncl π K L j q`. -/
theorem QuasiTreeOfSpaces.isGeodesicSegment_edgeCurve {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (projectionGraph π K).Connected) {L : ℝ} (hL : 0 < L) {i j : ι}
    (hadj : (projectionGraph π K).Adj i j) {p : X i} (hp : p ∈ π i j) {q : X j} (hq : q ∈ π j i) :
    @TauCeti.IsGeodesicSegment (QuasiTreeOfSpaces π K L)
      (metricSpace hπ hconn hL).toPseudoMetricSpace
      (edgeCurve L hadj hp hq) (pieceIncl π K L i p) (pieceIncl π K L j q) :=
  GraphQuasiTreeOfSpaces.isGeodesicSegment_edgeCurve hπ hconn hL hadj hp hq

/-- Normalized alternating piece-and-jump walk in `Metric.QuasiTreeOfSpaces π K L`, representing a
finite sequence of intra-piece moves separated by attached projection edges. -/
abbrev QuasiTreeOfSpaces.WalkChain (π : ∀ i : ι, ι → Set (X i)) (K : ℝ) :
    (Σ i, X i) → (Σ i, X i) → Type _ :=
  GraphQuasiTreeOfSpaces.WalkChain (projectionGraph π K) π

/-- Single-piece constructor for `Metric.QuasiTreeOfSpaces.WalkChain`. -/
abbrev QuasiTreeOfSpaces.WalkChain.single {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {i : ι} (p q : X i) : WalkChain π K ⟨i, p⟩ ⟨i, q⟩ :=
  GraphQuasiTreeOfSpaces.WalkChain.single p q

/-- Jump-step constructor for `Metric.QuasiTreeOfSpaces.WalkChain`. -/
abbrev QuasiTreeOfSpaces.WalkChain.step {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    {i j : ι} (p : X i) {a : X i} (ha : a ∈ π i j)
    (hadj : (projectionGraph π K).Adj i j) {b : X j} (hb : b ∈ π j i)
    {v : Σ k, X k} (rest : WalkChain π K ⟨j, b⟩ v) : WalkChain π K ⟨i, p⟩ v :=
  GraphQuasiTreeOfSpaces.WalkChain.step p ha hadj hb rest

/-- Total length (intra-piece distances plus jump edge lengths `L`) of a
`Metric.QuasiTreeOfSpaces.WalkChain`. -/
abbrev QuasiTreeOfSpaces.WalkChain.cost {π : ∀ i : ι, ι → Set (X i)} {K : ℝ} (L : ℝ)
    {u v : Σ i, X i} : WalkChain π K u v → ℝ :=
  GraphQuasiTreeOfSpaces.WalkChain.cost L

/-- The cost of a single-piece `WalkChain` equals the intra-piece distance `dist p q`. -/
@[simp] theorem QuasiTreeOfSpaces.WalkChain.cost_single {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (L : ℝ) {i : ι} (p q : X i) :
    (WalkChain.single (π := π) (K := K) p q).cost L = dist p q := rfl

/-- The cost of a jump step adds `dist p a + L` to the cost of the remaining `WalkChain`. -/
@[simp] theorem QuasiTreeOfSpaces.WalkChain.cost_step {π : ∀ i : ι, ι → Set (X i)} {K : ℝ}
    (L : ℝ) {i j : ι} (p : X i) {a : X i} (ha : a ∈ π i j)
    (hadj : (projectionGraph π K).Adj i j) {b : X j} (hb : b ∈ π j i)
    {v : Σ k, X k} (rest : WalkChain π K ⟨j, b⟩ v) :
    (WalkChain.step p ha hadj hb rest).cost L = dist p a + L + rest.cost L := rfl

/-- Every `Metric.QuasiTreeOfSpaces.WalkChain` from `⟨i, p⟩` to `⟨j, q⟩` upper-bounds the distance
between their piece inclusions. -/
theorem QuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost {π : ∀ i : ι, ι → Set (X i)}
    {K L : ℝ} (hL : 0 ≤ L) {i j : ι} {p : X i} {q : X j} (w : WalkChain π K ⟨i, p⟩ ⟨j, q⟩) :
    dist (pieceIncl π K L i p) (pieceIncl π K L j q) ≤ w.cost L :=
  GraphQuasiTreeOfSpaces.dist_pieceIncl_le_walkChain_cost hL w

/-- Lower bound on `dist (pieceIncl π K L i p) (pieceIncl π K L j q)` from a uniform lower bound on
the costs of all `Metric.QuasiTreeOfSpaces.WalkChain`s from `⟨i, p⟩` to `⟨j, q⟩`. -/
theorem QuasiTreeOfSpaces.le_dist_pieceIncl_of_walkChain {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (projectionGraph π K).Connected) {L : ℝ} {r : ℝ} {i j : ι} {p : X i} {q : X j}
    (h : ∀ w : WalkChain π K ⟨i, p⟩ ⟨j, q⟩, r ≤ w.cost L) :
    r ≤ dist (pieceIncl π K L i p) (pieceIncl π K L j q) :=
  GraphQuasiTreeOfSpaces.le_dist_pieceIncl_of_walkChain hπ hconn h

/-- For any `r` strictly greater than `dist (pieceIncl π K L i p) (pieceIncl π K L j q)`, there
exists a `Metric.QuasiTreeOfSpaces.WalkChain` from `⟨i, p⟩` to `⟨j, q⟩` of cost strictly less than
`r`. -/
theorem QuasiTreeOfSpaces.exists_walkChain_cost_lt {π : ∀ i : ι, ι → Set (X i)}
    (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty) {K : ℝ}
    (hconn : (projectionGraph π K).Connected) {L : ℝ} {i j : ι} {p : X i} {q : X j}
    {r : ℝ} (hr : dist (pieceIncl π K L i p) (pieceIncl π K L j q) < r) :
    ∃ w : WalkChain π K ⟨i, p⟩ ⟨j, q⟩, w.cost L < r :=
  GraphQuasiTreeOfSpaces.exists_walkChain_cost_lt hπ hconn hr

/-- Any two points `z₁, z₂` of `Metric.QuasiTreeOfSpaces π K L` (with `0 < L`) either lie on a
common attached edge curve `edgeCurve` or are geodesically anchored to piece points whose distance
decomposes `dist z₁ z₂` additively. -/
theorem QuasiTreeOfSpaces.exists_sameEdge_or_anchor_dist_eq
    {π : ∀ i : ι, ι → Set (X i)} (hπ : ∀ ⦃i j : ι⦄, i ≠ j → (π i j).Nonempty)
    {K : ℝ} (hconn : (projectionGraph π K).Connected) {L : ℝ} (hL : 0 < L)
    (z₁ z₂ : QuasiTreeOfSpaces π K L) :
    (∃ (i j : ι) (hadj : (projectionGraph π K).Adj i j)
        (p : X i) (hp : p ∈ π i j) (q : X j) (hq : q ∈ π j i)
        (s t : ℝ), s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
        z₁ = edgeCurve L hadj hp hq s ∧ z₂ = edgeCurve L hadj hp hq t) ∨
    (∃ (i₁ : ι) (p₁ : X i₁) (i₂ : ι) (p₂ : X i₂)
        (γ₁ γ₂ : ℝ → QuasiTreeOfSpaces π K L),
        @TauCeti.IsGeodesicSegment _ (metricSpace hπ hconn hL).toPseudoMetricSpace
          γ₁ z₁ (pieceIncl π K L i₁ p₁) ∧
        @TauCeti.IsGeodesicSegment _ (metricSpace hπ hconn hL).toPseudoMetricSpace
          γ₂ (pieceIncl π K L i₂ p₂) z₂ ∧
        dist z₁ z₂ = dist z₁ (pieceIncl π K L i₁ p₁) +
          dist (pieceIncl π K L i₁ p₁) (pieceIncl π K L i₂ p₂) +
          dist (pieceIncl π K L i₂ p₂) z₂) :=
  GraphQuasiTreeOfSpaces.exists_sameEdge_or_anchor_dist_eq hπ hconn hL z₁ z₂

end QuasiTreeOfSpaces

end Metric

end

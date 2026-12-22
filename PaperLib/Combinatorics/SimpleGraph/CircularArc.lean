module

public import PaperLib.Dynamics.Circle.MonotoneMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Order.Circular.BasepointCut

/-!
# Circular-Arc Graphs

This module defines nonempty closed circular arcs (`Order.Circular.CircularArc`) on an arbitrary
`CircularOrder`, including both bounded closed arcs (`Order.Circular.ClosedArc`) and the full
circle `Set.univ`, together with intersection graphs of circular arcs
(`SimpleGraph.circularArcGraph`, `SimpleGraph.IsCircularArcGraphOn`, and
`SimpleGraph.IsCircularArcGraph` over the canonical geometric circle `Real.Angle`).

## Main declarations

- `Order.Circular.CircularArc`, `Order.Circular.CircularArc.singleton`,
  `Order.Circular.CircularArc.interval`, `Order.Circular.CircularArc.carrier`,
  `Order.Circular.CircularArc.startPoint`: nonempty closed circular arcs on a circularly ordered
  set, their carriers, and chosen starting points.
- `Order.Circular.ClosedArc.inter_carrier_nonempty_iff`,
  `Order.Circular.CircularArc.inter_carrier_nonempty_iff`: endpoint-membership criterion for
  nonempty intersection of closed circular arcs.
- `Order.Circular.CircularArc.map`,
  `Order.Circular.finToAngle`, `Order.Circular.finToAngle_injective`,
  `Order.Circular.preservesCyclicOrder_finToAngle`: transport of closed circular arcs (reusing
  canonical `Order.Circular.ClosedArc.map` from `PaperLib.Dynamics.Circle.MonotoneMap`) along
  injective cyclic-order-preserving maps and canonical cyclic-order embedding of `Fin n` into
  `Real.Angle`.
- `SimpleGraph.circularArcGraph`, `SimpleGraph.IsCircularArcGraphOn`,
  `SimpleGraph.IsCircularArcGraph`: circular-arc intersection graphs on a `CircularOrder` `S` and
  on `Real.Angle`, closed under induced subgraphs and graph isomorphisms.
- `SimpleGraph.IsCircularArcGraphOn.of_preservesCyclicOrder`,
  `SimpleGraph.IsCircularArcGraphOn.isCircularArcGraph`: cyclic-order transfer and specialization
  from any finite nonempty `CircularOrder` to `Real.Angle`.
- `SimpleGraph.isCircularArcGraph_completeGraph`, `SimpleGraph.isCircularArcGraph_cycleGraph`,
  `SimpleGraph.isCircularArcGraph_cycleGraph_four`,
  `SimpleGraph.isCircularArcGraph_cycleGraph_five`,
  `SimpleGraph.not_isCircularArcGraphOn_completeBipartiteGraph_two_three`,
  `SimpleGraph.not_isCircularArcGraph_completeBipartiteGraph_two_three`: positive witnesses for
  complete graphs and cycles (including `C₄` and `C₅`) and the negative witness `K₂,₃`.
-/

@[expose] public section

namespace Order.Circular

section CircularArc

/-- A nonempty closed arc on a circle `S`: either a bounded closed arc `ClosedArc S` (a singleton
`{a}` or a proper closed circular interval `Set.cIcc a b`) or the full circle `Set.univ`. -/
inductive CircularArc (S : Type*) where
  /-- A bounded closed circular arc specified by its left and right endpoints. -/
  | closed (arc : ClosedArc S) : CircularArc S
  /-- The full circle `Set.univ`. -/
  | full : CircularArc S

namespace CircularArc

variable {S : Type*}

/-- Canonical inhabited circular arc given by the full circle `.full`. -/
instance instInhabited : Inhabited (CircularArc S) := ⟨.full⟩

/-- When `S` is nonempty, `CircularArc S` is nontrivial because `.full` differs from any
singleton closed arc. -/
instance instNontrivial [Nonempty S] : Nontrivial (CircularArc S) :=
  ⟨⟨.full, .closed (ClosedArc.singleton (Classical.arbitrary S)), fun h ↦ by cases h⟩⟩

/-- The degenerate singleton circular arc `{x}`. -/
def singleton (x : S) : CircularArc S :=
  .closed (ClosedArc.singleton x)

/-- Definitional formula for `CircularArc.singleton`. -/
lemma singleton_def (x : S) : singleton x = .closed (ClosedArc.singleton x) := rfl

/-- The closed circular arc with left endpoint `a` and right endpoint `b`. -/
def interval (a b : S) : CircularArc S :=
  .closed ⟨a, b⟩

/-- Definitional formula for `CircularArc.interval`. -/
lemma interval_def (a b : S) : interval a b = .closed ⟨a, b⟩ := rfl

/-- The underlying point set of a `CircularArc S` on a circular order `S`. -/
def carrier [CircularOrder S] : CircularArc S → Set S
  | .closed a => a.carrier
  | .full => Set.univ

/-- Definitional formula for `CircularArc.carrier`. -/
lemma carrier_def [CircularOrder S] (A : CircularArc S) :
    A.carrier = match A with | .closed a => a.carrier | .full => Set.univ := rfl

/-- Carrier of a bounded `CircularArc.closed` arc. -/
@[simp, grind =]
lemma carrier_closed [CircularOrder S] (a : ClosedArc S) :
    (.closed a : CircularArc S).carrier = a.carrier := rfl

/-- Carrier of the full circle `CircularArc.full`. -/
@[simp, grind =]
lemma carrier_full [CircularOrder S] :
    (.full : CircularArc S).carrier = Set.univ := rfl

/-- Carrier of a singleton circular arc `CircularArc.singleton a`. -/
@[simp, grind =]
lemma carrier_singleton [CircularOrder S] (a : S) :
    (singleton a : CircularArc S).carrier = {a} :=
  ClosedArc.carrier_singleton a

/-- Carrier of `CircularArc.interval a b` coincides with the `ClosedArc` carrier of `⟨a, b⟩`. -/
@[simp, grind =]
lemma carrier_interval [CircularOrder S] (a b : S) :
    (interval a b : CircularArc S).carrier = (⟨a, b⟩ : ClosedArc S).carrier := rfl

/-- Carrier of `CircularArc.interval a a` is `{a}`. -/
lemma carrier_interval_self [CircularOrder S] (a : S) :
    (interval a a : CircularArc S).carrier = {a} :=
  ClosedArc.carrier_singleton a

/-- Carrier of `CircularArc.interval a b` for `a ≠ b` is `Set.cIcc a b`. -/
lemma carrier_interval_of_ne [CircularOrder S] {a b : S} (hab : a ≠ b) :
    (interval a b : CircularArc S).carrier = Set.cIcc a b :=
  ClosedArc.carrier_eq_cIcc_of_isProper hab

/-- A canonical starting point inside a `CircularArc S`: `a.leftEndpoint` for `.closed a`, and
`Classical.arbitrary S` for `.full`. -/
noncomputable def startPoint [Nonempty S] : CircularArc S → S
  | .closed a => a.leftEndpoint
  | .full => Classical.arbitrary S

/-- Definitional formula for `CircularArc.startPoint`. -/
lemma startPoint_def [Nonempty S] (A : CircularArc S) :
    A.startPoint = match A with | .closed a => a.leftEndpoint | .full => Classical.arbitrary S :=
  rfl

/-- Starting point of `.closed a`. -/
@[simp, grind =]
lemma startPoint_closed [Nonempty S] (a : ClosedArc S) :
    (.closed a : CircularArc S).startPoint = a.leftEndpoint := rfl

/-- Starting point of `.full`. -/
@[simp, grind =]
lemma startPoint_full [Nonempty S] :
    (.full : CircularArc S).startPoint = Classical.arbitrary S := rfl

/-- Starting point of `CircularArc.singleton a`. -/
@[simp, grind =]
lemma startPoint_singleton [Nonempty S] (a : S) :
    (singleton a : CircularArc S).startPoint = a := rfl

/-- Starting point of `CircularArc.interval a b`. -/
@[simp, grind =]
lemma startPoint_interval [Nonempty S] (a b : S) :
    (interval a b : CircularArc S).startPoint = a := rfl

/-- The starting point of any circular arc belongs to its carrier. -/
lemma startPoint_mem_carrier [CircularOrder S] [Nonempty S] (A : CircularArc S) :
    A.startPoint ∈ A.carrier := by
  cases A with
  | closed a => exact ClosedArc.leftEndpoint_mem_carrier a
  | full => exact Set.mem_univ _

/-- Every circular arc on a nonempty `CircularOrder` has a nonempty carrier. -/
lemma carrier_nonempty [CircularOrder S] [Nonempty S] (A : CircularArc S) :
    A.carrier.Nonempty :=
  ⟨A.startPoint, A.startPoint_mem_carrier⟩

end CircularArc

section ArcIntersectionAndMap

variable {S S₁ S₂ : Type*} [CircularOrder S] [CircularOrder S₁] [CircularOrder S₂]

/-- Two bounded closed circular arcs on a `CircularOrder` intersect if and only if the left
endpoint of one belongs to the carrier of the other. -/
theorem ClosedArc.inter_carrier_nonempty_iff (I J : ClosedArc S) :
    (I.carrier ∩ J.carrier).Nonempty ↔
      I.leftEndpoint ∈ J.carrier ∨ J.leftEndpoint ∈ I.carrier := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hxI, hxJ⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨hIL, hJL⟩ := hnot
    rcases eq_or_ne I.leftEndpoint I.rightEndpoint with hIeq | hIprop
    · have hx : x = I.leftEndpoint := by
        rw [ClosedArc.mem_carrier_iff] at hxI
        exact hxI.elim id fun h ↦ absurd hIeq h.1
      exact hIL (hx ▸ hxJ)
    rcases eq_or_ne J.leftEndpoint J.rightEndpoint with hJeq | hJprop
    · have hx : x = J.leftEndpoint := by
        rw [ClosedArc.mem_carrier_iff] at hxJ
        exact hxJ.elim id fun h ↦ absurd hJeq h.1
      exact hJL (hx ▸ hxI)
    have hxI_btw : btw I.leftEndpoint x I.rightEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hIprop, Set.mem_cIcc] at hxI
      exact hxI
    have hxJ_btw : btw J.leftEndpoint x J.rightEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hJprop, Set.mem_cIcc] at hxJ
      exact hxJ
    have h1 : sbtw I.leftEndpoint J.leftEndpoint J.rightEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hJprop, Set.mem_cIcc, btw_iff_not_sbtw] at hIL
      push Not at hIL
      exact hIL.cyclic_left
    have h2 : sbtw I.leftEndpoint I.rightEndpoint J.leftEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hIprop, Set.mem_cIcc, btw_iff_not_sbtw] at hJL
      push Not at hJL
      exact hJL.cyclic_right
    have hbad : sbtw I.leftEndpoint I.rightEndpoint x := by
      rcases eq_or_ne x J.leftEndpoint with rfl | hxJ_left
      · exact h2
      rcases eq_or_ne x J.rightEndpoint with rfl | hxJ_right
      · exact h2.trans_right h1
      have hJx : sbtw J.leftEndpoint x J.rightEndpoint :=
        sbtw_iff_btw_and_ne.mpr ⟨hxJ_btw, hxJ_left.symm, hxJ_right, hJprop.symm⟩
      have hJxI : sbtw J.leftEndpoint x I.leftEndpoint := hJx.trans_right h1.cyclic_left
      exact h2.trans_right hJxI.cyclic_right
    exact hxI_btw.not_sbtw hbad.cyclic_left
  · rintro (h | h)
    · exact ⟨I.leftEndpoint, ClosedArc.leftEndpoint_mem_carrier I, h⟩
    · exact ⟨J.leftEndpoint, h, ClosedArc.leftEndpoint_mem_carrier J⟩

/-- Two `CircularArc`s on a nonempty `CircularOrder` intersect if and only if the starting point
of one belongs to the carrier of the other. -/
theorem CircularArc.inter_carrier_nonempty_iff [Nonempty S] (A B : CircularArc S) :
    (A.carrier ∩ B.carrier).Nonempty ↔
      A.startPoint ∈ B.carrier ∨ B.startPoint ∈ A.carrier := by
  cases A with
  | full =>
    simp only [CircularArc.carrier_full, CircularArc.startPoint_full, Set.univ_inter,
      Set.mem_univ, or_true, iff_true]
    exact B.carrier_nonempty
  | closed I =>
    cases B with
    | full =>
      simp only [CircularArc.carrier_full, CircularArc.carrier_closed, Set.inter_univ,
        Set.mem_univ, true_or, iff_true]
      exact I.carrier_nonempty
    | closed J =>
      exact ClosedArc.inter_carrier_nonempty_iff I J

/-- Arc-crossing endpoint principle: if `I₀` and `I₁` are disjoint bounded closed arcs on `S`
and `J : CircularArc S` meets both `I₀.carrier` and `I₁.carrier`, then `J.carrier` contains at
least one endpoint of `I₀`. -/
theorem CircularArc.endpoint_mem_of_inter_disjoint {I₀ I₁ : ClosedArc S}
    (hdisj : Disjoint I₀.carrier I₁.carrier) {J : CircularArc S}
    (h0 : (J.carrier ∩ I₀.carrier).Nonempty) (h1 : (J.carrier ∩ I₁.carrier).Nonempty) :
    I₀.leftEndpoint ∈ J.carrier ∨ I₀.rightEndpoint ∈ J.carrier := by
  cases J with
  | full =>
    exact Or.inl (Set.mem_univ _)
  | closed K =>
    obtain ⟨x, hxK, hx0⟩ := h0
    obtain ⟨y, hyK, hy1⟩ := h1
    have hy0 : y ∉ I₀.carrier := hdisj.notMem_of_mem_right hy1
    by_contra hnot
    push Not at hnot
    obtain ⟨ha0K, hb0K⟩ := hnot
    rw [CircularArc.carrier_closed] at hxK hyK ha0K hb0K
    rcases eq_or_ne K.leftEndpoint K.rightEndpoint with hKeq | hKprop
    · have hx : x = K.leftEndpoint := by
        rw [ClosedArc.mem_carrier_iff] at hxK
        exact hxK.elim id fun h ↦ absurd hKeq h.1
      have hy : y = K.leftEndpoint := by
        rw [ClosedArc.mem_carrier_iff] at hyK
        exact hyK.elim id fun h ↦ absurd hKeq h.1
      exact hy0 ((hy.trans hx.symm) ▸ hx0)
    rcases eq_or_ne I₀.leftEndpoint I₀.rightEndpoint with hIeq | hIprop
    · have hx : x = I₀.leftEndpoint := by
        rw [ClosedArc.mem_carrier_iff] at hx0
        exact hx0.elim id fun h ↦ absurd hIeq h.1
      exact ha0K (hx ▸ hxK)
    have hxK_btw : btw K.leftEndpoint x K.rightEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hKprop, Set.mem_cIcc] at hxK
      exact hxK
    have hyK_btw : btw K.leftEndpoint y K.rightEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hKprop, Set.mem_cIcc] at hyK
      exact hyK
    have ha0_sbtw : sbtw K.leftEndpoint K.rightEndpoint I₀.leftEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hKprop, Set.mem_cIcc, btw_iff_not_sbtw] at ha0K
      push Not at ha0K
      exact ha0K.cyclic_right
    have hb0_sbtw : sbtw K.leftEndpoint K.rightEndpoint I₀.rightEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hKprop, Set.mem_cIcc, btw_iff_not_sbtw] at hb0K
      push Not at hb0K
      exact hb0K.cyclic_right
    have hx0_btw : btw I₀.leftEndpoint x I₀.rightEndpoint := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hIprop, Set.mem_cIcc] at hx0
      exact hx0
    have hy0_sbtw : sbtw I₀.leftEndpoint I₀.rightEndpoint y := by
      rw [ClosedArc.carrier_eq_cIcc_of_isProper hIprop, Set.mem_cIcc, btw_iff_not_sbtw] at hy0
      push Not at hy0
      exact hy0.cyclic_right
    have hcx : cutLE K.leftEndpoint x K.rightEndpoint :=
      (cutLE_iff_btw hKprop.symm).mpr hxK_btw
    have hcy : cutLE K.leftEndpoint y K.rightEndpoint :=
      (cutLE_iff_btw hKprop.symm).mpr hyK_btw
    have hca : cutLT K.leftEndpoint K.rightEndpoint I₀.leftEndpoint :=
      cutLT_iff.mpr (Or.inr ha0_sbtw)
    have hcb : cutLT K.leftEndpoint K.rightEndpoint I₀.rightEndpoint :=
      cutLT_iff.mpr (Or.inr hb0_sbtw)
    have hxa : cutLT K.leftEndpoint x I₀.leftEndpoint := by
      rcases hcx with rfl | hcx_lt
      · exact hca
      · exact cutLT_trans hcx_lt hca
    have hyb : cutLT K.leftEndpoint y I₀.rightEndpoint := by
      rcases hcy with rfl | hcy_lt
      · exact hcb
      · exact cutLT_trans hcy_lt hcb
    have hba : cutLE K.leftEndpoint I₀.rightEndpoint I₀.leftEndpoint := by
      rw [btw_iff_cutLE K.leftEndpoint] at hx0_btw
      rcases hx0_btw with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact absurd h1 (not_cutLE_iff_cutLT.mpr hxa)
      · exact h2
      · exact absurd h2 (not_cutLE_iff_cutLT.mpr hxa)
    rw [sbtw_iff_cutLT K.leftEndpoint] at hy0_sbtw
    rcases hy0_sbtw with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · exact not_cutLE_iff_cutLT.mpr h1 hba
    · exact cutLT_asymm hyb h1
    · exact not_cutLE_iff_cutLT.mpr h2 hba

end ArcIntersectionAndMap

section ArcMap

variable {S₁ S₂ : Type*}

/-- Pushforward of a `CircularArc` along a map `f : S₁ → S₂`. -/
def CircularArc.map (f : S₁ → S₂) : CircularArc S₁ → CircularArc S₂
  | .closed a => .closed (a.map f)
  | .full => .full

/-- Definitional formula for `CircularArc.map`. -/
lemma CircularArc.map_def (f : S₁ → S₂) (A : CircularArc S₁) :
    A.map f = match A with | .closed a => .closed (a.map f) | .full => .full := rfl

/-- Pushforward of `CircularArc.closed`. -/
@[simp, grind =]
lemma CircularArc.map_closed (f : S₁ → S₂) (a : ClosedArc S₁) :
    (.closed a : CircularArc S₁).map f = .closed (a.map f) := rfl

/-- Pushforward of `CircularArc.full`. -/
@[simp, grind =]
lemma CircularArc.map_full (f : S₁ → S₂) :
    (.full : CircularArc S₁).map f = .full := rfl

/-- Pushforward of `CircularArc.singleton`. -/
@[simp, grind =]
lemma CircularArc.map_singleton (f : S₁ → S₂) (x : S₁) :
    (CircularArc.singleton x).map f = CircularArc.singleton (f x) := rfl

/-- Pushforward of `CircularArc.interval`. -/
@[simp, grind =]
lemma CircularArc.map_interval (f : S₁ → S₂) (a b : S₁) :
    (CircularArc.interval a b).map f = CircularArc.interval (f a) (f b) := rfl

variable [CircularOrder S₁] [CircularOrder S₂]

/-- An injective cyclic-order-preserving map preserves and reflects membership in `ClosedArc`
carriers. -/
theorem ClosedArc.mem_map_carrier_iff {f : S₁ → S₂} (hf : PreservesCyclicOrder f)
    (hinj : Function.Injective f) (I : ClosedArc S₁) (x : S₁) :
    f x ∈ (I.map f).carrier ↔ x ∈ I.carrier := by
  simp only [ClosedArc.mem_carrier_iff, ClosedArc.map_leftEndpoint, ClosedArc.map_rightEndpoint,
    hinj.eq_iff, hinj.ne_iff, hf.btw_iff_of_injective hinj]

/-- An injective cyclic-order-preserving map preserves and reflects nonempty intersection of
bounded closed arcs. -/
theorem ClosedArc.inter_map_carrier_nonempty_iff {f : S₁ → S₂} (hf : PreservesCyclicOrder f)
    (hinj : Function.Injective f) (I J : ClosedArc S₁) :
    ((I.map f).carrier ∩ (J.map f).carrier).Nonempty ↔ (I.carrier ∩ J.carrier).Nonempty := by
  rw [ClosedArc.inter_carrier_nonempty_iff, ClosedArc.inter_carrier_nonempty_iff,
    ClosedArc.map_leftEndpoint, ClosedArc.map_leftEndpoint,
    ClosedArc.mem_map_carrier_iff hf hinj J I.leftEndpoint,
    ClosedArc.mem_map_carrier_iff hf hinj I J.leftEndpoint]

/-- An injective cyclic-order-preserving map preserves and reflects membership in `CircularArc`
carriers. -/
theorem CircularArc.mem_map_carrier_iff {f : S₁ → S₂} (hf : PreservesCyclicOrder f)
    (hinj : Function.Injective f) (A : CircularArc S₁) (x : S₁) :
    f x ∈ (A.map f).carrier ↔ x ∈ A.carrier := by
  cases A with
  | closed a => exact ClosedArc.mem_map_carrier_iff hf hinj a x
  | full => simp

/-- An injective cyclic-order-preserving map from a nonempty `CircularOrder` preserves and reflects
nonempty intersection of `CircularArc`s. -/
theorem CircularArc.inter_map_carrier_nonempty_iff [Nonempty S₁] {f : S₁ → S₂}
    (hf : PreservesCyclicOrder f) (hinj : Function.Injective f) (A B : CircularArc S₁) :
    ((A.map f).carrier ∩ (B.map f).carrier).Nonempty ↔ (A.carrier ∩ B.carrier).Nonempty := by
  have : Nonempty S₂ := ⟨f (Classical.arbitrary S₁)⟩
  cases A with
  | full =>
    cases B with
    | full =>
      simp only [CircularArc.map_full, CircularArc.carrier_full, Set.inter_univ]
      exact ⟨fun _ ↦ Set.univ_nonempty, fun _ ↦ Set.univ_nonempty⟩
    | closed J =>
      simp only [CircularArc.map_full, CircularArc.map_closed, CircularArc.carrier_full,
        CircularArc.carrier_closed, Set.univ_inter]
      exact ⟨fun _ ↦ J.carrier_nonempty, fun _ ↦ (J.map f).carrier_nonempty⟩
  | closed I =>
    cases B with
    | full =>
      simp only [CircularArc.map_full, CircularArc.map_closed, CircularArc.carrier_full,
        CircularArc.carrier_closed, Set.inter_univ]
      exact ⟨fun _ ↦ I.carrier_nonempty, fun _ ↦ (I.map f).carrier_nonempty⟩
    | closed J =>
      exact ClosedArc.inter_map_carrier_nonempty_iff hf hinj I J

end ArcMap

section FinToAngle

/-- Canonical embedding of `Fin n` into the circle `Real.Angle = ℝ / 2πℤ` sending
`k ↦ ↑(2 * Real.pi * (k : ℝ) / n)`. -/
noncomputable def finToAngle (n : ℕ) (k : Fin n) : Real.Angle :=
  ↑(2 * Real.pi * (k : ℝ) / n)

/-- Definitional formula for `finToAngle`. -/
lemma finToAngle_def (n : ℕ) (k : Fin n) :
    finToAngle n k = ↑(2 * Real.pi * (k : ℝ) / n) := rfl

/-- Evaluation of `finToAngle` at `k : Fin n`. -/
@[simp, grind =]
lemma finToAngle_apply (n : ℕ) (k : Fin n) :
    finToAngle n k = ↑(2 * Real.pi * (k : ℝ) / n) := rfl

private lemma finAngleCoord_nonneg (n : ℕ) (k : Fin n) :
    0 ≤ 2 * Real.pi * (k : ℝ) / n :=
  div_nonneg (mul_nonneg (mul_nonneg (by positivity) Real.pi_pos.le) (Nat.cast_nonneg k.val))
    (Nat.cast_nonneg n)

private lemma finAngleCoord_lt_two_pi {n : ℕ} [NeZero n] (k : Fin n) :
    2 * Real.pi * (k : ℝ) / n < 2 * Real.pi := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hk : (k : ℝ) < n := Nat.cast_lt.mpr k.isLt
  rw [div_lt_iff₀ hn]
  exact mul_lt_mul_of_pos_left hk (by positivity)

private lemma btw_coe_real_angle_iff_of_mem_Ico {x y z : ℝ}
    (hx : x ∈ Set.Ico 0 (2 * Real.pi)) (hy : y ∈ Set.Ico 0 (2 * Real.pi))
    (hz : z ∈ Set.Ico 0 (2 * Real.pi)) :
    btw (x : Real.Angle) (y : Real.Angle) (z : Real.Angle) ↔
      (x ≤ y ∧ y ≤ z) ∨ (y ≤ z ∧ z ≤ x) ∨ (z ≤ x ∧ x ≤ y) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show btw (x : Real.Angle) (y : Real.Angle) (z : Real.Angle) ↔
    toIcoMod hp 0 (y - x) ≤ toIocMod hp 0 (z - x) from
    QuotientAddGroup.btw_coe_iff' (hp' := ⟨hp⟩)]
  have hy_le : x ≤ y → toIcoMod hp 0 (y - x) = y - x := fun hxy ↦ by
    rw [toIcoMod_eq_iff]
    exact ⟨⟨sub_nonneg.mpr hxy, by linarith [hx.1, hy.2]⟩, 0, by simp⟩
  have hy_gt : y < x → toIcoMod hp 0 (y - x) = y - x + 2 * Real.pi := fun hxy ↦ by
    rw [toIcoMod_eq_iff]
    exact ⟨⟨by linarith [hx.2, hy.1], by linarith⟩, -1, by ring⟩
  have hz_lt : x < z → toIocMod hp 0 (z - x) = z - x := fun hxz ↦ by
    rw [toIocMod_eq_iff]
    exact ⟨⟨sub_pos.mpr hxz, by linarith [hx.1, hz.2]⟩, 0, by simp⟩
  have hz_le : z ≤ x → toIocMod hp 0 (z - x) = z - x + 2 * Real.pi := fun hxz ↦ by
    rw [toIocMod_eq_iff]
    exact ⟨⟨by linarith [hx.2, hz.1], by linarith⟩, -1, by ring⟩
  rcases le_or_gt x y with hxy | hxy <;> rcases lt_or_ge x z with hxz | hxz
  · rw [hy_le hxy, hz_lt hxz]
    constructor
    · intro h; exact Or.inl ⟨hxy, by linarith⟩
    · rintro (⟨_, hyz⟩ | ⟨hyz, hzx⟩ | ⟨hzx, _⟩) <;> linarith
  · rw [hy_le hxy, hz_le hxz]
    constructor
    · intro _; exact Or.inr (Or.inr ⟨hxz, hxy⟩)
    · intro _; linarith [hy.2, hz.1]
  · rw [hy_gt hxy, hz_lt hxz]
    constructor
    · intro h; linarith [hy.1, hz.2]
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩) <;> linarith
  · rw [hy_gt hxy, hz_le hxz]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨by linarith, hxz⟩)
    · rintro (⟨h1, _⟩ | ⟨hyz, _⟩ | ⟨_, h1⟩) <;> linarith

/-- For `n ≥ 1` (`[NeZero n]`), `finToAngle n : Fin n → Real.Angle` is injective. -/
theorem finToAngle_injective {n : ℕ} [NeZero n] : Function.Injective (finToAngle n) := by
  intro i j hij
  rw [finToAngle_apply, finToAngle_apply, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hij
  obtain ⟨m, hm⟩ := hij
  have hi0 := finAngleCoord_nonneg n i
  have hj0 := finAngleCoord_nonneg n j
  have hi2 := finAngleCoord_lt_two_pi i
  have hj2 := finAngleCoord_lt_two_pi j
  have hm0 : m = 0 := by
    have hlt1 : -(2 * Real.pi) < 2 * Real.pi * (m : ℝ) := by linarith
    have hlt2 : 2 * Real.pi * (m : ℝ) < 2 * Real.pi := by linarith
    have hpi : 0 < 2 * Real.pi := by positivity
    have hm_gt : (-1 : ℝ) < m := by nlinarith
    have hm_lt : (m : ℝ) < 1 := by nlinarith
    have hm_gt' : (-1 : ℤ) < m := by exact_mod_cast hm_gt
    have hm_lt' : m < (1 : ℤ) := by exact_mod_cast hm_lt
    omega
  rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at hm
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hij_cast : (i : ℝ) = (j : ℝ) := by
    apply mul_left_cancel₀ hpi
    exact (div_left_inj₀ hn).mp (by simpa [mul_div_assoc] using hm)
  exact Fin.ext (Nat.cast_injective hij_cast)

/-- For `n ≥ 1` (`[NeZero n]`), `finToAngle n : Fin n → Real.Angle` preserves the canonical
cyclic order. -/
theorem preservesCyclicOrder_finToAngle (n : ℕ) [NeZero n] :
    PreservesCyclicOrder (finToAngle n) := by
  rw [preservesCyclicOrder_iff]
  intro a b c habc
  have hle_iff : ∀ i j : Fin n,
      2 * Real.pi * (i : ℝ) / n ≤ 2 * Real.pi * (j : ℝ) / n ↔ i ≤ j := fun i j ↦ by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [div_le_div_iff_of_pos_right hn, mul_le_mul_iff_right₀ hpi, Nat.cast_le, Fin.le_def]
  rw [finToAngle_apply, finToAngle_apply, finToAngle_apply,
    btw_coe_real_angle_iff_of_mem_Ico
      ⟨finAngleCoord_nonneg n a, finAngleCoord_lt_two_pi a⟩
      ⟨finAngleCoord_nonneg n b, finAngleCoord_lt_two_pi b⟩
      ⟨finAngleCoord_nonneg n c, finAngleCoord_lt_two_pi c⟩,
    hle_iff, hle_iff, hle_iff]
  exact Fin.btw_iff.mp habc

end FinToAngle

end CircularArc

end Order.Circular

namespace SimpleGraph

section CircularArcGraphDefs

variable {V S : Type*}

/-- The circular-arc intersection graph on a vertex type `V` induced by a family of nonempty
closed circular arcs `X : V → Order.Circular.CircularArc S` on a `CircularOrder` `S`: two
distinct vertices `u ≠ v` are adjacent if and only if `(X u).carrier ∩ (X v).carrier` is
nonempty. -/
def circularArcGraph [CircularOrder S] (X : V → Order.Circular.CircularArc S) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ ((X u).carrier ∩ (X v).carrier).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SimpleGraph.circularArcGraph`. -/
@[simp, grind =]
lemma circularArcGraph_adj [CircularOrder S] (X : V → Order.Circular.CircularArc S) (u v : V) :
    (circularArcGraph X).Adj u v ↔
      u ≠ v ∧ ((X u).carrier ∩ (X v).carrier).Nonempty := Iff.rfl

/-- A simple graph `G` is a **circular-arc graph on `S`** if it equals `circularArcGraph X` for
some family `X : V → Order.Circular.CircularArc S`. -/
def IsCircularArcGraphOn (G : SimpleGraph V) (S : Type*) [CircularOrder S] : Prop :=
  ∃ X : V → Order.Circular.CircularArc S, G = circularArcGraph X

/-- Definitional formula for `SimpleGraph.IsCircularArcGraphOn`. -/
lemma isCircularArcGraphOn_def (G : SimpleGraph V) (S : Type*) [CircularOrder S] :
    G.IsCircularArcGraphOn S =
      (∃ X : V → Order.Circular.CircularArc S, G = circularArcGraph X) := rfl

/-- Characterization of `SimpleGraph.IsCircularArcGraphOn`. -/
@[simp, grind =]
lemma isCircularArcGraphOn_iff (G : SimpleGraph V) (S : Type*) [CircularOrder S] :
    G.IsCircularArcGraphOn S ↔
      ∃ X : V → Order.Circular.CircularArc S, G = circularArcGraph X := Iff.rfl

/-- A simple graph `G` is a **circular-arc graph** if it admits a circular-arc representation on
the canonical geometric circle `Real.Angle = ℝ / 2πℤ`. -/
def IsCircularArcGraph (G : SimpleGraph V) : Prop :=
  G.IsCircularArcGraphOn Real.Angle

/-- Definitional formula for `SimpleGraph.IsCircularArcGraph`. -/
lemma isCircularArcGraph_def (G : SimpleGraph V) :
    G.IsCircularArcGraph = G.IsCircularArcGraphOn Real.Angle := rfl

/-- Characterization of `SimpleGraph.IsCircularArcGraph`. -/
@[simp, grind =]
lemma isCircularArcGraph_iff (G : SimpleGraph V) :
    G.IsCircularArcGraph ↔
      ∃ X : V → Order.Circular.CircularArc Real.Angle, G = circularArcGraph X := Iff.rfl

end CircularArcGraphDefs

section StructuralInvariance

variable {V W S S₁ S₂ : Type*} [CircularOrder S] [CircularOrder S₁] [CircularOrder S₂]

/-- Being a circular-arc graph on `S` is hereditary under graph embeddings. -/
theorem IsCircularArcGraphOn.of_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (hG : G.IsCircularArcGraphOn S) : H.IsCircularArcGraphOn S := by
  obtain ⟨X, rfl⟩ := hG
  refine ⟨X ∘ f, ?_⟩
  ext u v
  rw [← f.map_rel_iff, circularArcGraph_adj, circularArcGraph_adj, f.injective.ne_iff]
  rfl

/-- Being a circular-arc graph is hereditary under graph embeddings. -/
theorem IsCircularArcGraph.of_embedding {H : SimpleGraph W} {G : SimpleGraph V}
    (f : H ↪g G) (hG : G.IsCircularArcGraph) : H.IsCircularArcGraph :=
  IsCircularArcGraphOn.of_embedding f hG

/-- Every induced subgraph of a circular-arc graph on `S` is a circular-arc graph on `S`. -/
theorem IsCircularArcGraphOn.induce {G : SimpleGraph V} (hG : G.IsCircularArcGraphOn S)
    (U : Set V) : (G.induce U).IsCircularArcGraphOn S :=
  hG.of_embedding (Embedding.induce U)

/-- Every induced subgraph of a circular-arc graph is a circular-arc graph. -/
theorem IsCircularArcGraph.induce {G : SimpleGraph V} (hG : G.IsCircularArcGraph)
    (U : Set V) : (G.induce U).IsCircularArcGraph :=
  hG.of_embedding (Embedding.induce U)

/-- Graph isomorphisms preserve and reflect `IsCircularArcGraphOn S`. -/
theorem Iso.isCircularArcGraphOn_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCircularArcGraphOn S ↔ H.IsCircularArcGraphOn S :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Graph isomorphisms preserve and reflect `IsCircularArcGraph`. -/
theorem Iso.isCircularArcGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCircularArcGraph ↔ H.IsCircularArcGraph :=
  e.isCircularArcGraphOn_iff

/-- Cyclic-order transfer: pushing forward a circular-arc representation along an injective
cyclic-order-preserving map `f : S₁ → S₂` from a nonempty `CircularOrder` `S₁` preserves the
represented graph. -/
theorem IsCircularArcGraphOn.of_preservesCyclicOrder {G : SimpleGraph V} [Nonempty S₁]
    {f : S₁ → S₂} (hf : Order.Circular.PreservesCyclicOrder f) (hinj : Function.Injective f)
    (hG : G.IsCircularArcGraphOn S₁) : G.IsCircularArcGraphOn S₂ := by
  obtain ⟨X, rfl⟩ := hG
  refine ⟨fun v ↦ (X v).map f, ?_⟩
  ext u v
  simp only [circularArcGraph_adj]
  exact and_congr_right fun _ ↦
    (Order.Circular.CircularArc.inter_map_carrier_nonempty_iff hf hinj (X u) (X v)).symm

/-- Any graph admitting a circular-arc representation on a finite nonempty `CircularOrder` `S` is
a circular-arc graph on `Real.Angle`. -/
theorem IsCircularArcGraphOn.isCircularArcGraph {G : SimpleGraph V} [Finite S] [Nonempty S]
    (hG : G.IsCircularArcGraphOn S) : G.IsCircularArcGraph := by
  obtain ⟨n, ⟨e⟩⟩ := Order.Circular.exists_fin_circleOrderEquiv S
  have : NeZero n := ⟨fun hn0 ↦ by
    have : IsEmpty (Fin n) := hn0 ▸ Fin.isEmpty
    exact this.elim (e (Classical.arbitrary S))⟩
  let f : S → Real.Angle := Order.Circular.finToAngle n ∘ e
  have hf_pres : Order.Circular.PreservesCyclicOrder f :=
    (Order.Circular.preservesCyclicOrder_finToAngle n).comp e.preservesCyclicOrder
  have hf_inj : Function.Injective f :=
    Order.Circular.finToAngle_injective.comp (EquivLike.injective e)
  exact hG.of_preservesCyclicOrder hf_pres hf_inj

end StructuralInvariance

section Witnesses

/-- Every complete graph `completeGraph V` is a circular-arc graph (by assigning every vertex the
full circle `.full`). -/
theorem isCircularArcGraph_completeGraph (V : Type*) :
    (completeGraph V).IsCircularArcGraph := by
  refine ⟨fun _ ↦ .full, ?_⟩
  ext u v
  simp only [completeGraph_eq_top, top_adj, circularArcGraph_adj,
    Order.Circular.CircularArc.carrier_full, Set.inter_univ, Set.univ_nonempty, and_true]

private lemma btw_fin_succ_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a x : Fin n) :
    btw a x (a + 1) ↔ x = a ∨ x = a + 1 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rw [Fin.btw_iff]
    rintro (⟨hax, hxa1⟩ | ⟨hxa1, ha1a⟩ | ⟨ha1a, hax⟩)
    · rw [Fin.le_def] at hax hxa1
      by_cases ha : a.val + 1 < n
      · have hval : (a + 1).val = a.val + 1 := by
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt ha]
        rw [hval] at hxa1
        have hcases : x.val = a.val ∨ x.val = a.val + 1 := by omega
        exact hcases.elim (fun h ↦ Or.inl (Fin.ext h))
          (fun h ↦ Or.inr (Fin.ext (h.trans hval.symm)))
      · have ha1_zero : (a + 1).val = 0 := by
          rw [Fin.val_add, h1, show a.val + 1 = n by omega, Nat.mod_self]
        rw [ha1_zero] at hxa1
        omega
    · have ha1_zero : a + 1 = 0 := by
        by_contra hne
        have hlt : a.val + 1 < n := by
          by_contra hge
          apply hne
          ext
          rw [Fin.val_add, h1, Fin.val_zero, show a.val + 1 = n by omega, Nat.mod_self]
        have hval : (a + 1).val = a.val + 1 := by
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
        rw [Fin.le_def, hval] at ha1a
        omega
      rw [ha1_zero, nonpos_iff_eq_zero] at hxa1
      exact Or.inr (hxa1.trans ha1_zero.symm)
    · have ha1_zero : a + 1 = 0 := by
        by_contra hne
        have hlt : a.val + 1 < n := by
          by_contra hge
          apply hne
          ext
          rw [Fin.val_add, h1, Fin.val_zero, show a.val + 1 = n by omega, Nat.mod_self]
        have hval : (a + 1).val = a.val + 1 := by
          rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
        rw [Fin.le_def, hval] at ha1a
        omega
      have ha_last : a.val = n - 1 := by
        have : (a + 1).val = 0 := by rw [ha1_zero, Fin.val_zero]
        rw [Fin.val_add, h1] at this
        have hdvd : n ∣ a.val + 1 := Nat.dvd_of_mod_eq_zero this
        have hle : n ≤ a.val + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
        have hlt : a.val < n := a.isLt
        omega
      rw [Fin.le_def] at hax
      exact Or.inl (Fin.ext (by omega))
  · rintro (rfl | h)
    · exact btw_refl_left _ _
    · rw [h]
      exact btw_refl_right _ _

/-- Every cycle graph `cycleGraph n` is a circular-arc graph. -/
theorem isCircularArcGraph_cycleGraph (n : ℕ) : (cycleGraph n).IsCircularArcGraph := by
  rcases le_or_gt n 2 with hn2 | hn3
  · match n with
    | 0 =>
      refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
      ext i
      exact Fin.elim0 i
    | 1 =>
      refine ⟨fun _ ↦ .singleton 0, ?_⟩
      ext u v
      simp [Subsingleton.elim u v]
    | 2 =>
      rw [cycleGraph_two_eq_top]
      exact isCircularArcGraph_completeGraph (Fin 2)
  · have : NeZero n := ⟨by omega⟩
    refine IsCircularArcGraphOn.isCircularArcGraph (S := Fin n)
      ⟨fun i ↦ .interval i (i + 1), ?_⟩
    ext i j
    rw [circularArcGraph_adj]
    have h1 : (1 : Fin n) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      rw [Fin.val_one' n, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hne_succ : ∀ a : Fin n, a ≠ a + 1 := fun a h ↦
      h1 (add_left_cancel (a := a) (by simpa using h.symm))
    have hmem : ∀ a x : Fin n,
        x ∈ (Order.Circular.CircularArc.interval a (a + 1)).carrier ↔ x = a ∨ x = a + 1 := by
      intro a x
      rw [Order.Circular.CircularArc.carrier_interval,
        Order.Circular.ClosedArc.carrier_eq_cIcc_of_isProper
          ((Order.Circular.ClosedArc.isProper_iff _).mpr (hne_succ a)), Set.mem_cIcc]
      exact btw_fin_succ_iff hn3 a x
    have hinter : ((Order.Circular.CircularArc.interval i (i + 1)).carrier ∩
        (Order.Circular.CircularArc.interval j (j + 1)).carrier).Nonempty ↔
        (i = j ∨ i = j + 1) ∨ (j = i ∨ j = i + 1) := by
      rw [Order.Circular.CircularArc.carrier_interval, Order.Circular.CircularArc.carrier_interval,
        Order.Circular.ClosedArc.inter_carrier_nonempty_iff,
        Order.Circular.ClosedArc.mk_leftEndpoint, Order.Circular.ClosedArc.mk_leftEndpoint,
        ← Order.Circular.CircularArc.carrier_interval,
        ← Order.Circular.CircularArc.carrier_interval, hmem j i, hmem i j]
    rw [hinter]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [cycleGraph_adj]
    constructor
    · rintro (hsub | hsub)
      · refine ⟨fun hij ↦ ?_, Or.inl (Or.inr (by rw [← hsub, add_sub_cancel]))⟩
        subst hij
        rw [sub_self] at hsub
        exact h1 hsub.symm
      · refine ⟨fun hij ↦ ?_, Or.inr (Or.inr (by rw [← hsub, add_sub_cancel]))⟩
        subst hij
        rw [sub_self] at hsub
        exact h1 hsub.symm
    · rintro ⟨hne, (rfl | h) | (rfl | h)⟩
      · exact (hne rfl).elim
      · exact Or.inl (by rw [h, add_sub_cancel_left])
      · exact (hne rfl).elim
      · exact Or.inr (by rw [h, add_sub_cancel_left])

/-- The `4`-cycle `cycleGraph 4` is a circular-arc graph. -/
theorem isCircularArcGraph_cycleGraph_four : (cycleGraph 4).IsCircularArcGraph :=
  isCircularArcGraph_cycleGraph 4

/-- The `5`-cycle `cycleGraph 5` is a circular-arc graph. -/
theorem isCircularArcGraph_cycleGraph_five : (cycleGraph 5).IsCircularArcGraph :=
  isCircularArcGraph_cycleGraph 5

/-- Negative witness: the complete bipartite graph `K₂,₃`
(`completeBipartiteGraph (Fin 2) (Fin 3)`) is not a circular-arc graph on any
`CircularOrder` `S`. -/
theorem not_isCircularArcGraphOn_completeBipartiteGraph_two_three (S : Type*) [CircularOrder S] :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsCircularArcGraphOn S := by
  rintro ⟨X, hG⟩
  have hAdj : ∀ (a : Fin 2) (b : Fin 3),
      ((X (.inl a)).carrier ∩ (X (.inr b)).carrier).Nonempty := fun a b ↦ by
    have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl a) (.inr b) := by simp
    rw [hG, circularArcGraph_adj] at hadj
    exact hadj.2
  have hDisjL : Disjoint (X (.inl 0)).carrier (X (.inl 1)).carrier := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inl 0) (.inl 1) := by
      rw [hG, circularArcGraph_adj]
      exact ⟨by simp, hne⟩
    simp at hadj
  have hDisjR : ∀ {b₁ b₂ : Fin 3}, b₁ ≠ b₂ →
      Disjoint (X (.inr b₁)).carrier (X (.inr b₂)).carrier := fun {b₁ b₂} hne ↦ by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hinter
    have hadj : (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (.inr b₁) (.inr b₂) := by
      rw [hG, circularArcGraph_adj]
      exact ⟨by simp [hne], hinter⟩
    simp at hadj
  have hclosed0 : ∃ I₀ : Order.Circular.ClosedArc S, X (.inl 0) = .closed I₀ := by
    cases hX0 : X (.inl 0) with
    | closed I₀ => exact ⟨I₀, rfl⟩
    | full =>
      obtain ⟨y, hy1, _⟩ := hAdj 1 0
      have hmem : y ∈ (X (.inl 0)).carrier ∩ (X (.inl 1)).carrier := by
        rw [hX0]; exact ⟨Set.mem_univ y, hy1⟩
      exact absurd (hDisjL.inter_eq ▸ hmem) (Set.notMem_empty y)
  have hclosed1 : ∃ I₁ : Order.Circular.ClosedArc S, X (.inl 1) = .closed I₁ := by
    cases hX1 : X (.inl 1) with
    | closed I₁ => exact ⟨I₁, rfl⟩
    | full =>
      obtain ⟨y, hy0, _⟩ := hAdj 0 0
      have hmem : y ∈ (X (.inl 0)).carrier ∩ (X (.inl 1)).carrier := by
        rw [hX1]; exact ⟨hy0, Set.mem_univ y⟩
      exact absurd (hDisjL.inter_eq ▸ hmem) (Set.notMem_empty y)
  obtain ⟨I₀, hX0⟩ := hclosed0
  obtain ⟨I₁, hX1⟩ := hclosed1
  rw [hX0, hX1, Order.Circular.CircularArc.carrier_closed,
    Order.Circular.CircularArc.carrier_closed] at hDisjL
  have hcross : ∀ j : Fin 3, I₀.leftEndpoint ∈ (X (.inr j)).carrier ∨
      I₀.rightEndpoint ∈ (X (.inr j)).carrier := by
    intro j
    have h0 := hAdj 0 j
    have h1 := hAdj 1 j
    rw [hX0, Order.Circular.CircularArc.carrier_closed, Set.inter_comm] at h0
    rw [hX1, Order.Circular.CircularArc.carrier_closed, Set.inter_comm] at h1
    exact Order.Circular.CircularArc.endpoint_mem_of_inter_disjoint hDisjL h0 h1
  rcases hcross 0 with h0 | h0 <;> rcases hcross 1 with h1 | h1 <;> rcases hcross 2 with h2 | h2
  · exact (hDisjR (by decide : (0 : Fin 3) ≠ 1)).notMem_of_mem_left h0 h1
  · exact (hDisjR (by decide : (0 : Fin 3) ≠ 1)).notMem_of_mem_left h0 h1
  · exact (hDisjR (by decide : (0 : Fin 3) ≠ 2)).notMem_of_mem_left h0 h2
  · exact (hDisjR (by decide : (1 : Fin 3) ≠ 2)).notMem_of_mem_left h1 h2
  · exact (hDisjR (by decide : (1 : Fin 3) ≠ 2)).notMem_of_mem_left h1 h2
  · exact (hDisjR (by decide : (0 : Fin 3) ≠ 2)).notMem_of_mem_left h0 h2
  · exact (hDisjR (by decide : (0 : Fin 3) ≠ 1)).notMem_of_mem_left h0 h1
  · exact (hDisjR (by decide : (0 : Fin 3) ≠ 1)).notMem_of_mem_left h0 h1

/-- Negative witness: `K₂,₃` (`completeBipartiteGraph (Fin 2) (Fin 3)`) is not a circular-arc
graph. -/
theorem not_isCircularArcGraph_completeBipartiteGraph_two_three :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 3)).IsCircularArcGraph :=
  not_isCircularArcGraphOn_completeBipartiteGraph_two_three Real.Angle

end Witnesses

end SimpleGraph

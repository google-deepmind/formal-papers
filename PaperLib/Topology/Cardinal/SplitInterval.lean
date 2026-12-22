module

public import PaperLib.Topology.Cardinal.ProductWeightCellularity
public import PaperLib.Topology.Cardinal.Spread
public import PaperLib.Topology.Cardinal.Tightness
public import Mathlib.Data.Fintype.Order
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.Cardinal.SeparatedSeq
import Mathlib.Analysis.Real.Cardinality

/-!
# S-Spaces, Strong S-Spaces, and Alexandroff's Double-Arrow Split Interval

This module introduces regular $S$-spaces (`TopologicalSpace.IsSSpace`) and strong $S$-spaces
(`TopologicalSpace.IsStrongSSpace`), establishes their transfer across embeddings and
homeomorphisms and the non-existence of metrizable $S$-spaces (including $\mathbb{R}$), and
constructs Alexandroff's double-arrow split interval (`TopologicalSpace.SplitInterval`) as
$[0, 1] \times_{\mathrm{lex}} \mathrm{Bool}$ with its complete linear order and order topology,
evaluating $hd(S) = hl(S) = s(S) = \aleph_0$, $w(S) = \mathfrak{c}$, $s(S \times S) = \mathfrak{c}$,
non-metrizability, and `¬ IsSSpace SplitInterval`.

## Main declarations

- `TopologicalSpace.IsSSpace`, `TopologicalSpace.IsStrongSSpace`,
  `TopologicalSpace.IsStrongSSpace.isSSpace`: regular and strong $S$-spaces with unfolding APIs.
- `Homeomorph.isSSpace_iff`, `Homeomorph.isStrongSSpace_iff`: homeomorphism invariance of
  $S$-spaces and strong $S$-spaces.
- `TopologicalSpace.not_isSSpace_of_metrizableSpace`,
  `TopologicalSpace.not_isStrongSSpace_of_metrizableSpace`, `TopologicalSpace.not_isSSpace_real`,
  `TopologicalSpace.not_isStrongSSpace_real`: non-metrizability of $S$-spaces and $\mathbb{R}$
  witnesses.
- `TopologicalSpace.SplitInterval`, `TopologicalSpace.SplitInterval.mk`,
  `TopologicalSpace.SplitInterval.coord`, `TopologicalSpace.SplitInterval.side`,
  `TopologicalSpace.SplitInterval.flipHomeomorph`,
  `TopologicalSpace.SplitInterval.mk_eq_continuum`,
  `TopologicalSpace.SplitInterval.isClopen_Iic_false`,
  `TopologicalSpace.SplitInterval.isClopen_Ici_true`,
  `TopologicalSpace.SplitInterval.hereditaryDensity_eq_aleph0`,
  `TopologicalSpace.SplitInterval.hereditaryLindelofDegree_eq_aleph0`,
  `TopologicalSpace.SplitInterval.topologicalSpread_eq_aleph0`,
  `TopologicalSpace.SplitInterval.topologicalWeight_eq_continuum`,
  `TopologicalSpace.SplitInterval.not_metrizableSpace`,
  `TopologicalSpace.SplitInterval.topologicalSpread_prod_self`,
  `TopologicalSpace.SplitInterval.not_isSSpace`:
  Alexandroff's split interval, complete linear order, order-reversing involution, and invariants.
-/

@[expose] public section

namespace TopologicalSpace

open PaperLib.TopologicalSpace

section SSpace

open Cardinal Set Topology

universe u

/-- A regular Hausdorff ($T_3$) topological space $X$ is an *$S$-space* if it is hereditarily
separable ($hd(X) \le \aleph_0$) and not hereditarily Lindelöf ($\aleph_0 < hl(X)$). -/
def IsSSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T3Space X ∧ hereditaryDensity X ≤ Cardinal.aleph0 ∧
    Cardinal.aleph0 < hereditaryLindelofDegree X

lemma isSSpace_def {X : Type u} [TopologicalSpace X] :
    IsSSpace X = (T3Space X ∧ hereditaryDensity X ≤ Cardinal.aleph0 ∧
      Cardinal.aleph0 < hereditaryLindelofDegree X) := rfl

@[simp, grind =]
lemma isSSpace_iff {X : Type u} [TopologicalSpace X] :
    IsSSpace X ↔ T3Space X ∧ hereditaryDensity X ≤ Cardinal.aleph0 ∧
      Cardinal.aleph0 < hereditaryLindelofDegree X := Iff.rfl

/-- Every $S$-space is a $T_3$ space. -/
theorem IsSSpace.t3Space {X : Type u} [TopologicalSpace X] (h : IsSSpace X) : T3Space X := h.1

/-- Every $S$-space has countable hereditary density ($hd(X) \le \aleph_0$). -/
theorem IsSSpace.hereditaryDensity_le_aleph0 {X : Type u} [TopologicalSpace X] (h : IsSSpace X) :
    hereditaryDensity X ≤ Cardinal.aleph0 := h.2.1

/-- Every $S$-space has uncountable hereditary Lindelöf degree ($\aleph_0 < hl(X)$). -/
theorem IsSSpace.aleph0_lt_hereditaryLindelofDegree {X : Type u} [TopologicalSpace X]
    (h : IsSSpace X) : Cardinal.aleph0 < hereditaryLindelofDegree X := h.2.2

/-- A regular Hausdorff ($T_3$) topological space $X$ is a *strong $S$-space* if every finite
power $X^n$ is hereditarily separable ($hd(\mathrm{Fin}\,n \to X) \le \aleph_0$) and
$\aleph_0 < hl(X)$. -/
def IsStrongSSpace (X : Type u) [TopologicalSpace X] : Prop :=
  T3Space X ∧ (∀ n : ℕ, hereditaryDensity (Fin n → X) ≤ Cardinal.aleph0) ∧
    Cardinal.aleph0 < hereditaryLindelofDegree X

lemma isStrongSSpace_def {X : Type u} [TopologicalSpace X] :
    IsStrongSSpace X = (T3Space X ∧ (∀ n : ℕ, hereditaryDensity (Fin n → X) ≤ Cardinal.aleph0) ∧
      Cardinal.aleph0 < hereditaryLindelofDegree X) := rfl

@[simp, grind =]
lemma isStrongSSpace_iff {X : Type u} [TopologicalSpace X] :
    IsStrongSSpace X ↔ T3Space X ∧ (∀ n : ℕ, hereditaryDensity (Fin n → X) ≤ Cardinal.aleph0) ∧
      Cardinal.aleph0 < hereditaryLindelofDegree X := Iff.rfl

/-- Every strong $S$-space is a $T_3$ space. -/
theorem IsStrongSSpace.t3Space {X : Type u} [TopologicalSpace X] (h : IsStrongSSpace X) :
    T3Space X := h.1

/-- Every finite power of a strong $S$-space has countable hereditary density. -/
theorem IsStrongSSpace.hereditaryDensity_pi_le_aleph0 {X : Type u} [TopologicalSpace X]
    (h : IsStrongSSpace X) (n : ℕ) : hereditaryDensity (Fin n → X) ≤ Cardinal.aleph0 := h.2.1 n

/-- Every strong $S$-space has uncountable hereditary Lindelöf degree ($\aleph_0 < hl(X)$). -/
theorem IsStrongSSpace.aleph0_lt_hereditaryLindelofDegree {X : Type u} [TopologicalSpace X]
    (h : IsStrongSSpace X) : Cardinal.aleph0 < hereditaryLindelofDegree X := h.2.2

/-- Every strong $S$-space is an $S$-space. -/
theorem IsStrongSSpace.isSSpace {X : Type u} [TopologicalSpace X] (h : IsStrongSSpace X) :
    IsSSpace X := by
  refine isSSpace_iff.mpr ⟨h.t3Space, ?_, h.aleph0_lt_hereditaryLindelofDegree⟩
  rw [← (Homeomorph.funUnique (Fin 1) X).hereditaryDensity_eq]
  exact h.hereditaryDensity_pi_le_aleph0 1

/-- Homeomorphic topological spaces in the same universe simultaneously satisfy or fail
`TopologicalSpace.IsSSpace`. -/
theorem _root_.Homeomorph.isSSpace_iff {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsSSpace X ↔ IsSSpace Y :=
  ⟨fun ⟨_, hhd, hhl⟩ ↦ ⟨e.t3Space, e.hereditaryDensity_eq ▸ hhd,
      e.hereditaryLindelofDegree_eq ▸ hhl⟩,
    fun ⟨_, hhd, hhl⟩ ↦ ⟨e.symm.t3Space, e.hereditaryDensity_eq.symm ▸ hhd,
      e.hereditaryLindelofDegree_eq.symm ▸ hhl⟩⟩

/-- Homeomorphic topological spaces in the same universe simultaneously satisfy or fail
`TopologicalSpace.IsStrongSSpace`. -/
theorem _root_.Homeomorph.isStrongSSpace_iff {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsStrongSSpace X ↔ IsStrongSSpace Y := by
  have hpi : ∀ n : ℕ, hereditaryDensity (Fin n → X) = hereditaryDensity (Fin n → Y) :=
    fun n ↦ (Homeomorph.piCongrRight fun _ : Fin n ↦ e).hereditaryDensity_eq
  exact ⟨fun ⟨_, hhd, hhl⟩ ↦ ⟨e.t3Space, fun n ↦ hpi n ▸ hhd n,
      e.hereditaryLindelofDegree_eq ▸ hhl⟩,
    fun ⟨_, hhd, hhl⟩ ↦ ⟨e.symm.t3Space, fun n ↦ (hpi n).symm ▸ hhd n,
      e.hereditaryLindelofDegree_eq.symm ▸ hhl⟩⟩

/-- No metrizable topological space is an $S$-space. -/
theorem not_isSSpace_of_metrizableSpace {X : Type u} [TopologicalSpace X] [MetrizableSpace X] :
    ¬ IsSSpace X := by
  intro h
  have hd : topologicalDensity X ≤ Cardinal.aleph0 :=
    (topologicalDensity_le_hereditaryDensity X).trans h.hereditaryDensity_le_aleph0
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  have hsep : SeparableSpace X :=
    ⟨⟨D, Cardinal.le_aleph0_iff_set_countable.mp (hDcard.symm ▸ hd), hDdense⟩⟩
  let _instU : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have _hcg : (uniformity X).IsCountablyGenerated :=
    pseudoMetrizableSpaceUniformity_countably_generated X
  have hsc : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis X
  have hhl : hereditaryLindelofDegree X ≤ Cardinal.aleph0 :=
    ((hereditaryLindelofDegree_le_networkWeight X).trans
      (networkWeight_le_topologicalWeight X)).trans
      ((topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
        (Cardinal.le_aleph0_iff_set_countable.mpr hBcnt))
  exact not_le_of_gt h.aleph0_lt_hereditaryLindelofDegree hhl

/-- No metrizable topological space is a strong $S$-space. -/
theorem not_isStrongSSpace_of_metrizableSpace {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] : ¬ IsStrongSSpace X :=
  fun h ↦ not_isSSpace_of_metrizableSpace h.isSSpace

/-- Non-tautology witness: the real line $\mathbb{R}$ is not an $S$-space. -/
theorem not_isSSpace_real : ¬ IsSSpace ℝ := not_isSSpace_of_metrizableSpace

/-- Non-tautology witness: the real line $\mathbb{R}$ is not a strong $S$-space. -/
theorem not_isStrongSSpace_real : ¬ IsStrongSSpace ℝ := not_isStrongSSpace_of_metrizableSpace

end SSpace

/-! ### Alexandroff's double-arrow split interval -/

section SplitInterval

open Cardinal Set Topology

/-- Alexandroff's *double-arrow split interval* $[0, 1] \times_{\mathrm{lex}} \mathrm{Bool}$,
defined as the lexicographic product of `Set.Icc (0 : ℝ) 1` and `Bool` with its intrinsic order
topology. -/
def SplitInterval : Type := Set.Icc (0 : ℝ) 1 ×ₗ Bool

namespace SplitInterval

/-- Construct a point of `SplitInterval` from a coordinate in $[0, 1]$ and a sheet `b : Bool`. -/
def mk (t : Set.Icc (0 : ℝ) 1) (b : Bool) : SplitInterval := toLex (t, b)

lemma mk_def (t : Set.Icc (0 : ℝ) 1) (b : Bool) : mk t b = toLex (t, b) := rfl

/-- Horizontal coordinate projection `SplitInterval → Set.Icc (0 : ℝ) 1`. -/
def coord (p : SplitInterval) : Set.Icc (0 : ℝ) 1 := (ofLex p).1

lemma coord_def (p : SplitInterval) : p.coord = (ofLex p).1 := rfl

/-- Sheet projection `SplitInterval → Bool` (`false` lower sheet, `true` upper sheet). -/
def side (p : SplitInterval) : Bool := (ofLex p).2

lemma side_def (p : SplitInterval) : p.side = (ofLex p).2 := rfl

@[simp, grind =] lemma coord_mk (t : Set.Icc (0 : ℝ) 1) (b : Bool) : (mk t b).coord = t := rfl

@[simp, grind =] lemma side_mk (t : Set.Icc (0 : ℝ) 1) (b : Bool) : (mk t b).side = b := rfl

@[simp, grind =] lemma mk_coord_side (p : SplitInterval) : mk p.coord p.side = p := rfl

/-- Coordinatewise extensionality on `SplitInterval`. -/
@[ext]
theorem ext {p q : SplitInterval} (h₁ : p.coord = q.coord) (h₂ : p.side = q.side) : p = q :=
  Prod.ext h₁ h₂

/-- Lexicographic linear order on `SplitInterval`. -/
noncomputable instance instLinearOrder : LinearOrder SplitInterval :=
  inferInstanceAs (LinearOrder (Set.Icc (0 : ℝ) 1 ×ₗ Bool))

/-- Bounded order on `SplitInterval` with `⊥ = mk 0 false` and `⊤ = mk 1 true`. -/
noncomputable instance instBoundedOrder : BoundedOrder SplitInterval :=
  inferInstanceAs (BoundedOrder (Set.Icc (0 : ℝ) 1 ×ₗ Bool))

/-- Every subset of `SplitInterval` admits a least upper bound. -/
theorem exists_isLUB (S : Set SplitInterval) : ∃ s : SplitInterval, IsLUB S s := by
  classical
  by_cases hS : S.Nonempty
  · set xs : Set ℝ := (fun p : SplitInterval ↦ (p.coord : ℝ)) '' S
    have hs_lub : IsLUB xs (sSup xs) :=
      isLUB_csSup (hS.image _) ⟨1, fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.coord.property.2⟩
    let t : Set.Icc (0 : ℝ) 1 :=
      ⟨sSup xs, hS.elim fun p hp ↦ p.coord.property.1.trans (hs_lub.1 ⟨p, hp, rfl⟩),
        hs_lub.2 fun _ ⟨q, _, hq⟩ ↦ hq ▸ q.coord.property.2⟩
    refine ⟨if mk t true ∈ S then mk t true else mk t false, ?_, ?_⟩
    · intro p hp
      have hcoord : p.coord ≤ t := Subtype.coe_le_coe.mp (hs_lub.1 ⟨p, hp, rfl⟩)
      split_ifs with htrue
      · rcases hcoord.lt_or_eq with hlt | heq
        · exact Prod.Lex.toLex_le_toLex.mpr (.inl hlt)
        · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨heq, Bool.le_true p.side⟩)
      · rcases hcoord.lt_or_eq with hlt | heq
        · exact Prod.Lex.toLex_le_toLex.mpr (.inl hlt)
        · have hside : p.side = false := by
            by_contra hne
            have hpt : p.side = true := Bool.eq_true_of_not_eq_false hne
            exact htrue ((ext heq.symm hpt.symm : mk t true = p) ▸ hp)
          exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨heq, hside.le⟩)
    · intro u hu
      have hcoord : t ≤ u.coord := Subtype.coe_le_coe.mp <|
        hs_lub.2 fun _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ Prod.Lex.monotone_fst _ _ (hu hp)
      split_ifs with htrue
      · exact hu htrue
      · rcases hcoord.lt_or_eq with hlt | heq
        · exact Prod.Lex.toLex_le_toLex.mpr (.inl hlt)
        · exact Prod.Lex.toLex_le_toLex.mpr (.inr ⟨heq, Bool.false_le u.side⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hS]
    exact ⟨⊥, fun _ h ↦ False.elim h, fun _ _ ↦ bot_le⟩

/-- Complete linear order structure on `SplitInterval` matching the underlying lexicographic
linear and bounded order, with `⊥ = mk 0 false` and `⊤ = mk 1 true`. -/
noncomputable instance instCompleteLinearOrder : CompleteLinearOrder SplitInterval :=
  { __ := instLinearOrder
    __ := instBoundedOrder
    __ := LinearOrder.toBiheytingAlgebra _
    sSup := fun S ↦ (exists_isLUB S).choose
    isLUB_sSup := fun S ↦ (exists_isLUB S).choose_spec
    sInf := fun S ↦ (exists_isLUB (lowerBounds S)).choose
    isGLB_sInf := fun S ↦ isLUB_lowerBounds.mp (exists_isLUB (lowerBounds S)).choose_spec }

/-- Default element `⊥ = mk 0 false` on `SplitInterval`. -/
noncomputable instance instInhabited : Inhabited SplitInterval := ⟨⊥⟩

/-- `SplitInterval` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivial : Nontrivial SplitInterval :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg (fun p : SplitInterval ↦ (p.coord : ℝ)) h)⟩⟩

/-- Order topology on `SplitInterval` induced by its lexicographic linear order. -/
noncomputable instance instTopologicalSpace : TopologicalSpace SplitInterval :=
  Preorder.topology SplitInterval

/-- `SplitInterval` carries the order topology of its lexicographic order. -/
instance instOrderTopology : OrderTopology SplitInterval := ⟨rfl⟩

@[simp, grind =]
theorem le_iff {p q : SplitInterval} :
    p ≤ q ↔ p.coord < q.coord ∨ p.coord = q.coord ∧ p.side ≤ q.side := Prod.Lex.le_iff

@[simp, grind =]
theorem lt_iff {p q : SplitInterval} :
    p < q ↔ p.coord < q.coord ∨ p.coord = q.coord ∧ p.side < q.side := Prod.Lex.lt_iff

lemma bot_def : (⊥ : SplitInterval) = mk 0 false := rfl

lemma top_def : (⊤ : SplitInterval) = mk 1 true := rfl

@[simp, grind =] lemma coord_bot : (⊥ : SplitInterval).coord = 0 := rfl

@[simp, grind =] lemma side_bot : (⊥ : SplitInterval).side = false := rfl

@[simp, grind =] lemma coord_top : (⊤ : SplitInterval).coord = 1 := rfl

@[simp, grind =] lemma side_top : (⊤ : SplitInterval).side = true := rfl

private lemma flip_lt_flip_iff {p q : SplitInterval} :
    mk (unitInterval.symm p.coord) (!p.side) <
      mk (unitInterval.symm q.coord) (!q.side) ↔ q < p := by
  rw [lt_iff, lt_iff]
  simp only [coord_mk, side_mk, unitInterval.symm_lt_symm, unitInterval.symm_inj]
  have hb : ((!p.side) < !q.side) ↔ q.side < p.side := by cases p.side <;> cases q.side <;> decide
  rw [hb, eq_comm]

private lemma continuous_flipFun :
    Continuous (fun p : SplitInterval ↦ mk (unitInterval.symm p.coord) (!p.side)) := by
  rw [OrderTopology.continuous_iff]
  intro a
  set b : SplitInterval := mk (unitInterval.symm a.coord) (!a.side)
  have ha : a = mk (unitInterval.symm b.coord) (!b.side) := by ext <;> simp [b]
  refine ⟨?_, ?_⟩
  · convert isOpen_Iio (a := b) using 1
    ext p; simp only [mem_preimage, mem_Ioi, mem_Iio]; conv_lhs => rw [ha]
    exact flip_lt_flip_iff
  · convert isOpen_Ioi (a := b) using 1
    ext p; simp only [mem_preimage, mem_Iio, mem_Ioi]; conv_lhs => rw [ha]
    exact flip_lt_flip_iff

/-- The order-reversing involution $(t, b) \mapsto (1 - t, \neg b)$ as a self-inverse
homeomorphism `SplitInterval ≃ₜ SplitInterval` exchanging the lower and upper sheets. -/
noncomputable def flipHomeomorph : SplitInterval ≃ₜ SplitInterval where
  toFun p := mk (unitInterval.symm p.coord) (!p.side)
  invFun p := mk (unitInterval.symm p.coord) (!p.side)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by exact continuous_flipFun
  continuous_invFun := by exact continuous_flipFun

@[simp, grind =]
theorem flipHomeomorph_apply (p : SplitInterval) :
    flipHomeomorph p = mk (unitInterval.symm p.coord) (!p.side) := rfl

@[simp, grind =]
theorem flipHomeomorph_symm : flipHomeomorph.symm = flipHomeomorph := rfl

theorem flipHomeomorph_flipHomeomorph (p : SplitInterval) :
    flipHomeomorph (flipHomeomorph p) = p := flipHomeomorph.left_inv p

theorem flipHomeomorph_lt_iff {p q : SplitInterval} :
    flipHomeomorph p < flipHomeomorph q ↔ q < p := flip_lt_flip_iff

theorem flipHomeomorph_le_iff {p q : SplitInterval} :
    flipHomeomorph p ≤ flipHomeomorph q ↔ q ≤ p := by
  simp only [← not_lt, flipHomeomorph_lt_iff]

/-- The double-arrow split interval has cardinality continuum ($\#S = \mathfrak{c}$). -/
theorem mk_eq_continuum : #SplitInterval = 𝔠 := by
  let e : SplitInterval ≃ Set.Icc (0 : ℝ) 1 × Bool := ⟨ofLex, toLex, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Cardinal.mk_congr e, Cardinal.mk_prod, Cardinal.lift_uzero,
    Cardinal.mk_Icc_real zero_lt_one, Cardinal.mk_bool, Cardinal.lift_ofNat,
    Cardinal.continuum_mul_ofNat]

/-- `SplitInterval` is infinite. -/
instance instInfinite : Infinite SplitInterval :=
  Cardinal.infinite_iff.mpr (mk_eq_continuum ▸ Cardinal.aleph0_le_continuum)

/-- The closed initial segment `Set.Iic (mk t false)` equals the open ray `Set.Iio (mk t true)`. -/
theorem Iic_mk_false_eq_Iio_mk_true (t : Set.Icc (0 : ℝ) 1) :
    Set.Iic (mk t false) = Set.Iio (mk t true) := by
  ext p; simp only [mem_Iic, mem_Iio, le_iff, lt_iff, coord_mk, side_mk]
  have hb : (p.side ≤ false) ↔ p.side < true := by cases p.side <;> decide
  rw [hb]

/-- The closed final segment `Set.Ici (mk t true)` equals the open ray `Set.Ioi (mk t false)`. -/
theorem Ici_mk_true_eq_Ioi_mk_false (t : Set.Icc (0 : ℝ) 1) :
    Set.Ici (mk t true) = Set.Ioi (mk t false) := by
  ext p; simp only [mem_Ici, mem_Ioi, le_iff, lt_iff, coord_mk, side_mk]
  have hb : (true ≤ p.side) ↔ false < p.side := by cases p.side <;> decide
  rw [hb]

/-- For every $t \in [0, 1]$, the initial ray `Set.Iic (mk t false)` is clopen in
`SplitInterval`. -/
theorem isClopen_Iic_false (t : Set.Icc (0 : ℝ) 1) : IsClopen (Set.Iic (mk t false)) :=
  ⟨isClosed_Iic, Iic_mk_false_eq_Iio_mk_true t ▸ isOpen_Iio⟩

/-- For every $t \in [0, 1]$, the final ray `Set.Ici (mk t true)` is clopen in `SplitInterval`. -/
theorem isClopen_Ici_true (t : Set.Icc (0 : ℝ) 1) : IsClopen (Set.Ici (mk t true)) :=
  ⟨isClosed_Ici, Ici_mk_true_eq_Ioi_mk_false t ▸ isOpen_Ioi⟩

private lemma exists_countable_dense_upper (Y : Set SplitInterval) :
    ∃ D : Set SplitInterval, D ⊆ Y ∧ D.Countable ∧ ∀ p ∈ Y, p.side = true →
      ∀ U : Set SplitInterval, IsOpen U → p ∈ U → (U ∩ D).Nonempty := by
  let S : Set ℝ := {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, mk ⟨x, hx⟩ true ∈ Y}
  obtain ⟨D₀, hD₀cnt, hD₀sub, hSD₀⟩ := exists_countable_dense_subset S
  let I : Set ℝ := {x ∈ S | ∃ z : ℝ, x < z ∧ ∀ y ∈ S, x < y → z ≤ y}
  have hIcnt : I.Countable := countable_image_lt_image_Ioi_within S id
  let D : Set SplitInterval := {q ∈ Y | q.side = true ∧ (q.coord : ℝ) ∈ D₀ ∪ I}
  refine ⟨D, fun _ hq ↦ hq.1, ?_, ?_⟩
  · have hinj : InjOn (fun q : SplitInterval ↦ (q.coord : ℝ)) D := fun q₁ hq₁ q₂ hq₂ hcoe ↦
      ext (Subtype.ext hcoe) (hq₁.2.1.trans hq₂.2.1.symm)
    exact MapsTo.countable_of_injOn (fun _ hq ↦ hq.2.2) hinj (hD₀cnt.union hIcnt)
  · intro p hpY hpside U hUo hpU
    have hpS : (p.coord : ℝ) ∈ S := ⟨p.coord.property, by rwa [← hpside, mk_coord_side]⟩
    by_cases hpI : (p.coord : ℝ) ∈ I
    · exact ⟨p, hpU, hpY, hpside, Or.inr hpI⟩
    · have hp_ne_one : (p.coord : ℝ) ≠ 1 := fun h1 ↦ hpI
        ⟨hpS, 2, by rw [h1]; exact one_lt_two, fun _ hy hlt ↦
          False.elim (lt_irrefl (1 : ℝ) ((h1 ▸ hlt).trans_le hy.1.2))⟩
      have hplt : p < ⊤ :=
        lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (lt_of_le_of_ne p.coord.property.2 hp_ne_one)))
      obtain ⟨v, hpv, hvU⟩ := exists_Ico_subset_of_mem_nhds (hUo.mem_nhds hpU) ⟨⊤, hplt⟩
      have hpcv : p.coord < v.coord := by
        rcases lt_iff.mp hpv with hlt | ⟨-, hside⟩
        · exact hlt
        · rw [hpside] at hside
          exact False.elim (Bool.lt_irrefl _ (hside.trans_le (Bool.le_true _)))
      have hnex : ¬ ∃ z : ℝ, (p.coord : ℝ) < z ∧
          ∀ y ∈ S, (p.coord : ℝ) < y → z ≤ y := fun hex ↦ hpI ⟨hpS, hex⟩
      push Not at hnex
      obtain ⟨u, huS, hpu, huv⟩ := hnex (v.coord : ℝ) hpcv
      obtain ⟨d, hdu, hdD₀⟩ := mem_closure_iff.mp (hSD₀ huS)
        (Set.Ioo (p.coord : ℝ) (v.coord : ℝ)) isOpen_Ioo ⟨hpu, huv⟩
      obtain ⟨hd_mem, hqd⟩ := hD₀sub hdD₀
      exact ⟨mk ⟨d, hd_mem⟩ true,
        hvU ⟨(lt_iff.mpr (.inl hdu.1)).le, lt_iff.mpr (.inl hdu.2)⟩, hqd, rfl, Or.inl hdD₀⟩

/-- The hereditary density of `SplitInterval` equals $\aleph_0$ ($hd(S) = \aleph_0$). -/
theorem hereditaryDensity_eq_aleph0 : hereditaryDensity SplitInterval = Cardinal.aleph0 := by
  refine le_antisymm ?_
    (aleph0_le_topologicalDensity.trans (topologicalDensity_le_hereditaryDensity SplitInterval))
  rw [hereditaryDensity_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨Y, rfl⟩
  obtain ⟨D₁, hD₁Y, hD₁cnt, hD₁dense⟩ := exists_countable_dense_upper Y
  obtain ⟨D₂', hD₂'Y, hD₂'cnt, hD₂'dense⟩ :=
    exists_countable_dense_upper (flipHomeomorph '' Y)
  let D₂ : Set SplitInterval := flipHomeomorph ⁻¹' D₂'
  have hD₂Y : D₂ ⊆ Y := fun p hp ↦ by
    rcases hD₂'Y hp with ⟨q, hqY, hqp⟩
    exact (by simpa using congrArg flipHomeomorph hqp : q = p) ▸ hqY
  let D : Set ↥Y := Subtype.val ⁻¹' (D₁ ∪ D₂)
  have hDcnt : D.Countable :=
    (hD₁cnt.union (hD₂'cnt.preimage flipHomeomorph.injective)).preimage Subtype.coe_injective
  have hDdense : Dense D := by
    rw [dense_iff_inter_open]
    rintro W hWo ⟨⟨p, hpY⟩, hpW⟩
    rcases isOpen_induced_iff.mp hWo with ⟨U, hUo, rfl⟩
    cases hside : p.side
    · obtain ⟨q', hq'U, hq'D₂⟩ := hD₂'dense (flipHomeomorph p) (mem_image_of_mem _ hpY)
        (by simp [hside]) (flipHomeomorph '' U) (flipHomeomorph.isOpen_image.mpr hUo)
        (mem_image_of_mem _ hpW)
      rcases hq'U with ⟨q, hqU, rfl⟩
      have hqD₂ : q ∈ D₂ := by simpa [D₂] using hq'D₂
      exact ⟨⟨q, hD₂Y hqD₂⟩, hqU, Or.inr hqD₂⟩
    · obtain ⟨q, hqU, hqD₁⟩ := hD₁dense p hpY hside U hUo hpW
      exact ⟨⟨q, hD₁Y hqD₁⟩, hqU, Or.inl hqD₁⟩
  exact (topologicalDensity_le_card_of_dense hDdense).trans
    (Cardinal.le_aleph0_iff_set_countable.mpr hDcnt)

private lemma exists_countable_cover_upper (Y : Set SplitInterval) {U : ↥Y → Set SplitInterval}
    (hUo : ∀ y, IsOpen (U y)) (hyU : ∀ y, y.val ∈ U y) :
    ∃ C : Set ↥Y, C.Countable ∧
      ∀ y : ↥Y, y.val.side = true → ∃ z ∈ C, y.val ∈ U z := by
  let P : Set ↥Y := {y : ↥Y | y.val.side = true ∧ y.val.coord < 1}
  have hr : ∀ y : P, ∃ r : ℝ, (y.val.val.coord : ℝ) < r ∧
      ∀ x : ↥Y, x.val.side = true → (y.val.val.coord : ℝ) ≤ (x.val.coord : ℝ) →
        (x.val.coord : ℝ) < r → x.val ∈ U y.val := by
    intro y
    obtain ⟨v, hyv, hvU⟩ := exists_Ico_subset_of_mem_nhds
      ((hUo y.val).mem_nhds (hyU y.val)) ⟨⊤, lt_iff.mpr (.inl y.property.2)⟩
    have hycv : (y.val.val.coord : ℝ) < (v.coord : ℝ) := by
      rcases lt_iff.mp hyv with hlt | ⟨-, hside⟩
      · exact hlt
      · rw [y.property.1] at hside
        exact False.elim (Bool.lt_irrefl _ (hside.trans_le (Bool.le_true _)))
    refine ⟨(v.coord : ℝ), hycv, fun x hxside hle hlt ↦ hvU ⟨?_, lt_iff.mpr (.inl hlt)⟩⟩
    rcases lt_or_eq_of_le hle with hlt' | heq
    · exact (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hlt'))).le
    · exact le_iff.mpr (.inr ⟨Subtype.ext heq, (y.property.1.trans hxside.symm).le⟩)
  choose r hr_lt hr_mem using hr
  let J : P → Set ℝ := fun y ↦ Set.Ioo (y.val.val.coord : ℝ) (r y)
  obtain ⟨T₁, hT₁cnt, hT₁eq⟩ := isOpen_iUnion_countable J fun _ ↦ isOpen_Ioo
  let P₀ : Set P := {x : P | (x.val.val.coord : ℝ) ∉ ⋃ y : P, J y}
  let f : P → ℝ := fun x ↦ (x.val.val.coord : ℝ)
  have hfinj : Function.Injective f := fun x₁ x₂ heq ↦
    Subtype.ext (Subtype.ext (ext (Subtype.ext heq) (x₁.property.1.trans x₂.property.1.symm)))
  let S₀ : Set ℝ := f '' P₀
  have hS₀sub : S₀ ⊆ {x ∈ S₀ | ∃ z : ℝ, x < z ∧ ∀ u ∈ S₀, x < u → z ≤ u} := by
    rintro _ ⟨x, hxP₀, rfl⟩
    refine ⟨⟨x, hxP₀, rfl⟩, r x, hr_lt x, ?_⟩
    rintro _ ⟨y, hyP₀, rfl⟩ hxy
    by_contra hlt
    exact hyP₀ (Set.mem_iUnion.mpr ⟨x, hxy, not_le.mp hlt⟩)
  have hP₀cnt : P₀.Countable := MapsTo.countable_of_injOn (mapsTo_image f P₀) hfinj.injOn
    ((countable_image_lt_image_Ioi_within S₀ id).mono hS₀sub)
  let Ttop : Set ↥Y := {y : ↥Y | y.val = ⊤}
  have hTtop_cnt : Ttop.Countable :=
    Set.Subsingleton.countable fun _ ha _ hb ↦ Subtype.ext (ha.trans hb.symm)
  refine ⟨(Subtype.val '' (T₁ : Set P)) ∪ (Subtype.val '' P₀) ∪ Ttop,
    ((hT₁cnt.image _).union (hP₀cnt.image _)).union hTtop_cnt, fun y hyside ↦ ?_⟩
  by_cases hy1 : y.val.coord = 1
  · exact ⟨y, Or.inr (ext hy1 hyside), hyU y⟩
  · let yP : P := ⟨y, hyside, lt_of_le_of_ne y.val.coord.property.2 hy1⟩
    by_cases hyJ : f yP ∈ ⋃ z : P, J z
    · rw [← hT₁eq] at hyJ
      rcases Set.mem_iUnion₂.mp hyJ with ⟨z, hzT₁, hzmem⟩
      exact ⟨z.val, Or.inl (Or.inl (mem_image_of_mem _ hzT₁)),
        hr_mem z y hyside hzmem.1.le hzmem.2⟩
    · exact ⟨y, Or.inl (Or.inr ⟨yP, hyJ, rfl⟩), hyU y⟩

/-- The hereditary Lindelöf degree of `SplitInterval` equals $\aleph_0$ ($hl(S) = \aleph_0$). -/
theorem hereditaryLindelofDegree_eq_aleph0 :
    hereditaryLindelofDegree SplitInterval = Cardinal.aleph0 := by
  refine le_antisymm ?_
    ((aleph0_le_topologicalSpread SplitInterval).trans
      (topologicalSpread_le_hereditaryLindelofDegree SplitInterval))
  rw [hereditaryLindelofDegree_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨Y, rfl⟩
  rw [lindelofDegree_le_iff]
  intro 𝒰 h𝒰
  choose cov hcov_mem hycov using fun y : ↥Y ↦ h𝒰.exists_mem y
  choose W hWopen hWpre using fun y : ↥Y ↦ isOpen_induced_iff.mp (h𝒰.isOpen (hcov_mem y))
  have hyW : ∀ y : ↥Y, y.val ∈ W y := fun y ↦
    show y ∈ Subtype.val ⁻¹' W y from (hWpre y).symm ▸ hycov y
  obtain ⟨C₁, hC₁cnt, hC₁cov⟩ := exists_countable_cover_upper Y hWopen hyW
  let e := flipHomeomorph
  let Y' : Set SplitInterval := e '' Y
  let bwd : ↥Y' → ↥Y := fun z' ↦ ⟨e.symm z'.val, by
    rcases z'.property with ⟨y, hy, hyz⟩; rw [← hyz, e.symm_apply_apply]; exact hy⟩
  let W' : ↥Y' → Set SplitInterval := fun z' ↦ e '' W (bwd z')
  obtain ⟨C₂', hC₂'cnt, hC₂'cov⟩ := exists_countable_cover_upper Y'
    (fun z' ↦ e.isOpen_image.mpr (hWopen (bwd z')))
    (fun z' ↦ ⟨e.symm z'.val, hyW (bwd z'), e.apply_symm_apply z'.val⟩)
  let C : Set ↥Y := C₁ ∪ bwd '' C₂'
  refine ⟨cov '' C, by rintro _ ⟨y, -, rfl⟩; exact hcov_mem y,
    Cardinal.le_aleph0_iff_set_countable.mpr ((hC₁cnt.union (hC₂'cnt.image bwd)).image _),
    Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  cases hside : y.val.side
  · let y' : ↥Y' := ⟨e y.val, mem_image_of_mem e y.property⟩
    obtain ⟨z', hz'C₂', w, hwW, hweq⟩ := hC₂'cov y' (by simp [y', e, hside])
    have hyW' : y.val ∈ W (bwd z') := (e.injective hweq) ▸ hwW
    exact ⟨cov (bwd z'), ⟨bwd z', Or.inr (mem_image_of_mem _ hz'C₂'), rfl⟩,
      (hWpre (bwd z')) ▸ hyW'⟩
  · obtain ⟨z, hzC₁, hyW⟩ := hC₁cov y hside
    exact ⟨cov z, ⟨z, Or.inl hzC₁, rfl⟩, (hWpre z) ▸ hyW⟩

/-- The topological spread of `SplitInterval` equals $\aleph_0$ ($s(S) = \aleph_0$). -/
theorem topologicalSpread_eq_aleph0 : topologicalSpread SplitInterval = Cardinal.aleph0 :=
  le_antisymm
    ((topologicalSpread_le_hereditaryDensity SplitInterval).trans_eq hereditaryDensity_eq_aleph0)
    (aleph0_le_topologicalSpread SplitInterval)

/-- The topological weight of `SplitInterval` equals the continuum ($w(S) = \mathfrak{c}$). -/
theorem topologicalWeight_eq_continuum : topologicalWeight SplitInterval = 𝔠 := by
  refine le_antisymm ?_ ?_
  · let S₀ : Set (Set SplitInterval) := {s | ∃ a : SplitInterval, s = Set.Ioi a ∨ s = Set.Iio a}
    have hbasis : IsTopologicalBasis ((fun f ↦ ⋂₀ f) '' {f : Set (Set SplitInterval) |
        f.Finite ∧ f ⊆ S₀}) :=
      isTopologicalBasis_of_subbasis OrderTopology.topology_eq_generate_intervals
    let g : List ↥S₀ → Set SplitInterval := fun l ↦ ⋂ s ∈ l, s.val
    have hsub : (fun f ↦ ⋂₀ f) '' {f : Set (Set SplitInterval) | f.Finite ∧ f ⊆ S₀} ⊆
        Set.range g := by
      rintro _ ⟨f, ⟨hf_fin, hf_sub⟩, rfl⟩
      classical
      refine ⟨(hf_fin.preimage Subtype.coe_injective.injOn).toFinset.toList, ?_⟩
      ext p; simp only [g, mem_iInter, mem_sInter, Finset.mem_toList, Set.Finite.mem_toFinset,
        mem_preimage]
      exact ⟨fun hp s hs ↦ hp ⟨s, hf_sub hs⟩ hs, fun hp s hsf ↦ hp s.val hsf⟩
    have hS₀_card : #S₀ ≤ 𝔠 := by
      have hS₀_sub : S₀ ⊆ Set.range (Set.Ioi : SplitInterval → Set SplitInterval) ∪
          Set.range (Set.Iio : SplitInterval → Set SplitInterval) := by
        rintro s ⟨a, rfl | rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨a, rfl⟩
      refine (Cardinal.mk_le_mk_of_subset hS₀_sub).trans ((Cardinal.mk_union_le _ _).trans ?_)
      rw [← Cardinal.continuum_add_self]
      exact add_le_add (Cardinal.mk_range_le.trans_eq mk_eq_continuum)
        (Cardinal.mk_range_le.trans_eq mk_eq_continuum)
    exact (topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans
      ((Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_range_le.trans
        ((Cardinal.mk_list_le_max ↥S₀).trans (max_le Cardinal.aleph0_le_continuum hS₀_card))))
  · obtain ⟨ℬ, hℬbasis, hℬcard⟩ :=
      exists_isTopologicalBasis_card_eq_topologicalWeight SplitInterval
    rw [← hℬcard]
    let toIcc : Set.Ioo (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
        fun t ↦ ⟨t.val, t.property.1.le, t.property.2.le⟩
    have hex : ∀ t : Set.Ioo (0 : ℝ) 1, ∃ B : ↥ℬ,
        mk (toIcc t) true ∈ B.val ∧ B.val ⊆ Set.Ioi (mk (toIcc t) false) := fun t ↦ by
      have hmem : mk (toIcc t) true ∈ Set.Ioi (mk (toIcc t) false) :=
        lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)
      obtain ⟨B, hBmem, hpt, hBsub⟩ := hℬbasis.exists_subset_of_mem_open hmem isOpen_Ioi
      exact ⟨⟨B, hBmem⟩, hpt, hBsub⟩
    choose f hfmem hfsub using hex
    have hle_of_eq : ∀ {a b : Set.Ioo (0 : ℝ) 1}, f a = f b → (b : ℝ) ≤ (a : ℝ) := by
      intro a b hab
      have hlt' : mk (toIcc b) false < mk (toIcc a) true := hfsub b (hab ▸ hfmem a)
      rcases lt_iff.mp hlt' with h1 | ⟨h1, _⟩
      · exact (Subtype.coe_lt_coe.mp h1).le
      · exact (congrArg Subtype.val h1).le
    have hfinj : Function.Injective f := fun t₁ t₂ heq ↦
      Subtype.ext (le_antisymm (hle_of_eq heq.symm) (hle_of_eq heq))
    rw [← Cardinal.mk_Ioo_real zero_lt_one]
    exact Cardinal.mk_le_of_injective hfinj

/-- `SplitInterval` is not metrizable (a compact metrizable space is second-countable, whereas
$w(S) = \mathfrak{c} > \aleph_0$). -/
theorem not_metrizableSpace : ¬ MetrizableSpace SplitInterval := by
  intro hmet
  have hsc : SecondCountableTopology SplitInterval := inferInstance
  obtain ⟨B, hBcnt, -, hBbasis⟩ := exists_countable_basis SplitInterval
  have hle : topologicalWeight SplitInterval ≤ Cardinal.aleph0 :=
    (topologicalWeight_le_card_of_isTopologicalBasis hBbasis).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr hBcnt)
  rw [topologicalWeight_eq_continuum] at hle
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hle

/-- The square `SplitInterval × SplitInterval` has spread equal to the continuum
($s(S \times S) = \mathfrak{c}$). -/
theorem topologicalSpread_prod_self :
    topologicalSpread (SplitInterval × SplitInterval) = 𝔠 := by
  refine le_antisymm (topologicalSpread_le_iff.mpr fun S _ ↦ ?_) ?_
  · calc #S ≤ #(SplitInterval × SplitInterval) := mk_set_le S
      _ = #SplitInterval * #SplitInterval := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ = 𝔠 := by rw [mk_eq_continuum, Cardinal.continuum_mul_self]
  · let g : Set.Icc (0 : ℝ) 1 → SplitInterval × SplitInterval := fun t ↦ (mk t true, mk t false)
    have hginj : Function.Injective g := fun _ _ heq ↦ by
      simpa [g] using congrArg (fun p : SplitInterval × SplitInterval ↦ p.1.coord) heq
    have hdisc : DiscreteTopology ↥(Set.range g) := by
      rw [discreteTopology_subtype_iff_exists_isOpen]
      rintro ⟨_, t, rfl⟩
      refine ⟨Set.Ioi (mk t false) ×ˢ Set.Iio (mk t true), isOpen_Ioi.prod isOpen_Iio,
        ⟨lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩), lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)⟩,
        ?_⟩
      rintro _ ⟨⟨h1, h2⟩, u, rfl⟩
      have htu : t ≤ u := (lt_iff.mp h1).elim le_of_lt fun h ↦ h.1.le
      have hut : u ≤ t := (lt_iff.mp h2).elim le_of_lt fun h ↦ h.1.le
      rw [Set.mem_singleton_iff, le_antisymm htu hut]
    rw [← Cardinal.mk_Icc_real zero_lt_one, ← Cardinal.mk_range_eq g hginj]
    exact card_le_topologicalSpread_of_discreteTopology hdisc

/-- `SplitInterval` is not an $S$-space ($hl(S) = \aleph_0$). -/
theorem not_isSSpace : ¬ IsSSpace SplitInterval := fun h ↦
  not_le_of_gt h.aleph0_lt_hereditaryLindelofDegree hereditaryLindelofDegree_eq_aleph0.le

end SplitInterval

end SplitInterval

end TopologicalSpace

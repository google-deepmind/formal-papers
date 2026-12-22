module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift

import Mathlib.Tactic.Ring

/-!
# Wang Tiles, Wang Shifts, and Aperiodicity

This module develops the foundational symbolic-dynamical theory of Wang tiles and Wang tilings on
$\mathbb{Z}^2 = \mathbb{Z} \times \mathbb{Z}$, built directly on
`SymbolicDynamics.FullShift.Subshift` and `SymbolicDynamics.FullShift.Subshift.IsOfFiniteType`.

A Wang tile over horizontal (East/West) color set `I` and vertical (North/South) color set `J` is a
quadruple `t : WangTile I J` of edge colors `(east, north, west, south)` equipped with the discrete
topology. Admissible configurations on `ℤ × ℤ` satisfy `(w n).east = (w (n + (1, 0))).west` and
`(w n).north = (w (n + (0, 1))).south` at every lattice site `n : ℤ × ℤ`. For any subset
`T : Set (WangTile I J)` of tiles, we construct both the ambient Wang subshift `wangSubshift T` and
the tile-alphabet Wang subshift `wangTileSubshift T`, their shift-equivariant homeomorphism
`wangTileSubshiftHomeomorph T`, nearest-neighbor `{(0, 0), (1, 0), (0, 1)}` support-window
presentations, finite-type theorems, periodicity/aperiodicity APIs, and benchmark witnesses.

## Main declarations

* `Dynamics.WangTile`, `Dynamics.WangTile.prodEquiv`, `Dynamics.WangTile.map`: Wang tiles over `I`
  and `J`, discrete topology, quadruple equivalence, finiteness instances, and color relabeling.
* `Dynamics.IsWangConfig`, `Dynamics.IsWangTiling`, `Dynamics.wangSubshift`,
  `Dynamics.wangTileSubshift`, `Dynamics.wangTileSubshiftHomeomorph`: admissible configurations,
  valid `T`-tilings, ambient and tile-alphabet Wang subshifts, and shift-equivariant conjugacy.
* `Dynamics.hasWindow_wangTileSubshift`, `Dynamics.isOfFiniteType_wangTileSubshift`,
  `Dynamics.hasWindow_wangSubshift`, `Dynamics.isOfFiniteType_wangSubshift`: nearest-neighbor
  window presentations and finite-type structure of Wang subshifts.
* `Dynamics.IsPeriodicConfig`, `Dynamics.shift_nsmul_eq`, `Dynamics.shift_neg_eq`,
  `Dynamics.shift_zsmul_eq`, `Dynamics.HasIndependentPeriods`,
  `Dynamics.hasIndependentPeriods_iff_exists_pos_axis_periods`: periodic configurations, integer
  period multiples, and square-grid characterization of linearly independent periods on `ℤ × ℤ`.
* `SymbolicDynamics.FullShift.Subshift.IsAperiodic`, `Dynamics.WangSet.HasPeriodicTiling`,
  `Dynamics.WangSet.HasNoPeriodicTiling`, `Dynamics.WangSet.IsAperiodic`,
  `Dynamics.wangSet_isAperiodic_iff_wangSubshift`,
  `Dynamics.wangSet_isAperiodic_iff_wangTileSubshift`: aperiodic subshifts, equivariant transfer,
  and equivalence of Wang-set aperiodicity with both Wang subshifts.
* `Dynamics.unitWangSet`, `Dynamics.mismatchedWangSet`, `Dynamics.checkerboardWangSet`: positive
  monochromatic, mismatched empty-shift, and non-constant periodic checkerboard witnesses.
-/

@[expose] public section

open Set SymbolicDynamics.FullShift

namespace Dynamics

/-! ### Wang tiles, discrete product structure, and color relabeling -/

/-- A **Wang tile** with horizontal (East/West) edge colors in `I` and vertical (North/South) edge
colors in `J`. -/
@[ext]
structure WangTile (I J : Type*) where
  /-- Color of the East (right) edge. -/
  east : I
  /-- Color of the North (top) edge. -/
  north : J
  /-- Color of the West (left) edge. -/
  west : I
  /-- Color of the South (bottom) edge. -/
  south : J
  deriving DecidableEq, Repr, Inhabited

namespace WangTile

/-- `WangTile I J` carries the discrete topology (`⊥` in Mathlib's topological lattice). -/
instance instTopologicalSpace (I J : Type*) : TopologicalSpace (WangTile I J) := ⊥

/-- The topology on `WangTile I J` is discrete. -/
instance instDiscreteTopology (I J : Type*) : DiscreteTopology (WangTile I J) := ⟨rfl⟩

/-- Canonical equivalence identifying a Wang tile with `(east, north, west, south)`. -/
def prodEquiv (I J : Type*) : WangTile I J ≃ I × J × I × J where
  toFun t := (t.east, t.north, t.west, t.south)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prodEquiv_def (I J : Type*) :
    prodEquiv I J = ⟨fun t ↦ (t.east, t.north, t.west, t.south),
      fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem prodEquiv_apply {I J : Type*} (t : WangTile I J) :
    prodEquiv I J t = (t.east, t.north, t.west, t.south) := rfl

@[simp, grind =] theorem prodEquiv_symm_apply {I J : Type*} (p : I × J × I × J) :
    (prodEquiv I J).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl

/-- Over finite horizontal and vertical color sets, `WangTile I J` is finite. -/
instance instFinite (I J : Type*) [Finite I] [Finite J] : Finite (WangTile I J) :=
  Finite.of_equiv _ (prodEquiv I J).symm

/-- Canonical `Fintype` structure on `WangTile I J` induced by `WangTile.prodEquiv`. -/
noncomputable instance instFintype (I J : Type*) [Fintype I] [Fintype J] :
    Fintype (WangTile I J) :=
  Fintype.ofEquiv _ (prodEquiv I J).symm

section Map

variable {I J I' J' : Type*}

/-- Relabel horizontal colors along `f : I → I'` and vertical colors along `g : J → J'`. -/
def map (f : I → I') (g : J → J') (t : WangTile I J) : WangTile I' J' :=
  ⟨f t.east, g t.north, f t.west, g t.south⟩

theorem map_def (f : I → I') (g : J → J') (t : WangTile I J) :
    t.map f g = ⟨f t.east, g t.north, f t.west, g t.south⟩ := rfl

@[simp, grind =] theorem map_east (f : I → I') (g : J → J') (t : WangTile I J) :
    (t.map f g).east = f t.east := rfl

@[simp, grind =] theorem map_north (f : I → I') (g : J → J') (t : WangTile I J) :
    (t.map f g).north = g t.north := rfl

@[simp, grind =] theorem map_west (f : I → I') (g : J → J') (t : WangTile I J) :
    (t.map f g).west = f t.west := rfl

@[simp, grind =] theorem map_south (f : I → I') (g : J → J') (t : WangTile I J) :
    (t.map f g).south = g t.south := rfl

/-- Relabeling by identity maps acts as the identity on Wang tiles. -/
@[simp] theorem map_id (t : WangTile I J) : t.map id id = t := rfl

/-- Composition law for `WangTile.map`. -/
@[simp] theorem map_comp {I'' J'' : Type*} (f' : I' → I'') (g' : J' → J'')
    (f : I → I') (g : J → J') (t : WangTile I J) :
    (t.map f g).map f' g' = t.map (f' ∘ f) (g' ∘ g) := rfl

end Map

end WangTile

/-! ### Admissible Wang configurations, Wang subshifts, and finite-type presentations -/

private theorem hasWindow_of_threePt_rel {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Inhabited A] {X : Subshift A (ℤ × ℤ)} {R : A → A → A → Prop}
    (hX : ∀ w : ℤ × ℤ → A, w ∈ X ↔ ∀ n : ℤ × ℤ, R (w n) (w (n + (1, 0))) (w (n + (0, 1)))) :
    X.HasWindow ({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)) := by
  let W : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}
  let F : Set (Pattern A (ℤ × ℤ)) :=
    {p | p.support = W ∧ ¬ R (p.config (0, 0)) (p.config (1, 0)) (p.config (0, 1))}
  rw [Subshift.hasWindow_iff]
  refine ⟨F, fun p hp ↦ hp.1.subset, Subshift.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
  · rw [Subshift.mem_ofForbidden_iff]
    rintro p ⟨hsup, hbad⟩ n hoc
    rw [Pattern.occursInAt_iff, hsup] at hoc
    have hn00 : n + (0, 0) = n := Prod.ext (add_zero n.1) (add_zero n.2)
    have h00 : w n = p.config (0, 0) := hn00 ▸ hoc (0, 0) (by simp [W])
    have h10 : w (n + (1, 0)) = p.config (1, 0) := hoc (1, 0) (by simp [W])
    have h01 : w (n + (0, 1)) = p.config (0, 1) := hoc (0, 1) (by simp [W])
    have hwn := (hX w).mp hw n
    rw [h00, h10, h01] at hwn
    exact hbad hwn
  · rw [Subshift.mem_ofForbidden_iff] at hw
    refine (hX w).mpr fun n ↦ ?_
    by_contra hbad
    have hn00 : n + (0, 0) = n := Prod.ext (add_zero n.1) (add_zero n.2)
    let p : Pattern A (ℤ × ℤ) := Pattern.fromConfig (shift n w) W
    have hpF : p ∈ F := by
      refine ⟨Pattern.fromConfig_support _ _, ?_⟩
      have c00 : p.config (0, 0) = w n := by
        rw [Pattern.fromConfig_config_of_mem (shift n w) W (by simp [W]), shift_apply, hn00]
      have c10 : p.config (1, 0) = w (n + (1, 0)) :=
        Pattern.fromConfig_config_of_mem (shift n w) W (by simp [W])
      have c01 : p.config (0, 1) = w (n + (0, 1)) :=
        Pattern.fromConfig_config_of_mem (shift n w) W (by simp [W])
      rwa [c00, c10, c01]
    have hoc : p.occursInAt w n := by
      rw [← Pattern.fromConfig_shift_eq_iff_occursInAt, Pattern.fromConfig_support]
    exact hw p hpF n hoc

section WangSubshifts

variable {I J : Type*}

/-- A configuration `w : ℤ × ℤ → WangTile I J` is an **admissible Wang configuration** if East/West
and North/South adjacent edges match at every lattice site `n : ℤ × ℤ`. -/
def IsWangConfig (w : ℤ × ℤ → WangTile I J) : Prop :=
  ∀ n : ℤ × ℤ, (w n).east = (w (n + (1, 0))).west ∧ (w n).north = (w (n + (0, 1))).south

theorem isWangConfig_def (w : ℤ × ℤ → WangTile I J) :
    IsWangConfig w =
      ∀ n : ℤ × ℤ, (w n).east = (w (n + (1, 0))).west ∧ (w n).north = (w (n + (0, 1))).south := rfl

@[simp, grind =] theorem isWangConfig_iff {w : ℤ × ℤ → WangTile I J} :
    IsWangConfig w ↔
      ∀ n : ℤ × ℤ, (w n).east = (w (n + (1, 0))).west ∧ (w n).north = (w (n + (0, 1))).south :=
  Iff.rfl

/-- Explicit integer-coordinate formulation of `IsWangConfig` on `(x + 1, y)` and `(x, y + 1)`. -/
theorem isWangConfig_iff_int {w : ℤ × ℤ → WangTile I J} :
    IsWangConfig w ↔
      ∀ x y : ℤ, (w (x, y)).east = (w (x + 1, y)).west ∧ (w (x, y)).north = (w (x, y + 1)).south :=
  ⟨fun hw x y ↦ by simpa using hw (x, y), fun hw ⟨x, y⟩ ↦ by simpa using hw x y⟩

/-- Horizontal edge-matching equation for an admissible Wang configuration. -/
theorem IsWangConfig.east_eq_west {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) (n : ℤ × ℤ) :
    (w n).east = (w (n + (1, 0))).west := (hw n).1

/-- Vertical edge-matching equation for an admissible Wang configuration. -/
theorem IsWangConfig.north_eq_south {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) (n : ℤ × ℤ) :
    (w n).north = (w (n + (0, 1))).south := (hw n).2

/-- Admissible Wang configurations are invariant under all `ℤ × ℤ`-shifts. -/
theorem IsWangConfig.shift {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) (v : ℤ × ℤ) :
    IsWangConfig (SymbolicDynamics.FullShift.shift v w) := fun n ↦ by
  simpa only [shift_apply, add_assoc] using hw (v + n)

/-- Color relabelings preserve admissible Wang configurations. -/
theorem IsWangConfig.map {I' J' : Type*} (f : I → I') (g : J → J')
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) :
    IsWangConfig (fun n ↦ (w n).map f g) := fun n ↦ ⟨congrArg f (hw n).1, congrArg g (hw n).2⟩

/-- A configuration `w : ℤ × ℤ → WangTile I J` is a **valid Wang tiling** by `T` if every tile
belongs to `T` and `w` is an admissible Wang configuration. -/
def IsWangTiling (T : Set (WangTile I J)) (w : ℤ × ℤ → WangTile I J) : Prop :=
  (∀ n : ℤ × ℤ, w n ∈ T) ∧ IsWangConfig w

theorem isWangTiling_def (T : Set (WangTile I J)) (w : ℤ × ℤ → WangTile I J) :
    IsWangTiling T w = ((∀ n : ℤ × ℤ, w n ∈ T) ∧ IsWangConfig w) := rfl

@[simp, grind =] theorem isWangTiling_iff {T : Set (WangTile I J)} {w : ℤ × ℤ → WangTile I J} :
    IsWangTiling T w ↔ (∀ n : ℤ × ℤ, w n ∈ T) ∧ IsWangConfig w := Iff.rfl

/-- Every site of a valid `T`-tiling carries a tile from `T`. -/
theorem IsWangTiling.mem {T : Set (WangTile I J)} {w : ℤ × ℤ → WangTile I J}
    (hw : IsWangTiling T w) (n : ℤ × ℤ) : w n ∈ T := hw.1 n

/-- Every valid `T`-tiling is an admissible Wang configuration. -/
theorem IsWangTiling.isWangConfig {T : Set (WangTile I J)} {w : ℤ × ℤ → WangTile I J}
    (hw : IsWangTiling T w) : IsWangConfig w := hw.2

/-- Enlarging the allowed tile set preserves valid Wang tilings. -/
theorem IsWangTiling.mono {T₁ T₂ : Set (WangTile I J)} (hT : T₁ ⊆ T₂)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling T₁ w) : IsWangTiling T₂ w :=
  ⟨fun n ↦ hT (hw.1 n), hw.2⟩

/-- Valid `T`-tilings are invariant under all `ℤ × ℤ`-shifts. -/
theorem IsWangTiling.shift {T : Set (WangTile I J)} {w : ℤ × ℤ → WangTile I J}
    (hw : IsWangTiling T w) (v : ℤ × ℤ) :
    IsWangTiling T (SymbolicDynamics.FullShift.shift v w) :=
  ⟨fun n ↦ hw.1 (v + n), hw.2.shift v⟩

/-- Pushforward of a valid `T`-tiling along `(f, g)` is a valid tiling by
`WangTile.map f g '' T`. -/
theorem IsWangTiling.map {I' J' : Type*} (f : I → I') (g : J → J')
    {T : Set (WangTile I J)} {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling T w) :
    IsWangTiling (WangTile.map f g '' T) (fun n ↦ (w n).map f g) :=
  ⟨fun n ↦ ⟨w n, hw.1 n, rfl⟩, hw.2.map f g⟩

private theorem isClosed_isWangConfig :
    IsClosed {w : ℤ × ℤ → WangTile I J | IsWangConfig w} := by
  have heq : {w : ℤ × ℤ → WangTile I J | IsWangConfig w} =
      ⋂ n : ℤ × ℤ,
        ((fun w : ℤ × ℤ → WangTile I J ↦ (w n, w (n + (1, 0)))) ⁻¹'
          {p : WangTile I J × WangTile I J | p.1.east = p.2.west}) ∩
        ((fun w : ℤ × ℤ → WangTile I J ↦ (w n, w (n + (0, 1)))) ⁻¹'
          {p : WangTile I J × WangTile I J | p.1.north = p.2.south}) := by
    ext w; simp [isWangConfig_iff]
  rw [heq]
  refine isClosed_iInter fun n ↦ ?_
  have hc1 : Continuous fun w : ℤ × ℤ → WangTile I J ↦ (w n, w (n + (1, 0))) :=
    (continuous_apply n).prodMk (continuous_apply (n + (1, 0)))
  have hc2 : Continuous fun w : ℤ × ℤ → WangTile I J ↦ (w n, w (n + (0, 1))) :=
    (continuous_apply n).prodMk (continuous_apply (n + (0, 1)))
  exact ((isClosed_discrete _).preimage hc1).inter ((isClosed_discrete _).preimage hc2)

/-- The **ambient Wang subshift** `Ω_T ⊆ (ℤ × ℤ) → WangTile I J` of all valid `T`-tilings. -/
def wangSubshift (T : Set (WangTile I J)) : Subshift (WangTile I J) (ℤ × ℤ) where
  carrier := {w | IsWangTiling T w}
  isClosed := by
    have heq : {w : ℤ × ℤ → WangTile I J | IsWangTiling T w} =
        (⋂ n : ℤ × ℤ, (fun w : ℤ × ℤ → WangTile I J ↦ w n) ⁻¹' T) ∩ {w | IsWangConfig w} := by
      ext w; simp [isWangTiling_iff]
    rw [heq]
    exact (isClosed_iInter fun n ↦ (isClosed_discrete T).preimage (continuous_apply n)).inter
      isClosed_isWangConfig
  mapsTo v _ hw := hw.shift v

theorem wangSubshift_def (T : Set (WangTile I J)) :
    (wangSubshift T).carrier = {w | IsWangTiling T w} := rfl

@[simp, norm_cast] theorem coe_wangSubshift (T : Set (WangTile I J)) :
    ((wangSubshift T : Subshift (WangTile I J) (ℤ × ℤ)) : Set (ℤ × ℤ → WangTile I J)) =
      {w | IsWangTiling T w} := rfl

@[simp, grind =] theorem mem_wangSubshift_iff {T : Set (WangTile I J)}
    {w : ℤ × ℤ → WangTile I J} : w ∈ wangSubshift T ↔ IsWangTiling T w := Iff.rfl

/-- Inclusion of tile sets induces inclusion of ambient Wang subshifts. -/
theorem wangSubshift_mono {T₁ T₂ : Set (WangTile I J)} (hT : T₁ ⊆ T₂) :
    wangSubshift T₁ ≤ wangSubshift T₂ := fun _ hw ↦ hw.mono hT

/-- The ambient Wang subshift of the empty tile set is `⊥`. -/
@[simp] theorem wangSubshift_empty : wangSubshift (∅ : Set (WangTile I J)) = ⊥ := by
  ext w
  simp only [mem_wangSubshift_iff, isWangTiling_iff, mem_empty_iff_false, Subshift.notMem_bot,
    iff_false, not_and]
  exact fun h ↦ (h (0, 0)).elim

/-- The **tile-alphabet Wang subshift** `Ω̃_T ⊆ (ℤ × ℤ) → ↥T` over the subtype alphabet `↥T`. -/
def wangTileSubshift (T : Set (WangTile I J)) : Subshift (↥T) (ℤ × ℤ) where
  carrier := {w | IsWangConfig (fun n ↦ (w n).val)}
  isClosed := by
    exact isClosed_isWangConfig.preimage
      (continuous_pi fun n ↦ continuous_subtypeVal.comp (continuous_apply n))
  mapsTo v _ hw := hw.shift v

theorem wangTileSubshift_def (T : Set (WangTile I J)) :
    (wangTileSubshift T).carrier = {w | IsWangConfig (fun n ↦ (w n).val)} := rfl

@[simp, norm_cast] theorem coe_wangTileSubshift (T : Set (WangTile I J)) :
    ((wangTileSubshift T : Subshift (↥T) (ℤ × ℤ)) : Set (ℤ × ℤ → ↥T)) =
      {w | IsWangConfig (fun n ↦ (w n).val)} := rfl

@[simp, grind =] theorem mem_wangTileSubshift_iff {T : Set (WangTile I J)} {w : ℤ × ℤ → ↥T} :
    w ∈ wangTileSubshift T ↔ IsWangConfig (fun n ↦ (w n).val) := Iff.rfl

/-- Canonical homeomorphism between `wangTileSubshift T` and `wangSubshift T` induced by
coordinatewise subtype inclusion. -/
def wangTileSubshiftHomeomorph (T : Set (WangTile I J)) :
    wangTileSubshift T ≃ₜ wangSubshift T where
  toFun x := ⟨fun n ↦ (x.val n).val, ⟨fun n ↦ (x.val n).property, x.property⟩⟩
  invFun y := ⟨fun n ↦ ⟨y.val n, y.property.1 n⟩, y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_pi fun n ↦
      continuous_subtypeVal.comp ((continuous_apply n).comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun :=
    (continuous_pi fun n ↦
      ((continuous_apply n).comp continuous_subtypeVal).subtype_mk _).subtype_mk _

theorem wangTileSubshiftHomeomorph_def (T : Set (WangTile I J)) (x : wangTileSubshift T) :
    (wangTileSubshiftHomeomorph T x : ℤ × ℤ → WangTile I J) = fun n ↦ (x.val n).val := rfl

@[simp, grind =] theorem coe_wangTileSubshiftHomeomorph_apply (T : Set (WangTile I J))
    (x : wangTileSubshift T) (n : ℤ × ℤ) :
    ((wangTileSubshiftHomeomorph T x : wangSubshift T) : ℤ × ℤ → WangTile I J) n = (x.val n).val :=
      rfl

@[simp, grind =] theorem coe_wangTileSubshiftHomeomorph_symm_apply (T : Set (WangTile I J))
    (y : wangSubshift T) (n : ℤ × ℤ) :
    (((wangTileSubshiftHomeomorph T).symm y : wangTileSubshift T) : ℤ × ℤ → ↥T) n =
      ⟨y.val n, y.property.1 n⟩ := rfl

/-- `wangTileSubshiftHomeomorph T` commutes with `Subshift.restrictShift`. -/
theorem wangTileSubshiftHomeomorph_restrictShift (T : Set (WangTile I J)) (v : ℤ × ℤ)
    (x : wangTileSubshift T) :
    wangTileSubshiftHomeomorph T ((wangTileSubshift T).restrictShift v x) =
      (wangSubshift T).restrictShift v (wangTileSubshiftHomeomorph T x) := rfl

/-- `(wangTileSubshiftHomeomorph T).symm` commutes with `Subshift.restrictShift`. -/
theorem wangTileSubshiftHomeomorph_symm_restrictShift (T : Set (WangTile I J)) (v : ℤ × ℤ)
    (y : wangSubshift T) :
    (wangTileSubshiftHomeomorph T).symm ((wangSubshift T).restrictShift v y) =
      (wangTileSubshift T).restrictShift v ((wangTileSubshiftHomeomorph T).symm y) := rfl

/-- Over any nonempty tile set `T`, `wangTileSubshift T` admits the 3-element L-shaped support
window `{(0, 0), (1, 0), (0, 1)}`. -/
theorem hasWindow_wangTileSubshift (T : Set (WangTile I J)) [Inhabited ↥T] :
    (wangTileSubshift T).HasWindow ({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)) :=
  hasWindow_of_threePt_rel (R := fun a b c ↦ a.val.east = b.val.west ∧ a.val.north = c.val.south)
    fun _ ↦ mem_wangTileSubshift_iff

/-- Over any finite nonempty tile set `T`, `wangTileSubshift T` is a subshift of finite type. -/
theorem isOfFiniteType_wangTileSubshift (T : Set (WangTile I J)) [Finite ↥T] [Inhabited ↥T] :
    (wangTileSubshift T).IsOfFiniteType :=
  (hasWindow_wangTileSubshift T).isOfFiniteType

/-- Over nonempty color types `I` and `J`, `wangSubshift T` admits the 3-element L-shaped support
window `{(0, 0), (1, 0), (0, 1)}` for every `T : Set (WangTile I J)`. -/
theorem hasWindow_wangSubshift (T : Set (WangTile I J)) [Inhabited I] [Inhabited J] :
    (wangSubshift T).HasWindow ({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)) :=
  hasWindow_of_threePt_rel
    (R := fun a b c ↦ a ∈ T ∧ a.east = b.west ∧ a.north = c.south)
    fun _ ↦ mem_wangSubshift_iff.trans
      ⟨fun ⟨hm, hc⟩ n ↦ ⟨hm n, hc n⟩, fun h ↦ ⟨fun n ↦ (h n).1, fun n ↦ (h n).2⟩⟩

/-- Over finite nonempty color types `I` and `J`, `wangSubshift T` is a subshift of finite type for
every `T : Set (WangTile I J)`. -/
theorem isOfFiniteType_wangSubshift (T : Set (WangTile I J))
    [Finite I] [Finite J] [Inhabited I] [Inhabited J] :
    (wangSubshift T).IsOfFiniteType :=
  (hasWindow_wangSubshift T).isOfFiniteType

end WangSubshifts

/-! ### Periodicity and linearly independent periods -/

section AddMonoidPeriodicity

variable {A G : Type*} [AddMonoid G]

/-- A configuration `x : G → A` over an additive monoid `G` is **periodic** if it is fixed by some
nonzero translation `v ≠ 0`. -/
def IsPeriodicConfig (x : G → A) : Prop := ∃ v : G, v ≠ 0 ∧ shift v x = x

theorem isPeriodicConfig_def (x : G → A) : IsPeriodicConfig x = ∃ v : G, v ≠ 0 ∧ shift v x = x :=
  rfl

@[simp, grind =] theorem isPeriodicConfig_iff {x : G → A} :
    IsPeriodicConfig x ↔ ∃ v : G, v ≠ 0 ∧ shift v x = x := Iff.rfl

/-- If `shift v x = x` over an additive monoid `G`, then `shift (n • v) x = x` for every `n : ℕ`. -/
theorem shift_nsmul_eq {v : G} {x : G → A} (hv : shift v x = x) (n : ℕ) : shift (n • v) x = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, shift_add, ih, hv]

end AddMonoidPeriodicity

section AddCommMonoidPeriodicity

variable {A G : Type*} [AddCommMonoid G]

/-- Over a commutative additive monoid, shifting a periodic configuration preserves periodicity. -/
theorem IsPeriodicConfig.shift {x : G → A} (hx : IsPeriodicConfig x) (g : G) :
    IsPeriodicConfig (SymbolicDynamics.FullShift.shift g x) := by
  rcases hx with ⟨v, hv0, hvx⟩
  exact ⟨v, hv0, by rw [← shift_add, add_comm, shift_add, hvx]⟩

end AddCommMonoidPeriodicity

section AddGroupPeriodicity

variable {A G : Type*} [AddGroup G]

/-- If `shift v x = x` over an additive group `G`, then `shift (-v) x = x`. -/
theorem shift_neg_eq {v : G} {x : G → A} (hv : shift v x = x) : shift (-v) x = x := by
  calc
    shift (-v) x = shift (-v) (shift v x) := by rw [hv]
    _ = shift (v + -v) x := (shift_add v (-v) x).symm
    _ = x := by simp

/-- If `shift v x = x` over an additive group `G`, then `shift (k • v) x = x` for every `k : ℤ`. -/
theorem shift_zsmul_eq {v : G} {x : G → A} (hv : shift v x = x) (k : ℤ) : shift (k • v) x = x := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul]
    exact shift_nsmul_eq hv n
  | negSucc n =>
    rw [negSucc_zsmul]
    exact shift_neg_eq (shift_nsmul_eq hv (n + 1))

end AddGroupPeriodicity

section TwoDimPeriodicity

variable {A : Type*}

/-- A configuration `x : ℤ × ℤ → A` **has linearly independent periods** if it admits periods
`u, v : ℤ × ℤ` with `u.1 * v.2 - u.2 * v.1 ≠ 0`. -/
def HasIndependentPeriods (x : ℤ × ℤ → A) : Prop :=
  ∃ u v : ℤ × ℤ, shift u x = x ∧ shift v x = x ∧ u.1 * v.2 - u.2 * v.1 ≠ 0

theorem hasIndependentPeriods_def (x : ℤ × ℤ → A) :
    HasIndependentPeriods x =
      ∃ u v : ℤ × ℤ, shift u x = x ∧ shift v x = x ∧ u.1 * v.2 - u.2 * v.1 ≠ 0 := rfl

@[simp, grind =] theorem hasIndependentPeriods_iff {x : ℤ × ℤ → A} :
    HasIndependentPeriods x ↔
      ∃ u v : ℤ × ℤ, shift u x = x ∧ shift v x = x ∧ u.1 * v.2 - u.2 * v.1 ≠ 0 := Iff.rfl

/-- Every configuration on `ℤ × ℤ` with linearly independent periods is periodic. -/
theorem HasIndependentPeriods.isPeriodicConfig {x : ℤ × ℤ → A} (hx : HasIndependentPeriods x) :
    IsPeriodicConfig x := by
  rcases hx with ⟨u, v, hu, _, hdet⟩
  exact ⟨u, fun hu0 ↦ hdet (by simp [hu0]), hu⟩

/-- `x : ℤ × ℤ → A` has linearly independent periods if and only if there exists `p > 0` that is a
common horizontal and vertical period `(p, 0)` and `(0, p)` of `x`. -/
theorem hasIndependentPeriods_iff_exists_pos_axis_periods {x : ℤ × ℤ → A} :
    HasIndependentPeriods x ↔
      ∃ p : ℕ, 0 < p ∧ shift ((p : ℤ), (0 : ℤ)) x = x ∧ shift ((0 : ℤ), (p : ℤ)) x = x := by
  constructor
  · rintro ⟨u, v, hu, hv, hdet⟩
    let d : ℤ := u.1 * v.2 - u.2 * v.1
    have hd_horiz : (d, (0 : ℤ)) = v.2 • u + (-u.2) • v := by ext <;> simp [d] <;> ring
    have hd_vert : ((0 : ℤ), d) = (-v.1) • u + u.1 • v := by ext <;> simp [d] <;> ring
    have hsh_d0 : shift (d, (0 : ℤ)) x = x := by
      rw [hd_horiz, shift_add, shift_zsmul_eq hu, shift_zsmul_eq hv]
    have hsh_0d : shift ((0 : ℤ), d) x = x := by
      rw [hd_vert, shift_add, shift_zsmul_eq hu, shift_zsmul_eq hv]
    refine ⟨d.natAbs, Int.natAbs_pos.mpr hdet, ?_, ?_⟩
    · rcases Int.natAbs_eq d with hd | hd
      · rwa [← hd]
      · have hneg : ((d.natAbs : ℤ), (0 : ℤ)) = -(d, (0 : ℤ)) := by (ext <;> simp); omega
        exact hneg ▸ shift_neg_eq hsh_d0
    · rcases Int.natAbs_eq d with hd | hd
      · rwa [← hd]
      · have hneg : ((0 : ℤ), (d.natAbs : ℤ)) = -((0 : ℤ), d) := by (ext <;> simp); omega
        exact hneg ▸ shift_neg_eq hsh_0d
  · rintro ⟨p, hp, hp0, h0p⟩
    refine ⟨((p : ℤ), 0), (0, (p : ℤ)), hp0, h0p, ?_⟩
    have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
    simpa using mul_ne_zero hpz hpz

end TwoDimPeriodicity

end Dynamics

/-! ### Aperiodic subshifts and equivariant transfer -/

namespace SymbolicDynamics.FullShift.Subshift

section Basic

variable {A G : Type*} [TopologicalSpace A] [AddMonoid G]

/-- An additive subshift `X` is **aperiodic** if it is nonempty and every configuration in `X` has
trivial shift stabilizer (`shift v x = x → v = 0`). -/
def IsAperiodic (X : Subshift A G) : Prop :=
  (X : Set (G → A)).Nonempty ∧ ∀ x ∈ X, ∀ v : G, shift v x = x → v = 0

theorem isAperiodic_def (X : Subshift A G) :
    X.IsAperiodic = ((X : Set (G → A)).Nonempty ∧ ∀ x ∈ X, ∀ v : G, shift v x = x → v = 0) := rfl

@[simp, grind =] theorem isAperiodic_iff {X : Subshift A G} :
    X.IsAperiodic ↔ (X : Set (G → A)).Nonempty ∧ ∀ x ∈ X, ∀ v : G, shift v x = x → v = 0 := Iff.rfl

/-- A subshift is aperiodic if and only if it is nonempty and contains no periodic configuration. -/
theorem isAperiodic_iff_no_periodic {X : Subshift A G} :
    X.IsAperiodic ↔ (X : Set (G → A)).Nonempty ∧ ∀ x ∈ X, ¬ Dynamics.IsPeriodicConfig x := by
  refine and_congr_right' (forall₂_congr fun x _ ↦ ⟨fun h ⟨v, hv0, hvx⟩ ↦ hv0 (h v hvx),
    fun h v hvx ↦ ?_⟩)
  by_contra hv0
  exact h ⟨v, hv0, hvx⟩

/-- Every aperiodic subshift is nonempty as a set of configurations. -/
theorem IsAperiodic.nonempty {X : Subshift A G} (hX : X.IsAperiodic) :
    (X : Set (G → A)).Nonempty := hX.1

/-- No configuration belonging to an aperiodic subshift is periodic. -/
theorem IsAperiodic.not_isPeriodicConfig {X : Subshift A G} (hX : X.IsAperiodic) {x : G → A}
    (hx : x ∈ X) : ¬ Dynamics.IsPeriodicConfig x :=
  (isAperiodic_iff_no_periodic.mp hX).2 x hx

/-- The empty subshift `⊥` is never aperiodic. -/
theorem not_isAperiodic_bot : ¬ (⊥ : Subshift A G).IsAperiodic := fun h ↦ by
  simpa using h.nonempty

end Basic

section Transfer

variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [AddMonoid G]

private theorem isAperiodic_of_equiv_imp {X : Subshift A G} {Y : Subshift B G} (e : X ≃ Y)
    (he : ∀ g : G, ∀ x : X, e (X.restrictShift g x) = Y.restrictShift g (e x))
    (hX : X.IsAperiodic) : Y.IsAperiodic := by
  rcases hX with ⟨⟨x₀, hx₀⟩, hstab⟩
  refine ⟨⟨(e ⟨x₀, hx₀⟩).val, (e ⟨x₀, hx₀⟩).property⟩, fun y hy v hvy ↦ ?_⟩
  let y' : Y := ⟨y, hy⟩
  let x' : X := e.symm y'
  have hy_fix : Y.restrictShift v y' = y' := Subtype.ext hvy
  have heq : e (X.restrictShift v x') = e x' := by rw [he v x', e.apply_symm_apply, hy_fix]
  exact hstab x'.val x'.property v (congrArg Subtype.val (e.injective heq))

/-- Aperiodicity of subshifts is preserved across any `G`-shift-equivariant bijection `X ≃ Y`. -/
theorem isAperiodic_iff_of_equiv {X : Subshift A G} {Y : Subshift B G} (e : X ≃ Y)
    (he : ∀ g : G, ∀ x : X, e (X.restrictShift g x) = Y.restrictShift g (e x)) :
    X.IsAperiodic ↔ Y.IsAperiodic := by
  refine ⟨isAperiodic_of_equiv_imp e he, isAperiodic_of_equiv_imp e.symm fun g y ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply, he g (e.symm y), e.apply_symm_apply]

/-- Aperiodicity of subshifts is invariant under `G`-shift-equivariant homeomorphisms `X ≃ₜ Y`. -/
theorem isAperiodic_iff_of_homeomorph {X : Subshift A G} {Y : Subshift B G} (e : X ≃ₜ Y)
    (he : ∀ g : G, ∀ x : X, e (X.restrictShift g x) = Y.restrictShift g (e x)) :
    X.IsAperiodic ↔ Y.IsAperiodic :=
  isAperiodic_iff_of_equiv e.toEquiv he

end Transfer

end SymbolicDynamics.FullShift.Subshift

/-! ### Periodic and aperiodic Wang tile sets -/

namespace Dynamics

namespace WangSet

variable {I J : Type*}

/-- A Wang tile set `T` **has a periodic tiling** if some valid `T`-tiling of `ℤ × ℤ` is
periodic. -/
def HasPeriodicTiling (T : Set (WangTile I J)) : Prop :=
  ∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w ∧ IsPeriodicConfig w

theorem hasPeriodicTiling_def (T : Set (WangTile I J)) :
    HasPeriodicTiling T = ∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w ∧ IsPeriodicConfig w := rfl

@[simp, grind =] theorem hasPeriodicTiling_iff {T : Set (WangTile I J)} :
    HasPeriodicTiling T ↔ ∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w ∧ IsPeriodicConfig w :=
  Iff.rfl

/-- A Wang tile set `T` **has no periodic tiling** if no valid `T`-tiling of `ℤ × ℤ` is periodic. -/
def HasNoPeriodicTiling (T : Set (WangTile I J)) : Prop :=
  ∀ w : ℤ × ℤ → WangTile I J, IsWangTiling T w → ¬ IsPeriodicConfig w

theorem hasNoPeriodicTiling_def (T : Set (WangTile I J)) :
    HasNoPeriodicTiling T = ∀ w : ℤ × ℤ → WangTile I J, IsWangTiling T w → ¬ IsPeriodicConfig w :=
  rfl

@[simp, grind =] theorem hasNoPeriodicTiling_iff {T : Set (WangTile I J)} :
    HasNoPeriodicTiling T ↔ ∀ w : ℤ × ℤ → WangTile I J, IsWangTiling T w → ¬ IsPeriodicConfig w :=
  Iff.rfl

/-- `HasNoPeriodicTiling T` is the negation of `HasPeriodicTiling T`. -/
theorem hasNoPeriodicTiling_iff_not_hasPeriodicTiling {T : Set (WangTile I J)} :
    HasNoPeriodicTiling T ↔ ¬ HasPeriodicTiling T :=
  ⟨fun h ⟨w, hw, hp⟩ ↦ h w hw hp, fun h w hw hp ↦ h ⟨w, hw, hp⟩⟩

/-- A Wang tile set `T` is **aperiodic** if it admits a valid tiling of `ℤ × ℤ` and admits no
periodic valid tiling. -/
def IsAperiodic (T : Set (WangTile I J)) : Prop :=
  (∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w) ∧ HasNoPeriodicTiling T

theorem isAperiodic_def (T : Set (WangTile I J)) :
    IsAperiodic T = ((∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w) ∧ HasNoPeriodicTiling T) := rfl

@[simp, grind =] theorem isAperiodic_iff {T : Set (WangTile I J)} :
    IsAperiodic T ↔ (∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w) ∧ HasNoPeriodicTiling T :=
  Iff.rfl

/-- Every aperiodic Wang tile set admits a valid tiling of `ℤ × ℤ`. -/
theorem IsAperiodic.exists_isWangTiling {T : Set (WangTile I J)} (hT : IsAperiodic T) :
    ∃ w : ℤ × ℤ → WangTile I J, IsWangTiling T w := hT.1

/-- Every aperiodic Wang tile set has no periodic tiling. -/
theorem IsAperiodic.hasNoPeriodicTiling {T : Set (WangTile I J)} (hT : IsAperiodic T) :
    HasNoPeriodicTiling T := hT.2

/-- Every aperiodic Wang tile set is nonempty. -/
theorem IsAperiodic.nonempty {T : Set (WangTile I J)} (hT : IsAperiodic T) : T.Nonempty := by
  rcases hT.1 with ⟨w, hw, _⟩
  exact ⟨w (0, 0), hw (0, 0)⟩

end WangSet

/-- `T` is an aperiodic Wang tile set iff its ambient subshift `wangSubshift T` is aperiodic. -/
theorem wangSet_isAperiodic_iff_wangSubshift {I J : Type*} (T : Set (WangTile I J)) :
    WangSet.IsAperiodic T ↔ (wangSubshift T).IsAperiodic := by
  rw [WangSet.isAperiodic_iff, WangSet.hasNoPeriodicTiling_iff,
    Subshift.isAperiodic_iff_no_periodic]
  rfl

/-- `T` is an aperiodic Wang tile set iff its restricted subshift `wangTileSubshift T` is
aperiodic. -/
theorem wangSet_isAperiodic_iff_wangTileSubshift {I J : Type*} (T : Set (WangTile I J)) :
    WangSet.IsAperiodic T ↔ (wangTileSubshift T).IsAperiodic :=
  (wangSet_isAperiodic_iff_wangSubshift T).trans
    (Subshift.isAperiodic_iff_of_homeomorph (wangTileSubshiftHomeomorph T)
      (wangTileSubshiftHomeomorph_restrictShift T)).symm

/-! ### Positive, mismatched empty-shift, and non-constant checkerboard witnesses -/

section Witnesses

/-- The unique monochromatic Wang tile on `Unit` colors. -/
def unitWangTile : WangTile Unit Unit := ⟨(), (), (), ()⟩

/-- The singleton monochromatic Wang tile set on `Unit` colors. -/
def unitWangSet : Set (WangTile Unit Unit) := {unitWangTile}

/-- The constant monochromatic configuration is a valid tiling by `unitWangSet`. -/
theorem isWangTiling_const_unit : IsWangTiling unitWangSet (fun _ : ℤ × ℤ ↦ unitWangTile) :=
  ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The constant monochromatic configuration has linearly independent periods `(1, 0)` and
`(0, 1)`. -/
theorem hasIndependentPeriods_const_unit :
    HasIndependentPeriods (fun _ : ℤ × ℤ ↦ unitWangTile) :=
  ⟨(1, 0), (0, 1), rfl, rfl, by decide⟩

/-- `unitWangSet` admits a periodic valid Wang tiling. -/
theorem hasPeriodicTiling_unitWangSet : WangSet.HasPeriodicTiling unitWangSet :=
  ⟨fun _ ↦ unitWangTile, isWangTiling_const_unit, hasIndependentPeriods_const_unit.isPeriodicConfig⟩

/-- `unitWangSet` is not aperiodic. -/
theorem not_isAperiodic_unitWangSet : ¬ WangSet.IsAperiodic unitWangSet := fun h ↦
  WangSet.hasNoPeriodicTiling_iff_not_hasPeriodicTiling.mp h.hasNoPeriodicTiling
    hasPeriodicTiling_unitWangSet

/-- The ambient Wang subshift of `unitWangSet` is a subshift of finite type. -/
theorem isOfFiniteType_wangSubshift_unitWangSet : (wangSubshift unitWangSet).IsOfFiniteType :=
  isOfFiniteType_wangSubshift unitWangSet

/-- A Wang tile over `Fin 2` colors with East `0 ≠ 1` West and North `0 ≠ 1` South. -/
def mismatchedWangTile : WangTile (Fin 2) (Fin 2) := ⟨0, 0, 1, 1⟩

/-- Singleton Wang tile set `{⟨0, 0, 1, 1⟩}` over `Fin 2` with incompatible self-adjacencies. -/
def mismatchedWangSet : Set (WangTile (Fin 2) (Fin 2)) := {mismatchedWangTile}

/-- No valid Wang tiling of `ℤ × ℤ` exists using only `mismatchedWangTile`. -/
theorem not_exists_isWangTiling_mismatchedWangSet :
    ¬ ∃ w : ℤ × ℤ → WangTile (Fin 2) (Fin 2), IsWangTiling mismatchedWangSet w := by
  rintro ⟨w, hmem, hcfg⟩
  have h00 : w (0, 0) = mismatchedWangTile := hmem (0, 0)
  have h10 : w (1, 0) = mismatchedWangTile := hmem (1, 0)
  have hew : (w (0, 0)).east = (w (1, 0)).west := by simpa using (hcfg (0, 0)).1
  rw [h00, h10] at hew
  exact Fin.zero_ne_one hew

/-- The ambient Wang subshift of `mismatchedWangSet` is empty (`⊥`). -/
@[simp] theorem wangSubshift_mismatchedWangSet_eq_bot : wangSubshift mismatchedWangSet = ⊥ := by
  rw [← Subshift.coe_eq_empty, eq_empty_iff_forall_notMem]
  exact fun w hw ↦ not_exists_isWangTiling_mismatchedWangSet ⟨w, hw⟩

/-- The tile-alphabet Wang subshift of `mismatchedWangSet` is empty (`⊥`). -/
@[simp] theorem wangTileSubshift_mismatchedWangSet_eq_bot :
    wangTileSubshift mismatchedWangSet = ⊥ := by
  rw [← Subshift.coe_eq_empty, eq_empty_iff_forall_notMem]
  exact fun w hw ↦ not_exists_isWangTiling_mismatchedWangSet
    ⟨fun n ↦ (w n).val, fun n ↦ (w n).property, hw⟩

/-- `mismatchedWangSet` vacuously has no periodic tiling because its Wang subshift is empty. -/
theorem hasNoPeriodicTiling_mismatchedWangSet : WangSet.HasNoPeriodicTiling mismatchedWangSet :=
  fun w hw _ ↦ not_exists_isWangTiling_mismatchedWangSet ⟨w, hw⟩

/-- Sharpness witness separating `WangSet.HasNoPeriodicTiling` from `WangSet.IsAperiodic`. -/
theorem not_isAperiodic_mismatchedWangSet : ¬ WangSet.IsAperiodic mismatchedWangSet :=
  fun h ↦ not_exists_isWangTiling_mismatchedWangSet h.exists_isWangTiling

/-- Dual tile `⟨1, 1, 0, 0⟩` over `Fin 2` pairing with `mismatchedWangTile = ⟨0, 0, 1, 1⟩`. -/
def dualMismatchedWangTile : WangTile (Fin 2) (Fin 2) := ⟨1, 1, 0, 0⟩

/-- Two-tile checkerboard Wang set `{⟨0, 0, 1, 1⟩, ⟨1, 1, 0, 0⟩}` over `Fin 2`. -/
def checkerboardWangSet : Set (WangTile (Fin 2) (Fin 2)) :=
  {mismatchedWangTile, dualMismatchedWangTile}

/-- Parity checkerboard configuration alternating between `mismatchedWangTile` and
`dualMismatchedWangTile`. -/
def checkerboardConfig (n : ℤ × ℤ) : WangTile (Fin 2) (Fin 2) :=
  if (n.1 + n.2) % 2 = 0 then mismatchedWangTile else dualMismatchedWangTile

/-- `checkerboardConfig` is a valid Wang tiling by `checkerboardWangSet`. -/
theorem isWangTiling_checkerboardConfig :
    IsWangTiling checkerboardWangSet checkerboardConfig := by
  refine ⟨fun n ↦ ?_, isWangConfig_iff_int.mpr fun x y ↦ ?_⟩
  · dsimp only [checkerboardConfig, checkerboardWangSet]
    split_ifs <;> simp
  · dsimp only [checkerboardConfig]
    by_cases hpar : (x + y) % 2 = 0
    · have h1 : (x + 1 + y) % 2 ≠ 0 := by omega
      have h2 : (x + (y + 1)) % 2 ≠ 0 := by omega
      simp [hpar, h1, h2, mismatchedWangTile, dualMismatchedWangTile]
    · have h1 : (x + 1 + y) % 2 = 0 := by omega
      have h2 : (x + (y + 1)) % 2 = 0 := by omega
      simp [hpar, h1, h2, mismatchedWangTile, dualMismatchedWangTile]

/-- `checkerboardConfig` has linearly independent periods `(2, 0)` and `(0, 2)`. -/
theorem hasIndependentPeriods_checkerboardConfig :
    HasIndependentPeriods checkerboardConfig := by
  refine hasIndependentPeriods_iff_exists_pos_axis_periods.mpr ⟨2, by decide, ?_, ?_⟩
  · refine funext fun ⟨x, y⟩ ↦ ?_
    have hmod : (2 + x + y) % 2 = (x + y) % 2 := by omega
    simp [checkerboardConfig, hmod]
  · refine funext fun ⟨x, y⟩ ↦ ?_
    have hmod : (x + (2 + y)) % 2 = (x + y) % 2 := by omega
    simp [checkerboardConfig, hmod]

/-- No valid tiling of `checkerboardWangSet` is fixed by the unit horizontal shift `(1, 0)`. -/
theorem not_shift_one_zero_checkerboardWangSet (w : ℤ × ℤ → WangTile (Fin 2) (Fin 2))
    (hw : IsWangTiling checkerboardWangSet w) : shift (1, 0) w ≠ w := by
  intro hfix
  have h10 : w (1, 0) = w (0, 0) := by simpa using congrFun hfix (0, 0)
  have hew : (w (0, 0)).east = (w (0, 0)).west := by
    have h := (hw.isWangConfig (0, 0)).1
    simpa [h10] using h
  rcases hw.mem (0, 0) with h0 | h1
  · rw [h0] at hew; exact Fin.zero_ne_one hew
  · have h1' : w (0, 0) = dualMismatchedWangTile := h1
    rw [h1'] at hew; exact Fin.zero_ne_one.symm hew

end Witnesses

end Dynamics

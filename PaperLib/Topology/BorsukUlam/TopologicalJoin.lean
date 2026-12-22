module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.Homotopy.Quotient

/-!
# Topological Joins, Dai–Lam–Milgram Links, and Stable Equivariant Levels

Double-mapping-cylinder topological join `TopJoin X Y` with diagonal `G`-action and universal
property, iterated joins `TopJoin.iteratedJoinWith` and `TopJoin.iteratedJoin`, Dai–Lam–Milgram
equivariant invariants `links`, `link`, `slink`, `levelA`, `slevelA` in `EReal`, join
destabilization `GJoinDestabilizes`, and topological-group join-pushout extensions across
$X * (G / H)$ and $X * G$.

## Main declarations

* `TopJoin`, `TopJoin.inl`, `TopJoin.inr`, `TopJoin.seg`, `TopJoin.desc`,
  `TopJoin.equivariantDesc`, `TopJoin.equivariantMap`, `TopJoin.equivariantHomotopy`,
  `TopJoin.equivariantHomeomorph`, `TopJoin.commEquivariantHomeomorph`, `IsFreeAction.topJoin`.
* `TopJoin.iteratedJoinWith`, `TopJoin.iteratedJoin`, `TopJoin.isFreeAction_iteratedJoin`,
  `TopJoin.iteratedInl`, `TopJoin.iteratedInlStep`, `TopJoin.iteratedJoinWithMap`,
  `TopJoin.iteratedJoinWithAddEquiv`,
  `TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_right`,
  `TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_left`.
* `links`, `link`, `slink`, `levelA`, `slevelA`, `ereal_add_one_le_add_one_iff`, `link_of_isEmpty`,
  `link_le_natCast_iff`, `link_le_neg_natCast_iff`, `slink_le_link`, `slevelA_le_levelA`,
  `levelA_le_succ_natCast_iff`, `slevelA_le_succ_natCast_iff`, `link_le_of_equivariantMap_left`,
  `levelA_le_of_equivariantMap`, `slevelA_le_of_equivariantMap`.
* `GJoinDestabilizes`, `GJoinDestabilizes.of_step`, `slevelA_eq_levelA_of_gJoinDestabilizes`,
  `isEmpty_iteratedJoinWith_succ_of_nonempty`,
  `nonempty_equivariantMap_topJoin_quotient_of_restrictionHitsConstant`,
  `nonempty_equivariantMap_topJoin_self_of_restrictionHitsConstant_bot`,
  `nonempty_topJoin_self_of_restrictionHitsConstant_bot`,
  `isEmpty_equivariantMap_topJoin_zmod2_self`, `levelA_zmod2_self`, `levelA_topJoin_zmod2_self`,
  `gJoinDestabilizes_zmod2_self`, `not_gJoinDestabilizes_units_int`.
-/

@[expose] public section

universe u v
/-! ### Double-mapping-cylinder topological join -/
/-- Raw disjoint-union carrier `X ⊕ (Y ⊕ (I × X × Y))` underlying `TopJoin X Y`. -/
abbrev TopJoin.Raw (X Y : Type u) : Type u := X ⊕ (Y ⊕ (unitInterval × X × Y))

/-- Identification relation on `TopJoin.Raw X Y` equating `(0, x, y)` with `inl x` and `(1, x, y)`
with `inr y`. -/
def TopJoin.rel {X Y : Type u} : TopJoin.Raw X Y → TopJoin.Raw X Y → Prop
  | .inl x₁, .inl x₂ => x₁ = x₂
  | .inl _, .inr (.inl _) => False
  | .inl x₁, .inr (.inr (t, x₂, _)) => t = 0 ∧ x₁ = x₂
  | .inr (.inl _), .inl _ => False
  | .inr (.inl y₁), .inr (.inl y₂) => y₁ = y₂
  | .inr (.inl y₁), .inr (.inr (t, _, y₂)) => t = 1 ∧ y₁ = y₂
  | .inr (.inr (t, x₁, _)), .inl x₂ => t = 0 ∧ x₁ = x₂
  | .inr (.inr (t, _, y₁)), .inr (.inl y₂) => t = 1 ∧ y₁ = y₂
  | .inr (.inr (t₁, x₁, y₁)), .inr (.inr (t₂, x₂, y₂)) =>
      (t₁ = 0 ∧ t₂ = 0 ∧ x₁ = x₂) ∨ (t₁ = 1 ∧ t₂ = 1 ∧ y₁ = y₂) ∨ (t₁ = t₂ ∧ x₁ = x₂ ∧ y₁ = y₂)

private inductive TopJoinClassTag (X Y : Type u) : Type u
  | left (x : X) | right (y : Y) | mid (t : unitInterval) (x : X) (y : Y)

private noncomputable def topJoinClassify {X Y : Type u} : TopJoin.Raw X Y → TopJoinClassTag X Y
  | .inl x => .left x
  | .inr (.inl y) => .right y
  | .inr (.inr (t, x, y)) =>
      have := Classical.propDecidable
      if t = 0 then .left x else if t = 1 then .right y else .mid t x y

private lemma topJoin_rel_iff_classify_eq {X Y : Type u} (a b : TopJoin.Raw X Y) :
    TopJoin.rel a b ↔ topJoinClassify a = topJoinClassify b := by
  have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
  rcases a with x₁ | (y₁ | ⟨t₁, x₁, y₁⟩) <;> rcases b with x₂ | (y₂ | ⟨t₂, x₂, y₂⟩)
  · simp [TopJoin.rel, topJoinClassify]
  · simp [TopJoin.rel, topJoinClassify]
  · by_cases ht₂0 : t₂ = 0 <;> by_cases ht₂1 : t₂ = 1 <;>
      simp [TopJoin.rel, topJoinClassify, ht₂0, ht₂1]
  · simp [TopJoin.rel, topJoinClassify]
  · simp [TopJoin.rel, topJoinClassify]
  · by_cases ht₂0 : t₂ = 0 <;> by_cases ht₂1 : t₂ = 1
    · exact False.elim (h01 (ht₂0.symm.trans ht₂1))
    · simp [TopJoin.rel, topJoinClassify, ht₂0, h01]
    · simp [TopJoin.rel, topJoinClassify, ht₂1]
    · simp [TopJoin.rel, topJoinClassify, ht₂0, ht₂1]
  · by_cases ht₁0 : t₁ = 0 <;> by_cases ht₁1 : t₁ = 1 <;>
      simp [TopJoin.rel, topJoinClassify, ht₁0, ht₁1]
  · by_cases ht₁0 : t₁ = 0 <;> by_cases ht₁1 : t₁ = 1
    · exact False.elim (h01 (ht₁0.symm.trans ht₁1))
    · simp [TopJoin.rel, topJoinClassify, ht₁0, h01]
    · simp [TopJoin.rel, topJoinClassify, ht₁1]
    · simp [TopJoin.rel, topJoinClassify, ht₁0, ht₁1]
  · by_cases ht₁0 : t₁ = 0 <;> by_cases ht₁1 : t₁ = 1 <;>
      by_cases ht₂0 : t₂ = 0 <;> by_cases ht₂1 : t₂ = 1
    all_goals
      try exact False.elim (h01 (ht₁0.symm.trans ht₁1))
      try exact False.elim (h01 (ht₂0.symm.trans ht₂1))
    all_goals
      simp only [TopJoin.rel, topJoinClassify, ht₁0, ht₁1, ht₂0, ht₂1, ↓reduceIte, h01, h01.symm,
        TopJoinClassTag.left.injEq, TopJoinClassTag.right.injEq, TopJoinClassTag.mid.injEq,
        reduceCtorEq]
      tauto

/-- `TopJoin.rel` is an equivalence relation on `TopJoin.Raw X Y`. -/
theorem TopJoin.equivalence_rel (X Y : Type u) : Equivalence (@TopJoin.rel X Y) where
  refl _ := (topJoin_rel_iff_classify_eq _ _).mpr rfl
  symm h := (topJoin_rel_iff_classify_eq _ _).mpr ((topJoin_rel_iff_classify_eq _ _).mp h).symm
  trans h₁ h₂ := (topJoin_rel_iff_classify_eq _ _).mpr
    (((topJoin_rel_iff_classify_eq _ _).mp h₁).trans ((topJoin_rel_iff_classify_eq _ _).mp h₂))

/-- Quotient setoid defining the topological join `TopJoin X Y`. -/
def TopJoin.setoid (X Y : Type u) : Setoid (TopJoin.Raw X Y) where
  r := TopJoin.rel
  iseqv := TopJoin.equivalence_rel X Y

/-- The topological join $X * Y$ of `X` and `Y`, modeled as the quotient of
`X ⊕ (Y ⊕ (unitInterval × X × Y))` identifying `(0, x, y)` with `inl x` and `(1, x, y)` with
`inr y`. -/
def TopJoin (X Y : Type u) : Type u := Quotient (TopJoin.setoid X Y)

namespace TopJoin

section Algebraic
variable {X Y : Type u}
/-- Canonical left-endpoint inclusion $X \to X * Y$. -/
def inl (x : X) : TopJoin X Y := Quotient.mk (setoid X Y) (.inl x)

theorem inl_def (x : X) : (inl x : TopJoin X Y) = Quotient.mk (setoid X Y) (.inl x) := rfl

/-- Canonical right-endpoint inclusion $Y \to X * Y$. -/
def inr (y : Y) : TopJoin X Y := Quotient.mk (setoid X Y) (.inr (.inl y))

theorem inr_def (y : Y) : (inr y : TopJoin X Y) = Quotient.mk (setoid X Y) (.inr (.inl y)) := rfl

/-- Join segment point $[t, x, y] \in X * Y$ for $t \in [0, 1]$, $x \in X$, and $y \in Y$. -/
def seg (t : unitInterval) (x : X) (y : Y) : TopJoin X Y :=
  Quotient.mk (setoid X Y) (.inr (.inr (t, x, y)))

theorem seg_def (t : unitInterval) (x : X) (y : Y) :
    seg t x y = Quotient.mk (setoid X Y) (.inr (.inr (t, x, y))) := rfl

/-- At $t = 0$, the join segment `seg 0 x y` coincides with `inl x`. -/
@[simp, grind =] theorem seg_zero (x : X) (y : Y) : seg 0 x y = inl x := Quotient.sound ⟨rfl, rfl⟩

/-- At $t = 1$, the join segment `seg 1 x y` coincides with `inr y`. -/
@[simp, grind =] theorem seg_one (x : X) (y : Y) : seg 1 x y = inr y := Quotient.sound ⟨rfl, rfl⟩

/-- Case-analysis induction principle on `TopJoin X Y` into `inl`, `inr`, and `seg`. -/
theorem ind {motive : TopJoin X Y → Prop} (hinl : ∀ x, motive (inl x))
    (hinr : ∀ y, motive (inr y)) (hseg : ∀ t x y, motive (seg t x y)) (z : TopJoin X Y) :
    motive z := by
  refine Quotient.ind (fun raw ↦ ?_) z
  rcases raw with x | (y | ⟨t, x, y⟩)
  · exact hinl x
  · exact hinr y
  · exact hseg t x y

/-- The left-endpoint inclusion `TopJoin.inl` is injective. -/
theorem inl_injective : Function.Injective (@inl X Y) := fun _ _ h ↦ Quotient.exact h

@[simp, grind =]
theorem inl_inj {x₁ x₂ : X} : (inl x₁ : TopJoin X Y) = inl x₂ ↔ x₁ = x₂ := inl_injective.eq_iff

/-- The right-endpoint inclusion `TopJoin.inr` is injective. -/
theorem inr_injective : Function.Injective (@inr X Y) := fun _ _ h ↦ Quotient.exact h

@[simp, grind =]
theorem inr_inj {y₁ y₂ : Y} : (inr y₁ : TopJoin X Y) = inr y₂ ↔ y₁ = y₂ := inr_injective.eq_iff

/-- Left and right endpoints `inl x` and `inr y` in `TopJoin X Y` are always distinct. -/
theorem inl_ne_inr (x : X) (y : Y) : (inl x : TopJoin X Y) ≠ inr y := fun h ↦ Quotient.exact h

/-- Whenever `X` and `Y` are both nonempty, `TopJoin X Y` is nontrivial. -/
instance instNontrivial [Nonempty X] [Nonempty Y] : Nontrivial (TopJoin X Y) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  exact ⟨⟨inl x, inr y, inl_ne_inr x y⟩⟩

/-- Raw diagonal scalar multiplication on `TopJoin.Raw X Y`. -/
def rawSMul {G : Type*} [SMul G X] [SMul G Y] (g : G) : Raw X Y → Raw X Y
  | .inl x => .inl (g • x)
  | .inr (.inl y) => .inr (.inl (g • y))
  | .inr (.inr (t, x, y)) => .inr (.inr (t, g • x, g • y))

/-- `TopJoin.rawSMul` preserves `TopJoin.rel`. -/
theorem rel_rawSMul {G : Type*} [SMul G X] [SMul G Y] (g : G) {a b : Raw X Y} (hab : rel a b) :
    rel (rawSMul g a) (rawSMul g b) := by
  rcases a with x₁ | (y₁ | ⟨t₁, x₁, y₁⟩) <;> rcases b with x₂ | (y₂ | ⟨t₂, x₂, y₂⟩) <;>
    try exact congrArg (g • ·) hab
  all_goals try exact hab
  all_goals try exact ⟨hab.1, congrArg (g • ·) hab.2⟩
  rcases hab with ⟨h1, h2, hx⟩ | ⟨h1, h2, hy⟩ | ⟨ht, hx, hy⟩
  · exact Or.inl ⟨h1, h2, congrArg (g • ·) hx⟩
  · exact Or.inr (Or.inl ⟨h1, h2, congrArg (g • ·) hy⟩)
  · exact Or.inr (Or.inr ⟨ht, congrArg (g • ·) hx, congrArg (g • ·) hy⟩)

/-- Diagonal scalar multiplication on `TopJoin X Y`. -/
instance instSMul {G : Type*} [SMul G X] [SMul G Y] : SMul G (TopJoin X Y) where
  smul g := Quotient.map' (s₁ := setoid X Y) (s₂ := setoid X Y) (rawSMul g)
    (fun _ _ h ↦ rel_rawSMul g h)

@[simp, grind =] theorem smul_inl {G : Type*} [SMul G X] [SMul G Y] (g : G) (x : X) :
    g • (inl x : TopJoin X Y) = inl (g • x) := rfl

@[simp, grind =] theorem smul_inr {G : Type*} [SMul G X] [SMul G Y] (g : G) (y : Y) :
    g • (inr y : TopJoin X Y) = inr (g • y) := rfl

@[simp, grind =]
theorem smul_seg {G : Type*} [SMul G X] [SMul G Y] (g : G) (t : unitInterval) (x : X) (y : Y) :
    g • seg t x y = seg t (g • x) (g • y) := rfl

/-- Diagonal `MulAction` of a monoid `G` on `TopJoin X Y`. -/
instance instMulAction {G : Type*} [Monoid G] [MulAction G X] [MulAction G Y] :
    MulAction G (TopJoin X Y) where
  one_smul z := by induction z using ind <;> simp
  mul_smul g₁ g₂ z := by induction z using ind <;> simp [mul_smul]
end Algebraic
end TopJoin

/-- If a monoid `G` acts freely on both `X` and `Y`, then `G` acts freely on `TopJoin X Y`. -/
theorem IsFreeAction.topJoin {G : Type*} [Monoid G] {X Y : Type u}
    [MulAction G X] [MulAction G Y] (hX : IsFreeAction G X) (hY : IsFreeAction G Y) :
    IsFreeAction G (TopJoin X Y) := by
  intro g z hgz
  induction z using TopJoin.ind with
  | hinl x => exact hX (TopJoin.inl_injective hgz)
  | hinr y => exact hY (TopJoin.inr_injective hgz)
  | hseg t x y =>
      by_cases ht0 : t = 0
      · subst ht0
        simp only [TopJoin.seg_zero] at hgz
        exact hX (TopJoin.inl_injective hgz)
      · by_cases ht1 : t = 1
        · subst ht1
          simp only [TopJoin.seg_one] at hgz
          exact hY (TopJoin.inr_injective hgz)
        · have hrel : TopJoin.rel (.inr (.inr (t, g • x, g • y))) (.inr (.inr (t, x, y))) :=
            Quotient.exact hgz
          rcases hrel with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, hx, _⟩
          · exact False.elim (ht0 h0)
          · exact False.elim (ht1 h1)
          · exact hX hx

namespace TopJoin
/-- Quotient topology on `TopJoin X Y` induced from `X ⊕ (Y ⊕ (unitInterval × X × Y))`. -/
instance instTopologicalSpace {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace (TopJoin X Y) := instTopologicalSpaceQuotient

/-- Continuity of the left-endpoint inclusion `TopJoin.inl : X → TopJoin X Y`. -/
theorem continuous_inl {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    Continuous (@inl X Y) :=
  continuous_quotient_mk'.comp _root_.continuous_inl

/-- Continuity of the right-endpoint inclusion `TopJoin.inr : Y → TopJoin X Y`. -/
theorem continuous_inr {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    Continuous (@inr X Y) :=
  continuous_quotient_mk'.comp (_root_.continuous_inr.comp _root_.continuous_inl)

/-- Joint continuity of `(t, x, y) ↦ TopJoin.seg t x y` on `unitInterval × X × Y`. -/
theorem continuous_seg {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] :
    Continuous (fun p : unitInterval × X × Y ↦ seg p.1 p.2.1 p.2.2) :=
  continuous_quotient_mk'.comp (_root_.continuous_inr.comp _root_.continuous_inr)
section EndpointEquivariant
variable (G : Type*) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y]
/-- Bundled `G`-equivariant left-endpoint inclusion `X →_G TopJoin X Y`. -/
def inlEquivariant : EquivariantMap G X (TopJoin X Y) := ⟨⟨inl, continuous_inl⟩, fun _ _ ↦ rfl⟩

theorem inlEquivariant_def : inlEquivariant G X Y = ⟨⟨inl, continuous_inl⟩, fun _ _ ↦ rfl⟩ := rfl

/-- Bundled `G`-equivariant right-endpoint inclusion `Y →_G TopJoin X Y`. -/
def inrEquivariant : EquivariantMap G Y (TopJoin X Y) := ⟨⟨inr, continuous_inr⟩, fun _ _ ↦ rfl⟩

theorem inrEquivariant_def : inrEquivariant G X Y = ⟨⟨inr, continuous_inr⟩, fun _ _ ↦ rfl⟩ := rfl
end EndpointEquivariant
@[simp, grind =] theorem inlEquivariant_apply {G : Type*} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] (x : X) :
    inlEquivariant G X Y x = inl x := rfl

@[simp, grind =] theorem inrEquivariant_apply {G : Type*} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] (y : Y) :
    inrEquivariant G X Y y = inr y := rfl

/-- Continuous constant-element scalar action on `TopJoin X Y`. -/
instance instContinuousConstSMul {G : Type*} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y]
    [ContinuousConstSMul G X] [ContinuousConstSMul G Y] :
    ContinuousConstSMul G (TopJoin X Y) where
  continuous_const_smul g := by
    refine (Topology.IsQuotientMap.continuous_iff isQuotientMap_quot_mk).mpr ?_
    change Continuous (Quotient.mk (setoid X Y) ∘ rawSMul g)
    refine continuous_quotient_mk'.comp ?_
    have hraw : rawSMul (X := X) (Y := Y) g =
        Sum.map (g • ·) (Sum.map (g • ·) (Prod.map id (Prod.map (g • ·) (g • ·)))) := by
      ext raw; rcases raw with x | (y | ⟨t, x, y⟩) <;> rfl
    rw [hraw]
    exact (continuous_const_smul g).sumMap ((continuous_const_smul g).sumMap
      (continuous_id.prodMap ((continuous_const_smul g).prodMap (continuous_const_smul g))))

section UniversalAndFunctorial
variable {X X' Y Y' : Type u} {Z : Type v}
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Z]
section Desc
variable (fl : C(X, Z)) (fr : C(Y, Z)) (fs : C(unitInterval × X × Y, Z))
  (h0 : ∀ x y, fs (0, x, y) = fl x) (h1 : ∀ x y, fs (1, x, y) = fr y)
/-- Universal property of `TopJoin X Y` descending `(fl, fr, fs)` to `C(TopJoin X Y, Z)`. -/
def desc : C(TopJoin X Y, Z) where
  toFun := Quotient.lift (s := setoid X Y) (Sum.elim fl (Sum.elim fr fs)) (by
    intro a b hab
    rcases a with x₁ | (y₁ | ⟨t₁, x₁, y₁⟩) <;> rcases b with x₂ | (y₂ | ⟨t₂, x₂, y₂⟩)
    · exact congrArg fl hab
    · exact False.elim hab
    · rcases hab with ⟨rfl, rfl⟩; exact (h0 x₁ _).symm
    · exact False.elim hab
    · exact congrArg fr hab
    · rcases hab with ⟨rfl, rfl⟩; exact (h1 _ y₁).symm
    · rcases hab with ⟨rfl, rfl⟩; exact h0 x₁ y₁
    · rcases hab with ⟨rfl, rfl⟩; exact h1 x₁ y₁
    · rcases hab with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact (h0 x₁ y₁).trans (h0 x₁ y₂).symm
      · exact (h1 x₁ y₁).trans (h1 x₂ y₁).symm
      · rfl)
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.mpr
    (fl.continuous.sumElim (fr.continuous.sumElim fs.continuous))

@[simp, grind =] theorem desc_inl (x : X) : desc fl fr fs h0 h1 (inl x) = fl x := rfl

@[simp, grind =] theorem desc_inr (y : Y) : desc fl fr fs h0 h1 (inr y) = fr y := rfl

@[simp, grind =] theorem desc_seg (t : unitInterval) (x : X) (y : Y) :
    desc fl fr fs h0 h1 (seg t x y) = fs (t, x, y) := rfl
end Desc
section EquivariantDesc
variable {G : Type*} [SMul G X] [SMul G Y] [SMul G Z]
  (fl : EquivariantMap G X Z) (fr : EquivariantMap G Y Z) (fs : C(unitInterval × X × Y, Z))
  (h0 : ∀ x y, fs (0, x, y) = fl x) (h1 : ∀ x y, fs (1, x, y) = fr y)
  (hsmul : ∀ (g : G) (t : unitInterval) (x : X) (y : Y), fs (t, g • x, g • y) = g • fs (t, x, y))
/-- Equivariant universal property of `TopJoin X Y` producing a bundled `EquivariantMap`. -/
def equivariantDesc : EquivariantMap G (TopJoin X Y) Z where
  toContinuousMap := desc fl.toContinuousMap fr.toContinuousMap fs h0 h1
  map_smul' g z := by
    induction z using ind with
    | hinl x => exact fl.map_smul g x
    | hinr y => exact fr.map_smul g y
    | hseg t x y => exact hsmul g t x y

theorem equivariantDesc_def : (equivariantDesc fl fr fs h0 h1 hsmul).toContinuousMap =
    desc fl.toContinuousMap fr.toContinuousMap fs h0 h1 := rfl

@[simp, grind =] theorem equivariantDesc_inl (x : X) :
    equivariantDesc fl fr fs h0 h1 hsmul (inl x) = fl x := rfl

@[simp, grind =] theorem equivariantDesc_inr (y : Y) :
    equivariantDesc fl fr fs h0 h1 hsmul (inr y) = fr y := rfl

@[simp, grind =] theorem equivariantDesc_seg (t : unitInterval) (x : X) (y : Y) :
    equivariantDesc fl fr fs h0 h1 hsmul (seg t x y) = fs (t, x, y) := rfl
end EquivariantDesc
section EquivariantMap
variable {G : Type*} [SMul G X] [SMul G X'] [SMul G Y] [SMul G Y']
  (f : EquivariantMap G X X') (h : EquivariantMap G Y Y')
/-- Functorial action of `TopJoin` on bundled `G`-equivariant continuous maps. -/
def equivariantMap : EquivariantMap G (TopJoin X Y) (TopJoin X' Y') :=
  equivariantDesc ((inlEquivariant G X' Y').comp f) ((inrEquivariant G X' Y').comp h)
    ⟨fun p ↦ seg p.1 (f p.2.1) (h p.2.2),
      continuous_seg.comp (continuous_fst.prodMk
        ((f.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (h.continuous.comp (continuous_snd.comp continuous_snd))))⟩
    (fun x y ↦ seg_zero (f x) (h y)) (fun x y ↦ seg_one (f x) (h y))
    (fun g t x y ↦ by simp [f.map_smul, h.map_smul])

@[simp, grind =] theorem equivariantMap_inl (x : X) : equivariantMap f h (inl x) = inl (f x) := rfl

@[simp, grind =] theorem equivariantMap_inr (y : Y) : equivariantMap f h (inr y) = inr (h y) := rfl

@[simp, grind =] theorem equivariantMap_seg (t : unitInterval) (x : X) (y : Y) :
    equivariantMap f h (seg t x y) = seg t (f x) (h y) := rfl
end EquivariantMap
/-- Functoriality of `TopJoin.equivariantMap` with respect to composition of `EquivariantMap`s. -/
theorem equivariantMap_comp {X'' Y'' : Type u} [TopologicalSpace X''] [TopologicalSpace Y'']
    {G : Type*} [SMul G X] [SMul G X'] [SMul G X''] [SMul G Y] [SMul G Y'] [SMul G Y'']
    (f₂ : EquivariantMap G X' X'') (f₁ : EquivariantMap G X X')
    (h₂ : EquivariantMap G Y' Y'') (h₁ : EquivariantMap G Y Y') :
    equivariantMap (f₂.comp f₁) (h₂.comp h₁) =
      (equivariantMap f₂ h₂).comp (equivariantMap f₁ h₁) := by
  ext z; induction z using ind <;> rfl

/-- Functorial action of `TopJoin` on `G`-equivariant homotopies via
`Topology.IsQuotientMap.liftHomotopy`. -/
noncomputable def equivariantHomotopy {G : Type*} [SMul G X] [SMul G X'] [SMul G Y] [SMul G Y']
    {f₀ f₁ : EquivariantMap G X X'} {h₀ h₁ : EquivariantMap G Y Y'}
    (F : EquivariantHomotopy f₀ f₁) (H : EquivariantHomotopy h₀ h₁) :
    EquivariantHomotopy (equivariantMap f₀ h₀) (equivariantMap f₁ h₁) := by
  let q : Raw X Y → TopJoin X Y := Quotient.mk (setoid X Y)
  have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
  let rawCMap : C(unitInterval × Raw X Y, TopJoin X' Y') :=
    ⟨(Sum.elim (fun p : unitInterval × X ↦ inl (F p))
        (Sum.elim (fun p : unitInterval × Y ↦ inr (H p))
          (fun p : unitInterval × unitInterval × X × Y ↦
            seg p.2.1 (F (p.1, p.2.2.1)) (H (p.1, p.2.2.2))))) ∘
        Sum.map id Homeomorph.prodSumDistrib ∘ Homeomorph.prodSumDistrib,
      Continuous.comp
        ((continuous_inl.comp F.continuous).sumElim
          ((continuous_inr.comp H.continuous).sumElim
            (continuous_seg.comp
              ((continuous_fst.comp continuous_snd).prodMk
                ((F.continuous.comp
                    (continuous_fst.prodMk
                      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).prodMk
                  (H.continuous.comp
                    (continuous_fst.prodMk
                      (continuous_snd.comp (continuous_snd.comp continuous_snd)))))))))
        ((continuous_id.sumMap Homeomorph.prodSumDistrib.continuous).comp
          Homeomorph.prodSumDistrib.continuous)⟩
  let rawHom : ContinuousMap.Homotopy
      ((equivariantMap f₀ h₀).toContinuousMap.comp ⟨q, continuous_quotient_mk'⟩)
      ((equivariantMap f₁ h₁).toContinuousMap.comp ⟨q, continuous_quotient_mk'⟩) :=
    { toContinuousMap := rawCMap
      map_zero_left := fun raw ↦ by
        rcases raw with x | (y | ⟨t, x, y⟩)
        · change inl (F (0, x)) = equivariantMap f₀ h₀ (inl x); simp
        · change inr (H (0, y)) = equivariantMap f₀ h₀ (inr y); simp
        · change seg t (F (0, x)) (H (0, y)) = equivariantMap f₀ h₀ (seg t x y); simp
      map_one_left := fun raw ↦ by
        rcases raw with x | (y | ⟨t, x, y⟩)
        · change inl (F (1, x)) = equivariantMap f₁ h₁ (inl x); simp
        · change inr (H (1, y)) = equivariantMap f₁ h₁ (inr y); simp
        · change seg t (F (1, x)) (H (1, y)) = equivariantMap f₁ h₁ (seg t x y); simp }
  have hfib : ∀ (s : unitInterval) (a b : Raw X Y), q a = q b → rawHom (s, a) = rawHom (s, b) := by
    intro s a b hab
    have hr : rel a b := Quotient.exact hab
    rcases a with x₁ | (y₁ | ⟨t₁, x₁, y₁⟩) <;> rcases b with x₂ | (y₂ | ⟨t₂, x₂, y₂⟩)
    · exact congrArg (fun x ↦ inl (F (s, x))) hr
    · exact False.elim hr
    · rcases hr with ⟨rfl, rfl⟩; exact (seg_zero _ _).symm
    · exact False.elim hr
    · exact congrArg (fun y ↦ inr (H (s, y))) hr
    · rcases hr with ⟨rfl, rfl⟩; exact (seg_one _ _).symm
    · rcases hr with ⟨rfl, rfl⟩; exact seg_zero _ _
    · rcases hr with ⟨rfl, rfl⟩; exact seg_one _ _
    · rcases hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact (seg_zero _ _).trans (seg_zero _ _).symm
      · exact (seg_one _ _).trans (seg_one _ _).symm
      · rfl
  refine { toHomotopy := hq.liftHomotopy rawHom hfib (fun _ ↦ rfl) (fun _ ↦ rfl), prop' := ?_ }
  intro s g z
  induction z using Quotient.ind with
  | _ raw =>
      change hq.liftHomotopy rawHom hfib (fun _ ↦ rfl) (fun _ ↦ rfl) (s, q (rawSMul g raw)) =
        g • hq.liftHomotopy rawHom hfib (fun _ ↦ rfl) (fun _ ↦ rfl) (s, q raw)
      rw [hq.liftHomotopy_apply, hq.liftHomotopy_apply]
      rcases raw with x | (y | ⟨t, x, y⟩)
      · change inl (F (s, g • x)) = g • inl (F (s, x))
        rw [F.map_smul, smul_inl]
      · change inr (H (s, g • y)) = g • inr (H (s, y))
        rw [H.map_smul, smul_inr]
      · change seg t (F (s, g • x)) (H (s, g • y)) = g • seg t (F (s, x)) (H (s, y))
        rw [F.map_smul, H.map_smul, smul_seg]
end UniversalAndFunctorial

@[simp, grind =] theorem equivariantMap_id (G : Type*) (X Y : Type u)
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G X] [SMul G Y] :
    equivariantMap (EquivariantMap.id G X) (EquivariantMap.id G Y) =
      EquivariantMap.id G (TopJoin X Y) := by
  ext z; induction z using ind <;> rfl
section EquivariantHomeomorph
variable {G : Type*} {X X' Y Y' : Type u}
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  [SMul G X] [SMul G X'] [SMul G Y] [SMul G Y']
  (e₁ : EquivariantHomeomorph G X X') (e₂ : EquivariantHomeomorph G Y Y')
/-- Functorial action of `TopJoin` on bundled `G`-equivariant homeomorphisms. -/
def equivariantHomeomorph : EquivariantHomeomorph G (TopJoin X Y) (TopJoin X' Y') where
  toHomeomorph :=
    { toFun := equivariantMap e₁.toEquivariantMap e₂.toEquivariantMap
      invFun := equivariantMap e₁.symm.toEquivariantMap e₂.symm.toEquivariantMap
      left_inv := fun z ↦ by
        change (equivariantMap e₁.symm.toEquivariantMap e₂.symm.toEquivariantMap).comp
          (equivariantMap e₁.toEquivariantMap e₂.toEquivariantMap) z = z
        rw [← equivariantMap_comp, e₁.symm_toEquivariantMap_comp, e₂.symm_toEquivariantMap_comp,
          equivariantMap_id]; rfl
      right_inv := fun z ↦ by
        change (equivariantMap e₁.toEquivariantMap e₂.toEquivariantMap).comp
          (equivariantMap e₁.symm.toEquivariantMap e₂.symm.toEquivariantMap) z = z
        rw [← equivariantMap_comp, e₁.toEquivariantMap_comp_symm, e₂.toEquivariantMap_comp_symm,
          equivariantMap_id]; rfl
      continuous_toFun := (equivariantMap e₁.toEquivariantMap e₂.toEquivariantMap).continuous
      continuous_invFun :=
        (equivariantMap e₁.symm.toEquivariantMap e₂.symm.toEquivariantMap).continuous }
  map_smul' := (equivariantMap e₁.toEquivariantMap e₂.toEquivariantMap).map_smul

@[simp, grind =] theorem equivariantHomeomorph_inl (x : X) :
    equivariantHomeomorph e₁ e₂ (inl x) = inl (e₁ x) := rfl

@[simp, grind =] theorem equivariantHomeomorph_inr (y : Y) :
    equivariantHomeomorph e₁ e₂ (inr y) = inr (e₂ y) := rfl

@[simp, grind =] theorem equivariantHomeomorph_seg (t : unitInterval) (x : X) (y : Y) :
    equivariantHomeomorph e₁ e₂ (seg t x y) = seg t (e₁ x) (e₂ y) := rfl
end EquivariantHomeomorph
/-- Symmetry `G`-equivariant map `TopJoin X Y →_G TopJoin Y X` swapping endpoints and reversing the
join parameter via `unitInterval.symm`. -/
def commEquivariantMap (G : Type*) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] : EquivariantMap G (TopJoin X Y) (TopJoin Y X) :=
  equivariantDesc (inrEquivariant G Y X) (inlEquivariant G Y X)
    ⟨fun p ↦ seg (unitInterval.symm p.1) p.2.2 p.2.1,
      continuous_seg.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd)))⟩
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ _ _ ↦ rfl)

/-- Symmetry `G`-equivariant homeomorphism `TopJoin X Y ≃ₜ_G TopJoin Y X`. -/
def commEquivariantHomeomorph (G : Type*) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [SMul G X] [SMul G Y] : EquivariantHomeomorph G (TopJoin X Y) (TopJoin Y X) where
  toHomeomorph :=
    { toFun := commEquivariantMap G X Y
      invFun := commEquivariantMap G Y X
      left_inv := fun z ↦ by
        induction z using ind with
        | hinl _ => rfl
        | hinr _ => rfl
        | hseg t x y => change seg (unitInterval.symm (unitInterval.symm t)) x y = seg t x y; simp
      right_inv := fun z ↦ by
        induction z using ind with
        | hinl _ => rfl
        | hinr _ => rfl
        | hseg t y x => change seg (unitInterval.symm (unitInterval.symm t)) y x = seg t y x; simp
      continuous_toFun := (commEquivariantMap G X Y).continuous
      continuous_invFun := (commEquivariantMap G Y X).continuous }
  map_smul' := (commEquivariantMap G X Y).map_smul

/-! ### Iterated right-joins and self-joins -/

/-- Iterated right-join $X *_q A$ defined recursively by $X *_0 A = X$ and
$X *_{q + 1} A = (X *_q A) * A$. -/
def iteratedJoinWith : ℕ → Type u → Type u → Type u
  | 0, _, X => X
  | q + 1, A, X => TopJoin (iteratedJoinWith q A X) A

/-- Iterated self-join $*^k A := A *_k A$ (`iteratedJoin 0 A = A`). -/
abbrev iteratedJoin (k : ℕ) (A : Type u) : Type u := iteratedJoinWith k A A

/-- Diagonal scalar multiplication on `TopJoin.iteratedJoinWith q A X`. -/
instance instSMulIteratedJoinWith {G : Type*} (q : ℕ) (A X : Type u) [instA : SMul G A]
    [instX : SMul G X] : SMul G (iteratedJoinWith q A X) :=
  match q with
  | 0 => instX
  | q + 1 => @TopJoin.instSMul _ A G (instSMulIteratedJoinWith q A X) instA

/-- Diagonal `MulAction` of `G` on `TopJoin.iteratedJoinWith q A X`. -/
instance instMulActionIteratedJoinWith {G : Type*} [Monoid G] (q : ℕ) (A X : Type u)
    [instA : MulAction G A] [instX : MulAction G X] : MulAction G (iteratedJoinWith q A X) :=
  match q with
  | 0 => instX
  | q + 1 => @TopJoin.instMulAction _ A G _ (instMulActionIteratedJoinWith q A X) instA

/-- Quotient topology on `TopJoin.iteratedJoinWith q A X`. -/
instance instTopologicalSpaceIteratedJoinWith (q : ℕ) (A X : Type u)
    [instA : TopologicalSpace A] [instX : TopologicalSpace X] :
    TopologicalSpace (iteratedJoinWith q A X) :=
  match q with
  | 0 => instX
  | q + 1 => @TopJoin.instTopologicalSpace _ A (instTopologicalSpaceIteratedJoinWith q A X) instA

/-- Continuous constant-element scalar action on `TopJoin.iteratedJoinWith q A X`. -/
instance instContinuousConstSMulIteratedJoinWith {G : Type*} (q : ℕ) (A X : Type u)
    [TopologicalSpace A] [TopologicalSpace X] [SMul G A] [SMul G X]
    [instCA : ContinuousConstSMul G A] [instCX : ContinuousConstSMul G X] :
    ContinuousConstSMul G (iteratedJoinWith q A X) :=
  match q with
  | 0 => instCX
  | q + 1 => @TopJoin.instContinuousConstSMul G _ A _ _ _ _
      (instContinuousConstSMulIteratedJoinWith q A X) instCA

/-- If `G` acts freely on `A` and `X`, then `G` acts freely on `TopJoin.iteratedJoinWith q A X`. -/
theorem isFreeAction_iteratedJoinWith {G : Type*} [Monoid G] {A X : Type u}
    [MulAction G A] [MulAction G X] (hA : IsFreeAction G A) (hX : IsFreeAction G X) (q : ℕ) :
    IsFreeAction G (iteratedJoinWith q A X) := by
  induction q with | zero => exact hX | succ _ ih => exact ih.topJoin hA

/-- If `G` acts freely on `A`, then `G` acts freely on `TopJoin.iteratedJoin m A` for all
`m : ℕ`. -/
theorem isFreeAction_iteratedJoin {G : Type*} [Monoid G] {A : Type u}
    [MulAction G A] (hA : IsFreeAction G A) (m : ℕ) :
    IsFreeAction G (iteratedJoin m A) := isFreeAction_iteratedJoinWith hA hA m

/-- Canonical `G`-equivariant left-endpoint inclusion $X \to_G X *_q A$. -/
def iteratedInl (q : ℕ) (G : Type*) (A X : Type u) [TopologicalSpace A] [TopologicalSpace X]
    [SMul G A] [SMul G X] : EquivariantMap G X (iteratedJoinWith q A X) :=
  match q with
  | 0 => EquivariantMap.id G X
  | q + 1 => (inlEquivariant G (iteratedJoinWith q A X) A).comp (iteratedInl q G A X)

/-- Reassociation `G`-equivariant homeomorphism $(X *_q A) *_k A \cong_G X *_{q + k} A$. -/
def iteratedJoinWithAddEquiv (k q : ℕ) (G : Type*) (A X : Type u)
    [TopologicalSpace A] [TopologicalSpace X] [SMul G A] [SMul G X] :
    EquivariantHomeomorph G (iteratedJoinWith k A (iteratedJoinWith q A X))
      (iteratedJoinWith (q + k) A X) :=
  match k with
  | 0 => EquivariantHomeomorph.refl G _
  | k + 1 => equivariantHomeomorph (iteratedJoinWithAddEquiv k q G A X) (.refl G A)
section IteratedJoinProps
variable {G : Type*} {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace Y] [SMul G A] [SMul G X] [SMul G Y]
/-- Functorial action of `iteratedJoinWith q A` on `f : EquivariantMap G X Y`. -/
def iteratedJoinWithMap (q : ℕ) (f : EquivariantMap G X Y) :
    EquivariantMap G (iteratedJoinWith q A X) (iteratedJoinWith q A Y) :=
  match q with | 0 => f | q + 1 => equivariantMap (iteratedJoinWithMap q f) (EquivariantMap.id G A)

/-- Canonical `G`-equivariant inclusion $X *_m A \to_G X *_n A$ whenever $m \le n$. -/
def iteratedInlStep {m n : ℕ} (hmn : m ≤ n) :
    EquivariantMap G (iteratedJoinWith m A X) (iteratedJoinWith n A X) :=
  (Nat.add_sub_of_le hmn ▸ (iteratedJoinWithAddEquiv (n - m) m G A X).toEquivariantMap).comp
    (iteratedInl (n - m) G A (iteratedJoinWith m A X))

/-- Reassociating $(Y *_q A) *_k A \cong_G Y *_{q + k} A$ in the target preserves nonemptiness. -/
theorem nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_right (k q : ℕ) :
    Nonempty (EquivariantHomotopyClasses G X (iteratedJoinWith k A (iteratedJoinWith q A Y))) ↔
      Nonempty (EquivariantHomotopyClasses G X (iteratedJoinWith (q + k) A Y)) :=
  (EquivariantHomotopyClasses.equivOfHomeomorphRight
    (iteratedJoinWithAddEquiv k q G A Y)).nonempty_congr

/-- Reassociating $(X *_q A) *_k A \cong_G X *_{q + k} A$ in the domain preserves nonemptiness. -/
theorem nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_left (k q : ℕ) :
    Nonempty (EquivariantHomotopyClasses G (iteratedJoinWith k A (iteratedJoinWith q A X)) Y) ↔
      Nonempty (EquivariantHomotopyClasses G (iteratedJoinWith (q + k) A X) Y) :=
  (EquivariantHomotopyClasses.equivOfHomeomorphLeft
    (iteratedJoinWithAddEquiv k q G A X)).nonempty_congr
end IteratedJoinProps
end TopJoin
/-! ### Dai–Lam–Milgram equivariant link, stable link, level, and stable level -/
section LinkAndLevel
/-- Right addition of `1 : EReal` preserves and reflects `≤` on `EReal`. -/
@[simp, grind =] theorem ereal_add_one_le_add_one_iff {a b : EReal} : a + 1 ≤ b + 1 ↔ a ≤ b := by
  simpa using (EReal.addLECancellable_coe 1).add_le_add_iff_right (b := a) (c := b)
section LinkDefs
variable (G : Type*) (A X Y : Type u) [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace Y] [SMul G A] [SMul G X] [SMul G Y]
/-- Set of integer link exponents in `EReal` between `X` and `Y` relative to `A`. -/
def links : Set EReal :=
  { z : EReal |
    (∃ k : ℕ, z = (k : EReal) ∧
      Nonempty (EquivariantHomotopyClasses G X (TopJoin.iteratedJoinWith k A Y))) ∨
    (∃ n : ℕ, z = -((n : ℕ) : EReal) ∧
      Nonempty (EquivariantHomotopyClasses G (TopJoin.iteratedJoinWith n A X) Y)) }

/-- Dai–Lam–Milgram equivariant link $\mathrm{link}_A(X, Y) \in \overline{\mathbb{R}}$. -/
noncomputable def link : EReal := sInf (links G A X Y)

theorem link_def : link G A X Y = sInf (links G A X Y) := rfl

/-- Join-stabilized link $\mathrm{slink}_A(X, Y) = \inf_q \mathrm{link}_A(X *_q A, Y *_q A)$. -/
noncomputable def slink : EReal :=
  ⨅ q : ℕ, link G A (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoinWith q A Y)

theorem slink_def : slink G A X Y =
    ⨅ q : ℕ, link G A (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoinWith q A Y) := rfl
end LinkDefs
section LevelDefs
variable (G : Type*) (A X : Type u) [TopologicalSpace A] [TopologicalSpace X]
  [SMul G A] [SMul G X]
/-- Unstable Dai–Lam–Milgram $A$-level $\mathrm{level}_A(X) = \mathrm{link}_A(X, A) + 1$. -/
noncomputable def levelA : EReal := link G A X A + 1

theorem levelA_def : levelA G A X = link G A X A + 1 := rfl

/-- Stable Dai–Lam–Milgram $A$-level $\mathrm{slevel}_A(X) = \mathrm{slink}_A(X, A) + 1$. -/
noncomputable def slevelA : EReal := slink G A X A + 1

theorem slevelA_def : slevelA G A X = slink G A X A + 1 := rfl
end LevelDefs
section LinkProps
variable {G : Type*} {A X Y : Type u} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace Y] [SMul G A] [SMul G X] [SMul G Y]
private lemma nonempty_iteratedJoinWith_right_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : Nonempty (EquivariantHomotopyClasses G X (TopJoin.iteratedJoinWith k₁ A Y))) :
    Nonempty (EquivariantHomotopyClasses G X (TopJoin.iteratedJoinWith k₂ A Y)) :=
  h.map (EquivariantHomotopyClasses.postcomp (TopJoin.iteratedInlStep hk))

private lemma nonempty_iteratedJoinWith_left_anti {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂)
    (h : Nonempty (EquivariantHomotopyClasses G (TopJoin.iteratedJoinWith n₂ A X) Y)) :
    Nonempty (EquivariantHomotopyClasses G (TopJoin.iteratedJoinWith n₁ A X) Y) :=
  h.map (EquivariantHomotopyClasses.precomp (TopJoin.iteratedInlStep hn))

/-- When $[X, Y]^G$ is empty, `link G A X Y` reduces to $\inf \{k \in \mathbb{N} \mid [X, Y *_k
A]^G \neq \emptyset\}$. -/
theorem link_of_isEmpty (h : IsEmpty (EquivariantHomotopyClasses G X Y)) :
    link G A X Y = sInf { z : EReal | ∃ k : ℕ, z = (k : EReal) ∧
      Nonempty (EquivariantHomotopyClasses G X (TopJoin.iteratedJoinWith k A Y)) } := by
  rw [link_def]; congr 1; ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ Or.inl hz⟩
  rcases hz with hk | ⟨n, _, hn⟩
  · exact hk
  · exact False.elim (h.false (nonempty_iteratedJoinWith_left_anti (Nat.zero_le n) hn).some)

/-- Nonnegative integer threshold: $\mathrm{link}_A(X, Y) \le k \iff [X, Y *_k A]^G \neq
\emptyset$. -/
theorem link_le_natCast_iff (k : ℕ) : link G A X Y ≤ (k : EReal) ↔
    Nonempty (EquivariantHomotopyClasses G X (TopJoin.iteratedJoinWith k A Y)) := by
  refine ⟨fun hle ↦ ?_, fun hne ↦ sInf_le (Or.inl ⟨k, rfl, hne⟩)⟩
  obtain ⟨z, hz, hzlt⟩ := sInf_lt_iff.mp (hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k)))
  rcases hz with ⟨m, rfl, hm⟩ | ⟨n, rfl, hn⟩
  · exact nonempty_iteratedJoinWith_right_mono (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hzlt)) hm
  · exact nonempty_iteratedJoinWith_right_mono (Nat.zero_le k)
      (nonempty_iteratedJoinWith_left_anti (Nat.zero_le n) hn)

/-- Nonpositive integer threshold: $\mathrm{link}_A(X, Y) \le -n \iff [X *_n A, Y]^G \neq
\emptyset$. -/
theorem link_le_neg_natCast_iff (n : ℕ) : link G A X Y ≤ -((n : ℕ) : EReal) ↔
    Nonempty (EquivariantHomotopyClasses G (TopJoin.iteratedJoinWith n A X) Y) := by
  refine ⟨fun hle ↦ ?_, fun hne ↦ sInf_le (Or.inr ⟨n, rfl, hne⟩)⟩
  rcases n with _ | m
  · exact (link_le_natCast_iff (G := G) (A := A) (X := X) (Y := Y) 0).mp (by simpa using hle)
  · have hlt : sInf (links G A X Y) < -((m : ℕ) : EReal) :=
      hle.trans_lt (EReal.neg_lt_neg_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self m)))
    obtain ⟨z, hz, hzlt⟩ := sInf_lt_iff.mp hlt
    rcases hz with ⟨k, rfl, _⟩ | ⟨r, rfl, hr⟩
    · have h0 : (0 : EReal) ≤ (k : EReal) := by exact_mod_cast Nat.zero_le k
      have hneg0 : -((m : ℕ) : EReal) ≤ 0 := by simp
      exact False.elim ((not_lt_of_ge (hneg0.trans h0)) hzlt)
    · have hmr : m < r := Nat.cast_lt.mp (EReal.neg_lt_neg_iff.mp hzlt)
      exact nonempty_iteratedJoinWith_left_anti (Nat.succ_le_of_lt hmr) hr
end LinkProps
/-- Stabilization inequality $\mathrm{slink}_A(X, Y) \le \mathrm{link}_A(X, Y)$. -/
theorem slink_le_link (G : Type*) (A X Y : Type u) [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace Y] [SMul G A] [SMul G X] [SMul G Y] :
    slink G A X Y ≤ link G A X Y := iInf_le _ 0

/-- Stabilization inequality $\mathrm{slevel}_A(X) \le \mathrm{level}_A(X)$. -/
theorem slevelA_le_levelA (G : Type*) (A X : Type u) [TopologicalSpace A] [TopologicalSpace X]
    [SMul G A] [SMul G X] :
    slevelA G A X ≤ levelA G A X := add_le_add_left (slink_le_link G A X A) 1
section LevelProps
variable {G : Type*} {A X X' : Type u} [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace X'] [SMul G A] [SMul G X] [SMul G X']
/-- Threshold characterization $\mathrm{level}_A(X) \le k + 1 \iff [X, *^k A]^G \neq \emptyset$. -/
theorem levelA_le_succ_natCast_iff (k : ℕ) :
    levelA G A X ≤ ((k + 1 : ℕ) : EReal) ↔
      Nonempty (EquivariantHomotopyClasses G X (TopJoin.iteratedJoin k A)) := by
  have hcast : ((k + 1 : ℕ) : EReal) = (k : EReal) + 1 := by exact_mod_cast rfl
  rw [levelA_def, hcast, ereal_add_one_le_add_one_iff, link_le_natCast_iff]

/-- Threshold characterization $\mathrm{slevel}_A(X) \le m + 1 \iff \exists q,\ [X *_q A,
*^{m + q} A]^G \neq \emptyset$. -/
theorem slevelA_le_succ_natCast_iff (m : ℕ) :
    slevelA G A X ≤ ((m + 1 : ℕ) : EReal) ↔
      ∃ q : ℕ, Nonempty (EquivariantHomotopyClasses G
        (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoin (m + q) A)) := by
  have hcast : ((m + 1 : ℕ) : EReal) = (m : EReal) + 1 := by exact_mod_cast rfl
  rw [slevelA_def, hcast, ereal_add_one_le_add_one_iff]
  constructor
  · intro hle
    have hlt : slink G A X A < ((m + 1 : ℕ) : EReal) :=
      hle.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self m))
    obtain ⟨q, hq⟩ := iInf_lt_iff.mp hlt
    obtain ⟨z, hz, hzlt⟩ := sInf_lt_iff.mp hq
    have hz_le : z ≤ (m : EReal) := by
      rcases hz with ⟨k, rfl, _⟩ | ⟨n, rfl, _⟩
      · exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hzlt))
      · have hneg0 : -((n : ℕ) : EReal) ≤ 0 := by simp
        exact hneg0.trans (by exact_mod_cast Nat.zero_le m)
    have hne := (link_le_natCast_iff m).mp ((sInf_le hz).trans hz_le)
    have hadd := (TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_right m q).mp hne
    exact ⟨q, Nat.add_comm q m ▸ hadd⟩
  · rintro ⟨q, hq⟩
    have hq' : Nonempty (EquivariantHomotopyClasses G
        (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoin (q + m) A)) := Nat.add_comm m q ▸ hq
    have hne := (TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_right m q).mpr hq'
    exact (iInf_le _ q).trans ((link_le_natCast_iff m).mpr hne)

/-- Covariant monotonicity of `link` in the first space along `f : EquivariantMap G X X'`. -/
theorem link_le_of_equivariantMap_left {Y : Type u} [TopologicalSpace Y] [SMul G Y]
    (f : EquivariantMap G X X') :
    link G A X Y ≤ link G A X' Y := by
  refine sInf_le_sInf fun z hz ↦ ?_
  rcases hz with ⟨k, rfl, ⟨c⟩⟩ | ⟨n, rfl, ⟨c⟩⟩
  · exact Or.inl ⟨k, rfl, ⟨EquivariantHomotopyClasses.precomp f c⟩⟩
  · exact Or.inr ⟨n, rfl,
      ⟨EquivariantHomotopyClasses.precomp (TopJoin.iteratedJoinWithMap n f) c⟩⟩

/-- Covariant monotonicity of `levelA` along `f : EquivariantMap G X X'`. -/
theorem levelA_le_of_equivariantMap (f : EquivariantMap G X X') : levelA G A X ≤ levelA G A X' :=
  add_le_add_left (link_le_of_equivariantMap_left f) 1

/-- Covariant monotonicity of `slevelA` along `f : EquivariantMap G X X'`. -/
theorem slevelA_le_of_equivariantMap (f : EquivariantMap G X X') :
    slevelA G A X ≤ slevelA G A X' :=
  add_le_add_left
    (iInf_mono fun q ↦ link_le_of_equivariantMap_left (TopJoin.iteratedJoinWithMap q f)) 1
end LevelProps
/-! ### Join destabilization -/
section Destabilize
variable (G : Type*) (A X Y : Type u) [TopologicalSpace A] [TopologicalSpace X]
  [TopologicalSpace Y] [SMul G A] [SMul G X] [SMul G Y]
/-- `GJoinDestabilizes G A X Y` asserts $[X *_q A, Y *_q A]^G \neq \emptyset \implies [X, Y]^G
\neq \emptyset$ for all $q \in \mathbb{N}$. -/
def GJoinDestabilizes : Prop :=
  ∀ q : ℕ, Nonempty (EquivariantHomotopyClasses G
    (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoinWith q A Y)) →
    Nonempty (EquivariantHomotopyClasses G X Y)

@[simp, grind =] theorem gJoinDestabilizes_iff : GJoinDestabilizes G A X Y ↔
    ∀ q : ℕ, Nonempty (EquivariantHomotopyClasses G
      (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoinWith q A Y)) →
      Nonempty (EquivariantHomotopyClasses G X Y) := Iff.rfl
end Destabilize
/-- Single-step join destabilization at every stage implies `GJoinDestabilizes G A X Y`. -/
theorem GJoinDestabilizes.of_step {G : Type*} {A X Y : Type u} [TopologicalSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] [SMul G A] [SMul G X] [SMul G Y]
    (hstep : ∀ q : ℕ, Nonempty (EquivariantHomotopyClasses G
      (TopJoin (TopJoin.iteratedJoinWith q A X) A) (TopJoin (TopJoin.iteratedJoinWith q A Y) A)) →
      Nonempty (EquivariantHomotopyClasses G
        (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoinWith q A Y))) :
    GJoinDestabilizes G A X Y := by
  intro q; induction q with | zero => exact id | succ q ih => exact fun h ↦ ih (hstep q h)

/-- When negative link shifts $[X *_{q + 1} A, *^q A]^G$ are ruled out and `GJoinDestabilizes`
holds against $*^k A$ for every $k \in \mathbb{N}$, the stable and unstable $A$-levels coincide. -/
theorem slevelA_eq_levelA_of_gJoinDestabilizes {G : Type*} {A X : Type u} [TopologicalSpace A]
    [TopologicalSpace X] [SMul G A] [SMul G X]
    (hno_neg : ∀ q : ℕ, IsEmpty (EquivariantHomotopyClasses G
      (TopJoin.iteratedJoinWith (q + 1) A X) (TopJoin.iteratedJoin q A)))
    (hdestab : ∀ k : ℕ, GJoinDestabilizes G A X (TopJoin.iteratedJoin k A)) :
    slevelA G A X = levelA G A X := by
  refine le_antisymm (slevelA_le_levelA G A X) ?_
  rw [levelA_def, slevelA_def, ereal_add_one_le_add_one_iff, slink_def]
  refine le_iInf fun q ↦ le_sInf fun z hz ↦ ?_
  rcases hz with ⟨k, rfl, hk⟩ | ⟨n, rfl, hn⟩
  · have hadd := (TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_right k q).mp hk
    have hcomm : Nonempty (EquivariantHomotopyClasses G
        (TopJoin.iteratedJoinWith q A X) (TopJoin.iteratedJoin (k + q) A)) :=
      Nat.add_comm q k ▸ hadd
    have hsplit :=
      (TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_right q k).mpr hcomm
    exact (link_le_natCast_iff k).mpr (hdestab k q hsplit)
  · rcases n with _ | m
    · simpa using (link_le_natCast_iff 0).mpr (hdestab 0 q hn)
    · have hadd :=
        (TopJoin.nonempty_equivariantHomotopyClasses_iteratedJoinWith_add_left (m + 1) q).mp hn
      obtain ⟨c⟩ := nonempty_iteratedJoinWith_left_anti (by omega : q + 1 ≤ q + (m + 1)) hadd
      exact False.elim ((hno_neg q).false c)

/-- On any nonempty space `X` with a discrete group `G` acting on itself and on `X`, a Borsuk–Ulam
non-existence theorem `IsEmpty [*^(q + 1) G, *^q G]^G` rules out negative link shifts on `X`. -/
theorem isEmpty_iteratedJoinWith_succ_of_nonempty {G X : Type u} [Monoid G] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [MulAction G X] [Nonempty X]
    (hbu : ∀ q : ℕ, IsEmpty (EquivariantHomotopyClasses G
      (TopJoin.iteratedJoin (q + 1) G) (TopJoin.iteratedJoin q G))) (q : ℕ) :
    IsEmpty (EquivariantHomotopyClasses G
      (TopJoin.iteratedJoinWith (q + 1) G X) (TopJoin.iteratedJoin q G)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let orbitMap : EquivariantMap G G X :=
    { toContinuousMap := ⟨fun g ↦ g • x₀, continuous_of_discreteTopology⟩
      map_smul' := fun g h ↦ mul_smul g h x₀ }
  exact ⟨fun c ↦ (hbu q).false
    (EquivariantHomotopyClasses.precomp (TopJoin.iteratedJoinWithMap (q + 1) orbitMap) c)⟩
end LinkAndLevel
/-! ### Topological-group join-pushout extension of subgroup-nullhomotopic maps -/
section TopologicalGroupJoinExtension
variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [MulAction G Y] [ContinuousSMul G X] [ContinuousSMul G Y]
/-- Over a topological group `G` acting continuously on `X` and `Y`, any `G`-equivariant class
whose `H`-restriction is constant extends to a `G`-equivariant map `X * (G / H) →_G Y`. -/
theorem nonempty_equivariantMap_topJoin_quotient_of_restrictionHitsConstant
    (h : RestrictionHitsConstant G H X Y) :
    Nonempty (EquivariantMap G (TopJoin X (G ⧸ H)) Y) := by
  rw [restrictionHitsConstant_iff_exists_equivariantMap] at h
  rcases h with ⟨f, y₀, hy₀, ⟨F⟩⟩
  have hfr_rel : ∀ g₁ g₂ : G, @Setoid.r G (QuotientGroup.leftRel H) g₁ g₂ → g₁ • y₀ = g₂ • y₀ := by
    intro g₁ g₂ hrel
    have hk : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
    have hg₂ : g₂ = g₁ * (⟨g₁⁻¹ * g₂, hk⟩ : H).val := (mul_inv_cancel_left g₁ g₂).symm
    rw [hg₂, mul_smul]
    exact (congrArg (g₁ • ·) (hy₀ ⟨g₁⁻¹ * g₂, hk⟩)).symm
  let frFun : G ⧸ H → Y := fun q ↦ Quotient.liftOn' q (fun g : G ↦ g • y₀) hfr_rel
  let fr : EquivariantMap G (G ⧸ H) Y :=
    { toContinuousMap := ⟨frFun,
        QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr
          (continuous_id.smul continuous_const)⟩
      map_smul' := fun a q ↦ Quotient.inductionOn q fun g ↦ mul_smul a g y₀ }
  let fsUp : unitInterval × X × G → Y := fun p ↦ p.2.2 • F (p.1, p.2.2⁻¹ • p.2.1)
  have hfsUp_cont : Continuous fsUp :=
    (continuous_snd.comp continuous_snd).smul
      (F.continuous.comp (continuous_fst.prodMk
        (((continuous_snd.comp continuous_snd).inv).smul (continuous_fst.comp continuous_snd))))
  let fsFun : unitInterval × X × (G ⧸ H) → Y := fun p ↦
    Quotient.liftOn' p.2.2 (fun g : G ↦ g • F (p.1, g⁻¹ • p.2.1)) fun g₁ g₂ hrel ↦ by
      have hk : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
      let k : H := ⟨g₁⁻¹ * g₂, hk⟩
      have hg₂ : g₂ = g₁ * k.val := (mul_inv_cancel_left g₁ g₂).symm
      have hg₂_inv : g₂⁻¹ • p.2.1 = (k⁻¹ : H) • (g₁⁻¹ • p.2.1) := by
        change g₂⁻¹ • p.2.1 = (k.val)⁻¹ • (g₁⁻¹ • p.2.1)
        rw [hg₂, mul_inv_rev, mul_smul]
      rw [hg₂_inv, F.map_smul p.1 k⁻¹, hg₂, mul_smul]
      have hcancel : k.val • ((k⁻¹ : H) • F (p.1, g₁⁻¹ • p.2.1)) = F (p.1, g₁⁻¹ • p.2.1) := by
        change k.val • ((k.val)⁻¹ • F (p.1, g₁⁻¹ • p.2.1)) = F (p.1, g₁⁻¹ • p.2.1)
        rw [smul_inv_smul]
      rw [hcancel]
  have hqmap : IsOpenQuotientMap
      (Prod.map (@id unitInterval) (Prod.map (@id X) (QuotientGroup.mk : G → G ⧸ H))) :=
    IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk)
  refine ⟨TopJoin.equivariantDesc f fr ⟨fsFun, hqmap.isQuotientMap.continuous_iff.mpr hfsUp_cont⟩
    ?_ ?_ ?_⟩
  · intro x q; refine Quotient.inductionOn q fun g ↦ ?_
    change g • F (0, g⁻¹ • x) = f x
    rw [F.apply_zero, EquivariantMap.restrictSubgroup_apply, f.map_smul, smul_inv_smul]
  · intro x q; refine Quotient.inductionOn q fun g ↦ ?_
    change g • F (1, g⁻¹ • x) = g • y₀
    rw [F.apply_one, EquivariantMap.constOfFixed_apply]
  · intro a t x q; refine Quotient.inductionOn q fun g ↦ ?_
    change (a * g) • F (t, (a * g)⁻¹ • (a • x)) = a • (g • F (t, g⁻¹ • x))
    rw [mul_inv_rev, mul_smul g⁻¹ a⁻¹, inv_smul_smul, mul_smul]

/-- Over a topological group `G` acting continuously on `X` and `Y`, any `G`-equivariant class
whose restriction to `⊥` is constant extends to `EquivariantMap G (TopJoin X G) Y`. -/
theorem nonempty_equivariantMap_topJoin_self_of_restrictionHitsConstant_bot
    (h : RestrictionHitsConstant G (⊥ : Subgroup G) X Y) :
    Nonempty (EquivariantMap G (TopJoin X G) Y) := by
  rw [restrictionHitsConstant_iff_exists_equivariantMap] at h
  rcases h with ⟨f, y₀, _, ⟨F⟩⟩
  let fr : EquivariantMap G G Y :=
    { toContinuousMap := ⟨fun g ↦ g • y₀, continuous_id.smul continuous_const⟩
      map_smul' := fun a g ↦ mul_smul a g y₀ }
  let fs : C(unitInterval × X × G, Y) :=
    ⟨fun p ↦ p.2.2 • F (p.1, p.2.2⁻¹ • p.2.1),
      (continuous_snd.comp continuous_snd).smul
        (F.continuous.comp (continuous_fst.prodMk
          (((continuous_snd.comp continuous_snd).inv).smul (continuous_fst.comp continuous_snd))))⟩
  refine ⟨TopJoin.equivariantDesc f fr fs ?_ ?_ ?_⟩
  · intro x g; change g • F (0, g⁻¹ • x) = f x
    rw [F.apply_zero, EquivariantMap.restrictSubgroup_apply, f.map_smul, smul_inv_smul]
  · intro x g; change g • F (1, g⁻¹ • x) = g • y₀
    rw [F.apply_one, EquivariantMap.constOfFixed_apply]
  · intro a t x g
    change (a * g) • F (t, (a * g)⁻¹ • (a • x)) = a • (g • F (t, g⁻¹ • x))
    rw [mul_inv_rev, mul_smul g⁻¹ a⁻¹, inv_smul_smul, mul_smul]

/-- Homotopy-class form of `nonempty_equivariantMap_topJoin_self_of_restrictionHitsConstant_bot`:
any `G`-equivariant class whose `⊥`-restriction is constant produces a `G`-equivariant homotopy
class on `TopJoin X G`. -/
theorem nonempty_topJoin_self_of_restrictionHitsConstant_bot
    (h : RestrictionHitsConstant G (⊥ : Subgroup G) X Y) :
    Nonempty (EquivariantHomotopyClasses G (TopJoin X G) Y) :=
  (nonempty_equivariantMap_topJoin_self_of_restrictionHitsConstant_bot h).map
    EquivariantHomotopyClasses.mk
end TopologicalGroupJoinExtension
/-! ### Concrete `[Nontrivial]` evaluations and witnesses -/
section Witnesses
/-- There is no continuous $\mathbb{Z}/2\mathbb{Z}$-equivariant map from the self-join
$(\mathbb{Z}/2\mathbb{Z}) * (\mathbb{Z}/2\mathbb{Z})$ to $\mathbb{Z}/2\mathbb{Z}$. -/
theorem isEmpty_equivariantMap_topJoin_zmod2_self :
    IsEmpty (EquivariantMap (Multiplicative (ZMod 2))
      (TopJoin (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2))) := by
  refine ⟨fun f ↦ ?_⟩
  let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hpath1 : Continuous (fun t : unitInterval ↦ f (TopJoin.seg t 1 1)) :=
    f.continuous.comp (TopJoin.continuous_seg.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
  have hpath2 : Continuous (fun t : unitInterval ↦ f (TopJoin.seg t γ 1)) :=
    f.continuous.comp (TopJoin.continuous_seg.comp
      (continuous_id.prodMk (continuous_const.prodMk continuous_const)))
  have heq1 : f (TopJoin.inl 1) = f (TopJoin.inr 1) := by
    rw [← TopJoin.seg_zero 1 1, ← TopJoin.seg_one 1 1]
    exact hpath1.isConst_of_preconnectedSpace 0 1
  have heq2 : f (TopJoin.inl γ) = f (TopJoin.inr 1) := by
    rw [← TopJoin.seg_zero γ 1, ← TopJoin.seg_one γ 1]
    exact hpath2.isConst_of_preconnectedSpace 0 1
  have hfix : γ * f (TopJoin.inl 1) = f (TopJoin.inl 1) := by
    calc
      γ * f (TopJoin.inl 1) = γ • f (TopJoin.inl 1) := rfl
      _ = f (γ • TopJoin.inl 1) := (f.map_smul γ _).symm
      _ = f (TopJoin.inl γ) := by simp [γ]
      _ = f (TopJoin.inl 1) := heq2.trans heq1.symm
  have hγ1 : γ = 1 := by simpa using congrArg (· * (f (TopJoin.inl 1))⁻¹) hfix
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hγ1

/-- Emptiness of $[(\mathbb{Z}/2\mathbb{Z}) * (\mathbb{Z}/2\mathbb{Z}),
\mathbb{Z}/2\mathbb{Z}]^{\mathbb{Z}/2\mathbb{Z}}$. -/
theorem isEmpty_equivariantHomotopyClasses_topJoin_zmod2_self :
    IsEmpty (EquivariantHomotopyClasses (Multiplicative (ZMod 2))
      (TopJoin (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2))) :=
  ⟨fun c ↦ by
    obtain ⟨f, _⟩ := Quotient.exists_rep c
    exact isEmpty_equivariantMap_topJoin_zmod2_self.false f⟩

/-- On $\mathbb{Z}/2\mathbb{Z}$, $\mathrm{link}_{\mathbb{Z}/2}(\mathbb{Z}/2, \mathbb{Z}/2) = 0$. -/
@[simp] theorem link_zmod2_self :
    link (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) = 0 := by
  refine le_antisymm ?_ ?_
  · simpa only [Nat.cast_zero] using
      (link_le_natCast_iff (A := Multiplicative (ZMod 2)) (Y := Multiplicative (ZMod 2)) 0).mpr
        ⟨EquivariantHomotopyClasses.mk
          (EquivariantMap.id (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))⟩
  · refine le_sInf fun z hz ↦ ?_
    rcases hz with ⟨k, rfl, _⟩ | ⟨n, rfl, hn⟩
    · exact_mod_cast Nat.zero_le k
    · rcases n with _ | m
      · simp
      · obtain ⟨c⟩ := nonempty_iteratedJoinWith_left_anti (by omega : 1 ≤ m + 1) hn
        exact False.elim (isEmpty_equivariantHomotopyClasses_topJoin_zmod2_self.false c)

/-- On $\mathbb{Z}/2\mathbb{Z}$, $\mathrm{level}_{\mathbb{Z}/2}(\mathbb{Z}/2) = 1$. -/
@[simp] theorem levelA_zmod2_self :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) = 1 := by
  rw [levelA_def, link_zmod2_self, zero_add]

/-- For the self-join $(\mathbb{Z}/2\mathbb{Z}) * (\mathbb{Z}/2\mathbb{Z})$,
$\mathrm{link}_{\mathbb{Z}/2}((\mathbb{Z}/2) * (\mathbb{Z}/2), \mathbb{Z}/2) = 1$. -/
@[simp] theorem link_topJoin_zmod2_self :
    link (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (TopJoin (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
      (Multiplicative (ZMod 2)) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [Nat.cast_one] using
      (link_le_natCast_iff (G := Multiplicative (ZMod 2)) (A := Multiplicative (ZMod 2))
        (X := TopJoin (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))
        (Y := Multiplicative (ZMod 2)) 1).mpr
        ⟨EquivariantHomotopyClasses.mk (EquivariantMap.id (Multiplicative (ZMod 2))
          (TopJoin (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))))⟩
  · rw [link_of_isEmpty isEmpty_equivariantHomotopyClasses_topJoin_zmod2_self]
    refine le_sInf fun z hz ↦ ?_
    rcases hz with ⟨k, rfl, hk⟩
    rcases k with _ | k
    · exact False.elim (isEmpty_equivariantHomotopyClasses_topJoin_zmod2_self.false hk.some)
    · exact_mod_cast (by omega : 1 ≤ k + 1)

/-- For the self-join $(\mathbb{Z}/2\mathbb{Z}) * (\mathbb{Z}/2\mathbb{Z})$,
$\mathrm{level}_{\mathbb{Z}/2}((\mathbb{Z}/2) * (\mathbb{Z}/2)) = 2$. -/
@[simp] theorem levelA_topJoin_zmod2_self :
    levelA (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (TopJoin (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) = 2 := by
  rw [levelA_def, link_topJoin_zmod2_self]; norm_num

/-- Positive `[Nontrivial]` witness: `GJoinDestabilizes` holds for $\mathbb{Z}/2\mathbb{Z}$ on
itself. -/
theorem gJoinDestabilizes_zmod2_self :
    GJoinDestabilizes (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
  fun _ _ ↦ ⟨EquivariantHomotopyClasses.mk
    (EquivariantMap.id (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))⟩

/-- Negative `[Nontrivial]` witness: joining with discrete $\mathbb{Z}$ (which fixes $0$) creates
constant `ℤˣ`-equivariant maps into `TopJoin ℤˣ ℤ` while $[ℤ, ℤˣ]^{ℤˣ} = \emptyset$, refuting
`GJoinDestabilizes ℤˣ ℤ ℤ ℤˣ`. -/
theorem not_gJoinDestabilizes_units_int : ¬ GJoinDestabilizes ℤˣ ℤ ℤ ℤˣ := by
  intro hdest
  let cMap : EquivariantMap ℤˣ (TopJoin ℤ ℤ) (TopJoin ℤˣ ℤ) :=
    EquivariantMap.constOfFixed ℤˣ (TopJoin ℤ ℤ) (TopJoin.inr (0 : ℤ))
      fun u ↦ by rw [TopJoin.smul_inr, smul_zero]
  have hjoin : Nonempty (EquivariantHomotopyClasses ℤˣ
      (TopJoin.iteratedJoinWith 1 ℤ ℤ) (TopJoin.iteratedJoinWith 1 ℤ ℤˣ)) :=
    ⟨EquivariantHomotopyClasses.mk cMap⟩
  obtain ⟨c⟩ := hdest 1 hjoin
  obtain ⟨f, _⟩ := Quotient.exists_rep c
  exact not_isFreeAction_units_int (IsFreeAction.of_equivariantMap f (isFreeAction_self ℤˣ))
end Witnesses

module

public import PaperLib.CategoryTheory.Garside.StructureCategory

/-!
# Unit-Free Presentations and Garside Properties of Structure Categories

Unit-free subquiver `NonUnitQuiver V ε`, unit-free right-cyclic condition `HasUnitFreeStarCond`,
induced short right-complement map `nonUnitStar`, unit-free presentation `unitFreeStructRel`,
agreement of `varthetaStar (nonUnitStar star hUF)` with unit-stripped `pathStar star`, sharp
cube property, categorical equivalence `structureCategoryEquivUnitFreePres`, and Garside
properties (iii)–(vi) for `StructureCategory star ε`: absence of nontrivial isomorphisms,
left-cancellativity, unique conditional right-LCMs, Noetherianity, atom characterization, and
Garside family generation by right-LCM closure of non-unit morphisms (Dehornoy et al.,
Chapter XIV §2).

## Main declarations

* `NonUnitQuiver`, `HasUnitFreeStarCond`, `hasUnitFreeStarCond_def`, `hasUnitFreeStarCond_iff`,
  `nonUnitStar`, `nonUnitStar_self`, `nonUnitStar_eq_some_iff`, `nonUnitStar_eq_none_iff`
* `unitFreeStructRel`, `isHomogeneousRel_unitFreeStructRel`,
  `isShortRightComplemented_unitFreeStructRel`
* `embedNonUnitPath`, `stripUnitsPath`, `varthetaStar_nonUnitStar_eq`,
  `varthetaStar_nonUnitStar_stripUnitsPath`, `hasSharpCube_nonUnitStar`,
  `hasSharpArrowCube_nonUnitStar`, `structureCategoryEquivUnitFreePres`
* `hasNoNontrivialIso_structureCategory`, `isLeftCancellative_structureCategory`,
  `hasCondRightLcms_structureCategory`, `hasUniqueCondRightLcms_structureCategory`,
  `isRightCompl_structureCategory_of_pathStar`, `isRightCompl_iota_map_of_star`,
  `isNoetherian_structureCategory`, `StructureCategory.isAtom_iff`,
  `StructureCategory.isAtom_iff_nonUnitMorphism`, `NonUnitMorphism`,
  `isGenerating_nonUnitMorphism`, `isGarsideFamily_rightLcmClosure_nonUnitMorphism`,
  `rightLcmClosure_nonUnitMorphism_le`
* `UnitCompletion.hasUnitFreeStarCond`,
  `witness_structureCategory_unitCompletion_codiscreteBoolXor`

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

public section

namespace CategoryTheory.Garside

open CategoryTheory

universe u v

/-! ### Section 1: Unit-Free Quiver and Unit-Free Presentation -/

section UnitFreePresentation

/-- Subquiver `Q \ ℰ` of non-unit arrows of `(V, ε)`. -/
@[ext]
structure NonUnitQuiver (V : Type u) [Quiver.{v} V] (ε : ∀ a : V, a ⟶ a) : Type u where
  of ::
  /-- Underlying vertex in `V`. -/
  val : V

instance instQuiverNonUnitQuiver (V : Type u) [Quiver.{v} V] (ε : ∀ a : V, a ⟶ a) :
    Quiver.{v} (NonUnitQuiver V ε) where
  Hom a b := { f : a.val ⟶ b.val // ¬ IsUnitEdge ε f }

variable {V : Type u} [Quiver.{v} V]

/-- Unit-freeness condition for `star` relative to `ε`: `x ⋆ y` can only be a unit arrow when
`x` and `y` already represent the same element of `Quiver.Star a`. -/
def HasUnitFreeStarCond
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (ε : ∀ a : V, a ⟶ a) : Prop :=
  ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) {z : b ⟶ d},
    ¬ IsUnitEdge ε x → ¬ IsUnitEdge ε y → star x y = some ⟨d, z⟩ → IsUnitEdge ε z →
      Quiver.Star.mk y = Quiver.Star.mk x

theorem hasUnitFreeStarCond_def
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) (ε : ∀ a : V, a ⟶ a) :
    HasUnitFreeStarCond star ε ↔
      ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) {z : b ⟶ d},
        ¬ IsUnitEdge ε x → ¬ IsUnitEdge ε y → star x y = some ⟨d, z⟩ → IsUnitEdge ε z →
          Quiver.Star.mk y = Quiver.Star.mk x := Iff.rfl

@[simp, grind =] theorem hasUnitFreeStarCond_iff
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) (ε : ∀ a : V, a ⟶ a) :
    HasUnitFreeStarCond star ε ↔
      ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) {z : b ⟶ d},
        ¬ IsUnitEdge ε x → ¬ IsUnitEdge ε y → star x y = some ⟨d, z⟩ → IsUnitEdge ε z →
          Quiver.Star.mk y = Quiver.Star.mk x := hasUnitFreeStarCond_def star ε

theorem HasUnitFreeStarCond.not_isUnitEdge_of_star_eq_some
    {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε)
    {a b c d : V} (x : a ⟶ b) (y : a ⟶ c) {z : b ⟶ d}
    (hx : ¬ IsUnitEdge ε x) (hy : ¬ IsUnitEdge ε y)
    (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y) (hxy : star x y = some ⟨d, z⟩) :
    ¬ IsUnitEdge ε z :=
  fun hz ↦ hne (hUF x y hx hy hxy hz).symm

private lemma star_mk_val_ne_of_ne {ε : ∀ a : V, a ⟶ a} {a b c : NonUnitQuiver V ε}
    {x : a ⟶ b} {y : a ⟶ c} (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y) :
    Quiver.Star.mk x.val ≠ Quiver.Star.mk y.val := by
  intro h
  obtain ⟨hb, hx⟩ := Sigma.mk.inj h
  obtain rfl : b = c := NonUnitQuiver.ext hb
  exact hne (congrArg Quiver.Star.mk (Subtype.ext (eq_of_heq hx)))

private lemma star_mk_eq_of_val_eq {ε : ∀ a : V, a ⟶ a} {a b c : NonUnitQuiver V ε}
    {x : a ⟶ b} {y : a ⟶ c} (h : Quiver.Star.mk x.val = Quiver.Star.mk y.val) :
    Quiver.Star.mk x = Quiver.Star.mk y := by
  obtain ⟨hb, hx⟩ := Sigma.mk.inj h
  obtain rfl : b = c := NonUnitQuiver.ext hb
  exact congrArg Quiver.Star.mk (Subtype.ext (eq_of_heq hx))

private def nonUnitStarAux
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε)
    {a b c : NonUnitQuiver V ε} (x : a ⟶ b) (y : a ⟶ c)
    (hne : Quiver.Star.mk x.val ≠ Quiver.Star.mk y.val) :
    ∀ o, star x.val y.val = o → Option (Quiver.PathStar b)
  | none, _ => none
  | some ⟨d, z⟩, hxy =>
    some ⟨NonUnitQuiver.of d,
      Quiver.Hom.toPath (⟨z, hUF.not_isUnitEdge_of_star_eq_some x.val y.val x.property y.property
          hne hxy⟩ :
        b ⟶ NonUnitQuiver.of d)⟩

private lemma nonUnitStarAux_congr
    {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    {ε : ∀ a : V, a ⟶ a} {hUF : HasUnitFreeStarCond star ε}
    {a b c : NonUnitQuiver V ε} {x : a ⟶ b} {y : a ⟶ c}
    {hne : Quiver.Star.mk x.val ≠ Quiver.Star.mk y.val} {o : Option (Quiver.Star b.val)}
    (ho : star x.val y.val = o) :
    nonUnitStarAux star hUF x y hne (star x.val y.val) rfl =
      nonUnitStarAux star hUF x y hne o ho := by
  cases ho; rfl

/-- Partial short right-complement map `nonUnitStar` induced on `NonUnitQuiver V ε` by a
unit-free weak RC-system. -/
noncomputable def nonUnitStar
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε) :
    RightComplFn (NonUnitQuiver V ε) :=
  fun {_ b _} x y ↦
    let _ := Classical.propDecidable (Quiver.Star.mk x = Quiver.Star.mk y)
    if h : Quiver.Star.mk x = Quiver.Star.mk y then
      some ⟨b, .nil⟩
    else
      nonUnitStarAux star hUF x y (star_mk_val_ne_of_ne h) (star x.val y.val) rfl

@[simp] theorem nonUnitStar_self
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε)
    {a b : NonUnitQuiver V ε} (x : a ⟶ b) :
    nonUnitStar star hUF x x = some ⟨b, .nil⟩ := by
  dsimp [nonUnitStar]; split_ifs with h
  · rfl
  · exact absurd rfl h

theorem nonUnitStar_eq_some_iff
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε)
    {a b c d : NonUnitQuiver V ε} {x : a ⟶ b} {y : a ⟶ c}
    (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y) (u : Quiver.Path b d) :
    nonUnitStar star hUF x y = some ⟨d, u⟩ ↔
      ∃ (z : b.val ⟶ d.val) (hz : ¬ IsUnitEdge ε z),
        star x.val y.val = some ⟨d.val, z⟩ ∧ u = Quiver.Hom.toPath (⟨z, hz⟩ : b ⟶ d) := by
  dsimp [nonUnitStar]; split_ifs with h
  · exact absurd h hne
  · rcases (by cases star x.val y.val <;> simp :
        star x.val y.val = none ∨ ∃ r, star x.val y.val = some r) with hxy | ⟨⟨d₀, z⟩, hxy⟩
    · rw [nonUnitStarAux_congr hxy, hxy]; simp only [nonUnitStarAux]
      exact ⟨(fun h0 ↦ by cases h0), by rintro ⟨_, _, h1, _⟩; cases h1⟩
    · rw [nonUnitStarAux_congr hxy]; simp only [nonUnitStarAux]; refine ⟨fun h0 ↦ ?_, ?_⟩
      · obtain ⟨hd, hu⟩ := Sigma.mk.inj (Option.some.inj h0)
        rcases d with ⟨d_val⟩
        obtain rfl : d₀ = d_val := congrArg NonUnitQuiver.val hd
        exact ⟨z, _, hxy, (eq_of_heq hu).symm⟩
      · rintro ⟨z', hz', h1, rfl⟩
        rw [hxy] at h1
        obtain ⟨hd, hz_eq⟩ := Sigma.mk.inj (Option.some.inj h1)
        rcases d with ⟨d_val⟩; dsimp at hd; subst d_val
        obtain rfl : z = z' := eq_of_heq hz_eq; rfl

theorem nonUnitStar_eq_none_iff
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε)
    {a b c : NonUnitQuiver V ε} {x : a ⟶ b} {y : a ⟶ c}
    (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y) :
    nonUnitStar star hUF x y = none ↔ star x.val y.val = none := by
  dsimp [nonUnitStar]; split_ifs with h
  · exact absurd h hne
  · rcases (by cases star x.val y.val <;> simp :
        star x.val y.val = none ∨ ∃ r, star x.val y.val = some r) with hxy | ⟨⟨d₀, z⟩, hxy⟩
    · rw [nonUnitStarAux_congr hxy, hxy]; simp only [nonUnitStarAux]
    · rw [nonUnitStarAux_congr hxy, hxy]; simp only [nonUnitStarAux]
      exact ⟨(fun h0 ↦ by cases h0), (fun h0 ↦ by cases h0)⟩

/-- Unit-free presentation relation on `Paths (NonUnitQuiver V ε)` consisting exclusively of
commutation squares `x | (x ⋆ y) ~ y | (y ⋆ x)` for distinct non-unit arrows. -/
inductive unitFreeStructRel
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε) :
    HomRel (Paths (NonUnitQuiver V ε)) where
  | swap {a b c d : NonUnitQuiver V ε} (x : a ⟶ b) (y : a ⟶ c)
      (xy : b ⟶ d) (yx : c ⟶ d)
      (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y)
      (hxy : nonUnitStar star hUF x y = some ⟨d, xy.toPath⟩)
      (hyx : nonUnitStar star hUF y x = some ⟨d, yx.toPath⟩) :
      unitFreeStructRel star hUF
        ((x.toPath.comp xy.toPath : Quiver.Path a d) :
          (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj d)
        ((y.toPath.comp yx.toPath : Quiver.Path a d) :
          (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj d)

/-- `unitFreeStructRel` is a homogeneous presentation relation (all relations have length `2`). -/
theorem isHomogeneousRel_unitFreeStructRel
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε) :
    IsHomogeneousRel (unitFreeStructRel star hUF) := by
  intro _ _ _ _ h; cases h; rfl

private lemma toPath_comp_eq_toPath_comp_toPath {W : Type*} [Quiver W] {a b b' d : W}
    (x : a ⟶ b) (u : Quiver.Path b d) (x' : a ⟶ b') (xy : b' ⟶ d)
    (h : x.toPath.comp u = x'.toPath.comp xy.toPath) :
    Quiver.Star.mk x = Quiver.Star.mk x' ∧ u ≍ xy.toPath := by
  cases u with
  | nil => have hlen := congrArg Quiver.Path.length h; simp [Quiver.Hom.toPath] at hlen
  | cons u₀ z =>
    cases u₀ with
    | cons _ _ => have hlen := congrArg Quiver.Path.length h; simp [Quiver.Hom.toPath] at hlen
    | nil =>
      change (Quiver.Path.nil.cons x).cons z = (Quiver.Path.nil.cons x').cons xy at h
      cases h; exact ⟨rfl, HEq.rfl⟩

private lemma unitFreeStructRel_extract
    {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    {ε : ∀ a : V, a ⟶ a} {hUF : HasUnitFreeStarCond star ε}
    {a b c d : NonUnitQuiver V ε} {x : a ⟶ b} {y : a ⟶ c}
    {u : Quiver.Path b d} {v : Quiver.Path c d}
    (h : unitFreeStructRel star hUF
      ((x.toPath.comp u : Quiver.Path a d) :
        (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj d)
      ((y.toPath.comp v : Quiver.Path a d) :
        (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj d)) :
    nonUnitStar star hUF x y = some ⟨d, u⟩ ∧ nonUnitStar star hUF y x = some ⟨d, v⟩ := by
  generalize hp : (x.toPath.comp u : Quiver.Path a d) = p,
    hq : (y.toPath.comp v : Quiver.Path a d) = q at h
  cases h with
  | swap x₁ y₁ xy yx _ hxy hyx =>
    have h1 := toPath_comp_eq_toPath_comp_toPath x u x₁ xy hp
    have h2 := toPath_comp_eq_toPath_comp_toPath y v y₁ yx hq
    obtain ⟨hb1, hx1⟩ := Sigma.mk.inj h1.1; cases hb1
    obtain rfl : x = x₁ := eq_of_heq hx1; obtain rfl : u = xy.toPath := eq_of_heq h1.2
    obtain ⟨hb2, hy2⟩ := Sigma.mk.inj h2.1; cases hb2
    obtain rfl : y = y₁ := eq_of_heq hy2; obtain rfl : v = yx.toPath := eq_of_heq h2.2
    exact ⟨hxy, hyx⟩

/-- `(NonUnitQuiver V ε, unitFreeStructRel, nonUnitStar)` is a short right-complemented
presentation. -/
theorem isShortRightComplemented_unitFreeStructRel
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε) :
    IsShortRightComplemented (unitFreeStructRel star hUF) (nonUnitStar star hUF) := by
  refine ⟨⟨(isHomogeneousRel_unitFreeStructRel star hUF).hasNoEpsRel, ?_,
    fun _ _ x ↦ nonUnitStar_self star hUF x, ?_, ?_⟩, ?_⟩
  · intro a b d x u v hrel
    generalize hp : (x.toPath.comp u : Quiver.Path a d) = p,
      hq : (x.toPath.comp v : Quiver.Path a d) = q at hrel
    cases hrel with
    | swap x₁ y₁ xy yx hne _ _ =>
      exact hne ((toPath_comp_eq_toPath_comp_toPath x u x₁ xy hp).1.symm.trans
        (toPath_comp_eq_toPath_comp_toPath x v y₁ yx hq).1)
  · intro a b c x y
    by_cases h : Quiver.Star.mk x = Quiver.Star.mk y
    · obtain ⟨hb, hx⟩ := Sigma.mk.inj h; subst hb
      obtain rfl : x = y := eq_of_heq hx; rfl
    · cases hxy : nonUnitStar star hUF x y with
      | none =>
        have h1 := (nonUnitStar_eq_none_iff star hUF h).mp hxy
        have h2 : star y.val x.val = none := by
          rw [← Option.not_isSome_iff_eq_none, ← IsWeakRC.symm (star := star) x.val y.val, h1]; simp
        rw [(nonUnitStar_eq_none_iff star hUF (Ne.symm h)).mpr h2]; rfl
      | some r =>
        rcases r with ⟨d, u⟩
        obtain ⟨z, _, h1, _⟩ := (nonUnitStar_eq_some_iff star hUF h u).mp hxy
        obtain ⟨yx_s, h2, ht⟩ := IsWeakRC.exists_symm h1
        rcases yx_s with ⟨d', w⟩; dsimp at ht; subst d'
        have hw : ¬ IsUnitEdge ε w :=
          hUF.not_isUnitEdge_of_star_eq_some y.val x.val y.property x.property
            (star_mk_val_ne_of_ne (Ne.symm h)) h2
        rw [(nonUnitStar_eq_some_iff star hUF (Ne.symm h)
          (Quiver.Hom.toPath (⟨w, hw⟩ : c ⟶ d))).mpr ⟨w, hw, h2, rfl⟩]; rfl
  · intro a b c d x y u v hne
    refine ⟨fun h ↦ h.elim unitFreeStructRel_extract fun h' ↦
      (unitFreeStructRel_extract h').symm, ?_⟩
    rintro ⟨hxy, hyx⟩
    obtain ⟨z, hz, _, rfl⟩ := (nonUnitStar_eq_some_iff star hUF hne u).mp hxy
    obtain ⟨w, hw, _, rfl⟩ := (nonUnitStar_eq_some_iff star hUF (Ne.symm hne) v).mp hyx
    exact Or.inl (unitFreeStructRel.swap x y ⟨z, hz⟩ ⟨w, hw⟩ hne hxy hyx)
  · intro a b c d x y u hxy hne
    obtain ⟨z, hz, _, rfl⟩ := (nonUnitStar_eq_some_iff star hUF hne u).mp hxy; rfl

/-- Forgetful embedding of a path in `NonUnitQuiver V ε` into `Quiver.Path` on `V`. -/
def embedNonUnitPath {ε : ∀ a : V, a ⟶ a} {a : NonUnitQuiver V ε} :
    ∀ {b : NonUnitQuiver V ε}, Quiver.Path a b → Quiver.Path a.val b.val
  | _, .nil => .nil
  | _, .cons p e => (embedNonUnitPath p).cons e.val

@[simp] theorem embedNonUnitPath_nil {ε : ∀ a : V, a ⟶ a} (a : NonUnitQuiver V ε) :
    embedNonUnitPath (.nil : Quiver.Path a a) = .nil := by simp [embedNonUnitPath]

@[simp] theorem embedNonUnitPath_cons {ε : ∀ a : V, a ⟶ a} {a b c : NonUnitQuiver V ε}
    (p : Quiver.Path a b) (e : b ⟶ c) :
    embedNonUnitPath (p.cons e) = (embedNonUnitPath p).cons e.val := by simp [embedNonUnitPath]

@[simp] theorem embedNonUnitPath_toPath {ε : ∀ a : V, a ⟶ a} {a b : NonUnitQuiver V ε}
    (e : a ⟶ b) : embedNonUnitPath e.toPath = e.val.toPath := by simp [Quiver.Hom.toPath]

@[simp] theorem embedNonUnitPath_comp {ε : ∀ a : V, a ⟶ a} {a b c : NonUnitQuiver V ε}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    embedNonUnitPath (p.comp q) = (embedNonUnitPath p).comp (embedNonUnitPath q) := by
  induction q with
  | nil => simp
  | cons q₀ e ih => simp [Quiver.Path.comp_cons, ih]

@[simp] theorem embedNonUnitPath_length {ε : ∀ a : V, a ⟶ a} {a b : NonUnitQuiver V ε}
    (p : Quiver.Path a b) : (embedNonUnitPath p).length = p.length := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

/-- Strip all unit arrows (`IsUnitEdge ε`) from a path in `V`, producing a path in
`NonUnitQuiver V ε`. -/
noncomputable def stripUnitsPath (ε : ∀ a : V, a ⟶ a) {a : V} :
    ∀ {b : V}, Quiver.Path a b →
      Quiver.Path (@NonUnitQuiver.of V _ ε a) (@NonUnitQuiver.of V _ ε b)
  | _, .nil => .nil
  | _, .cons p e =>
    let _ := Classical.propDecidable (IsUnitEdge ε e)
    if he : IsUnitEdge ε e then
      congrArg (@NonUnitQuiver.of V _ ε) he.eq_endpoints ▸ stripUnitsPath ε p
    else
      (stripUnitsPath ε p).cons ⟨e, he⟩

@[simp] theorem stripUnitsPath_nil (ε : ∀ a : V, a ⟶ a) (a : V) :
    stripUnitsPath ε (.nil : Quiver.Path a a) = .nil := by simp [stripUnitsPath]

theorem stripUnitsPath_cons_of_isUnit {ε : ∀ a : V, a ⟶ a} {a b : V}
    (p : Quiver.Path a b) (e : b ⟶ b) (he : IsUnitEdge ε e) :
    stripUnitsPath ε (p.cons e) = stripUnitsPath ε p := by
  simp only [stripUnitsPath]; split_ifs; rfl

theorem stripUnitsPath_cons_of_not_isUnit {ε : ∀ a : V, a ⟶ a} {a b c : V}
    (p : Quiver.Path a b) (e : b ⟶ c) (he : ¬ IsUnitEdge ε e) :
    stripUnitsPath ε (p.cons e) = (stripUnitsPath ε p).cons ⟨e, he⟩ := by
  simp only [stripUnitsPath]; split_ifs; rfl

theorem stripUnitsPath_toPath_of_isUnit {ε : ∀ a : V, a ⟶ a} {a : V}
    (e : a ⟶ a) (he : IsUnitEdge ε e) : stripUnitsPath ε e.toPath = .nil :=
  stripUnitsPath_cons_of_isUnit .nil e he

theorem stripUnitsPath_toPath_of_not_isUnit {ε : ∀ a : V, a ⟶ a} {a b : V}
    (e : a ⟶ b) (he : ¬ IsUnitEdge ε e) :
    stripUnitsPath ε e.toPath =
      Quiver.Hom.toPath (⟨e, he⟩ : NonUnitQuiver.of a ⟶ NonUnitQuiver.of b) :=
  stripUnitsPath_cons_of_not_isUnit .nil e he

theorem stripUnitsPath_comp (ε : ∀ a : V, a ⟶ a) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    stripUnitsPath ε (p.comp q) = (stripUnitsPath ε p).comp (stripUnitsPath ε q) := by
  induction q with
  | nil => simp
  | cons q₀ e ih =>
    by_cases he : IsUnitEdge ε e
    · obtain rfl := he.eq_endpoints
      rw [Quiver.Path.comp_cons, stripUnitsPath_cons_of_isUnit _ e he,
        stripUnitsPath_cons_of_isUnit q₀ e he, ih]
    · rw [Quiver.Path.comp_cons, stripUnitsPath_cons_of_not_isUnit _ e he,
        stripUnitsPath_cons_of_not_isUnit q₀ e he, ih, Quiver.Path.comp_cons]

theorem stripUnitsPath_eq_nil_of_isUnitPath {ε : ∀ a : V, a ⟶ a} {a : V}
    {u : Quiver.Path a a} (hu : IsUnitPath ε u) : stripUnitsPath ε u = .nil := by
  induction hn : u.length generalizing a u with
  | zero => cases u with | nil => simp | cons => simp at hn
  | succ n ih =>
    cases u with
    | nil => simp at hn
    | cons u' e =>
      rw [isUnitPath_iff, quiverPathAll_cons] at hu
      have hb := hu.2.eq_endpoints; subst hb
      rw [stripUnitsPath_cons_of_isUnit u' e hu.2,
        Quiver.Path.length_cons, Nat.add_right_cancel_iff] at *
      exact ih hu.1 hn

theorem stripUnitsPath_length_zero_iff {ε : ∀ a : V, a ⟶ a} {a b : V}
    (u : Quiver.Path a b) : (stripUnitsPath ε u).length = 0 ↔ IsUnitPath ε u := by
  induction u with
  | nil => simp
  | cons u₀ e ih =>
    by_cases he : IsUnitEdge ε e
    · obtain rfl := he.eq_endpoints
      rw [stripUnitsPath_cons_of_isUnit u₀ e he, isUnitPath_iff, quiverPathAll_cons,
        ← isUnitPath_iff, ih]
      exact ⟨fun h ↦ ⟨h, he⟩, fun h ↦ h.1⟩
    · rw [stripUnitsPath_cons_of_not_isUnit u₀ e he, Quiver.Path.length_cons,
        isUnitPath_iff, quiverPathAll_cons]
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h.2 he⟩

@[simp] theorem stripUnitsPath_embedNonUnitPath {ε : ∀ a : V, a ⟶ a}
    {a b : NonUnitQuiver V ε} (p : Quiver.Path a b) :
    stripUnitsPath ε (embedNonUnitPath p) = p := by
  induction p with
  | nil => simp
  | cons p₀ e ih =>
    rw [embedNonUnitPath_cons, stripUnitsPath_cons_of_not_isUnit _ e.val e.property]
    exact congrArg (fun q ↦ q.cons e) ih

/-- Every path in `V` is `unitEquiv` to the embedding of its unit-stripped path. -/
theorem unitEquiv_embed_strip
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V}
    (p : Quiver.Path a b) :
    unitEquiv star ε (embedNonUnitPath (stripUnitsPath ε p)) p := by
  induction p with
  | nil => simp [unitEquiv_refl star hU .nil]
  | cons p₀ e ih =>
    by_cases he : IsUnitEdge ε e
    · obtain rfl := he.eq_endpoints
      rw [stripUnitsPath_cons_of_isUnit p₀ e he, ← Quiver.Path.comp_toPath_eq_cons p₀ e]
      exact unitEquiv_trans star hU ih
        (unitEquiv_comp_unit_right star hU p₀
          (by rw [isUnitPath_iff, quiverPathAll_toPath]; exact he))
    · rw [stripUnitsPath_cons_of_not_isUnit p₀ e he, embedNonUnitPath_cons,
        ← Quiver.Path.comp_toPath_eq_cons, ← Quiver.Path.comp_toPath_eq_cons]
      exact unitEquiv_comp_right star hU e.toPath ih

private lemma pathStar_strip_left
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) :
    pathStar star p q = pathStar star (embedNonUnitPath (stripUnitsPath ε p)) q := by
  induction p with
  | nil => rfl
  | cons p₀ e ih =>
    by_cases he : IsUnitEdge ε e
    · obtain rfl := he.eq_endpoints
      rw [stripUnitsPath_cons_of_isUnit p₀ e he, ← Quiver.Path.comp_toPath_eq_cons p₀ e,
        pathStar_comp_left, ih]
      cases pathStar star (embedNonUnitPath (stripUnitsPath ε p₀)) q with
      | none => rfl
      | some pq =>
        dsimp only [Option.bind_some]
        exact pathStar_unitPath_left star hU
          (by rw [isUnitPath_iff, quiverPathAll_toPath]; exact he) pq.2
    · rw [stripUnitsPath_cons_of_not_isUnit p₀ e he, embedNonUnitPath_cons,
        ← Quiver.Path.comp_toPath_eq_cons p₀ e, ← Quiver.Path.comp_toPath_eq_cons,
        pathStar_comp_left, pathStar_comp_left, ih]

private noncomputable def stripPathStar
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) :
    Option (Σ d : NonUnitQuiver V ε, Quiver.Path (NonUnitQuiver.of b) d) :=
  (pathStar star p q).map fun r ↦ ⟨NonUnitQuiver.of r.1, stripUnitsPath ε r.2⟩

private lemma stripPathStar_unit_mid
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b c d : V}
    (p : Quiver.Path a b) (q₁ : Quiver.Path a c) (q₂ : Quiver.Path c d) :
    stripPathStar star ε p (q₁.comp ((ε c).toPath.comp q₂)) =
      stripPathStar star ε p (q₁.comp q₂) := by
  dsimp [stripPathStar]
  rw [pathStar_comp_right, pathStar_comp_right]
  cases pathGrid star p q₁ with
  | none => rfl
  | some g =>
    rcases g with ⟨v₁, r₁, s₁⟩
    dsimp only [Option.bind_some]
    rw [pathStar_comp_right]
    obtain ⟨u₁, hgrid_u, hu₁, _⟩ :=
      pathGrid_unitPath_right star hU s₁
        (by rw [isUnitPath_iff, quiverPathAll_toPath]; exact isUnitEdge_self ε c)
    rw [hgrid_u]
    dsimp only [Option.bind_some]
    cases pathStar star s₁ q₂ with
    | none => rfl
    | some r₂ =>
      dsimp only [Option.map_some]
      rw [stripUnitsPath_comp ε r₁ (u₁.comp r₂.snd), stripUnitsPath_comp ε u₁ r₂.snd,
        stripUnitsPath_eq_nil_of_isUnitPath hu₁, Quiver.Path.nil_comp, ← stripUnitsPath_comp]

private lemma stripPathStar_strip_right
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) :
    stripPathStar star ε p q =
      stripPathStar star ε p (embedNonUnitPath (stripUnitsPath ε q)) := by
  induction hn : q.length generalizing a b c p q with
  | zero => cases q with | nil => rfl | cons => simp at hn
  | succ n ih =>
    obtain ⟨c₁, e, q₀, hlen, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ q hn
    by_cases he : IsUnitEdge ε e
    · obtain rfl := he.eq_endpoints
      obtain rfl : e = ε a := (isUnitEdge_loop_iff ε e).mp he
      calc stripPathStar star ε p ((ε a).toPath.comp q₀)
          = stripPathStar star ε p (Quiver.Path.nil.comp ((ε a).toPath.comp q₀)) := by
            rw [Quiver.Path.nil_comp]
        _ = stripPathStar star ε p (Quiver.Path.nil.comp q₀) :=
            stripPathStar_unit_mid star hU p .nil q₀
        _ = stripPathStar star ε p q₀ := by rw [Quiver.Path.nil_comp]
        _ = stripPathStar star ε p (embedNonUnitPath (stripUnitsPath ε q₀)) := ih p q₀ hlen
        _ = stripPathStar star ε p
              (embedNonUnitPath (stripUnitsPath ε ((ε a).toPath.comp q₀))) := by
            rw [stripUnitsPath_comp, stripUnitsPath_toPath_of_isUnit (ε a) (isUnitEdge_self ε a),
              Quiver.Path.nil_comp]
    · rw [stripUnitsPath_comp, stripUnitsPath_toPath_of_not_isUnit e he,
        embedNonUnitPath_comp, embedNonUnitPath_toPath]
      dsimp [stripPathStar]
      rw [pathStar_comp_right, pathStar_comp_right]
      cases pathGrid star p e.toPath with
      | none => rfl
      | some g =>
        rcases g with ⟨v₁, r₁, s₁⟩
        dsimp only [Option.bind_some]
        have h_ih := ih s₁ q₀ hlen
        dsimp [stripPathStar] at h_ih
        cases hq₀ : pathStar star s₁ q₀ with
        | none => rw [hq₀] at h_ih; rw [Option.map_eq_none_iff.mp h_ih.symm]
        | some r₂ =>
          rw [hq₀] at h_ih
          obtain ⟨⟨d₂', p₂'⟩, hq₀', hr₂'⟩ := Option.map_eq_some_iff.mp h_ih.symm
          rw [hq₀']; dsimp only [Option.bind_some, Option.map_some]
          have hd : d₂' = r₂.1 := congrArg (fun x ↦ x.1.val) hr₂'
          rcases r₂ with ⟨d₂, p₂⟩; dsimp at hd; subst d₂'
          have hp₂ : stripUnitsPath ε p₂' = stripUnitsPath ε p₂ :=
            eq_of_heq (Sigma.mk.inj hr₂').2
          rw [stripUnitsPath_comp, stripUnitsPath_comp, hp₂]

/-- `varthetaStar (nonUnitStar star hUF)` agrees with `pathStar star` on embedded unit-free
paths up to unit-stripping. -/
theorem varthetaStar_nonUnitStar_eq
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {a b c : NonUnitQuiver V ε}
    (p : Quiver.Path a b) (q : Quiver.Path a c) :
    varthetaStar (nonUnitStar star hUF) p q =
      (pathStar star (embedNonUnitPath p) (embedNonUnitPath q)).map
        fun r ↦ ⟨NonUnitQuiver.of r.1, stripUnitsPath ε r.2⟩ := by
  have hθ : IsShortRightComplMap (nonUnitStar star hUF) :=
    (isShortRightComplemented_unitFreeStructRel star hUF).toIsShortRightComplMap
  refine (varthetaStar_eq_of_spec hθ
    (fun ⦃a b c : NonUnitQuiver V ε⦄ (p : Quiver.Path a b) (q : Quiver.Path a c) ↦
      stripPathStar star ε (embedNonUnitPath p) (embedNonUnitPath q))
    ?_ ?_ ?_ ?_ ?_ ?_ p q).symm
  · intro a b c x y
    dsimp [stripPathStar]
    rw [embedNonUnitPath_toPath, embedNonUnitPath_toPath, pathStar_toPath]
    by_cases hxy : Quiver.Star.mk x = Quiver.Star.mk y
    · obtain ⟨hb, hx⟩ := Sigma.mk.inj hxy; subst hb
      obtain rfl : x = y := eq_of_heq hx
      rw [nonUnitStar_self, hU.star_self x.val]; dsimp only [Option.map_some]
      rw [stripUnitsPath_toPath_of_isUnit (ε b.val) (isUnitEdge_self ε b.val)]
    · cases hs : star x.val y.val with
      | none => rw [(nonUnitStar_eq_none_iff star hUF hxy).mpr hs]; rfl
      | some r =>
        rcases r with ⟨d₀, z⟩
        have hz : ¬ IsUnitEdge ε z :=
          hUF.not_isUnitEdge_of_star_eq_some x.val y.val x.property y.property
              (star_mk_val_ne_of_ne hxy) hs
        rw [(nonUnitStar_eq_some_iff star hUF hxy
          (Quiver.Hom.toPath (⟨z, hz⟩ : b ⟶ NonUnitQuiver.of d₀))).mpr ⟨z, hz, hs, rfl⟩]
        dsimp only [Option.map_some]; rw [stripUnitsPath_toPath_of_not_isUnit z hz]
  · intro a c q
    dsimp [stripPathStar]; rw [embedNonUnitPath_nil, pathStar_nil_left]
    dsimp only [Option.map_some]; rw [stripUnitsPath_embedNonUnitPath]
  · intro a b p
    dsimp [stripPathStar]; rw [embedNonUnitPath_nil, pathStar_nil_right]; rfl
  · intro a b₁ b₂ c p q r
    dsimp [stripPathStar]; rw [embedNonUnitPath_comp, pathStar_comp_left]
    cases hp : pathStar star (embedNonUnitPath p) (embedNonUnitPath r) with
    | none => rfl
    | some pq₁ =>
      dsimp only [Option.map_some, Option.bind_some]
      exact stripPathStar_strip_right star hU (embedNonUnitPath q) pq₁.2
  · intro a b c d p q r hpq
    dsimp [stripPathStar] at hpq ⊢
    have h0 := Option.map_eq_none_iff.mp hpq; rw [pathStar_def] at h0
    rw [embedNonUnitPath_comp, pathStar_comp_right, Option.map_eq_none_iff.mp h0]; rfl
  · intro a b c d e₀ p q r u₀ v₀ hpq hqp
    dsimp [stripPathStar] at hpq hqp ⊢
    obtain ⟨⟨e₁, u₁⟩, hp1, he1⟩ := Option.map_eq_some_iff.mp hpq
    obtain ⟨⟨e₂, v₁⟩, hq1, he2⟩ := Option.map_eq_some_iff.mp hqp
    have ht : e₁ = e₂ := pathStar_target_eq star hp1 hq1; subst e₂
    obtain ⟨he1_obj, hu0⟩ := Sigma.mk.inj he1; subst e₀
    obtain rfl : stripUnitsPath ε u₁ = u₀ := eq_of_heq hu0
    obtain ⟨_, hv0⟩ := Sigma.mk.inj he2
    obtain rfl : stripUnitsPath ε v₁ = v₀ := eq_of_heq hv0
    have hp1' := hp1; rw [pathStar_def] at hp1'
    obtain ⟨⟨e₃, u₂, v₂⟩, hgrid, he3⟩ := Option.map_eq_some_iff.mp hp1'
    obtain ⟨he3_obj, hu2⟩ := Sigma.mk.inj he3
    change e₃ = e₁ at he3_obj; subst e₃
    obtain rfl : u₂ = u₁ := eq_of_heq hu2
    have hq_grid : pathStar star (embedNonUnitPath q) (embedNonUnitPath p) = some ⟨e₁, v₂⟩ := by
      rw [pathStar_def, pathGrid_symm_some star hgrid]; rfl
    obtain ⟨_, hv2⟩ := Sigma.mk.inj (Option.some.inj (hq1.symm.trans hq_grid))
    have hv_eq : v₂ = v₁ := (eq_of_heq hv2).symm; subst v₂
    rw [embedNonUnitPath_comp, pathStar_comp_right, hgrid]; dsimp only [Option.bind_some]
    have hleft : stripPathStar star ε v₁ (embedNonUnitPath r) =
        stripPathStar star ε (embedNonUnitPath (stripUnitsPath ε v₁)) (embedNonUnitPath r) := by
      dsimp [stripPathStar]; rw [← pathStar_strip_left star hU v₁ (embedNonUnitPath r)]
    dsimp [stripPathStar] at hleft
    cases hr1 : pathStar star v₁ (embedNonUnitPath r) with
    | none => rw [hr1] at hleft; rw [← hleft]; rfl
    | some r₃ =>
      rw [hr1] at hleft; rw [← hleft]; dsimp only [Option.map_some]; rw [stripUnitsPath_comp]

/-- `varthetaStar (nonUnitStar star hUF)` on unit-stripped paths equals unit-stripped
`pathStar star`. -/
theorem varthetaStar_nonUnitStar_stripUnitsPath
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) :
    varthetaStar (nonUnitStar star hUF) (stripUnitsPath ε p) (stripUnitsPath ε q) =
      (pathStar star p q).map fun r ↦ ⟨NonUnitQuiver.of r.1, stripUnitsPath ε r.2⟩ := by
  rw [varthetaStar_nonUnitStar_eq star hU]
  change stripPathStar star ε (embedNonUnitPath (stripUnitsPath ε p))
      (embedNonUnitPath (stripUnitsPath ε q)) = stripPathStar star ε p q
  rw [← stripPathStar_strip_right star hU]; dsimp [stripPathStar]
  rw [← pathStar_strip_left star hU]

private lemma varthetaStar3_nonUnitStar_imp
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {a b c d e₁ e : NonUnitQuiver V ε}
    (p : Quiver.Path a b) (q : Quiver.Path a c) (r : Quiver.Path a d) (w : Quiver.Path e₁ e)
    (h3 : varthetaStar3 (nonUnitStar star hUF) p q r = some ⟨e₁, e, w⟩) :
    varthetaStar3 (nonUnitStar star hUF) q p r = some ⟨e₁, e, w⟩ := by
  obtain ⟨e₂, u, v, hpq, hpr, huv⟩ := varthetaStar3_eq_some_iff.mp h3
  rw [varthetaStar_nonUnitStar_eq star hU] at hpq hpr huv
  obtain ⟨⟨e₁', u'⟩, hpq', he1⟩ := Option.map_eq_some_iff.mp hpq
  obtain ⟨⟨e₂', v'⟩, hpr', he2⟩ := Option.map_eq_some_iff.mp hpr
  obtain ⟨⟨e', w'⟩, huv', he3⟩ := Option.map_eq_some_iff.mp huv
  obtain ⟨rfl, hu⟩ := Sigma.mk.inj he1; obtain rfl : stripUnitsPath ε u' = u := eq_of_heq hu
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj he2; obtain rfl : stripUnitsPath ε v' = v := eq_of_heq hv
  obtain ⟨rfl, hw⟩ := Sigma.mk.inj he3
  have hw_eq : stripUnitsPath ε w' = w := eq_of_heq hw
  have huv_strip : stripPathStar star ε u' v' =
      stripPathStar star ε (embedNonUnitPath (stripUnitsPath ε u'))
        (embedNonUnitPath (stripUnitsPath ε v')) := by
    rw [← stripPathStar_strip_right star hU]; dsimp [stripPathStar]
    rw [← pathStar_strip_left star hU]
  dsimp [stripPathStar] at huv_strip; rw [huv'] at huv_strip
  obtain ⟨⟨e'', w''⟩, hlhs, he4⟩ := Option.map_eq_some_iff.mp huv_strip
  obtain ⟨h_ee, hw4⟩ := Sigma.mk.inj he4
  have he_eq : e'' = e' := congrArg NonUnitQuiver.val h_ee; subst e''
  have hw_strip : stripUnitsPath ε w'' = stripUnitsPath ε w' := eq_of_heq hw4
  obtain ⟨qr, qp, rhs, hqr, hqp, hrhs, htot⟩ := pathStar_rc_law star hpq' hpr' hlhs
  obtain ⟨h_qp1, h_rhs1, h_rhs2⟩ := Quiver.Total.ext_iff.mp htot
  have h_qp1' : e₁' = qp.fst := h_qp1
  have h_rhs1' : e' = rhs.fst := h_rhs1
  subst h_qp1'; subst h_rhs1'
  obtain rfl : w'' = rhs.snd := eq_of_heq h_rhs2
  have hw_fin : stripUnitsPath ε rhs.2 = w := hw_strip.trans hw_eq; subst hw_fin
  refine varthetaStar3_eq_some_iff.mpr
    ⟨NonUnitQuiver.of qr.1, stripUnitsPath ε qp.2, stripUnitsPath ε qr.2, ?_, ?_, ?_⟩
  · rw [varthetaStar_nonUnitStar_eq star hU, hqp]; rfl
  · rw [varthetaStar_nonUnitStar_eq star hU, hqr]; rfl
  · rw [varthetaStar_nonUnitStar_stripUnitsPath star hU, hrhs]; rfl

/-- `nonUnitStar star hUF` satisfies the sharp `ϑ`-cube condition on all path triples. -/
theorem hasSharpCube_nonUnitStar
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    HasSharpCube (nonUnitStar star hUF) := by
  rw [hasSharpCube_iff]
  intro a b c d p q r
  cases h : varthetaStar3 (nonUnitStar star hUF) p q r with
  | none =>
    cases h' : varthetaStar3 (nonUnitStar star hUF) q p r with
    | none => rfl
    | some x =>
      rcases x with ⟨e₁, e, w⟩
      exact absurd (varthetaStar3_nonUnitStar_imp star hU hUF q p r w h') (by rw [h]; simp)
  | some x =>
    rcases x with ⟨e₁, e, w⟩
    exact (varthetaStar3_nonUnitStar_imp star hU hUF p q r w h).symm

/-- `nonUnitStar star hUF` satisfies the sharp arrow-cube condition. -/
theorem hasSharpArrowCube_nonUnitStar
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    HasSharpArrowCube (nonUnitStar star hUF) :=
  fun _ _ _ _ x y z _ _ _ ↦
    (hasSharpCube_iff _).mp (hasSharpCube_nonUnitStar star hU hUF) x.toPath y.toPath z.toPath

private abbrev qMap
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b : V} (p : Quiver.Path a b) :
    (CategoryTheory.Quotient.functor (unitEquivRel star ε)).obj ((Paths.of V).obj a) ⟶
      (CategoryTheory.Quotient.functor (unitEquivRel star ε)).obj ((Paths.of V).obj b) :=
  (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
    (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)

private abbrev qMapUF
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε)
    {a b : NonUnitQuiver V ε} (p : Quiver.Path a b) :
    (CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).obj ((Paths.of _).obj a) ⟶
      (CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).obj ((Paths.of _).obj b) :=
  (CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map
    (p : (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj b)

private lemma qMap_comp
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    qMap star ε (p.comp q) = qMap star ε p ≫ qMap star ε q :=
  (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map_comp
    (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
    (q : (Paths.of V).obj b ⟶ (Paths.of V).obj c)

private noncomputable def toUnitFreePathsFunctor (ε : ∀ a : V, a ⟶ a) :
    Paths V ⥤ Paths (NonUnitQuiver V ε) :=
  Paths.lift
    { obj := fun a ↦ (Paths.of (NonUnitQuiver V ε)).obj (NonUnitQuiver.of a)
      map := fun {a b} (e : a ⟶ b) ↦
        (stripUnitsPath ε e.toPath :
          (Paths.of (NonUnitQuiver V ε)).obj (NonUnitQuiver.of a) ⟶
            (Paths.of (NonUnitQuiver V ε)).obj (NonUnitQuiver.of b)) }

private lemma toUnitFreePathsFunctor_map (ε : ∀ a : V, a ⟶ a) {a b : V} (p : Quiver.Path a b) :
    (toUnitFreePathsFunctor ε).map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
      (stripUnitsPath ε p :
        (Paths.of (NonUnitQuiver V ε)).obj (NonUnitQuiver.of a) ⟶
          (Paths.of (NonUnitQuiver V ε)).obj (NonUnitQuiver.of b)) := by
  induction p with
  | nil => rfl
  | cons p₀ e ih =>
    dsimp only [toUnitFreePathsFunctor]; rw [Paths.lift_cons]
    exact (congrArg (fun q ↦ q.comp (stripUnitsPath ε e.toPath)) ih).trans
      (stripUnitsPath_comp ε p₀ e.toPath).symm

private lemma toUnitFreePathsFunctor_quotient_map
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hUF : HasUnitFreeStarCond star ε)
    {a b : V} (p : Quiver.Path a b) :
    (toUnitFreePathsFunctor ε ⋙
        CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map
      (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
    qMapUF star hUF (stripUnitsPath ε p) := by
  change (CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map
    ((toUnitFreePathsFunctor ε).map p) = _
  rw [toUnitFreePathsFunctor_map]; rfl

private def ofUnitFreePathsFunctor (ε : ∀ a : V, a ⟶ a) :
    Paths (NonUnitQuiver V ε) ⥤ Paths V :=
  Paths.lift
    { obj := fun a ↦ (Paths.of V).obj a.val
      map := fun {a b} (e : a ⟶ b) ↦
        (embedNonUnitPath e.toPath : (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val) }

private lemma ofUnitFreePathsFunctor_map (ε : ∀ a : V, a ⟶ a) {a b : NonUnitQuiver V ε}
    (p : Quiver.Path a b) :
    (ofUnitFreePathsFunctor ε).map
        (p : (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj b) =
      (embedNonUnitPath p : (Paths.of V).obj a.val ⟶ (Paths.of V).obj b.val) := by
  induction p with
  | nil => rfl
  | cons p₀ e ih =>
    dsimp only [ofUnitFreePathsFunctor]; rw [Paths.lift_cons]
    exact (congrArg (fun q ↦ q.comp (embedNonUnitPath e.toPath)) ih).trans
      (embedNonUnitPath_comp p₀ e.toPath).symm

private lemma ofUnitFreePathsFunctor_quotient_map
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} {a b : NonUnitQuiver V ε} (p : Quiver.Path a b) :
    (ofUnitFreePathsFunctor ε ⋙
        CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
      (p : (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj b) =
    qMap star ε (embedNonUnitPath p) := by
  change (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
    ((ofUnitFreePathsFunctor ε).map p) = _
  rw [ofUnitFreePathsFunctor_map]; rfl

private noncomputable def toUnitFreePresFunctor
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    StructureCategory star ε ⥤ CategoryTheory.Quotient (unitFreeStructRel star hUF) :=
  CategoryTheory.Quotient.lift (unitEquivRel star ε)
    (toUnitFreePathsFunctor ε ⋙ CategoryTheory.Quotient.functor (unitFreeStructRel star hUF))
    (fun (a b : V) (p q : Quiver.Path a b) hrel ↦ by
      cases hrel with
      | of_unitEquiv heq =>
        obtain ⟨u, v, hgrid, hu, hv⟩ := (unitEquiv_def star ε p q).mp heq
        have hp_star : pathStar star p q = some ⟨b, u⟩ := by rw [pathStar_def, hgrid]; rfl
        have hq_star : pathStar star q p = some ⟨b, v⟩ := by
          rw [pathStar_def, pathGrid_symm_some star hgrid]; rfl
        rw [toUnitFreePathsFunctor_quotient_map, toUnitFreePathsFunctor_quotient_map]
        refine (quotient_map_eq_iff_varthetaStar
          (isShortRightComplemented_unitFreeStructRel star hUF)
          (hasSharpArrowCube_nonUnitStar star hU hUF)
          (stripUnitsPath ε p) (stripUnitsPath ε q)).mpr ⟨?_, ?_⟩
        · rw [varthetaStar_nonUnitStar_stripUnitsPath star hU, hp_star]
          dsimp only [Option.map_some]; rw [stripUnitsPath_eq_nil_of_isUnitPath hu]
        · rw [varthetaStar_nonUnitStar_stripUnitsPath star hU, hq_star]
          dsimp only [Option.map_some]; rw [stripUnitsPath_eq_nil_of_isUnitPath hv])

private def unitFreePresToStructureFunctor
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    CategoryTheory.Quotient (unitFreeStructRel star hUF) ⥤ StructureCategory star ε :=
  CategoryTheory.Quotient.lift (unitFreeStructRel star hUF)
    (ofUnitFreePathsFunctor ε ⋙ CategoryTheory.Quotient.functor (unitEquivRel star ε))
    (fun (a d : NonUnitQuiver V ε) _ _ hrel ↦ by
      cases hrel with
      | swap x y xy yx hne hxy hyx =>
        rw [ofUnitFreePathsFunctor_quotient_map, ofUnitFreePathsFunctor_quotient_map,
          embedNonUnitPath_comp, embedNonUnitPath_comp,
          embedNonUnitPath_toPath, embedNonUnitPath_toPath,
          embedNonUnitPath_toPath, embedNonUnitPath_toPath]
        obtain ⟨z, hz, hxy₀, hxy_eq⟩ := (nonUnitStar_eq_some_iff star hUF hne xy.toPath).mp hxy
        obtain ⟨w, hw, hyx₀, hyx_eq⟩ :=
          (nonUnitStar_eq_some_iff star hUF (Ne.symm hne) yx.toPath).mp hyx
        have hxz : xy = ⟨z, hz⟩ := eq_of_heq (Quiver.Path.cons.inj hxy_eq).2.2
        have hyw : yx = ⟨w, hw⟩ := eq_of_heq (Quiver.Path.cons.inj hyx_eq).2.2
        obtain rfl : z = xy.val := (congrArg Subtype.val hxz).symm
        obtain rfl : w = yx.val := (congrArg Subtype.val hyw).symm
        exact CategoryTheory.Quotient.sound (unitEquivRel star ε)
          (.of_unitEquiv (structPresWithUnitsRel_sound_unitEquiv star hU
            (StructPresWithUnitsRel.swap x.val y.val xy.val yx.val x.property y.property
              (star_mk_val_ne_of_ne hne) hxy₀ hyx₀))))

private lemma unitFreePres_left_inv
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {X Y : StructureCategory star ε} (f : X ⟶ Y) :
    (unitFreePresToStructureFunctor star hU hUF).map
      ((toUnitFreePresFunctor star hU hUF).map f) = f := by
  obtain ⟨p_raw, rfl⟩ := (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map_surjective f
  let p₀ : Quiver.Path X.vert Y.vert := p_raw
  have h1 : (toUnitFreePresFunctor star hU hUF).map
      ((CategoryTheory.Quotient.functor (unitEquivRel star ε)).map p_raw) =
      qMapUF star hUF (stripUnitsPath ε p₀) :=
    toUnitFreePathsFunctor_quotient_map star hUF p₀
  have h2 : (unitFreePresToStructureFunctor star hU hUF).map
      (qMapUF star hUF (stripUnitsPath ε p₀)) =
      qMap star ε (embedNonUnitPath (stripUnitsPath ε p₀)) :=
    ofUnitFreePathsFunctor_quotient_map star (stripUnitsPath ε p₀)
  exact (congrArg (unitFreePresToStructureFunctor star hU hUF).map h1).trans
    (h2.trans ((unitEquiv_iff_quotient_eq star hU _ _).mpr (unitEquiv_embed_strip star hU p₀)))

private lemma unitFreePres_right_inv
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε)
    {X Y : CategoryTheory.Quotient (unitFreeStructRel star hUF)} (f : X ⟶ Y) :
    (toUnitFreePresFunctor star hU hUF).map
      ((unitFreePresToStructureFunctor star hU hUF).map f) = f := by
  let a : NonUnitQuiver V ε := X.as
  let b : NonUnitQuiver V ε := Y.as
  obtain ⟨p_raw, rfl⟩ :=
    (CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map_surjective f
  let p₀ : Quiver.Path a b := p_raw
  have h1 : (unitFreePresToStructureFunctor star hU hUF).map
      ((CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map p_raw) =
      qMap star ε (embedNonUnitPath p₀) :=
    ofUnitFreePathsFunctor_quotient_map star p₀
  have h2 : (toUnitFreePresFunctor star hU hUF).map (qMap star ε (embedNonUnitPath p₀)) =
      qMapUF star hUF (stripUnitsPath ε (embedNonUnitPath p₀)) :=
    toUnitFreePathsFunctor_quotient_map star hUF (embedNonUnitPath p₀)
  exact (congrArg (toUnitFreePresFunctor star hU hUF).map h1).trans
    (h2.trans (congrArg (qMapUF star hUF) (stripUnitsPath_embedNonUnitPath p₀)))

private def natIso_of_rfl_left {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ C) (hobj : ∀ X : C, (F ⋙ G).obj X = X)
    (hmap : ∀ {X Y : C} (f : X ⟶ Y),
      G.map (F.map f) = eqToHom (hobj X) ≫ f ≫ eqToHom (hobj Y).symm) :
    𝟭 C ≅ F ⋙ G :=
  NatIso.ofComponents (fun X ↦ eqToIso (hobj X).symm) fun {X Y} f ↦ by
    simp only [Functor.id_map, Functor.comp_map, eqToIso.hom]
    rw [hmap f, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private def natIso_of_rfl_right {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (G : D ⥤ C) (hobj : ∀ X : D, (G ⋙ F).obj X = X)
    (hmap : ∀ {X Y : D} (f : X ⟶ Y),
      F.map (G.map f) = eqToHom (hobj X) ≫ f ≫ eqToHom (hobj Y).symm) :
    G ⋙ F ≅ 𝟭 D :=
  NatIso.ofComponents (fun X ↦ eqToIso (hobj X)) fun {X Y} f ↦ by
    simp only [Functor.id_map, Functor.comp_map, eqToIso.hom]
    rw [hmap f, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Unit-free presentation of `StructureCategory star ε`: when `star` satisfies
`HasUnitFreeStarCond star ε`, `StructureCategory star ε` is canonically equivalent to
`CategoryTheory.Quotient (unitFreeStructRel star hUF)`. -/
noncomputable def structureCategoryEquivUnitFreePres
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    StructureCategory star ε ≌ CategoryTheory.Quotient (unitFreeStructRel star hUF) :=
  let F := toUnitFreePresFunctor star hU hUF
  let G := unitFreePresToStructureFunctor star hU hUF
  CategoryTheory.Equivalence.mk F G
    (natIso_of_rfl_left F G (fun _ ↦ rfl) fun {X Y} f ↦ by
      change G.map (F.map f) = eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y)
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact unitFreePres_left_inv star hU hUF f)
    (natIso_of_rfl_right F G (fun _ ↦ rfl) fun {X Y} f ↦ by
      change F.map (G.map f) = eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y)
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact unitFreePres_right_inv star hU hUF f)

end UnitFreePresentation

/-! ### Section 2: Garside Properties of the Structure Category -/

section GarsideProperties

variable {V : Type u} [Quiver.{v} V]

private lemma isIso_iff_toUnitFreePres
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {X Y : StructureCategory star ε} (f : X ⟶ Y) :
    IsIso f ↔ IsIso ((toUnitFreePresFunctor star hU hUF).map f) := by
  refine ⟨fun _ ↦ Functor.map_isIso (toUnitFreePresFunctor star hU hUF) f, fun _ ↦ ?_⟩
  have hinv := Functor.map_isIso (unitFreePresToStructureFunctor star hU hUF)
    ((toUnitFreePresFunctor star hU hUF).map f)
  rwa [unitFreePres_left_inv] at hinv

private lemma leftDiv_congr {C : Type*} [Category* C] {X Y Z : C} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : X ⟶ Z}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (h : LeftDiv f₁ g₁) : LeftDiv f₂ g₂ :=
  hf ▸ hg ▸ h

private lemma leftDiv_iff_toUnitFreePres
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {X Y Z : StructureCategory star ε}
    (f : X ⟶ Y) (g : X ⟶ Z) :
    LeftDiv f g ↔
      LeftDiv ((toUnitFreePresFunctor star hU hUF).map f)
        ((toUnitFreePresFunctor star hU hUF).map g) := by
  let F := toUnitFreePresFunctor star hU hUF
  let G := unitFreePresToStructureFunctor star hU hUF
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨F.map h, (F.map_comp f h).symm⟩
  · rintro ⟨h', hh'⟩
    refine ⟨G.map h', ?_⟩
    have h1 := congrArg G.map hh'
    rw [G.map_comp, unitFreePres_left_inv, unitFreePres_left_inv] at h1
    exact h1

private lemma isRightLcm_of_toUnitFreePres
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {X Y Z W : StructureCategory star ε}
    {f : X ⟶ Y} {g : X ⟶ Z} {m : X ⟶ W}
    (hm : IsRightLcm ((toUnitFreePresFunctor star hU hUF).map f)
      ((toUnitFreePresFunctor star hU hUF).map g)
      ((toUnitFreePresFunctor star hU hUF).map m)) :
    IsRightLcm f g m := by
  rw [isRightLcm_iff] at hm ⊢
  refine ⟨⟨(leftDiv_iff_toUnitFreePres star hU hUF f m).mpr hm.1.1,
    (leftDiv_iff_toUnitFreePres star hU hUF g m).mpr hm.1.2⟩, fun W' m' hm' ↦ ?_⟩
  exact (leftDiv_iff_toUnitFreePres star hU hUF m m').mpr
    (hm.2 _ ⟨(leftDiv_iff_toUnitFreePres star hU hUF f m').mp hm'.1,
      (leftDiv_iff_toUnitFreePres star hU hUF g m').mp hm'.2⟩)

/-- Proposition (iii): `StructureCategory star ε` has no nontrivial isomorphisms. -/
theorem hasNoNontrivialIso_structureCategory
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    HasNoNontrivialIso (StructureCategory star ε) where
  eq_id_of_isIso := by
    have hno := hasNoNontrivialIso_quotient_of_isRightComplemented
      (isShortRightComplemented_unitFreeStructRel star hUF).1
    intro X Y f hf
    have hstar := hno.eq_id_of_isIso ((toUnitFreePresFunctor star hU hUF).map f)
      ((isIso_iff_toUnitFreePres star hU hUF f).mp hf)
    obtain rfl : Y = X :=
      congrArg (unitFreePresToStructureFunctor star hU hUF).obj (congrArg Sigma.fst hstar)
    have h1 := congrArg (unitFreePresToStructureFunctor star hU hUF).map
      (HasNoNontrivialIso.hom_eq_id_of_isIso ((toUnitFreePresFunctor star hU hUF).map f))
    rw [unitFreePres_left_inv, Functor.map_id] at h1
    change f = 𝟙 Y at h1
    rw [h1]

/-- Proposition (iv), left-cancellativity: `StructureCategory star ε` is left-cancellative. -/
theorem isLeftCancellative_structureCategory
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    IsLeftCancellative (StructureCategory star ε) where
  cancel_left := by
    have hlc := isLeftCancellative_quotient_of_isShortRightComplemented
      (isShortRightComplemented_unitFreeStructRel star hUF)
      (hasSharpArrowCube_nonUnitStar star hU hUF)
    intro X Y Z f g₁ g₂ h
    have h' := congrArg (toUnitFreePresFunctor star hU hUF).map h
    rw [Functor.map_comp, Functor.map_comp] at h'
    have hg' := congrArg (unitFreePresToStructureFunctor star hU hUF).map (hlc.cancel_left _ h')
    rwa [unitFreePres_left_inv, unitFreePres_left_inv] at hg'

/-- Proposition (iv), conditional right-LCMs: `StructureCategory star ε` has conditional
right-LCMs. -/
theorem hasCondRightLcms_structureCategory
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    HasCondRightLcms (StructureCategory star ε) where
  exists_isRightLcm := by
    have hlcm := hasCondRightLcms_quotient_of_isShortRightComplemented
      (isShortRightComplemented_unitFreeStructRel star hUF)
      (hasSharpArrowCube_nonUnitStar star hU hUF)
    intro X Y Z W f g m hm
    let F := toUnitFreePresFunctor star hU hUF
    let G := unitFreePresToStructureFunctor star hU hUF
    obtain ⟨W', m', hm'⟩ := hlcm.exists_isRightLcm (F.map f) (F.map g) (F.map m)
      ⟨(leftDiv_iff_toUnitFreePres star hU hUF f m).mp hm.1,
       (leftDiv_iff_toUnitFreePres star hU hUF g m).mp hm.2⟩
    let m₀ : X ⟶ G.obj W' := G.map m'
    have hm_eq : F.map m₀ = m' := unitFreePres_right_inv star hU hUF m'
    refine ⟨G.obj W', m₀, isRightLcm_of_toUnitFreePres star hU hUF ?_⟩
    rw [hm_eq]; exact hm'

/-- Proposition (iv), unique conditional right-LCMs: `StructureCategory star ε` has unique
conditional right-LCMs. -/
theorem hasUniqueCondRightLcms_structureCategory
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    HasUniqueCondRightLcms (StructureCategory star ε) :=
  let _ := isLeftCancellative_structureCategory star hU hUF
  hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mpr
    ⟨hasCondRightLcms_structureCategory star hU hUF,
      hasNoNontrivialIso_structureCategory star hU hUF⟩

/-- Proposition (iv), complement formula: whenever `pathStar star p q = some ⟨d, u⟩`, the
class of `u` is the categorical right complement of the class of `p` over the class of `q` in
`StructureCategory star ε`. -/
theorem isRightCompl_structureCategory_of_pathStar
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {a b c d : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) {u : Quiver.Path b d}
    (hp : pathStar star p q = some ⟨d, u⟩) :
    IsRightCompl
      ((CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b))
      ((CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
        (q : (Paths.of V).obj a ⟶ (Paths.of V).obj c))
      ((CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
        (u : (Paths.of V).obj b ⟶ (Paths.of V).obj d)) := by
  have hθ : varthetaStar (nonUnitStar star hUF) (stripUnitsPath ε p) (stripUnitsPath ε q) =
      some ⟨NonUnitQuiver.of d, stripUnitsPath ε u⟩ := by
    rw [varthetaStar_nonUnitStar_stripUnitsPath star hU, hp]; rfl
  have hF {u' v' : V} (r : Quiver.Path u' v') :
      (toUnitFreePresFunctor star hU hUF).map (qMap star ε r) =
        qMapUF star hUF (stripUnitsPath ε r) :=
    toUnitFreePathsFunctor_quotient_map star hUF r
  rw [isRightCompl_iff]
  change IsRightLcm (qMap star ε p) (qMap star ε q) (qMap star ε p ≫ qMap star ε u)
  rw [← qMap_comp]
  refine isRightLcm_of_toUnitFreePres star hU hUF ?_
  rw [hF, hF, hF, stripUnitsPath_comp]
  exact (isRightCompl_iff _ _ _).mp (isRightCompl_quotient_of_varthetaStar
    (isShortRightComplemented_unitFreeStructRel star hUF)
    (hasSharpArrowCube_nonUnitStar star hU hUF)
    (stripUnitsPath ε p) (stripUnitsPath ε q) hθ)

/-- For any arrows `x : a ⟶ b`, `y : a ⟶ c`, `z : b ⟶ d` with `star x y = some ⟨d, z⟩`,
`iota.map z` is the categorical right complement of `iota.map x` over `iota.map y`. -/
theorem isRightCompl_iota_map_of_star
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {a b c d : V}
    (x : a ⟶ b) (y : a ⟶ c) {z : b ⟶ d} (hxy : star x y = some ⟨d, z⟩) :
    IsRightCompl ((StructureCategory.iota star ε).map x)
      ((StructureCategory.iota star ε).map y) ((StructureCategory.iota star ε).map z) :=
  isRightCompl_structureCategory_of_pathStar star hU hUF x.toPath y.toPath
    (by rw [pathStar_toPath, hxy]; rfl)

/-- Proposition (v), Noetherianity: `StructureCategory star ε` is Noetherian. -/
theorem isNoetherian_structureCategory
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    IsNoetherian (StructureCategory star ε) := by
  have hN :=
    isNoetherian_quotient_of_isHomogeneousRel (isHomogeneousRel_unitFreeStructRel star hUF)
  let F := toUnitFreePresFunctor star hU hUF
  refine ⟨Subrelation.wf
    (r := InvImage TotalProperFactor
      (fun x : Quiver.Total (StructureCategory star ε) ↦
        (⟨F.obj x.left, F.obj x.right, F.map x.hom⟩ :
          Quiver.Total (CategoryTheory.Quotient (unitFreeStructRel star hUF)))))
    (fun {x y} hxy ↦ ?_) (InvImage.wf _ hN.wf_factor)⟩
  obtain ⟨u, v, huv, hni⟩ := (properFactor_iff x.hom y.hom).mp hxy
  refine (properFactor_iff (F.map x.hom) (F.map y.hom)).mpr ⟨F.map u, F.map v, ?_, ?_⟩
  · rw [← F.map_comp, ← F.map_comp, huv]
  · exact hni.imp (fun hu hFu ↦ hu ((isIso_iff_toUnitFreePres star hU hUF u).mpr hFu))
      (fun hv hFv ↦ hv ((isIso_iff_toUnitFreePres star hU hUF v).mpr hFv))

private lemma path_length_eq_one_elim {W : Type u} [Quiver.{v} W] {a b : W}
    (q : Quiver.Path a b) (hlen : q.length = 1) : ∃ e : a ⟶ b, q = e.toPath := by
  cases q with
  | nil => simp at hlen
  | cons q₁ e =>
    cases q₁ with
    | nil => exact ⟨e, rfl⟩
    | cons _ _ => simp at hlen

/-- Proposition (v), atom characterization: a morphism `f : X ⟶ Y` in `StructureCategory star ε`
is an atom if and only if `f = iota.map x` for a non-unit arrow `x : X.vert ⟶ Y.vert`. -/
theorem StructureCategory.isAtom_iff
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {X Y : StructureCategory star ε} (f : X ⟶ Y) :
    IsAtom f ↔ ∃ (x : X.vert ⟶ Y.vert), ¬ IsUnitEdge ε x ∧
      (StructureCategory.iota star ε).map x = f := by
  let hR := isHomogeneousRel_unitFreeStructRel star hUF
  let F := toUnitFreePresFunctor star hU hUF
  let G := unitFreePresToStructureFunctor star hU hUF
  have hatom_eq : IsAtom f ↔ IsAtom (F.map f) := by
    refine ⟨fun hf ↦ ?_, fun hFf ↦ ?_⟩
    · rw [Garside.isAtom_iff] at hf ⊢
      refine ⟨fun hFu ↦ hf.1 ((isIso_iff_toUnitFreePres star hU hUF f).mpr hFu),
        fun Z' u' v' huv' ↦ ?_⟩
      have h3 := congrArg G.map huv'; rw [G.map_comp, unitFreePres_left_inv] at h3
      exact (hf.2 (G.map u') (G.map v') h3).imp
        (fun hu ↦ by have h4 := (isIso_iff_toUnitFreePres star hU hUF (G.map u')).mp hu
                     rwa [unitFreePres_right_inv] at h4)
        (fun hv ↦ by have h4 := (isIso_iff_toUnitFreePres star hU hUF (G.map v')).mp hv
                     rwa [unitFreePres_right_inv] at h4)
    · rw [Garside.isAtom_iff] at hFf ⊢
      refine ⟨fun hf ↦ hFf.1 ((isIso_iff_toUnitFreePres star hU hUF f).mp hf), fun Z u v huv ↦ ?_⟩
      exact (hFf.2 (F.map u) (F.map v) (by rw [← F.map_comp, huv])).imp
        (fun hu ↦ (isIso_iff_toUnitFreePres star hU hUF u).mpr hu)
        (fun hv ↦ (isIso_iff_toUnitFreePres star hU hUF v).mpr hv)
  rw [hatom_eq, isAtom_quotient_iff_length_eq_one hR]
  constructor
  · intro hlen
    let a : NonUnitQuiver V ε := NonUnitQuiver.of X.vert
    let b : NonUnitQuiver V ε := NonUnitQuiver.of Y.vert
    obtain ⟨q_raw, hq⟩ :=
      (CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map_surjective (F.map f)
    let q : Quiver.Path a b := q_raw
    have hlen'' : quotientLength hR
        ((CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map
          (q : (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj b)) =
        1 :=
      (congrArg (quotientLength hR) hq).trans hlen
    rw [quotientLength_mk] at hlen''
    obtain ⟨e, hqe⟩ := path_length_eq_one_elim q hlen''
    have hq' : qMapUF star hUF e.toPath = F.map f :=
      (congrArg (qMapUF star hUF) hqe.symm).trans hq
    have hf_eq : f = G.map (F.map f) := (unitFreePres_left_inv star hU hUF f).symm
    have he_map : G.map (qMapUF star hUF e.toPath) = (StructureCategory.iota star ε).map e.val :=
      (ofUnitFreePathsFunctor_quotient_map star e.toPath).trans
        (by rw [embedNonUnitPath_toPath]; rfl)
    exact ⟨e.val, e.property, (hf_eq.trans ((congrArg G.map hq'.symm).trans he_map)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    let a : NonUnitQuiver V ε := NonUnitQuiver.of X.vert
    let b : NonUnitQuiver V ε := NonUnitQuiver.of Y.vert
    let e : Quiver.Path a b := Quiver.Hom.toPath (⟨x, hx⟩ : a ⟶ b)
    have hfx : F.map ((StructureCategory.iota star ε).map x) =
        (CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map
          (e : (Paths.of (NonUnitQuiver V ε)).obj a ⟶ (Paths.of (NonUnitQuiver V ε)).obj b) :=
      (toUnitFreePathsFunctor_quotient_map star hUF x.toPath).trans
        (congrArg (qMapUF star hUF) (stripUnitsPath_toPath_of_not_isUnit x hx))
    exact (congrArg (quotientLength hR) hfx).trans (quotientLength_mk hR e)

/-- Morphism property of non-unit generator images `iota.map x` (`¬ IsUnitEdge ε x`) in
`StructureCategory star ε`. -/
def NonUnitMorphism (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) : MorphismProperty (StructureCategory star ε) :=
  fun X Y f ↦ ∃ (x : X.vert ⟶ Y.vert), ¬ IsUnitEdge ε x ∧ (StructureCategory.iota star ε).map x = f

theorem nonUnitMorphism_def (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {X Y : StructureCategory star ε} (f : X ⟶ Y) :
    NonUnitMorphism star ε f ↔
      ∃ (x : X.vert ⟶ Y.vert), ¬ IsUnitEdge ε x ∧ (StructureCategory.iota star ε).map x = f :=
  Iff.rfl

theorem nonUnitMorphism_iff (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {X Y : StructureCategory star ε} (f : X ⟶ Y) :
    NonUnitMorphism star ε f ↔
      ∃ (x : X.vert ⟶ Y.vert), ¬ IsUnitEdge ε x ∧ (StructureCategory.iota star ε).map x = f :=
  nonUnitMorphism_def star ε f

/-- Atoms of `StructureCategory star ε` are precisely the morphisms in `NonUnitMorphism star ε`.
-/
theorem StructureCategory.isAtom_iff_nonUnitMorphism
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {X Y : StructureCategory star ε} (f : X ⟶ Y) :
    IsAtom f ↔ NonUnitMorphism star ε f :=
  StructureCategory.isAtom_iff star hU hUF f

private def iotaNonUnitPath
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a : NonUnitQuiver V ε} :
    ∀ {b : NonUnitQuiver V ε}, Quiver.Path a b →
      Quiver.Path ((StructureCategory.iota star ε).obj a.val)
        ((StructureCategory.iota star ε).obj b.val)
  | _, .nil => .nil
  | _, .cons p e => (iotaNonUnitPath star ε p).cons ((StructureCategory.iota star ε).map e.val)

private lemma pathAll_iotaNonUnitPath
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b : NonUnitQuiver V ε} (p : Quiver.Path a b) :
    PathAll (NonUnitMorphism star ε) (iotaNonUnitPath star ε p) := by
  induction p with
  | nil => simp [iotaNonUnitPath, pathAll_nil]
  | cons p₀ e ih => simp only [iotaNonUnitPath, pathAll_cons]; exact ⟨ih, ⟨e.val, e.property, rfl⟩⟩

private lemma composePath_iotaNonUnitPath
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b : NonUnitQuiver V ε} (p : Quiver.Path a b) :
    composePath (iotaNonUnitPath star ε p) = qMap star ε (embedNonUnitPath p) := by
  induction p with
  | nil => simp [iotaNonUnitPath]; rfl
  | cons p₀ e ih =>
    simp only [iotaNonUnitPath, composePath_cons]
    rw [ih, embedNonUnitPath_cons, ← Quiver.Path.comp_toPath_eq_cons]
    exact (qMap_comp star ε (embedNonUnitPath p₀) e.val.toPath).symm

/-- `NonUnitMorphism star ε` generates `StructureCategory star ε`. -/
theorem isGenerating_nonUnitMorphism
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) :
    IsGenerating (NonUnitMorphism star ε) := by
  rw [isGenerating_iff]
  intro X Y f
  obtain ⟨p_raw, rfl⟩ := (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map_surjective f
  let p₀ : Quiver.Path X.vert Y.vert := p_raw
  exact ⟨iotaNonUnitPath star ε (stripUnitsPath ε p₀),
    pathAll_iotaNonUnitPath star ε (stripUnitsPath ε p₀),
    (composePath_iotaNonUnitPath star ε (stripUnitsPath ε p₀)).trans
      ((unitEquiv_iff_quotient_eq star hU _ _).mpr (unitEquiv_embed_strip star hU p₀))⟩

/-- Proposition (vi), Garside family generation: `rightLcmClosure (NonUnitMorphism star ε)` is
a Garside family for `StructureCategory star ε`. -/
theorem isGarsideFamily_rightLcmClosure_nonUnitMorphism
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) :
    IsGarsideFamily (rightLcmClosure (NonUnitMorphism star ε)) := by
  let _ := isLeftCancellative_structureCategory star hU hUF
  let _ := isNoetherian_structureCategory star hU hUF
  let _ := hasUniqueCondRightLcms_structureCategory star hU hUF
  let _ := hasNoNontrivialIso_structureCategory star hU hUF
  refine isGarsideFamily_rightLcmClosure (isGenerating_nonUnitMorphism star hU) ?_
  intro X Y Z W x y h hx hy hh
  obtain ⟨f, hf, rfl⟩ := hx; obtain ⟨g, hg, rfl⟩ := hy
  by_cases hfg : Quiver.Star.mk f = Quiver.Star.mk g
  · obtain ⟨hYZ, hfg'⟩ := Sigma.mk.inj hfg
    obtain rfl : Y = Z := congrArg (StructureCategory.iota star ε).obj hYZ
    obtain rfl : g = f := (eq_of_heq hfg').symm
    obtain ⟨_, hh_eq⟩ := Sigma.mk.inj (IsRightCompl.unique (h₁ := Quiver.Star.mk h)
      (h₂ := Quiver.Star.mk (𝟙 Y)) hh (isRightCompl_self _))
    subst W; obtain rfl : h = 𝟙 Y := eq_of_heq hh_eq; exact Or.inl inferInstance
  · let f' : NonUnitQuiver.of X.vert ⟶ NonUnitQuiver.of Y.vert := ⟨f, hf⟩
    let g' : NonUnitQuiver.of X.vert ⟶ NonUnitQuiver.of Z.vert := ⟨g, hg⟩
    have hne' : Quiver.Star.mk f' ≠ Quiver.Star.mk g' := fun heq ↦
      hfg (congrArg (fun p : Quiver.Star (NonUnitQuiver.of X.vert) ↦ Quiver.Star.mk p.2.val) heq)
    have hR := isShortRightComplemented_unitFreeStructRel star hUF
    have hcube := hasSharpArrowCube_nonUnitStar star hU hUF
    have hlcm := (isRightCompl_iff _ _ _).mp hh
    let F := toUnitFreePresFunctor star hU hUF
    obtain ⟨m₀_raw, hm₀_raw⟩ :=
      (CategoryTheory.Quotient.functor (unitFreeStructRel star hUF)).map_surjective
        (F.map ((StructureCategory.iota star ε).map f ≫ h))
    let m₀ : Quiver.Path (NonUnitQuiver.of X.vert) (NonUnitQuiver.of W.vert) := m₀_raw
    have hm₀ : F.map ((StructureCategory.iota star ε).map f ≫ h) = qMapUF star hUF m₀ :=
      hm₀_raw.symm
    have hfx : F.map ((StructureCategory.iota star ε).map f) = qMapUF star hUF f'.toPath :=
      (toUnitFreePathsFunctor_quotient_map star hUF f.toPath).trans
        (congrArg (qMapUF star hUF) (stripUnitsPath_toPath_of_not_isUnit f hf))
    have hgy : F.map ((StructureCategory.iota star ε).map g) = qMapUF star hUF g'.toPath :=
      (toUnitFreePathsFunctor_quotient_map star hUF g.toPath).trans
        (congrArg (qMapUF star hUF) (stripUnitsPath_toPath_of_not_isUnit g hg))
    have hdiv_f : LeftDiv (qMapUF star hUF f'.toPath) (qMapUF star hUF m₀) :=
      leftDiv_congr hfx hm₀ ((leftDiv_iff_toUnitFreePres star hU hUF
        ((StructureCategory.iota star ε).map f) ((StructureCategory.iota star ε).map f ≫ h)).mp
        hlcm.1.1)
    have hdiv_g : LeftDiv (qMapUF star hUF g'.toPath) (qMapUF star hUF m₀) :=
      leftDiv_congr hgy hm₀ ((leftDiv_iff_toUnitFreePres star hU hUF
        ((StructureCategory.iota star ε).map g) ((StructureCategory.iota star ε).map f ≫ h)).mp
        hlcm.1.2)
    have h3 : varthetaStar3 (nonUnitStar star hUF) m₀ f'.toPath g'.toPath =
        some ⟨NonUnitQuiver.of W.vert, NonUnitQuiver.of W.vert, .nil⟩ :=
      varthetaStar3_eq_some_iff.mpr ⟨NonUnitQuiver.of W.vert, .nil, .nil,
        (leftDiv_quotient_iff_varthetaStar hR hcube f'.toPath m₀).mp hdiv_f,
        (leftDiv_quotient_iff_varthetaStar hR hcube g'.toPath m₀).mp hdiv_g, rfl⟩
    rw [← (hasSharpCube_iff _).mp (hasSharpCube_nonUnitStar star hU hUF) f'.toPath m₀ g'.toPath]
      at h3
    obtain ⟨e₂, _, v, _, hfg_v, _⟩ := varthetaStar3_eq_some_iff.mp h3
    rw [varthetaStar_toPath_toPath hR.1.2.2.2.1] at hfg_v
    obtain ⟨z, hz, hstar_z, _⟩ := (nonUnitStar_eq_some_iff star hUF hne' v).mp hfg_v
    obtain ⟨hW, hh_eq⟩ := Sigma.mk.inj (IsRightCompl.unique (h₁ := Quiver.Star.mk h)
      (h₂ := Quiver.Star.mk ((StructureCategory.iota star ε).map z)) hh
      (isRightCompl_iota_map_of_star star hU hUF f g hstar_z))
    obtain rfl : W = (StructureCategory.iota star ε).obj e₂.val := hW
    exact Or.inr ⟨z, hz, (eq_of_heq hh_eq).symm⟩

/-- Proposition (vi), minimality: `rightLcmClosure (NonUnitMorphism star ε)` is contained in
every Garside family for `StructureCategory star ε` containing `NonUnitMorphism star ε` and
all identities. -/
theorem rightLcmClosure_nonUnitMorphism_le
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    (hUF : HasUnitFreeStarCond star ε) {G : MorphismProperty (StructureCategory star ε)}
    (hG : IsGarsideFamily G) (hSG : NonUnitMorphism star ε ≤ G)
    (hGid : ∀ X : StructureCategory star ε, G (𝟙 X)) :
    rightLcmClosure (NonUnitMorphism star ε) ≤ G :=
  let _ := isLeftCancellative_structureCategory star hU hUF
  let _ := hasNoNontrivialIso_structureCategory star hU hUF
  rightLcmClosure_le hG (isRightIsoClosed_of_hasNoNontrivialIso G) hSG hGid

end GarsideProperties

/-! ### Section 3: Positive Witnesses -/

section Witnesses

private lemma unitCompletion_hom_cases {V : Type u} [Quiver.{v} V]
    {a b : UnitCompletion V} (x : a ⟶ b) :
    (∃ f : a.val ⟶ b.val, x = .orig f) ∨ (∃ h : a = b, x = h ▸ UnitCompletion.unit a) := by
  change UnitCompletion.Hom a b at x
  cases x with
  | orig f => exact Or.inl ⟨f, rfl⟩
  | unit h => obtain rfl := UnitCompletion.ext h; exact Or.inr ⟨rfl, rfl⟩

/-- Every `UnitCompletion` satisfies `HasUnitFreeStarCond`. -/
theorem UnitCompletion.hasUnitFreeStarCond {V : Type u} [Quiver.{v} V]
    (star₀ : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)) :
    HasUnitFreeStarCond (UnitCompletion.star star₀) (UnitCompletion.unit (V := V)) := by
  intro a b c d x y z hx hy hxy hz
  rcases unitCompletion_hom_cases x with ⟨f, rfl⟩ | ⟨rfl, rfl⟩
  · rcases unitCompletion_hom_cases y with ⟨g, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hb, hfg'⟩ := Sigma.mk.inj (UnitCompletion.eq_of_star_orig_isUnit star₀ hxy
        ((UnitCompletion.isUnit_iff_isUnitEdge z).mpr hz))
      obtain rfl := UnitCompletion.ext hb
      obtain rfl : f = g := eq_of_heq hfg'
      rfl
    · exact absurd (isUnitEdge_self _ a) hy
  · exact absurd (isUnitEdge_self _ a) hx

/-- Positive witness: the structure category of `UnitCompletion.star codiscreteBoolXorStar` has
nontrivial endomorphism hom-sets and satisfies all Garside structure-category properties
(ii)–(vi). -/
theorem witness_structureCategory_unitCompletion_codiscreteBoolXor :
    let star := UnitCompletion.star codiscreteBoolXorStar
    let ε := UnitCompletion.unit (V := Codiscrete Bool)
    ∃ (hU : IsUnitalWeakRC star ε)
      (X : @StructureCategory (UnitCompletion (Codiscrete Bool)) _ star hU.weakRC ε),
      Nontrivial (X ⟶ X) ∧
      HasUnitFreeStarCond star ε ∧
      HasQuadraticIsoperimetric (@StructPresWithUnitsRel _ _ star ε) ∧
      HasNoNontrivialIso (@StructureCategory _ _ star hU.weakRC ε) ∧
      IsLeftCancellative (@StructureCategory _ _ star hU.weakRC ε) ∧
      HasUniqueCondRightLcms (@StructureCategory _ _ star hU.weakRC ε) ∧
      IsNoetherian (@StructureCategory _ _ star hU.weakRC ε) ∧
      IsGarsideFamily (rightLcmClosure (@NonUnitMorphism _ _ star hU.weakRC ε)) := by
  let star := UnitCompletion.star codiscreteBoolXorStar
  let ε := UnitCompletion.unit (V := Codiscrete Bool)
  have hUnital : IsUnitalWeakRC star ε := witness_codiscreteBoolXorStar.2.2.2
  let _ := hUnital.weakRC
  have hUF := UnitCompletion.hasUnitFreeStarCond codiscreteBoolXorStar
  let a : UnitCompletion (Codiscrete Bool) := UnitCompletion.of (Codiscrete.mk false)
  have hf_not_unit : ¬ IsUnitEdge ε (UnitCompletion.Hom.orig () : a ⟶ a) := by
    rw [← UnitCompletion.isUnit_iff_isUnitEdge]; simp
  exact ⟨hUnital, (StructureCategory.iota star ε).obj a,
    ⟨⟨_, _, StructureCategory.iota_map_ne_id_of_not_isUnitEdge star hUnital.unitFamily
      hf_not_unit⟩⟩,
    hUF, hasQuadraticIsoperimetric_structPresWithUnitsRel star hUnital.unitFamily,
    hasNoNontrivialIso_structureCategory star hUnital.unitFamily hUF,
    isLeftCancellative_structureCategory star hUnital.unitFamily hUF,
    hasUniqueCondRightLcms_structureCategory star hUnital.unitFamily hUF,
    isNoetherian_structureCategory star hUnital.unitFamily hUF,
    isGarsideFamily_rightLcmClosure_nonUnitMorphism star hUnital.unitFamily hUF⟩

end Witnesses

end CategoryTheory.Garside

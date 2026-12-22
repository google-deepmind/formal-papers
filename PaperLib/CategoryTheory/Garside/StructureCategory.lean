module

public import PaperLib.CategoryTheory.Garside.CyclicSystem
public import PaperLib.CategoryTheory.Garside.Complemented
public import PaperLib.CategoryTheory.Garside.Family

/-!
# Structure Categories of Unital Weak RC-Systems and Presentations with Units

Unit-grid congruence `unitEquiv` on the free path category `Paths V` of a unital weak RC-system
`(V, star, ε)`, the structure category `StructureCategory star ε` with canonical prefunctor
`StructureCategory.iota`, the presentation with units `StructPresWithUnitsRel`, the categorical
equivalence `structureCategoryEquivWithUnitsPres`, and the quadratic isoperimetric inequality
(`K = 2`) for `StructPresWithUnitsRel` (Dehornoy et al., Chapter XIV §2).

## Main declarations

* `unitEquiv`, `unitEquiv_def`, `unitEquiv_refl`, `unitEquiv_symm`, `unitEquiv_trans`,
  `unitEquiv_comp_left`, `unitEquiv_comp_right`, `unitEquivRel`, `unitEquiv_iff_quotient_eq`
* `StructureCategory`, `StructureCategory.iota`, `StructureCategory.iota_map_eq_id_iff`,
  `StructureCategory.iota_star_mk_eq_id_iff`,
  `StructureCategory.iota_map_injective_of_isUnitalWeakRC`,
  `StructureCategory.iota_star_mk_injective_of_isUnitalWeakRC`
* `StructPresWithUnitsRel`, `structPresWithUnitsRel_sound_unitEquiv`,
  `elemStepN_structPresWithUnitsRel_of_unitEquiv`, `structPresWithUnitsRel_quotient_map_eq_iff`,
  `structureCategoryEquivWithUnitsPres`, `hasQuadraticIsoperimetric_structPresWithUnitsRel`

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

public section

namespace CategoryTheory.Garside

open CategoryTheory

universe u v

/-! ### Section 1: Unit-Grid Equivalence on `Paths V` -/

section UnitEquiv

variable {V : Type u} [Quiver.{v} V]

/-- Unit-grid equivalence `p ≡ q` on co-initial and co-terminal paths in a weak RC-system:
`pathGrid star p q = some ⟨b, u, v⟩` where both `u` and `v` are unit paths. -/
def unitEquiv (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b : V} (p q : Quiver.Path a b) : Prop :=
  ∃ (u v : Quiver.Path b b),
    pathGrid star p q = some ⟨b, u, v⟩ ∧ IsUnitPath ε u ∧ IsUnitPath ε v

theorem unitEquiv_def (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b : V} (p q : Quiver.Path a b) :
    unitEquiv star ε p q ↔
      ∃ (u v : Quiver.Path b b),
        pathGrid star p q = some ⟨b, u, v⟩ ∧ IsUnitPath ε u ∧ IsUnitPath ε v := Iff.rfl

/-- Reflexivity of `unitEquiv` for any unit family `ε`. -/
theorem unitEquiv_refl (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V}
    (p : Quiver.Path a b) : unitEquiv star ε p p := by
  induction p with
  | nil => exact ⟨.nil, .nil, rfl, by simp, by simp⟩
  | @cons b' b p' e ih =>
    obtain ⟨u', v', hgrid, hu', hv'⟩ := ih
    obtain ⟨w₁, hw₁, hwu₁, _⟩ := pathGrid_unitPath_left star hU hv' e.toPath
    obtain ⟨w₂, hw₂, hwu₂, _⟩ := pathGrid_unitPath_right star hU e.toPath hu'
    have hee := pathGrid_toPath_toPath_eq star (hU.star_self e) (hU.star_self e)
    refine ⟨w₂.comp (ε b).toPath, w₁.comp (ε b).toPath, ?_, ?_, ?_⟩
    · rw [← Quiver.Path.comp_toPath_eq_cons, pathGrid_comp_left, pathGrid_comp_right,
        hgrid, Option.bind_some]
      dsimp only
      rw [hw₁, Option.map_some, Option.bind_some]
      dsimp only
      rw [pathGrid_comp_right, hw₂, Option.bind_some]
      dsimp only
      rw [hee, Option.map_some, Option.map_some]
    · rw [isUnitPath_iff, quiverPathAll_comp, quiverPathAll_toPath]
      exact ⟨hwu₂, isUnitEdge_self ε b⟩
    · rw [isUnitPath_iff, quiverPathAll_comp, quiverPathAll_toPath]
      exact ⟨hwu₁, isUnitEdge_self ε b⟩

/-- Symmetry of `unitEquiv`. -/
theorem unitEquiv_symm (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b : V} {p q : Quiver.Path a b}
    (h : unitEquiv star ε p q) : unitEquiv star ε q p :=
  let ⟨u, v, hg, hu, hv⟩ := h; ⟨v, u, pathGrid_symm_some star hg, hv, hu⟩

/-- Transitivity of `unitEquiv`, proved via the 3D cube law `pathGrid_cube`. -/
theorem unitEquiv_trans (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V}
    {p q r : Quiver.Path a b} (hpq : unitEquiv star ε p q) (hqr : unitEquiv star ε q r) :
    unitEquiv star ε p r := by
  obtain ⟨u₁, v₁, hpq', hu₁, hv₁⟩ := hpq
  obtain ⟨u₂, v₂, hqr', hu₂, hv₂⟩ := hqr
  obtain ⟨ξ₄, ξ₅, hvu, hξ₄, hξ₅⟩ := pathGrid_unitPath_unitPath star hU hv₁ hu₂
  obtain ⟨v_qr, qr, rq, qp_qr, qr_qp, rp_rq, rq_rp, hpr, hu₁qr, hv₂rq, hqp_eq, hrp_eq, _⟩ :=
    pathGrid_cube star q p r (pathGrid_symm_some star hpq') hqr' hvu
  obtain ⟨u', hu₁qr', _, _⟩ := pathGrid_unitPath_left star hU hu₁ qr
  rw [hu₁qr'] at hu₁qr
  obtain ⟨hv_eq, h1⟩ := Sigma.mk.inj (Option.some.inj hu₁qr)
  subst hv_eq
  obtain ⟨rfl, _⟩ := Prod.mk.inj (eq_of_heq h1)
  obtain ⟨v', hv₂rq', _, _⟩ := pathGrid_unitPath_left star hU hv₂ rq
  rw [hv₂rq'] at hv₂rq
  obtain ⟨_, h2⟩ := Sigma.mk.inj (Option.some.inj hv₂rq)
  obtain ⟨rfl, _⟩ := Prod.mk.inj (eq_of_heq h2)
  exact ⟨qr, rq, hpr, hqp_eq ▸ hξ₄, hrp_eq ▸ hξ₅⟩

/-- `unitEquiv` is an equivalence relation on `Quiver.Path a b`. -/
theorem equivalence_unitEquiv (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) (a b : V) :
    _root_.Equivalence (@unitEquiv V _ star _ ε a b) where
  refl p := unitEquiv_refl star hU p
  symm h := unitEquiv_symm star ε h
  trans h1 h2 := unitEquiv_trans star hU h1 h2

/-- Left congruence of `unitEquiv` under path concatenation. -/
theorem unitEquiv_comp_left (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b c : V}
    (r : Quiver.Path c a) {p₁ p₂ : Quiver.Path a b} (h : unitEquiv star ε p₁ p₂) :
    unitEquiv star ε (r.comp p₁) (r.comp p₂) := by
  obtain ⟨u, v, hp, hu, hv⟩ := h
  obtain ⟨u₀, v₀, hr, hu₀, hv₀⟩ := unitEquiv_refl star hU r
  obtain ⟨v₀', hv₀', hvu₀', _⟩ := pathGrid_unitPath_left star hU hv₀ p₂
  obtain ⟨u₀'', hu₀'', huu₀'', _⟩ := pathGrid_unitPath_right star hU p₁ hu₀
  refine ⟨u₀''.comp u, v₀'.comp v, ?_, ?_, ?_⟩
  · rw [pathGrid_comp_left, pathGrid_comp_right, hr, Option.bind_some]
    dsimp only
    rw [hv₀', Option.map_some, Option.bind_some]
    dsimp only
    rw [pathGrid_comp_right, hu₀'', Option.bind_some]
    dsimp only
    rw [hp, Option.map_some, Option.map_some]
  · rw [isUnitPath_iff, quiverPathAll_comp]; exact ⟨huu₀'', hu⟩
  · rw [isUnitPath_iff, quiverPathAll_comp]; exact ⟨hvu₀', hv⟩

/-- Right congruence of `unitEquiv` under path concatenation. -/
theorem unitEquiv_comp_right (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b c : V}
    (s : Quiver.Path b c) {p₁ p₂ : Quiver.Path a b} (h : unitEquiv star ε p₁ p₂) :
    unitEquiv star ε (p₁.comp s) (p₂.comp s) := by
  obtain ⟨u, v, hp, hu, hv⟩ := h
  obtain ⟨uₛ, vₛ, hs, huₛ, hvₛ⟩ := unitEquiv_refl star hU s
  obtain ⟨v', hv', hvu', _⟩ := pathGrid_unitPath_left star hU hv s
  obtain ⟨u', hu', huu', _⟩ := pathGrid_unitPath_right star hU s hu
  refine ⟨u'.comp uₛ, v'.comp vₛ, ?_, ?_, ?_⟩
  · rw [pathGrid_comp_left, pathGrid_comp_right, hp, Option.bind_some]
    dsimp only
    rw [hv', Option.map_some, Option.bind_some]
    dsimp only
    rw [pathGrid_comp_right, hu', Option.bind_some]
    dsimp only
    rw [hs, Option.map_some, Option.map_some]
  · rw [isUnitPath_iff, quiverPathAll_comp]; exact ⟨huu', huₛ⟩
  · rw [isUnitPath_iff, quiverPathAll_comp]; exact ⟨hvu', hvₛ⟩

/-- Every unit path is `unitEquiv` to the empty path. -/
theorem unitEquiv_of_isUnitPath (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a : V} {u : Quiver.Path a a} (hu : IsUnitPath ε u) :
    unitEquiv star ε u .nil :=
  ⟨.nil, u, pathGrid_nil_right star u, by simp, hu⟩

/-- Appending a unit path on the right preserves `unitEquiv` class. -/
theorem unitEquiv_comp_unit_right
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V}
    (p : Quiver.Path a b) {u : Quiver.Path b b} (hu : IsUnitPath ε u) :
    unitEquiv star ε p (p.comp u) := by
  simpa using unitEquiv_comp_left star hU p
    (unitEquiv_symm star ε (unitEquiv_of_isUnitPath star ε hu))

/-- Prepending a unit path on the left preserves `unitEquiv` class. -/
theorem unitEquiv_comp_unit_left
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V}
    {u : Quiver.Path a a} (hu : IsUnitPath ε u) (p : Quiver.Path a b) :
    unitEquiv star ε p (u.comp p) := by
  simpa using unitEquiv_comp_right star hU p
    (unitEquiv_symm star ε (unitEquiv_of_isUnitPath star ε hu))

/-- `unitEquiv` packaged as a `HomRel` on the free path category `Paths V`. -/
inductive unitEquivRel (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) : HomRel (Paths V) where
  | of_unitEquiv {a b : V} {p q : Quiver.Path a b} (h : unitEquiv star ε p q) :
      unitEquivRel star ε
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
        (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b)

theorem unitEquivRel_iff
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b : V} (p q : Quiver.Path a b) :
    unitEquivRel star ε
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
        (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b) ↔
      unitEquiv star ε p q :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ .of_unitEquiv h⟩

/-- Equality of morphisms in `CategoryTheory.Quotient (unitEquivRel star ε)` is characterized by
`unitEquiv star ε`. -/
theorem unitEquiv_iff_quotient_eq
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V}
    (p q : Quiver.Path a b) :
    (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
      (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
        (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b) ↔
      unitEquiv star ε p q := by
  constructor
  · intro heq
    have heqv := (CategoryTheory.Quotient.functor_homRel_eq_compClosure_eqvGen
      (unitEquivRel star ε)
      (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
      (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b)).mp heq
    clear heq
    induction heqv with
    | refl _ => exact unitEquiv_refl star hU _
    | symm _ _ _ ih => exact unitEquiv_symm star ε ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact unitEquiv_trans star hU ih₁ ih₂
    | rel _ _ hcc =>
      rcases hcc with ⟨_, _, u, α, β, v, hr⟩
      cases hr with
      | of_unitEquiv h =>
        change unitEquiv star ε (Quiver.Path.comp u (Quiver.Path.comp α v))
          (Quiver.Path.comp u (Quiver.Path.comp β v))
        exact unitEquiv_comp_left star hU _ (unitEquiv_comp_right star hU _ h)
  · intro h
    exact CategoryTheory.Quotient.sound (unitEquivRel star ε) (.of_unitEquiv h)

end UnitEquiv

/-! ### Section 2: `StructureCategory` and Canonical Prefunctor `iota` -/

section StructureCategoryDef

variable {V : Type u} [Quiver.{v} V]

/-- The structure category `C(Q) = Path(Q) / ≡` of a unital weak RC-system `(V, star, ε)`. -/
abbrev StructureCategory
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) :=
  CategoryTheory.Quotient (unitEquivRel star ε)

namespace StructureCategory

/-- Underlying vertex in `V` of an object in `StructureCategory star ε`. -/
@[expose] def vert {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (X : StructureCategory star ε) : V :=
  X.as

theorem vert_def {star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b)}
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (X : StructureCategory star ε) :
    X.vert = X.as := rfl

/-- Canonical prefunctor `ι : V ⥤q StructureCategory star ε` sending each arrow of `V` to its
equivalence class in `StructureCategory star ε`. -/
@[expose] def iota (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) : V ⥤q StructureCategory star ε :=
  Paths.of V ⋙q (CategoryTheory.Quotient.functor (unitEquivRel star ε)).toPrefunctor

theorem iota_obj_def (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) (a : V) :
    (iota star ε).obj a =
      (CategoryTheory.Quotient.functor (unitEquivRel star ε)).obj ((Paths.of V).obj a) := rfl

theorem iota_map_def (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) {a b : V} (x : a ⟶ b) :
    (iota star ε).map x =
      (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map ((Paths.of V).map x) := rfl

@[simp] theorem vert_iota_obj (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) (a : V) :
    ((iota star ε).obj a).vert = a := rfl

@[simp] theorem iota_obj_vert (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) (X : StructureCategory star ε) :
    (iota star ε).obj X.vert = X := rfl

/-- `iota.obj` is injective on vertices. -/
theorem iota_obj_injective (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) :
    Function.Injective (iota star ε).obj := fun _ _ h ↦
  congrArg (fun X : StructureCategory star ε ↦ X.vert) h

/-- Every unit loop `ε a` maps to the identity morphism in `StructureCategory star ε`. -/
theorem iota_map_unit (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] (ε : ∀ a : V, a ⟶ a) (a : V) :
    (iota star ε).map (ε a) = 𝟙 ((iota star ε).obj a) :=
  CategoryTheory.Quotient.sound (unitEquivRel star ε)
    (.of_unitEquiv (unitEquiv_of_isUnitPath star ε (u := (ε a).toPath)
      (by rw [isUnitPath_iff, quiverPathAll_toPath]; exact isUnitEdge_self ε a)))

/-- A loop `x : a ⟶ a` maps to `𝟙 ((iota star ε).obj a)` in `StructureCategory star ε` if and
only if it is a unit edge (`IsUnitEdge ε x`). -/
theorem iota_map_eq_id_iff (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a : V} (x : a ⟶ a) :
    (iota star ε).map x = 𝟙 ((iota star ε).obj a) ↔ IsUnitEdge ε x := by
  have hid : (𝟙 ((iota star ε).obj a) : (iota star ε).obj a ⟶ (iota star ε).obj a) =
      (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
        ((.nil : Quiver.Path a a) : (Paths.of V).obj a ⟶ (Paths.of V).obj a) :=
    ((CategoryTheory.Quotient.functor (unitEquivRel star ε)).map_id ((Paths.of V).obj a)).symm
  rw [iota_map_def, hid]
  change (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
      (x.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj a) = _ ↔ _
  rw [unitEquiv_iff_quotient_eq star hU x.toPath .nil, unitEquiv_def]
  constructor
  · rintro ⟨u, v, hg, _, hv⟩
    rw [pathGrid_nil_right] at hg
    obtain ⟨_, h⟩ := Sigma.mk.inj (Option.some.inj hg)
    obtain ⟨_, rfl⟩ := Prod.mk.inj (eq_of_heq h)
    exact (quiverPathAll_toPath (IsUnitEdge ε) x).mp ((isUnitPath_iff ε x.toPath).mp hv)
  · intro hx
    exact ⟨.nil, x.toPath, pathGrid_nil_right star x.toPath, by simp,
      by rw [isUnitPath_iff, quiverPathAll_toPath]; exact hx⟩

/-- An arrow `x : a ⟶ b` maps to an identity in `Quiver.Star ((iota star ε).obj a)` if and only
if it is a unit edge (`IsUnitEdge ε x`). -/
theorem iota_star_mk_eq_id_iff
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V} (x : a ⟶ b) :
    Quiver.Star.mk ((iota star ε).map x) = Quiver.Star.mk (𝟙 ((iota star ε).obj a)) ↔
      IsUnitEdge ε x := by
  constructor
  · intro h
    obtain rfl : b = a := iota_obj_injective star ε (congrArg Sigma.fst h)
    exact (iota_map_eq_id_iff star hU x).mp (eq_of_heq (Sigma.mk.inj h).2)
  · intro hx
    obtain rfl : a = b := hx.eq_endpoints
    rw [(iota_map_eq_id_iff star hU x).mpr hx]

/-- Non-unit loops map to non-identity morphisms in `StructureCategory star ε`. -/
theorem iota_map_ne_id_of_not_isUnitEdge
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a : V} {x : a ⟶ a}
    (hx : ¬ IsUnitEdge ε x) :
    (iota star ε).map x ≠ 𝟙 ((iota star ε).obj a) :=
  fun h ↦ hx ((iota_map_eq_id_iff star hU x).mp h)

/-- Non-unit arrows never coincide with identities in `Quiver.Star ((iota star ε).obj a)`. -/
theorem iota_star_mk_ne_id_of_not_isUnitEdge
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V} {x : a ⟶ b}
    (hx : ¬ IsUnitEdge ε x) :
    Quiver.Star.mk ((iota star ε).map x) ≠ Quiver.Star.mk (𝟙 ((iota star ε).obj a)) :=
  fun h ↦ hx ((iota_star_mk_eq_id_iff star hU x).mp h)

/-- Injectivity of `iota.map` on hom-sets in a unital weak RC-system. -/
theorem iota_map_injective_of_isUnitalWeakRC
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitalWeakRC star ε) {a b : V} :
    Function.Injective (fun x : a ⟶ b ↦ (iota star ε).map x) := by
  intro x y h
  dsimp only at h
  rw [iota_map_def, iota_map_def] at h
  change (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map
      (x.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj b) = _ at h
  obtain ⟨u, v, hg, hu, hv⟩ := (unitEquiv_iff_quotient_eq star hU.unitFamily x.toPath y.toPath).mp h
  rw [pathGrid_toPath_left] at hg
  obtain ⟨⟨d, e', r⟩, hstep, heq⟩ := Option.map_eq_some_iff.mp hg
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h1)
  have hp := pathStar_toPath star x y
  rw [pathStar_def, pathGrid_toPath_left, hstep, Option.map_some, Option.map_some] at hp
  obtain ⟨xy_s, hxy, heq_xy⟩ := Option.map_eq_some_iff.mp hp.symm
  rcases xy_s with ⟨d₀, xy⟩
  dsimp only at heq_xy
  obtain ⟨hd₀, hxy_eq⟩ := Sigma.mk.inj heq_xy
  subst d₀
  obtain rfl : xy.toPath = r := eq_of_heq hxy_eq
  obtain ⟨yx_s, hyx, hd₁⟩ := IsWeakRC.exists_symm hxy
  rcases yx_s with ⟨d₁, yx⟩
  dsimp only at hd₁
  subst d₁
  have hstep' := pathStep_cons_some star (pathStep_nil star x) hxy hyx
  change pathStep star x y.toPath = _ at hstep'
  rw [hstep] at hstep'
  obtain ⟨_, h2⟩ := Sigma.mk.inj (Option.some.inj hstep')
  obtain ⟨he', _⟩ := Prod.mk.inj (eq_of_heq h2)
  subst e'
  have hxy_u : xy = ε d := (isUnitEdge_loop_iff ε xy).mp
    ((quiverPathAll_toPath (IsUnitEdge ε) xy).mp ((isUnitPath_iff ε xy.toPath).mp hu))
  have hyx_u : yx = ε d := (isUnitEdge_loop_iff ε yx).mp
    ((quiverPathAll_toPath (IsUnitEdge ε) yx).mp ((isUnitPath_iff ε yx.toPath).mp hv))
  subst hxy_u hyx_u
  exact hU.eq_of_star_unit x y hxy hyx

/-- Injectivity of `iota.map` into `Quiver.Star ((iota star ε).obj a)` in a unital weak
RC-system. -/
theorem iota_star_mk_injective_of_isUnitalWeakRC
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitalWeakRC star ε) {a b c : V}
    {x : a ⟶ b} {y : a ⟶ c}
    (h : Quiver.Star.mk ((iota star ε).map x) = Quiver.Star.mk ((iota star ε).map y)) :
    Quiver.Star.mk x = Quiver.Star.mk y := by
  obtain rfl : b = c := iota_obj_injective star ε (congrArg Sigma.fst h)
  rw [iota_map_injective_of_isUnitalWeakRC star hU (eq_of_heq (Sigma.mk.inj h).2)]

/-- `iota.map` is injective on co-initial, co-terminal non-unit arrows `x, y : a ⟶ b` in a unital
weak RC-system (convenience specialization of `iota_map_injective_of_isUnitalWeakRC`). -/
theorem iota_inj_of_isUnitalWeakRC
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitalWeakRC star ε) {a b : V}
    {x y : a ⟶ b} (_ : ¬ IsUnitEdge ε x) (_ : ¬ IsUnitEdge ε y)
    (h : (iota star ε).map x = (iota star ε).map y) : x = y :=
  iota_map_injective_of_isUnitalWeakRC star hU h

/-- `iota.map` induces an injection on non-unit arrows in `Quiver.Star a` for a unital weak
RC-system (convenience specialization of `iota_star_mk_injective_of_isUnitalWeakRC`). -/
theorem iota_star_inj_of_isUnitalWeakRC
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitalWeakRC star ε) {a b c : V}
    {x : a ⟶ b} {y : a ⟶ c} (_ : ¬ IsUnitEdge ε x) (_ : ¬ IsUnitEdge ε y)
    (h : Quiver.Star.mk ((iota star ε).map x) = Quiver.Star.mk ((iota star ε).map y)) :
    Quiver.Star.mk x = Quiver.Star.mk y :=
  iota_star_mk_injective_of_isUnitalWeakRC star hU h

end StructureCategory

end StructureCategoryDef

/-! ### Section 3: Presentation with Units and Quadratic Isoperimetric Inequality -/

section WithUnitsPresentation

variable {V : Type u} [Quiver.{v} V]

/-- Presentation relation with units on `Paths V` (Dehornoy et al., Ch. XIV §2): commutation
squares `x | (x ⋆ y) ~ y | (y ⋆ x)` for distinct non-unit arrows together with `ε a ~ 𝟙 a`. -/
inductive StructPresWithUnitsRel
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (ε : ∀ a : V, a ⟶ a) : HomRel (Paths V) where
  | swap {a b c d : V} (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d)
      (hx : ¬ IsUnitEdge ε x) (hy : ¬ IsUnitEdge ε y)
      (hne : Quiver.Star.mk x ≠ Quiver.Star.mk y)
      (hxy : star x y = some ⟨d, xy⟩) (hyx : star y x = some ⟨d, yx⟩) :
      StructPresWithUnitsRel star ε
        ((x.toPath.comp xy.toPath : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d)
        ((y.toPath.comp yx.toPath : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d)
  | unit (a : V) :
      StructPresWithUnitsRel star ε
        ((ε a).toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj a)
        (𝟙 ((Paths.of V).obj a))

/-- Every defining relation of `StructPresWithUnitsRel` holds under `unitEquiv`. -/
theorem structPresWithUnitsRel_sound_unitEquiv
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε)
    {a b : V} {p q : Quiver.Path a b}
    (h : StructPresWithUnitsRel star ε
      (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
      (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) :
    unitEquiv star ε p q := by
  cases h with
  | unit a =>
    exact unitEquiv_of_isUnitPath star ε
      (by rw [isUnitPath_iff, quiverPathAll_toPath]; exact isUnitEdge_self ε a)
  | @swap a b c d x y xy yx _ _ _ hxy hyx =>
    obtain ⟨u₁, v₁, hyx_r, hu₁, hv₁⟩ := unitEquiv_refl star hU yx.toPath
    obtain ⟨u₂, v₂, hxy_r, hu₂, hv₂⟩ := unitEquiv_refl star hU xy.toPath
    obtain ⟨w₁, w₂, hwu, hw₁, hw₂⟩ := pathGrid_unitPath_unitPath star hU hv₂ hu₁
    refine ⟨u₂.comp w₁, v₁.comp w₂, ?_, ?_, ?_⟩
    · rw [pathGrid_comp_left, pathGrid_comp_right, pathGrid_toPath_toPath_eq star hxy hyx,
        Option.bind_some]
      dsimp only
      rw [hyx_r, Option.map_some, Option.bind_some]
      dsimp only
      rw [pathGrid_comp_right, hxy_r, Option.bind_some]
      dsimp only
      rw [hwu, Option.map_some, Option.map_some]
    · rw [isUnitPath_iff, quiverPathAll_comp]; exact ⟨hu₂, hw₁⟩
    · rw [isUnitPath_iff, quiverPathAll_comp]; exact ⟨hv₁, hw₂⟩

private lemma elemStepN_comp_path_left
    {R : HomRel (Paths V)} {n : ℕ} {a b c : V} (u : Quiver.Path c a)
    {p q : Quiver.Path a b}
    (h : ElemStepN R n (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
      (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) :
    ElemStepN R n ((u.comp p : Quiver.Path c b) : (Paths.of V).obj c ⟶ (Paths.of V).obj b)
      ((u.comp q : Quiver.Path c b) : (Paths.of V).obj c ⟶ (Paths.of V).obj b) :=
  ElemStepN.comp_left (u : (Paths.of V).obj c ⟶ (Paths.of V).obj a) h

private lemma elemStepN_comp_path_right
    {R : HomRel (Paths V)} {n : ℕ} {a b c : V} (v : Quiver.Path b c)
    {p q : Quiver.Path a b}
    (h : ElemStepN R n (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
      (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b)) :
    ElemStepN R n ((p.comp v : Quiver.Path a c) : (Paths.of V).obj a ⟶ (Paths.of V).obj c)
      ((q.comp v : Quiver.Path a c) : (Paths.of V).obj a ⟶ (Paths.of V).obj c) :=
  ElemStepN.comp_right (v : (Paths.of V).obj b ⟶ (Paths.of V).obj c) h

private lemma elemStepN_append_unitPath
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    (ε : ∀ a : V, a ⟶ a) {a b : V} (p : Quiver.Path a b) {u : Quiver.Path b b}
    (hu : IsUnitPath ε u) :
    ElemStepN (StructPresWithUnitsRel star ε) u.length
      (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
      ((p.comp u : Quiver.Path a b) : (Paths.of V).obj a ⟶ (Paths.of V).obj b) := by
  induction hn : u.length generalizing b p u with
  | zero =>
    cases u with
    | nil =>
      rw [Quiver.Path.comp_nil]
      rfl
    | cons => simp at hn
  | succ n ih =>
    cases u with
    | nil => simp at hn
    | cons u' e =>
      rw [isUnitPath_iff, quiverPathAll_cons] at hu
      have hb := hu.2.eq_endpoints
      subst hb
      obtain rfl : e = ε _ := (isUnitEdge_loop_iff ε e).mp hu.2
      simp only [Quiver.Path.length_cons, Nat.add_right_cancel_iff] at hn
      have h1 : ElemStep (StructPresWithUnitsRel star ε)
          ((p.comp u' : Quiver.Path a _) : (Paths.of V).obj a ⟶ (Paths.of V).obj _)
          (((p.comp u').comp (ε _).toPath : Quiver.Path a _) :
            (Paths.of V).obj a ⟶ (Paths.of V).obj _) := by
        have h :=
          (ElemStep.of_rel (StructPresWithUnitsRel.unit (star := star) (ε := ε) _)).symm.comp_left
            ((p.comp u' : Quiver.Path a _) : (Paths.of V).obj a ⟶ (Paths.of V).obj _)
        have hid : (((p.comp u' : Quiver.Path a _) : (Paths.of V).obj a ⟶ (Paths.of V).obj _) ≫
              𝟙 ((Paths.of V).obj _)) =
            ((p.comp u' : Quiver.Path a _) : (Paths.of V).obj a ⟶ (Paths.of V).obj _) :=
          Category.comp_id _
        rw [hid] at h
        exact h
      rw [Quiver.Path.comp_assoc, Quiver.Path.comp_toPath_eq_cons] at h1
      exact ⟨_, ih p hu.1 hn, h1⟩

private lemma elemStepN_square
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b c d : V}
    (x : a ⟶ b) (y : a ⟶ c) (xy : b ⟶ d) (yx : c ⟶ d)
    (hxy : star x y = some ⟨d, xy⟩) (hyx : star y x = some ⟨d, yx⟩) :
    ∃ k : ℕ, k ≤ 2 ∧
      ElemStepN (StructPresWithUnitsRel star ε) k
        ((x.toPath.comp xy.toPath : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d)
        ((y.toPath.comp yx.toPath : Quiver.Path a d) :
          (Paths.of V).obj a ⟶ (Paths.of V).obj d) := by
  by_cases hx : IsUnitEdge ε x
  · obtain rfl : a = b := hx.eq_endpoints
    obtain rfl : x = ε a := (isUnitEdge_loop_iff ε x).mp hx
    have h1 := (hU.star_unit_left y).symm.trans hxy
    obtain ⟨hd, hxy'⟩ := Sigma.mk.inj (Option.some.inj h1)
    subst hd
    obtain rfl : y = xy := eq_of_heq hxy'
    have h2 := (hU.star_unit_right y).symm.trans hyx
    obtain ⟨_, hyx'⟩ := Sigma.mk.inj (Option.some.inj h2)
    obtain rfl : ε c = yx := eq_of_heq hyx'
    have hs1 : ElemStep (StructPresWithUnitsRel star ε)
        (((ε a).toPath.comp y.toPath : Quiver.Path a c) : (Paths.of V).obj a ⟶ (Paths.of V).obj c)
        ((y.toPath : Quiver.Path a c) : (Paths.of V).obj a ⟶ (Paths.of V).obj c) := by
      have h :=
        (ElemStep.of_rel (StructPresWithUnitsRel.unit (star := star) (ε := ε) a)).comp_right
          (y.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj c)
      have hid1 : 𝟙 ((Paths.of V).obj a) ≫ (y.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj c) =
          y.toPath := Category.id_comp _
      rw [hid1] at h
      exact h
    have hs2 : ElemStep (StructPresWithUnitsRel star ε)
        ((y.toPath : Quiver.Path a c) : (Paths.of V).obj a ⟶ (Paths.of V).obj c)
        ((y.toPath.comp (ε c).toPath : Quiver.Path a c) :
          (Paths.of V).obj a ⟶ (Paths.of V).obj c) := by
      have h :=
        (ElemStep.of_rel (StructPresWithUnitsRel.unit (star := star) (ε := ε) c)).symm.comp_left
          (y.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj c)
      have hid2 : (y.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj c) ≫ 𝟙 ((Paths.of V).obj c) =
          y.toPath := Category.comp_id _
      rw [hid2] at h
      exact h
    exact ⟨2, le_rfl, ⟨_, hs1.elemStepN_one, hs2⟩⟩
  · by_cases hy : IsUnitEdge ε y
    · obtain rfl : a = c := hy.eq_endpoints
      obtain rfl : y = ε a := (isUnitEdge_loop_iff ε y).mp hy
      have h1 := (hU.star_unit_right x).symm.trans hxy
      obtain ⟨hd, hxy'⟩ := Sigma.mk.inj (Option.some.inj h1)
      subst hd
      obtain rfl : ε b = xy := eq_of_heq hxy'
      have h2 := (hU.star_unit_left x).symm.trans hyx
      obtain ⟨_, hyx'⟩ := Sigma.mk.inj (Option.some.inj h2)
      obtain rfl : x = yx := eq_of_heq hyx'
      have hs1 : ElemStep (StructPresWithUnitsRel star ε)
          ((x.toPath.comp (ε b).toPath : Quiver.Path a b) :
            (Paths.of V).obj a ⟶ (Paths.of V).obj b)
          ((x.toPath : Quiver.Path a b) : (Paths.of V).obj a ⟶ (Paths.of V).obj b) := by
        have h :=
          (ElemStep.of_rel (StructPresWithUnitsRel.unit (star := star) (ε := ε) b)).comp_left
            (x.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
        have hid1 : (x.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj b) ≫ 𝟙 ((Paths.of V).obj b) =
            x.toPath := Category.comp_id _
        rw [hid1] at h
        exact h
      have hs2 : ElemStep (StructPresWithUnitsRel star ε)
          ((x.toPath : Quiver.Path a b) : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
          (((ε a).toPath.comp x.toPath : Quiver.Path a b) :
            (Paths.of V).obj a ⟶ (Paths.of V).obj b) := by
        have h :=
          (ElemStep.of_rel (StructPresWithUnitsRel.unit (star := star) (ε := ε) a)).symm.comp_right
            (x.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
        have hid2 : 𝟙 ((Paths.of V).obj a) ≫ (x.toPath : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
            x.toPath := Category.id_comp _
        rw [hid2] at h
        exact h
      exact ⟨2, le_rfl, ⟨_, hs1.elemStepN_one, hs2⟩⟩
    · by_cases hne : Quiver.Star.mk x = Quiver.Star.mk y
      · obtain rfl : b = c := congrArg Sigma.fst hne
        obtain rfl : x = y := eq_of_heq (Sigma.mk.inj hne).2
        rw [hxy] at hyx
        obtain ⟨_, hyx'⟩ := Sigma.mk.inj (Option.some.inj hyx)
        obtain rfl : xy = yx := eq_of_heq hyx'
        exact ⟨0, Nat.zero_le 2, rfl⟩
      · exact ⟨1, by omega,
          (ElemStep.of_rel (StructPresWithUnitsRel.swap x y xy yx hx hy hne hxy hyx)).elemStepN_one⟩

private lemma elemStepN_pathStep
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b c d : V}
    (e : a ⟶ b) (q : Quiver.Path a c) {e' : c ⟶ d} {r : Quiver.Path b d}
    (hstep : pathStep star e q = some ⟨d, e', r⟩) :
    ∃ k : ℕ, k ≤ 2 * q.length ∧
      ElemStepN (StructPresWithUnitsRel star ε) k
        ((e.toPath.comp r : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d)
        ((q.comp e'.toPath : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d) := by
  induction q generalizing d with
  | nil =>
    obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj hstep
    exact ⟨0, Nat.zero_le _, rfl⟩
  | cons q₀ f ih =>
    rw [← Quiver.Path.comp_toPath_eq_cons, pathStep_comp] at hstep
    obtain ⟨⟨v₀, e₀, r₀⟩, hstep₀, hmap⟩ := Option.bind_eq_some_iff.mp hstep
    obtain ⟨⟨d', e'', r₂⟩, hstep₁, heq⟩ := Option.map_eq_some_iff.mp hmap
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h1)
    have hp := pathStar_toPath star e₀ f
    rw [pathStar_def, pathGrid_toPath_left, hstep₁, Option.map_some, Option.map_some] at hp
    obtain ⟨xy_s, hxy, heq_xy⟩ := Option.map_eq_some_iff.mp hp.symm
    rcases xy_s with ⟨d₀, xy⟩
    dsimp only at heq_xy
    obtain ⟨hd₀, hxy_eq⟩ := Sigma.mk.inj heq_xy
    subst d₀
    obtain rfl : xy.toPath = r₂ := eq_of_heq hxy_eq
    obtain ⟨yx_s, hyx, hd₁⟩ := IsWeakRC.exists_symm hxy
    rcases yx_s with ⟨d₁, yx⟩
    dsimp only at hd₁
    subst d₁
    have hstep₁' := pathStep_cons_some star (pathStep_nil star e₀) hxy hyx
    change pathStep star e₀ f.toPath = _ at hstep₁'
    rw [hstep₁] at hstep₁'
    obtain ⟨_, h2⟩ := Sigma.mk.inj (Option.some.inj hstep₁')
    obtain ⟨he'', _⟩ := Prod.mk.inj (eq_of_heq h2)
    subst e''
    obtain ⟨k₁, hk₁, hs₁⟩ := ih hstep₀
    obtain ⟨k₂, hk₂, hs₂⟩ := elemStepN_square star hU e₀ f xy yx hxy hyx
    have hc₁ := elemStepN_comp_path_right xy.toPath hs₁
    have hc₂ := elemStepN_comp_path_left q₀ hs₂
    have heq₁ : (e.toPath.comp (r₀.comp xy.toPath) : Quiver.Path a d') =
        (e.toPath.comp r₀).comp xy.toPath := (Quiver.Path.comp_assoc e.toPath r₀ xy.toPath).symm
    have heq₂ : ((q₀.comp e₀.toPath).comp xy.toPath : Quiver.Path a d') =
        q₀.comp (e₀.toPath.comp xy.toPath) := Quiver.Path.comp_assoc q₀ e₀.toPath xy.toPath
    have heq₃ : (q₀.comp (f.toPath.comp yx.toPath) : Quiver.Path a d') =
        (q₀.cons f).comp yx.toPath := by
      rw [← Quiver.Path.comp_assoc q₀ f.toPath yx.toPath, Quiver.Path.comp_toPath_eq_cons q₀ f]
    rw [heq₁]
    rw [heq₂] at hc₁
    rw [heq₃] at hc₂
    exact ⟨k₁ + k₂, by rw [Quiver.Path.length_cons]; omega, hc₁.trans hc₂⟩

private lemma elemStepN_pathGrid
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b c d : V}
    (p : Quiver.Path a b) (q : Quiver.Path a c) {u : Quiver.Path b d} {v : Quiver.Path c d}
    (hgrid : pathGrid star p q = some ⟨d, u, v⟩) :
    ∃ m : ℕ, m ≤ 2 * p.length * q.length ∧
      ElemStepN (StructPresWithUnitsRel star ε) m
        ((p.comp u : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d)
        ((q.comp v : Quiver.Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d) := by
  induction p generalizing d with
  | nil =>
    cases hgrid
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Quiver.Path.nil_comp, Quiver.Path.comp_nil]
    rfl
  | cons p₀ e ih =>
    rw [← Quiver.Path.comp_toPath_eq_cons, pathGrid_comp_left] at hgrid
    obtain ⟨⟨v₀, u₀, v₀'⟩, hgrid₀, hmap⟩ := Option.bind_eq_some_iff.mp hgrid
    dsimp only at hmap
    rw [pathGrid_toPath_left, Option.map_map] at hmap
    obtain ⟨⟨d', e', r⟩, hstep, heq⟩ := Option.map_eq_some_iff.mp hmap
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h1)
    obtain ⟨m₁, hm₁, hs₁⟩ := ih hgrid₀
    obtain ⟨m₂, hm₂, hs₂⟩ := elemStepN_pathStep star hU e u₀ hstep
    have hu₀_len : u₀.length = q.length := (pathGrid_length star hgrid₀).1
    have hc₂ := elemStepN_comp_path_left p₀ hs₂
    have hc₁ := elemStepN_comp_path_right e'.toPath hs₁
    have heq₁ : ((p₀.cons e).comp r : Quiver.Path a d') =
        p₀.comp (e.toPath.comp r) := by
      rw [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]
    have heq₂ : (p₀.comp (u₀.comp e'.toPath) : Quiver.Path a d') =
        (p₀.comp u₀).comp e'.toPath := (Quiver.Path.comp_assoc p₀ u₀ e'.toPath).symm
    have heq₃ : ((q.comp v₀').comp e'.toPath : Quiver.Path a d') =
        q.comp (v₀'.cons e') := by
      rw [Quiver.Path.comp_assoc, Quiver.Path.comp_toPath_eq_cons]
    rw [heq₁]
    rw [heq₂] at hc₂
    rw [heq₃] at hc₁
    refine ⟨m₂ + m₁, ?_, hc₂.trans hc₁⟩
    rw [Quiver.Path.length_cons, Nat.mul_add 2 p₀.length 1, Nat.add_mul, Nat.mul_one]
    rw [hu₀_len] at hm₂
    omega

/-- Explicit quadratic isoperimetric bound: any `unitEquiv` pair `(p, q)` connects in at most
`p.length + q.length + 2 * p.length * q.length` elementary steps of `StructPresWithUnitsRel`. -/
theorem elemStepN_structPresWithUnitsRel_of_unitEquiv
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V}
    {p q : Quiver.Path a b} (h : unitEquiv star ε p q) :
    ∃ n : ℕ, n ≤ p.length + q.length + 2 * p.length * q.length ∧
      ElemStepN (StructPresWithUnitsRel star ε) n
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
        (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b) := by
  obtain ⟨u, v, hgrid, hu, hv⟩ := h
  obtain ⟨ulen, vlen⟩ := pathGrid_length star hgrid
  obtain ⟨m, hm, hgrid_steps⟩ := elemStepN_pathGrid star hU p q hgrid
  have hp := elemStepN_append_unitPath star ε p hu
  have hq := (elemStepN_append_unitPath star ε q hv).symm
  refine ⟨u.length + m + v.length, ?_, (hp.trans hgrid_steps).trans hq⟩
  omega

private def withUnitsToStructureFunctor
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) :
    CategoryTheory.Quotient (StructPresWithUnitsRel star ε) ⥤ StructureCategory star ε :=
  CategoryTheory.Quotient.lift (StructPresWithUnitsRel star ε)
    (CategoryTheory.Quotient.functor (unitEquivRel star ε))
    (fun (X : V) _ _ _ h ↦ by
      cases h with
      | unit =>
        exact CategoryTheory.Quotient.sound (unitEquivRel star ε)
          (.of_unitEquiv (unitEquiv_of_isUnitPath star ε (u := (ε X).toPath)
            (by rw [isUnitPath_iff, quiverPathAll_toPath]; exact isUnitEdge_self ε X)))
      | swap x y xy yx hx hy hne hxy hyx =>
        exact CategoryTheory.Quotient.sound (unitEquivRel star ε)
          (.of_unitEquiv (structPresWithUnitsRel_sound_unitEquiv star hU
            (StructPresWithUnitsRel.swap x y xy yx hx hy hne hxy hyx))))

/-- Equality of morphisms in `Quotient (StructPresWithUnitsRel star ε)` is characterized by
`unitEquiv star ε`. -/
theorem structPresWithUnitsRel_quotient_map_eq_iff
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) {a b : V}
    (p q : Quiver.Path a b) :
    (CategoryTheory.Quotient.functor (StructPresWithUnitsRel star ε)).map
        (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
      (CategoryTheory.Quotient.functor (StructPresWithUnitsRel star ε)).map
        (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b) ↔
      unitEquiv star ε p q := by
  constructor
  · intro heq
    have hmap := congrArg (withUnitsToStructureFunctor star hU).map heq
    exact (unitEquiv_iff_quotient_eq star hU p q).mp hmap
  · intro h
    obtain ⟨n, _, hn⟩ := elemStepN_structPresWithUnitsRel_of_unitEquiv star hU h
    exact (Quotient.functor_map_eq_iff_exists_elemStepN
      (StructPresWithUnitsRel star ε)
      (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b)
      (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b)).mpr ⟨n, hn⟩

/-- Presentation of the structure category with units (Dehornoy et al., Ch. XIV §2):
`StructureCategory star ε` is canonically equivalent to
`CategoryTheory.Quotient (StructPresWithUnitsRel star ε)`. -/
def structureCategoryEquivWithUnitsPres
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) :
    StructureCategory star ε ≌ CategoryTheory.Quotient (StructPresWithUnitsRel star ε) :=
  let F : StructureCategory star ε ⥤ CategoryTheory.Quotient (StructPresWithUnitsRel star ε) :=
    CategoryTheory.Quotient.lift (unitEquivRel star ε)
      (CategoryTheory.Quotient.functor (StructPresWithUnitsRel star ε))
      (fun _ _ _ _ h ↦ by
        cases h with
        | of_unitEquiv h' =>
          exact (structPresWithUnitsRel_quotient_map_eq_iff star hU _ _).mpr h')
  let G : CategoryTheory.Quotient (StructPresWithUnitsRel star ε) ⥤ StructureCategory star ε :=
    withUnitsToStructureFunctor star hU
  CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X Y} f ↦ by
      obtain ⟨p, rfl⟩ := (CategoryTheory.Quotient.functor (unitEquivRel star ε)).map_surjective f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X Y} f ↦ by
      obtain ⟨p, rfl⟩ :=
        (CategoryTheory.Quotient.functor (StructPresWithUnitsRel star ε)).map_surjective f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Quadratic isoperimetric inequality for the presentation with units (Dehornoy et al.,
Ch. XIV §2): `StructPresWithUnitsRel star ε` satisfies `HasQuadraticIsoperimetric` with
constant `K = 2`. -/
theorem hasQuadraticIsoperimetric_structPresWithUnitsRel
    (star : ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Quiver.Star b))
    [IsWeakRC star] {ε : ∀ a : V, a ⟶ a} (hU : IsUnitFamily star ε) :
    HasQuadraticIsoperimetric (StructPresWithUnitsRel star ε) := by
  rw [hasQuadraticIsoperimetric_iff_quiverPath]
  refine ⟨2, fun X Y p q hpq ↦ ?_⟩
  have heq := (structPresWithUnitsRel_quotient_map_eq_iff star hU p q).mp hpq
  obtain ⟨n, hn, hsteps⟩ := elemStepN_structPresWithUnitsRel_of_unitEquiv star hU heq
  refine ⟨n, hn.trans ?_, hsteps⟩
  have h2mul : 2 * p.length * q.length = p.length * q.length + p.length * q.length := by
    rw [Nat.mul_assoc, Nat.two_mul]
  have hcomm : q.length * p.length = p.length * q.length := Nat.mul_comm _ _
  have hsq : (p.length + q.length) ^ 2 =
      p.length * p.length + q.length * q.length + 2 * p.length * q.length := by
    rw [h2mul, sq, Nat.add_mul, Nat.mul_add, Nat.mul_add, hcomm]
    omega
  have hlin : p.length + q.length ≤ (p.length + q.length) ^ 2 := by
    rw [sq]
    cases h : p.length + q.length with
    | zero => simp
    | succ m =>
      have : 1 ≤ m + 1 := Nat.succ_pos m
      calc m + 1 = 1 * (m + 1) := (Nat.one_mul _).symm
        _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) this
  omega

end WithUnitsPresentation

end CategoryTheory.Garside

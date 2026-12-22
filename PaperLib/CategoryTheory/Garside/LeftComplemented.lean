module

public import PaperLib.CategoryTheory.Garside.Complemented
import Mathlib.Algebra.Group.End

/-!
# Left-Complemented Presentations and Opposite-Category Duality

Syntactic left-complemented category presentations `(V, R, θ)`, opposite-category duality
transporting `(V, R, θ)` to `(Vᵒᵖ, homRelOp R, rightComplOp θ)`, dual partial path extension
`varthetaStarLeft` (`ϑ_L*`), dual triple extension `varthetaStarLeft3` and the dual sharp
`ϑ`-cube condition, right-cancellativity and unique conditional left-LCMs for short
left-complemented presentations satisfying the dual sharp arrow-cube condition (Dehornoy et al.,
Chapter II §4), and positive/negative witnesses.

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

public section

namespace CategoryTheory.Garside

open CategoryTheory Opposite
open Quiver (Path Costar)

universe u v

/-! ### Section 1: Left-Complemented Presentations and Opposite-Category Duality -/

section LeftComplementedDuality
variable {V : Type u} [Quiver.{v} V]

private abbrev qMap (R : HomRel (Paths V)) {a b : V} (p : Path a b) :
    (Quotient.functor R).obj ((Paths.of V).obj a) ⟶
      (Quotient.functor R).obj ((Paths.of V).obj b) :=
  (Quotient.functor R).map (p : (Paths.of V).obj a ⟶ _)

private lemma qMap_comp (R : HomRel (Paths V)) {a b c : V} (p : Path a b) (q : Path b c) :
    qMap R (p.comp q) = qMap R p ≫ qMap R q :=
  (Quotient.functor R).map_comp (p : (Paths.of V).obj a ⟶ _) (q : (Paths.of V).obj b ⟶ _)

/-- Reverses a path in `V` to a path in `Vᵒᵖ`. -/
@[expose]
def pathOp {a : V} : ∀ {b : V}, Path a b → Path (op b) (op a)
  | _, .nil => .nil | _, .cons p e => e.op.toPath.comp (pathOp p)

/-- Reverses a path in `Vᵒᵖ` back to a path in `V`. -/
@[expose]
def pathUnop {a : Vᵒᵖ} : ∀ {b : Vᵒᵖ}, Path a b → Path (unop b) (unop a)
  | _, .nil => .nil | _, .cons p e => e.unop.toPath.comp (pathUnop p)

@[simp] theorem pathOp_nil (a : V) : pathOp (.nil : Path a a) = .nil := rfl

@[simp] theorem pathOp_toPath {a b : V} (e : a ⟶ b) : pathOp e.toPath = e.op.toPath := by
  simp [Quiver.Hom.toPath, pathOp, Path.comp_nil]

theorem pathOp_comp {a b c : V} (p : Path a b) (q : Path b c) :
    pathOp (p.comp q) = (pathOp q).comp (pathOp p) := by
  induction q with | nil => simp [pathOp] | cons _ _ ih =>
    rw [Path.comp_cons, pathOp, pathOp, ih, Path.comp_assoc]

@[simp] theorem pathOp_length {a b : V} (p : Path a b) : (pathOp p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [pathOp, Path.length_comp, ih]; omega

@[simp] theorem pathUnop_nil (a : Vᵒᵖ) : pathUnop (.nil : Path a a) = .nil := rfl

@[simp] theorem pathUnop_toPath {a b : Vᵒᵖ} (e : a ⟶ b) : pathUnop e.toPath = e.unop.toPath := by
  simp [Quiver.Hom.toPath, pathUnop, Path.comp_nil]

theorem pathUnop_comp {a b c : Vᵒᵖ} (p : Path a b) (q : Path b c) :
    pathUnop (p.comp q) = (pathUnop q).comp (pathUnop p) := by
  induction q with | nil => simp [pathUnop] | cons _ _ ih =>
    rw [Path.comp_cons, pathUnop, pathUnop, ih, Path.comp_assoc]

@[simp] theorem pathUnop_length {a b : Vᵒᵖ} (p : Path a b) : (pathUnop p).length = p.length := by
  induction p with | nil => rfl | cons _ _ ih => simp [pathUnop, Path.length_comp, ih]; omega

@[simp] theorem pathUnop_pathOp {a b : V} (p : Path a b) : pathUnop (pathOp p) = p := by
  induction p with | nil => rfl | cons _ _ ih =>
    rw [pathOp, pathUnop_comp, ih, pathUnop_toPath, Quiver.Hom.unop_op, Path.comp_toPath_eq_cons]

@[simp] theorem pathOp_pathUnop {a b : Vᵒᵖ} (p : Path a b) : pathOp (pathUnop p) = p := by
  induction p with | nil => rfl | cons _ _ ih =>
    rw [pathUnop, pathOp_comp, ih, pathOp_toPath, Quiver.Hom.op_unop, Path.comp_toPath_eq_cons]

/-- Reversed relation `homRelOp R` on `Paths Vᵒᵖ`. -/
@[expose]
def homRelOp (R : HomRel (Paths V)) : HomRel (Paths Vᵒᵖ) := fun {a b} p q ↦
  R (pathUnop (show Path (show Vᵒᵖ from a) (show Vᵒᵖ from b) from p) :
      (Paths.of V).obj (show Vᵒᵖ from b).unop ⟶ (Paths.of V).obj (show Vᵒᵖ from a).unop)
    (pathUnop (show Path (show Vᵒᵖ from a) (show Vᵒᵖ from b) from q))

@[simp, grind =] theorem homRelOp_iff (R : HomRel (Paths V)) {a b : Vᵒᵖ} (p q : Path a b) :
    homRelOp R (p : (Paths.of Vᵒᵖ).obj a ⟶ _) q ↔
      R (pathUnop p : (Paths.of V).obj b.unop ⟶ _) (pathUnop q) := Iff.rfl

private lemma homRelOp_iff_paths (R : HomRel (Paths V)) {a b : Vᵒᵖ} (p q : Path a b)
    {p' q' : Path b.unop a.unop} (hp : pathUnop p = p') (hq : pathUnop q = q') :
    homRelOp R (p : (Paths.of Vᵒᵖ).obj a ⟶ _) q ↔ R (p' : (Paths.of V).obj b.unop ⟶ _) q' := by
  subst hp hq; rfl

theorem homRelOp_pathOp_iff (R : HomRel (Paths V)) {a b : V} (p q : Path a b) :
    homRelOp R (pathOp p : (Paths.of Vᵒᵖ).obj (op b) ⟶ _) (pathOp q) ↔
      R (p : (Paths.of V).obj a ⟶ _) q :=
  homRelOp_iff_paths R (pathOp p) (pathOp q) (pathUnop_pathOp p) (pathUnop_pathOp q)

theorem hasNoEpsRel_homRelOp_iff (R : HomRel (Paths V)) :
    HasNoEpsRel (homRelOp R) ↔ HasNoEpsRel R :=
  ⟨fun h _ _ p q hr ↦ by simpa using h (pathOp p) (pathOp q) ((homRelOp_pathOp_iff R p q).mpr hr),
   fun h _ _ p q hr ↦ by simpa using h (pathUnop p) (pathUnop q) hr⟩

/-- Partial syntactic left-complement map on co-terminal arrows. -/
abbrev LeftComplFn (V : Type u) [Quiver.{v} V] : Type (max u v) :=
  ∀ ⦃a b c : V⦄, (b ⟶ a) → (c ⟶ a) → Option (Σ d : V, Path d b)

/-- Syntactic left-complemented presentation `(V, R, θ)`. -/
@[expose]
def IsLeftComplemented (R : HomRel (Paths V)) (θ : LeftComplFn V) : Prop :=
  HasNoEpsRel R ∧ (∀ ⦃a b d : V⦄ (x : b ⟶ a) (u v : Path d b),
    ¬ R (u.comp x.toPath : (Paths.of V).obj d ⟶ _) (v.comp x.toPath)) ∧
  (∀ ⦃a b : V⦄ (x : b ⟶ a), θ x x = some ⟨b, .nil⟩) ∧
  (∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
  (∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (u : Path d b) (v : Path d c),
    Costar.mk x ≠ Costar.mk y → (R (u.comp x.toPath : (Paths.of V).obj d ⟶ _) (v.comp y.toPath) ∨
      R (v.comp y.toPath : (Paths.of V).obj d ⟶ _) (u.comp x.toPath) ↔
      θ x y = some ⟨d, u⟩ ∧ θ y x = some ⟨d, v⟩))

theorem isLeftComplemented_def (R : HomRel (Paths V)) (θ : LeftComplFn V) :
    IsLeftComplemented R θ ↔ HasNoEpsRel R ∧ (∀ ⦃a b d : V⦄ (x : b ⟶ a) (u v : Path d b),
      ¬ R (u.comp x.toPath : (Paths.of V).obj d ⟶ _) (v.comp x.toPath)) ∧
      (∀ ⦃a b : V⦄ (x : b ⟶ a), θ x x = some ⟨b, .nil⟩) ∧
      (∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
      (∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (u : Path d b) (v : Path d c),
        Costar.mk x ≠ Costar.mk y →
          (R (u.comp x.toPath : (Paths.of V).obj d ⟶ _) (v.comp y.toPath) ∨
            R (v.comp y.toPath : (Paths.of V).obj d ⟶ _) (u.comp x.toPath) ↔
            θ x y = some ⟨d, u⟩ ∧ θ y x = some ⟨d, v⟩)) := Iff.rfl

theorem isLeftComplemented_iff (R : HomRel (Paths V)) (θ : LeftComplFn V) :
    IsLeftComplemented R θ ↔ HasNoEpsRel R ∧ (∀ ⦃a b d : V⦄ (x : b ⟶ a) (u v : Path d b),
      ¬ R (u.comp x.toPath : (Paths.of V).obj d ⟶ _) (v.comp x.toPath)) ∧
      (∀ ⦃a b : V⦄ (x : b ⟶ a), θ x x = some ⟨b, .nil⟩) ∧
      (∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
      (∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (u : Path d b) (v : Path d c),
        Costar.mk x ≠ Costar.mk y →
          (R (u.comp x.toPath : (Paths.of V).obj d ⟶ _) (v.comp y.toPath) ∨
            R (v.comp y.toPath : (Paths.of V).obj d ⟶ _) (u.comp x.toPath) ↔
            θ x y = some ⟨d, u⟩ ∧ θ y x = some ⟨d, v⟩)) := Iff.rfl

/-- A left-complemented presentation is short if `θ x y` has length `1` when `x ≠ y`. -/
@[expose]
def IsShortLeftComplemented (R : HomRel (Paths V)) (θ : LeftComplFn V) : Prop :=
  IsLeftComplemented R θ ∧ ∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (u : Path d b),
    θ x y = some ⟨d, u⟩ → Costar.mk x ≠ Costar.mk y → u.length = 1

theorem isShortLeftComplemented_def (R : HomRel (Paths V)) (θ : LeftComplFn V) :
    IsShortLeftComplemented R θ ↔ IsLeftComplemented R θ ∧ ∀ ⦃a b c d : V⦄ (x : b ⟶ a)
      (y : c ⟶ a) (u : Path d b), θ x y = some ⟨d, u⟩ → Costar.mk x ≠ Costar.mk y →
      u.length = 1 := Iff.rfl

theorem isShortLeftComplemented_iff (R : HomRel (Paths V)) (θ : LeftComplFn V) :
    IsShortLeftComplemented R θ ↔ IsLeftComplemented R θ ∧ ∀ ⦃a b c d : V⦄ (x : b ⟶ a)
      (y : c ⟶ a) (u : Path d b), θ x y = some ⟨d, u⟩ → Costar.mk x ≠ Costar.mk y →
      u.length = 1 := Iff.rfl

/-- Purely syntactic axioms on a short partial left-complement map `θ`. -/
@[expose]
def IsShortLeftComplMap (θ : LeftComplFn V) : Prop :=
  (∀ ⦃a b : V⦄ (x : b ⟶ a), θ x x = some ⟨b, .nil⟩) ∧
  (∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
  (∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (u : Path d b), θ x y = some ⟨d, u⟩ → u.length ≤ 1)

theorem isShortLeftComplMap_def (θ : LeftComplFn V) : IsShortLeftComplMap θ ↔
    (∀ ⦃a b : V⦄ (x : b ⟶ a), θ x x = some ⟨b, .nil⟩) ∧
    (∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
    (∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (u : Path d b), θ x y = some ⟨d, u⟩ →
      u.length ≤ 1) := Iff.rfl

theorem isShortLeftComplMap_iff (θ : LeftComplFn V) : IsShortLeftComplMap θ ↔
    (∀ ⦃a b : V⦄ (x : b ⟶ a), θ x x = some ⟨b, .nil⟩) ∧
    (∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
    (∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (u : Path d b), θ x y = some ⟨d, u⟩ →
      u.length ≤ 1) := Iff.rfl

theorem IsShortLeftComplemented.toIsLeftComplemented {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (h : IsShortLeftComplemented R θ) : IsLeftComplemented R θ := h.1

theorem IsLeftComplemented.hasNoEpsRel {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (h : IsLeftComplemented R θ) : HasNoEpsRel R := h.1

/-- Dualizes a left-complement map `θ` on `V` to a right-complement map on `Vᵒᵖ`. -/
@[expose]
def rightComplOp (θ : LeftComplFn V) : RightComplFn Vᵒᵖ :=
  fun {_ _ _} x y ↦ (θ x.unop y.unop).map fun z ↦ ⟨op z.1, pathOp z.2⟩

theorem rightComplOp_def (θ : LeftComplFn V) {a b c : Vᵒᵖ} (x : a ⟶ b) (y : a ⟶ c) :
    rightComplOp θ x y = (θ x.unop y.unop).map fun z ↦ ⟨op z.1, pathOp z.2⟩ := rfl

private lemma rightComplOp_eq_some_iff (θ : LeftComplFn V) {a b c d : Vᵒᵖ} (x : a ⟶ b) (y : a ⟶ c)
    (u : Path b d) : rightComplOp θ x y = some ⟨d, u⟩ ↔
      θ x.unop y.unop = some ⟨d.unop, pathUnop u⟩ := by
  dsimp [rightComplOp]; rcases θ x.unop y.unop with _ | ⟨d', u'⟩; · simp
  simp only [Option.map_some, Option.some.injEq]; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨hd, hu⟩ := Sigma.mk.inj he; obtain rfl : d = op d' := hd.symm
    rw [← eq_of_heq hu, pathUnop_pathOp]
  · obtain ⟨hd, hu⟩ := Sigma.mk.inj he; obtain rfl : d' = d.unop := hd
    rw [eq_of_heq hu, pathOp_pathUnop]

private lemma star_op_eq_costar_iff {a b c : Vᵒᵖ} (x : a ⟶ b) (y : a ⟶ c) :
    Quiver.Star.mk x = Quiver.Star.mk y ↔ Costar.mk x.unop = Costar.mk y.unop := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain rfl : b = c := congrArg Sigma.fst h; obtain rfl : x = y := eq_of_heq (Sigma.mk.inj h).2
    rfl
  · obtain ⟨hb, hx⟩ := Sigma.mk.inj h; obtain rfl : b = c := congrArg op hb
    rw [Quiver.Hom.unop_inj (eq_of_heq hx)]

private lemma homRelOp_comp_op_iff (R : HomRel (Paths V)) {a b c d : V} (x : b ⟶ a) (y : c ⟶ a)
    (u : Path d b) (v : Path d c) :
    homRelOp R (x.op.toPath.comp (pathOp u) : (Paths.of Vᵒᵖ).obj (op a) ⟶ _)
        (y.op.toPath.comp (pathOp v)) ↔
      R (u.comp x.toPath : (Paths.of V).obj d ⟶ _) (v.comp y.toPath) :=
  homRelOp_iff_paths R _ _
    (by rw [pathUnop_comp, pathUnop_pathOp, pathUnop_toPath, Quiver.Hom.unop_op])
    (by rw [pathUnop_comp, pathUnop_pathOp, pathUnop_toPath, Quiver.Hom.unop_op])

private lemma homRelOp_iff_unop (R : HomRel (Paths V)) {a b c d : Vᵒᵖ} (x : a ⟶ b) (y : a ⟶ c)
    (u : Path b d) (v : Path c d) :
    homRelOp R (x.toPath.comp u : (Paths.of Vᵒᵖ).obj a ⟶ _) (y.toPath.comp v) ↔
      R ((pathUnop u).comp x.unop.toPath : (Paths.of V).obj d.unop ⟶ _)
        ((pathUnop v).comp y.unop.toPath) :=
  homRelOp_iff_paths R (x.toPath.comp u) (y.toPath.comp v)
    (by rw [pathUnop_comp, pathUnop_toPath]) (by rw [pathUnop_comp, pathUnop_toPath])

theorem isRightComplemented_homRelOp_iff (R : HomRel (Paths V)) (θ : LeftComplFn V) :
    IsRightComplemented (homRelOp R) (rightComplOp θ) ↔ IsLeftComplemented R θ := by
  rw [isRightComplemented_iff, isLeftComplemented_iff, hasNoEpsRel_homRelOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h2, h3, h4, h5⟩ ↦ ?_, fun ⟨h2, h3, h4, h5⟩ ↦ ?_⟩
  · refine ⟨fun _ _ _ x u v hr ↦ h2 x.op (pathOp u) (pathOp v)
        ((homRelOp_comp_op_iff R x x u v).mpr hr),
      fun _ _ x ↦ by simpa [rightComplOp_eq_some_iff] using h3 x.op, fun _ _ _ x y ↦ (by
        simpa [rightComplOp, Option.map_map, Function.comp_def] using
          congrArg (Option.map unop) (h4 x.op y.op)),
      fun _ _ _ _ x y u v hne ↦ ?_⟩
    have hh := h5 x.op y.op (pathOp u) (pathOp v) (mt (star_op_eq_costar_iff x.op y.op).mp hne)
    rwa [homRelOp_comp_op_iff, homRelOp_comp_op_iff, rightComplOp_eq_some_iff,
      rightComplOp_eq_some_iff, pathUnop_pathOp, pathUnop_pathOp] at hh
  · refine ⟨fun _ _ _ x u v hr ↦ h2 x.unop (pathUnop u) (pathUnop v)
        ((homRelOp_iff_unop R x x u v).mp hr),
      fun _ _ x ↦ by rw [rightComplOp_eq_some_iff, pathUnop_nil, h3], fun _ _ _ x y ↦ (by
        simpa [rightComplOp, Option.map_map, Function.comp_def] using
          congrArg (Option.map op) (h4 x.unop y.unop)),
      fun _ _ _ _ x y u v hne ↦ ?_⟩
    have hh := h5 x.unop y.unop (pathUnop u) (pathUnop v) (mt (star_op_eq_costar_iff x y).mpr hne)
    exact (or_congr (homRelOp_iff_unop R x y u v) (homRelOp_iff_unop R y x v u)).trans
      (hh.trans (and_congr (rightComplOp_eq_some_iff θ x y u).symm
        (rightComplOp_eq_some_iff θ y x v).symm))

theorem isShortRightComplemented_homRelOp_iff (R : HomRel (Paths V)) (θ : LeftComplFn V) :
    IsShortRightComplemented (homRelOp R) (rightComplOp θ) ↔ IsShortLeftComplemented R θ := by
  rw [isShortRightComplemented_iff, isShortLeftComplemented_iff, isRightComplemented_homRelOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun h _ _ _ _ x y u hu hne ↦ by
      simpa using h x.op y.op (pathOp u) ((rightComplOp_eq_some_iff θ x.op y.op (pathOp u)).mpr
        (by simpa using hu)) (mt (star_op_eq_costar_iff x.op y.op).mp hne),
    fun h _ _ _ _ x y u hu hne ↦ by
      rw [rightComplOp_eq_some_iff] at hu
      simpa using h x.unop y.unop (pathUnop u) hu (mt (star_op_eq_costar_iff x y).mpr hne)⟩

theorem isShortRightComplMap_rightComplOp_iff (θ : LeftComplFn V) :
    IsShortRightComplMap (rightComplOp θ) ↔ IsShortLeftComplMap θ := by
  rw [isShortRightComplMap_iff, isShortLeftComplMap_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ x ↦ by simpa [rightComplOp_eq_some_iff] using h1 x.op,
      fun _ _ _ x y ↦ (by
        simpa [rightComplOp, Option.map_map, Function.comp_def] using
          congrArg (Option.map unop) (h2 x.op y.op)),
      fun _ _ _ _ x y u hu ↦ by
        simpa using h3 x.op y.op (pathOp u)
          ((rightComplOp_eq_some_iff θ x.op y.op (pathOp u)).mpr (by simpa using hu))⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ _ x ↦ by rw [rightComplOp_eq_some_iff, pathUnop_nil, h1],
      fun _ _ _ x y ↦ (by
        simpa [rightComplOp, Option.map_map, Function.comp_def] using
          congrArg (Option.map op) (h2 x.unop y.unop)),
      fun _ _ _ _ x y u hu ↦ by
        rw [rightComplOp_eq_some_iff] at hu; simpa using h3 x.unop y.unop (pathUnop u) hu⟩⟩

theorem IsShortLeftComplemented.toIsShortLeftComplMap {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (h : IsShortLeftComplemented R θ) : IsShortLeftComplMap θ :=
  (isShortRightComplMap_rightComplOp_iff θ).mp
    ((isShortRightComplemented_homRelOp_iff R θ).mpr h).toIsShortRightComplMap

private def quotientToOp (R : HomRel (Paths V)) : Quotient (homRelOp R) ⥤ (Quotient R)ᵒᵖ :=
  Quotient.lift (homRelOp R)
    ({ obj := fun a ↦ op ((Paths.of V).obj (show Vᵒᵖ from a).unop)
       map := fun {a b} p ↦ Quiver.Hom.op (show (Paths.of V).obj (show Vᵒᵖ from b).unop ⟶
         (Paths.of V).obj (show Vᵒᵖ from a).unop from
           pathUnop (show Path (show Vᵒᵖ from a) (show Vᵒᵖ from b) from p))
       map_id := fun _ ↦ rfl
       map_comp := fun p q ↦ congrArg Quiver.Hom.op (pathUnop_comp
         (show Path (show Vᵒᵖ from _) _ from p) (show Path (show Vᵒᵖ from _) _ from q)) } ⋙
      (Quotient.functor R).op) fun _ _ _ _ h ↦ congrArg Quiver.Hom.op (Quotient.sound R h)

private def quotientOfOp (R : HomRel (Paths V)) : (Quotient R)ᵒᵖ ⥤ Quotient (homRelOp R) :=
  (Quotient.lift R
    ({ obj := fun a ↦ op ((Paths.of Vᵒᵖ).obj (op (show V from a)))
       map := fun {a b} p ↦ Quiver.Hom.op (show (Paths.of Vᵒᵖ).obj (op (show V from b)) ⟶
         (Paths.of Vᵒᵖ).obj (op (show V from a)) from
           pathOp (show Path (show V from a) (show V from b) from p))
       map_id := fun _ ↦ rfl
       map_comp := fun p q ↦ congrArg Quiver.Hom.op (pathOp_comp
         (show Path (show V from _) _ from p) (show Path (show V from _) _ from q)) } ⋙
      (Quotient.functor (homRelOp R)).op)
    fun a b p q h ↦ congrArg Quiver.Hom.op (Quotient.sound (homRelOp R)
      ((homRelOp_pathOp_iff R (show Path (show V from a) (show V from b) from p) q).mpr
        h))).leftOp

private lemma quotient_homRelOp_map_pathOp_eq_iff (R : HomRel (Paths V)) {a b : V}
    (p q : Path a b) : qMap (homRelOp R) (pathOp p) = qMap (homRelOp R) (pathOp q) ↔
      qMap R p = qMap R q :=
  ⟨fun h ↦ Quiver.Hom.op_inj (by
      have h' : (qMap R (pathUnop (pathOp p))).op = (qMap R (pathUnop (pathOp q))).op :=
        congrArg (quotientToOp R).map h
      rw [pathUnop_pathOp, pathUnop_pathOp] at h'; exact h'),
   fun h ↦ congrArg (fun f : (Quotient.functor R).obj ((Paths.of V).obj a) ⟶ _ ↦
     (quotientOfOp R).map f.op) h⟩

private lemma rightDiv_quotient_iff_leftDiv_homRelOp (R : HomRel (Paths V)) {a b c : V}
    (p : Path b a) (q : Path c a) :
    RightDiv (qMap R p) (qMap R q) ↔
      LeftDiv (qMap (homRelOp R) (pathOp p)) (qMap (homRelOp R) (pathOp q)) :=
  ⟨fun ⟨h, hh⟩ ↦ by
      obtain ⟨r, rfl⟩ := (Quotient.functor R).map_surjective h
      let r₀ : Path c b := r
      have hh' : qMap R r₀ ≫ qMap R p = qMap R q := hh
      exact ⟨qMap (homRelOp R) (pathOp r₀), by
        rw [← qMap_comp (homRelOp R), ← pathOp_comp, quotient_homRelOp_map_pathOp_eq_iff,
          qMap_comp R, hh']⟩,
   fun ⟨k, hk⟩ ↦ by
      obtain ⟨r', rfl⟩ := (Quotient.functor (homRelOp R)).map_surjective k
      let r₀ : Path (op b) (op c) := r'
      have hk' : qMap (homRelOp R) (pathOp p) ≫ qMap (homRelOp R) r₀ =
          qMap (homRelOp R) (pathOp q) := hk
      refine ⟨qMap R (pathUnop r₀), ?_⟩
      rw [← qMap_comp R, ← quotient_homRelOp_map_pathOp_eq_iff, pathOp_comp, pathOp_pathUnop,
        qMap_comp (homRelOp R)]
      exact hk'⟩

private lemma isLeftLcm_iff_isRightLcm_homRelOp (R : HomRel (Paths V)) {a b c d : V}
    (p : Path b a) (q : Path c a) (m : Path d a) :
    IsLeftLcm (qMap R p) (qMap R q) (qMap R m) ↔
      IsRightLcm (qMap (homRelOp R) (pathOp p)) (qMap (homRelOp R) (pathOp q))
        (qMap (homRelOp R) (pathOp m)) := by
  simp only [isLeftLcm_iff, isRightLcm_iff, isCommonLeftMultiple_iff, isCommonRightMultiple_iff,
    rightDiv_quotient_iff_leftDiv_homRelOp]
  refine and_congr Iff.rfl ⟨fun h ⟨d'⟩ m' hm' ↦ ?_, fun h ⟨d'⟩ m' hm' ↦ ?_⟩
  · obtain ⟨m₀, rfl⟩ := (Quotient.functor (homRelOp R)).map_surjective m'
    let m₁ : Path d'.unop a := pathUnop m₀; have hm₀ : m₀ = pathOp m₁ := (pathOp_pathUnop m₀).symm
    exact hm₀.symm ▸ (rightDiv_quotient_iff_leftDiv_homRelOp R m m₁).mp
      (h (qMap R m₁) ⟨(rightDiv_quotient_iff_leftDiv_homRelOp R p m₁).mpr (hm₀ ▸ hm'.1),
         (rightDiv_quotient_iff_leftDiv_homRelOp R q m₁).mpr (hm₀ ▸ hm'.2)⟩)
  · obtain ⟨m₀, rfl⟩ := (Quotient.functor R).map_surjective m'
    exact (rightDiv_quotient_iff_leftDiv_homRelOp R m m₀).mpr
      (h (qMap (homRelOp R) (pathOp m₀))
        ⟨(rightDiv_quotient_iff_leftDiv_homRelOp R p m₀).mp hm'.1,
          (rightDiv_quotient_iff_leftDiv_homRelOp R q m₀).mp hm'.2⟩)

/-! ### Section 2: Dual Extension `varthetaStarLeft`, Sharp Cube, and Left-LCMs -/

/-- Dual partial path extension `ϑ_L*(p, q)` on co-terminal paths. -/
@[expose]
noncomputable def varthetaStarLeft (θ : LeftComplFn V) {a b c : V} (p : Path b a) (q : Path c a) :
    Option (Σ d : V, Path d b) :=
  (varthetaStar (rightComplOp θ) (pathOp p) (pathOp q)).map fun z ↦ ⟨z.1.unop, pathUnop z.2⟩

theorem varthetaStarLeft_def (θ : LeftComplFn V) {a b c : V} (p : Path b a) (q : Path c a) :
    varthetaStarLeft θ p q =
      (varthetaStar (rightComplOp θ) (pathOp p) (pathOp q)).map
        fun z ↦ ⟨z.1.unop, pathUnop z.2⟩ := rfl

private lemma varthetaStarLeft_eq_some_iff (θ : LeftComplFn V) {a b c d : V} (p : Path b a)
    (q : Path c a) (u : Path d b) : varthetaStarLeft θ p q = some ⟨d, u⟩ ↔
      varthetaStar (rightComplOp θ) (pathOp p) (pathOp q) = some ⟨op d, pathOp u⟩ := by
  dsimp [varthetaStarLeft]
  rcases varthetaStar (rightComplOp θ) (pathOp p) (pathOp q) with _ | ⟨d', _⟩; · simp
  simp only [Option.map_some, Option.some.injEq]; refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · obtain ⟨hd, hu⟩ := Sigma.mk.inj he; obtain rfl : d' = op d := Opposite.unop_injective hd
    rw [← eq_of_heq hu, pathOp_pathUnop]
  · obtain ⟨hd, hu⟩ := Sigma.mk.inj he; obtain rfl : d' = op d := hd
    rw [eq_of_heq hu, pathUnop_pathOp]

@[simp] theorem varthetaStarLeft_nil_right (θ : LeftComplFn V) {a b : V} (p : Path b a) :
    varthetaStarLeft θ p (.nil : Path a a) = some ⟨b, .nil⟩ := by simp [varthetaStarLeft]

@[simp] theorem varthetaStarLeft_nil_left (θ : LeftComplFn V) {a c : V} (q : Path c a) :
    varthetaStarLeft θ (.nil : Path a a) q = some ⟨c, q⟩ := by simp [varthetaStarLeft]

theorem varthetaStarLeft_toPath_toPath {θ : LeftComplFn V}
    (hsymm : ∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst)
    {a b c : V} (x : b ⟶ a) (y : c ⟶ a) : varthetaStarLeft θ x.toPath y.toPath = θ x y := by
  dsimp [varthetaStarLeft]; rw [pathOp_toPath, pathOp_toPath, varthetaStar_toPath_toPath]
  · simp [rightComplOp, Option.map_map, Function.comp_def]
  · intro _ _ _ x' y'; simpa [rightComplOp, Option.map_map, Function.comp_def] using
      congrArg (Option.map op) (hsymm x'.unop y'.unop)

theorem varthetaStarLeft_self_toPath {θ : LeftComplFn V} (hθ : IsShortLeftComplMap θ) {a b : V}
    (x : b ⟶ a) : varthetaStarLeft θ x.toPath x.toPath = some ⟨b, .nil⟩ := by
  rw [varthetaStarLeft_toPath_toPath hθ.2.1, hθ.1]

theorem varthetaStarLeft_isSome_symm {θ : LeftComplFn V} (hθ : IsShortLeftComplMap θ) {a b c : V}
    (p : Path b a) (q : Path c a) :
    (varthetaStarLeft θ p q).isSome ↔ (varthetaStarLeft θ q p).isSome := by
  simpa [varthetaStarLeft, Option.isSome_map] using varthetaStar_isSome_symm
    ((isShortRightComplMap_rightComplOp_iff θ).mpr hθ) (pathOp p) (pathOp q)

theorem varthetaStarLeft_comp_right {θ : LeftComplFn V} (hθ : IsShortLeftComplMap θ)
    {a b₁ b₂ c : V} (p : Path b₁ b₂) (q : Path b₂ a) (r : Path c a) :
    varthetaStarLeft θ (p.comp q) r =
      (varthetaStarLeft θ q r).bind fun ⟨_, u₀⟩ ↦ varthetaStarLeft θ p u₀ := by
  dsimp [varthetaStarLeft]
  rw [pathOp_comp, varthetaStar_comp_left ((isShortRightComplMap_rightComplOp_iff θ).mpr hθ)]
  rcases varthetaStar (rightComplOp θ) (pathOp q) (pathOp r) with _ | ⟨_, _⟩ <;>
    simp [pathOp_pathUnop]

theorem varthetaStarLeft_comp_left_eq_none (θ : LeftComplFn V) {a b c d : V} (p : Path b a)
    (q : Path d c) (r : Path c a) (h : varthetaStarLeft θ p r = none) :
    varthetaStarLeft θ p (q.comp r) = none := by
  dsimp [varthetaStarLeft] at h ⊢; rw [pathOp_comp, varthetaStar_comp_right_eq_none
    (rightComplOp θ) _ _ _ (Option.map_eq_none_iff.mp h)]; rfl

theorem varthetaStarLeft_comp_left_eq_some {θ : LeftComplFn V} (hθ : IsShortLeftComplMap θ)
    {a b c d e₀ : V} (p : Path b a) (q : Path d c) (r : Path c a) {u₀ : Path e₀ b}
    {v₀ : Path e₀ c} (hp : varthetaStarLeft θ p r = some ⟨e₀, u₀⟩)
    (hr : varthetaStarLeft θ r p = some ⟨e₀, v₀⟩) : varthetaStarLeft θ p (q.comp r) =
      (varthetaStarLeft θ v₀ q).map fun ⟨e, u₁⟩ ↦ ⟨e, u₁.comp u₀⟩ := by
  dsimp [varthetaStarLeft]; rw [pathOp_comp,
    varthetaStar_comp_right_eq_some ((isShortRightComplMap_rightComplOp_iff θ).mpr hθ)
      (pathOp p) (pathOp r) (pathOp q) ((varthetaStarLeft_eq_some_iff θ p r u₀).mp hp)
      ((varthetaStarLeft_eq_some_iff θ r p v₀).mp hr)]
  cases varthetaStar (rightComplOp θ) (pathOp v₀) (pathOp q) <;> simp [pathUnop_comp]

theorem varthetaStarLeft_self {θ : LeftComplFn V} (hθ : IsShortLeftComplMap θ) {a b : V}
    (p : Path b a) : varthetaStarLeft θ p p = some ⟨b, .nil⟩ := by
  simp [varthetaStarLeft, varthetaStar_self ((isShortRightComplMap_rightComplOp_iff θ).mpr hθ)]

theorem varthetaStarLeft_length_le {θ : LeftComplFn V} (hθ : IsShortLeftComplMap θ) {a b c d : V}
    (p : Path b a) (q : Path c a) {u : Path d b} (h : varthetaStarLeft θ p q = some ⟨d, u⟩) :
    u.length ≤ q.length := by
  simpa using varthetaStar_length_le ((isShortRightComplMap_rightComplOp_iff θ).mpr hθ)
    (pathOp p) (pathOp q) ((varthetaStarLeft_eq_some_iff θ p q u).mp h)

theorem varthetaStarLeft_quotient_map_comp {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (hR : IsShortLeftComplemented R θ) {a b c d : V} (p : Path b a) (q : Path c a)
    {u : Path d b} {v : Path d c} (hp : varthetaStarLeft θ p q = some ⟨d, u⟩)
    (hq : varthetaStarLeft θ q p = some ⟨d, v⟩) :
    (Quotient.functor R).map
        ((u.comp p : Path d a) : (Paths.of V).obj d ⟶ (Paths.of V).obj a) =
      (Quotient.functor R).map
        ((v.comp q : Path d a) : (Paths.of V).obj d ⟶ (Paths.of V).obj a) := by
  have hop := varthetaStar_quotient_map_comp ((isShortRightComplemented_homRelOp_iff R θ).mpr hR)
    (pathOp p) (pathOp q) ((varthetaStarLeft_eq_some_iff θ p q u).mp hp)
    ((varthetaStarLeft_eq_some_iff θ q p v).mp hq)
  change qMap (homRelOp R) ((pathOp p).comp (pathOp u)) =
    qMap (homRelOp R) ((pathOp q).comp (pathOp v)) at hop
  change qMap R (u.comp p) = qMap R (v.comp q)
  rwa [← pathOp_comp, ← pathOp_comp, quotient_homRelOp_map_pathOp_eq_iff] at hop

/-- Uniqueness of the dual extension `varthetaStarLeft θ`. -/
theorem varthetaStarLeft_eq_of_spec {θ : LeftComplFn V} (hθ : IsShortLeftComplMap θ)
    (F : ∀ ⦃a b c : V⦄, Path b a → Path c a → Option (Σ d : V, Path d b))
    (hF_arrows : ∀ ⦃a b c : V⦄ (x : b ⟶ a) (y : c ⟶ a), F x.toPath y.toPath = θ x y)
    (hF_nil_left : ∀ ⦃a c : V⦄ (q : Path c a), F (.nil : Path a a) q = some ⟨c, q⟩)
    (hF_nil_right : ∀ ⦃a b : V⦄ (p : Path b a), F p (.nil : Path a a) = some ⟨b, .nil⟩)
    (hF_comp_right : ∀ ⦃a b₁ b₂ c : V⦄ (p : Path b₁ b₂) (q : Path b₂ a) (r : Path c a),
      F (p.comp q) r = (F q r).bind fun ⟨_, u₀⟩ ↦ F p u₀)
    (hF_comp_left_none : ∀ ⦃a b c d : V⦄ (p : Path b a) (q : Path d c) (r : Path c a),
      F p r = none → F p (q.comp r) = none)
    (hF_comp_left_some : ∀ ⦃a b c d e₀ : V⦄ (p : Path b a) (q : Path d c) (r : Path c a)
      {u₀ : Path e₀ b} {v₀ : Path e₀ c}, F p r = some ⟨e₀, u₀⟩ → F r p = some ⟨e₀, v₀⟩ →
      F p (q.comp r) = (F v₀ q).map fun ⟨e, u₁⟩ ↦ ⟨e, u₁.comp u₀⟩)
    {a b c : V} (p : Path b a) (q : Path c a) : F p q = varthetaStarLeft θ p q := by
  let FOp : ∀ ⦃a b c : Vᵒᵖ⦄, Path a b → Path a c → Option (Σ d : Vᵒᵖ, Path b d) :=
    fun _ _ _ p q ↦ (F (pathUnop p) (pathUnop q)).map fun z ↦ ⟨op z.1, pathOp z.2⟩
  have hFOp := varthetaStar_eq_of_spec ((isShortRightComplMap_rightComplOp_iff θ).mpr hθ) FOp
    (fun _ _ _ x y ↦ by
      dsimp [FOp, rightComplOp]; rw [pathUnop_toPath, pathUnop_toPath, hF_arrows])
    (fun _ _ _ ↦ by simp [FOp, hF_nil_left]) (fun _ _ _ ↦ by simp [FOp, hF_nil_right])
    (fun _ _ _ _ p q r ↦ by
      dsimp [FOp]; rw [pathUnop_comp, hF_comp_right]
      rcases F (pathUnop p) (pathUnop r) with _ | ⟨_, _⟩ <;> simp)
    (fun _ _ _ _ _ _ _ h ↦ by
      dsimp [FOp] at h ⊢
      rw [pathUnop_comp, hF_comp_left_none _ _ _ (Option.map_eq_none_iff.mp h)]; rfl)
    (fun _ _ _ _ e₀ p q r u₀ v₀ hp hq ↦ by
      dsimp [FOp] at hp hq ⊢
      rcases h1 : F (pathUnop p) (pathUnop q) with _ | ⟨e₁, u₁⟩; · simp [h1] at hp
      rcases h2 : F (pathUnop q) (pathUnop p) with _ | ⟨e₂, v₁⟩; · simp [h2] at hq
      simp only [h1, h2, Option.map_some, Option.some.injEq] at hp hq
      obtain ⟨hde1, hu1⟩ := Sigma.mk.inj hp; obtain ⟨hde2, hv1⟩ := Sigma.mk.inj hq
      obtain rfl : e₁ = e₀.unop := congrArg Opposite.unop hde1
      obtain rfl : e₂ = e₀.unop := congrArg Opposite.unop hde2
      rw [pathUnop_comp, hF_comp_left_some _ _ _ h1 h2, ← eq_of_heq hv1, pathUnop_pathOp]
      cases F v₁ (pathUnop r) <;> simp [pathOp_comp, eq_of_heq hu1])
    (pathOp p) (pathOp q)
  simpa [FOp, varthetaStarLeft, Option.map_map, Function.comp_def] using congrArg
    (Option.map fun z : (Σ d : Vᵒᵖ, Path (op b) d) ↦
      (⟨z.1.unop, pathUnop z.2⟩ : Σ d : V, Path d b))
    hFOp

/-- Dual triple partial extension `ϑ_{L,3}^*(p, q, r)`. -/
@[expose]
noncomputable def varthetaStarLeft3 (θ : LeftComplFn V) {a b c d : V}
    (p : Path b a) (q : Path c a) (r : Path d a) : Option (Σ e e₁ : V, Path e e₁) :=
  (varthetaStarLeft θ p q).bind fun ⟨e₁, u⟩ ↦
    (varthetaStarLeft θ p r).bind fun ⟨_, v⟩ ↦ (varthetaStarLeft θ u v).map fun ⟨e, w⟩ ↦ ⟨e, e₁, w⟩

theorem varthetaStarLeft3_def (θ : LeftComplFn V) {a b c d : V} (p : Path b a) (q : Path c a)
    (r : Path d a) : varthetaStarLeft3 θ p q r = (varthetaStarLeft θ p q).bind fun ⟨e₁, u⟩ ↦
      (varthetaStarLeft θ p r).bind fun ⟨_, v⟩ ↦
        (varthetaStarLeft θ u v).map fun ⟨e, w⟩ ↦ ⟨e, e₁, w⟩ := rfl

private lemma varthetaStarLeft3_eq_map (θ : LeftComplFn V) {a b c d : V} (p : Path b a)
    (q : Path c a) (r : Path d a) : varthetaStarLeft3 θ p q r =
      (varthetaStar3 (rightComplOp θ) (pathOp p) (pathOp q) (pathOp r)).map
        fun z ↦ ⟨z.2.1.unop, z.1.unop, pathUnop z.2.2⟩ := by
  rw [varthetaStar3_def]; dsimp [varthetaStarLeft3, varthetaStarLeft]
  rcases varthetaStar (rightComplOp θ) (pathOp p) (pathOp q) with _ | ⟨_, u⟩; · rfl
  rcases varthetaStar (rightComplOp θ) (pathOp p) (pathOp r) with _ | ⟨_, v⟩; · simp
  simp only [Option.map_some, Option.bind_some, pathOp_pathUnop]
  cases varthetaStar (rightComplOp θ) u v <;> rfl

/-- Dual sharp `ϑ`-cube condition on a subfamily `S`. -/
@[expose]
def HasSharpLeftCubeOn (θ : LeftComplFn V) (S : ∀ ⦃a b : V⦄, Path a b → Prop) : Prop :=
  ∀ ⦃a b c d : V⦄ (p : Path b a) (q : Path c a) (r : Path d a),
    S p → S q → S r → varthetaStarLeft3 θ p q r = varthetaStarLeft3 θ q p r

@[simp, grind =] theorem hasSharpLeftCubeOn_iff (θ : LeftComplFn V)
    (S : ∀ ⦃a b : V⦄, Path a b → Prop) : HasSharpLeftCubeOn θ S ↔
      ∀ ⦃a b c d : V⦄ (p : Path b a) (q : Path c a) (r : Path d a),
        S p → S q → S r → varthetaStarLeft3 θ p q r = varthetaStarLeft3 θ q p r := Iff.rfl

/-- Dual sharp `ϑ`-cube condition on all co-terminal triples of paths. -/
@[expose]
def HasSharpLeftCube (θ : LeftComplFn V) : Prop := HasSharpLeftCubeOn θ (fun _ _ _ ↦ True)

@[simp, grind =] theorem hasSharpLeftCube_iff (θ : LeftComplFn V) : HasSharpLeftCube θ ↔
    ∀ ⦃a b c d : V⦄ (p : Path b a) (q : Path c a) (r : Path d a),
    varthetaStarLeft3 θ p q r = varthetaStarLeft3 θ q p r := by simp [HasSharpLeftCube]

/-- Dual sharp `ϑ`-cube condition on triples of pairwise distinct co-terminal arrows. -/
@[expose]
def HasSharpLeftArrowCube (θ : LeftComplFn V) : Prop :=
  ∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (z : d ⟶ a), Costar.mk x ≠ Costar.mk y →
    Costar.mk x ≠ Costar.mk z → Costar.mk y ≠ Costar.mk z →
    varthetaStarLeft3 θ x.toPath y.toPath z.toPath =
      varthetaStarLeft3 θ y.toPath x.toPath z.toPath

@[simp, grind =] theorem hasSharpLeftArrowCube_iff (θ : LeftComplFn V) : HasSharpLeftArrowCube θ ↔
    ∀ ⦃a b c d : V⦄ (x : b ⟶ a) (y : c ⟶ a) (z : d ⟶ a), Costar.mk x ≠ Costar.mk y →
      Costar.mk x ≠ Costar.mk z → Costar.mk y ≠ Costar.mk z →
      varthetaStarLeft3 θ x.toPath y.toPath z.toPath =
        varthetaStarLeft3 θ y.toPath x.toPath z.toPath := Iff.rfl

private lemma hasSharpArrowCube_rightComplOp {θ : LeftComplFn V} (h : HasSharpLeftArrowCube θ) :
    HasSharpArrowCube (rightComplOp θ) := fun _ _ _ _ x y z hxy hxz hyz ↦ by
  have hL := h x.unop y.unop z.unop (mt (star_op_eq_costar_iff x y).mpr hxy)
    (mt (star_op_eq_costar_iff x z).mpr hxz) (mt (star_op_eq_costar_iff y z).mpr hyz)
  rw [varthetaStarLeft3_eq_map, varthetaStarLeft3_eq_map] at hL
  simp only [pathOp_toPath, Quiver.Hom.op_unop] at hL
  rcases h1 : varthetaStar3 (rightComplOp θ) x.toPath y.toPath z.toPath with _ | ⟨e₁, e, w⟩ <;>
    rcases h2 : varthetaStar3 (rightComplOp θ) y.toPath x.toPath z.toPath with _ | ⟨e₁', e', w'⟩
  · rfl
  · simp [h1, h2] at hL
  · simp [h1, h2] at hL
  · simp only [h1, h2, Option.map_some, Option.some.injEq] at hL
    obtain ⟨he, hw⟩ := Sigma.mk.inj hL; obtain rfl : e = e' := Opposite.unop_injective he
    obtain ⟨he1, hw2⟩ := Sigma.mk.inj (eq_of_heq hw)
    obtain rfl : e₁ = e₁' := Opposite.unop_injective he1
    rw [← pathOp_pathUnop w, ← pathOp_pathUnop w', eq_of_heq hw2]

/-- Dual sharp arrow-cube theorem: `HasSharpLeftArrowCube θ → HasSharpLeftCube θ`. -/
theorem hasSharpLeftCube_of_hasSharpLeftArrowCube {θ : LeftComplFn V} (hθ : IsShortLeftComplMap θ)
    (harrow : HasSharpLeftArrowCube θ) : HasSharpLeftCube θ := by
  rw [hasSharpLeftCube_iff]
  have hC := (hasSharpCube_iff _).mp (hasSharpCube_of_hasSharpArrowCube
    ((isShortRightComplMap_rightComplOp_iff θ).mpr hθ) (hasSharpArrowCube_rightComplOp harrow))
  intro _ _ _ _ p q r
  rw [varthetaStarLeft3_eq_map, varthetaStarLeft3_eq_map, hC (pathOp p) (pathOp q) (pathOp r)]

/-- Equivalence of paths in `Quotient R` for a short left-complemented presentation. -/
theorem quotient_map_eq_iff_varthetaStarLeft {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (hR : IsShortLeftComplemented R θ) (hcube : HasSharpLeftArrowCube θ) {a b : V}
    (p q : Path b a) :
    (Quotient.functor R).map (p : (Paths.of V).obj b ⟶ (Paths.of V).obj a) =
        (Quotient.functor R).map (q : (Paths.of V).obj b ⟶ (Paths.of V).obj a) ↔
      varthetaStarLeft θ p q = some ⟨b, .nil⟩ ∧ varthetaStarLeft θ q p = some ⟨b, .nil⟩ := by
  change qMap R p = qMap R q ↔ _
  rw [← quotient_homRelOp_map_pathOp_eq_iff, varthetaStarLeft_eq_some_iff,
    varthetaStarLeft_eq_some_iff, pathOp_nil]
  exact quotient_map_eq_iff_varthetaStar ((isShortRightComplemented_homRelOp_iff R θ).mpr hR)
    (hasSharpArrowCube_rightComplOp hcube) (pathOp p) (pathOp q)

/-- Right-divisibility in `Quotient R` is characterized by `ϑ_L*(q, p) = some ⟨c, .nil⟩`. -/
theorem rightDiv_quotient_iff_varthetaStarLeft {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (hR : IsShortLeftComplemented R θ) (hcube : HasSharpLeftArrowCube θ)
    {a b c : V} (p : Path b a) (q : Path c a) :
    RightDiv ((Quotient.functor R).map (p : (Paths.of V).obj b ⟶ (Paths.of V).obj a))
        ((Quotient.functor R).map (q : (Paths.of V).obj c ⟶ (Paths.of V).obj a)) ↔
      varthetaStarLeft θ q p = some ⟨c, .nil⟩ := by
  change RightDiv (qMap R p) (qMap R q) ↔ _
  rw [rightDiv_quotient_iff_leftDiv_homRelOp, varthetaStarLeft_eq_some_iff, pathOp_nil]
  exact leftDiv_quotient_iff_varthetaStar ((isShortRightComplemented_homRelOp_iff R θ).mpr hR)
    (hasSharpArrowCube_rightComplOp hcube) (pathOp p) (pathOp q)

/-- A left-complemented presentation yields a quotient with no nontrivial isomorphisms. -/
theorem hasNoNontrivialIso_quotient_of_isLeftComplemented {R : HomRel (Paths V)}
    {θ : LeftComplFn V} (hR : IsLeftComplemented R θ) : HasNoNontrivialIso (Quotient R) :=
  hasNoNontrivialIso_quotient_of_hasNoEpsRel hR.hasNoEpsRel

/-- A short left-complemented presentation with dual sharp arrow-cube is right-cancellative. -/
theorem isRightCancellative_quotient_of_isShortLeftComplemented {R : HomRel (Paths V)}
    {θ : LeftComplFn V} (hR : IsShortLeftComplemented R θ) (hcube : HasSharpLeftArrowCube θ) :
    IsRightCancellative (Quotient R) where
  cancel_right := fun ⟨x⟩ ⟨y⟩ ⟨z⟩ f₁ f₂ g eq ↦ by
    obtain ⟨p, rfl⟩ := (Quotient.functor R).map_surjective f₁
    obtain ⟨q, rfl⟩ := (Quotient.functor R).map_surjective f₂
    obtain ⟨r, rfl⟩ := (Quotient.functor R).map_surjective g
    let x₀ : V := x; let y₀ : V := y; let z₀ : V := z
    let p' : Path x₀ y₀ := p; let q' : Path x₀ y₀ := q; let r' : Path y₀ z₀ := r
    have eq' : qMap R p' ≫ qMap R r' = qMap R q' ≫ qMap R r' := eq
    have := isLeftCancellative_quotient_of_isShortRightComplemented
      ((isShortRightComplemented_homRelOp_iff R θ).mpr hR) (hasSharpArrowCube_rightComplOp hcube)
    exact (quotient_homRelOp_map_pathOp_eq_iff R p' q').mp (IsLeftCancellative.cancel_left
      (qMap (homRelOp R) (pathOp r'))
      (by
        rw [← qMap_comp (homRelOp R), ← qMap_comp (homRelOp R), ← pathOp_comp, ← pathOp_comp,
          quotient_homRelOp_map_pathOp_eq_iff, qMap_comp R, qMap_comp R]
        exact eq'))

/-- Whenever `ϑ_L*(p, q) = some ⟨d, u⟩`, `[u]` is the categorical left complement `[p] \ₗ [q]`. -/
theorem isLeftCompl_quotient_of_varthetaStarLeft {R : HomRel (Paths V)} {θ : LeftComplFn V}
    (hR : IsShortLeftComplemented R θ) (hcube : HasSharpLeftArrowCube θ)
    {a b c d : V} (p : Path b a) (q : Path c a) {u : Path d b}
    (hp : varthetaStarLeft θ p q = some ⟨d, u⟩) :
    IsLeftCompl ((Quotient.functor R).map (p : (Paths.of V).obj b ⟶ (Paths.of V).obj a))
      ((Quotient.functor R).map (q : (Paths.of V).obj c ⟶ (Paths.of V).obj a))
      ((Quotient.functor R).map (u : (Paths.of V).obj d ⟶ (Paths.of V).obj b)) := by
  change IsLeftCompl (qMap R p) (qMap R q) (qMap R u)
  rw [isLeftCompl_iff, ← qMap_comp R u p, isLeftLcm_iff_isRightLcm_homRelOp, pathOp_comp,
    qMap_comp (homRelOp R), ← isRightCompl_iff]
  exact isRightCompl_quotient_of_varthetaStar ((isShortRightComplemented_homRelOp_iff R θ).mpr hR)
    (hasSharpArrowCube_rightComplOp hcube) (pathOp p) (pathOp q)
    ((varthetaStarLeft_eq_some_iff θ p q u).mp hp)

/-- Short left-complemented presentations with dual sharp arrow-cube have conditional
left-lcms. -/
theorem hasCondLeftLcms_quotient_of_isShortLeftComplemented {R : HomRel (Paths V)}
    {θ : LeftComplFn V} (hR : IsShortLeftComplemented R θ) (hcube : HasSharpLeftArrowCube θ) :
    HasCondLeftLcms (Quotient R) where
  exists_isLeftLcm := fun ⟨d'⟩ ⟨b⟩ ⟨a⟩ ⟨c⟩ f g m hm ↦ by
    obtain ⟨p, rfl⟩ := (Quotient.functor R).map_surjective f
    obtain ⟨q, rfl⟩ := (Quotient.functor R).map_surjective g
    obtain ⟨m₀, rfl⟩ := (Quotient.functor R).map_surjective m
    let p₁ : Path (show V from b) (show V from a) := p
    let q₁ : Path (show V from c) (show V from a) := q
    let m₁ : Path (show V from d') (show V from a) := m₀
    have := hasCondRightLcms_quotient_of_isShortRightComplemented
      ((isShortRightComplemented_homRelOp_iff R θ).mpr hR) (hasSharpArrowCube_rightComplOp hcube)
    obtain ⟨⟨_⟩, m₀', hm₀'⟩ := HasCondRightLcms.exists_isRightLcm
      (qMap (homRelOp R) (pathOp p₁)) (qMap (homRelOp R) (pathOp q₁))
      (qMap (homRelOp R) (pathOp m₁))
      ⟨(rightDiv_quotient_iff_leftDiv_homRelOp R p₁ m₁).mp hm.1,
       (rightDiv_quotient_iff_leftDiv_homRelOp R q₁ m₁).mp hm.2⟩
    obtain ⟨m₂, rfl⟩ := (Quotient.functor (homRelOp R)).map_surjective m₀'
    exact ⟨_, _, (isLeftLcm_iff_isRightLcm_homRelOp R p₁ q₁ (pathUnop m₂)).mpr
      ((pathOp_pathUnop m₂).symm ▸ hm₀')⟩

/-- Short left-complemented presentations with dual sharp arrow-cube have unique conditional
left-lcms. -/
theorem hasUniqueCondLeftLcms_quotient_of_isShortLeftComplemented {R : HomRel (Paths V)}
    {θ : LeftComplFn V} (hR : IsShortLeftComplemented R θ) (hcube : HasSharpLeftArrowCube θ) :
    HasUniqueCondLeftLcms (Quotient R) := by
  have := isRightCancellative_quotient_of_isShortLeftComplemented hR hcube
  exact hasUniqueCondLeftLcms_iff_hasCondLeftLcms_and_hasNoNontrivialIso.mpr
    ⟨hasCondLeftLcms_quotient_of_isShortLeftComplemented hR hcube,
      hasNoNontrivialIso_quotient_of_isLeftComplemented hR.1⟩
end LeftComplementedDuality

/-! ### Section 3: Positive and Negative Witnesses -/

section LeftWitnesses
/-- Positive free witness on `Codiscrete Bool` with empty relation `⊥`. -/
theorem witness_free_codiscrete_bool_leftComplemented :
    ∃ (R : HomRel (Paths (Codiscrete Bool))) (θ : LeftComplFn (Codiscrete Bool)),
      Nontrivial (Quotient R) ∧ IsShortLeftComplemented R θ ∧ HasSharpLeftArrowCube θ ∧
        IsRightCancellative (Quotient R) ∧ HasNoNontrivialIso (Quotient R) ∧
        HasUniqueCondLeftLcms (Quotient R) := by
  classical
  let R : HomRel (Paths (Codiscrete Bool)) := fun {_ _} _ _ ↦ False
  let θ : LeftComplFn (Codiscrete Bool) := fun {_ b _} x y ↦
    if Costar.mk x = Costar.mk y then some ⟨b, .nil⟩ else none
  have hR : IsShortLeftComplemented R θ := by
    refine ⟨⟨fun _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
      fun _ _ x ↦ by dsimp [θ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h],
      fun _ b c x y ↦ ?_, fun _ _ _ _ x y _ _ hne ↦ ?_⟩, fun _ _ _ _ x y _ hu hne ↦ ?_⟩
    · dsimp [θ]; by_cases h1 : Costar.mk x = Costar.mk y
      · obtain rfl : b = c := congrArg Sigma.fst h1
        rw [ite_eq_left_iff.mpr (absurd h1 ·), ite_eq_left_iff.mpr (absurd h1.symm ·)]
      · rw [ite_eq_right_iff.mpr (absurd · h1), ite_eq_right_iff.mpr (absurd · (Ne.symm h1))]; rfl
    · dsimp [R, θ]
      rw [ite_eq_right_iff.mpr (absurd · hne), ite_eq_right_iff.mpr (absurd · (Ne.symm hne))]
      exact ⟨fun h ↦ h.elim False.elim False.elim, fun h ↦ by cases h.1⟩
    · dsimp [θ] at hu; rw [ite_eq_right_iff.mpr (absurd · hne)] at hu; cases hu
  have hcube : HasSharpLeftArrowCube θ := fun a _ _ _ x y _ hxy _ _ ↦ by
    have hs : ∀ {b' c' : Codiscrete Bool} (u : b' ⟶ a) (v : c' ⟶ a), Costar.mk u ≠
        Costar.mk v → varthetaStarLeft θ u.toPath v.toPath = none := fun u v huv ↦
      (varthetaStarLeft_toPath_toPath hR.1.2.2.2.1 u v).trans
        (ite_eq_right_iff.mpr (absurd · huv))
    simp [varthetaStarLeft3, hs x y hxy, hs y x hxy.symm]
  exact ⟨R, θ, ⟨⟨(Quotient.functor R).obj ⟨false⟩, (Quotient.functor R).obj ⟨true⟩,
      fun h ↦ Bool.false_ne_true (congrArg (·.as.as) h)⟩⟩,
    hR, hcube, isRightCancellative_quotient_of_isShortLeftComplemented hR hcube,
    hasNoNontrivialIso_quotient_of_isLeftComplemented hR.1,
    hasUniqueCondLeftLcms_quotient_of_isShortLeftComplemented hR hcube⟩

private abbrev Z3Cat := SingleObj (Multiplicative (ZMod 3))

private abbrev z3Obj : Z3Cat := SingleObj.star (Multiplicative (ZMod 3))

private abbrev z3Hom (i : ZMod 3) : z3Obj ⟶ z3Obj := Multiplicative.ofAdd i

private lemma z3_eq (a : Z3Cat) : a = z3Obj := Subsingleton.elim a z3Obj

private def z3LeftTheta (val : ZMod 3 → ZMod 3 → Option (ZMod 3)) : LeftComplFn Z3Cat :=
  fun {_ b _} x y ↦ if Multiplicative.toAdd x = Multiplicative.toAdd y then some ⟨b, .nil⟩
    else (val (Multiplicative.toAdd x) (Multiplicative.toAdd y)).map fun k ↦
      ⟨z3Obj, ((z3Hom k).toPath : Path z3Obj z3Obj).cast rfl (z3_eq b)⟩

private lemma z3LeftTheta_eq (val : ZMod 3 → ZMod 3 → Option (ZMod 3))
    (x y : z3Obj ⟶ z3Obj) :
    z3LeftTheta val x y = if Multiplicative.toAdd x = Multiplicative.toAdd y then
      some ⟨z3Obj, .nil⟩
      else (val (Multiplicative.toAdd x) (Multiplicative.toAdd y)).map
        fun k ↦ ⟨z3Obj, (z3Hom k).toPath⟩ := rfl

private lemma z3_isShortLeftComplemented (R : HomRel (Paths Z3Cat))
    (val : ZMod 3 → ZMod 3 → Option (ZMod 3)) (hnoeps : HasNoEpsRel R)
    (hlen : ∀ ⦃p q : Path z3Obj z3Obj⦄,
      R (p : (Paths.of Z3Cat).obj z3Obj ⟶ _) q → p.length = 2 ∧ q.length = 2)
    (hsame : ∀ i j k l : ZMod 3,
      R ((z3Hom k).toPath.comp (z3Hom i).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
        ((z3Hom l).toPath.comp (z3Hom j).toPath) → i ≠ j)
    (hsymm : ∀ i j : ZMod 3,
      (val i j).map (fun _ : ZMod 3 ↦ z3Obj) = (val j i).map (fun _ : ZMod 3 ↦ z3Obj))
    (hrel : ∀ i j k l : ZMod 3, i ≠ j →
      ((R ((z3Hom k).toPath.comp (z3Hom i).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
          ((z3Hom l).toPath.comp (z3Hom j).toPath) ∨
        R ((z3Hom l).toPath.comp (z3Hom j).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
          ((z3Hom k).toPath.comp (z3Hom i).toPath)) ↔ val i j = some k ∧ val j i = some l)) :
    IsShortLeftComplemented R (z3LeftTheta val) := by
  have len1 : ∀ {x : z3Obj ⟶ z3Obj} {u : Path z3Obj z3Obj}, (u.comp x.toPath).length = 2 →
      ∃ k : ZMod 3, u = (z3Hom k).toPath := fun {x u} h ↦ by
    cases u with | nil => simp at h | cons u₀ z => cases u₀ with
      | nil => exact ⟨Multiplicative.toAdd z, rfl⟩
      | cons _ _ => simp at h
  refine ⟨⟨hnoeps, fun a b d x u v h ↦ ?_, fun a b x ↦ ?_, fun a b c x y ↦ ?_,
    fun a b c d x y u v hne ↦ ?_⟩, fun a b c d x y u hu hne ↦ ?_⟩
  · cases z3_eq a; cases z3_eq b; cases z3_eq d; obtain ⟨lp, lq⟩ := hlen h
    obtain ⟨k, rfl⟩ := len1 lp; obtain ⟨l, rfl⟩ := len1 lq; exact hsame _ _ k l h rfl
  · cases z3_eq a; cases z3_eq b
    rw [z3LeftTheta_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · cases z3_eq a; cases z3_eq b; cases z3_eq c; rw [z3LeftTheta_eq, z3LeftTheta_eq]
    by_cases hxy : Multiplicative.toAdd x = Multiplicative.toAdd y
    · rw [ite_eq_left_iff.mpr (absurd hxy ·), ite_eq_left_iff.mpr (absurd hxy.symm ·)]
    · rw [ite_eq_right_iff.mpr (absurd · hxy), ite_eq_right_iff.mpr (absurd · (Ne.symm hxy))]
      simp only [Option.map_map, Function.comp_def]; exact hsymm _ _
  · cases z3_eq a; cases z3_eq b; cases z3_eq c; cases z3_eq d
    have hne' : Multiplicative.toAdd x ≠ Multiplicative.toAdd y :=
      fun h ↦ hne (by rw [Multiplicative.toAdd.injective h])
    rw [z3LeftTheta_eq, ite_eq_right_iff.mpr (absurd · hne'), z3LeftTheta_eq,
      ite_eq_right_iff.mpr (absurd · (Ne.symm hne'))]
    refine ⟨?_, fun ⟨hx, hy⟩ ↦ ?_⟩
    · rintro (hr | hr) <;> obtain ⟨lp, lq⟩ := hlen hr
      · obtain ⟨k, rfl⟩ := len1 lp; obtain ⟨l, rfl⟩ := len1 lq
        obtain ⟨hk, hl⟩ := (hrel _ _ k l hne').mp (Or.inl hr); simp [hk, hl]
      · obtain ⟨l, rfl⟩ := len1 lp; obtain ⟨k, rfl⟩ := len1 lq
        obtain ⟨hk, hl⟩ := (hrel _ _ k l hne').mp (Or.inr hr); simp [hk, hl]
    · obtain ⟨k, hk, hu⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨l, hl, hv⟩ := Option.map_eq_some_iff.mp hy
      rw [← eq_of_heq (Sigma.mk.inj hu).2, ← eq_of_heq (Sigma.mk.inj hv).2]
      exact (hrel _ _ k l hne').mpr ⟨hk, hl⟩
  · cases z3_eq a; cases z3_eq b; cases z3_eq c; cases z3_eq d
    have hne' : Multiplicative.toAdd x ≠ Multiplicative.toAdd y :=
      fun h ↦ hne (by rw [Multiplicative.toAdd.injective h])
    rw [z3LeftTheta_eq, ite_eq_right_iff.mpr (absurd · hne'), Option.map_eq_some_iff] at hu
    rcases hu with ⟨k, _, hk⟩; rw [← eq_of_heq (Sigma.mk.inj hk).2]; simp

private inductive NonCubeLeftRel : HomRel (Paths Z3Cat) where
  | r01 : NonCubeLeftRel
      ((z3Hom 1).toPath.comp (z3Hom 0).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
      ((z3Hom 0).toPath.comp (z3Hom 1).toPath)
  | r02 : NonCubeLeftRel
      ((z3Hom 2).toPath.comp (z3Hom 0).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
      ((z3Hom 1).toPath.comp (z3Hom 2).toPath)
  | r12 : NonCubeLeftRel
      ((z3Hom 2).toPath.comp (z3Hom 1).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
      ((z3Hom 2).toPath.comp (z3Hom 2).toPath)

private def ncLeftVal (i j : ZMod 3) : Option (ZMod 3) := match i.val, j.val with
  | 0, 1 => some 1 | 1, 0 => some 0 | 0, 2 => some 2 | 2, 0 => some 1
  | 1, 2 => some 2 | 2, 1 => some 2 | _, _ => none

/-- Negative witness: a 3-generator short left-complemented presentation (`1·0 ~ 0·1`,
`2·0 ~ 1·2`, `2·1 ~ 2·2`) failing both `HasSharpLeftArrowCube` and `IsRightCancellative`. -/
theorem witness_short_leftComplemented_not_cube_not_rightCancellative :
    ∃ (R : HomRel (Paths (SingleObj (Multiplicative (ZMod 3)))))
      (θ : LeftComplFn (SingleObj (Multiplicative (ZMod 3)))),
      IsShortLeftComplemented R θ ∧ ¬ HasSharpLeftArrowCube θ ∧
        ¬ IsRightCancellative (Quotient R) := by
  let θ := z3LeftTheta ncLeftVal; have hz : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hR : IsShortLeftComplemented NonCubeLeftRel θ :=
    z3_isShortLeftComplemented NonCubeLeftRel ncLeftVal
      (fun _ _ _ _ h ↦ by cases h <;> exact Iff.rfl) (fun _ _ h ↦ by cases h <;> exact ⟨rfl, rfl⟩)
      (fun _ _ _ _ hr ↦ by cases hr <;> exact fun h ↦ absurd (congrArg Fin.val h) (by decide))
      (by decide) (fun i j _ _ _ ↦ ⟨by rintro (hr | hr) <;> (cases hr <;> exact ⟨rfl, rfl⟩),
        fun ⟨hk, hl⟩ ↦ by
          rcases hz i with rfl | rfl | rfl <;> rcases hz j with rfl | rfl | rfl <;>
            cases hk <;> cases hl <;>
            (first | exact Or.inl .r01 | exact Or.inr .r01 | exact Or.inl .r02 |
              exact Or.inr .r02 | exact Or.inl .r12 | exact Or.inr .r12)⟩)
  have hnotcube : ¬ HasSharpLeftArrowCube θ := fun hc ↦ by
    have hne : ∀ {i j : ZMod 3}, i ≠ j →
        Costar.mk (z3Hom i) ≠ Costar.mk (z3Hom j) :=
      fun hij h ↦ hij (Multiplicative.toAdd.injective (eq_of_heq (Sigma.mk.inj h).2))
    have h120 := hc (z3Hom 1) (z3Hom 2) (z3Hom 0) (hne (fun h ↦ absurd (congrArg Fin.val h)
      (by decide))) (hne (fun h ↦ absurd (congrArg Fin.val h) (by decide)))
      (hne (fun h ↦ absurd (congrArg Fin.val h) (by decide)))
    have e : ∀ (i j k : ZMod 3), ncLeftVal i j = some k → i ≠ j →
        varthetaStarLeft θ (z3Hom i).toPath (z3Hom j).toPath = some ⟨z3Obj, (z3Hom k).toPath⟩ :=
      fun i j k hv hne' ↦ by
        rw [varthetaStarLeft_toPath_toPath hR.1.2.2.2.1]; dsimp only [θ]; rw [z3LeftTheta_eq]
        simp only [_root_.toAdd_ofAdd]
        rw [ite_eq_right_iff.mpr (absurd · hne')]; simp [hv]
    have e12 := e 1 2 2 rfl (fun h ↦ absurd (congrArg Fin.val h) (by decide))
    have e10 := e 1 0 0 rfl (fun h ↦ absurd (congrArg Fin.val h) (by decide))
    have e21 := e 2 1 2 rfl (fun h ↦ absurd (congrArg Fin.val h) (by decide))
    have e20 := e 2 0 1 rfl (fun h ↦ absurd (congrArg Fin.val h) (by decide))
    simp only [varthetaStarLeft3, e12, e10, e21, e20, Option.bind_some, Option.map_some,
      Option.some.injEq] at h120
    obtain ⟨_, h12⟩ := Sigma.mk.inj h120; obtain ⟨_, h12'⟩ := Sigma.mk.inj (eq_of_heq h12)
    have hne' : (1 : ZMod 3) = 2 := Multiplicative.ofAdd.injective
      (eq_of_heq (Path.hom_heq_of_cons_eq_cons (eq_of_heq h12')))
    exact absurd (congrArg Fin.val hne') (by decide)
  have hnotrc : ¬ IsRightCancellative (Quotient NonCubeLeftRel) := fun _ ↦ by
    let g (a : ZMod 3) := qMap NonCubeLeftRel (z3Hom a).toPath
    have qmc (a b : ZMod 3) : qMap NonCubeLeftRel ((z3Hom a).toPath.comp (z3Hom b).toPath) =
        g a ≫ g b := qMap_comp NonCubeLeftRel _ _
    have h01 : g 1 ≫ g 0 = g 0 ≫ g 1 := by
      rw [← qmc, ← qmc]; exact Quotient.sound NonCubeLeftRel .r01
    have h02 : g 2 ≫ g 0 = g 1 ≫ g 2 := by
      rw [← qmc, ← qmc]; exact Quotient.sound NonCubeLeftRel .r02
    have h12 : g 2 ≫ g 1 = g 2 ≫ g 2 := by
      rw [← qmc, ← qmc]; exact Quotient.sound NonCubeLeftRel .r12
    have heq : (g 2 ≫ g 0) ≫ g 1 = (g 2 ≫ g 2) ≫ g 1 := calc
      (g 2 ≫ g 0) ≫ g 1 = g 2 ≫ (g 0 ≫ g 1) := Category.assoc _ _ _
      _ = g 2 ≫ (g 1 ≫ g 0) := by rw [← h01]
      _ = (g 2 ≫ g 1) ≫ g 0 := (Category.assoc _ _ _).symm
      _ = (g 2 ≫ g 2) ≫ g 0 := by rw [h12]
      _ = g 2 ≫ (g 2 ≫ g 0) := Category.assoc _ _ _
      _ = g 2 ≫ (g 1 ≫ g 2) := by rw [h02]
      _ = (g 2 ≫ g 1) ≫ g 2 := (Category.assoc _ _ _).symm
      _ = (g 2 ≫ g 2) ≫ g 2 := by rw [h12]
      _ = g 2 ≫ (g 2 ≫ g 2) := Category.assoc _ _ _
      _ = g 2 ≫ (g 2 ≫ g 1) := congrArg (g 2 ≫ ·) h12.symm
      _ = (g 2 ≫ g 2) ≫ g 1 := (Category.assoc _ _ _).symm
    let ψ : Z3Cat ⥤q SingleObj (Function.End (ZMod 3)) :=
      { obj := fun _ ↦ SingleObj.star _
        map := fun x i ↦ match (Multiplicative.toAdd x).val with
          | 0 => i | 1 => if i = 2 then 2 else 0 | _ => if i = 2 then 1 else 0 }
    let F := Quotient.lift NonCubeLeftRel (Paths.lift ψ) fun _ _ _ _ hr ↦ by
      have chk : ∀ (a b c d : ZMod 3), (∀ i : ZMod 3, ψ.map (z3Hom b) (ψ.map (z3Hom a) i) =
          ψ.map (z3Hom d) (ψ.map (z3Hom c) i)) →
          (Paths.lift ψ).map ((z3Hom a).toPath.comp (z3Hom b).toPath) =
            (Paths.lift ψ).map ((z3Hom c).toPath.comp (z3Hom d).toPath) := fun a b c d h ↦
        funext fun i ↦ (rfl : ((Paths.lift ψ).map ((z3Hom a).toPath.comp
          (z3Hom b).toPath) : ZMod 3 → ZMod 3) i = ψ.map (z3Hom b) (ψ.map (z3Hom a) i)).trans
          ((h i).trans (rfl : ψ.map (z3Hom d) (ψ.map (z3Hom c) i) = _))
      cases hr
      · refine chk 1 0 0 1 fun i ↦ ?_; rcases hz i with rfl | rfl | rfl <;> decide
      · refine chk 2 0 1 2 fun i ↦ ?_; rcases hz i with rfl | rfl | rfl <;> decide
      · refine chk 2 1 2 2 fun i ↦ ?_; rcases hz i with rfl | rfl | rfl <;> decide
    have hF : (F.map (g 2 ≫ g 0) : ZMod 3 → ZMod 3) 2 = (F.map (g 2 ≫ g 2) : ZMod 3 → ZMod 3) 2 :=
      congrFun (congrArg F.map (IsRightCancellative.cancel_right (g 1) heq)) 2
    have hL : (F.map (g 2 ≫ g 0) : ZMod 3 → ZMod 3) 2 = 1 := by
      change ψ.map (z3Hom 0) (ψ.map (z3Hom 2) 2) = 1; dsimp [ψ, z3Hom]; decide
    have hR' : (F.map (g 2 ≫ g 2) : ZMod 3 → ZMod 3) 2 = 0 := by
      change ψ.map (z3Hom 2) (ψ.map (z3Hom 2) 2) = 0; dsimp [ψ, z3Hom]; decide
    exact absurd (congrArg Fin.val (hL.symm.trans (hF.trans hR'))) (by decide)
  exact ⟨NonCubeLeftRel, θ, hR, hnotcube, hnotrc⟩
end LeftWitnesses

end CategoryTheory.Garside

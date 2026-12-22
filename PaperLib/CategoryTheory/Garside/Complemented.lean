module

public import PaperLib.CategoryTheory.Garside.Divisibility
import Mathlib.Algebra.Group.End

/-!
# Right-Complemented Presentations and Word Reversing

Syntactic right-complemented category presentations `(V, R, θ)`, unique partial path extension
`varthetaStar` (`ϑ*`), triple extension `varthetaStar3` and the sharp `ϑ`-cube condition,
left-cancellativity and unique conditional right-LCMs for short right-complemented presentations
satisfying the sharp arrow-cube condition (Dehornoy et al., Chapter II §4), and positive/negative
witnesses.

## References

* Davide Ferri, Youichi Shibukawa, *Structure groupoids of quiver-theoretic Yang–Baxter maps*,
  arXiv:2503.10327 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace CategoryTheory.Garside

open CategoryTheory Opposite
open Quiver (Path Costar)

universe u v

/-! ### Section 1: Right-Complemented and Short Right-Complemented Presentations -/

section RightComplementedDefs
variable {V : Type u} [Quiver.{v} V]

/-- Partial syntactic right-complement map on co-initial arrows. -/
abbrev RightComplFn (V : Type u) [Quiver.{v} V] : Type (max u v) :=
  ∀ ⦃a b c : V⦄, (a ⟶ b) → (a ⟶ c) → Option (Σ d : V, Path b d)

/-- Syntactic right-complemented presentation `(V, R, θ)`. -/
def IsRightComplemented (R : HomRel (Paths V)) (θ : RightComplFn V) : Prop :=
  HasNoEpsRel R ∧ (∀ ⦃a b d : V⦄ (x : a ⟶ b) (u v : Path b d),
    ¬ R (x.toPath.comp u : (Paths.of V).obj a ⟶ _) (x.toPath.comp v)) ∧
  (∀ ⦃a b : V⦄ (x : a ⟶ b), θ x x = some ⟨b, .nil⟩) ∧
  (∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
  (∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (u : Path b d) (v : Path c d),
    Quiver.Star.mk x ≠ Quiver.Star.mk y →
    (R (x.toPath.comp u : (Paths.of V).obj a ⟶ _) (y.toPath.comp v) ∨
      R (y.toPath.comp v : (Paths.of V).obj a ⟶ _) (x.toPath.comp u) ↔
      θ x y = some ⟨d, u⟩ ∧ θ y x = some ⟨d, v⟩))

theorem isRightComplemented_def (R : HomRel (Paths V)) (θ : RightComplFn V) :
    IsRightComplemented R θ ↔ HasNoEpsRel R ∧ (∀ ⦃a b d : V⦄ (x : a ⟶ b) (u v : Path b d),
      ¬ R (x.toPath.comp u : (Paths.of V).obj a ⟶ _) (x.toPath.comp v)) ∧
      (∀ ⦃a b : V⦄ (x : a ⟶ b), θ x x = some ⟨b, .nil⟩) ∧
      (∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
      (∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (u : Path b d) (v : Path c d),
        Quiver.Star.mk x ≠ Quiver.Star.mk y →
        (R (x.toPath.comp u : (Paths.of V).obj a ⟶ _) (y.toPath.comp v) ∨
          R (y.toPath.comp v : (Paths.of V).obj a ⟶ _) (x.toPath.comp u) ↔
          θ x y = some ⟨d, u⟩ ∧ θ y x = some ⟨d, v⟩)) := Iff.rfl

@[simp, grind =] theorem isRightComplemented_iff (R : HomRel (Paths V)) (θ : RightComplFn V) :
    IsRightComplemented R θ ↔ HasNoEpsRel R ∧ (∀ ⦃a b d : V⦄ (x : a ⟶ b) (u v : Path b d),
      ¬ R (x.toPath.comp u : (Paths.of V).obj a ⟶ _) (x.toPath.comp v)) ∧
      (∀ ⦃a b : V⦄ (x : a ⟶ b), θ x x = some ⟨b, .nil⟩) ∧
      (∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
      (∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (u : Path b d) (v : Path c d),
        Quiver.Star.mk x ≠ Quiver.Star.mk y →
        (R (x.toPath.comp u : (Paths.of V).obj a ⟶ _) (y.toPath.comp v) ∨
          R (y.toPath.comp v : (Paths.of V).obj a ⟶ _) (x.toPath.comp u) ↔
          θ x y = some ⟨d, u⟩ ∧ θ y x = some ⟨d, v⟩)) := Iff.rfl

/-- A right-complemented presentation is short if `θ x y` has length `1` whenever `x ≠ y`. -/
def IsShortRightComplemented (R : HomRel (Paths V)) (θ : RightComplFn V) : Prop :=
  IsRightComplemented R θ ∧ ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (u : Path b d),
    θ x y = some ⟨d, u⟩ → Quiver.Star.mk x ≠ Quiver.Star.mk y → u.length = 1

theorem isShortRightComplemented_def (R : HomRel (Paths V)) (θ : RightComplFn V) :
    IsShortRightComplemented R θ ↔ IsRightComplemented R θ ∧ ∀ ⦃a b c d : V⦄ (x : a ⟶ b)
      (y : a ⟶ c) (u : Path b d), θ x y = some ⟨d, u⟩ →
      Quiver.Star.mk x ≠ Quiver.Star.mk y → u.length = 1 := Iff.rfl

@[simp, grind =] theorem isShortRightComplemented_iff (R : HomRel (Paths V)) (θ : RightComplFn V) :
    IsShortRightComplemented R θ ↔ IsRightComplemented R θ ∧ ∀ ⦃a b c d : V⦄ (x : a ⟶ b)
      (y : a ⟶ c) (u : Path b d), θ x y = some ⟨d, u⟩ →
      Quiver.Star.mk x ≠ Quiver.Star.mk y → u.length = 1 := Iff.rfl

/-- Purely syntactic axioms on a short partial right-complement map `θ`. -/
def IsShortRightComplMap (θ : RightComplFn V) : Prop :=
  (∀ ⦃a b : V⦄ (x : a ⟶ b), θ x x = some ⟨b, .nil⟩) ∧
  (∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
  (∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (u : Path b d), θ x y = some ⟨d, u⟩ → u.length ≤ 1)

theorem isShortRightComplMap_def (θ : RightComplFn V) : IsShortRightComplMap θ ↔
    (∀ ⦃a b : V⦄ (x : a ⟶ b), θ x x = some ⟨b, .nil⟩) ∧
    (∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
    (∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (u : Path b d), θ x y = some ⟨d, u⟩ →
      u.length ≤ 1) := Iff.rfl

@[simp, grind =] theorem isShortRightComplMap_iff (θ : RightComplFn V) : IsShortRightComplMap θ ↔
    (∀ ⦃a b : V⦄ (x : a ⟶ b), θ x x = some ⟨b, .nil⟩) ∧
    (∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst) ∧
    (∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (u : Path b d), θ x y = some ⟨d, u⟩ →
      u.length ≤ 1) := Iff.rfl

theorem IsShortRightComplemented.toIsRightComplemented {R : HomRel (Paths V)} {θ : RightComplFn V}
    (h : IsShortRightComplemented R θ) : IsRightComplemented R θ := h.1

theorem IsRightComplemented.hasNoEpsRel {R : HomRel (Paths V)} {θ : RightComplFn V}
    (h : IsRightComplemented R θ) : HasNoEpsRel R := h.1

theorem IsShortRightComplemented.toIsShortRightComplMap {R : HomRel (Paths V)} {θ : RightComplFn V}
    (h : IsShortRightComplemented R θ) : IsShortRightComplMap θ := by
  refine ⟨h.1.2.2.1, h.1.2.2.2.1, fun a b c d x y u hθ ↦ ?_⟩
  by_cases hxy : Quiver.Star.mk x = Quiver.Star.mk y
  · obtain rfl : b = c := congrArg Sigma.fst hxy
    obtain rfl : x = y := eq_of_heq (Sigma.mk.inj hxy).2; rw [h.1.2.2.1 x] at hθ
    obtain ⟨rfl, hu⟩ := Sigma.mk.inj (Option.some.inj hθ); cases eq_of_heq hu; simp
  · exact (h.2 x y u hθ hxy).le

theorem IsRightComplemented.rel_cases {R : HomRel (Paths V)} {θ : RightComplFn V}
    (h : IsRightComplemented R θ) {a d : V} (p q : Path a d)
    (hpq : R (p : (Paths.of V).obj a ⟶ _) q) : (p.length = 0 ∧ q.length = 0) ∨
      ∃ (b c : V) (x : a ⟶ b) (y : a ⟶ c) (u : Path b d) (v : Path c d),
        Quiver.Star.mk x ≠ Quiver.Star.mk y ∧ p = x.toPath.comp u ∧ q = y.toPath.comp v ∧
        θ x y = some ⟨d, u⟩ ∧ θ y x = some ⟨d, v⟩ := by
  by_cases hp0 : p.length = 0
  · exact Or.inl ⟨hp0, (h.1 p q hpq).mp hp0⟩
  · obtain ⟨b, x, u, rfl, _⟩ := (Path.length_ne_zero_iff_eq_comp p).mp hp0
    obtain ⟨c, y, v, rfl, _⟩ := (Path.length_ne_zero_iff_eq_comp q).mp
      (fun h0 ↦ hp0 ((h.1 _ q hpq).mpr h0))
    have hne : Quiver.Star.mk x ≠ Quiver.Star.mk y := fun heq ↦ by
      obtain rfl : b = c := congrArg Sigma.fst heq
      obtain rfl : x = y := eq_of_heq (Sigma.mk.inj heq).2; exact h.2.1 x u v hpq
    obtain ⟨hx, hy⟩ := (h.2.2.2.2 x y u v hne).mp (Or.inl hpq)
    exact Or.inr ⟨b, c, x, y, u, v, hne, rfl, rfl, hx, hy⟩
end RightComplementedDefs

/-! ### Section 2: Unique Partial Path Extension `varthetaStar` -/

section VarthetaExtension
variable {V : Type u} [Quiver.{v} V]

private lemma sigma_path_inj {a d : V} {u v : Path a d}
    (h : (some ⟨d, u⟩ : Option (Σ x : V, Path a x)) = some ⟨d, v⟩) : u = v :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

private lemma sigma_prod_inj {b c d₁ d₂ : V} {u₁ : Path b d₁} {u₂ : Path b d₂}
    {v₁ : Path c d₁} {v₂ : Path c d₂}
    (h : (some ⟨d₁, u₁, v₁⟩ : Option (Σ x : V, Path b x × Path c x)) = some ⟨d₂, u₂, v₂⟩) :
    d₁ = d₂ ∧ HEq u₁ u₂ ∧ HEq v₁ v₂ := by
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj (Option.some.inj h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hp); exact ⟨rfl, .rfl, .rfl⟩

private abbrev qMap (R : HomRel (Paths V)) {a b : V} (p : Path a b) :
    (Quotient.functor R).obj ((Paths.of V).obj a) ⟶
      (Quotient.functor R).obj ((Paths.of V).obj b) :=
  (Quotient.functor R).map (p : (Paths.of V).obj a ⟶ _)

private lemma qMap_comp (R : HomRel (Paths V)) {a b c : V} (p : Path a b) (q : Path b c) :
    qMap R (p.comp q) = qMap R p ≫ qMap R q :=
  (Quotient.functor R).map_comp (p : (Paths.of V).obj a ⟶ _) (q : (Paths.of V).obj b ⟶ _)

/-- Single-cell grid step combining an arrow `x : a ⟶ b` on top with a short path `a ⟶ c`. -/
noncomputable def varthetaAtom (θ : RightComplFn V) {a b c : V} (x : a ⟶ b) :
    Path a c → Option (Σ d : V, Path b d × Path c d)
  | .nil => some ⟨b, .nil, x.toPath⟩
  | .cons .nil y => match θ x y, θ y x with
    | some ⟨d₁, u₁⟩, some ⟨d₂, w₂⟩ =>
      have := Classical.propDecidable (d₁ = d₂)
      if h : d₁ = d₂ then some ⟨d₁, u₁, h.symm ▸ w₂⟩ else none
    | _, _ => none
  | .cons (.cons _ _) _ => none

@[simp] theorem varthetaAtom_nil (θ : RightComplFn V) {a b : V} (x : a ⟶ b) :
    varthetaAtom θ x (.nil : Path a a) = some ⟨b, .nil, x.toPath⟩ := rfl

private lemma varthetaAtom_toPath_iff (θ : RightComplFn V) {a b c d : V}
    (x : a ⟶ b) (y : a ⟶ c) (u : Path b d) (v : Path c d) :
    varthetaAtom θ x y.toPath = some ⟨d, u, v⟩ ↔ θ x y = some ⟨d, u⟩ ∧ θ y x = some ⟨d, v⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [varthetaAtom, Quiver.Hom.toPath, hx, hy]⟩
  dsimp [varthetaAtom, Quiver.Hom.toPath] at h
  rcases hx : θ x y with _ | ⟨d₁, u₁⟩; · simp [hx] at h
  rcases hy : θ y x with _ | ⟨d₂, w₂⟩; · simp [hx, hy] at h
  simp only [hx, hy] at h; split_ifs at h with hd; subst hd
  obtain ⟨rfl, hu, hv⟩ := sigma_prod_inj h; cases eq_of_heq hu; cases eq_of_heq hv; exact ⟨rfl, rfl⟩

private lemma varthetaAtom_symm {θ : RightComplFn V}
    (hsymm : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst)
    {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    (varthetaAtom θ x y.toPath).map (fun z ↦ ⟨z.1, z.2.2, z.2.1⟩) = varthetaAtom θ y x.toPath := by
  have hxy := hsymm x y; rcases hx : θ x y with _ | ⟨d, u⟩ <;> rw [hx] at hxy
  · simp [varthetaAtom, Quiver.Hom.toPath, hx, Option.map_eq_none_iff.mp hxy.symm]
  · obtain ⟨⟨_, v⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp hxy.symm
    rw [(varthetaAtom_toPath_iff θ x y u v).mpr ⟨hx, hy⟩,
      (varthetaAtom_toPath_iff θ y x v u).mpr ⟨hy, hx⟩]; rfl

/-- Single-arrow row step extending a horizontal path `v` against a vertical arrow `e`. -/
noncomputable def varthetaStep (θ : RightComplFn V) {c₀ c : V} :
    ∀ {d₀ : V}, Path c₀ d₀ → (c₀ ⟶ c) → Option (Σ d : V, Path d₀ d × Path c d)
  | _, .nil, e => some ⟨c, e.toPath, .nil⟩
  | _, .cons v₀ x, e => (varthetaStep θ v₀ e).bind fun ⟨_, w₀, w₁⟩ ↦
    (varthetaAtom θ x w₀).map fun ⟨d, u₁, w₂⟩ ↦ ⟨d, u₁, w₁.comp w₂⟩

@[simp] theorem varthetaStep_nil (θ : RightComplFn V) {c₀ c : V} (e : c₀ ⟶ c) :
    varthetaStep θ (.nil : Path c₀ c₀) e = some ⟨c, e.toPath, .nil⟩ := rfl

theorem varthetaStep_length_le_one {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {c₀ d₀ c d : V} (v : Path c₀ d₀) (e : c₀ ⟶ c) {u : Path d₀ d} {w : Path c d}
    (hv : varthetaStep θ v e = some ⟨d, u, w⟩) : u.length ≤ 1 := by
  cases v with
  | nil => obtain ⟨rfl, hu, _⟩ := sigma_prod_inj hv; cases eq_of_heq hu; simp
  | cons _ x =>
    obtain ⟨⟨_, w₀, _⟩, _, h2⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨⟨_, u₁, w₂⟩, ha, he⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨rfl, hu, _⟩ := sigma_prod_inj (congrArg some he); cases eq_of_heq hu
    cases w₀ with
    | nil => obtain ⟨rfl, hu, _⟩ := sigma_prod_inj ha; cases eq_of_heq hu; simp
    | cons w₀' y => cases w₀' with
      | nil => exact hθ.2.2 x y u₁ ((varthetaAtom_toPath_iff θ x y u₁ w₂).mp ha).1
      | cons _ _ => simp [varthetaAtom] at ha

/-- Full grid-filling extension returning `some ⟨d, ϑ*(p, q), ϑ*(q, p)⟩`. -/
noncomputable def varthetaGrid (θ : RightComplFn V) {a b : V} (p : Path a b) :
    ∀ {c : V}, Path a c → Option (Σ d : V, Path b d × Path c d)
  | _, .nil => some ⟨b, .nil, p⟩
  | _, .cons q₀ e => (varthetaGrid θ p q₀).bind fun ⟨_, u₀, v₀⟩ ↦
    (varthetaStep θ v₀ e).map fun ⟨d, u₁, v₁⟩ ↦ ⟨d, u₀.comp u₁, v₁⟩

@[simp] theorem varthetaGrid_nil_right (θ : RightComplFn V) {a b : V} (p : Path a b) :
    varthetaGrid θ p (.nil : Path a a) = some ⟨b, .nil, p⟩ := rfl

@[simp] theorem varthetaGrid_nil_left (θ : RightComplFn V) {a c : V} (q : Path a c) :
    varthetaGrid θ (.nil : Path a a) q = some ⟨c, q, .nil⟩ := by
  induction q with | nil => rfl | cons _ _ ih =>
    dsimp [varthetaGrid]; rw [ih]; simp [varthetaStep_nil, Path.comp_toPath_eq_cons]

theorem varthetaGrid_toPath_right (θ : RightComplFn V) {a b c : V} (p : Path a b) (e : a ⟶ c) :
    varthetaGrid θ p e.toPath = varthetaStep θ p e := by
  dsimp [Quiver.Hom.toPath, varthetaGrid]; cases varthetaStep θ p e <;> simp

private lemma varthetaGrid_toPath_toPath (θ : RightComplFn V) {a b c : V} (x : a ⟶ b) (y : a ⟶ c) :
    varthetaGrid θ x.toPath y.toPath = varthetaAtom θ x y.toPath := by
  rw [varthetaGrid_toPath_right]; dsimp [varthetaStep, Quiver.Hom.toPath]
  cases varthetaAtom θ x y.toPath <;> simp [Path.nil_comp]

theorem varthetaGrid_comp_right (θ : RightComplFn V) {a b c d : V}
    (p : Path a b) (q : Path a c) (r : Path c d) :
    varthetaGrid θ p (q.comp r) = (varthetaGrid θ p q).bind fun ⟨_, u₀, v₀⟩ ↦
      (varthetaGrid θ v₀ r).map fun ⟨e, u₁, v₁⟩ ↦ ⟨e, u₀.comp u₁, v₁⟩ := by
  induction r with
  | nil => rw [Path.comp_nil]; cases varthetaGrid θ p q <;> simp
  | cons r₀ e ih =>
    rw [Path.comp_cons]; dsimp [varthetaGrid]; rw [ih]
    rcases varthetaGrid θ p q with _ | ⟨_, _, v₀⟩; · simp
    dsimp only [Option.bind_some, Option.bind_map]
    rcases varthetaGrid θ v₀ r₀ with _ | ⟨_, _, v'⟩; · simp
    cases varthetaStep θ v' e <;> simp [Function.comp_def, Path.comp_assoc]

theorem varthetaStep_comp {θ : RightComplFn V} (hθ : IsShortRightComplMap θ) {c₀ d₁ d₂ c : V}
    (v₁ : Path c₀ d₁) (v₂ : Path d₁ d₂) (e : c₀ ⟶ c) :
    varthetaStep θ (v₁.comp v₂) e = (varthetaStep θ v₁ e).bind fun ⟨_, u₀, w₀⟩ ↦
      (varthetaGrid θ v₂ u₀).map fun ⟨d, u₁, w₁⟩ ↦ ⟨d, u₁, w₀.comp w₁⟩ := by
  induction v₂ with
  | nil => rw [Path.comp_nil]; cases varthetaStep θ v₁ e <;> simp
  | cons v₂' x ih =>
    rw [Path.comp_cons]; dsimp [varthetaStep]; rw [ih]
    rcases hs : varthetaStep θ v₁ e with _ | ⟨_, u₀, _⟩; · simp
    have hu₀ := varthetaStep_length_le_one hθ v₁ e hs; dsimp only [Option.bind_some]
    cases u₀ with | nil => simp [varthetaAtom_nil, Path.comp_cons] | cons u₀' y =>
      cases u₀' with
      | nil =>
        have h1 : (Path.nil.cons y : Path _ _) = y.toPath := rfl
        simp only [Option.bind_map, h1, varthetaGrid_toPath_right]; dsimp [varthetaStep]
        rw [Option.map_bind]; rcases varthetaStep θ v₂' y with _ | ⟨_, w₀', _⟩; · simp
        cases varthetaAtom θ x w₀' <;> simp [Function.comp_def, Path.comp_assoc]
      | cons _ _ => simp [Path.length] at hu₀

theorem varthetaGrid_comp_left {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {a b₁ b₂ c : V} (p : Path a b₁) (q : Path b₁ b₂) (r : Path a c) :
    varthetaGrid θ (p.comp q) r = (varthetaGrid θ p r).bind fun ⟨_, u₀, v₀⟩ ↦
      (varthetaGrid θ q u₀).map fun ⟨d, u₁, v₁⟩ ↦ ⟨d, u₁, v₀.comp v₁⟩ := by
  induction r with | nil => simp | cons _ e ih =>
    dsimp [varthetaGrid]; rw [ih]; rcases varthetaGrid θ p _ with _ | ⟨_, u₀, v₀⟩; · simp
    dsimp only [Option.bind_some]; rcases hq : varthetaGrid θ q u₀ with _ | ⟨_, _, v₁⟩
    · cases varthetaStep θ v₀ e <;> simp [varthetaGrid_comp_right, hq]
    · dsimp only [Option.map_some, Option.bind_some]; rw [varthetaStep_comp hθ v₀ v₁ e]
      rcases varthetaStep θ v₀ e with _ | ⟨_, u₀', _⟩; · simp
      dsimp only [Option.map_some, Option.bind_some]; rw [varthetaGrid_comp_right, hq]
      dsimp only [Option.bind_some, Option.bind_map]; cases varthetaGrid θ v₁ u₀' <;> simp

theorem varthetaGrid_symm {θ : RightComplFn V} (hθ : IsShortRightComplMap θ) {a b c : V}
    (p : Path a b) (q : Path a c) :
    (varthetaGrid θ p q).map (fun x ↦ ⟨x.1, x.2.2, x.2.1⟩) = varthetaGrid θ q p := by
  have symm_toPath : ∀ {a' b' c' : V} (p' : Path a' b') (e : a' ⟶ c'),
      (varthetaGrid θ p' e.toPath).map (fun x ↦ ⟨x.1, x.2.2, x.2.1⟩) =
        varthetaGrid θ e.toPath p' := fun p' e ↦ by
    induction p' with | nil => simp | cons p₀ x ih =>
      rw [← Path.comp_toPath_eq_cons, varthetaGrid_comp_left hθ p₀ x.toPath e.toPath,
        varthetaGrid_comp_right θ e.toPath p₀ x.toPath, ← ih]
      rcases hp : varthetaGrid θ p₀ e.toPath with _ | ⟨_, u₀, _⟩; · simp
      have hu₀ := varthetaStep_length_le_one hθ p₀ e (by rwa [← varthetaGrid_toPath_right])
      dsimp only [Option.map_some, Option.bind_some]; cases u₀ with | nil => simp | cons u₀' y =>
        cases u₀' with
        | nil =>
          have hy : (Path.nil.cons y : Path _ _) = y.toPath := rfl
          rw [hy, varthetaGrid_toPath_toPath, varthetaGrid_toPath_toPath,
            ← varthetaAtom_symm hθ.2.1 x y]; cases varthetaAtom θ x y.toPath <;> rfl
        | cons _ _ => simp [Path.length] at hu₀
  induction q generalizing p with | nil => simp | cons q₀ e ih =>
    rw [← Path.comp_toPath_eq_cons, varthetaGrid_comp_right θ p q₀ e.toPath,
      varthetaGrid_comp_left hθ q₀ e.toPath p, ← ih p]
    rcases varthetaGrid θ p q₀ with _ | ⟨_, _, v₀⟩; · simp
    dsimp only [Option.map_some, Option.bind_some]
    rw [← symm_toPath v₀ e]; cases varthetaGrid θ v₀ e.toPath <;> simp

/-- Unique partial extension `ϑ*(p, q)` on co-initial paths `p, q`. -/
noncomputable def varthetaStar (θ : RightComplFn V) {a b c : V}
    (p : Path a b) (q : Path a c) : Option (Σ d : V, Path b d) :=
  (varthetaGrid θ p q).map fun x ↦ ⟨x.1, x.2.1⟩

theorem varthetaStar_def (θ : RightComplFn V) {a b c : V} (p : Path a b) (q : Path a c) :
    varthetaStar θ p q = (varthetaGrid θ p q).map fun x ↦ ⟨x.1, x.2.1⟩ := rfl

@[simp] theorem varthetaStar_nil_right (θ : RightComplFn V) {a b : V} (p : Path a b) :
    varthetaStar θ p (.nil : Path a a) = some ⟨b, .nil⟩ := rfl

@[simp] theorem varthetaStar_nil_left (θ : RightComplFn V) {a c : V} (q : Path a c) :
    varthetaStar θ (.nil : Path a a) q = some ⟨c, q⟩ := by simp [varthetaStar]

theorem varthetaStar_toPath_toPath {θ : RightComplFn V}
    (hsymm : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), (θ x y).map Sigma.fst = (θ y x).map Sigma.fst)
    {a b c : V} (x : a ⟶ b) (y : a ⟶ c) : varthetaStar θ x.toPath y.toPath = θ x y := by
  rw [varthetaStar_def, varthetaGrid_toPath_toPath]; have hxy := hsymm x y
  rcases hx : θ x y with _ | ⟨d, u⟩ <;> rw [hx] at hxy
  · simp [varthetaAtom, Quiver.Hom.toPath, hx]
  · obtain ⟨⟨_, v⟩, hy, rfl⟩ := Option.map_eq_some_iff.mp hxy.symm
    rw [(varthetaAtom_toPath_iff θ x y u v).mpr ⟨hx, hy⟩]; rfl

theorem varthetaStar_self_toPath {θ : RightComplFn V} (hθ : IsShortRightComplMap θ) {a b : V}
    (x : a ⟶ b) : varthetaStar θ x.toPath x.toPath = some ⟨b, .nil⟩ := by
  rw [varthetaStar_toPath_toPath hθ.2.1, hθ.1]

theorem varthetaStar_symm_target {θ : RightComplFn V} (hθ : IsShortRightComplMap θ) {a b c : V}
    (p : Path a b) (q : Path a c) :
    (varthetaStar θ p q).map Sigma.fst = (varthetaStar θ q p).map Sigma.fst := by
  rw [varthetaStar_def, varthetaStar_def, ← varthetaGrid_symm hθ p q]
  cases varthetaGrid θ p q <;> rfl

theorem varthetaStar_isSome_symm {θ : RightComplFn V} (hθ : IsShortRightComplMap θ) {a b c : V}
    (p : Path a b) (q : Path a c) : (varthetaStar θ p q).isSome ↔ (varthetaStar θ q p).isSome := by
  simpa [Option.isSome_map] using congrArg Option.isSome (varthetaStar_symm_target hθ p q)

private lemma varthetaStar_symm_none {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {a b c : V} {p : Path a b} {q : Path a c} (h : varthetaStar θ p q = none) :
    varthetaStar θ q p = none := by
  rw [← Option.not_isSome_iff_eq_none, ← varthetaStar_isSome_symm hθ, h]; simp

private lemma varthetaStar_symm_some {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {a b c e : V} {p : Path a b} {q : Path a c} {u : Path b e}
    (h : varthetaStar θ p q = some ⟨e, u⟩) : ∃ v : Path c e, varthetaStar θ q p = some ⟨e, v⟩ := by
  have hs := varthetaStar_symm_target hθ p q; rw [h] at hs
  obtain ⟨⟨_, v⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hs.symm; exact ⟨v, hq⟩

theorem varthetaGrid_eq_some_iff {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {a b c d : V} (p : Path a b) (q : Path a c) (u : Path b d) (v : Path c d) :
    varthetaGrid θ p q = some ⟨d, u, v⟩ ↔
      varthetaStar θ p q = some ⟨d, u⟩ ∧ varthetaStar θ q p = some ⟨d, v⟩ := by
  refine ⟨fun hg ↦ ⟨by simp [varthetaStar_def, hg],
      by simp [varthetaStar_def, ← varthetaGrid_symm hθ p q, hg]⟩, fun ⟨hp, hq⟩ ↦ ?_⟩
  obtain ⟨⟨d', u', v'⟩, hg, he⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨rfl, hu⟩ := Sigma.mk.inj he; cases eq_of_heq hu
  have hq' : varthetaStar θ q p = some ⟨d', v'⟩ := by
    simp [varthetaStar_def, ← varthetaGrid_symm hθ p q, hg]
  rw [hq'] at hq; cases sigma_path_inj hq; exact hg

theorem varthetaStar_comp_left {θ : RightComplFn V} (hθ : IsShortRightComplMap θ) {a b₁ b₂ c : V}
    (p : Path a b₁) (q : Path b₁ b₂) (r : Path a c) :
    varthetaStar θ (p.comp q) r = (varthetaStar θ p r).bind fun ⟨_, u₀⟩ ↦ varthetaStar θ q u₀ := by
  rw [varthetaStar_def, varthetaGrid_comp_left hθ p q r, varthetaStar_def]
  rcases varthetaGrid θ p r with _ | ⟨_, u₀, _⟩; · rfl
  cases h2 : varthetaGrid θ q u₀ <;> simp [varthetaStar_def, h2]

theorem varthetaStar_comp_right_eq_none (θ : RightComplFn V) {a b c d : V}
    (p : Path a b) (q : Path a c) (r : Path c d) (h : varthetaStar θ p q = none) :
    varthetaStar θ p (q.comp r) = none := by
  simp [varthetaStar_def, varthetaGrid_comp_right, Option.map_eq_none_iff.mp h]

theorem varthetaStar_comp_right_eq_some {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {a b c d e₀ : V} (p : Path a b) (q : Path a c) (r : Path c d) {u₀ : Path b e₀} {v₀ : Path c e₀}
    (hp : varthetaStar θ p q = some ⟨e₀, u₀⟩) (hq : varthetaStar θ q p = some ⟨e₀, v₀⟩) :
    varthetaStar θ p (q.comp r) = (varthetaStar θ v₀ r).map fun ⟨e, u₁⟩ ↦ ⟨e, u₀.comp u₁⟩ := by
  have hg := (varthetaGrid_eq_some_iff hθ p q u₀ v₀).mpr ⟨hp, hq⟩
  simp only [varthetaStar_def, varthetaGrid_comp_right, hg, Option.bind_some]
  cases varthetaGrid θ v₀ r <;> rfl

theorem varthetaStar_self {θ : RightComplFn V} (hθ : IsShortRightComplMap θ) {a b : V}
    (p : Path a b) : varthetaStar θ p p = some ⟨b, .nil⟩ := by
  induction p with | nil => rfl | cons p₀ x ih =>
    rw [← Path.comp_toPath_eq_cons, varthetaStar_comp_left hθ,
      varthetaStar_comp_right_eq_some hθ p₀ p₀ x.toPath ih ih]; simp [varthetaStar_self_toPath hθ]

theorem varthetaStar_length_le {θ : RightComplFn V} (hθ : IsShortRightComplMap θ) {a b c d : V}
    (p : Path a b) (q : Path a c) {u : Path b d} (h : varthetaStar θ p q = some ⟨d, u⟩) :
    u.length ≤ q.length := by
  obtain ⟨⟨d', u', v⟩, hg, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, hu⟩ := Sigma.mk.inj he; cases eq_of_heq hu
  clear h; induction q generalizing d' u' with
  | nil => obtain ⟨rfl, hu, _⟩ := sigma_prod_inj hg; cases eq_of_heq hu; simp
  | cons q₀ e ih =>
    obtain ⟨⟨_, u₀, v₀⟩, h0, h2⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨⟨d₁, u₁, v₁⟩, hs, he⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨rfl, hu, _⟩ := sigma_prod_inj (congrArg some he); cases eq_of_heq hu
    have := ih _ _ _ h0; have := varthetaStep_length_le_one hθ v₀ e hs
    rw [Path.length_comp, Path.length_cons]; lia

theorem varthetaStar_quotient_map_comp {R : HomRel (Paths V)} {θ : RightComplFn V}
    (hR : IsShortRightComplemented R θ) {a b c d : V} (p : Path a b) (q : Path a c)
    {u : Path b d} {v : Path c d} (hp : varthetaStar θ p q = some ⟨d, u⟩)
    (hq : varthetaStar θ q p = some ⟨d, v⟩) :
    (Quotient.functor R).map
        ((p.comp u : Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d) =
      (Quotient.functor R).map
        ((q.comp v : Path a d) : (Paths.of V).obj a ⟶ (Paths.of V).obj d) := by
  have hatom : ∀ {a' b' c' d' : V} (x : a' ⟶ b') (w' : Path a' c') {u' : Path b' d'}
      {v' : Path c' d'}, varthetaAtom θ x w' = some ⟨d', u', v'⟩ →
      qMap R (x.toPath.comp u') = qMap R (w'.comp v') := fun {a' b' c' d'} x w' u' v' ha ↦ by
    cases w' with
    | nil =>
      obtain ⟨rfl, hu, hv⟩ := sigma_prod_inj ha; cases eq_of_heq hu; cases eq_of_heq hv
      rw [Path.comp_nil, Path.nil_comp]
    | cons w₀ y => cases w₀ with | cons _ _ => simp [varthetaAtom] at ha | nil =>
      obtain ⟨hx, hy⟩ := (varthetaAtom_toPath_iff θ x y u' v').mp ha
      by_cases hxy : Quiver.Star.mk x = Quiver.Star.mk y
      · obtain rfl : b' = c' := congrArg Sigma.fst hxy
        obtain rfl : x = y := eq_of_heq (Sigma.mk.inj hxy).2; rw [hR.1.2.2.1 x] at hx hy
        obtain ⟨rfl, hu⟩ := Sigma.mk.inj (Option.some.inj hx); cases eq_of_heq hu
        cases sigma_path_inj hy; rfl
      · exact ((hR.1.2.2.2.2 x y u' v' hxy).mpr ⟨hx, hy⟩).elim (Quotient.sound R)
          fun hr ↦ (Quotient.sound R hr).symm
  have hstep : ∀ {c₀ d₀ c' d' : V} (v' : Path c₀ d₀) (e : c₀ ⟶ c') {u' : Path d₀ d'}
      {w' : Path c' d'}, varthetaStep θ v' e = some ⟨d', u', w'⟩ →
      qMap R (v'.comp u') = qMap R (e.toPath.comp w') := fun {c₀ d₀ c' d'} v' e u' w' hs ↦ by
    induction v' generalizing d' w' with
    | nil =>
      obtain ⟨rfl, hu, hv⟩ := sigma_prod_inj hs; cases eq_of_heq hu; cases eq_of_heq hv
      rw [Path.nil_comp, Path.comp_nil]
    | cons v₀ x ih =>
      obtain ⟨⟨_, w₀, w₁⟩, hs', h2⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨⟨_, u₁, w₂⟩, ha, he⟩ := Option.map_eq_some_iff.mp h2
      obtain ⟨rfl, hu, hv⟩ := sigma_prod_inj (congrArg some he); cases eq_of_heq hu
      cases eq_of_heq hv
      rw [← Path.comp_toPath_eq_cons, Path.comp_assoc v₀ x.toPath u₁, qMap_comp, hatom x w₀ ha,
        ← qMap_comp, ← Path.comp_assoc v₀ w₀ w₂, qMap_comp, ih w₀ w₁ hs', ← qMap_comp,
        Path.comp_assoc e.toPath w₁ w₂]
  have hg := (varthetaGrid_eq_some_iff hR.toIsShortRightComplMap p q u v).mpr ⟨hp, hq⟩
  change qMap R (p.comp u) = qMap R (q.comp v); clear hp hq; revert d u v; induction q with
  | nil =>
    intro d u v hg; obtain ⟨rfl, hu, hv⟩ := sigma_prod_inj hg; cases eq_of_heq hu
    cases eq_of_heq hv; rw [Path.comp_nil, Path.nil_comp]
  | cons q₀ e ih =>
    intro d u v hg; obtain ⟨⟨_, u₀, v₀⟩, h0, h2⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨⟨_, u₁, v₁⟩, hs, he⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨rfl, hu, hv⟩ := sigma_prod_inj (congrArg some he); cases eq_of_heq hu
    cases eq_of_heq hv; rw [← Path.comp_toPath_eq_cons, ← Path.comp_assoc p u₀ u₁,
      Path.comp_assoc q₀ e.toPath v₁, qMap_comp, ih h0, ← qMap_comp, Path.comp_assoc q₀ v₀ u₁,
      qMap_comp, hstep v₀ e hs, ← qMap_comp]

/-- Uniqueness of the partial extension `varthetaStar θ`. -/
theorem varthetaStar_eq_of_spec {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    (F : ∀ ⦃a b c : V⦄, Path a b → Path a c → Option (Σ d : V, Path b d))
    (hF_arrows : ∀ ⦃a b c : V⦄ (x : a ⟶ b) (y : a ⟶ c), F x.toPath y.toPath = θ x y)
    (hF_nil_left : ∀ ⦃a c : V⦄ (q : Path a c), F (.nil : Path a a) q = some ⟨c, q⟩)
    (hF_nil_right : ∀ ⦃a b : V⦄ (p : Path a b), F p (.nil : Path a a) = some ⟨b, .nil⟩)
    (hF_comp_left : ∀ ⦃a b₁ b₂ c : V⦄ (p : Path a b₁) (q : Path b₁ b₂) (r : Path a c),
      F (p.comp q) r = (F p r).bind fun ⟨_, u₀⟩ ↦ F q u₀)
    (hF_comp_right_none : ∀ ⦃a b c d : V⦄ (p : Path a b) (q : Path a c) (r : Path c d),
      F p q = none → F p (q.comp r) = none)
    (hF_comp_right_some : ∀ ⦃a b c d e₀ : V⦄ (p : Path a b) (q : Path a c) (r : Path c d)
      {u₀ : Path b e₀} {v₀ : Path c e₀}, F p q = some ⟨e₀, u₀⟩ → F q p = some ⟨e₀, v₀⟩ →
      F p (q.comp r) = (F v₀ r).map fun ⟨e, u₁⟩ ↦ ⟨e, u₀.comp u₁⟩)
    {a b c : V} (p : Path a b) (q : Path a c) : F p q = varthetaStar θ p q := by
  have h_arrow : ∀ {a b c : V} (p : Path a b) (e : a ⟶ c),
      F p e.toPath = varthetaStar θ p e.toPath := fun p e ↦ by
    induction p with | nil => simp [hF_nil_left] | cons p₀ x ih =>
      rw [← Path.comp_toPath_eq_cons, hF_comp_left, varthetaStar_comp_left hθ, ih]
      rcases hs : varthetaStar θ p₀ e.toPath with _ | ⟨_, u₀⟩; · rfl
      have hu₀ := varthetaStar_length_le hθ p₀ e.toPath hs; dsimp only [Option.bind_some]
      cases u₀ with | nil => simp [hF_nil_right] | cons u₀' y => cases u₀' with
        | nil =>
          have hy : (Path.nil.cons y : Path _ _) = y.toPath := rfl
          rw [hy, hF_arrows, varthetaStar_toPath_toPath hθ.2.1]
        | cons _ _ => simp [Path.length] at hu₀
  suffices h : ∀ (n : ℕ) ⦃a b c : V⦄ (p : Path a b) (q : Path a c),
      p.length + q.length ≤ n → F p q = varthetaStar θ p q from h _ p q le_rfl
  intro n; induction n with
  | zero => intro _ _ _ _ q hlen; cases q with
    | nil => rw [hF_nil_right, varthetaStar_nil_right] | cons => simp at hlen
  | succ n ih => intro _ _ _ p q hlen; cases q with
    | nil => rw [hF_nil_right, varthetaStar_nil_right]
    | cons q₀ e =>
      have hl : p.length + q₀.length ≤ n := by rw [Path.length_cons] at hlen; omega
      have h1 := ih p q₀ hl; have h2 := ih q₀ p (by omega); rw [← Path.comp_toPath_eq_cons]
      rcases hpq : varthetaStar θ p q₀ with _ | ⟨_, _⟩
      · rw [hF_comp_right_none p q₀ e.toPath (h1.trans hpq),
          varthetaStar_comp_right_eq_none θ p q₀ e.toPath hpq]
      · obtain ⟨v₀, hv₀⟩ := varthetaStar_symm_some hθ hpq
        rw [hF_comp_right_some p q₀ e.toPath (h1.trans hpq) (h2.trans hv₀),
          varthetaStar_comp_right_eq_some hθ p q₀ e.toPath hpq hv₀, h_arrow v₀ e]
end VarthetaExtension

/-! ### Section 3: Triple Extension `varthetaStar3` and the Sharp `ϑ`-Cube Condition -/

section SharpCube
variable {V : Type u} [Quiver.{v} V]

/-- Triple partial extension `ϑ*₃(p, q, r) := ϑ*(ϑ*(p, q), ϑ*(p, r))`. -/
noncomputable def varthetaStar3 (θ : RightComplFn V) {a b c d : V}
    (p : Path a b) (q : Path a c) (r : Path a d) : Option (Σ e₁ e : V, Path e₁ e) :=
  (varthetaStar θ p q).bind fun ⟨e₁, u⟩ ↦
    (varthetaStar θ p r).bind fun ⟨_, v⟩ ↦ (varthetaStar θ u v).map fun ⟨e, w⟩ ↦ ⟨e₁, e, w⟩

theorem varthetaStar3_def (θ : RightComplFn V) {a b c d : V} (p : Path a b) (q : Path a c)
    (r : Path a d) : varthetaStar3 θ p q r = (varthetaStar θ p q).bind fun ⟨e₁, u⟩ ↦
      (varthetaStar θ p r).bind fun ⟨_, v⟩ ↦ (varthetaStar θ u v).map fun ⟨e, w⟩ ↦ ⟨e₁, e, w⟩ := rfl

theorem varthetaStar3_eq_some_iff {θ : RightComplFn V} {a b c d e₁ e : V}
    {p : Path a b} {q : Path a c} {r : Path a d} {w : Path e₁ e} :
    varthetaStar3 θ p q r = some ⟨e₁, e, w⟩ ↔ ∃ (e₂ : V) (u : Path b e₁) (v : Path b e₂),
      varthetaStar θ p q = some ⟨e₁, u⟩ ∧ varthetaStar θ p r = some ⟨e₂, v⟩ ∧
        varthetaStar θ u v = some ⟨e, w⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, h1, h2, h3⟩ ↦ by simp [varthetaStar3, h1, h2, h3]⟩
  obtain ⟨⟨_, u⟩, hpq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨e₂, v⟩, hpr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, huv, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj he; obtain ⟨rfl, h2⟩ := Sigma.mk.inj (eq_of_heq h1)
  cases eq_of_heq h2; exact ⟨e₂, u, v, hpq, hpr, huv⟩

/-- Sharp `ϑ`-cube condition restricted to a subfamily `S` of paths. -/
def HasSharpCubeOn (θ : RightComplFn V) (S : ∀ ⦃a b : V⦄, Path a b → Prop) : Prop :=
  ∀ ⦃a b c d : V⦄ (p : Path a b) (q : Path a c) (r : Path a d),
    S p → S q → S r → varthetaStar3 θ p q r = varthetaStar3 θ q p r

@[simp, grind =] theorem hasSharpCubeOn_iff (θ : RightComplFn V)
    (S : ∀ ⦃a b : V⦄, Path a b → Prop) : HasSharpCubeOn θ S ↔
      ∀ ⦃a b c d : V⦄ (p : Path a b) (q : Path a c) (r : Path a d),
        S p → S q → S r → varthetaStar3 θ p q r = varthetaStar3 θ q p r := Iff.rfl

/-- Sharp `ϑ`-cube condition for all co-initial triples of paths. -/
def HasSharpCube (θ : RightComplFn V) : Prop := HasSharpCubeOn θ (fun _ _ _ ↦ True)

@[simp, grind =] theorem hasSharpCube_iff (θ : RightComplFn V) : HasSharpCube θ ↔ ∀ ⦃a b c d : V⦄
    (p : Path a b) (q : Path a c) (r : Path a d),
    varthetaStar3 θ p q r = varthetaStar3 θ q p r := by simp [HasSharpCube]

/-- Sharp `ϑ`-cube condition on triples of pairwise distinct co-initial arrows. -/
def HasSharpArrowCube (θ : RightComplFn V) : Prop :=
  ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (z : a ⟶ d), Quiver.Star.mk x ≠ Quiver.Star.mk y →
    Quiver.Star.mk x ≠ Quiver.Star.mk z → Quiver.Star.mk y ≠ Quiver.Star.mk z →
    varthetaStar3 θ x.toPath y.toPath z.toPath = varthetaStar3 θ y.toPath x.toPath z.toPath

@[simp, grind =] theorem hasSharpArrowCube_iff (θ : RightComplFn V) : HasSharpArrowCube θ ↔
    ∀ ⦃a b c d : V⦄ (x : a ⟶ b) (y : a ⟶ c) (z : a ⟶ d), Quiver.Star.mk x ≠ Quiver.Star.mk y →
      Quiver.Star.mk x ≠ Quiver.Star.mk z → Quiver.Star.mk y ≠ Quiver.Star.mk z →
      varthetaStar3 θ x.toPath y.toPath z.toPath =
        varthetaStar3 θ y.toPath x.toPath z.toPath := Iff.rfl

private lemma varthetaStar3_comp_left {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {a b₁ b₂ c d : V} (p₁ : Path a b₁) (p₂ : Path b₁ b₂) (q : Path a c) (r : Path a d)
    (hc₁ : varthetaStar3 θ p₁ q r = varthetaStar3 θ q p₁ r)
    (hc₂ : ∀ ⦃e₁ f₁ : V⦄ (u₁ : Path b₁ e₁) (v₁ : Path b₁ f₁),
      varthetaStar θ p₁ q = some ⟨e₁, u₁⟩ → varthetaStar θ p₁ r = some ⟨f₁, v₁⟩ →
      varthetaStar3 θ p₂ u₁ v₁ = varthetaStar3 θ u₁ p₂ v₁) :
    varthetaStar3 θ (p₁.comp p₂) q r = varthetaStar3 θ q (p₁.comp p₂) r := by
  rcases hpq : varthetaStar θ p₁ q with _ | ⟨e₁, u₁⟩
  · simp [varthetaStar3, varthetaStar_comp_left hθ, hpq,
      varthetaStar_comp_right_eq_none θ q p₁ p₂ (varthetaStar_symm_none hθ hpq)]
  · obtain ⟨_, hqp⟩ := varthetaStar_symm_some hθ hpq
    have of_none : varthetaStar3 θ p₁ q r = none → varthetaStar3 θ q (p₁.comp p₂) r = none := by
      intro hn; have hc1' : varthetaStar3 θ q p₁ r = none := hc₁ ▸ hn
      dsimp [varthetaStar3] at hc1' ⊢; rw [varthetaStar_comp_right_eq_some hθ q p₁ p₂ hqp hpq]
      rcases varthetaStar θ u₁ p₂ with _ | ⟨_, _⟩; · rfl
      rcases hqr : varthetaStar θ q r with _ | ⟨_, _⟩; · simp
      simp only [hqp, hqr, Option.bind_some] at hc1'
      simp [varthetaStar_comp_left hθ, Option.map_eq_none_iff.mp hc1']
    rcases hpr : varthetaStar θ p₁ r with _ | ⟨_, v₁⟩
    · rw [show varthetaStar3 θ (p₁.comp p₂) q r = none by
        simp [varthetaStar3, varthetaStar_comp_left hθ, hpq, hpr]]
      exact (of_none (by simp [varthetaStar3, hpq, hpr])).symm
    · rw [show varthetaStar3 θ (p₁.comp p₂) q r = varthetaStar3 θ p₂ u₁ v₁ by
        dsimp [varthetaStar3]; rw [varthetaStar_comp_left hθ, hpq, varthetaStar_comp_left hθ, hpr]
        rfl, hc₂ u₁ v₁ hpq hpr]
      rcases hu1v1 : varthetaStar θ u₁ v₁ with _ | ⟨h, α⟩
      · rw [show varthetaStar3 θ u₁ p₂ v₁ = none by simp [varthetaStar3, hu1v1]]
        exact (of_none (by simp [varthetaStar3, hpq, hpr, hu1v1])).symm
      · have hc1' : varthetaStar3 θ q p₁ r = some ⟨e₁, h, α⟩ := by
          rw [← hc₁]; simp [varthetaStar3, hpq, hpr, hu1v1]
        obtain ⟨_, _, _, hqp', hqr, hu1w⟩ := varthetaStar3_eq_some_iff.mp hc1'
        rw [hqp] at hqp'; cases sigma_path_inj hqp'
        dsimp [varthetaStar3]; rw [varthetaStar_comp_right_eq_some hθ q p₁ p₂ hqp hpq]
        rcases varthetaStar θ u₁ p₂ with _ | ⟨_, _⟩ <;>
          simp [hqr, varthetaStar_comp_left hθ, hu1w, hu1v1]

private lemma varthetaStar3_comp_r {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {a b c d₁ d₂ : V} (p : Path a b) (q : Path a c) (r₁ : Path a d₁) (r₂ : Path d₁ d₂)
    (hc_pqr : varthetaStar3 θ p q r₁ = varthetaStar3 θ q p r₁)
    (hc_prq : varthetaStar3 θ p r₁ q = varthetaStar3 θ r₁ p q)
    (hc_qrp : varthetaStar3 θ q r₁ p = varthetaStar3 θ r₁ q p)
    (hc_w : ∀ ⦃t₁ s₁ : V⦄ (w₁ : Path d₁ t₁) (w₁' : Path d₁ s₁),
      varthetaStar θ r₁ p = some ⟨t₁, w₁⟩ → varthetaStar θ r₁ q = some ⟨s₁, w₁'⟩ →
      varthetaStar3 θ w₁ w₁' r₂ = varthetaStar3 θ w₁' w₁ r₂) :
    varthetaStar3 θ p q (r₁.comp r₂) = varthetaStar3 θ q p (r₁.comp r₂) := by
  have of_none : ∀ {b' c' : V} (p' : Path a b') (q' : Path a c'),
      varthetaStar3 θ p' q' r₁ = none → varthetaStar3 θ p' q' (r₁.comp r₂) = none := by
    intro _ _ p' q' h; dsimp [varthetaStar3] at h ⊢
    rcases hpq : varthetaStar θ p' q' with _ | ⟨_, u⟩; · simp
    rcases hp1 : varthetaStar θ p' r₁ with _ | ⟨_, v₁⟩
    · simp [varthetaStar_comp_right_eq_none θ p' r₁ r₂ hp1]
    · obtain ⟨w₁, hw₁⟩ := varthetaStar_symm_some hθ hp1; simp only [hpq, hp1, Option.bind_some] at h
      rw [varthetaStar_comp_right_eq_some hθ p' r₁ r₂ hp1 hw₁]
      rcases varthetaStar θ w₁ r₂ with _ | ⟨_, z⟩; · simp
      simp [varthetaStar_comp_right_eq_none θ u v₁ z (Option.map_eq_none_iff.mp h)]
  rcases h3 : varthetaStar3 θ p q r₁ with _ | ⟨e₁, e', α⟩
  · rw [of_none p q h3, of_none q p (hc_pqr ▸ h3)]
  · obtain ⟨t₁, u, v₁, hpq, hp1, huv⟩ := varthetaStar3_eq_some_iff.mp h3
    obtain ⟨s₁, u', v₁', hqp, hq1, hu'v'⟩ := varthetaStar3_eq_some_iff.mp (hc_pqr ▸ h3)
    obtain ⟨w₁, hw₁⟩ := varthetaStar_symm_some hθ hp1
    obtain ⟨w₁', hw₁'⟩ := varthetaStar_symm_some hθ hq1
    obtain ⟨β, hvu⟩ := varthetaStar_symm_some hθ huv
    obtain ⟨β', hv'u'⟩ := varthetaStar_symm_some hθ hu'v'
    have mk_ww : ∀ {b' c' t' s' : V} {p' : Path a b'} {q' : Path a c'} {u₀ : Path b' e₁}
        {v₀ : Path b' t'} {w₀ : Path d₁ t'} {w₀' : Path d₁ s'} {β₀ : Path t' e'},
        varthetaStar3 θ p' r₁ q' = varthetaStar3 θ r₁ p' q' → varthetaStar θ p' q' = some ⟨e₁, u₀⟩ →
        varthetaStar θ p' r₁ = some ⟨t', v₀⟩ → varthetaStar θ r₁ p' = some ⟨t', w₀⟩ →
        varthetaStar θ r₁ q' = some ⟨s', w₀'⟩ → varthetaStar θ v₀ u₀ = some ⟨e', β₀⟩ →
        varthetaStar θ w₀ w₀' = some ⟨e', β₀⟩ := by
      intro _ _ t' _ p' q' _ _ _ _ β₀ hc h1 h2 h3 h4 h5
      have hr' : varthetaStar3 θ r₁ p' q' = some ⟨t', e', β₀⟩ := by
        rw [← hc]; simp [varthetaStar3, h2, h1, h5]
      obtain ⟨_, _, _, hrp, hrq, hres⟩ := varthetaStar3_eq_some_iff.mp hr'
      rw [h3] at hrp; cases sigma_path_inj hrp; rw [h4] at hrq
      obtain ⟨rfl, hb⟩ := Sigma.mk.inj (Option.some.inj hrq); cases eq_of_heq hb; exact hres
    have hww' := mk_ww hc_prq hpq hp1 hw₁ hw₁' hvu
    have hw'w := mk_ww hc_qrp hqp hq1 hw₁' hw₁ hv'u'; have hw := hc_w w₁ w₁' hw₁ hw₁'
    dsimp [varthetaStar3]; rw [hpq, hqp, varthetaStar_comp_right_eq_some hθ p r₁ r₂ hp1 hw₁,
      varthetaStar_comp_right_eq_some hθ q r₁ r₂ hq1 hw₁']; dsimp only [Option.bind_some]
    rcases hw3 : varthetaStar3 θ w₁ w₁' r₂ with _ | ⟨e₁'', e, γ⟩
    · have mkN : ∀ {b' t' s' : V} {u₀ : Path b' e₁} {v₀ : Path b' t'} {w₀ : Path d₁ t'}
          {w₀' : Path d₁ s'} {β₀ : Path t' e'}, varthetaStar θ u₀ v₀ = some ⟨e', α⟩ →
          varthetaStar θ v₀ u₀ = some ⟨e', β₀⟩ → varthetaStar θ w₀ w₀' = some ⟨e', β₀⟩ →
          varthetaStar3 θ w₀ w₀' r₂ = none → ((varthetaStar θ w₀ r₂).bind fun ⟨_, z⟩ ↦
            (varthetaStar θ u₀ (v₀.comp z)).map fun ⟨e, w⟩ ↦ ⟨e₁, e, w⟩) =
              (none : Option (Σ x y : V, Path x y)) := by
        intro _ _ _ _ _ w₀ _ _ h1 h2 h3 hn; rcases hz : varthetaStar θ w₀ r₂ with _ | ⟨_, z⟩
        · rfl
        dsimp [varthetaStar3] at hn; rw [h3, hz] at hn
        simp [varthetaStar_comp_right_eq_some hθ _ _ z h1 h2, Option.map_eq_none_iff.mp hn]
      rw [Option.bind_map, Option.bind_map]
      exact (mkN huv hvu hww' hw3).trans (mkN hu'v' hv'u' hw'w (hw ▸ hw3)).symm
    · obtain ⟨_, _, z, hww1, hw1r2, hbz⟩ := varthetaStar3_eq_some_iff.mp hw3; rw [hww'] at hww1
      obtain ⟨rfl, hw1a⟩ := Sigma.mk.inj (Option.some.inj hww1); cases eq_of_heq hw1a
      obtain ⟨_, _, z', hww2, hw1r2', hbz'⟩ := varthetaStar3_eq_some_iff.mp (hw ▸ hw3)
      rw [hw'w] at hww2; cases sigma_path_inj hww2
      simp [hw1r2, hw1r2', varthetaStar_comp_right_eq_some hθ u v₁ z huv hvu,
        varthetaStar_comp_right_eq_some hθ u' v₁' z' hu'v' hv'u', hbz, hbz']

/-- For a short right-complement map, `HasSharpArrowCube θ → HasSharpCube θ`. -/
theorem hasSharpCube_of_hasSharpArrowCube {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    (harrow : HasSharpArrowCube θ) : HasSharpCube θ := by
  have nil_l : ∀ {a c d : V} (q : Path a c) (r : Path a d),
      varthetaStar3 θ (.nil : Path a a) q r = varthetaStar3 θ q (.nil : Path a a) r := fun q r ↦ by
    simp only [varthetaStar3, varthetaStar_nil_left, varthetaStar_nil_right, Option.bind_some]
    cases varthetaStar θ q r <;> simp
  have nil_r : ∀ {a b c : V} (p : Path a b) (q : Path a c),
      varthetaStar3 θ p q (.nil : Path a a) = varthetaStar3 θ q p (.nil : Path a a) := fun p q ↦ by
    dsimp [varthetaStar3]; rcases hpq : varthetaStar θ p q with _ | ⟨_, _⟩
    · simp [varthetaStar_symm_none hθ hpq]
    · obtain ⟨_, hqp⟩ := varthetaStar_symm_some hθ hpq; simp [hqp]
  have arrow_step : ∀ {a b c d : V} (x : a ⟶ b) (y : a ⟶ c) (z : a ⟶ d),
      varthetaStar3 θ x.toPath y.toPath z.toPath =
        varthetaStar3 θ y.toPath x.toPath z.toPath := fun {a b c d} x y z ↦ by
    have sp : ∀ {b' c' : V} (u : a ⟶ b') (v : a ⟶ c'),
        varthetaStar3 θ u.toPath v.toPath u.toPath =
          varthetaStar3 θ v.toPath u.toPath u.toPath := fun u v ↦ by
      dsimp [varthetaStar3]; rcases huv : varthetaStar θ u.toPath v.toPath with _ | ⟨_, _⟩
      · simp [varthetaStar_symm_none hθ huv]
      · obtain ⟨_, hvu⟩ := varthetaStar_symm_some hθ huv
        simp [hvu, varthetaStar_self_toPath hθ, varthetaStar_self hθ]
    by_cases hxy : Quiver.Star.mk x = Quiver.Star.mk y
    · obtain rfl : b = c := congrArg Sigma.fst hxy
      obtain rfl : x = y := eq_of_heq (Sigma.mk.inj hxy).2; rfl
    · by_cases hxz : Quiver.Star.mk x = Quiver.Star.mk z
      · obtain rfl : b = d := congrArg Sigma.fst hxz
        obtain rfl : x = z := eq_of_heq (Sigma.mk.inj hxz).2; exact sp x y
      · by_cases hyz : Quiver.Star.mk y = Quiver.Star.mk z
        · obtain rfl : c = d := congrArg Sigma.fst hyz
          obtain rfl : y = z := eq_of_heq (Sigma.mk.inj hyz).2; exact (sp y x).symm
        · exact harrow x y z hxy hxz hyz
  rw [hasSharpCube_iff]
  suffices h : ∀ (n : ℕ) ⦃a b c d : V⦄ (p : Path a b) (q : Path a c) (r : Path a d),
      p.length + q.length + r.length ≤ n → varthetaStar3 θ p q r = varthetaStar3 θ q p r from
    fun _ _ _ _ p q r ↦ h _ p q r le_rfl
  intro n; induction n with
  | zero => intro _ _ _ _ p q r hlen; cases p with
    | nil => exact nil_l q r | cons => simp at hlen
  | succ n ih => intro _ _ _ _ p q r hlen; cases p with | nil => exact nil_l q r | cons p₁ x =>
    cases q with | nil => exact (nil_l (p₁.cons x) r).symm | cons q₁ y =>
      cases r with | nil => exact nil_r (p₁.cons x) (q₁.cons y) | cons r₁ z =>
        have bnd : ∀ {a' b' c' d' e₁ f₁ : V} (s : Path a' b') (t₁ : Path a' c') (t₂ : Path a' d')
            {u₁ : Path b' e₁} {v₁ : Path b' f₁}, 1 ≤ s.length → s.length + t₁.length + t₂.length ≤ n
            → varthetaStar θ s t₁ = some ⟨e₁, u₁⟩ → varthetaStar θ s t₂ = some ⟨f₁, v₁⟩ →
            1 + u₁.length + v₁.length ≤ n ∧ u₁.length + v₁.length + 1 ≤ n := by
          intro _ _ _ _ _ _ s t₁ t₂ _ _ _ _ hu hv
          have := varthetaStar_length_le hθ s t₁ hu; have := varthetaStar_length_le hθ s t₂ hv
          omega
        cases p₁ with
        | cons p₂ x₀ =>
          rw [← Path.comp_toPath_eq_cons (p₂.cons x₀) x]
          exact varthetaStar3_comp_left hθ (p₂.cons x₀) x.toPath (q₁.cons y) (r₁.cons z)
            (ih _ _ _ (by simp at hlen ⊢; omega)) fun _ _ u₁ v₁ hu₁ hv₁ ↦ ih _ _ _
              ((bnd (p₂.cons x₀) (q₁.cons y) (r₁.cons z) (by simp) (by simp at hlen ⊢; omega)
                hu₁ hv₁).1)
        | nil => cases q₁ with
          | cons q₂ y₀ =>
            rw [← Path.comp_toPath_eq_cons (q₂.cons y₀) y]; symm
            exact varthetaStar3_comp_left hθ (q₂.cons y₀) y.toPath (Path.nil.cons x) (r₁.cons z)
              (ih _ _ _ (by simp at hlen ⊢; omega)) fun _ _ u₁ v₁ hu₁ hv₁ ↦ ih _ _ _
                ((bnd (q₂.cons y₀) (Path.nil.cons x) (r₁.cons z) (by simp)
                  (by simp at hlen ⊢; omega) hu₁ hv₁).1)
          | nil => cases r₁ with
            | nil => exact arrow_step x y z
            | cons r₂ z₀ =>
              rw [← Path.comp_toPath_eq_cons (r₂.cons z₀) z]
              exact varthetaStar3_comp_r hθ (Path.nil.cons x) (Path.nil.cons y) (r₂.cons z₀)
                z.toPath (ih _ _ _ (by simp at hlen ⊢; omega))
                (ih _ _ _ (by simp at hlen ⊢; omega)) (ih _ _ _ (by simp at hlen ⊢; omega))
                fun _ _ w₁ w₁' hw₁ hw₁' ↦ ih _ _ _
                  ((bnd (r₂.cons z₀) (Path.nil.cons x) (Path.nil.cons y) (by simp)
                    (by simp at hlen ⊢; omega) hw₁ hw₁').2)
end SharpCube

/-! ### Section 4: Cancellativity, Divisibility, and Conditional Right-LCMs -/

section QuotientLcms
variable {V : Type u} [Quiver.{v} V]

private lemma thetaEqv_comp_left {θ : RightComplFn V} (hθ : IsShortRightComplMap θ)
    {a b c : V} (r : Path a b) (p q : Path b c) :
    (varthetaStar θ (r.comp p) (r.comp q) = some ⟨c, .nil⟩ ∧
      varthetaStar θ (r.comp q) (r.comp p) = some ⟨c, .nil⟩) ↔
    (varthetaStar θ p q = some ⟨c, .nil⟩ ∧ varthetaStar θ q p = some ⟨c, .nil⟩) := by
  have hpref : ∀ {c₁ c₂ : V} (s : Path b c₁) (t : Path b c₂),
      varthetaStar θ (r.comp s) (r.comp t) = varthetaStar θ s t := fun s t ↦ by
    rw [varthetaStar_comp_left hθ, varthetaStar_comp_right_eq_some hθ r r t
      (varthetaStar_self hθ r) (varthetaStar_self hθ r)]
    simp [Path.nil_comp]
  simp [hpref]

/-- Equivalence of paths in `Quotient R` is characterized by `ϑ*(p, q) = ε` and `ϑ*(q, p) = ε`. -/
theorem quotient_map_eq_iff_varthetaStar {R : HomRel (Paths V)} {θ : RightComplFn V}
    (hR : IsShortRightComplemented R θ) (hcube : HasSharpArrowCube θ) {a b : V} (p q : Path a b) :
    (Quotient.functor R).map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) =
        (Quotient.functor R).map (q : (Paths.of V).obj a ⟶ (Paths.of V).obj b) ↔
      varthetaStar θ p q = some ⟨b, .nil⟩ ∧ varthetaStar θ q p = some ⟨b, .nil⟩ := by
  have hθ := hR.toIsShortRightComplMap; have hC := hasSharpCube_of_hasSharpArrowCube hθ hcube
  refine ⟨fun heq ↦ ?_, fun ⟨hp, hq⟩ ↦ by
    have hm := varthetaStar_quotient_map_comp hR p q hp hq
    rwa [Path.comp_nil, Path.comp_nil] at hm⟩
  have heqv := (Quotient.functor_homRel_eq_compClosure_eqvGen R
    (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b) q).mp heq
  clear heq; induction heqv with
  | refl u => exact ⟨varthetaStar_self hθ u, varthetaStar_self hθ u⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    have tr : ∀ {x y z : Path a b}, varthetaStar θ x y = some ⟨b, .nil⟩ →
        varthetaStar θ y x = some ⟨b, .nil⟩ → varthetaStar θ y z = some ⟨b, .nil⟩ →
        varthetaStar θ x z = some ⟨b, .nil⟩ := fun {x y z} hxy hyx hyz ↦ by
      have h3 : varthetaStar3 θ y x z = some ⟨b, b, .nil⟩ := by simp [varthetaStar3, hyx, hyz]
      rw [← (hasSharpCube_iff θ).mp hC x y z] at h3
      obtain ⟨_, _, _, hxy', hxz', huv⟩ := varthetaStar3_eq_some_iff.mp h3
      rw [hxy] at hxy'; cases sigma_path_inj hxy'; rw [varthetaStar_nil_left] at huv
      obtain ⟨rfl, hv⟩ := Sigma.mk.inj (Option.some.inj huv); cases eq_of_heq hv; exact hxz'
    exact ⟨tr ih₁.1 ih₁.2 ih₂.1, tr ih₂.2 ih₂.1 ih₁.2⟩
  | rel _ _ huv =>
    rcases huv with ⟨a', b', f, m₁, m₂, g, hrel⟩
    let a₀ : V := a'; let b₀ : V := b'; let f' : Path a a₀ := f; let g' : Path b₀ b := g
    let m₁' : Path a₀ b₀ := m₁; let m₂' : Path a₀ b₀ := m₂
    have hm : varthetaStar θ m₁' m₂' = some ⟨b₀, .nil⟩ ∧
        varthetaStar θ m₂' m₁' = some ⟨b₀, .nil⟩ := by
      rcases hR.1.rel_cases m₁' m₂' hrel with ⟨hp0, hq0⟩ | ⟨_, _, x, y, u, v, _, rfl, rfl, hx, hy⟩
      · have hnil : ∀ {x y : V} (s t : Path x y), s.length = 0 → t.length = 0 →
            varthetaStar θ s t = some ⟨y, .nil⟩ ∧ varthetaStar θ t s = some ⟨y, .nil⟩ := by
          intro _ _ s t hs ht; cases s with | cons _ _ => exact absurd hs (by simp) | nil =>
            cases t with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => exact absurd ht (by simp)
        exact hnil m₁' m₂' hp0 hq0
      · have step : ∀ {c' d' e' : V} (x' : a₀ ⟶ c') (y' : a₀ ⟶ d') (u' : Path c' e')
            (v' : Path d' e'), θ x' y' = some ⟨e', u'⟩ → θ y' x' = some ⟨e', v'⟩ →
            varthetaStar θ (x'.toPath.comp u') (y'.toPath.comp v') = some ⟨e', .nil⟩ :=
          fun x' y' u' v' hx' hy' ↦ by
            rw [← varthetaStar_toPath_toPath hR.1.2.2.2.1] at hx' hy'
            rw [varthetaStar_comp_left hθ, varthetaStar_comp_right_eq_some hθ x'.toPath
              y'.toPath v' hx' hy', varthetaStar_self hθ]
            simp [Path.comp_nil, varthetaStar_self hθ]
        exact ⟨step x y u v hx hy, step y x v u hy hx⟩
    have hcr : ∀ {x y : Path a₀ b₀}, varthetaStar θ x y = some ⟨b₀, .nil⟩ →
        varthetaStar θ y x = some ⟨b₀, .nil⟩ →
        varthetaStar θ (x.comp g') (y.comp g') = some ⟨b, .nil⟩ := fun h1 h2 ↦ by
      rw [varthetaStar_comp_left hθ, varthetaStar_comp_right_eq_some hθ _ _ g' h1 h2,
        varthetaStar_nil_left]; simp [Path.nil_comp, varthetaStar_self hθ]
    exact (thetaEqv_comp_left hθ f' _ _).mpr ⟨hcr hm.1 hm.2, hcr hm.2 hm.1⟩

/-- Left-divisibility in `Quotient R` is characterized by `ϑ*(q, p) = some ⟨c, .nil⟩`. -/
theorem leftDiv_quotient_iff_varthetaStar {R : HomRel (Paths V)} {θ : RightComplFn V}
    (hR : IsShortRightComplemented R θ) (hcube : HasSharpArrowCube θ)
    {a b c : V} (p : Path a b) (q : Path a c) :
    LeftDiv ((Quotient.functor R).map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b))
        ((Quotient.functor R).map (q : (Paths.of V).obj a ⟶ (Paths.of V).obj c)) ↔
      varthetaStar θ q p = some ⟨c, .nil⟩ := by
  have hθ := hR.toIsShortRightComplMap; constructor
  · rintro ⟨h, hh⟩; obtain ⟨w, rfl⟩ := (Quotient.functor R).map_surjective h
    change qMap R p ≫ qMap R w = qMap R q at hh; rw [← qMap_comp R p w] at hh
    have hqp := ((quotient_map_eq_iff_varthetaStar hR hcube (p.comp w) q).mp hh).2
    rcases hq0 : varthetaStar θ q p with _ | ⟨_, v₀⟩
    · rw [varthetaStar_comp_right_eq_none θ q p w hq0] at hqp; simp at hqp
    · obtain ⟨u₀, hp0⟩ := varthetaStar_symm_some hθ hq0
      rw [varthetaStar_comp_right_eq_some hθ q p w hq0 hp0] at hqp
      obtain ⟨⟨_, _⟩, _, he⟩ := Option.map_eq_some_iff.mp hqp; obtain ⟨rfl, hc⟩ := Sigma.mk.inj he
      have lv0 : v₀.length = 0 := by
        have := congrArg Path.length (eq_of_heq hc); simp at this; omega
      cases v₀ with | nil => rfl | cons => simp at lv0
  · intro hqp; obtain ⟨w, hpq⟩ := varthetaStar_symm_some hθ hqp
    have hm : qMap R (p.comp w) = qMap R (q.comp .nil) :=
      varthetaStar_quotient_map_comp hR p q hpq hqp
    rw [Path.comp_nil] at hm
    exact ⟨qMap R w, by change qMap R p ≫ qMap R w = qMap R q; rw [← qMap_comp R p w, hm]⟩

/-- Right-complemented presentations yield quotients with no nontrivial isomorphisms. -/
theorem hasNoNontrivialIso_quotient_of_isRightComplemented {R : HomRel (Paths V)}
    {θ : RightComplFn V} (hR : IsRightComplemented R θ) : HasNoNontrivialIso (Quotient R) :=
  hasNoNontrivialIso_quotient_of_hasNoEpsRel hR.hasNoEpsRel

/-- Short right-complemented presentations with sharp arrow-cube are left-cancellative. -/
theorem isLeftCancellative_quotient_of_isShortRightComplemented {R : HomRel (Paths V)}
    {θ : RightComplFn V} (hR : IsShortRightComplemented R θ) (hcube : HasSharpArrowCube θ) :
    IsLeftCancellative (Quotient R) where
  cancel_left := fun ⟨_⟩ ⟨_⟩ ⟨_⟩ f g₁ g₂ eq ↦ by
    obtain ⟨r, rfl⟩ := (Quotient.functor R).map_surjective f
    obtain ⟨p, rfl⟩ := (Quotient.functor R).map_surjective g₁
    obtain ⟨q, rfl⟩ := (Quotient.functor R).map_surjective g₂
    change qMap R r ≫ qMap R p = qMap R r ≫ qMap R q at eq
    rw [← qMap_comp R r p, ← qMap_comp R r q] at eq
    exact (quotient_map_eq_iff_varthetaStar hR hcube p q).mpr
      ((thetaEqv_comp_left hR.toIsShortRightComplMap r p q).mp
        ((quotient_map_eq_iff_varthetaStar hR hcube (r.comp p) (r.comp q)).mp eq))

/-- Whenever `ϑ*(p, q) = some ⟨d, u⟩`, `[u]` is the categorical right complement `[p] \ᵣ [q]`. -/
theorem isRightCompl_quotient_of_varthetaStar {R : HomRel (Paths V)} {θ : RightComplFn V}
    (hR : IsShortRightComplemented R θ) (hcube : HasSharpArrowCube θ)
    {a b c d : V} (p : Path a b) (q : Path a c) {u : Path b d}
    (hp : varthetaStar θ p q = some ⟨d, u⟩) :
    IsRightCompl ((Quotient.functor R).map (p : (Paths.of V).obj a ⟶ (Paths.of V).obj b))
      ((Quotient.functor R).map (q : (Paths.of V).obj a ⟶ (Paths.of V).obj c))
      ((Quotient.functor R).map (u : (Paths.of V).obj b ⟶ (Paths.of V).obj d)) := by
  have hθ := hR.toIsShortRightComplMap; have hC := hasSharpCube_of_hasSharpArrowCube hθ hcube
  obtain ⟨v, hq⟩ := varthetaStar_symm_some hθ hp; rw [isRightCompl_iff, isRightLcm_iff]
  refine ⟨⟨leftDiv_comp_right _ _, ?_⟩, fun ⟨d'⟩ m' hm' ↦ ?_⟩
  · change LeftDiv (qMap R q) (qMap R p ≫ qMap R u)
    have hm : qMap R (p.comp u) = qMap R (q.comp v) :=
      varthetaStar_quotient_map_comp hR p q hp hq
    rw [← qMap_comp R p u, hm, qMap_comp R q v]
    exact leftDiv_comp_right _ _
  · let d'' : V := d'; obtain ⟨m₀, rfl⟩ := (Quotient.functor R).map_surjective m'
    let m : Path a d'' := m₀
    have hmp := (leftDiv_quotient_iff_varthetaStar hR hcube p m).mp hm'.1
    have hmq := (leftDiv_quotient_iff_varthetaStar hR hcube q m).mp hm'.2
    obtain ⟨_, hpm⟩ := varthetaStar_symm_some hθ hmp
    have h3 : varthetaStar3 θ m p q = some ⟨d'', d'', .nil⟩ :=
      varthetaStar3_eq_some_iff.mpr ⟨d'', .nil, .nil, hmp, hmq, rfl⟩
    rw [← (hasSharpCube_iff θ).mp hC p m q] at h3
    obtain ⟨_, _, _, hpm', hpq', hu1v1⟩ := varthetaStar3_eq_some_iff.mp h3
    rw [hpm] at hpm'; cases sigma_path_inj hpm'
    rw [hp] at hpq'
    obtain ⟨rfl, hv1⟩ := Sigma.mk.inj (Option.some.inj hpq'); cases eq_of_heq hv1
    change LeftDiv (qMap R p ≫ qMap R u) (qMap R m)
    rw [← qMap_comp R p u]
    exact (leftDiv_quotient_iff_varthetaStar hR hcube (p.comp u) m).mpr (by
      rw [varthetaStar_comp_right_eq_some hθ m p u hmp hpm, hu1v1]; rfl)

/-- Short right-complemented presentations with sharp arrow-cube have conditional right-lcms. -/
theorem hasCondRightLcms_quotient_of_isShortRightComplemented {R : HomRel (Paths V)}
    {θ : RightComplFn V} (hR : IsShortRightComplemented R θ) (hcube : HasSharpArrowCube θ) :
    HasCondRightLcms (Quotient R) where
  exists_isRightLcm := fun ⟨_⟩ ⟨_⟩ ⟨_⟩ ⟨d'⟩ f g m hm ↦ by
    let d'' : V := d'; obtain ⟨p, rfl⟩ := (Quotient.functor R).map_surjective f
    obtain ⟨q, rfl⟩ := (Quotient.functor R).map_surjective g
    obtain ⟨m₀, rfl⟩ := (Quotient.functor R).map_surjective m
    have hC := hasSharpCube_of_hasSharpArrowCube hR.toIsShortRightComplMap hcube
    have h3 : varthetaStar3 θ m₀ p q = some ⟨d'', d'', .nil⟩ :=
      varthetaStar3_eq_some_iff.mpr ⟨d'', .nil, .nil,
        (leftDiv_quotient_iff_varthetaStar hR hcube p m₀).mp hm.1,
        (leftDiv_quotient_iff_varthetaStar hR hcube q m₀).mp hm.2, rfl⟩
    rw [← (hasSharpCube_iff θ).mp hC p m₀ q] at h3
    obtain ⟨_, _, _, _, hpq, _⟩ := varthetaStar3_eq_some_iff.mp h3
    exact ⟨_, _, (isRightCompl_iff _ _ _).mp
      (isRightCompl_quotient_of_varthetaStar hR hcube p q hpq)⟩

/-- Short right-complemented presentations with sharp arrow-cube have unique cond. right-lcms. -/
theorem hasUniqueCondRightLcms_quotient_of_isShortRightComplemented {R : HomRel (Paths V)}
    {θ : RightComplFn V} (hR : IsShortRightComplemented R θ) (hcube : HasSharpArrowCube θ) :
    HasUniqueCondRightLcms (Quotient R) := by
  have := isLeftCancellative_quotient_of_isShortRightComplemented hR hcube
  exact hasUniqueCondRightLcms_iff_hasCondRightLcms_and_hasNoNontrivialIso.mpr
    ⟨hasCondRightLcms_quotient_of_isShortRightComplemented hR hcube,
      hasNoNontrivialIso_quotient_of_isRightComplemented hR.1⟩
end QuotientLcms

/-! ### Section 5: Positive and Negative Witnesses -/

section Witnesses
/-- Positive free witness on `Codiscrete Bool` with empty relation `⊥`. -/
theorem witness_free_codiscrete_bool_complemented :
    ∃ (R : HomRel (Paths (Codiscrete Bool))) (θ : RightComplFn (Codiscrete Bool)),
      Nontrivial (Quotient R) ∧ IsShortRightComplemented R θ ∧ HasSharpArrowCube θ ∧
        IsLeftCancellative (Quotient R) ∧ HasNoNontrivialIso (Quotient R) ∧
        HasUniqueCondRightLcms (Quotient R) := by
  classical
  let R : HomRel (Paths (Codiscrete Bool)) := fun {_ _} _ _ ↦ False
  let θ : RightComplFn (Codiscrete Bool) := fun {_ b _} x y ↦
    if Quiver.Star.mk x = Quiver.Star.mk y then some ⟨b, .nil⟩ else none
  have hR : IsShortRightComplemented R θ := by
    refine ⟨⟨fun _ _ _ _ h ↦ h.elim, fun _ _ _ _ _ _ h ↦ h.elim,
      fun _ _ x ↦ by dsimp [θ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h],
      fun _ b c x y ↦ ?_, fun _ _ _ _ x y _ _ hne ↦ ?_⟩, fun _ _ _ _ x y _ hu hne ↦ ?_⟩
    · dsimp [θ]; by_cases h1 : Quiver.Star.mk x = Quiver.Star.mk y
      · obtain rfl : b = c := congrArg Sigma.fst h1
        rw [ite_eq_left_iff.mpr (absurd h1 ·), ite_eq_left_iff.mpr (absurd h1.symm ·)]
      · rw [ite_eq_right_iff.mpr (absurd · h1), ite_eq_right_iff.mpr (absurd · (Ne.symm h1))]; rfl
    · dsimp [R, θ]
      rw [ite_eq_right_iff.mpr (absurd · hne), ite_eq_right_iff.mpr (absurd · (Ne.symm hne))]
      exact ⟨fun h ↦ h.elim False.elim False.elim, fun h ↦ by cases h.1⟩
    · dsimp [θ] at hu; rw [ite_eq_right_iff.mpr (absurd · hne)] at hu; cases hu
  have hcube : HasSharpArrowCube θ := fun a _ _ _ x y _ hxy _ _ ↦ by
    have hs : ∀ {b' c' : Codiscrete Bool} (u : a ⟶ b') (v : a ⟶ c'), Quiver.Star.mk u ≠
        Quiver.Star.mk v → varthetaStar θ u.toPath v.toPath = none := fun u v huv ↦
      (varthetaStar_toPath_toPath hR.1.2.2.2.1 u v).trans (ite_eq_right_iff.mpr (absurd · huv))
    simp [varthetaStar3, hs x y hxy, hs y x hxy.symm]
  exact ⟨R, θ, ⟨⟨(Quotient.functor R).obj ⟨false⟩, (Quotient.functor R).obj ⟨true⟩,
      fun h ↦ Bool.false_ne_true (congrArg (·.as.as) h)⟩⟩,
    hR, hcube, isLeftCancellative_quotient_of_isShortRightComplemented hR hcube,
    hasNoNontrivialIso_quotient_of_isRightComplemented hR.1,
    hasUniqueCondRightLcms_quotient_of_isShortRightComplemented hR hcube⟩

private abbrev Z3Cat := SingleObj (Multiplicative (ZMod 3))

private abbrev z3Obj : Z3Cat := SingleObj.star (Multiplicative (ZMod 3))

private abbrev z3Hom (i : ZMod 3) : z3Obj ⟶ z3Obj := Multiplicative.ofAdd i

private lemma z3_eq (a : Z3Cat) : a = z3Obj := Subsingleton.elim a z3Obj

private def z3Theta (val : ZMod 3 → ZMod 3 → Option (ZMod 3)) : RightComplFn Z3Cat :=
  fun {_ b _} x y ↦ if Multiplicative.toAdd x = Multiplicative.toAdd y then some ⟨b, .nil⟩
    else (val (Multiplicative.toAdd x) (Multiplicative.toAdd y)).map fun k ↦
      ⟨z3Obj, ((z3Hom k).toPath : Path z3Obj z3Obj).cast (z3_eq b) rfl⟩

private lemma z3Theta_eq (val : ZMod 3 → ZMod 3 → Option (ZMod 3)) (x y : z3Obj ⟶ z3Obj) :
    z3Theta val x y = if Multiplicative.toAdd x = Multiplicative.toAdd y then some ⟨z3Obj, .nil⟩
      else (val (Multiplicative.toAdd x) (Multiplicative.toAdd y)).map
        fun k ↦ ⟨z3Obj, (z3Hom k).toPath⟩ := rfl

private lemma z3_isShortRightComplemented (R : HomRel (Paths Z3Cat))
    (val : ZMod 3 → ZMod 3 → Option (ZMod 3)) (hnoeps : HasNoEpsRel R)
    (hlen : ∀ ⦃p q : Path z3Obj z3Obj⦄,
      R (p : (Paths.of Z3Cat).obj z3Obj ⟶ _) q → p.length = 2 ∧ q.length = 2)
    (hsame : ∀ i j k l : ZMod 3,
      R ((z3Hom i).toPath.comp (z3Hom k).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
        ((z3Hom j).toPath.comp (z3Hom l).toPath) → i ≠ j)
    (hsymm : ∀ i j : ZMod 3,
      (val i j).map (fun _ : ZMod 3 ↦ z3Obj) = (val j i).map (fun _ : ZMod 3 ↦ z3Obj))
    (hrel : ∀ i j k l : ZMod 3, i ≠ j →
      ((R ((z3Hom i).toPath.comp (z3Hom k).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
          ((z3Hom j).toPath.comp (z3Hom l).toPath) ∨
        R ((z3Hom j).toPath.comp (z3Hom l).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
          ((z3Hom i).toPath.comp (z3Hom k).toPath)) ↔ val i j = some k ∧ val j i = some l)) :
    IsShortRightComplemented R (z3Theta val) := by
  have len1 : ∀ {x : z3Obj ⟶ z3Obj} {u : Path z3Obj z3Obj}, (x.toPath.comp u).length = 2 →
      ∃ k : ZMod 3, u = (z3Hom k).toPath := fun {x u} h ↦ by
    cases u with | nil => simp at h | cons u₀ z => cases u₀ with
      | nil => exact ⟨Multiplicative.toAdd z, rfl⟩
      | cons _ _ => simp [Path.length_comp] at h
  refine ⟨⟨hnoeps, fun a b d x u v h ↦ ?_, fun a b x ↦ ?_, fun a b c x y ↦ ?_,
    fun a b c d x y u v hne ↦ ?_⟩, fun a b c d x y u hu hne ↦ ?_⟩
  · cases z3_eq a; cases z3_eq b; cases z3_eq d; obtain ⟨lp, lq⟩ := hlen h
    obtain ⟨k, rfl⟩ := len1 lp; obtain ⟨l, rfl⟩ := len1 lq; exact hsame _ _ k l h rfl
  · cases z3_eq a; cases z3_eq b
    rw [z3Theta_eq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · cases z3_eq a; cases z3_eq b; cases z3_eq c; rw [z3Theta_eq, z3Theta_eq]
    by_cases hxy : Multiplicative.toAdd x = Multiplicative.toAdd y
    · rw [ite_eq_left_iff.mpr (absurd hxy ·), ite_eq_left_iff.mpr (absurd hxy.symm ·)]
    · rw [ite_eq_right_iff.mpr (absurd · hxy), ite_eq_right_iff.mpr (absurd · (Ne.symm hxy))]
      simp only [Option.map_map, Function.comp_def]; exact hsymm _ _
  · cases z3_eq a; cases z3_eq b; cases z3_eq c; cases z3_eq d
    have hne' : Multiplicative.toAdd x ≠ Multiplicative.toAdd y :=
      fun h ↦ hne (by rw [Multiplicative.toAdd.injective h])
    rw [z3Theta_eq, ite_eq_right_iff.mpr (absurd · hne'), z3Theta_eq,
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
    rw [z3Theta_eq, ite_eq_right_iff.mpr (absurd · hne'), Option.map_eq_some_iff] at hu
    rcases hu with ⟨k, _, hk⟩; rw [← eq_of_heq (Sigma.mk.inj hk).2]; simp

private inductive CommThreeRel : HomRel (Paths Z3Cat) where
  | swap (x y : ZMod 3) (h : x ≠ y) :
    CommThreeRel ((z3Hom x).toPath.comp (z3Hom y).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
      ((z3Hom y).toPath.comp (z3Hom x).toPath)

/-- Positive 3-generator commuting presentation on `SingleObj (Multiplicative (ZMod 3))`. -/
theorem witness_commuting_three_gen_complemented :
    ∃ (R : HomRel (Paths (SingleObj (Multiplicative (ZMod 3)))))
      (θ : RightComplFn (SingleObj (Multiplicative (ZMod 3)))),
      Nontrivial ((Quotient.functor R).obj (SingleObj.star (Multiplicative (ZMod 3))) ⟶
          (Quotient.functor R).obj (SingleObj.star (Multiplicative (ZMod 3)))) ∧
        IsShortRightComplemented R θ ∧ HasSharpArrowCube θ ∧
        IsLeftCancellative (Quotient R) ∧ HasNoNontrivialIso (Quotient R) ∧
        HasUniqueCondRightLcms (Quotient R) := by
  let θ := z3Theta (fun _ j ↦ some j)
  have hR : IsShortRightComplemented CommThreeRel θ :=
    z3_isShortRightComplemented CommThreeRel (fun _ j ↦ some j)
      (fun _ _ _ _ h ↦ by cases h; exact Iff.rfl) (fun _ _ h ↦ by cases h; exact ⟨rfl, rfl⟩)
      (fun _ _ _ _ hr ↦ by cases hr with | swap _ _ hne' => exact hne') (fun _ _ ↦ rfl)
      (fun _ _ _ _ hne ↦ ⟨by rintro (hr | hr) <;> (cases hr; exact ⟨rfl, rfl⟩),
        fun ⟨hk, hl⟩ ↦ by cases hk; cases hl; exact Or.inl (.swap _ _ hne)⟩)
  have hcube : HasSharpArrowCube θ := fun a b c d x y z hxy hxz hyz ↦ by
    cases z3_eq a; cases z3_eq b; cases z3_eq c; cases z3_eq d
    have t : ∀ {u v : z3Obj ⟶ z3Obj}, Quiver.Star.mk u ≠ Quiver.Star.mk v →
        varthetaStar θ u.toPath v.toPath = some ⟨z3Obj, v.toPath⟩ := fun {u v} huv ↦ by
      rw [varthetaStar_toPath_toPath hR.1.2.2.2.1]; dsimp only [θ]; rw [z3Theta_eq]
      rw [ite_eq_right_iff.mpr (absurd · (fun h ↦ huv (by rw [Multiplicative.toAdd.injective h])))]
      rfl
    simp [varthetaStar3, t hxy, t hxz, t hxy.symm, t hyz]
  have hnt : Nontrivial ((Quotient.functor CommThreeRel).obj ((Paths.of Z3Cat).obj z3Obj) ⟶
      (Quotient.functor CommThreeRel).obj ((Paths.of Z3Cat).obj z3Obj)) := by
    refine ⟨⟨qMap CommThreeRel (z3Hom 0).toPath, qMap CommThreeRel (z3Hom 1).toPath, fun heq ↦ ?_⟩⟩
    have h01 := ((quotient_map_eq_iff_varthetaStar hR hcube (z3Hom 0).toPath
      (z3Hom 1).toPath).mp heq).1
    rw [varthetaStar_toPath_toPath hR.1.2.2.2.1] at h01; dsimp only [θ] at h01
    rw [z3Theta_eq] at h01
    have hne : (0 : ZMod 3) ≠ 1 := fun h ↦ absurd (congrArg Fin.val h) (by decide)
    simp only [_root_.toAdd_ofAdd] at h01
    rw [ite_eq_right_iff.mpr (absurd · hne)] at h01; cases sigma_path_inj h01
  exact ⟨CommThreeRel, θ, hnt, hR, hcube,
    isLeftCancellative_quotient_of_isShortRightComplemented hR hcube,
    hasNoNontrivialIso_quotient_of_isRightComplemented hR.1,
    hasUniqueCondRightLcms_quotient_of_isShortRightComplemented hR hcube⟩

private inductive NonCubeRel : HomRel (Paths Z3Cat) where
  | r01 : NonCubeRel ((z3Hom 0).toPath.comp (z3Hom 1).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
      ((z3Hom 1).toPath.comp (z3Hom 0).toPath)
  | r02 : NonCubeRel ((z3Hom 0).toPath.comp (z3Hom 2).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
      ((z3Hom 2).toPath.comp (z3Hom 1).toPath)
  | r12 : NonCubeRel ((z3Hom 1).toPath.comp (z3Hom 2).toPath : (Paths.of Z3Cat).obj z3Obj ⟶ _)
      ((z3Hom 2).toPath.comp (z3Hom 2).toPath)

private def ncVal (i j : ZMod 3) : Option (ZMod 3) := match i.val, j.val with
  | 0, 1 => some 1 | 1, 0 => some 0 | 0, 2 => some 2 | 2, 0 => some 1
  | 1, 2 => some 2 | 2, 1 => some 2 | _, _ => none

/-- Negative witness: a 3-generator short right-complemented presentation (`0·1 ~ 1·0`,
`0·2 ~ 2·1`, `1·2 ~ 2·2`) failing both `HasSharpArrowCube` and `IsLeftCancellative`. -/
theorem witness_short_complemented_not_cube_not_leftCancellative :
    ∃ (R : HomRel (Paths (SingleObj (Multiplicative (ZMod 3)))))
      (θ : RightComplFn (SingleObj (Multiplicative (ZMod 3)))),
      IsShortRightComplemented R θ ∧ ¬ HasSharpArrowCube θ ∧
        ¬ IsLeftCancellative (Quotient R) := by
  let θ := z3Theta ncVal; have hz : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hR : IsShortRightComplemented NonCubeRel θ :=
    z3_isShortRightComplemented NonCubeRel ncVal
      (fun _ _ _ _ h ↦ by cases h <;> exact Iff.rfl) (fun _ _ h ↦ by cases h <;> exact ⟨rfl, rfl⟩)
      (fun _ _ _ _ hr ↦ by cases hr <;> exact fun h ↦ absurd (congrArg Fin.val h) (by decide))
      (by decide) (fun i j _ _ _ ↦ ⟨by rintro (hr | hr) <;> (cases hr <;> exact ⟨rfl, rfl⟩),
        fun ⟨hk, hl⟩ ↦ by
          rcases hz i with rfl | rfl | rfl <;> rcases hz j with rfl | rfl | rfl <;>
            cases hk <;> cases hl <;>
            (first | exact Or.inl .r01 | exact Or.inr .r01 | exact Or.inl .r02 |
              exact Or.inr .r02 | exact Or.inl .r12 | exact Or.inr .r12)⟩)
  have hnotcube : ¬ HasSharpArrowCube θ := fun hc ↦ by
    have hne : ∀ {i j : ZMod 3}, i ≠ j → Quiver.Star.mk (z3Hom i) ≠ Quiver.Star.mk (z3Hom j) :=
      fun hij h ↦ hij (Multiplicative.toAdd.injective (eq_of_heq (Sigma.mk.inj h).2))
    have h120 := hc (z3Hom 1) (z3Hom 2) (z3Hom 0) (hne (fun h ↦ absurd (congrArg Fin.val h)
      (by decide))) (hne (fun h ↦ absurd (congrArg Fin.val h) (by decide)))
      (hne (fun h ↦ absurd (congrArg Fin.val h) (by decide)))
    have e : ∀ (i j k : ZMod 3), ncVal i j = some k → i ≠ j →
        varthetaStar θ (z3Hom i).toPath (z3Hom j).toPath = some ⟨z3Obj, (z3Hom k).toPath⟩ :=
      fun i j k hv hne' ↦ by
        rw [varthetaStar_toPath_toPath hR.1.2.2.2.1]; dsimp only [θ]; rw [z3Theta_eq]
        simp only [_root_.toAdd_ofAdd]
        rw [ite_eq_right_iff.mpr (absurd · hne')]; simp [hv]
    have e12 := e 1 2 2 rfl (fun h ↦ absurd (congrArg Fin.val h) (by decide))
    have e10 := e 1 0 0 rfl (fun h ↦ absurd (congrArg Fin.val h) (by decide))
    have e21 := e 2 1 2 rfl (fun h ↦ absurd (congrArg Fin.val h) (by decide))
    have e20 := e 2 0 1 rfl (fun h ↦ absurd (congrArg Fin.val h) (by decide))
    simp only [varthetaStar3, e12, e10, e21, e20, Option.bind_some, Option.map_some,
      Option.some.injEq] at h120
    obtain ⟨_, h12⟩ := Sigma.mk.inj h120; obtain ⟨_, h12'⟩ := Sigma.mk.inj (eq_of_heq h12)
    have hne' : (1 : ZMod 3) = 2 := Multiplicative.ofAdd.injective
      (eq_of_heq (Path.hom_heq_of_cons_eq_cons (eq_of_heq h12')))
    exact absurd (congrArg Fin.val hne') (by decide)
  have hnotlc : ¬ IsLeftCancellative (Quotient NonCubeRel) := fun _ ↦ by
    let g (a : ZMod 3) := qMap NonCubeRel (z3Hom a).toPath
    have qmc (a b : ZMod 3) : qMap NonCubeRel ((z3Hom a).toPath.comp (z3Hom b).toPath) =
        g a ≫ g b := qMap_comp NonCubeRel _ _
    have h01 : g 0 ≫ g 1 = g 1 ≫ g 0 := by rw [← qmc, ← qmc]; exact Quotient.sound NonCubeRel .r01
    have h02 : g 0 ≫ g 2 = g 2 ≫ g 1 := by rw [← qmc, ← qmc]; exact Quotient.sound NonCubeRel .r02
    have h12 : g 1 ≫ g 2 = g 2 ≫ g 2 := by rw [← qmc, ← qmc]; exact Quotient.sound NonCubeRel .r12
    have heq : g 1 ≫ (g 0 ≫ g 2) = g 1 ≫ (g 2 ≫ g 2) := by
      rw [← Category.assoc, ← h01, Category.assoc, h12, ← Category.assoc, h02, Category.assoc,
        h12, ← Category.assoc, ← h12, Category.assoc]
      exact congrArg (g 1 ≫ ·) h12.symm
    let φ : Z3Cat ⥤q SingleObj (Function.End (ZMod 3)) :=
      { obj := fun _ ↦ SingleObj.star _
        map := fun x i ↦ match (Multiplicative.toAdd x).val with
          | 0 => if i = 2 then 2 else 0 | 1 => if i = 1 then 1 else 0
          | _ => if i = 2 then 1 else 0 }
    let F := Quotient.lift NonCubeRel (Paths.lift φ) fun _ _ _ _ hr ↦ by
      have chk : ∀ (a b c d : ZMod 3), (∀ i : ZMod 3, φ.map (z3Hom b) (φ.map (z3Hom a) i) =
          φ.map (z3Hom d) (φ.map (z3Hom c) i)) →
          (Paths.lift φ).map ((z3Hom a).toPath.comp (z3Hom b).toPath) =
            (Paths.lift φ).map ((z3Hom c).toPath.comp (z3Hom d).toPath) := fun a b c d h ↦
        funext fun i ↦ (rfl : ((Paths.lift φ).map ((z3Hom a).toPath.comp
          (z3Hom b).toPath) : ZMod 3 → ZMod 3) i = φ.map (z3Hom b) (φ.map (z3Hom a) i)).trans
          ((h i).trans (rfl : φ.map (z3Hom d) (φ.map (z3Hom c) i) = _))
      cases hr
      · refine chk 0 1 1 0 fun i ↦ ?_; rcases hz i with rfl | rfl | rfl <;> decide
      · refine chk 0 2 2 1 fun i ↦ ?_; rcases hz i with rfl | rfl | rfl <;> decide
      · refine chk 1 2 2 2 fun i ↦ ?_; rcases hz i with rfl | rfl | rfl <;> decide
    have hF : (F.map (g 0 ≫ g 2) : ZMod 3 → ZMod 3) 2 = (F.map (g 2 ≫ g 2) : ZMod 3 → ZMod 3) 2 :=
      congrFun (congrArg F.map (IsLeftCancellative.cancel_left (g 1) heq)) 2
    have hL : (F.map (g 0 ≫ g 2) : ZMod 3 → ZMod 3) 2 = 1 := by
      change φ.map (z3Hom 2) (φ.map (z3Hom 0) 2) = 1; dsimp [φ, z3Hom]; decide
    have hR' : (F.map (g 2 ≫ g 2) : ZMod 3 → ZMod 3) 2 = 0 := by
      change φ.map (z3Hom 2) (φ.map (z3Hom 2) 2) = 0; dsimp [φ, z3Hom]; decide
    exact absurd (congrArg Fin.val (hL.symm.trans (hF.trans hR'))) (by decide)
  exact ⟨NonCubeRel, θ, hR, hnotcube, hnotlc⟩
end Witnesses

end CategoryTheory.Garside

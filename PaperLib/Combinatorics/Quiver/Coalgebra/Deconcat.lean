module

public import TauCeti.Combinatorics.Quiver.Line
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map

/-!
# Right-Indexed Path Splitting and Path Deconcatenation

This module develops cast-free right-indexed splitting of directed paths `Quiver.Path.splitRight`
and `(i, j)`-deconcatenation on `TauCeti.Quiver.TotalPath` for an arbitrary universe-polymorphic
quiver `V`. Every directed path of length `i + j` splits uniquely into a prefix of length `i` and a
suffix of length `j`, inducing an explicit bijection `TauCeti.Quiver.TotalPath.deconcatEquiv`,
commuting naturally with arbitrary quiver prefunctors `φ : V ⥤q W`, and satisfying the three-fold
coassociativity identities that underlie the path coalgebra coproduct.

## Main declarations

* `Quiver.Path.splitRight`, `Quiver.Path.eq_splitRight_of_comp_eq`,
  `Quiver.Path.mapPath_splitRight`: cast-free structural right-splitting of `p : Path a b` at
  suffix length `j ≤ p.length`, uniqueness, and prefunctor naturality.
* `TauCeti.Quiver.TotalPath.deconcatLeft`, `TauCeti.Quiver.TotalPath.deconcatRight`,
  `TauCeti.Quiver.TotalPath.deconcat`, `TauCeti.Quiver.TotalPath.deconcatEquiv`:
  `(i, j)`-deconcatenation of total paths and the concatenation bijection.
* `TauCeti.Quiver.TotalPath.mapTotalPath_deconcatLeft`,
  `TauCeti.Quiver.TotalPath.mapTotalPath_deconcatRight`,
  `TauCeti.Quiver.TotalPath.mapTotalPath_deconcat`: naturality of deconcatenation along arbitrary
  prefunctors.
* `TauCeti.Quiver.TotalPath.deconcatLeft_deconcatLeft`,
  `TauCeti.Quiver.TotalPath.deconcatRight_deconcatLeft_eq_deconcatLeft_deconcatRight`,
  `TauCeti.Quiver.TotalPath.deconcatRight_deconcatRight`: 3-fold coassociativity laws.
* `TauCeti.Quiver.TotalPath.exists_deconcat_one_one_lineQuiver_three`: nontrivial
  `(1, 1)`-deconcatenation witness on `TauCeti.LineQuiver 3`.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

universe v v' u u'

/-! ### Right-indexed path splitting -/

namespace Quiver.Path

variable {V : Type u} [Quiver.{v} V]

/-- Right-indexed splitting `σ_j(p) = (c_j(p), p^L_j, p^R_j)` of `p : Path a b` at suffix length
`j ≤ p.length`, returning intermediate vertex `c : V`, prefix `Path a c`, and suffix `Path c b`. -/
def splitRight {a b : V} : ∀ (p : Path a b) (j : ℕ), j ≤ p.length → Σ c : V, Path a c × Path c b
  | p, 0, _ => ⟨b, p, Path.nil⟩
  | Path.nil, j + 1, hj => absurd hj (Nat.not_succ_le_zero j)
  | Path.cons p' e, j + 1, hj =>
    let s := splitRight p' j (Nat.le_of_succ_le_succ hj)
    ⟨s.1, s.2.1, s.2.2.cons e⟩

/-- Structural defining equation for `Quiver.Path.splitRight`. -/
theorem splitRight_def {a b : V} (p : Path a b) (j : ℕ) (hj : j ≤ p.length) :
    p.splitRight j hj =
      match p, j, hj with
      | p, 0, _ => ⟨b, p, Path.nil⟩
      | Path.nil, j + 1, hj => absurd hj (Nat.not_succ_le_zero j)
      | Path.cons p' e, j + 1, hj =>
        let s := p'.splitRight j (Nat.le_of_succ_le_succ hj)
        ⟨s.1, s.2.1, s.2.2.cons e⟩ := by
  cases p <;> cases j <;> rfl

/-- Right-splitting `p` at suffix length `0` yields the prefix `p` and suffix `Path.nil`. -/
@[simp, grind =] theorem splitRight_zero {a b : V} (p : Path a b)
    (hj : 0 ≤ p.length) : p.splitRight 0 hj = ⟨b, p, Path.nil⟩ := by
  cases p <;> rfl

/-- Right-splitting `p.cons e` at `j + 1` appends `e` to the suffix of `p.splitRight j`. -/
@[simp, grind =] theorem splitRight_cons_succ {a b c : V} (p : Path a b) (e : b ⟶ c) (j : ℕ)
    (hj : j + 1 ≤ (p.cons e).length) :
    (p.cons e).splitRight (j + 1) hj =
      ⟨(p.splitRight j (Nat.le_of_succ_le_succ hj)).1,
        (p.splitRight j (Nat.le_of_succ_le_succ hj)).2.1,
        (p.splitRight j (Nat.le_of_succ_le_succ hj)).2.2.cons e⟩ := rfl

/-- Concatenating the prefix and suffix of `p.splitRight j hj` recovers `p`. -/
@[simp, grind =] theorem comp_splitRight {a b : V} (p : Path a b) (j : ℕ) (hj : j ≤ p.length) :
    (p.splitRight j hj).2.1.comp (p.splitRight j hj).2.2 = p := by
  induction p generalizing j with
  | nil => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; rfl
  | cons p' e ih => cases j with | zero => rfl | succ j => rw [splitRight_cons_succ, comp_cons, ih]

/-- The suffix produced by `p.splitRight j hj` has length `j`. -/
@[simp, grind =] theorem length_splitRight_snd {a b : V} (p : Path a b) (j : ℕ)
    (hj : j ≤ p.length) : (p.splitRight j hj).2.2.length = j := by
  induction p generalizing j with
  | nil => obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; rfl
  | cons p' e ih =>
    cases j with | zero => rfl | succ j => rw [splitRight_cons_succ, length_cons, ih]

/-- The prefix produced by `p.splitRight j hj` has length `p.length - j`. -/
@[simp, grind =] theorem length_splitRight_fst {a b : V} (p : Path a b) (j : ℕ)
    (hj : j ≤ p.length) : (p.splitRight j hj).2.1.length = p.length - j := by
  have h := congrArg Path.length (p.comp_splitRight j hj)
  rw [length_comp, length_splitRight_snd] at h; omega

/-- Uniqueness of right-indexed path splitting: any factorization `q₁.comp q₂ = p` with
`q₂.length = j` coincides with `p.splitRight j hj`. -/
theorem eq_splitRight_of_comp_eq {a b c' : V} {p : Path a b} {q₁ : Path a c'} {q₂ : Path c' b}
    {j : ℕ} (hcomp : q₁.comp q₂ = p) (hlen : q₂.length = j) (hj : j ≤ p.length) :
    (⟨c', q₁, q₂⟩ : Σ c : V, Path a c × Path c b) = p.splitRight j hj := by
  subst hcomp; subst hlen
  induction q₂ with
  | nil => exact (splitRight_zero q₁ hj).symm
  | cons q₂' e ih =>
    have hj' : q₂'.length ≤ (q₁.comp q₂').length := Nat.le_of_succ_le_succ hj
    have hstep : (q₁.comp (q₂'.cons e)).splitRight (q₂'.cons e).length hj =
        ⟨((q₁.comp q₂').splitRight q₂'.length hj').1,
          ((q₁.comp q₂').splitRight q₂'.length hj').2.1,
          ((q₁.comp q₂').splitRight q₂'.length hj').2.2.cons e⟩ := rfl
    rw [hstep, ← ih hj']

/-- Right-splitting a composite path `q₁.comp q₂` at `q₂.length` recovers `⟨c, q₁, q₂⟩`. -/
@[simp, grind =] theorem splitRight_comp {a c b : V} (q₁ : Path a c) (q₂ : Path c b)
    (hj : q₂.length ≤ (q₁.comp q₂).length) :
    (q₁.comp q₂).splitRight q₂.length hj = ⟨c, q₁, q₂⟩ :=
  (eq_splitRight_of_comp_eq rfl rfl hj).symm

/-- Right-splitting `p` at its full length yields the prefix `Path.nil` and suffix `p`. -/
@[simp, grind =] theorem splitRight_self {a b : V} (p : Path a b)
    (hj : p.length ≤ p.length) : p.splitRight p.length hj = ⟨a, Path.nil, p⟩ :=
  (eq_splitRight_of_comp_eq p.nil_comp rfl hj).symm

/-- Every prefunctor `φ : V ⥤q W` commutes with `Quiver.Path.splitRight`. -/
theorem mapPath_splitRight {W : Type u'} [Quiver.{v'} W] (φ : V ⥤q W) {a b : V} (p : Path a b)
    (j : ℕ) (hj : j ≤ p.length) (hj' : j ≤ (φ.mapPath p).length := by simpa using hj) :
    (φ.mapPath p).splitRight j hj' =
      ⟨φ.obj (p.splitRight j hj).1,
        φ.mapPath (p.splitRight j hj).2.1,
        φ.mapPath (p.splitRight j hj).2.2⟩ :=
  (eq_splitRight_of_comp_eq (by rw [← φ.mapPath_comp, comp_splitRight])
    (by rw [φ.length_mapPath, length_splitRight_snd]) hj').symm

end Quiver.Path

/-! ### `(i, j)`-deconcatenation on `TauCeti.Quiver.TotalPath` -/

namespace TauCeti.Quiver.TotalPath

variable {V : Type u} [Quiver.{v} V]

/-- Left factor `δ^L_{i, j}(x)` of the `(i, j)`-deconcatenation of `x` with `i + j = length`. -/
def deconcatLeft (x : TotalPath V) (i j : ℕ) (hij : i + j = x.2.2.length) : TotalPath V :=
  ⟨x.1, (x.2.2.splitRight j (by omega)).1, (x.2.2.splitRight j (by omega)).2.1⟩

/-- Defining equation for `TauCeti.Quiver.TotalPath.deconcatLeft`. -/
theorem deconcatLeft_def (x : TotalPath V) (i j : ℕ) (hij : i + j = x.2.2.length) :
    x.deconcatLeft i j hij =
      ⟨x.1, (x.2.2.splitRight j (by omega)).1, (x.2.2.splitRight j (by omega)).2.1⟩ := rfl

/-- Right factor `δ^R_{i, j}(x)` of the `(i, j)`-deconcatenation of `x` with `i + j = length`. -/
def deconcatRight (x : TotalPath V) (i j : ℕ) (hij : i + j = x.2.2.length) : TotalPath V :=
  ⟨(x.2.2.splitRight j (by omega)).1, x.2.1, (x.2.2.splitRight j (by omega)).2.2⟩

/-- Defining equation for `TauCeti.Quiver.TotalPath.deconcatRight`. -/
theorem deconcatRight_def (x : TotalPath V) (i j : ℕ) (hij : i + j = x.2.2.length) :
    x.deconcatRight i j hij =
      ⟨(x.2.2.splitRight j (by omega)).1, x.2.1, (x.2.2.splitRight j (by omega)).2.2⟩ := rfl

/-- Pair `δ_{i, j}(x) = (δ^L_{i, j}(x), δ^R_{i, j}(x))` of `(i, j)`-deconcatenated total paths. -/
def deconcat (x : TotalPath V) (i j : ℕ) (hij : i + j = x.2.2.length) :
    TotalPath V × TotalPath V := (x.deconcatLeft i j hij, x.deconcatRight i j hij)

/-- Defining equation for `TauCeti.Quiver.TotalPath.deconcat`. -/
theorem deconcat_def (x : TotalPath V) (i j : ℕ) (hij : i + j = x.2.2.length) :
    x.deconcat i j hij = (x.deconcatLeft i j hij, x.deconcatRight i j hij) := rfl

/-- The first component of `x.deconcat i j hij` is `x.deconcatLeft i j hij`. -/
@[simp, grind =] theorem deconcat_fst (x : TotalPath V) (i j : ℕ) (hij : i + j = x.2.2.length) :
    (x.deconcat i j hij).1 = x.deconcatLeft i j hij := rfl

/-- The second component of `x.deconcat i j hij` is `x.deconcatRight i j hij`. -/
@[simp, grind =] theorem deconcat_snd (x : TotalPath V) (i j : ℕ) (hij : i + j = x.2.2.length) :
    (x.deconcat i j hij).2 = x.deconcatRight i j hij := rfl

/-- The source vertex of `x.deconcatLeft i j hij` equals the source vertex of `x`. -/
@[simp, grind =] theorem deconcatLeft_fst (x : TotalPath V) (i j : ℕ)
    (hij : i + j = x.2.2.length) : (x.deconcatLeft i j hij).1 = x.1 := rfl

/-- The target vertex of `x.deconcatRight i j hij` equals the target vertex of `x`. -/
@[simp, grind =] theorem deconcatRight_snd_fst (x : TotalPath V) (i j : ℕ)
    (hij : i + j = x.2.2.length) : (x.deconcatRight i j hij).2.1 = x.2.1 := rfl

/-- The target of `deconcatLeft` equals the source of `deconcatRight`. -/
theorem deconcatLeft_snd_fst_eq_deconcatRight_fst (x : TotalPath V) (i j : ℕ)
    (hij : i + j = x.2.2.length) : (x.deconcatLeft i j hij).2.1 = (x.deconcatRight i j hij).1 := rfl

/-- The left `(i, j)`-deconcatenation factor has length `i`. -/
@[simp, grind =] theorem length_deconcatLeft (x : TotalPath V) (i j : ℕ)
    (hij : i + j = x.2.2.length) : (x.deconcatLeft i j hij).2.2.length = i := by
  rw [deconcatLeft_def, _root_.Quiver.Path.length_splitRight_fst]; omega

/-- The right `(i, j)`-deconcatenation factor has length `j`. -/
@[simp, grind =] theorem length_deconcatRight (x : TotalPath V) (i j : ℕ)
    (hij : i + j = x.2.2.length) : (x.deconcatRight i j hij).2.2.length = j := by
  rw [deconcatRight_def, _root_.Quiver.Path.length_splitRight_snd]

/-- The left `(0, n)`-deconcatenation factor of `x` is the stationary path at `x.1`. -/
@[simp, grind =] theorem deconcatLeft_zero_left (x : TotalPath V) (n : ℕ)
    (hn : 0 + n = x.2.2.length) : x.deconcatLeft 0 n hn = ⟨x.1, x.1, _root_.Quiver.Path.nil⟩ := by
  obtain ⟨a, b, p⟩ := x; obtain rfl : n = p.length := by simpa using hn
  change (⟨a, (p.splitRight p.length _).1, (p.splitRight p.length _).2.1⟩ : TotalPath V) = _
  rw [_root_.Quiver.Path.splitRight_self]

/-- The right `(0, n)`-deconcatenation factor of `x` is `x`. -/
@[simp, grind =] theorem deconcatRight_zero_left (x : TotalPath V) (n : ℕ)
    (hn : 0 + n = x.2.2.length) : x.deconcatRight 0 n hn = x := by
  obtain ⟨a, b, p⟩ := x; obtain rfl : n = p.length := by simpa using hn
  change (⟨(p.splitRight p.length _).1, b, (p.splitRight p.length _).2.2⟩ : TotalPath V) = _
  rw [_root_.Quiver.Path.splitRight_self]

/-- The left `(n, 0)`-deconcatenation factor of `x` is `x`. -/
@[simp, grind =] theorem deconcatLeft_zero_right (x : TotalPath V) (n : ℕ)
    (hn : n + 0 = x.2.2.length) : x.deconcatLeft n 0 hn = x := by
  obtain ⟨a, b, p⟩ := x
  change (⟨a, (p.splitRight 0 _).1, (p.splitRight 0 _).2.1⟩ : TotalPath V) = _
  rw [_root_.Quiver.Path.splitRight_zero]

/-- The right `(n, 0)`-deconcatenation factor of `x` is the stationary path at `x.2.1`. -/
@[simp, grind =] theorem deconcatRight_zero_right (x : TotalPath V) (n : ℕ)
    (hn : n + 0 = x.2.2.length) :
    x.deconcatRight n 0 hn = ⟨x.2.1, x.2.1, _root_.Quiver.Path.nil⟩ := by
  obtain ⟨a, b, p⟩ := x
  change (⟨(p.splitRight 0 _).1, b, (p.splitRight 0 _).2.2⟩ : TotalPath V) = _
  rw [_root_.Quiver.Path.splitRight_zero]

/-- Multiplying the right and left `(i, j)`-deconcatenation factors via `mul?` recovers `some x`. -/
@[simp, grind =] theorem mul?_deconcatRight_deconcatLeft (x : TotalPath V) (i j : ℕ)
    (hij : i + j = x.2.2.length) :
    (x.deconcatRight i j hij).mul? (x.deconcatLeft i j hij) = some x := by
  obtain ⟨a, b, p⟩ := x; rw [deconcatLeft_def, deconcatRight_def, mul?_mk]
  change some (⟨a, b, (p.splitRight j _).2.1.comp (p.splitRight j _).2.2⟩ : TotalPath V) = _
  rw [_root_.Quiver.Path.comp_splitRight]

/-- Deconcatenating `⟨a, b, q₁.comp q₂⟩` at `(q₁.length, q₂.length)` yields `(q₁, q₂)`. -/
@[simp, grind =] theorem deconcat_mk_comp {a c b : V} (q₁ : _root_.Quiver.Path a c)
    (q₂ : _root_.Quiver.Path c b)
    (hij : q₁.length + q₂.length = (⟨a, b, q₁.comp q₂⟩ : TotalPath V).2.2.length := by simp) :
    deconcat (⟨a, b, q₁.comp q₂⟩ : TotalPath V) q₁.length q₂.length hij =
      (⟨a, c, q₁⟩, ⟨c, b, q₂⟩) := by
  apply Prod.ext
  · change (⟨a, ((q₁.comp q₂).splitRight q₂.length _).1,
      ((q₁.comp q₂).splitRight q₂.length _).2.1⟩ : TotalPath V) = _
    rw [_root_.Quiver.Path.splitRight_comp]
  · change (⟨((q₁.comp q₂).splitRight q₂.length _).1, b,
      ((q₁.comp q₂).splitRight q₂.length _).2.2⟩ : TotalPath V) = _
    rw [_root_.Quiver.Path.splitRight_comp]

/-- Uniqueness of `(i, j)`-deconcatenation with respect to `mul?`. -/
theorem deconcat_eq_of_mul?_eq_some {x x₁ x₂ : TotalPath V} {i j : ℕ}
    (hmul : x₂.mul? x₁ = some x) (hi : x₁.2.2.length = i) (hj : x₂.2.2.length = j)
    (hij : i + j = x.2.2.length) : x.deconcat i j hij = (x₁, x₂) := by
  obtain ⟨a₁, c₁, q₁⟩ := x₁; obtain ⟨c₂, b₂, q₂⟩ := x₂
  by_cases hc : c₁ = c₂
  · subst hc; rw [mul?_mk, Option.some.injEq] at hmul; subst hmul; subst hi; subst hj
    exact deconcat_mk_comp q₁ q₂ hij
  · rw [mul?_eq_none hc] at hmul; exact absurd hmul.symm (Option.some_ne_none x)

private theorem length_cast_path {a b a' b' : V} (ha : a = a') (hb : b = b')
    (p : _root_.Quiver.Path a b) : (p.cast ha hb).length = p.length := by subst ha hb; rfl

/-- Bijection between total paths of length `i + j` and endpoint-compatible pairs of total paths of
lengths `i` and `j`. -/
def deconcatEquiv (i j : ℕ) :
    {x : TotalPath V // x.2.2.length = i + j} ≃
      {p : {x : TotalPath V // x.2.2.length = i} × {x : TotalPath V // x.2.2.length = j} //
        p.1.val.2.1 = p.2.val.1} where
  toFun x :=
    ⟨(⟨x.val.deconcatLeft i j x.property.symm, x.val.length_deconcatLeft i j x.property.symm⟩,
      ⟨x.val.deconcatRight i j x.property.symm, x.val.length_deconcatRight i j x.property.symm⟩),
      x.val.deconcatLeft_snd_fst_eq_deconcatRight_fst i j x.property.symm⟩
  invFun y :=
    ⟨⟨y.val.1.val.1, y.val.2.val.2.1,
      y.val.1.val.2.2.comp (y.val.2.val.2.2.cast y.property.symm rfl)⟩, by
      dsimp only; rw [_root_.Quiver.Path.length_comp, length_cast_path, y.val.1.property,
        y.val.2.property]⟩
  left_inv x := by
    obtain ⟨⟨a, b, p⟩, hp⟩ := x; refine Subtype.ext ?_
    change (⟨a, b, (p.splitRight j _).2.1.comp (p.splitRight j _).2.2⟩ : TotalPath V) = ⟨a, b, p⟩
    rw [_root_.Quiver.Path.comp_splitRight]
  right_inv y := by
    rcases y with ⟨⟨⟨⟨a₁, c₁, q₁⟩, h₁⟩, ⟨⟨c₂, b₂, q₂⟩, h₂⟩⟩, hc⟩
    dsimp only at hc h₁ h₂; subst hc; subst h₁; subst h₂
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst (deconcat_mk_comp q₁ q₂)))
      (Subtype.ext (congrArg Prod.snd (deconcat_mk_comp q₁ q₂))))

/-- Underlying pair equation for `TauCeti.Quiver.TotalPath.deconcatEquiv`. -/
theorem deconcatEquiv_def (i j : ℕ) (x : {x : TotalPath V // x.2.2.length = i + j}) :
    ((deconcatEquiv i j x).val.1.val, (deconcatEquiv i j x).val.2.val) =
      x.val.deconcat i j x.property.symm := rfl

/-- The first underlying total path of `deconcatEquiv i j x` is `x.1.deconcatLeft i j x.2.symm`. -/
@[simp, grind =] theorem deconcatEquiv_apply_fst_val (i j : ℕ)
    (x : {x : TotalPath V // x.2.2.length = i + j}) :
    (deconcatEquiv i j x).val.1.val = x.val.deconcatLeft i j x.property.symm := rfl

/-- The second path component of `deconcatEquiv i j x` is `x.1.deconcatRight i j x.2.symm`. -/
@[simp, grind =] theorem deconcatEquiv_apply_snd_val (i j : ℕ)
    (x : {x : TotalPath V // x.2.2.length = i + j}) :
    (deconcatEquiv i j x).val.2.val = x.val.deconcatRight i j x.property.symm := rfl

/-- The inverse of `deconcatEquiv i j` concatenates compatible paths `q₁` and `q₂`. -/
@[simp, grind =] theorem deconcatEquiv_symm_apply_mk {i j : ℕ} {a c b : V}
    (q₁ : _root_.Quiver.Path a c) (q₂ : _root_.Quiver.Path c b) (h₁ : q₁.length = i)
    (h₂ : q₂.length = j) :
    ((deconcatEquiv (V := V) i j).symm ⟨(⟨⟨a, c, q₁⟩, h₁⟩, ⟨⟨c, b, q₂⟩, h₂⟩), rfl⟩).val =
      ⟨a, b, q₁.comp q₂⟩ := rfl

/-- Pushing a total path along any prefunctor commutes with `deconcatLeft`. -/
theorem mapTotalPath_deconcatLeft {W : Type u'} [Quiver.{v'} W] (φ : V ⥤q W) (x : TotalPath V)
    (i j : ℕ) (hij : i + j = x.2.2.length)
    (hij' : i + j = (φ.mapTotalPath x).2.2.length := hij.trans (φ.length_mapTotalPath x).symm) :
    (φ.mapTotalPath x).deconcatLeft i j hij' = φ.mapTotalPath (x.deconcatLeft i j hij) := by
  obtain ⟨a, b, p⟩ := x; have hp : i + j = p.length := hij; have hj : j ≤ p.length := by omega
  revert hij'; rw [Prefunctor.mapTotalPath_mk]; intro hij'
  rw [deconcatLeft_def, deconcatLeft_def, Prefunctor.mapTotalPath_mk]
  change (⟨φ.obj a, ((φ.mapPath p).splitRight j _).1,
    ((φ.mapPath p).splitRight j _).2.1⟩ : TotalPath W) = _
  rw [_root_.Quiver.Path.mapPath_splitRight φ p j hj]

/-- Pushing a total path along any prefunctor commutes with `deconcatRight`. -/
theorem mapTotalPath_deconcatRight {W : Type u'} [Quiver.{v'} W] (φ : V ⥤q W) (x : TotalPath V)
    (i j : ℕ) (hij : i + j = x.2.2.length)
    (hij' : i + j = (φ.mapTotalPath x).2.2.length := hij.trans (φ.length_mapTotalPath x).symm) :
    (φ.mapTotalPath x).deconcatRight i j hij' = φ.mapTotalPath (x.deconcatRight i j hij) := by
  obtain ⟨a, b, p⟩ := x; have hp : i + j = p.length := hij; have hj : j ≤ p.length := by omega
  revert hij'; rw [Prefunctor.mapTotalPath_mk]; intro hij'
  rw [deconcatRight_def, deconcatRight_def, Prefunctor.mapTotalPath_mk]
  change (⟨((φ.mapPath p).splitRight j _).1, φ.obj b,
    ((φ.mapPath p).splitRight j _).2.2⟩ : TotalPath W) = _
  rw [_root_.Quiver.Path.mapPath_splitRight φ p j hj]

/-- Pushing a total path along any prefunctor commutes with `deconcat`. -/
theorem mapTotalPath_deconcat {W : Type u'} [Quiver.{v'} W] (φ : V ⥤q W) (x : TotalPath V)
    (i j : ℕ) (hij : i + j = x.2.2.length)
    (hij' : i + j = (φ.mapTotalPath x).2.2.length := hij.trans (φ.length_mapTotalPath x).symm) :
    (φ.mapTotalPath x).deconcat i j hij' =
      (φ.mapTotalPath (x.deconcatLeft i j hij), φ.mapTotalPath (x.deconcatRight i j hij)) :=
  Prod.ext (mapTotalPath_deconcatLeft φ x i j hij hij')
    (mapTotalPath_deconcatRight φ x i j hij hij')

private theorem deconcat_coassoc_aux (x : TotalPath V) (i j k : ℕ)
    (h₁ : (i + j) + k = x.2.2.length) (h₂ : i + j = (x.deconcatLeft (i + j) k h₁).2.2.length)
    (h₃ : i + (j + k) = x.2.2.length) (h₄ : j + k = (x.deconcatRight i (j + k) h₃).2.2.length) :
    (x.deconcatLeft (i + j) k h₁).deconcatLeft i j h₂ = x.deconcatLeft i (j + k) h₃ ∧
      (x.deconcatLeft (i + j) k h₁).deconcatRight i j h₂ =
        (x.deconcatRight i (j + k) h₃).deconcatLeft j k h₄ ∧
      (x.deconcatRight i (j + k) h₃).deconcatRight j k h₄ = x.deconcatRight (i + j) k h₁ := by
  obtain ⟨a, b, p⟩ := x; have hp : (i + j) + k = p.length := h₁
  have hk : k ≤ p.length := by omega
  let s₁ := p.splitRight k hk
  have hs₁_fst : s₁.2.1.length = i + j := by rw [_root_.Quiver.Path.length_splitRight_fst]; omega
  have hs₁_snd : s₁.2.2.length = k := _root_.Quiver.Path.length_splitRight_snd p k hk
  have hj : j ≤ s₁.2.1.length := by omega
  let s₂ := s₁.2.1.splitRight j hj
  have hs₂_snd : s₂.2.2.length = j := _root_.Quiver.Path.length_splitRight_snd s₁.2.1 j hj
  have hjk : j + k ≤ p.length := by omega
  have hsplit : p.splitRight (j + k) hjk = ⟨s₂.1, s₂.2.1, s₂.2.2.comp s₁.2.2⟩ :=
    (_root_.Quiver.Path.eq_splitRight_of_comp_eq
      (by rw [← _root_.Quiver.Path.comp_assoc, _root_.Quiver.Path.comp_splitRight,
            _root_.Quiver.Path.comp_splitRight])
      (by rw [_root_.Quiver.Path.length_comp, hs₂_snd, hs₁_snd]) hjk).symm
  have hk_comp : k ≤ (s₂.2.2.comp s₁.2.2).length := by
    rw [_root_.Quiver.Path.length_comp, hs₂_snd, hs₁_snd]; omega
  have hsub : (s₂.2.2.comp s₁.2.2).splitRight k hk_comp = ⟨s₁.1, s₂.2.2, s₁.2.2⟩ :=
    (_root_.Quiver.Path.eq_splitRight_of_comp_eq rfl hs₁_snd hk_comp).symm
  revert h₄; dsimp only [deconcatLeft, deconcatRight]
  change ∀ h₄, _ = (⟨a, (p.splitRight (j + k) hjk).1, (p.splitRight (j + k) hjk).2.1⟩ : TotalPath V)
    ∧ (⟨s₂.1, s₁.1, s₂.2.2⟩ : TotalPath V) =
        ⟨(p.splitRight (j + k) hjk).1, ((p.splitRight (j + k) hjk).2.2.splitRight k _).1,
          ((p.splitRight (j + k) hjk).2.2.splitRight k _).2.1⟩
    ∧ (⟨((p.splitRight (j + k) hjk).2.2.splitRight k _).1, b,
          ((p.splitRight (j + k) hjk).2.2.splitRight k _).2.2⟩ : TotalPath V) = ⟨s₁.1, b, s₁.2.2⟩
  rw [hsplit]; intro h₄; dsimp only
  change _ ∧ _ = (⟨s₂.1, ((s₂.2.2.comp s₁.2.2).splitRight k hk_comp).1,
      ((s₂.2.2.comp s₁.2.2).splitRight k hk_comp).2.1⟩ : TotalPath V) ∧
    (⟨((s₂.2.2.comp s₁.2.2).splitRight k hk_comp).1, b,
      ((s₂.2.2.comp s₁.2.2).splitRight k hk_comp).2.2⟩ : TotalPath V) = _
  rw [hsub]; exact ⟨rfl, rfl, rfl⟩

/-- First 3-fold coassociativity law: `δ^L_{i, j}(δ^L_{i + j, k}(x)) = δ^L_{i, j + k}(x)`. -/
theorem deconcatLeft_deconcatLeft (x : TotalPath V) (i j k : ℕ)
    (h₁ : (i + j) + k = x.2.2.length)
    (h₂ : i + j = (x.deconcatLeft (i + j) k h₁).2.2.length :=
      (x.length_deconcatLeft (i + j) k h₁).symm)
    (h₃ : i + (j + k) = x.2.2.length := (Nat.add_assoc i j k).symm.trans h₁) :
    (x.deconcatLeft (i + j) k h₁).deconcatLeft i j h₂ = x.deconcatLeft i (j + k) h₃ :=
  (deconcat_coassoc_aux x i j k h₁ h₂ h₃ (x.length_deconcatRight i (j + k) h₃).symm).1

/-- Middle 3-fold coassociativity law:
`δ^R_{i, j}(δ^L_{i + j, k}(x)) = δ^L_{j, k}(δ^R_{i, j + k}(x))`. -/
theorem deconcatRight_deconcatLeft_eq_deconcatLeft_deconcatRight (x : TotalPath V) (i j k : ℕ)
    (h₁ : (i + j) + k = x.2.2.length)
    (h₂ : i + j = (x.deconcatLeft (i + j) k h₁).2.2.length :=
      (x.length_deconcatLeft (i + j) k h₁).symm)
    (h₃ : i + (j + k) = x.2.2.length := (Nat.add_assoc i j k).symm.trans h₁)
    (h₄ : j + k = (x.deconcatRight i (j + k) h₃).2.2.length :=
      (x.length_deconcatRight i (j + k) h₃).symm) :
    (x.deconcatLeft (i + j) k h₁).deconcatRight i j h₂ =
      (x.deconcatRight i (j + k) h₃).deconcatLeft j k h₄ :=
  (deconcat_coassoc_aux x i j k h₁ h₂ h₃ h₄).2.1

/-- Third 3-fold coassociativity law: `δ^R_{j, k}(δ^R_{i, j + k}(x)) = δ^R_{i + j, k}(x)`. -/
theorem deconcatRight_deconcatRight (x : TotalPath V) (i j k : ℕ)
    (h₁ : (i + j) + k = x.2.2.length)
    (h₃ : i + (j + k) = x.2.2.length := (Nat.add_assoc i j k).symm.trans h₁)
    (h₄ : j + k = (x.deconcatRight i (j + k) h₃).2.2.length :=
      (x.length_deconcatRight i (j + k) h₃).symm) :
    (x.deconcatRight i (j + k) h₃).deconcatRight j k h₄ = x.deconcatRight (i + j) k h₁ :=
  (deconcat_coassoc_aux x i j k h₁ (x.length_deconcatLeft (i + j) k h₁).symm h₃ h₄).2.2

/-- Nontrivial witness for `(1, 1)`-deconcatenation on `TauCeti.LineQuiver 3`: there exists a
length-`2` total path whose left and right `(1, 1)`-deconcatenation factors are distinct
length-`1` paths that multiply back to it under `mul?`. -/
theorem exists_deconcat_one_one_lineQuiver_three :
    ∃ (x : TotalPath (TauCeti.LineQuiver 3)) (h : 1 + 1 = x.2.2.length),
      x.deconcatLeft 1 1 h ≠ x.deconcatRight 1 1 h ∧
        (x.deconcatRight 1 1 h).mul? (x.deconcatLeft 1 1 h) = some x := by
  let v : Fin 3 ≃ TauCeti.LineQuiver 3 :=
    TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 3)
      (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
  have he₀₁ : Nonempty (v 0 ⟶ v 1) := by
    rw [TauCeti.LineQuiver.nonempty_hom_iff]; simp [v]
  have he₁₂ : Nonempty (v 1 ⟶ v 2) := by
    rw [TauCeti.LineQuiver.nonempty_hom_iff]; simp [v]
  obtain ⟨e₀₁⟩ := he₀₁
  obtain ⟨e₁₂⟩ := he₁₂
  let x : TotalPath (TauCeti.LineQuiver 3) := ⟨v 0, v 2, e₀₁.toPath.comp e₁₂.toPath⟩
  have hx : 1 + 1 = x.2.2.length := rfl
  refine ⟨x, hx, ?_, mul?_deconcatRight_deconcatLeft x 1 1 hx⟩
  have hdec : x.deconcat 1 1 hx = (⟨v 0, v 1, e₀₁.toPath⟩, ⟨v 1, v 2, e₁₂.toPath⟩) :=
    deconcat_mk_comp e₀₁.toPath e₁₂.toPath hx
  intro hEq
  have hL : x.deconcatLeft 1 1 hx = ⟨v 0, v 1, e₀₁.toPath⟩ := congrArg Prod.fst hdec
  have hR : x.deconcatRight 1 1 hx = ⟨v 1, v 2, e₁₂.toPath⟩ := congrArg Prod.snd hdec
  rw [hL, hR] at hEq
  exact Fin.zero_ne_one (v.injective (congrArg Sigma.fst hEq))

end TauCeti.Quiver.TotalPath

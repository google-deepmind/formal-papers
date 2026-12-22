module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.BinaryArith.Basic
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryDivision
import PaperLib.Computability.Complexity.PolynomialTime.Clocked
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic

/-!
# Centered Convex Bodies, Weak Validity, and Weak Membership Oracles
Following Grötschel, Lovász, and Schrijver (*Geometric Algorithms and Combinatorial Optimization*,
Chapters 2 and 4), this module defines the geometric carriers and oracle query specifications for
weak optimization / weak validity (`WVAL`) and weak membership (`WMEM`) on well-bounded centered
convex bodies `K ⊆ EuclideanSpace ℝ (Fin m)`:
1. **Inner and outer parallel bodies** (`outerParallel K ε` = `S(K, ε)` and
   `innerParallel K ε` = `S(K, -ε)`) and **well-bounded centered convex bodies**
   (`IsWellBoundedCenteredBody K a₀ r R`, requiring compactness, convexity, `0 < r ≤ R`, and
   `closedBall a₀ r ⊆ K ⊆ closedBall a₀ R`).
2. **Binary-encoded query records** (`WvalQuery` / `encWvalQuery` and `CenteredWmemInput` /
   `encCenteredWmemInput`), together with the weak-validity relation `ValidWvalReply`, the
   weak-membership relation `ValidWmemReply`, and admissible weak-validity oracle languages
   `IsWvalOracleFor`.
3. **Standard-Lean-axiom base cases and sharpness witnesses**: existence of valid `WVAL` oracles for
   every nonempty compact set (`exists_wvalOracleFor`), construction of `WVAL` replies from additive
   support-function approximations (`validWvalReply_of_approx_sup`), unconditional `0`-dimensional
   and `1`-dimensional reductions (`validWmemReply_dim_zero`, `validWmemReply_dim_one_of_two_wval`),
   and hypothesis-sharpness counterexamples (`not_isWellBoundedCenteredBody_of_r_gt_R`,
   `nonconvex_counterexample_dim_one`).
## Main definitions
- `PaperLib.Complexity.ratListToEuclid`: rational coordinate list embedded in
  `EuclideanSpace ℝ (Fin m)`.
- `PaperLib.Complexity.outerParallel`, `PaperLib.Complexity.innerParallel`: Euclidean parallel
  bodies `S(K, ε)` and `S(K, -ε)`.
- `PaperLib.Complexity.IsWellBoundedCenteredBody`: compact convex body sandwiched between concentric
  balls of radii `0 < r ≤ R`.
- `PaperLib.Complexity.WvalQuery`, `PaperLib.Complexity.encWvalQuery`,
  `PaperLib.Complexity.CenteredWmemInput`, `PaperLib.Complexity.encCenteredWmemInput`: encoded
  oracle queries and centered weak-membership inputs.
- `PaperLib.Complexity.ValidWvalReply`, `PaperLib.Complexity.ValidWmemReply`,
  `PaperLib.Complexity.IsWvalOracleFor`: weak-validity and weak-membership specifications.
## Main results
- `PaperLib.Complexity.isWellBoundedCenteredBody_closedBall`,
  `PaperLib.Complexity.not_isWellBoundedCenteredBody_of_r_gt_R`: positive and negative witnesses.
- `PaperLib.Complexity.exists_wvalOracleFor`: every nonempty compact set admits a valid `WVAL`
  oracle language.
- `PaperLib.Complexity.validWvalReply_of_approx_sup`: additive support-function evaluation supplies
  `ValidWvalReply`.
- `PaperLib.Complexity.validWmemReply_dim_zero`,
  `PaperLib.Complexity.validWmemReply_dim_one_of_two_wval`: base-case reductions in dimensions `0`
  and `1`.
- `PaperLib.Complexity.nonconvex_counterexample_dim_one`: dropping convexity invalidates the
  weak-validity-to-weak-membership implication even in dimension `1`.
## References
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Algorithms and Combinatorics 2, Springer-Verlag, Berlin, 1988 (2nd corrected ed., 1993),
  Definitions 2.1.1, 2.1.4, 2.1.16 and Chapter 4. doi:10.1007/978-3-642-78240-4
-/
public section

namespace PaperLib.Complexity
open scoped RealInnerProductSpace

/-- Prefix-free 2-bit framing of a bitstring: escapes each bit `b` as `[true, b]` and terminates
with `[false, false]`. -/
@[expose] def convexFrameBits : List Bool → List Bool
  | [] => [false, false]
  | b :: bs => true :: b :: convexFrameBits bs

private lemma frameBits_append_inj :
    ∀ {a b r₁ r₂ : List Bool}, convexFrameBits a ++ r₁ = convexFrameBits b ++ r₂ → a = b ∧ r₁ = r₂
  | [], [], _, _, h => by
    simp only [convexFrameBits, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by simp [convexFrameBits] at h
  | _ :: _, [], _, _, h => by simp [convexFrameBits] at h
  | a :: as, b :: bs, r₁, r₂, h => by
    simp only [convexFrameBits, List.cons_append, List.cons.injEq, true_and] at h
    rcases h with ⟨rfl, hrest⟩
    rcases frameBits_append_inj hrest with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Prefix-free pair embedding `convexFrameBits (e₁ p.1) ++ e₂ p.2`. -/
@[expose] def encPair {α β : Type*} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    α × β ↪ List Bool where
  toFun p := convexFrameBits (e₁ p.1) ++ e₂ p.2
  inj' p q h := by
    rcases frameBits_append_inj h with ⟨h1, h2⟩
    exact Prod.ext (e₁.injective h1) (e₂.injective h2)

/-- Recursive helper implementing the prefix-free list embedding `encList`. -/
@[expose] def encListAux {α : Type*} (e : α ↪ List Bool) : List α → List Bool
  | [] => [false]
  | a :: as => true :: convexFrameBits (e a) ++ encListAux e as

private lemma encListAux_inj {α : Type*} (e : α ↪ List Bool) :
    Function.Injective (encListAux e) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encListAux] at h
  | cons a as ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encListAux] at h
    | cons b bs =>
      simp only [encListAux, List.cons_append, List.cons.injEq, true_and] at h
      rcases frameBits_append_inj h with ⟨hab, hrest⟩
      exact congrArg₂ List.cons (e.injective hab) (ih hrest)

/-- Prefix-free binary embedding of `List α`. -/
@[expose] def encList {α : Type*} (e : α ↪ List Bool) : List α ↪ List Bool :=
  ⟨encListAux e, by exact encListAux_inj e⟩

private def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * ofBits bs + if b then 1 else 0

private lemma ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBits]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp [ofBits]
    · rw [Nat.bits_append_bit n b (fun hn ↦ by cases b <;> simp_all)]
      simp only [ofBits, ih, Nat.bit_val]
      cases b <;> simp

/-- LSB-first binary embedding of natural numbers (`Nat.bits`). -/
@[expose] def convexEncNat : ℕ ↪ List Bool where
  toFun := Nat.bits
  inj' a b h := by simpa [ofBits_bits] using congrArg ofBits h

/-- Sign-bit + `Nat.bits` binary embedding of integers. -/
@[expose] def encInt : ℤ ↪ List Bool where
  toFun
    | .ofNat n => false :: n.bits
    | .negSucc n => true :: n.bits
  inj' a b h := by
    cases a <;> cases b <;> simp only [List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
    · exact congrArg Int.ofNat (convexEncNat.injective h)
    · exact congrArg Int.negSucc (convexEncNat.injective h)

/-- Binary embedding of reduced rationals via `encPair encInt convexEncNat (q.num, q.den)`. -/
@[expose] def convexEncRat : ℚ ↪ List Bool where
  toFun q := encPair encInt convexEncNat (q.num, q.den)
  inj' p q h := by
    have hpq := (encPair encInt convexEncNat).injective h
    exact Rat.ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)

/-- Embed a rational list `v : List ℚ` into `EuclideanSpace ℝ (Fin m)`, padding missing entries with
`0`. -/
@[expose] noncomputable def ratListToEuclid (m : ℕ) (v : List ℚ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ ((v.getD i.val 0 : ℚ) : ℝ)

@[simp]
theorem ratListToEuclid_apply (m : ℕ) (v : List ℚ) (i : Fin m) :
    ratListToEuclid m v i = ((v.getD i.val 0 : ℚ) : ℝ) := rfl

/-- Outer parallel body `S(K, ε) = {x | ∃ z ∈ K, ‖x - z‖ ≤ ε}`. -/
@[expose] def outerParallel {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∃ z ∈ K, ‖x - z‖ ≤ ε}

/-- Inner parallel body `S(K, -ε) = {x | Metric.closedBall x ε ⊆ K}`. -/
@[expose] def innerParallel {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | Metric.closedBall x ε ⊆ K}

theorem subset_outerParallel {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {ε : ℝ} (hε : 0 ≤ ε) :
    K ⊆ outerParallel K ε :=
  fun x hx ↦ ⟨x, hx, by simpa using hε⟩

theorem innerParallel_subset {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {ε : ℝ} (hε : 0 ≤ ε) :
    innerParallel K ε ⊆ K :=
  fun _ hx ↦ hx (Metric.mem_closedBall_self hε)

/-- A *well-bounded centered convex body* `(K; m, a₀, r, R)` in `EuclideanSpace ℝ (Fin m)` is a
compact convex subset containing `closedBall a₀ r` and contained in `closedBall a₀ R` with
`0 < r ≤ R`. -/
structure IsWellBoundedCenteredBody {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (a₀ : EuclideanSpace ℝ (Fin m)) (r R : ℝ) : Prop where
  /-- Strictly positive inner radius. -/
  r_pos : 0 < r
  /-- Compatibility of inner and outer radii. -/
  r_le_R : r ≤ R
  /-- Compactness of `K`. -/
  isCompact : IsCompact K
  /-- Convexity of `K`. -/
  convex : Convex ℝ K
  /-- Inner Euclidean ball containment `B(a₀, r) ⊆ K`. -/
  ball_subset : Metric.closedBall a₀ r ⊆ K
  /-- Outer Euclidean ball containment `K ⊆ B(a₀, R)`. -/
  subset_ball : K ⊆ Metric.closedBall a₀ R

theorem IsWellBoundedCenteredBody.nonempty {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {a₀ : EuclideanSpace ℝ (Fin m)} {r R : ℝ}
    (h : IsWellBoundedCenteredBody K a₀ r R) : K.Nonempty :=
  ⟨a₀, h.ball_subset (Metric.mem_closedBall_self h.r_pos.le)⟩

/-- Positive witness for `IsWellBoundedCenteredBody`: any closed Euclidean ball of radius `r > 0`
is a well-bounded centered convex body with `R = r`. -/
theorem isWellBoundedCenteredBody_closedBall {m : ℕ} (a₀ : EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : 0 < r) :
    IsWellBoundedCenteredBody (Metric.closedBall a₀ r) a₀ r r where
  r_pos := hr
  r_le_R := le_rfl
  isCompact := isCompact_closedBall a₀ r
  convex := convex_closedBall a₀ r
  ball_subset := Set.Subset.refl _
  subset_ball := Set.Subset.refl _

/-- Negative sharpness witness for `IsWellBoundedCenteredBody`: no subset `K` satisfies
`IsWellBoundedCenteredBody K a₀ r R` when `R < r`. -/
theorem not_isWellBoundedCenteredBody_of_r_gt_R {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (a₀ : EuclideanSpace ℝ (Fin m)) {r R : ℝ} (hgt : R < r) :
    ¬ IsWellBoundedCenteredBody K a₀ r R :=
  fun h ↦ not_le_of_gt hgt h.r_le_R

/-- Query `(coeffs, rhs, tol)` to a weak-validity (`WVAL`) oracle. -/
@[ext]
structure WvalQuery where
  /-- Rational objective vector `c ∈ ℚ^m`. -/
  coeffs : List ℚ
  /-- Rational threshold `γ ∈ ℚ`. -/
  rhs : ℚ
  /-- Positive rational error tolerance `ε ∈ ℚ`. -/
  tol : ℚ
  deriving DecidableEq, Repr

/-- Framed binary encoding of `WvalQuery`. -/
@[expose] def encWvalQuery : WvalQuery ↪ List Bool where
  toFun w := encPair (encList convexEncRat) (encPair convexEncRat convexEncRat) (w.coeffs, w.rhs,
    w.tol)
  inj' a b h := by
    have hab := (encPair (encList convexEncRat) (encPair convexEncRat convexEncRat)).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl, rfl⟩
    rfl

/-- Input `(center, r, R, point, tol)` to the centered weak-membership (`WMEM`) problem; the ambient
dimension is `center.length`. -/
@[ext]
structure CenteredWmemInput where
  /-- Rational center `a₀ ∈ ℚ^m`, whose length specifies the ambient dimension `m`. -/
  center : List ℚ
  /-- Rational inner radius `r > 0`. -/
  r : ℚ
  /-- Rational outer radius `R ≥ r`. -/
  R : ℚ
  /-- Query point `y ∈ ℚ^m`. -/
  point : List ℚ
  /-- Positive rational membership tolerance `δ > 0`. -/
  tol : ℚ
  deriving DecidableEq, Repr

/-- Framed binary encoding of `CenteredWmemInput`. -/
@[expose] def encCenteredWmemInput : CenteredWmemInput ↪ List Bool where
  toFun x :=
    encPair (encList convexEncRat)
      (encPair convexEncRat (encPair convexEncRat (encPair (encList convexEncRat) convexEncRat)))
      (x.center, x.r, x.R, x.point, x.tol)
  inj' a b h := by
    have hab :=
      (encPair (encList convexEncRat)
        (encPair convexEncRat (encPair convexEncRat (encPair (encList convexEncRat)
          convexEncRat)))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- Relational specification of Grötschel–Lovász–Schrijver's Weak Validity Problem (`WVAL`,
Definition 2.1.4): `true` asserts `∃ x ∈ S(K, ε), γ - ε ≤ ⟪c, x⟫`, whereas `false` asserts
`∀ x ∈ S(K, -ε), ⟪c, x⟫ ≤ γ + ε`. -/
@[expose] def ValidWvalReply {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (c : List ℚ) (γ ε : ℚ) (b : Bool) : Prop :=
  if b then
    ∃ x ∈ outerParallel K (ε : ℝ), (γ : ℝ) - (ε : ℝ) ≤ ⟪ratListToEuclid m c, x⟫
  else
    ∀ x ∈ innerParallel K (ε : ℝ), ⟪ratListToEuclid m c, x⟫ ≤ (γ : ℝ) + (ε : ℝ)

theorem validWvalReply_true {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (c : List ℚ) (γ ε : ℚ) :
    ValidWvalReply K c γ ε true ↔
      ∃ x ∈ outerParallel K (ε : ℝ), (γ : ℝ) - (ε : ℝ) ≤ ⟪ratListToEuclid m c, x⟫ := Iff.rfl
theorem validWvalReply_false {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (c : List ℚ) (γ ε : ℚ) :
    ValidWvalReply K c γ ε false ↔
      ∀ x ∈ innerParallel K (ε : ℝ), ⟪ratListToEuclid m c, x⟫ ≤ (γ : ℝ) + (ε : ℝ) := Iff.rfl
/-- Relational specification of Grötschel–Lovász–Schrijver's Weak Membership Problem (`WMEM`,
Definition 2.1.1): `true` asserts `y ∈ S(K, δ)`, whereas `false` asserts `y ∉ S(K, -δ)`. -/
@[expose] def ValidWmemReply {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (y : List ℚ) (δ : ℚ) (b : Bool) : Prop :=
  if b then ratListToEuclid m y ∈ outerParallel K (δ : ℝ)
  else ratListToEuclid m y ∉ innerParallel K (δ : ℝ)
@[simp] theorem validWmemReply_true {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (y : List ℚ)
    (δ : ℚ) : ValidWmemReply K y δ true ↔ ratListToEuclid m y ∈ outerParallel K (δ : ℝ) := Iff.rfl
@[simp] theorem validWmemReply_false {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (y : List ℚ)
    (δ : ℚ) : ValidWmemReply K y δ false ↔ ratListToEuclid m y ∉ innerParallel K (δ : ℝ) := Iff.rfl

/-- An oracle language `A : Set (List Bool)` is a valid `WVAL` oracle for `K ⊆ ℝ^m` if every encoded
query `(c, γ, ε)` with `c.length = m` and `0 < ε` receives a `ValidWvalReply`. -/
@[expose] noncomputable def IsWvalOracleFor (m : ℕ) (K : Set (EuclideanSpace ℝ (Fin m)))
    (A : Set (List Bool)) : Prop :=
  ∀ w : WvalQuery, w.coeffs.length = m → 0 < w.tol →
    ValidWvalReply K w.coeffs w.rhs w.tol (@decide (encWvalQuery w ∈ A) (Classical.propDecidable _))

/-- Any additive approximation `val` within `ε / 2` of the support function
`sup_{x ∈ K} ⟪c, x⟫` on a nonempty compact set `K` produces a `ValidWvalReply` via
`decide (γ ≤ val)`. -/
theorem validWvalReply_of_approx_sup {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (c : List ℚ) (γ ε val : ℚ) (hε : 0 < ε)
    (happrox : |(val : ℝ) - sSup ((fun x ↦ ⟪ratListToEuclid m c, x⟫) '' K)| ≤ (ε : ℝ) / 2) :
    ValidWvalReply K c γ ε (decide (γ ≤ val)) := by
  set cE := ratListToEuclid m c
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪cE, x⟫) K :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x_max, hx_K, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  have hbdd : BddAbove ((fun x ↦ ⟪cE, x⟫) '' K) :=
    ⟨⟪cE, x_max⟫, by rintro _ ⟨x, hx, rfl⟩; exact hmax hx⟩
  have hsSup_eq : sSup ((fun x ↦ ⟪cE, x⟫) '' K) = ⟪cE, x_max⟫ :=
    le_antisymm (csSup_le (hK_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
      (le_csSup hbdd ⟨x_max, hx_K, rfl⟩)
  rw [hsSup_eq] at happrox
  have habs := abs_le.mp happrox
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  by_cases hle : γ ≤ val
  · simp only [ValidWvalReply, decide_eq_true hle]
    refine ⟨x_max, subset_outerParallel hεR.le hx_K, ?_⟩
    have hγR : (γ : ℝ) ≤ (val : ℝ) := by exact_mod_cast hle
    linarith
  · simp only [ValidWvalReply, decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
    intro x hx
    have hx_K' : x ∈ K := innerParallel_subset hεR.le hx
    have hx_le : ⟪cE, x⟫ ≤ ⟪cE, x_max⟫ := hmax hx_K'
    have hltR : (val : ℝ) < (γ : ℝ) := by exact_mod_cast not_le.mp hle
    linarith

/-- Every nonempty compact set `K ⊆ EuclideanSpace ℝ (Fin m)` admits at least one valid `WVAL`
oracle language. -/
theorem exists_wvalOracleFor {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} (_hK_ne : K.Nonempty) :
    ∃ A : Set (List Bool), IsWvalOracleFor m K A := by
  classical
  let A : Set (List Bool) :=
    {bits | ∃ w : WvalQuery, encWvalQuery w = bits ∧
      ∃ x ∈ K, (w.rhs : ℝ) ≤ ⟪ratListToEuclid m w.coeffs, x⟫}
  refine ⟨A, fun w _ htol ↦ ?_⟩
  have htolR : (0 : ℝ) < (w.tol : ℝ) := by exact_mod_cast htol
  have hmem_iff : encWvalQuery w ∈ A ↔
      ∃ x ∈ K, (w.rhs : ℝ) ≤ ⟪ratListToEuclid m w.coeffs, x⟫ := by
    refine ⟨fun ⟨w', hw', hx⟩ ↦ ?_, fun hx ↦ ⟨w, rfl, hx⟩⟩
    obtain rfl := encWvalQuery.injective hw'
    exact hx
  by_cases h : encWvalQuery w ∈ A
  · simp only [ValidWvalReply, decide_eq_true h]
    obtain ⟨x, hxK, hge⟩ := hmem_iff.mp h
    exact ⟨x, subset_outerParallel htolR.le hxK, by linarith⟩
  · simp only [ValidWvalReply, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    intro x hx
    have hxK : x ∈ K := innerParallel_subset htolR.le hx
    have hnot : ¬ ((w.rhs : ℝ) ≤ ⟪ratListToEuclid m w.coeffs, x⟫) :=
      fun hge ↦ h (hmem_iff.mpr ⟨x, hxK, hge⟩)
    linarith

/-- **`0`-dimensional base case**: for any nonempty `K ⊆ EuclideanSpace ℝ (Fin 0)` and `0 < δ`,
`true` is unconditionally a valid weak-membership reply. -/
theorem validWmemReply_dim_zero {K : Set (EuclideanSpace ℝ (Fin 0))} (hK : K.Nonempty)
    (y : List ℚ) {δ : ℚ} (hδ : 0 < δ) :
    ValidWmemReply K y δ true := by
  obtain ⟨z, hz⟩ := hK
  refine ⟨z, hz, ?_⟩
  have heq : ratListToEuclid 0 y = z := Subsingleton.elim _ _
  rw [heq, sub_self, norm_zero]
  exact_mod_cast hδ.le

/-- **`1`-dimensional 2-query reduction (`0`-axiom base case of GLS Theorem 4.4.4)**: for any
convex `K ⊆ EuclideanSpace ℝ (Fin 1)`, `y : ℚ`, and `0 < δ`, two `WVAL` queries at tolerance
`δ / 3` determine a `ValidWmemReply K [y] δ`. -/
theorem validWmemReply_dim_one_of_two_wval {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : Convex ℝ K) (y : ℚ) {δ : ℚ} (hδ : 0 < δ) {b₁ b₂ : Bool}
    (h₁ : ValidWvalReply K [1] (y - δ / 3) (δ / 3) b₁)
    (h₂ : ValidWvalReply K [-1] (-y - δ / 3) (δ / 3) b₂) :
    ValidWmemReply K [y] δ (b₁ && b₂) := by
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hnorm1 : ∀ u v : EuclideanSpace ℝ (Fin 1), ‖u - v‖ = |u 0 - v 0| := fun u v ↦ by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs]
  have heval_pos : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪ratListToEuclid 1 [1], x⟫ = x 0 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [ratListToEuclid]
  have heval_neg : ∀ x : EuclideanSpace ℝ (Fin 1), ⟪ratListToEuclid 1 [-1], x⟫ = -x 0 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [ratListToEuclid]
  have hy0 : (ratListToEuclid 1 [y]) 0 = (y : ℝ) := by simp [ratListToEuclid]
  cases b₁
  · -- b₁ = false: y ∉ S(K, -δ).
    simp only [Bool.false_and, ValidWmemReply, Bool.false_eq_true, ↓reduceIte]
    intro hy_in
    let x_test : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (y : ℝ) + 2 * (δ : ℝ) / 3
    have hx_in : x_test ∈ innerParallel K ((δ / 3 : ℚ) : ℝ) := by
      intro w hw
      apply hy_in
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm1] at hw
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm1, hy0]
      have hwx : |w 0 - ((y : ℝ) + 2 * (δ : ℝ) / 3)| ≤ (δ : ℝ) / 3 := by
        simpa [x_test] using hw
      rw [abs_le] at hwx ⊢
      constructor <;> linarith
    have hle := h₁ x_test hx_in
    rw [heval_pos] at hle
    change (y : ℝ) + 2 * (δ : ℝ) / 3 ≤ ((y - δ / 3 : ℚ) : ℝ) + ((δ / 3 : ℚ) : ℝ) at hle
    push_cast at hle
    linarith
  · cases b₂
    · -- b₁ = true, b₂ = false: y - 2δ/3 ∈ S(K, -δ/3) contradicts h₂.
      simp only [Bool.and_false, ValidWmemReply, Bool.false_eq_true, ↓reduceIte]
      intro hy_in
      let x_test : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (y : ℝ) - 2 * (δ : ℝ) / 3
      have hx_in : x_test ∈ innerParallel K ((δ / 3 : ℚ) : ℝ) := by
        intro w hw
        apply hy_in
        rw [Metric.mem_closedBall, dist_eq_norm, hnorm1] at hw
        rw [Metric.mem_closedBall, dist_eq_norm, hnorm1, hy0]
        have hwx : |w 0 - ((y : ℝ) - 2 * (δ : ℝ) / 3)| ≤ (δ : ℝ) / 3 := by
          simpa [x_test] using hw
        rw [abs_le] at hwx ⊢
        constructor <;> linarith
      have hle := h₂ x_test hx_in
      rw [heval_neg] at hle
      change -((y : ℝ) - 2 * (δ : ℝ) / 3) ≤ ((-y - δ / 3 : ℚ) : ℝ) + ((δ / 3 : ℚ) : ℝ) at hle
      push_cast at hle
      linarith
    · -- b₁ = true, b₂ = true: z₁ ≥ y - δ and z₂ ≤ y + δ in convex K give y ∈ S(K, δ).
      simp only [Bool.and_self, ValidWmemReply, ↓reduceIte]
      obtain ⟨x₁, ⟨z₁, hz₁, hxz₁⟩, hx₁_ge⟩ := h₁
      obtain ⟨x₂, ⟨z₂, hz₂, hxz₂⟩, hx₂_ge⟩ := h₂
      rw [heval_pos] at hx₁_ge; rw [heval_neg] at hx₂_ge
      rw [hnorm1, abs_le] at hxz₁ hxz₂; push_cast at hx₁_ge hx₂_ge hxz₁ hxz₂
      have hz₁_ge : (y : ℝ) - (δ : ℝ) ≤ z₁ 0 := by linarith
      have hz₂_le : z₂ 0 ≤ (y : ℝ) + (δ : ℝ) := by linarith
      by_cases hy_lt : (y : ℝ) < z₂ 0
      · exact ⟨z₂, hz₂, by rw [hnorm1, hy0, abs_le]; constructor <;> linarith⟩
      · by_cases hz₁_lt : z₁ 0 < (y : ℝ)
        · exact ⟨z₁, hz₁, by rw [hnorm1, hy0, abs_le]; constructor <;> linarith⟩
        · by_cases heq : z₁ 0 = z₂ 0
          · exact ⟨z₁, hz₁, by rw [hnorm1, hy0, abs_le]; constructor <;> linarith⟩
          · have hpos_diff : 0 < z₁ 0 - z₂ 0 :=
              lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr heq).symm
            set t : ℝ := ((y : ℝ) - z₂ 0) / (z₁ 0 - z₂ 0)
            have ht0 : 0 ≤ t := div_nonneg (by linarith) hpos_diff.le
            have ht1 : 0 ≤ 1 - t := by
              dsimp [t]; rw [one_sub_div hpos_diff.ne']; exact div_nonneg (by linarith) hpos_diff.le
            have hz_comb : t • z₁ + (1 - t) • z₂ ∈ K := hconv hz₁ hz₂ ht0 ht1 (by ring)
            refine ⟨t • z₁ + (1 - t) • z₂, hz_comb, ?_⟩
            have hcoord : (t • z₁ + (1 - t) • z₂) 0 = (y : ℝ) := by
              change t * z₁ 0 + (1 - t) * z₂ 0 = (y : ℝ)
              dsimp [t]; field_simp [hpos_diff.ne']; ring
            rw [hnorm1, hy0, hcoord, sub_self, abs_zero]; exact hδR.le

/-- **Sharpness of convexity (`0`-axiom counterexample)**: on the non-convex union
`K = {-2, 2} ⊆ ℝ^1`, both `1`-dimensional `WVAL` queries around `y = 0`, `δ = 1/2` accept, yet
`0 ∉ outerParallel K (1 / 2)`. -/
theorem nonconvex_counterexample_dim_one :
    let z_neg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-2 : ℝ)
    let z_pos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (2 : ℝ)
    let K : Set (EuclideanSpace ℝ (Fin 1)) := {z_neg, z_pos}
    ValidWvalReply K [1] (0 - (1 / 2 : ℚ) / 3) ((1 / 2 : ℚ) / 3) true ∧
      ValidWvalReply K [-1] (-0 - (1 / 2 : ℚ) / 3) ((1 / 2 : ℚ) / 3) true ∧
      ¬ ValidWmemReply K [0] (1 / 2) true := by
  intro z_neg z_pos K
  refine ⟨⟨z_pos, ⟨z_pos, .inr rfl, by norm_num⟩, ?_⟩, ⟨z_neg, ⟨z_neg, .inl rfl, by norm_num⟩, ?_⟩,
    ?_⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_one]; norm_num [ratListToEuclid, z_pos]
  · rw [PiLp.inner_apply, Fin.sum_univ_one]; norm_num [ratListToEuclid, z_neg]
  · simp only [ValidWmemReply, ↓reduceIte]; rintro ⟨z, hz, hnorm⟩
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one] at hnorm
    rcases hz with rfl | rfl <;> · simp [ratListToEuclid, z_neg, z_pos] at hnorm; norm_num at hnorm

/-! ### Encoding Unfolding, Length Bounds, and Polynomial-Time Bridges -/

section EncodingPolyTime

open _root_.Computability PaperLib.Computability.PolyCombinators
open PaperLib.Computability (MultiTapePolyTime encUnary encBool encBits
  computableInPolyTime_of_encode_eq computableInPolyTime_reencode_along instHasCslibEncodingUnary
  polyTime_list_append polyTime_list_cons polyTime_list_drop
  extGcdG extGcdG_eq_gcd computableInPolyTime_extGcdG computableInPolyTime_eq_int)

private abbrev PT := @_root_.Computability.ComputableInPolyTime
private abbrev U1 := unaryUnit
private abbrev PL := @encodeProdList
private abbrev RawB : List Bool → List Bool := id
private abbrev ofEnc := @computableInPolyTime_of_encode_eq
private abbrev reenc := @computableInPolyTime_reencode_along
private abbrev pite := @ComputableInPolyTime.ite

theorem encPair_apply {α β : Type*} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β) :
    encPair e₁ e₂ p = convexFrameBits (e₁ p.1) ++ e₂ p.2 := rfl
theorem encList_nil {α : Type*} (e : α ↪ List Bool) : encList e [] = [false] := rfl
theorem encList_cons {α : Type*} (e : α ↪ List Bool) (a : α) (as : List α) :
    encList e (a :: as) = true :: convexFrameBits (e a) ++ encList e as := rfl
theorem convexEncNat_apply (n : ℕ) : convexEncNat n = Nat.bits n := rfl
theorem encInt_ofNat (n : ℕ) : encInt (n : ℤ) = false :: n.bits := rfl
theorem encInt_negSucc (n : ℕ) : encInt (Int.negSucc n) = true :: n.bits := rfl
theorem encRat_apply (q : ℚ) : convexEncRat q = encPair encInt convexEncNat (q.num, q.den) := rfl
theorem encWvalQuery_apply (w : WvalQuery) :
    encWvalQuery w =
      encPair (encList convexEncRat) (encPair convexEncRat convexEncRat) (w.coeffs, w.rhs, w.tol)
        := rfl
theorem encCenteredWmemInput_apply (x : CenteredWmemInput) :
    encCenteredWmemInput x =
      encPair (encList convexEncRat) (encPair convexEncRat (encPair convexEncRat (encPair (encList
        convexEncRat) convexEncRat)))
        (x.center, x.r, x.R, x.point, x.tol) := rfl
theorem frameBits_eq_flatMap (w : List Bool) :
    convexFrameBits w = w.flatMap (fun b ↦ [true, b]) ++ [false, false] := by
  induction w with | nil => rfl | cons b bs ih => simp [convexFrameBits, ih]
theorem length_convexFrameBits (w : List Bool) : (convexFrameBits w).length = 2 * w.length + 2 := by
  rw [frameBits_eq_flatMap]; simp [Nat.mul_comm]
theorem length_encPair {α β : Type*} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β) :
    (encPair e₁ e₂ p).length = 2 * (e₁ p.1).length + 2 + (e₂ p.2).length := by
  simp [encPair_apply, length_convexFrameBits]
theorem length_le_encPair_left {α β : Type*} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) : (e₁ p.1).length ≤ (encPair e₁ e₂ p).length := by rw [length_encPair]; omega
theorem length_le_encPair_right {α β : Type*} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool)
    (p : α × β) : (e₂ p.2).length ≤ (encPair e₁ e₂ p).length := by rw [length_encPair]; omega
theorem length_encNat (n : ℕ) : (convexEncNat n).length = n.size := by
  rw [convexEncNat_apply, Nat.size_eq_bits_len]
theorem length_encInt_le (z : ℤ) : (encInt z).length ≤ z.natAbs.size + 1 := by
  cases z with
  | ofNat n =>
      change (encInt (n : ℤ)).length ≤ n.size + 1
      rw [encInt_ofNat, List.length_cons, Nat.size_eq_bits_len]
  | negSucc n =>
      have hle : n.size ≤ n.succ.size := Nat.size_le_size (Nat.le_succ n)
      rw [encInt_negSucc, List.length_cons, Nat.size_eq_bits_len, Int.natAbs_negSucc]; omega
theorem size_natAbs_le_length_encInt (z : ℤ) : z.natAbs.size ≤ (encInt z).length := by
  cases z with
  | ofNat n =>
      change n.size ≤ (encInt (n : ℤ)).length
      rw [encInt_ofNat, List.length_cons, Nat.size_eq_bits_len]; omega
  | negSucc n =>
      have hle : (n + 1).size ≤ n.size + 1 := Nat.size_le.mpr (by
        have := Nat.lt_size_self n; have : 2 ^ n.size < 2 ^ (n.size + 1) :=
          Nat.pow_lt_pow_right (by omega) (by omega); omega)
      rw [encInt_negSucc, List.length_cons, Nat.size_eq_bits_len, Int.natAbs_negSucc]; omega
theorem length_encRat_le_size (q : ℚ) :
    (convexEncRat q).length ≤ 2 * q.num.natAbs.size + q.den.size + 4 := by
  rw [encRat_apply, length_encPair]; dsimp only; rw [length_encNat]
  have := length_encInt_le q.num; omega
theorem length_encRat_num_le (q : ℚ) : (encInt q.num).length ≤ (convexEncRat q).length := by
  rw [encRat_apply, length_encPair]; dsimp only; omega
theorem length_encRat_den_le (q : ℚ) : q.den.size ≤ (convexEncRat q).length := by
  rw [encRat_apply, length_encPair]; dsimp only; rw [length_encNat]; omega
theorem size_mul_le_add (a b : ℕ) : (a * b).size ≤ a.size + b.size :=
  Nat.size_le.mpr (by
    have := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
    rwa [← pow_add] at this)
theorem size_add_le_max (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 :=
  Nat.size_le.mpr (by
    have ha := (Nat.lt_size_self a).trans_le
      (Nat.pow_le_pow_right (by omega) (le_max_left _ b.size))
    have hb := (Nat.lt_size_self b).trans_le
      (Nat.pow_le_pow_right (by omega) (le_max_right a.size _))
    rw [pow_succ]; omega)
theorem length_encRat_divInt_le (n d : ℤ) :
    (convexEncRat (Rat.divInt n d)).length ≤ 2 * n.natAbs.size + d.natAbs.size + 5 := by
  by_cases hd : d = 0
  · simp only [hd, Rat.divInt_zero]; have : (convexEncRat 0).length ≤ 5 := by decide
    omega
  · have hprod : (Rat.divInt n d).num.natAbs * d.natAbs = n.natAbs * (Rat.divInt n d).den := by
      have hq : ((Rat.divInt n d).num : ℚ) / ((Rat.divInt n d).den : ℚ) = (n : ℚ) / (d : ℚ) := by
        rw [Rat.num_div_den, Rat.divInt_eq_div]
      have hq' : ((Rat.divInt n d).num : ℚ) * (d : ℚ) = (n : ℚ) * ((Rat.divInt n d).den : ℚ) := by
        rwa [div_eq_div_iff (Nat.cast_ne_zero.mpr (Rat.divInt n d).den_pos.ne')
          (Int.cast_ne_zero.mpr hd)] at hq
      have hmul : ((Rat.divInt n d).num : ℤ) * d = n * ((Rat.divInt n d).den : ℤ) := by
        exact_mod_cast hq'
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
    have hnum : (Rat.divInt n d).num.natAbs ≤ n.natAbs := by
      rcases eq_or_ne n.natAbs 0 with h0 | hpos
      · simp [Int.natAbs_eq_zero.mp h0]
      · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hpos)
          ((Rat.divInt n d).reduced.dvd_of_dvd_mul_right ⟨d.natAbs, hprod.symm⟩)
    have hden : (Rat.divInt n d).den ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
      ((Rat.divInt n d).reduced.symm.dvd_of_dvd_mul_left ⟨n.natAbs, by linarith⟩)
    have hle := length_encRat_le_size (Rat.divInt n d)
    have := Nat.size_le_size hnum; have := Nat.size_le_size hden; omega
theorem length_encRat_add_le (p q : ℚ) :
    (convexEncRat (p + q)).length ≤ 3 * (convexEncRat p).length + 3 * (convexEncRat q).length + 7
      := by
  have hadd : p + q = Rat.divInt (p.num * (q.den : ℤ) + q.num * (p.den : ℤ))
      ((p.den : ℤ) * (q.den : ℤ)) := by
    rw [Rat.divInt_eq_div]; push_cast
    rw [add_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr q.den_pos.ne'),
      mul_comm (q.num : ℚ) (p.den : ℚ), mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr p.den_pos.ne'),
      Rat.num_div_den, Rat.num_div_den]
  rw [hadd]
  have hdiv := length_encRat_divInt_le (p.num * (q.den : ℤ) + q.num * (p.den : ℤ))
    ((p.den : ℤ) * (q.den : ℤ))
  have hpn := (size_natAbs_le_length_encInt p.num).trans (length_encRat_num_le p)
  have hqn := (size_natAbs_le_length_encInt q.num).trans (length_encRat_num_le q)
  have hpd := length_encRat_den_le p; have hqd := length_encRat_den_le q
  have h1 : (p.num * (q.den : ℤ) + q.num * (p.den : ℤ)).natAbs ≤
      p.num.natAbs * q.den + q.num.natAbs * p.den :=
    (Int.natAbs_add_le _ _).trans (by simp [Int.natAbs_mul])
  have hs1 := (Nat.size_le_size h1).trans (size_add_le_max _ _)
  have hs2 := size_mul_le_add p.num.natAbs q.den; have hs3 := size_mul_le_add q.num.natAbs p.den
  have hs4 : ((p.den : ℤ) * (q.den : ℤ)).natAbs.size ≤ p.den.size + q.den.size := by
    simpa [Int.natAbs_mul] using size_mul_le_add p.den q.den
  omega
theorem length_encList_cons {α : Type*} (e : α ↪ List Bool) (a : α) (as : List α) :
    (encList e (a :: as)).length = 2 * (e a).length + 3 + (encList e as).length := by
  simp [encList_cons, length_convexFrameBits]; omega
theorem length_encList_elem_le {α : Type*} (e : α ↪ List Bool) (xs : List α) {x : α}
    (hx : x ∈ xs) : (e x).length ≤ (encList e xs).length := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
      rw [length_encList_cons]; rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · exact (ih hmem).trans (by omega)
theorem length_le_encList {α : Type*} (e : α ↪ List Bool) (xs : List α) :
    xs.length ≤ (encList e xs).length := by
  induction xs with
  | nil => simp [encList_nil]
  | cons a as ih => rw [List.length_cons, length_encList_cons]; omega
theorem length_encList_le {α : Type*} (e : α ↪ List Bool) (xs : List α) {b : ℕ}
    (hb : ∀ x ∈ xs, (e x).length ≤ b) :
    (encList e xs).length ≤ xs.length * (2 * b + 3) + 1 := by
  induction xs with
  | nil => simp [encList_nil]
  | cons a as ih =>
      rw [length_encList_cons, List.length_cons]
      have ha := hb a List.mem_cons_self
      have has := ih fun x hx ↦ hb x (List.mem_cons_of_mem a hx); nlinarith
theorem encCenteredWmemInput_center_length_le (x : CenteredWmemInput) :
    (encList convexEncRat x.center).length ≤ (encCenteredWmemInput x).length := by
  rw [encCenteredWmemInput_apply]
  exact length_le_encPair_left (encList convexEncRat) _ (x.center, x.r, x.R, x.point, x.tol)

theorem exists_total_raw_of_polyTime {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f : α → β} (hf : MultiTapePolyTime f eA eB) :
    ∃ F : List Bool → List Bool,
      ComputableInPolyTime (id : List Bool → List Bool) id F ∧ ∀ a : α, F (eA a) = eB (f a) := by
  classical
  let Q : List Bool → Prop := fun w ↦ ∃ a : α, eA a = w
  let g : {w : List Bool // Q w} → List Bool := fun ⟨_, hw⟩ ↦ eB (f (Classical.choose hw))
  have hg : ComputableInPolyTime ((id : List Bool → List Bool) ∘ Subtype.val) id g :=
    reenc hf (fun hw ↦ Classical.choose hw.property)
      (fun hw ↦ (Classical.choose_spec hw.property).symm) (fun _ ↦ rfl)
  obtain ⟨F, hF, hFeq⟩ := hg.exists_total_bool_list_of_subtype
  exact ⟨F, hF, fun a ↦ by
    have h1 := hFeq (eA a) ⟨a, rfl⟩; dsimp only [g] at h1
    rw [h1, eA.injective (Classical.choose_spec (⟨a, rfl⟩ : Q (eA a)))]⟩
theorem rawExtractBits_frameBits_zero (u v : List Bool) :
    rawExtractBits (convexFrameBits u ++ v) 0 = u := by
  have hg : ∀ p < u.length, (convexFrameBits u ++ v).getD (2 * p) false = true ∧
      (convexFrameBits u ++ v).getD (2 * p + 1) false = u.getD p false := by
    have hfm : ∀ (w : List Bool) (p : ℕ), p < w.length →
        (w.flatMap fun b ↦ [true, b]).getD (2 * p) false = true ∧
        (w.flatMap fun b ↦ [true, b]).getD (2 * p + 1) false = w.getD p false := fun w ↦ by
      induction w with
      | nil => intro _ hp; simp at hp
      | cons _ _ ih =>
          intro p hp; cases p with
          | zero => simp
          | succ k => simpa [Nat.mul_succ, Nat.add_assoc] using ih k (by simpa using hp)
    intro p hp; rw [frameBits_eq_flatMap, List.append_assoc,
      List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega)]
    exact hfm u p hp
  have hg0 : (convexFrameBits u ++ v).getD (2 * u.length) false = false := by
    rw [frameBits_eq_flatMap, List.append_assoc, List.getD_append_right _ _ _ _ (by simp; omega),
      show (u.flatMap fun b ↦ [true, b]).length = 2 * u.length by simp [Nat.mul_comm],
      Nat.sub_self]; rfl
  have hd0 : ∀ p ≤ u.length, rawDelimCount (convexFrameBits u ++ v) p = 0 := fun p hp ↦ by
    rw [rawDelimCount_def, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi; rw [(hg i (by have := List.mem_range.mp hi; omega)).1]; decide
  rw [rawExtractBits_def, show (convexFrameBits u ++ v).length / 2 = u.length + (1 + v.length / 2)
    by
    rw [List.length_append, length_convexFrameBits]; omega, List.range_add, List.flatMap_append,
    show ((List.range u.length).flatMap fun p ↦ if ((convexFrameBits u ++ v).getD (2 * p) false &&
      decide (rawDelimCount (convexFrameBits u ++ v) p = 0)) then [(convexFrameBits u ++ v).getD (2
        * p + 1)
        false] else []) = u by
      rw [List.flatMap_congr (g := fun p ↦ [u.getD p false]) fun p hp ↦ by
        have hp' := List.mem_range.mp hp; rw [(hg p hp').1, (hg p hp').2, hd0 p hp'.le]; rfl,
        show ((List.range u.length).flatMap fun p ↦ [u.getD p false]) =
          (List.range u.length).map fun p ↦ u.getD p false by
          rw [← List.flatMap_singleton' ((List.range u.length).map _), List.flatMap_map]]
      exact List.ext_getElem (by simp) fun i hi _ ↦ by
        simp [List.getElem?_eq_getElem (by simpa using hi : i < u.length)],
    List.flatMap_eq_nil_iff.mpr fun p hp ↦ by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp; cases j with
      | zero => rw [Nat.add_zero, hg0]; rfl
      | succ q =>
          have hpos : 1 ≤ rawDelimCount (convexFrameBits u ++ v) (u.length + (q + 1)) := by
            rw [rawDelimCount_def]; exact List.length_pos_of_mem (a := u.length)
              (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by rw [hg0]; rfl⟩)
          simp [show rawDelimCount (convexFrameBits u ++ v) (u.length + (q + 1)) ≠ 0 by omega],
    List.append_nil]
theorem ptFrameBits : ComputableInPolyTime (id : List Bool → List Bool) id convexFrameBits := by
  have hfm : ∀ w : List Bool, (List.range w.length).flatMap (fun i ↦ [true, w.getD i false]) =
      w.flatMap fun b ↦ [true, b] := fun w ↦ by
    induction w with
    | nil => rfl
    | cons _ _ ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simpa [Function.comp_def] using ih
  exact (polyTime_list_append
    (((plen (computableInPolyTime_id RawB)).build_flatMap_bool
      (polyTime_list_cons (pconst true) (polyTime_list_cons (pget_d pfst psnd) (pconst [])))).of_eq
      (g := fun w ↦ w.flatMap fun b ↦ [true, b]) fun w ↦ by simpa [RawB] using hfm w)
    (pconst [false, false])).of_eq fun w ↦ (frameBits_eq_flatMap w).symm
theorem ptRawPairFst :
    ComputableInPolyTime (id : List Bool → List Bool) id (fun w ↦ rawExtractBits w 0) :=
  ((computableInPolyTime_id RawB).prodMk (pconst 0)).comp computableInPolyTime_rawExtractBits
theorem ptRawPairSnd :
    ComputableInPolyTime (id : List Bool → List Bool) id
      (fun w ↦ w.drop (2 * (rawExtractBits w 0).length + 2)) :=
  polyTime_list_drop (computableInPolyTime_id RawB)
    (padd (pmul (pconst 2) (plen ptRawPairFst)) (pconst 2))
theorem ptPairMk {α β γ αΓ : Type} {ea : α → List αΓ} {eB : β ↪ List Bool} {eC : γ ↪ List Bool}
    {f : α → β} {g : α → γ} (hf : ComputableInPolyTime ea eB f)
    (hg : ComputableInPolyTime ea eC g) :
    ComputableInPolyTime ea (encPair eB eC) (fun x ↦ (f x, g x)) :=
  ofEnc (polyTime_list_append ((ofEnc (ec := RawB) hf fun _ ↦ rfl).comp ptFrameBits)
    (ofEnc (ec := RawB) hg fun _ ↦ rfl)) fun _ ↦ rfl
theorem ptPairFst {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    ComputableInPolyTime (encPair e₁ e₂) e₁ Prod.fst :=
  ofEnc (((computableInPolyTime_id RawB).reencode (ea := encPair e₁ e₂) (fun _ ↦ rfl)).prodMk
    (pconst 0) |>.comp computableInPolyTime_rawExtractBits) fun p ↦ by
    simpa [encPair_apply] using (rawExtractBits_frameBits_zero (e₁ p.1) (e₂ p.2)).symm
theorem ptPairSnd {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) :
    ComputableInPolyTime (encPair e₁ e₂) e₂ Prod.snd := by
  have hid : PT (encPair e₁ e₂) RawB (fun p ↦ encPair e₁ e₂ p) :=
    (computableInPolyTime_id RawB).reencode fun _ ↦ rfl
  have hlen : PT (encPair e₁ e₂) U1 (fun p ↦ 2 * (e₁ p.1).length + 2) :=
    padd (pmul (pconst 2) (plen (ofEnc (ec := RawB) (ptPairFst e₁ e₂) fun _ ↦ rfl))) (pconst 2)
  exact ofEnc (polyTime_list_drop hid hlen) fun p ↦ by simp [encPair_apply, ←
    length_convexFrameBits]

theorem ptUnaryToU1 : ComputableInPolyTime encUnary unaryUnit id :=
  instHasCslibEncodingUnary.of_cslib
theorem ptU1ToUnary : ComputableInPolyTime unaryUnit encUnary id :=
  instHasCslibEncodingUnary.to_cslib
theorem ptToU1 {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea encUnary f) : ComputableInPolyTime ea unaryUnit f :=
  (hf.comp ptUnaryToU1).of_eq fun _ ↦ rfl
private lemma ptNatToBin : PT convexEncNat encodeBinaryNat id :=
  ofEnc (computableInPolyTime_id convexEncNat) fun n ↦ encodeBinaryNat_def n
private lemma ptBinToNat : PT encodeBinaryNat convexEncNat id :=
  ofEnc (computableInPolyTime_id encodeBinaryNat) fun n ↦ (encodeBinaryNat_def n).symm
theorem ptUnaryAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encUnary f) (hg : ComputableInPolyTime ea encUnary g) :
    ComputableInPolyTime ea encUnary (fun x ↦ f x + g x) :=
  (padd (ptToU1 hf) (ptToU1 hg)).comp ptU1ToUnary
theorem ptUnarySub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encUnary f) (hg : ComputableInPolyTime ea encUnary g) :
    ComputableInPolyTime ea encUnary (fun x ↦ f x - g x) :=
  (psub (ptToU1 hf) (ptToU1 hg)).comp ptU1ToUnary
theorem ptUnaryMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encUnary f) (hg : ComputableInPolyTime ea encUnary g) :
    ComputableInPolyTime ea encUnary (fun x ↦ f x * g x) :=
  (pmul (ptToU1 hf) (ptToU1 hg)).comp ptU1ToUnary
theorem ptUnaryEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encUnary f) (hg : ComputableInPolyTime ea encUnary g) :
    ComputableInPolyTime ea encBool (fun x ↦ decide (f x = g x)) :=
  ofEnc (peq (ptToU1 hf) (ptToU1 hg)) fun _ ↦ rfl
theorem ptUnaryLog2 : ComputableInPolyTime encUnary encUnary (Nat.log 2) := by
  have hbin := ptUnaryToU1.comp computableInPolyTime_unary_to_binary
  have hlen : PT encUnary U1 (fun n ↦ (encodeBinaryNat n).length - 1) :=
    psub (hbin.comp (computableInPolyTime_length encodeBinaryNat)) (pconst 1)
  exact (hlen.of_eq fun n ↦ by
    change (encodeBinaryNat n).length - 1 = Nat.log 2 n
    rw [encodeBinaryNat_def, Nat.size_eq_bits_len]
    cases n with
    | zero => simp
    | succ k =>
        have hpos : 0 < k + 1 := Nat.succ_pos k
        have hsz : (k + 1).size = Nat.log 2 (k + 1) + 1 := by
          have hlo := Nat.pow_log_le_self 2 hpos.ne'
          have hhi := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (k + 1)
          have h1 : (k + 1).size ≤ Nat.log 2 (k + 1) + 1 := Nat.size_le.mpr hhi
          have h2 : Nat.log 2 (k + 1) < (k + 1).size := Nat.lt_size.mpr hlo
          omega
        omega).comp ptU1ToUnary
theorem ptBinSize : ComputableInPolyTime convexEncNat encUnary Nat.size :=
  ((computableInPolyTime_length convexEncNat).of_eq (g := Nat.size) length_encNat).comp ptU1ToUnary
theorem ptTwoPowNat : ComputableInPolyTime encUnary convexEncNat (fun n ↦ 2 ^ n) :=
  (ptUnaryToU1.comp computableInPolyTime_two_pow_unary_to_binary).comp ptBinToNat
theorem ptPow4Nat : ComputableInPolyTime encUnary convexEncNat (fun n ↦ 4 ^ n) :=
  ((ptUnaryMul (pconst 2) (computableInPolyTime_id encUnary)).comp ptTwoPowNat).of_eq fun n ↦ by
    simp only [Function.comp_apply, id_eq]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
theorem ptBinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea convexEncNat f) (hg : ComputableInPolyTime ea convexEncNat g) :
    ComputableInPolyTime ea convexEncNat (fun x ↦ f x + g x) :=
  (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_add_nat_binary).comp ptBinToNat
theorem ptBinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea convexEncNat f) (hg : ComputableInPolyTime ea convexEncNat g) :
    ComputableInPolyTime ea convexEncNat (fun x ↦ f x * g x) :=
  (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_mul_nat_binary).comp ptBinToNat
theorem ptBinDiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea convexEncNat f) (hg : ComputableInPolyTime ea convexEncNat g) :
    ComputableInPolyTime ea convexEncNat (fun x ↦ f x / g x) :=
  (((hf.comp ptNatToBin).prodMk (hg.comp ptNatToBin)).comp
    computableInPolyTime_div_nat_binary).comp ptBinToNat

private lemma ofBinaryBits_bits (n : ℕ) : ofBinaryBits n.bits = n := by
  simpa [encodeBinaryNat_def] using ofBinaryBits_encodeBinaryNat n
private lemma ptIntToSigned : PT encInt encodeSignedBinaryInt id := by
  have hid : PT encInt RawB (fun z ↦ encInt z) :=
    (computableInPolyTime_id RawB).reencode fun _ ↦ rfl
  have hval := (hid.comp computableInPolyTime_list_tail).comp computableInPolyTime_ofBinaryBits
  exact (pite (hid.comp computableInPolyTime_list_headD)
    (((hval.comp computableInPolyTime_succ_nat_binary).comp computableInPolyTime_natCast_int).comp
      computableInPolyTime_neg_int)
    (hval.comp computableInPolyTime_natCast_int)).of_eq fun z ↦ by
      cases z with
      | ofNat n =>
          change (if (encInt (n : ℤ)).headD false then _ else _) = (n : ℤ)
          simp [encInt_ofNat, ofBinaryBits_bits]
      | negSucc n =>
          simp only [Function.comp_apply, id_eq, encInt_negSucc, List.headD_cons,
            List.tail_cons, ↓reduceIte, ofBinaryBits_bits]
          rw [Int.negSucc_eq]; omega
private lemma ptSignedToInt : PT encodeSignedBinaryInt encInt id := by
  have hneg := ((computableInPolyTime_id encodeSignedBinaryInt).prodMk
    (pconst (0 : ℤ))).comp computableInPolyTime_lt_int
  have habs := computableInPolyTime_natAbs_int
  have hsub := (habs.prodMk (pconst (eb := encodeBinaryNat) (1 : ℕ))).comp
    computableInPolyTime_sub_nat_binary
  exact ofEnc (pite hneg
    (polyTime_list_cons (pconst true) (ofEnc hsub fun _ ↦ rfl))
    (polyTime_list_cons (pconst false) (ofEnc habs fun _ ↦ rfl))) fun z ↦ by
      cases z with
      | ofNat n =>
          change encInt (n : ℤ) = if decide ((n : ℤ) < 0) then _ else _
          have hn : ¬((n : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg n)
          simp [hn, encInt_ofNat, encodeBinaryNat_def]
      | negSucc n =>
          have hn : (Int.negSucc n : ℤ) < 0 := Int.negSucc_lt_zero n
          simp [hn, encInt_negSucc, encodeBinaryNat_def]
private lemma ptIntToBinary : PT encInt encodeBinaryInt id := by
  have hneg := (ptIntToSigned.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_lt_int
  have habs := ptIntToSigned.comp computableInPolyTime_natAbs_int
  exact ofEnc (polyTime_list_cons hneg (ofEnc habs fun _ ↦ rfl)) fun z ↦ by
    simp [encodeBinaryInt_def]
private lemma ptBinaryToInt : PT encodeBinaryInt encInt id := by
  have hid : PT encodeBinaryInt RawB (fun z ↦ encodeBinaryInt z) :=
    (computableInPolyTime_id RawB).reencode fun _ ↦ rfl
  have hval := (hid.comp computableInPolyTime_list_tail).comp computableInPolyTime_ofBinaryBits
  exact ((pite (hid.comp computableInPolyTime_list_headD)
    ((hval.comp computableInPolyTime_natCast_int).comp computableInPolyTime_neg_int)
    (hval.comp computableInPolyTime_natCast_int)).of_eq fun z ↦ by
      cases z with
      | ofNat n =>
          have hn : ¬((n : ℤ) < 0) := not_lt.mpr (Int.natCast_nonneg n)
          simp [encodeBinaryInt_def, hn, ofBinaryBits_encodeBinaryNat]
      | negSucc n =>
          simp only [Function.comp_apply, encodeBinaryInt_negSucc, List.headD_cons,
            List.tail_cons, ↓reduceIte, ofBinaryBits_encodeBinaryNat]
          rw [Int.negSucc_eq]; omega).comp ptSignedToInt

theorem ptIntNatCast : ComputableInPolyTime convexEncNat encInt (fun n : ℕ ↦ (n : ℤ)) :=
  (ptNatToBin.comp computableInPolyTime_natCast_int).comp ptSignedToInt
theorem ptIntUnaryCast : ComputableInPolyTime encUnary encInt (fun n : ℕ ↦ (n : ℤ)) :=
  ((ptUnaryToU1.comp computableInPolyTime_unary_to_binary).comp
    computableInPolyTime_natCast_int).comp ptSignedToInt
theorem ptIntToNat : ComputableInPolyTime encInt convexEncNat Int.toNat :=
  (ptIntToSigned.comp computableInPolyTime_toNat_int).comp ptBinToNat
theorem ptIntNatAbs : ComputableInPolyTime encInt convexEncNat Int.natAbs :=
  (ptIntToSigned.comp computableInPolyTime_natAbs_int).comp ptBinToNat
theorem ptIntNeg : ComputableInPolyTime encInt encInt Neg.neg :=
  (ptIntToSigned.comp computableInPolyTime_neg_int).comp ptSignedToInt
theorem ptIntTwoPow : ComputableInPolyTime encUnary encInt (fun n ↦ (2 : ℤ) ^ n) :=
  (ptTwoPowNat.comp ptIntNatCast).of_eq fun _ ↦ by simp
theorem ptIntAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encInt f) (hg : ComputableInPolyTime ea encInt g) :
    ComputableInPolyTime ea encInt (fun x ↦ f x + g x) :=
  (((hf.comp ptIntToSigned).prodMk (hg.comp ptIntToSigned)).comp computableInPolyTime_add_int).comp
    ptSignedToInt
theorem ptIntSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encInt f) (hg : ComputableInPolyTime ea encInt g) :
    ComputableInPolyTime ea encInt (fun x ↦ f x - g x) :=
  (((hf.comp ptIntToSigned).prodMk (hg.comp ptIntToSigned)).comp computableInPolyTime_sub_int).comp
    ptSignedToInt
theorem ptIntMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encInt f) (hg : ComputableInPolyTime ea encInt g) :
    ComputableInPolyTime ea encInt (fun x ↦ f x * g x) :=
  (((hf.comp ptIntToSigned).prodMk (hg.comp ptIntToSigned)).comp computableInPolyTime_mul_int).comp
    ptSignedToInt
theorem ptIntLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encInt f) (hg : ComputableInPolyTime ea encInt g) :
    ComputableInPolyTime ea encBool (fun x ↦ decide (f x ≤ g x)) :=
  ofEnc (((hf.comp ptIntToSigned).prodMk (hg.comp ptIntToSigned)).comp computableInPolyTime_le_int)
    fun _ ↦ rfl
theorem ptIntMin {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encInt f) (hg : ComputableInPolyTime ea encInt g) :
    ComputableInPolyTime ea encInt (fun x ↦ min (f x) (g x)) :=
  (pite (ofEnc (ptIntLe hf hg) fun _ ↦ rfl) hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, le_of_not_ge h]
theorem ptIntMax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encInt f) (hg : ComputableInPolyTime ea encInt g) :
    ComputableInPolyTime ea encInt (fun x ↦ max (f x) (g x)) :=
  (pite (ofEnc (ptIntLe hf hg) fun _ ↦ rfl) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp [h]
    · simp [h, le_of_not_ge h]

theorem ptRatNum : ComputableInPolyTime convexEncRat encInt Rat.num :=
  reenc (ptPairFst encInt convexEncNat) (fun q : ℚ ↦ (q.num, q.den)) (fun _ ↦ rfl) (fun _ ↦ rfl)
theorem ptRatDen : ComputableInPolyTime convexEncRat convexEncNat Rat.den :=
  reenc (ptPairSnd encInt convexEncNat) (fun q : ℚ ↦ (q.num, q.den)) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma rat_divInt_num_den_pos (a : ℤ) {b : ℕ} (hb : b ≠ 0) :
    (Rat.divInt a (b : ℤ)).num = a.ediv (Nat.gcd a.natAbs b : ℤ) ∧
    (Rat.divInt a (b : ℤ)).den = b / Nat.gcd a.natAbs b := by
  set g := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hb)
  have hdb : g ∣ b := Nat.gcd_dvd_right ..
  have hed : a.ediv (g : ℤ) * (g : ℤ) = a :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..))
  have hcop : (a.ediv (g : ℤ)).natAbs.Coprime (b / g) := by
    have hmul : (a.ediv (g : ℤ)).natAbs * g = a.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hed
    rw [Nat.eq_div_of_mul_eq_left hg_pos.ne' hmul]; exact Nat.coprime_div_gcd_div_gcd hg_pos
  let q : ℚ := ⟨a.ediv (g : ℤ), b / g,
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdb) hg_pos).ne', hcop⟩
  have hq : Rat.divInt a (b : ℤ) = q := by
    rw [Rat.divInt_eq_div, ← Rat.num_div_den q]
    have h1 : ((a.ediv (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (a : ℚ) := by exact_mod_cast hed
    have h2 : ((b / g : ℕ) : ℚ) * (g : ℚ) = (b : ℚ) := by exact_mod_cast Nat.div_mul_cancel hdb
    change (a : ℚ) / (b : ℚ) = ((a.ediv (g : ℤ) : ℤ) : ℚ) / ((b / g : ℕ) : ℚ)
    rw [← h1, ← h2, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg_pos.ne')]
  simp [hq, q]

theorem ptRatDivInt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn fd : α → ℤ}
    (hfn : ComputableInPolyTime ea encInt fn) (hfd : ComputableInPolyTime ea encInt fd) :
    ComputableInPolyTime ea convexEncRat (fun x ↦ Rat.divInt (fn x) (fd x)) := by
  have hfnS := hfn.comp ptIntToSigned; have hfdS := hfd.comp ptIntToSigned
  have hd0 := (hfdS.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_eq_int
  have hdNeg := (hfdS.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_lt_int
  have hsn := pite hdNeg (hfnS.comp computableInPolyTime_neg_int) hfnS
  have hsd := (pite hdNeg (hfdS.comp computableInPolyTime_neg_int) hfdS).comp
    computableInPolyTime_toNat_int
  have hg := (((hsn.comp computableInPolyTime_natAbs_int).prodMk hsd).comp
    computableInPolyTime_extGcdG).of_eq fun _ ↦ extGcdG_eq_gcd ..
  have hnum := (pite hd0 (pconst (0 : ℤ))
    ((hsn.prodMk (hg.comp computableInPolyTime_natCast_int)).comp
      computableInPolyTime_ediv_int)).comp ptSignedToInt
  have hden := (pite hd0 (pconst (eb := encodeBinaryNat) (1 : ℕ))
    ((hsd.prodMk hg).comp computableInPolyTime_div_nat_binary)).comp ptBinToNat
  refine ofEnc (ptPairMk hnum hden) fun x ↦ ?_
  rw [encRat_apply]; congr 1; simp only [Function.comp_apply, id_eq]
  by_cases h0 : fd x = 0
  · simp [h0]
  · by_cases hlt : fd x < 0
    · obtain ⟨h1, h2⟩ := rat_divInt_num_den_pos (-fn x) (b := (-fd x).toNat) (by omega)
      have hneg : Rat.divInt (fn x) (fd x) = Rat.divInt (-fn x) (((-fd x).toNat : ℕ) : ℤ) := by
        rw [show ((-fd x).toNat : ℤ) = -fd x by omega, Rat.divInt_eq_div, Rat.divInt_eq_div]
        push_cast; rw [neg_div_neg_eq]
      simp only [h0, hlt, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, hneg, h1, h2]
      rfl
    · obtain ⟨h1, h2⟩ := rat_divInt_num_den_pos (fn x) (b := (fd x).toNat) (by omega)
      rw [show Rat.divInt (fn x) (fd x) = Rat.divInt (fn x) (((fd x).toNat : ℕ) : ℤ) by
        rw [show ((fd x).toNat : ℤ) = fd x by omega]]
      simp only [h0, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, h1, h2]; rfl

private lemma ptRatDenZ : PT convexEncRat encInt (fun q ↦ (q.den : ℤ)) := ptRatDen.comp ptIntNatCast
theorem ptRatAdd {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → ℚ}
    (hf : ComputableInPolyTime ea convexEncRat f) (hg : ComputableInPolyTime ea convexEncRat g) :
    ComputableInPolyTime ea convexEncRat (fun x ↦ f x + g x) :=
  (ptRatDivInt (ptIntAdd (ptIntMul (hf.comp ptRatNum) (hg.comp ptRatDenZ))
      (ptIntMul (hg.comp ptRatNum) (hf.comp ptRatDenZ)))
    (ptIntMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [add_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (g x).den_pos.ne'),
        mul_comm ((g x).num : ℚ) ((f x).den : ℚ),
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (f x).den_pos.ne'),
        Rat.num_div_den, Rat.num_div_den]
theorem ptRatSub {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → ℚ}
    (hf : ComputableInPolyTime ea convexEncRat f) (hg : ComputableInPolyTime ea convexEncRat g) :
    ComputableInPolyTime ea convexEncRat (fun x ↦ f x - g x) :=
  (ptRatDivInt (ptIntSub (ptIntMul (hf.comp ptRatNum) (hg.comp ptRatDenZ))
      (ptIntMul (hg.comp ptRatNum) (hf.comp ptRatDenZ)))
    (ptIntMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [sub_div, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (g x).den_pos.ne'),
        mul_comm ((g x).num : ℚ) ((f x).den : ℚ),
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (f x).den_pos.ne'),
        Rat.num_div_den, Rat.num_div_den]
theorem ptRatMul {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → ℚ}
    (hf : ComputableInPolyTime ea convexEncRat f) (hg : ComputableInPolyTime ea convexEncRat g) :
    ComputableInPolyTime ea convexEncRat (fun x ↦ f x * g x) :=
  (ptRatDivInt (ptIntMul (hf.comp ptRatNum) (hg.comp ptRatNum))
    (ptIntMul (hf.comp ptRatDenZ) (hg.comp ptRatDenZ))).of_eq fun _ ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
theorem ptRatDiv {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f g : α → ℚ}
    (hf : ComputableInPolyTime ea convexEncRat f) (hg : ComputableInPolyTime ea convexEncRat g) :
    ComputableInPolyTime ea convexEncRat (fun x ↦ f x / g x) :=
  (ptRatDivInt (ptIntMul (hf.comp ptRatNum) (hg.comp ptRatDenZ))
    (ptIntMul (hf.comp ptRatDenZ) (hg.comp ptRatNum))).of_eq fun x ↦ by
      simp only [Function.comp_apply, Rat.divInt_eq_div]; push_cast
      by_cases hgn : (g x).num = 0
      · rw [hgn, show g x = 0 by rw [← Rat.num_div_den (g x), hgn]; simp]; simp
      · conv_rhs => rw [← Rat.num_div_den (f x), ← Rat.num_div_den (g x)]
        rw [div_div_div_eq, mul_comm ((f x).den : ℚ) ((g x).num : ℚ)]
theorem ptRatLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℚ}
    (hf : ComputableInPolyTime ea convexEncRat f) (hg : ComputableInPolyTime ea convexEncRat g) :
    ComputableInPolyTime ea encBool (fun x ↦ decide (f x ≤ g x)) :=
  (ptIntLe (ptIntMul (hf.comp ptRatNum) (hg.comp ptRatDenZ))
    (ptIntMul (hg.comp ptRatNum) (hf.comp ptRatDenZ))).of_eq fun x ↦ by
      simp only [Function.comp_apply, decide_eq_decide]
      have hiff := div_le_div_iff₀ (a := ((f x).num : ℚ)) (c := ((g x).num : ℚ))
        (Nat.cast_pos.mpr (f x).den_pos) (Nat.cast_pos.mpr (g x).den_pos)
      rw [Rat.num_div_den, Rat.num_div_den] at hiff; rw [hiff]; exact_mod_cast Iff.rfl
theorem ptRatFloor : ComputableInPolyTime convexEncRat encInt Rat.floor :=
  (((ptRatNum.comp ptIntToSigned).prodMk
    ((ptRatDen.comp ptNatToBin).comp computableInPolyTime_natCast_int)).comp
    computableInPolyTime_ediv_int |>.of_eq fun q ↦ by
      dsimp only [Function.comp_apply]
      have hden : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
      refine ((Int.floor_eq_iff (R := ℚ)).mpr ⟨?_, ?_⟩).symm
      · conv_rhs => rw [← Rat.num_div_den q]
        rw [le_div_iff₀ (Nat.cast_pos.mpr q.den_pos)]
        exact_mod_cast Int.ediv_mul_le q.num hden.ne'
      · conv_lhs => rw [← Rat.num_div_den q]
        rw [div_lt_iff₀ (Nat.cast_pos.mpr q.den_pos)]
        have h1 : (q.den : ℤ) * q.num.ediv (q.den : ℤ) + q.num.emod (q.den : ℤ) = q.num :=
          Int.mul_ediv_add_emod q.num (q.den : ℤ)
        have h2 : q.num.emod (q.den : ℤ) < (q.den : ℤ) := Int.emod_lt_of_pos q.num hden
        exact_mod_cast (by nlinarith : q.num < (q.num.ediv (q.den : ℤ) + 1) * (q.den : ℤ))).comp
    ptSignedToInt
private def unframeListStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let b := p.1.1.getD p.1.2 false
  let s0 := p.2.getD 0 false; let s1 := p.2.getD 1 false; let s2 := p.2.getD 2 false
  let acc := p.2.drop 3
  if s0 then p.2
  else if !s1 && !s2 then if b then false :: false :: true :: acc else true :: false :: false :: acc
  else if !s1 && s2 then
    if b then false :: true :: false :: true :: acc else false :: true :: true :: false :: acc
  else if s1 && !s2 then false :: false :: true :: b :: acc
  else false :: false :: false :: b :: acc
private lemma length_iterUnary_unframeListStep (w : List Bool) (k : ℕ) :
    (iterUnary unframeListStep (fun _ ↦ [false, false, false]) w k).length ≤ k + 3 := by
  induction k with
  | zero => rw [iterUnary_zero]; decide
  | succ k ih =>
      rw [iterUnary_succ]; set s := iterUnary unframeListStep (fun _ ↦ [false, false, false]) w k
      dsimp only [unframeListStep]
      have hdrop : (s.drop 3).length = s.length - 3 := List.length_drop
      split_ifs <;> (try simp only [List.length_cons, hdrop]) <;> omega
private lemma iterUnary_unframeListStep_shift (u v init : List Bool) (k : ℕ) :
    iterUnary unframeListStep (fun _ ↦ init) (u ++ v) (u.length + k) =
      iterUnary unframeListStep
        (fun _ ↦ iterUnary unframeListStep (fun _ ↦ init) u u.length) v k := by
  induction k with
  | zero =>
      simp only [Nat.add_zero, iterUnary_zero]
      have hpre : ∀ j ≤ u.length, iterUnary unframeListStep (fun _ ↦ init) (u ++ v) j =
          iterUnary unframeListStep (fun _ ↦ init) u j := by
        intro j hj; induction j with
        | zero => rw [iterUnary_zero, iterUnary_zero]
        | succ j ihj =>
            rw [iterUnary_succ, iterUnary_succ, ihj (by omega)]
            simp only [unframeListStep, List.getD_append u v false j (by omega)]
      exact hpre u.length le_rfl
  | succ k ih =>
      rw [← Nat.add_assoc, iterUnary_succ, iterUnary_succ, ih]
      have hg : (u ++ v).getD (u.length + k) false = v.getD k false := by
        rw [List.getD_append_right u v false (u.length + k) (Nat.le_add_right u.length k),
          Nat.add_sub_cancel_left]
      simp only [unframeListStep, hg]
private lemma iterUnary_unframeListStep_frame (bs acc : List Bool) :
    iterUnary unframeListStep (fun _ ↦ false :: false :: true :: acc) (convexFrameBits bs)
        (convexFrameBits bs).length =
      false :: false :: false :: ((convexFrameBits bs).reverse ++ acc) := by
  induction bs generalizing acc with
  | nil =>
      change iterUnary unframeListStep (fun _ ↦ false :: false :: true :: acc) [false, false] 2 = _
      simp [iterUnary_succ, iterUnary_zero, unframeListStep, convexFrameBits]
  | cons b bs ih =>
      have hsplit : convexFrameBits (b :: bs) = [true, b] ++ convexFrameBits bs := rfl
      rw [hsplit, List.length_append, iterUnary_unframeListStep_shift]
      have h2 : iterUnary unframeListStep (fun _ ↦ false :: false :: true :: acc) [true, b] 2 =
          false :: false :: true :: b :: true :: acc := by
        simp [iterUnary_succ, iterUnary_zero, unframeListStep]
      rw [show ([true, b] : List Bool).length = 2 from rfl, h2, ih]; simp
private lemma iterUnary_unframeListStep_encList {α : Type} (e : α ↪ List Bool) (xs : List α)
    (acc : List Bool) :
    iterUnary unframeListStep (fun _ ↦ false :: false :: false :: acc) (encList e xs)
        (encList e xs).length =
      true :: false :: false :: ((encodeFramedBoolLists (xs.map e)).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rw [encList_nil]; simp [iterUnary_succ, iterUnary_zero, unframeListStep]
  | cons a as ih =>
      rw [encList_cons]
      have hsplit : true :: convexFrameBits (e a) ++ encList e as =
          ([true] ++ convexFrameBits (e a)) ++ encList e as := by simp
      rw [hsplit, List.length_append, iterUnary_unframeListStep_shift,
        List.length_append, iterUnary_unframeListStep_shift]
      have h1 : iterUnary unframeListStep (fun _ ↦ false :: false :: false :: acc) [true] 1 =
          false :: false :: true :: acc := by simp [iterUnary_succ, iterUnary_zero, unframeListStep]
      rw [show ([true] : List Bool).length = 1 from rfl, h1, iterUnary_unframeListStep_frame, ih]
      simp [encodeFramedBoolLists_cons, frameBits_eq_flatMap, List.reverse_append,
        List.append_assoc]
private def unframeListRaw (w : List Bool) : List Bool :=
  ((iterUnary unframeListStep (fun _ ↦ [false, false, false]) w w.length).drop 3).reverse
private lemma encList_eq_flatMap {α : Type} (e : α ↪ List Bool) (xs : List α) :
    encList e xs = (xs.flatMap fun a ↦ true :: convexFrameBits (e a)) ++ [false] := by
  induction xs with | nil => simp [encList_nil] | cons a as ih => simp [encList_cons, ih]
private lemma ptUnframeListRaw : PT RawB RawB unframeListRaw := by
  have hstep : PT (PL (PL RawB U1) RawB) RawB unframeListStep := by
    let pc := @polyTime_list_cons _ _ (PL (PL RawB U1) RawB)
    have h1 : PT (PL (PL RawB U1) RawB) (PL RawB U1) Prod.fst := pfst
    have hS : PT (PL (PL RawB U1) RawB) RawB Prod.snd := psnd
    have hb := pget_d (h1.comp pfst) (h1.comp psnd)
    have hs0 := pget_d hS (pconst 0); have hs1 := pget_d hS (pconst 1)
    have hs2 := pget_d hS (pconst 2); have hacc := polyTime_list_drop hS (pconst 3)
    have hb1 := pite hb (pc (pconst false) (pc (pconst false) (pc (pconst true) hacc)))
      (pc (pconst true) (pc (pconst false) (pc (pconst false) hacc)))
    have hb2 := pite hb
      (pc (pconst false) (pc (pconst true) (pc (pconst false) (pc (pconst true) hacc))))
      (pc (pconst false) (pc (pconst true) (pc (pconst true) (pc (pconst false) hacc))))
    have hb3 := pc (pconst false) (pc (pconst false) (pc (pconst true) (pc hb hacc)))
    have hb4 := pc (pconst false) (pc (pconst false) (pc (pconst false) (pc hb hacc)))
    exact (pite hs0 hS (pite (hs1.not.and hs2.not) hb1
      (pite (hs1.not.and hs2) hb2 (pite (hs1.and hs2.not) hb3 hb4)))).of_eq fun _ ↦ rfl
  have hiter := ComputableInPolyTime.iterate_unary (ea := RawB)
    (plen (computableInPolyTime_id RawB)) (pconst [false, false, false]) hstep
    (Polynomial.X + Polynomial.C 3) fun w j hj ↦ by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, RawB, id_eq] at hj ⊢
      exact (length_iterUnary_unframeListStep w j).trans (by omega)
  exact (polyTime_list_drop hiter (pconst 3)).comp computableInPolyTime_list_reverse
private lemma ptListToFramed {α : Type} (e : α ↪ List Bool) :
    PT (encList e) (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) id :=
  ofEnc (((computableInPolyTime_id RawB).reencode (ea := encList e) (fun _ ↦ rfl)).comp
    ptUnframeListRaw) fun xs ↦ by
      dsimp only [unframeListRaw, Function.comp_apply, id_eq]
      rw [iterUnary_unframeListStep_encList]; simp
private lemma ptFramedToList {α : Type} (e : α ↪ List Bool) :
    PT (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) (encList e) id := by
  have hlen : PT (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) U1 List.length :=
    (reenc computableInPolyTime_framedBoolLists_length (List.map e)
      (fun _ ↦ rfl) (fun _ ↦ rfl)).of_eq fun _ ↦ by simp
  have hget : PT (PL (fun xs : List α ↦ encodeFramedBoolLists (xs.map e)) U1) RawB
      (fun p ↦ (p.1.map e).getD p.2 []) :=
    reenc computableInPolyTime_framedBoolLists_getD (fun p ↦ (p.1.map e, p.2))
      (fun _ ↦ by simp [encodeProdList_def]) (fun _ ↦ rfl)
  have hfm := hlen.build_flatMap_bool (polyTime_list_cons (pconst true) (hget.comp ptFrameBits))
  refine ofEnc (polyTime_list_append hfm (pconst [false])) fun xs ↦ ?_
  rw [encList_eq_flatMap]; congr 1
  have hrange : (List.range xs.length).flatMap (fun i ↦ true :: convexFrameBits ((xs.map e).getD i
    [])) =
      xs.flatMap fun a ↦ true :: convexFrameBits (e a) := by
    induction xs with
    | nil => rfl
    | cons a as ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simpa [Function.comp_def] using ih
  exact hrange.symm
theorem ptListLength {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (encList e) encUnary List.length :=
  ((ptListToFramed e).comp ((reenc computableInPolyTime_framedBoolLists_length (List.map e)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).of_eq fun _ ↦ by simp)).comp ptU1ToUnary
theorem ptListIsEmpty {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (encList e) encBool List.isEmpty :=
  (ptUnaryEq (ptListLength e) (pconst 0)).of_eq fun xs ↦ by cases xs <;> simp
theorem ptListGetD {α : Type} (e : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encodeProdList (encList e) unaryUnit) e (fun p ↦ p.1.getD p.2 d) := by
  have hlen : PT (encList e) U1 List.length := ptToU1 (ptListLength e)
  have hraw : PT (PL (encList e) U1) RawB (fun p ↦ (p.1.map e).getD p.2 []) :=
    ((pfst.comp (ptListToFramed e)).prodMk psnd).comp
      (reenc computableInPolyTime_framedBoolLists_getD (fun p ↦ (p.1.map e, p.2))
        (fun _ ↦ by simp [encodeProdList_def]) (fun _ ↦ rfl))
  refine ofEnc (pite (plt psnd (pfst.comp hlen)) hraw (pconst (e d))) fun p ↦ ?_
  by_cases hi : p.2 < p.1.length <;> simp [hi, List.getD_eq_getElem?_getD]
theorem ptListBuildRange {α β αΓ : Type} {ea : α → List αΓ} {eB : β ↪ List Bool}
    {n : α → ℕ} {f : α × ℕ → β} (hn : ComputableInPolyTime ea unaryUnit n)
    (hf : ComputableInPolyTime (encodeProdList ea unaryUnit) eB f) :
    ComputableInPolyTime ea (encList eB) (fun x ↦ (List.range (n x)).map fun i ↦ f (x, i)) :=
  (ofEnc (ec := fun xs : List β ↦ encodeFramedBoolLists (xs.map eB))
    (computableInPolyTime_framedBoolLists_build hn (ofEnc (ec := RawB) hf fun _ ↦ rfl)) fun _ ↦ by
      simp [List.map_map, Function.comp_def]).comp (ptFramedToList eB)
theorem ptListMap {α β γ αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {eB : β ↪ List Bool} {eC : γ ↪ List Bool} {l : α → List β} {f : α × β → γ} (d : β)
    (hl : ComputableInPolyTime ea (encList eB) l)
    (hf : ComputableInPolyTime (encodeProdList ea eB) eC f) :
    ComputableInPolyTime ea (encList eC) (fun x ↦ (l x).map fun b ↦ f (x, b)) :=
  (ptListBuildRange (ptToU1 (hl.comp (ptListLength eB)))
    ((pfst.prodMk (((pfst.comp hl).prodMk psnd).comp (ptListGetD eB d))).comp hf)).of_eq fun x ↦ by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      have hi' : i < (l x).length := by simpa using hi
      simp [hi', List.getD_eq_getElem?_getD]
theorem ptListCons {α : Type} (e : α ↪ List Bool) :
    ComputableInPolyTime (encPair e (encList e)) (encList e) (fun p ↦ p.1 :: p.2) :=
  ofEnc (polyTime_list_cons (pconst true) (polyTime_list_append
    ((ofEnc (ec := RawB) (ptPairFst e (encList e)) fun _ ↦ rfl).comp ptFrameBits)
    (ofEnc (ec := RawB) (ptPairSnd e (encList e)) fun _ ↦ rfl))) fun _ ↦ by simp [encList_cons]
theorem ptListReverse {α : Type} (e : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encList e) (encList e) List.reverse := by
  have hlen : PT (encList e) U1 List.length := ptToU1 (ptListLength e)
  have hidx : PT (PL (encList e) U1) U1 (fun p ↦ p.1.length - 1 - p.2) :=
    psub (psub (pfst.comp hlen) (pconst 1)) psnd
  exact (ptListBuildRange hlen ((pfst.prodMk hidx).comp (ptListGetD e d))).of_eq fun xs ↦ by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < xs.length := by simpa using hi
    have hlt : xs.length - 1 - i < xs.length := by omega
    simp [List.getD_eq_getElem?_getD, hlt, List.getElem_reverse]
theorem ptListReplicate {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eB : β ↪ List Bool}
    {n : α → ℕ} {v : α → β} (hn : ComputableInPolyTime ea encUnary n)
    (hv : ComputableInPolyTime ea eB v) :
    ComputableInPolyTime ea (encList eB) (fun x ↦ List.replicate (n x) (v x)) :=
  (ptListBuildRange (ptToU1 hn) (pfst.comp hv)).of_eq fun _ ↦
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
theorem ptListZip {α β : Type} (eA : α ↪ List Bool) (eB : β ↪ List Bool) (dA : α) (dB : β) :
    ComputableInPolyTime (encPair (encList eA) (encList eB)) (encList (encPair eA eB))
      (fun p ↦ p.1.zip p.2) := by
  have h1 := ptPairFst (encList eA) (encList eB); have h2 := ptPairSnd (encList eA) (encList eB)
  have hl1 := ptToU1 (h1.comp (ptListLength eA)); have hl2 := ptToU1 (h2.comp (ptListLength eB))
  have hmin : PT (encPair (encList eA) (encList eB)) U1 (fun p ↦ min p.1.length p.2.length) :=
    (pite (ple hl1 hl2) hl1 hl2).of_eq fun _ ↦ by simp [min_def]
  have hbody := ptPairMk (((pfst.comp h1).prodMk psnd).comp (ptListGetD eA dA))
    (((pfst.comp h2).prodMk psnd).comp (ptListGetD eB dB))
  exact (ptListBuildRange hmin hbody).of_eq fun p ↦ by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi1 : i < p.1.length := (by simpa using hi : i < min p.1.length p.2.length).trans_le
      (min_le_left _ _)
    have hi2 : i < p.2.length := (by simpa using hi : i < min p.1.length p.2.length).trans_le
      (min_le_right _ _)
    simp [List.getD_eq_getElem?_getD, hi1, hi2]
theorem ptListZipIdx {α : Type} (eA : α ↪ List Bool) (dA : α) :
    ComputableInPolyTime (encList eA) (encList (encPair eA encUnary)) List.zipIdx := by
  have hlen := ptToU1 (ptListLength eA)
  have hbody := ptPairMk (ptListGetD eA dA) (psnd.comp ptU1ToUnary)
  exact (ptListBuildRange hlen hbody).of_eq fun xs ↦ by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < xs.length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, hi']
theorem ptBinListSum : ComputableInPolyTime (encList convexEncNat) convexEncNat List.sum := by
  have hto : PT (encList convexEncNat) encodeBinaryNatList id :=
    ofEnc (ptListToFramed convexEncNat) fun xs ↦ by
      rw [encodeBinaryNatList_eq_encodeFramedBoolLists]
      congr 1; exact List.map_congr_left fun n _ ↦ encodeBinaryNat_def n
  exact (hto.comp computableInPolyTime_sum_binNatList).comp ptBinToNat

private lemma ptListToBinIntList : PT (encList encInt) encodeBinaryIntList id :=
  ofEnc (computableInPolyTime_framedBoolLists_build (ptToU1 (ptListLength encInt))
    (ofEnc (ec := RawB) ((ptListGetD encInt 0).comp ptIntToBinary) fun _ ↦ rfl)) fun xs ↦ by
    rw [encodeBinaryIntList_def]; congr 1
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hi' : i < xs.length := by simpa using hi
    simp [List.getD_eq_getElem?_getD, hi']
theorem ptIntListSum : ComputableInPolyTime (encList encInt) encInt List.sum :=
  (ptListToBinIntList.comp computableInPolyTime_binaryIntList_sum).comp ptBinaryToInt
theorem ptIntListProd : ComputableInPolyTime (encList encInt) encInt List.prod :=
  (ptListToBinIntList.comp computableInPolyTime_binaryIntList_prod).comp ptBinaryToInt
private abbrev cwiTuple (x : CenteredWmemInput) := (x.center, x.r, x.R, x.point, x.tol)
theorem encWvalQuery_mk_polyTime {α αΓ : Type} {ea : α → List αΓ}
    {c : α → List ℚ} {γ ε : α → ℚ}
    (hc : ComputableInPolyTime ea (encList convexEncRat) c) (hγ : ComputableInPolyTime ea
      convexEncRat γ)
    (hε : ComputableInPolyTime ea convexEncRat ε) :
    ComputableInPolyTime ea encWvalQuery (fun x ↦ ⟨c x, γ x, ε x⟩) :=
  ofEnc (ptPairMk hc (ptPairMk hγ hε)) fun _ ↦ rfl
theorem encCenteredWmemInput_center_polyTime :
    ComputableInPolyTime encCenteredWmemInput (encList convexEncRat) CenteredWmemInput.center :=
  reenc (ptPairFst (encList convexEncRat) _) cwiTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
theorem encCenteredWmemInput_r_polyTime :
    ComputableInPolyTime encCenteredWmemInput convexEncRat CenteredWmemInput.r :=
  reenc ((ptPairSnd (encList convexEncRat) _).comp (ptPairFst convexEncRat _)) cwiTuple (fun _ ↦
    rfl)
    (fun _ ↦ rfl)
theorem encCenteredWmemInput_R_polyTime :
    ComputableInPolyTime encCenteredWmemInput convexEncRat CenteredWmemInput.R :=
  reenc (((ptPairSnd (encList convexEncRat) _).comp (ptPairSnd convexEncRat _)).comp (ptPairFst
    convexEncRat _))
    cwiTuple (fun _ ↦ rfl) (fun _ ↦ rfl)
theorem encCenteredWmemInput_point_polyTime :
    ComputableInPolyTime encCenteredWmemInput (encList convexEncRat) CenteredWmemInput.point :=
  reenc ((((ptPairSnd (encList convexEncRat) _).comp (ptPairSnd convexEncRat _)).comp
    (ptPairSnd convexEncRat _)).comp (ptPairFst (encList convexEncRat) convexEncRat)) cwiTuple (fun
      _ ↦ rfl)
    (fun _ ↦ rfl)
theorem encCenteredWmemInput_tol_polyTime :
    ComputableInPolyTime encCenteredWmemInput convexEncRat CenteredWmemInput.tol :=
  reenc ((((ptPairSnd (encList convexEncRat) _).comp (ptPairSnd convexEncRat _)).comp
    (ptPairSnd convexEncRat _)).comp (ptPairSnd (encList convexEncRat) convexEncRat)) cwiTuple (fun
      _ ↦ rfl)
    (fun _ ↦ rfl)

end EncodingPolyTime

/-! ### Adaptive Word-Query Trees and Deterministic Oracle-PPT Certificates -/

/-- Adaptive binary word-query computation tree over channel type `Operation` returning `β`. -/
inductive WordQueryComp (Operation β : Type) where
  /-- Halt with output `out`. -/
  | pure (out : β) : WordQueryComp Operation β
  /-- Issue request `req` on channel `op` and branch on the reply word. -/
  | query (op : Operation) (req : List Bool) (cont : List Bool → WordQueryComp Operation β) :
      WordQueryComp Operation β

namespace WordQueryComp
/-- Functorial postprocessing on a `WordQueryComp`. -/
@[expose] def map {Operation β γ : Type} (f : β → γ) :
    WordQueryComp Operation β → WordQueryComp Operation γ
  | .pure out => .pure (f out)
  | .query op req cont => .query op req fun r ↦ (cont r).map f
/-- Sequential adaptive composition on `WordQueryComp`. -/
@[expose] def bind {Operation β γ : Type} :
    WordQueryComp Operation β → (β → WordQueryComp Operation γ) → WordQueryComp Operation γ
  | .pure out, g => g out
  | .query op req cont, g => .query op req fun r ↦ (cont r).bind g
/-- Bounded adaptive iteration of a state-dependent word-query computation. -/
@[expose] def iterate {Operation State : Type} :
    ℕ → (State → WordQueryComp Operation State) → State → WordQueryComp Operation State
  | 0, _, init => .pure init
  | n + 1, step, init => (iterate n step init).bind step
/-- Interpret a `WordQueryComp` against a deterministic word oracle. -/
@[expose] def interpret {Operation β : Type} (oracle : Operation × List Bool → List Bool) :
    WordQueryComp Operation β → β
  | .pure out => out
  | .query op req cont => (cont (oracle (op, req))).interpret oracle
/-- Set of outputs reachable under some sequence of oracle replies. -/
@[expose] def support {Operation β : Type} : WordQueryComp Operation β → Set β
  | .pure out => {out}
  | .query _ _ cont => ⋃ r : List Bool, (cont r).support
theorem bind_assoc {Operation β γ δ : Type} (c : WordQueryComp Operation β)
    (f : β → WordQueryComp Operation γ) (g : γ → WordQueryComp Operation δ) :
    (c.bind f).bind g = c.bind fun x ↦ (f x).bind g := by
  induction c with | pure _ => rfl | query _ _ _ ih => simp [bind, ih]
theorem iterate_succ_bind {Operation State : Type} (n : ℕ)
    (step : State → WordQueryComp Operation State) (init : State) :
    iterate (n + 1) step init = (step init).bind (iterate n step) := by
  induction n generalizing init with
  | zero =>
      simp only [iterate]
      have : ∀ c : WordQueryComp Operation State, c.bind .pure = c := fun c ↦ by
        induction c with | pure _ => rfl | query _ _ _ ih => simp [bind, ih]
      exact (this (step init)).symm
  | succ n ih => change (iterate (n + 1) step init).bind step = _; rw [ih init, bind_assoc]; rfl
@[simp] theorem interpret_pure {Operation β : Type}
    (oracle : Operation × List Bool → List Bool) (x : β) : interpret oracle (.pure x) = x := rfl
@[simp] theorem interpret_map {Operation β γ : Type} (oracle : Operation × List Bool → List Bool)
    (f : β → γ) (c : WordQueryComp Operation β) :
    interpret oracle (c.map f) = f (interpret oracle c) := by
  induction c with | pure _ => rfl | query _ _ _ ih => simp [map, interpret, ih]
@[simp] theorem interpret_bind {Operation β γ : Type} (oracle : Operation × List Bool → List Bool)
    (c : WordQueryComp Operation β) (g : β → WordQueryComp Operation γ) :
    interpret oracle (c.bind g) = interpret oracle (g (interpret oracle c)) := by
  induction c with | pure _ => rfl | query _ _ _ ih => simp [bind, interpret, ih]
theorem mem_support_map {Operation β γ : Type} {f : β → γ} {c : WordQueryComp Operation β}
    {y : γ} : y ∈ (c.map f).support ↔ ∃ x ∈ c.support, f x = y := by
  induction c with
  | pure _ => simp [map, support, eq_comm]
  | query _ _ _ ih =>
      simp only [map, support, Set.mem_iUnion, ih]
      exact ⟨fun ⟨r, x, hx, hfx⟩ ↦ ⟨x, ⟨r, hx⟩, hfx⟩, fun ⟨x, ⟨r, hx⟩, hfx⟩ ↦ ⟨r, x, hx, hfx⟩⟩
theorem mem_support_bind {Operation β γ : Type} {c : WordQueryComp Operation β}
    {g : β → WordQueryComp Operation γ} {z : γ} :
    z ∈ (c.bind g).support ↔ ∃ y ∈ c.support, z ∈ (g y).support := by
  induction c with
  | pure _ => simp [bind, support]
  | query _ _ _ ih =>
      simp only [bind, support, Set.mem_iUnion, ih]
      exact ⟨fun ⟨r, y, hy, hz⟩ ↦ ⟨y, ⟨r, hy⟩, hz⟩, fun ⟨y, ⟨r, hy⟩, hz⟩ ↦ ⟨r, y, hy, hz⟩⟩
end WordQueryComp

/-- Characteristic 1-bit word oracle for a binary language `A : Set (List Bool)`. -/
@[expose] noncomputable def convexLanguageOracle {Operation : Type} (A : Set (List Bool))
    (q : Operation × List Bool) : List Bool := [@decide (q.2 ∈ A) (Classical.propDecidable _)]

/-- One transition outcome of a deterministic binary word-query oracle machine. -/
inductive OracleAction where
  /-- Halt and emit encoded output bitstring `out`. -/
  | halt (out : List Bool) : OracleAction
  /-- Take an internal transition to binary machine state `next`. -/
  | internal (next : List Bool) : OracleAction
  /-- Issue oracle query `req` and read only the first `replyCap` bits of the reply. -/
  | query (req : List Bool) (replyCap : ℕ) : OracleAction
  deriving DecidableEq

/-- Prefix-free binary embedding of `OracleAction`. -/
@[expose] def encOracleAction : OracleAction ↪ List Bool where
  toFun
    | .halt out => false :: out
    | .internal next => true :: false :: next
    | .query req cap => true :: true ::
        encPair PaperLib.Computability.encBits PaperLib.Computability.encUnary (req, cap)
  inj' a b h := by
    cases a <;> cases b <;> simp only [List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false,
      false_and, true_and] at h
    · exact congrArg OracleAction.halt h
    · exact congrArg OracleAction.internal h
    · have hp := (encPair PaperLib.Computability.encBits
        PaperLib.Computability.encUnary).injective h
      exact congrArg₂ OracleAction.query (congrArg Prod.fst hp) (congrArg Prod.snd hp)

theorem encOracleAction_halt (out : List Bool) : encOracleAction (.halt out) = false :: out := rfl
theorem encOracleAction_internal (next : List Bool) :
    encOracleAction (.internal next) = true :: false :: next := rfl
theorem encOracleAction_query (req : List Bool) (cap : ℕ) :
    encOracleAction (.query req cap) = true :: true ::
      encPair PaperLib.Computability.encBits PaperLib.Computability.encUnary (req, cap) := rfl

/-- A deterministic binary word-query oracle machine with explicit step budget, binary tape state,
transition function, and reply update. -/
structure OracleMachine where
  /-- Maximum number of transitions (internal + oracle queries) on binary input `x`. -/
  budget : List Bool → ℕ
  /-- Initial binary tape state on input `x`. -/
  init : List Bool → List Bool
  /-- Transition function on `(input, state)`. -/
  step : List Bool × List Bool → OracleAction
  /-- Next binary tape state after receiving truncated oracle reply `reply.take cap`. -/
  onReply : (List Bool × List Bool) × List Bool → List Bool

/-- `M.Execs x B k s c` asserts that starting from binary state `s` on input `x`, `M` halts
within `k` steps with every visited state of length `≤ B`, realizing the word-query tree `c`
exactly against every (stateless or stateful) oracle. -/
inductive OracleMachine.Execs (M : OracleMachine) (x : List Bool) (B : ℕ) :
    ℕ → List Bool → WordQueryComp Unit (List Bool) → Prop where
  /-- Halt in one step from a state of length `≤ B`. -/
  | halt {k s out} : s.length ≤ B → M.step (x, s) = .halt out →
      M.Execs x B (k + 1) s (.pure out)
  /-- Internal transition preserving the state-length bound `B`. -/
  | internal {k s s' c} : s.length ≤ B → M.step (x, s) = .internal s' →
      M.Execs x B k s' c → M.Execs x B (k + 1) s c
  /-- Oracle query step preserving `B` on every truncated reply `r.take cap`. -/
  | query {k s req cap cont} : s.length ≤ B → M.step (x, s) = .query req cap →
      (∀ r, M.Execs x B k (M.onReply ((x, s), r.take cap)) (cont r)) →
      M.Execs x B (k + 1) s (.query () req cont)

/-- Uniform deterministic strict polynomial-time word-query oracle computability (`IsOraclePPTOn`):
there exist a polynomial-time `OracleMachine` (every component certified in `ComputableInPolyTime`
on Mathlib's multi-stack Turing machine model) and a polynomial state-length bound `S` such that on
every input `a`, `M` executes within `M.budget (input a)` steps with all visited states of length
`≤ S.eval (input a).length` and realizes `(program a).map output` exactly. -/
@[expose] def IsOraclePPTOn {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → WordQueryComp Unit β) : Prop :=
  ∃ (M : OracleMachine) (S : Polynomial ℕ),
    _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool)
      _root_.Computability.unaryUnit M.budget ∧
    _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool) id M.init ∧
    _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList (id : List Bool → List Bool) id)
      encOracleAction M.step ∧
    _root_.Computability.ComputableInPolyTime
      (_root_.Computability.encodeProdList
        (_root_.Computability.encodeProdList (id : List Bool → List Bool) id) id) id M.onReply ∧
    ∀ a, M.Execs (input a) (S.eval (input a).length) (M.budget (input a))
      (M.init (input a)) ((program a).map output)

theorem OracleMachine.Execs.mono {M : OracleMachine} {x s : List Bool} {B₁ B₂ k₁ k₂ : ℕ}
    {c : WordQueryComp Unit (List Bool)} (h : M.Execs x B₁ k₁ s c)
    (hB : B₁ ≤ B₂) (hk : k₁ ≤ k₂) : M.Execs x B₂ k₂ s c := by
  induction h generalizing k₂ with
  | halt hs hst =>
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k₂)
      exact .halt (hs.trans hB) hst
  | internal hs hst _ ih =>
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k₂)
      exact .internal (hs.trans hB) hst (ih (by omega))
  | query hs hst _ ih =>
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k₂)
      exact .query (hs.trans hB) hst fun r ↦ ih r (by omega)

end PaperLib.Complexity

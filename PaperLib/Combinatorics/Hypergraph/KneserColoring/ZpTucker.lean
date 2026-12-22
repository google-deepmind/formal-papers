module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Hypergraph.KneserColoring.ZpJoin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# Combinatorial $\mathbb{Z}/p\mathbb{Z}$-Tucker Lemma

This module establishes Meunier's combinatorial $\mathbb{Z}/p\mathbb{Z}$-Tucker lemma (under
standard Lean axioms) from the second-barycentric-subdivision join obstruction
`ZpJoin.no_equivariant_map_sd2_join_of_card_lt`:

1. **Partial $\mathbb{Z}/p\mathbb{Z}$-vectors and face poset**:
   `ZpTucker.FaceLE`, `ZpTucker.shiftVec`, `ZpTucker.NonzeroZpVec`, `ZpTucker.shiftNonzeroVec`,
   `ZpTucker.vecSupport`, and `ZpTucker.vecFiber`, together with support/fiber equivariance,
   disjointness, and cardinality decomposition.
2. **Combinatorial $\mathbb{Z}/p\mathbb{Z}$-Tucker lemma (`ZpTucker.zp_tucker`)**:
   for prime `p`, parameters `m₁, m₂ : ℕ`, finite index type `ι` with
   `m₁ + m₂ * (p - 1) < Fintype.card ι`, and any `ZMod p`-equivariant labeling
   `(α, β) : NonzeroZpVec ι p → ZMod p × (Fin m₁ ⊕ Fin m₂)`, either there exist `x ≼ y` in the
   same `Fin m₁` class with distinct `ZMod p` signs, or there exists an inclusion chain
   `x₀ ≼ ⋯ ≼ x_{p - 1}` in a single `Fin m₂` class attaining all `p` distinct `ZMod p` signs.
3. **Sharpness at threshold (`ZpTucker.exists_zp_tucker_threshold_counterexample`)**:
   for all `m₁, m₂ : ℕ` and `2 ≤ p`, the dimension bound `m₁ + m₂ * (p - 1) < Fintype.card ι` is
   sharp and fails on `Fin m₁ ⊕ (Fin m₂ × Fin (p - 1))`.

## Main declarations

- `ZpTucker.FaceLE`, `ZpTucker.NonzeroZpVec`, `ZpTucker.vecSupport`, `ZpTucker.vecFiber`
- `ZpTucker.zp_tucker`
- `ZpTucker.exists_zp_tucker_threshold_counterexample`

## References

* Andrei Krokhin, Danny Vagnozzi, *Approximating 1-in-3 SAT by linearly ordered hypergraph
  3-colouring is NP-hard*, arXiv:2508.14606 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ZpTucker

/-! ### 1. Partial $\mathbb{Z}/p\mathbb{Z}$-Vectors, Supports, and Fibers -/

section PosetAndFibers

/-- Face partial order on partial `ZMod p`-vectors `ι → Option (ZMod p)`: `FaceLE x y` holds iff
every active coordinate of `x` carries the same `ZMod p` value in `y`. -/
@[expose]
def FaceLE {ι : Type*} {p : ℕ} (x y : ι → Option (ZMod p)) : Prop :=
  ∀ i g, x i = some g → y i = some g

/-- Definitional unfolding of `ZpTucker.FaceLE`. -/
theorem faceLE_def {ι : Type*} {p : ℕ} (x y : ι → Option (ZMod p)) :
    FaceLE x y = (∀ i g, x i = some g → y i = some g) := by rfl

@[simp, grind =]
theorem faceLE_iff {ι : Type*} {p : ℕ} {x y : ι → Option (ZMod p)} :
    FaceLE x y ↔ ∀ i g, x i = some g → y i = some g := by rfl

theorem faceLE_refl {ι : Type*} {p : ℕ} (x : ι → Option (ZMod p)) : FaceLE x x :=
  fun _ _ h ↦ h

theorem faceLE_trans {ι : Type*} {p : ℕ} {x y z : ι → Option (ZMod p)}
    (hxy : FaceLE x y) (hyz : FaceLE y z) : FaceLE x z :=
  fun i g h ↦ hyz i g (hxy i g h)

theorem faceLE_antisymm {ι : Type*} {p : ℕ} {x y : ι → Option (ZMod p)}
    (hxy : FaceLE x y) (hyx : FaceLE y x) : x = y := by
  funext i
  cases hx : x i with
  | none =>
    cases hy : y i with
    | none => rfl
    | some g => exact absurd (hyx i g hy) (by simp [hx])
  | some g => exact (hxy i g hx).symm

/-- Coordinatewise `ZMod p`-shift on partial `ZMod p`-vectors `ι → Option (ZMod p)`. -/
@[expose]
def shiftVec {ι : Type*} {p : ℕ} (g : ZMod p) (x : ι → Option (ZMod p)) (i : ι) :
    Option (ZMod p) :=
  (x i).map (g + ·)

@[simp, grind =]
theorem shiftVec_apply {ι : Type*} {p : ℕ} (g : ZMod p) (x : ι → Option (ZMod p)) (i : ι) :
    shiftVec g x i = (x i).map (g + ·) := by rfl

@[simp]
theorem shiftVec_zero {ι : Type*} {p : ℕ} (x : ι → Option (ZMod p)) :
    shiftVec (0 : ZMod p) x = x := by
  funext i; dsimp only [shiftVec]; cases x i <;> simp

@[simp]
theorem shiftVec_add {ι : Type*} {p : ℕ} (g h : ZMod p) (x : ι → Option (ZMod p)) :
    shiftVec (g + h) x = shiftVec g (shiftVec h x) := by
  funext i; dsimp only [shiftVec]; cases x i <;> simp [add_assoc]

theorem shiftVec_eq_none_iff {ι : Type*} {p : ℕ} (g : ZMod p) (x : ι → Option (ZMod p)) (i : ι) :
    shiftVec g x i = none ↔ x i = none := by
  simp [shiftVec_apply]

/-- Nonzero partial `ZMod p`-vectors over `ι` (`{x : ι → Option (ZMod p) // ∃ i, x i ≠ none}`). -/
abbrev NonzeroZpVec (ι : Type*) (p : ℕ) : Type _ :=
  { x : ι → Option (ZMod p) // ∃ i, x i ≠ none }

/-- Coordinatewise `ZMod p`-shift on `ZpTucker.NonzeroZpVec ι p`. -/
@[expose]
def shiftNonzeroVec {ι : Type*} {p : ℕ} (g : ZMod p) (x : NonzeroZpVec ι p) : NonzeroZpVec ι p :=
  ⟨shiftVec g x.val, let ⟨i, hi⟩ := x.property; ⟨i, by simpa using hi⟩⟩

@[simp, grind =]
theorem shiftNonzeroVec_coe {ι : Type*} {p : ℕ} (g : ZMod p) (x : NonzeroZpVec ι p) :
    (shiftNonzeroVec g x).val = shiftVec g x.val := by rfl

@[simp]
theorem shiftNonzeroVec_zero {ι : Type*} {p : ℕ} (x : NonzeroZpVec ι p) :
    shiftNonzeroVec (0 : ZMod p) x = x :=
  Subtype.ext (shiftVec_zero x.val)

@[simp]
theorem shiftNonzeroVec_add {ι : Type*} {p : ℕ} (g h : ZMod p) (x : NonzeroZpVec ι p) :
    shiftNonzeroVec (g + h) x = shiftNonzeroVec g (shiftNonzeroVec h x) :=
  Subtype.ext (shiftVec_add g h x.val)

/-- Support `{i : ι | x i ≠ none}` of a partial `ZMod p`-vector over a finite index type. -/
@[expose]
def vecSupport {ι : Type*} [Fintype ι] {p : ℕ} (x : ι → Option (ZMod p)) : Finset ι :=
  Finset.univ.filter fun i ↦ x i ≠ none

@[simp, grind =]
theorem mem_vecSupport {ι : Type*} [Fintype ι] {p : ℕ} {x : ι → Option (ZMod p)} {i : ι} :
    i ∈ vecSupport x ↔ x i ≠ none := by
  simp [vecSupport]

theorem vecSupport_nonempty {ι : Type*} [Fintype ι] {p : ℕ} (x : NonzeroZpVec ι p) :
    (vecSupport x.val).Nonempty :=
  let ⟨i, hi⟩ := x.property
  ⟨i, mem_vecSupport.mpr hi⟩

@[simp]
theorem vecSupport_shiftVec {ι : Type*} [Fintype ι] {p : ℕ} (g : ZMod p)
    (x : ι → Option (ZMod p)) :
    vecSupport (shiftVec g x) = vecSupport x := by
  ext i; simp

theorem vecSupport_subset_of_faceLE {ι : Type*} [Fintype ι] {p : ℕ}
    {x y : ι → Option (ZMod p)} (hxy : FaceLE x y) :
    vecSupport x ⊆ vecSupport y := by
  intro i hi
  rw [mem_vecSupport] at hi ⊢
  obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hi
  rw [hxy i g hg]
  exact Option.some_ne_none g

theorem eq_of_faceLE_of_card_vecSupport_eq {ι : Type*} [Fintype ι] {p : ℕ}
    {x y : ι → Option (ZMod p)} (hxy : FaceLE x y)
    (hcard : (vecSupport x).card = (vecSupport y).card) :
    x = y := by
  have hsupp : vecSupport x = vecSupport y :=
    Finset.eq_of_subset_of_card_le (vecSupport_subset_of_faceLE hxy) (le_of_eq hcard.symm)
  funext i
  cases hx : x i with
  | some g => exact (hxy i g hx).symm
  | none =>
    have hnot : i ∉ vecSupport y := by
      rw [← hsupp, mem_vecSupport]
      exact not_not.mpr hx
    rw [mem_vecSupport, not_not] at hnot
    exact hnot.symm

/-- Coordinate fiber `{i : ι | x i = some g}` of `x` at `g : ZMod p`. -/
@[expose]
def vecFiber {ι : Type*} [Fintype ι] {p : ℕ} (x : ι → Option (ZMod p)) (g : ZMod p) : Finset ι :=
  Finset.univ.filter fun i ↦ x i = some g

@[simp, grind =]
theorem mem_vecFiber {ι : Type*} [Fintype ι] {p : ℕ} {x : ι → Option (ZMod p)} {g : ZMod p}
    {i : ι} :
    i ∈ vecFiber x g ↔ x i = some g := by
  simp [vecFiber]

@[simp]
theorem vecFiber_shiftVec {ι : Type*} [Fintype ι] {p : ℕ} (g a : ZMod p)
    (x : ι → Option (ZMod p)) :
    vecFiber (shiftVec g x) (g + a) = vecFiber x a := by
  ext i
  simp only [mem_vecFiber, shiftVec_apply]
  cases x i with
  | none => simp
  | some b => simp

theorem vecFiber_subset_of_faceLE {ι : Type*} [Fintype ι] {p : ℕ}
    {x y : ι → Option (ZMod p)} (hxy : FaceLE x y) (g : ZMod p) :
    vecFiber x g ⊆ vecFiber y g := by
  intro i hi
  exact mem_vecFiber.mpr (hxy i g (mem_vecFiber.mp hi))

theorem disjoint_vecFiber {ι : Type*} [Fintype ι] {p : ℕ} (x : ι → Option (ZMod p))
    {a b : ZMod p} (hab : a ≠ b) :
    Disjoint (vecFiber x a) (vecFiber x b) := by
  rw [Finset.disjoint_left]
  intro i hia hib
  rw [mem_vecFiber] at hia hib
  exact hab (Option.some.inj (hia.symm.trans hib))

theorem card_vecSupport_eq_sum_card_vecFiber {ι : Type*} [Fintype ι] {p : ℕ}
    [NeZero p] (x : ι → Option (ZMod p)) :
    (vecSupport x).card = ∑ g : ZMod p, (vecFiber x g).card := by
  classical
  have hbi : vecSupport x = Finset.univ.biUnion (vecFiber x) := by
    ext i
    simp only [mem_vecSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_vecFiber]
    exact Option.ne_none_iff_exists'
  rw [hbi, Finset.card_biUnion]
  intro a _ b _ hab
  exact disjoint_vecFiber x hab

end PosetAndFibers

/-! ### 2. Combinatorial $\mathbb{Z}/p\mathbb{Z}$-Tucker Lemma -/

section MainTheorem

private noncomputable def baryToVec {ι : Type*} {p : ℕ}
    (s : ZpJoin.BarySimplex (ZpJoin.IsJoinFace (ι := ι) (p := p))) :
    NonzeroZpVec ι p := by
  classical
  refine ⟨fun i ↦ if h : ∃ a : ZMod p, (i, a) ∈ s.carrier then some h.choose else none, ?_⟩
  obtain ⟨u, hu⟩ := s.nonempty
  have hex : ∃ a : ZMod p, (u.1, a) ∈ s.carrier := ⟨u.2, hu⟩
  exact ⟨u.1, by simp [hex]⟩

private lemma baryToVec_eq_some_iff {ι : Type*} {p : ℕ}
    (s : ZpJoin.BarySimplex (ZpJoin.IsJoinFace (ι := ι) (p := p))) (i : ι) (a : ZMod p) :
    (baryToVec s).val i = some a ↔ (i, a) ∈ s.carrier := by
  classical
  dsimp only [baryToVec]
  by_cases h : ∃ b : ZMod p, (i, b) ∈ s.carrier
  · rw [dite_eq_left h]
    simp only [Option.some.injEq]
    exact ⟨fun heq ↦ heq ▸ h.choose_spec,
      fun ha ↦ s.valid (i, h.choose) h.choose_spec (i, a) ha rfl⟩
  · rw [dite_eq_right h]
    simp only [reduceCtorEq, false_iff]
    exact fun ha ↦ h ⟨a, ha⟩

private lemma option_eq_of_forall_eq_some {α : Type*} {o₁ o₂ : Option α}
    (h : ∀ a : α, o₁ = some a ↔ o₂ = some a) : o₁ = o₂ := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none => rfl
    | some a => exact ((h a).mpr rfl)
  | some a => exact ((h a).mp rfl).symm

private lemma baryToVec_shiftSd1 {ι : Type*} [DecidableEq ι] {p : ℕ} (g : ZMod p)
    (s : ZpJoin.BarySimplex (ZpJoin.IsJoinFace (ι := ι) (p := p))) :
    baryToVec (ZpJoin.shiftSd1 g s) = shiftNonzeroVec g (baryToVec s) := by
  apply Subtype.ext
  funext i
  refine option_eq_of_forall_eq_some fun b ↦ ?_
  rw [baryToVec_eq_some_iff, ZpJoin.shiftSd1_carrier, shiftNonzeroVec_coe, shiftVec_apply]
  constructor
  · intro hb
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hb
    have hu1 : u.1 = i := congrArg Prod.fst heq
    have hu2 : g + u.2 = b := congrArg Prod.snd heq
    have hsome : (baryToVec s).val i = some u.2 :=
      (baryToVec_eq_some_iff s i u.2).mpr (hu1 ▸ hu)
    rw [hsome]
    simp [hu2]
  · intro hb
    cases hx : (baryToVec s).val i with
    | none => simp [hx] at hb
    | some a =>
      simp only [hx, Option.map_some, Option.some.injEq] at hb
      have hmem : (i, a) ∈ s.carrier := (baryToVec_eq_some_iff s i a).mp hx
      exact Finset.mem_image.mpr ⟨(i, a), hmem, Prod.ext rfl hb⟩

private lemma subset_iff_faceLE_baryToVec {ι : Type*} {p : ℕ}
    {s t : ZpJoin.BarySimplex (ZpJoin.IsJoinFace (ι := ι) (p := p))} :
    s.carrier ⊆ t.carrier ↔ FaceLE (baryToVec s).val (baryToVec t).val := by
  constructor
  · intro hst i a hs
    exact (baryToVec_eq_some_iff t i a).mpr (hst ((baryToVec_eq_some_iff s i a).mp hs))
  · intro hface u hu
    have hs : (baryToVec s).val u.1 = some u.2 := (baryToVec_eq_some_iff s u.1 u.2).mpr hu
    exact (baryToVec_eq_some_iff t u.1 u.2).mp (hface u.1 u.2 hs)

/-- **Combinatorial $\mathbb{Z}/p\mathbb{Z}$-Tucker Lemma**: for any prime `p`, parameters
`m₁, m₂ : ℕ`, finite index type `ι` with `m₁ + m₂ * (p - 1) < Fintype.card ι`, and any
`ZMod p`-equivariant labeling `(α, β)` of `ZpTucker.NonzeroZpVec ι p` into
`ZMod p × (Fin m₁ ⊕ Fin m₂)`, either:
1. *(Type 1)* there exist `x, y` with `FaceLE x.1 y.1`, `β x = β y = Sum.inl j`, and `α x ≠ α y`, or
2. *(Type 2)* there exist `chain : Fin p → NonzeroZpVec ι p` and `i : Fin m₂` with
   `a ≤ b → FaceLE (chain a).1 (chain b).1`, `∀ a, β (chain a) = Sum.inr i`, and
   `Function.Injective (fun a ↦ α (chain a))`. -/
theorem zp_tucker {ι : Type*} [Fintype ι] {p m₁ m₂ : ℕ}
    (hp : Nat.Prime p) (hcard : m₁ + m₂ * (p - 1) < Fintype.card ι)
    (α : NonzeroZpVec ι p → ZMod p) (β : NonzeroZpVec ι p → Fin m₁ ⊕ Fin m₂)
    (hα : ∀ (g : ZMod p) (x : NonzeroZpVec ι p), α (shiftNonzeroVec g x) = g + α x)
    (hβ : ∀ (g : ZMod p) (x : NonzeroZpVec ι p), β (shiftNonzeroVec g x) = β x) :
    (∃ (x y : NonzeroZpVec ι p) (j : Fin m₁),
      FaceLE x.val y.val ∧ β x = Sum.inl j ∧ β y = Sum.inl j ∧ α x ≠ α y) ∨
    (∃ (chain : Fin p → NonzeroZpVec ι p) (i : Fin m₂),
      (∀ a b : Fin p, a ≤ b → FaceLE (chain a).val (chain b).val) ∧
      (∀ a : Fin p, β (chain a) = Sum.inr i) ∧
      Function.Injective (fun a : Fin p ↦ α (chain a))) := by
  classical
  have hp2 : 2 ≤ p := hp.two_le
  let _ : NeZero p := ⟨by omega⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hno1, hno2⟩ := hnot
  let V₁ := ZpJoin.BarySimplex (ZpJoin.IsJoinFace (ι := ι) (p := p))
  let V₂ := ZpJoin.BarySimplex (ZpJoin.IsInclusionChain (V := ι × ZMod p) (P := ZpJoin.IsJoinFace))
  let α₁ (u : V₁) : ZMod p := α (baryToVec u)
  let β₁ (u : V₁) : Fin m₁ ⊕ Fin m₂ := β (baryToVec u)
  have hα₁_shift (g : ZMod p) (u : V₁) : α₁ (ZpJoin.shiftSd1 g u) = g + α₁ u := by
    dsimp only [α₁]; rw [baryToVec_shiftSd1, hα]
  have hβ₁_shift (g : ZMod p) (u : V₁) : β₁ (ZpJoin.shiftSd1 g u) = β₁ u := by
    dsimp only [β₁]; rw [baryToVec_shiftSd1, hβ]
  let minCode (A : V₂) : Fin (m₁ + m₂) :=
    (A.carrier.image (finSumFinEquiv ∘ β₁)).min' (A.nonempty.image _)
  let bMin (A : V₂) : Fin m₁ ⊕ Fin m₂ := finSumFinEquiv.symm (minCode A)
  let active (A : V₂) : Finset V₁ := A.carrier.filter fun u ↦ β₁ u = bMin A
  have hactive_ne (A : V₂) : (active A).Nonempty := by
    have hm := Finset.min'_mem (A.carrier.image (finSumFinEquiv ∘ β₁)) (A.nonempty.image _)
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hm
    refine ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
    dsimp only [bMin, minCode]
    rw [← heq]
    simp
  let valSet (A : V₂) : Finset (ZMod p) := (active A).image α₁
  have hval_pos (A : V₂) : 1 ≤ (valSet A).card := Finset.card_pos.mpr ((hactive_ne A).image _)
  have hbMin_shift (g : ZMod p) (A : V₂) : bMin (ZpJoin.shiftSd2 g A) = bMin A := by
    have himg : (ZpJoin.shiftSd2 g A).carrier.image (finSumFinEquiv ∘ β₁) =
        A.carrier.image (finSumFinEquiv ∘ β₁) := by
      ext c
      simp only [ZpJoin.shiftSd2_carrier, Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, hc⟩
        rw [hβ₁_shift] at hc
        exact ⟨u, hu, hc⟩
      · rintro ⟨u, hu, hc⟩
        exact ⟨ZpJoin.shiftSd1 g u, ⟨u, hu, rfl⟩, by rw [hβ₁_shift, hc]⟩
    dsimp only [bMin, minCode]
    simp_rw [himg]
  have hactive_shift (g : ZMod p) (A : V₂) :
      active (ZpJoin.shiftSd2 g A) = (active A).image (ZpJoin.shiftSd1 g) := by
    ext v
    simp only [active, Finset.mem_filter, ZpJoin.shiftSd2_carrier, Finset.mem_image, hbMin_shift]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hβu⟩
      rw [hβ₁_shift] at hβu
      exact ⟨u, ⟨hu, hβu⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hβu⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, by rw [hβ₁_shift, hβu]⟩
  have hval_shift (g : ZMod p) (A : V₂) :
      valSet (ZpJoin.shiftSd2 g A) = (valSet A).image (g + ·) := by
    dsimp only [valSet]
    rw [hactive_shift, Finset.image_image, Finset.image_image]
    congr 1
    funext u
    exact hα₁_shift g u
  have hcard_shift (g : ZMod p) (A : V₂) :
      (valSet (ZpJoin.shiftSd2 g A)).card = (valSet A).card := by
    rw [hval_shift]
    exact Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h)
  have hcard_inl (A : V₂) (j : Fin m₁) (hb : bMin A = Sum.inl j) :
      (valSet A).card = 1 := by
    obtain ⟨u₀, hu₀⟩ := hactive_ne A
    have hsub : valSet A ⊆ {α₁ u₀} := by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      have huA : u ∈ A.carrier := (Finset.mem_filter.mp hu).1
      have hu₀A : u₀ ∈ A.carrier := (Finset.mem_filter.mp hu₀).1
      have hβu : β₁ u = Sum.inl j := (Finset.mem_filter.mp hu).2.trans hb
      have hβu₀ : β₁ u₀ = Sum.inl j := (Finset.mem_filter.mp hu₀).2.trans hb
      rw [Finset.mem_singleton]
      rcases A.valid u huA u₀ hu₀A with hle | hle
      · exact hno1 (baryToVec u) (baryToVec u₀) j (subset_iff_faceLE_baryToVec.mp hle) hβu hβu₀
      · exact (hno1 (baryToVec u₀) (baryToVec u) j
          (subset_iff_faceLE_baryToVec.mp hle) hβu₀ hβu).symm
    exact le_antisymm (le_trans (Finset.card_le_card hsub) (by simp)) (hval_pos A)
  have hcard_inr_lt (A : V₂) (i : Fin m₂) (hb : bMin A = Sum.inr i) :
      (valSet A).card < p := by
    have hle_p : (valSet A).card ≤ p := by
      simpa [ZMod.card] using Finset.card_le_univ (valSet A)
    by_contra hge
    have heq_p : (valSet A).card = p := by omega
    have huniv : valSet A = Finset.univ :=
      Finset.eq_univ_of_card (valSet A) (by simpa [ZMod.card] using heq_p)
    have hex (a : Fin p) : ∃ u ∈ active A, α₁ u = (a.val : ZMod p) := by
      have hm : (a.val : ZMod p) ∈ valSet A := by rw [huniv]; exact Finset.mem_univ _
      exact Finset.mem_image.mp hm
    let u (a : Fin p) : V₁ := (hex a).choose
    have hu_act (a : Fin p) : u a ∈ active A := (hex a).choose_spec.1
    have hu_val (a : Fin p) : α₁ (u a) = (a.val : ZMod p) := (hex a).choose_spec.2
    let σ := Tuple.sort (fun a : Fin p ↦ (u a).carrier.card)
    let chain (a : Fin p) : NonzeroZpVec ι p := baryToVec (u (σ a))
    refine hno2 chain i (fun a b hab ↦ ?_) (fun a ↦ ?_) (fun a b hab ↦ ?_)
    · have hcard_le : (u (σ a)).carrier.card ≤ (u (σ b)).carrier.card :=
        Tuple.monotone_sort (fun r : Fin p ↦ (u r).carrier.card) hab
      have huA : u (σ a) ∈ A.carrier := (Finset.mem_filter.mp (hu_act (σ a))).1
      have hvA : u (σ b) ∈ A.carrier := (Finset.mem_filter.mp (hu_act (σ b))).1
      rcases A.valid (u (σ a)) huA (u (σ b)) hvA with hsub | hsub
      · exact subset_iff_faceLE_baryToVec.mp hsub
      · have heq := Finset.eq_of_subset_of_card_le hsub hcard_le
        exact subset_iff_faceLE_baryToVec.mp (le_of_eq heq.symm)
    · exact (Finset.mem_filter.mp (hu_act (σ a))).2.trans hb
    · change α₁ (u (σ a)) = α₁ (u (σ b)) at hab
      rw [hu_val, hu_val] at hab
      have hv1 := ZMod.val_natCast_of_lt (σ a).isLt
      have hv2 := ZMod.val_natCast_of_lt (σ b).isLt
      have hval_eq : (σ a).val = (σ b).val := by rw [← hv1, ← hv2, hab]
      exact σ.injective (Fin.ext hval_eq)
  have hcard_lt_p (A : V₂) : (valSet A).card < p := by
    cases hb : bMin A with
    | inl j => rw [hcard_inl A j hb]; omega
    | inr i => exact hcard_inr_lt A i hb
  let κ := Fin m₁ ⊕ (Fin m₂ × Fin (p - 1))
  let cardIdx (A : V₂) : Fin (p - 1) :=
    ⟨(valSet A).card - 1, by have := hval_pos A; have := hcard_lt_p A; omega⟩
  let coord1 (A : V₂) : κ :=
    match bMin A with
    | Sum.inl j => Sum.inl j
    | Sum.inr i => Sum.inr (i, cardIdx A)
  let valAvg (A : V₂) : ZMod p := ((valSet A).card : ZMod p)⁻¹ * ∑ a ∈ valSet A, a
  let f (A : V₂) : κ × ZMod p := (coord1 A, valAvg A)
  have hcard_κ : Fintype.card κ < Fintype.card ι := by
    simpa [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hcard
  refine ZpJoin.no_equivariant_map_sd2_join_of_card_lt hp2 hcard_κ f (fun g A ↦ ?_)
    (fun A B hAB h1 ↦ ?_)
  · have hidx_shift : cardIdx (ZpJoin.shiftSd2 g A) = cardIdx A :=
      Fin.ext (by dsimp only [cardIdx]; rw [hcard_shift])
    have hc1 : coord1 (ZpJoin.shiftSd2 g A) = coord1 A := by
      dsimp only [coord1]
      rw [hbMin_shift, hidx_shift]
    have hc2 : valAvg (ZpJoin.shiftSd2 g A) = g + valAvg A := by
      dsimp only [valAvg]
      rw [hcard_shift, hval_shift,
        Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h), Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      have hpos := hval_pos A
      have hlt := hcard_lt_p A
      have hndvd : ¬ p ∣ (valSet A).card := Nat.not_dvd_of_pos_of_lt hpos hlt
      have hcop : Nat.Coprime (valSet A).card p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hinv : (((valSet A).card : ZMod p)⁻¹ * ((valSet A).card : ZMod p)) = 1 := by
        rw [mul_comm]
        exact ZMod.coe_mul_inv_eq_one (valSet A).card hcop
      calc ((valSet A).card : ZMod p)⁻¹ *
            (((valSet A).card : ZMod p) * g + ∑ x ∈ valSet A, x)
          = (((valSet A).card : ZMod p)⁻¹ * ((valSet A).card : ZMod p)) * g +
              ((valSet A).card : ZMod p)⁻¹ * ∑ x ∈ valSet A, x := by ring
        _ = g + ((valSet A).card : ZMod p)⁻¹ * ∑ x ∈ valSet A, x := by rw [hinv, one_mul]
    exact Prod.ext hc1 hc2
  · dsimp only [f] at h1 ⊢
    have hb_card : bMin A = bMin B ∧ (valSet A).card = (valSet B).card := by
      dsimp only [coord1] at h1
      cases hbA : bMin A with
      | inl jA =>
        rw [hbA] at h1
        cases hbB : bMin B with
        | inl jB =>
          rw [hbB] at h1
          have hj : jA = jB := Sum.inl.inj h1
          subst hj
          exact ⟨rfl, (hcard_inl A jA hbA).trans (hcard_inl B jA hbB).symm⟩
        | inr iB => rw [hbB] at h1; exact nomatch h1
      | inr iA =>
        rw [hbA] at h1
        cases hbB : bMin B with
        | inl jB => rw [hbB] at h1; exact nomatch h1
        | inr iB =>
          rw [hbB] at h1
          obtain ⟨hi, hidx⟩ := Prod.ext_iff.mp (Sum.inr.inj h1)
          subst hi
          have hsub1 : (valSet A).card - 1 = (valSet B).card - 1 := Fin.mk.inj hidx
          have hpA := hval_pos A
          have hpB := hval_pos B
          exact ⟨rfl, by omega⟩
    have hact_sub : active A ⊆ active B := by
      intro u hu
      obtain ⟨huA, hβu⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hAB huA, hβu.trans hb_card.1⟩
    have hval_sub : valSet A ⊆ valSet B := Finset.image_subset_image hact_sub
    have hval_eq : valSet A = valSet B :=
      Finset.eq_of_subset_of_card_le hval_sub (le_of_eq hb_card.2.symm)
    dsimp only [valAvg]
    rw [hval_eq]

/-- **Threshold Sharpness Counterexample**: for any `p, m₁, m₂ : ℕ` with `2 ≤ p`, on the ground
type `ι = Fin m₁ ⊕ (Fin m₂ × Fin (p - 1))` of cardinality `m₁ + m₂ * (p - 1)`, there exists an
explicit `ZMod p`-equivariant labeling `(α, β)` admitting neither a Type-1 pair nor a Type-2
chain. -/
theorem exists_zp_tucker_threshold_counterexample (p m₁ m₂ : ℕ) (hp2 : 2 ≤ p) :
    ∃ (α : NonzeroZpVec (Fin m₁ ⊕ (Fin m₂ × Fin (p - 1))) p → ZMod p)
      (β : NonzeroZpVec (Fin m₁ ⊕ (Fin m₂ × Fin (p - 1))) p → Fin m₁ ⊕ Fin m₂),
      (∀ (g : ZMod p) (x), α (shiftNonzeroVec g x) = g + α x) ∧
      (∀ (g : ZMod p) (x), β (shiftNonzeroVec g x) = β x) ∧
      (¬ ∃ (x y : NonzeroZpVec (Fin m₁ ⊕ (Fin m₂ × Fin (p - 1))) p) (j : Fin m₁),
          FaceLE x.val y.val ∧ β x = Sum.inl j ∧ β y = Sum.inl j ∧ α x ≠ α y) ∧
      (¬ ∃ (chain : Fin p → NonzeroZpVec (Fin m₁ ⊕ (Fin m₂ × Fin (p - 1))) p) (i : Fin m₂),
          (∀ a b : Fin p, a ≤ b → FaceLE (chain a).val (chain b).val) ∧
          (∀ a : Fin p, β (chain a) = Sum.inr i) ∧
          Function.Injective (fun a : Fin p ↦ α (chain a))) := by
  classical
  let ι := Fin m₁ ⊕ (Fin m₂ × Fin (p - 1))
  let leftSupp (x : NonzeroZpVec ι p) : Finset (Fin m₁) :=
    Finset.univ.filter fun j ↦ x.val (Sum.inl j) ≠ none
  let rightIdx (x : NonzeroZpVec ι p) : Finset (Fin m₂) :=
    Finset.univ.filter fun i ↦ ∃ r : Fin (p - 1), x.val (Sum.inr (i, r)) ≠ none
  have hright_ne (x : NonzeroZpVec ι p) (hl : ¬ (leftSupp x).Nonempty) :
      (rightIdx x).Nonempty := by
    obtain ⟨coord, hc⟩ := x.property
    cases coord with
    | inl j =>
      exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩⟩ hl
    | inr q =>
      exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ q.1, ⟨q.2, hc⟩⟩⟩
  let rightBlock (x : NonzeroZpVec ι p) (i : Fin m₂) : Finset (Fin (p - 1)) :=
    Finset.univ.filter fun r ↦ x.val (Sum.inr (i, r)) ≠ none
  have hblock_ne (x : NonzeroZpVec ι p) {i : Fin m₂} (hi : i ∈ rightIdx x) :
      (rightBlock x i).Nonempty := by
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let pivot (x : NonzeroZpVec ι p) : ι :=
    if hl : (leftSupp x).Nonempty then
      Sum.inl ((leftSupp x).min' hl)
    else
      let i₀ := (rightIdx x).min' (hright_ne x hl)
      let r₀ := (rightBlock x i₀).min' (hblock_ne x (Finset.min'_mem (rightIdx x) _))
      Sum.inr (i₀, r₀)
  have hpivot_ne (x : NonzeroZpVec ι p) : x.val (pivot x) ≠ none := by
    dsimp only [pivot]
    by_cases hl : (leftSupp x).Nonempty
    · rw [dite_eq_left hl]
      exact (Finset.mem_filter.mp (Finset.min'_mem (leftSupp x) hl)).2
    · rw [dite_eq_right hl]
      let i₀ := (rightIdx x).min' (hright_ne x hl)
      exact (Finset.mem_filter.mp
        (Finset.min'_mem (rightBlock x i₀) (hblock_ne x (Finset.min'_mem (rightIdx x) _)))).2
  let α (x : NonzeroZpVec ι p) : ZMod p := (Option.ne_none_iff_exists'.mp (hpivot_ne x)).choose
  have hα_spec (x : NonzeroZpVec ι p) : x.val (pivot x) = some (α x) :=
    (Option.ne_none_iff_exists'.mp (hpivot_ne x)).choose_spec
  let β (x : NonzeroZpVec ι p) : Fin m₁ ⊕ Fin m₂ :=
    match pivot x with
    | Sum.inl j => Sum.inl j
    | Sum.inr q => Sum.inr q.1
  have hpivot_shift (g : ZMod p) (x : NonzeroZpVec ι p) :
      pivot (shiftNonzeroVec g x) = pivot x := by
    have hls : leftSupp (shiftNonzeroVec g x) = leftSupp x := by ext j; simp [leftSupp]
    have hri : rightIdx (shiftNonzeroVec g x) = rightIdx x := by ext i; simp [rightIdx]
    have hrb (i) : rightBlock (shiftNonzeroVec g x) i = rightBlock x i := by
      ext r; simp [rightBlock]
    dsimp only [pivot]
    by_cases hl : (leftSupp x).Nonempty
    · have hl' : (leftSupp (shiftNonzeroVec g x)).Nonempty := hls ▸ hl
      rw [dite_eq_left hl', dite_eq_left hl]
      simp_rw [hls]
    · have hl' : ¬ (leftSupp (shiftNonzeroVec g x)).Nonempty := hls ▸ hl
      rw [dite_eq_right hl', dite_eq_right hl]
      simp_rw [hri, hrb]
  refine ⟨α, β, fun g x ↦ ?_, fun g x ↦ ?_, ?_, ?_⟩
  · have h1 := hα_spec (shiftNonzeroVec g x)
    rw [hpivot_shift, shiftNonzeroVec_coe, shiftVec_apply, hα_spec x] at h1
    exact (Option.some.inj h1).symm
  · dsimp only [β]
    rw [hpivot_shift]
  · rintro ⟨x, y, j, hxy, hβx, hβy, hne⟩
    have hpiv_x : pivot x = Sum.inl j := by
      dsimp only [β] at hβx
      cases hp : pivot x with
      | inl j' => rw [hp] at hβx; exact congrArg Sum.inl (Sum.inl.inj hβx)
      | inr q => rw [hp] at hβx; exact nomatch hβx
    have hpiv_y : pivot y = Sum.inl j := by
      dsimp only [β] at hβy
      cases hp : pivot y with
      | inl j' => rw [hp] at hβy; exact congrArg Sum.inl (Sum.inl.inj hβy)
      | inr q => rw [hp] at hβy; exact nomatch hβy
    have hx_val : x.val (Sum.inl j) = some (α x) := hpiv_x ▸ hα_spec x
    have hy_val : y.val (Sum.inl j) = some (α y) := hpiv_y ▸ hα_spec y
    have hsame : some (α y) = some (α x) := hy_val.symm.trans (hxy (Sum.inl j) (α x) hx_val)
    exact hne (Option.some.inj hsame).symm
  · rintro ⟨chain, i, hmono, hβc, hinj⟩
    have hpiv_inr (a : Fin p) : ∃ r : Fin (p - 1), pivot (chain a) = Sum.inr (i, r) := by
      have hba := hβc a
      dsimp only [β] at hba
      cases hp : pivot (chain a) with
      | inl j => rw [hp] at hba; exact nomatch hba
      | inr q =>
        rw [hp] at hba
        have hq1 : q.1 = i := Sum.inr.inj hba
        exact ⟨q.2, hq1 ▸ rfl⟩
    let rOf (a : Fin p) : Fin (p - 1) := (hpiv_inr a).choose
    have hrOf_spec (a : Fin p) : pivot (chain a) = Sum.inr (i, rOf a) := (hpiv_inr a).choose_spec
    have hnot_inj : ¬ Function.Injective rOf := fun hr_inj ↦ by
      have hle := Fintype.card_le_of_injective rOf hr_inj
      simp only [Fintype.card_fin] at hle
      omega
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨a, b, hr_eq, hab_ne⟩ := hnot_inj
    have hpair : ∀ u v : Fin p, u ≤ v → rOf u = rOf v → α (chain u) = α (chain v) := by
      intro u v huv hruv
      have hpu : (chain u).val (Sum.inr (i, rOf u)) = some (α (chain u)) :=
        hrOf_spec u ▸ hα_spec (chain u)
      have hpv : (chain v).val (Sum.inr (i, rOf u)) = some (α (chain v)) := by
        rw [hruv]; exact hrOf_spec v ▸ hα_spec (chain v)
      have hsame := hpv.symm.trans (hmono u v huv (Sum.inr (i, rOf u)) (α (chain u)) hpu)
      exact Option.some.inj hsame.symm
    rcases le_total a b with hab | hba
    · exact hab_ne (hinj (hpair a b hab hr_eq))
    · exact hab_ne.symm (hinj (hpair b a hba hr_eq.symm))

end MainTheorem

end ZpTucker

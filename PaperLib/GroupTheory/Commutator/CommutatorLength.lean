module

public import Mathlib.Analysis.Subadditive
public import Mathlib.GroupTheory.Commutator.Basic

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Commutator Length, Commutator Width, and Stable Commutator Length

This module develops the algebraic and asymptotic calculus of commutator products in arbitrary
groups: the predicate `Group.IsCommutatorProduct` of being a product of `k` simple commutators,
commutator length `Group.commutatorLength` on `_root_.commutator G`, commutator width
`Group.commutatorWidth` in `ℕ∞`, stable commutator length `Group.stableCommutatorLength` with
Fekete's subadditive limit theorem, and Culler's power-product identity yielding the universal
upper bound `scl([a, b]) ≤ 1 / 2`.

## Main declarations

- `Group.IsCommutatorProduct`: predicate that `g : G` is a product of `k` simple commutators.
- `Group.commutatorLength`: minimal number of simple commutators representing `g ∈ commutator G`.
- `Group.commutatorWidth`: supremum in `ℕ∞` of `Group.commutatorLength` across `commutator G`.
- `Group.stableCommutatorLength`, `Group.tendsto_commutatorLength_div_atTop`: stable commutator
  length `inf_{n ≥ 1} cl(g ^ n) / n` and Fekete convergence `lim_{n → ∞} cl(g ^ n) / n = scl(g)`.
- `Group.culler_pow_mul_eq`, `Group.isCommutatorProduct_mul_pow_mul_inv`,
  `Group.isCommutatorProduct_commutatorElement_pow`,
  `Group.stableCommutatorLength_commutatorElement_le_half`: Culler's power-product identity and
  the universal bound `scl([a, b]) ≤ 1 / 2`.
- `Group.commutatorMap`, `Group.commutatorMap_id`, `Group.commutatorMap_comp`,
  `Group.commutatorLength_map_le`, `Group.commutatorLength_map_of_leftInverse`,
  `Group.stableCommutatorLength_map_le`, `Group.stableCommutatorLength_map_of_leftInverse`,
  `Group.commutatorLength_prod`, `Group.commutatorWidth_prod`,
  `Group.commutatorWidth_eq_zero_iff`, `Group.commutatorWidth_le_one_iff`,
  `Group.stableCommutatorLength_zpow`, `Group.stableCommutatorLength_eq_zero_of_isOfFinOrder`:
  functorial monotonicity, direct product max formulas, commutative and width-one criteria,
  power homogeneity, and torsion vanishing.
-/

public section

open Filter Set
open scoped commutatorElement Topology

namespace Group

/-! ### Commutator products, commutator length, width, and stable commutator length -/

section CommutatorLength

variable {G H : Type*} [Group G] [Group H]

/-- An element `g : G` is a product of `k` simple commutators if there exists a list of `k` pairs
`(a_i, b_i)` in `G × G` whose commutators `⁅a_i, b_i⁆` multiply in order to `g`. -/
@[expose] def IsCommutatorProduct (k : ℕ) (g : G) : Prop :=
  ∃ l : List (G × G), l.length = k ∧ (l.map fun p ↦ ⁅p.1, p.2⁆).prod = g

/-- Definitional unfolding of `Group.IsCommutatorProduct`. -/
theorem isCommutatorProduct_def (k : ℕ) (g : G) :
    IsCommutatorProduct k g =
      ∃ l : List (G × G), l.length = k ∧ (l.map fun p ↦ ⁅p.1, p.2⁆).prod = g :=
  rfl

/-- Equivalence unfolding `Group.IsCommutatorProduct` as a length-`k` list of commutator pairs. -/
@[grind =]
theorem isCommutatorProduct_iff {k : ℕ} {g : G} :
    IsCommutatorProduct k g ↔
      ∃ l : List (G × G), l.length = k ∧ (l.map fun p ↦ ⁅p.1, p.2⁆).prod = g :=
  Iff.rfl

/-- An element is a product of `0` simple commutators if and only if it equals `1`. -/
@[simp, grind =]
theorem isCommutatorProduct_zero_iff {g : G} : IsCommutatorProduct 0 g ↔ g = 1 := by
  refine ⟨?_, fun hg ↦ ⟨[], rfl, hg.symm⟩⟩
  rintro ⟨l, hl, rfl⟩
  rw [List.length_eq_zero_iff.mp hl]
  rfl

/-- An element is a product of `1` simple commutator if and only if it lies in `commutatorSet G`. -/
theorem isCommutatorProduct_one_iff_mem_commutatorSet {g : G} :
    IsCommutatorProduct 1 g ↔ g ∈ commutatorSet G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := List.length_eq_one_iff.mp hl
    exact ⟨a, b, by simp⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨[(a, b)], rfl, by simp⟩

/-- Concatenating commutator factorizations multiplies the elements and adds the lengths. -/
theorem IsCommutatorProduct.mul {k₁ k₂ : ℕ} {g₁ g₂ : G}
    (h₁ : IsCommutatorProduct k₁ g₁) (h₂ : IsCommutatorProduct k₂ g₂) :
    IsCommutatorProduct (k₁ + k₂) (g₁ * g₂) := by
  rcases h₁ with ⟨l₁, hl₁, rfl⟩
  rcases h₂ with ⟨l₂, hl₂, rfl⟩
  exact ⟨l₁ ++ l₂, by simp [hl₁, hl₂], by simp⟩

/-- Padding a commutator product with trivial commutators `⁅1, 1⁆ = 1` increases its length to any
larger integer. -/
theorem IsCommutatorProduct.mono {k m : ℕ} {g : G}
    (h : IsCommutatorProduct k g) (hle : k ≤ m) : IsCommutatorProduct m g := by
  have h1 : IsCommutatorProduct (m - k) (1 : G) :=
    ⟨List.replicate (m - k) (1, 1), by simp, by simp⟩
  simpa [Nat.add_sub_of_le hle] using h.mul h1

/-- Inverting a product of `k` commutators yields a product of `k` commutators via
`⁅a, b⁆⁻¹ = ⁅b, a⁆`. -/
theorem IsCommutatorProduct.inv {k : ℕ} {g : G} (h : IsCommutatorProduct k g) :
    IsCommutatorProduct k g⁻¹ := by
  rcases h with ⟨l, rfl, rfl⟩
  refine ⟨(l.map Prod.swap).reverse, by simp, ?_⟩
  induction l with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Prod.swap_prod_mk, ih, mul_inv_rev,
      commutatorElement_inv]

/-- Conjugating a product of `k` commutators preserves the commutator count. -/
theorem IsCommutatorProduct.conj {k : ℕ} {g : G} (h : IsCommutatorProduct k g) (x : G) :
    IsCommutatorProduct k (x * g * x⁻¹) := by
  rcases h with ⟨l, rfl, rfl⟩
  refine ⟨l.map fun p ↦ (x * p.1 * x⁻¹, x * p.2 * x⁻¹), by simp, ?_⟩
  induction l with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.prod_cons, ← conjugate_commutatorElement, ih]
    group

/-- Group homomorphisms preserve products of `k` commutators. -/
theorem IsCommutatorProduct.map {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) {k : ℕ} {g : G} (h : IsCommutatorProduct k g) :
    IsCommutatorProduct k (f g) := by
  rcases h with ⟨l, rfl, rfl⟩
  refine ⟨l.map fun p ↦ (f p.1, f p.2), by simp, ?_⟩
  induction l with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [List.map_cons, List.prod_cons, ih, map_mul, map_commutatorElement]

/-- Every product of `k` commutators belongs to the commutator subgroup `_root_.commutator G`. -/
theorem IsCommutatorProduct.mem_commutator {k : ℕ} {g : G} (h : IsCommutatorProduct k g) :
    g ∈ _root_.commutator G := by
  rcases h with ⟨l, rfl, rfl⟩
  induction l with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (_root_.commutator G).mul_mem (Subgroup.commutator_mem_commutator trivial trivial) ih

/-- An element of `G` belongs to `_root_.commutator G` if and only if it is a product of `k`
simple commutators for some `k : ℕ`. -/
theorem mem_commutator_iff_exists_isCommutatorProduct {g : G} :
    g ∈ _root_.commutator G ↔ ∃ k : ℕ, IsCommutatorProduct k g := by
  refine ⟨fun hg ↦ ?_, fun ⟨_, hk⟩ ↦ hk.mem_commutator⟩
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ hx => exact ⟨1, isCommutatorProduct_one_iff_mem_commutatorSet.mpr hx⟩
  | one => exact ⟨0, isCommutatorProduct_zero_iff.mpr rfl⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨k₁, h₁⟩
    rcases ih₂ with ⟨k₂, h₂⟩
    exact ⟨k₁ + k₂, h₁.mul h₂⟩
  | inv _ _ ih =>
    rcases ih with ⟨k, h⟩
    exact ⟨k, h.inv⟩

/-- Conjugation of `g : ↥(_root_.commutator G)` by `z : G` inside `_root_.commutator G`. -/
@[expose] def conjCommutator (z : G) (g : ↥(_root_.commutator G)) : ↥(_root_.commutator G) :=
  ⟨z * (g : G) * z⁻¹, (instNormalCommutator G).conj_mem g.val g.property z⟩

/-- Definitional unfolding of `Group.conjCommutator`. -/
theorem conjCommutator_def (z : G) (g : ↥(_root_.commutator G)) :
    conjCommutator z g =
      ⟨z * (g : G) * z⁻¹, (instNormalCommutator G).conj_mem g.val g.property z⟩ :=
  rfl

/-- Coercion of `Group.conjCommutator z g` to `G`. -/
@[simp, grind =]
theorem coe_conjCommutator (z : G) (g : ↥(_root_.commutator G)) :
    (conjCommutator z g : G) = z * (g : G) * z⁻¹ :=
  rfl

/-- Conjugating `1` in `_root_.commutator G` yields `1`. -/
@[simp, grind =]
theorem conjCommutator_one (z : G) : conjCommutator z (1 : ↥(_root_.commutator G)) = 1 := by
  ext
  simp

/-- Conjugation in `_root_.commutator G` distributes over multiplication. -/
@[simp, grind =]
theorem conjCommutator_mul (z : G) (g h : ↥(_root_.commutator G)) :
    conjCommutator z (g * h) = conjCommutator z g * conjCommutator z h := by
  ext
  simp only [coe_conjCommutator, Subgroup.coe_mul]
  group

/-- Conjugation in `_root_.commutator G` commutes with natural powers. -/
@[simp, grind =]
theorem conjCommutator_pow (z : G) (g : ↥(_root_.commutator G)) (n : ℕ) :
    conjCommutator z (g ^ n) = conjCommutator z g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

/-- The commutator length `cl_G(g)` of an element `g ∈ _root_.commutator G`, defined as the
greatest lower bound (minimum) of `{k : ℕ | Group.IsCommutatorProduct k (g : G)}`. Taking domain
`↥(_root_.commutator G)` avoids any junk value outside `[G, G]`. -/
@[expose] noncomputable def commutatorLength (g : ↥(_root_.commutator G)) : ℕ :=
  sInf {k : ℕ | IsCommutatorProduct k (g : G)}

/-- Definitional unfolding of `Group.commutatorLength`. -/
theorem commutatorLength_def (g : ↥(_root_.commutator G)) :
    commutatorLength g = sInf {k : ℕ | IsCommutatorProduct k (g : G)} :=
  rfl

/-- Every `g : ↥(_root_.commutator G)` is a product of `commutatorLength g` commutators in `G`. -/
theorem isCommutatorProduct_commutatorLength (g : ↥(_root_.commutator G)) :
    IsCommutatorProduct (commutatorLength g) (g : G) :=
  Nat.sInf_mem (s := {k : ℕ | IsCommutatorProduct k (g : G)})
    (mem_commutator_iff_exists_isCommutatorProduct.mp g.property)

/-- Explicit commutator-list witness realizing `commutatorLength g`. -/
theorem exists_list_of_commutatorLength (g : ↥(_root_.commutator G)) :
    ∃ L : List (G × G),
      L.length = commutatorLength g ∧ (L.map fun p ↦ ⁅p.1, p.2⁆).prod = (g : G) :=
  isCommutatorProduct_iff.mp (isCommutatorProduct_commutatorLength g)

/-- If `g : ↥(_root_.commutator G)` is a product of `k` commutators, then
`commutatorLength g ≤ k`. -/
theorem commutatorLength_le_of_isCommutatorProduct {g : ↥(_root_.commutator G)} {k : ℕ}
    (h : IsCommutatorProduct k (g : G)) : commutatorLength g ≤ k :=
  Nat.sInf_le h

/-- For `g : ↥(_root_.commutator G)` and `k : ℕ`, `commutatorLength g ≤ k` if and only if `(g : G)`
is a product of `k` simple commutators (padding with `⁅1, 1⁆ = 1` when strict). -/
theorem commutatorLength_le_iff {g : ↥(_root_.commutator G)} {k : ℕ} :
    commutatorLength g ≤ k ↔ IsCommutatorProduct k (g : G) :=
  ⟨(isCommutatorProduct_commutatorLength g).mono, commutatorLength_le_of_isCommutatorProduct⟩

variable (G) in
/-- The commutator width `cw(G) ∈ ℕ∞`, defined as the supremum of `(commutatorLength g : ℕ∞)` over
all `g : ↥(_root_.commutator G)`. -/
@[expose] noncomputable def commutatorWidth : ℕ∞ :=
  sSup ((fun g : ↥(_root_.commutator G) ↦ (commutatorLength g : ℕ∞)) '' univ)

variable (G) in
/-- Definitional unfolding of `Group.commutatorWidth`. -/
theorem commutatorWidth_def :
    commutatorWidth G =
      sSup ((fun g : ↥(_root_.commutator G) ↦ (commutatorLength g : ℕ∞)) '' univ) :=
  rfl

/-- The commutator length of every element in `_root_.commutator G` is bounded by
`commutatorWidth G`. -/
theorem le_commutatorWidth (g : ↥(_root_.commutator G)) :
    (commutatorLength g : ℕ∞) ≤ commutatorWidth G :=
  le_sSup ⟨g, trivial, rfl⟩

/-- Characterizes upper bounds `commutatorWidth G ≤ c` in `ℕ∞` by uniform bounds on
`commutatorLength g`. -/
theorem commutatorWidth_le_iff {c : ℕ∞} :
    commutatorWidth G ≤ c ↔ ∀ g : ↥(_root_.commutator G), (commutatorLength g : ℕ∞) ≤ c := by
  rw [commutatorWidth_def, sSup_image, iSup_le_iff]
  simp

/-- The commutator length of the identity element is `0`. -/
@[simp, grind =]
theorem commutatorLength_one : commutatorLength (1 : ↥(_root_.commutator G)) = 0 :=
  Nat.eq_zero_of_le_zero <| commutatorLength_le_of_isCommutatorProduct ⟨[], rfl, rfl⟩

/-- The commutator length of `g ∈ _root_.commutator G` is `0` if and only if `g = 1`. -/
@[simp, grind =]
theorem commutatorLength_eq_zero_iff {g : ↥(_root_.commutator G)} :
    commutatorLength g = 0 ↔ g = 1 := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ commutatorLength_one⟩
  have hp := isCommutatorProduct_commutatorLength g
  rwa [h, isCommutatorProduct_zero_iff] at hp

/-- Commutator length is invariant under group inversion. -/
@[simp, grind =]
theorem commutatorLength_inv (g : ↥(_root_.commutator G)) :
    commutatorLength g⁻¹ = commutatorLength g := by
  refine le_antisymm ?_ ?_
  · exact commutatorLength_le_of_isCommutatorProduct (isCommutatorProduct_commutatorLength g).inv
  · have hinv := (isCommutatorProduct_commutatorLength g⁻¹).inv
    simp only [Subgroup.coe_inv, inv_inv] at hinv
    exact commutatorLength_le_of_isCommutatorProduct hinv

/-- Commutator length is subadditive under multiplication in `_root_.commutator G`. -/
theorem commutatorLength_mul_le (g₁ g₂ : ↥(_root_.commutator G)) :
    commutatorLength (g₁ * g₂) ≤ commutatorLength g₁ + commutatorLength g₂ :=
  commutatorLength_le_of_isCommutatorProduct <|
    (isCommutatorProduct_commutatorLength g₁).mul (isCommutatorProduct_commutatorLength g₂)

/-- Conjugating `g ∈ _root_.commutator G` by any `x : G` preserves `commutatorLength`. -/
@[simp, grind =]
theorem commutatorLength_conj (x : G) (g : ↥(_root_.commutator G)) :
    commutatorLength (conjCommutator x g) = commutatorLength g := by
  refine le_antisymm ?_ ?_
  · exact commutatorLength_le_of_isCommutatorProduct
      ((isCommutatorProduct_commutatorLength g).conj x)
  · have hconj :
        IsCommutatorProduct (commutatorLength (conjCommutator x g))
          (x⁻¹ * (conjCommutator x g : G) * (x⁻¹)⁻¹) :=
      (isCommutatorProduct_commutatorLength (conjCommutator x g)).conj x⁻¹
    have heq : x⁻¹ * (conjCommutator x g : G) * (x⁻¹)⁻¹ = (g : G) := by
      simp [coe_conjCommutator, mul_assoc]
    rw [heq] at hconj
    exact commutatorLength_le_of_isCommutatorProduct hconj

/-- Every simple commutator `⁅x, y⁆` has commutator length at most `1`. -/
theorem commutatorLength_commutatorElement_le_one (x y : G) :
    commutatorLength ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ ≤ 1 :=
  commutatorLength_le_of_isCommutatorProduct ⟨[(x, y)], rfl, by simp⟩

/-- A simple commutator `⁅x, y⁆` has commutator length `1` if and only if `x` and `y` do not
commute. -/
theorem commutatorLength_commutatorElement_eq_one_iff (x y : G) :
    commutatorLength ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ = 1 ↔
      ¬ Commute x y := by
  have hle := commutatorLength_commutatorElement_le_one x y
  have h0 :
      commutatorLength ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ = 0 ↔
        Commute x y := by
    rw [commutatorLength_eq_zero_iff, Subtype.ext_iff]
    exact commutatorElement_eq_one_iff_commute
  refine ⟨fun h1 hc ↦ absurd (h0.mpr hc) (by omega), fun hnc ↦ ?_⟩
  have hne0 := mt h0.mp hnc
  omega

/-- The stable commutator length `scl_G(g)` of `g ∈ _root_.commutator G`, defined as the greatest
lower bound `sInf ((fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ) / n) '' Set.Ici 1)`. -/
@[expose] noncomputable def stableCommutatorLength (g : ↥(_root_.commutator G)) : ℝ :=
  sInf ((fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ) / (n : ℝ)) '' Ici 1)

/-- Definitional unfolding of `Group.stableCommutatorLength`. -/
theorem stableCommutatorLength_def (g : ↥(_root_.commutator G)) :
    stableCommutatorLength g =
      sInf ((fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ) / (n : ℝ)) '' Ici 1) :=
  rfl

private lemma subadditive_commutatorLength_pow (g : ↥(_root_.commutator G)) :
    Subadditive (fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ)) := by
  intro m n
  dsimp only
  rw [pow_add]
  exact_mod_cast commutatorLength_mul_le (g ^ m) (g ^ n)

private lemma bddBelow_commutatorLength_div_range (g : ↥(_root_.commutator G)) :
    BddBelow (range fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ) / (n : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  positivity

/-- By Fekete's subadditivity lemma, `(commutatorLength (g ^ n) : ℝ) / n` converges as `n → ∞` to
`stableCommutatorLength g`. -/
theorem tendsto_commutatorLength_div_atTop (g : ↥(_root_.commutator G)) :
    Tendsto (fun n : ℕ ↦ (commutatorLength (g ^ n) : ℝ) / (n : ℝ)) atTop
      (𝓝 (stableCommutatorLength g)) := by
  have hsub := subadditive_commutatorLength_pow g
  have hlim : hsub.lim = stableCommutatorLength g := by
    rw [Subadditive.lim, stableCommutatorLength_def]
  rw [← hlim]
  exact hsub.tendsto_lim (bddBelow_commutatorLength_div_range g)

/-- Stable commutator length is nonnegative. -/
theorem stableCommutatorLength_nonneg (g : ↥(_root_.commutator G)) :
    0 ≤ stableCommutatorLength g := by
  rw [stableCommutatorLength_def]
  refine le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _) ?_
  rintro _ ⟨n, _, rfl⟩
  positivity

/-- For every `n ≥ 1`, `stableCommutatorLength g ≤ commutatorLength (g ^ n) / n`. -/
theorem stableCommutatorLength_le_div (g : ↥(_root_.commutator G)) {n : ℕ} (hn : 1 ≤ n) :
    stableCommutatorLength g ≤ (commutatorLength (g ^ n) : ℝ) / (n : ℝ) := by
  rw [stableCommutatorLength_def]
  exact csInf_le
    ((bddBelow_commutatorLength_div_range g).mono (image_subset_range _ _)) ⟨n, hn, rfl⟩

/-- Stable commutator length is bounded above by commutator length (`n = 1`). -/
theorem stableCommutatorLength_le_commutatorLength (g : ↥(_root_.commutator G)) :
    stableCommutatorLength g ≤ commutatorLength g := by
  simpa using stableCommutatorLength_le_div g le_rfl

/-- Stable commutator length of the identity element is `0`. -/
@[simp, grind =]
theorem stableCommutatorLength_one :
    stableCommutatorLength (1 : ↥(_root_.commutator G)) = 0 :=
  le_antisymm
    (by simpa using stableCommutatorLength_le_commutatorLength (1 : ↥(_root_.commutator G)))
    (stableCommutatorLength_nonneg _)

/-! ### Culler's identity and algebraic calculus of `cl`, `cw`, and `scl` -/

/-- **Culler's power-product identity**: for all `x, y : G` and `m : ℕ`,
`x * y * x * y * x ^ m * y ^ m` equals a single commutator times `x ^ (m + 2) * y ^ (m + 2)`. -/
theorem culler_pow_mul_eq (x y : G) (m : ℕ) :
    x * y * x * y * x ^ m * y ^ m =
      ⁅x * y * (x ^ (m + 1))⁻¹, x ^ (m + 2) * y * x⁻¹⁆ * (x ^ (m + 2) * y ^ (m + 2)) := by
  rw [commutatorElement_def]
  simp only [pow_succ]
  group

/-- For all `x, y : G` and `n : ℕ`, `(x * y) ^ n * (x ^ n * y ^ n)⁻¹` is a product of `n / 2`
simple commutators. -/
theorem isCommutatorProduct_mul_pow_mul_inv (x y : G) :
    ∀ n : ℕ, IsCommutatorProduct (n / 2) ((x * y) ^ n * (x ^ n * y ^ n)⁻¹)
  | 0 => by simp
  | 1 => by simp [isCommutatorProduct_iff]
  | m + 2 => by
    have ih := isCommutatorProduct_mul_pow_mul_inv x y m
    let Cm := (x * y) ^ m * (x ^ m * y ^ m)⁻¹
    let d := ⁅x * y * (x ^ (m + 1))⁻¹, x ^ (m + 2) * y * x⁻¹⁆
    have hCm : (x * y) ^ m = Cm * (x ^ m * y ^ m) := by dsimp only [Cm]; group
    have hstep :
        (x * y) ^ (m + 2) * (x ^ (m + 2) * y ^ (m + 2))⁻¹ =
          ((x * y * x * y) * Cm * (x * y * x * y)⁻¹) * d := by
      have hc : (x * y * x * y * x ^ m * y ^ m) * (x ^ (m + 2) * y ^ (m + 2))⁻¹ = d := by
        rw [culler_pow_mul_eq x y m]; dsimp only [d]; group
      calc (x * y) ^ (m + 2) * (x ^ (m + 2) * y ^ (m + 2))⁻¹
          = x * y * (x * y * (Cm * (x ^ m * y ^ m))) * (x ^ (m + 2) * y ^ (m + 2))⁻¹ := by
              rw [pow_succ', pow_succ', hCm]
        _ = ((x * y * x * y) * Cm * (x * y * x * y)⁻¹) *
              ((x * y * x * y * x ^ m * y ^ m) * (x ^ (m + 2) * y ^ (m + 2))⁻¹) := by group
        _ = ((x * y * x * y) * Cm * (x * y * x * y)⁻¹) * d := by rw [hc]
    rw [hstep, show (m + 2) / 2 = m / 2 + 1 by omega]
    exact (ih.conj (x * y * x * y)).mul ⟨[(x * y * (x ^ (m + 1))⁻¹, x ^ (m + 2) * y * x⁻¹)],
      rfl, by simp [d]⟩

/-- For all `a, b : G` and `n : ℕ`, `⁅a, b⁆ ^ n` is a product of `n / 2 + 1` simple commutators. -/
theorem isCommutatorProduct_commutatorElement_pow (a b : G) (n : ℕ) :
    IsCommutatorProduct (n / 2 + 1) (⁅a, b⁆ ^ n) := by
  let x := a * b * a⁻¹
  let y := b⁻¹
  have hxy : x * y = ⁅a, b⁆ := by simp [x, y, commutatorElement_def, mul_assoc]
  have hxpow : x ^ n = a * b ^ n * a⁻¹ := (map_pow (MulAut.conj a) b n).symm
  have hypow : y ^ n = (b ^ n)⁻¹ := inv_pow b n
  have hxnyn : x ^ n * y ^ n = ⁅a, b ^ n⁆ := by rw [hxpow, hypow, commutatorElement_def]
  have hcull := isCommutatorProduct_mul_pow_mul_inv x y n
  have hprod : ((x * y) ^ n * (x ^ n * y ^ n)⁻¹) * (x ^ n * y ^ n) = ⁅a, b⁆ ^ n := by
    rw [inv_mul_cancel_right, hxy]
  rw [← hprod]
  exact hcull.mul ⟨[(a, b ^ n)], rfl, by simp [hxnyn]⟩

/-- Commutator length of `n`-th powers of a simple commutator satisfies
`cl(⁅a, b⁆ ^ n) ≤ n / 2 + 1`. -/
theorem commutatorLength_commutatorElement_pow_le (a b : G) (n : ℕ) :
    commutatorLength
        ⟨⁅a, b⁆ ^ n,
          (_root_.commutator G).pow_mem (Subgroup.commutator_mem_commutator trivial trivial) n⟩ ≤
      n / 2 + 1 :=
  commutatorLength_le_of_isCommutatorProduct (isCommutatorProduct_commutatorElement_pow a b n)

/-- Every simple commutator `⁅a, b⁆` satisfies `stableCommutatorLength ⁅a, b⁆ ≤ 1 / 2`. -/
theorem stableCommutatorLength_commutatorElement_le_half (a b : G) :
    stableCommutatorLength ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator trivial trivial⟩ ≤
      1 / 2 := by
  let c : ↥(_root_.commutator G) := ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator trivial trivial⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm_pos : 0 < m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    simp at hm
    linarith [div_pos one_pos hε]
  have hcl : (commutatorLength (c ^ m) : ℝ) ≤ (m : ℝ) / 2 + 1 := by
    have hnat := commutatorLength_commutatorElement_pow_le a b m
    have hcast : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.mul_div_le m 2
    calc (commutatorLength (c ^ m) : ℝ)
        ≤ ((m / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = ((m / 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (m : ℝ) / 2 + 1 := by linarith
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hinv_lt : 1 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hmR]
    linarith [(div_lt_iff₀ hε).mp hm]
  calc stableCommutatorLength c
      ≤ (commutatorLength (c ^ m) : ℝ) / (m : ℝ) := stableCommutatorLength_le_div c hm_pos
    _ ≤ ((m : ℝ) / 2 + 1) / (m : ℝ) := div_le_div_of_nonneg_right hcl hmR.le
    _ = 1 / 2 + 1 / (m : ℝ) := by field_simp
    _ ≤ 1 / 2 + ε := by linarith

/-- Any group homomorphism `f : G →* H` maps `_root_.commutator G` into `_root_.commutator H`. -/
@[expose] def commutatorMap (f : G →* H) (g : ↥(_root_.commutator G)) :
    ↥(_root_.commutator H) :=
  ⟨f g, by
    have hmem : f g ∈ (_root_.commutator G).map f := Subgroup.mem_map_of_mem f g.property
    rw [map_commutator_eq] at hmem
    exact Subgroup.commutator_mono le_top le_top hmem⟩

@[simp, grind =]
theorem coe_commutatorMap (f : G →* H) (g : ↥(_root_.commutator G)) :
    (commutatorMap f g : H) = f g :=
  rfl

/-- `commutatorMap` acts as the identity for `MonoidHom.id G`. -/
@[simp, grind =]
theorem commutatorMap_id (g : ↥(_root_.commutator G)) :
    commutatorMap (MonoidHom.id G) g = g := by
  ext; rfl

/-- Functoriality of `commutatorMap` under composition of group homomorphisms. -/
@[simp, grind =]
theorem commutatorMap_comp {K : Type*} [Group K] (β : H →* K) (α : G →* H)
    (g : ↥(_root_.commutator G)) :
    commutatorMap (β.comp α) g = commutatorMap β (commutatorMap α g) := by
  ext; rfl

@[simp, grind =]
theorem commutatorMap_pow (f : G →* H) (g : ↥(_root_.commutator G)) (n : ℕ) :
    commutatorMap f (g ^ n) = commutatorMap f g ^ n :=
  Subtype.ext (map_pow f (g : G) n)

/-- Group homomorphisms do not increase commutator length. -/
theorem commutatorLength_map_le (f : G →* H) (g : ↥(_root_.commutator G)) :
    commutatorLength (commutatorMap f g) ≤ commutatorLength g :=
  commutatorLength_le_of_isCommutatorProduct <|
    (isCommutatorProduct_commutatorLength g).map f

/-- Group homomorphisms do not increase stable commutator length. -/
theorem stableCommutatorLength_map_le (f : G →* H) (g : ↥(_root_.commutator G)) :
    stableCommutatorLength (commutatorMap f g) ≤ stableCommutatorLength g := by
  rw [stableCommutatorLength_def]
  refine le_csInf ((nonempty_Ici (a := (1 : ℕ))).image _) ?_
  rintro _ ⟨n, hn, rfl⟩
  calc stableCommutatorLength (commutatorMap f g)
      ≤ (commutatorLength (commutatorMap f g ^ n) : ℝ) / (n : ℝ) :=
          stableCommutatorLength_le_div _ hn
    _ = (commutatorLength (commutatorMap f (g ^ n)) : ℝ) / (n : ℝ) := by
          rw [commutatorMap_pow]
    _ ≤ (commutatorLength (g ^ n) : ℝ) / (n : ℝ) := by
          gcongr
          exact_mod_cast commutatorLength_map_le f (g ^ n)

/-- Commutator length is preserved when `f : G →* H` admits a left inverse `gInv : H →* G`. -/
theorem commutatorLength_map_of_leftInverse {f : G →* H} {gInv : H →* G}
    (hfg : gInv.comp f = MonoidHom.id G) (g : ↥(_root_.commutator G)) :
    commutatorLength (commutatorMap f g) = commutatorLength g := by
  have hcomp : commutatorMap gInv (commutatorMap f g) = g := by
    rw [← commutatorMap_comp, hfg, commutatorMap_id]
  exact le_antisymm (commutatorLength_map_le f g)
    (by simpa [hcomp] using commutatorLength_map_le gInv (commutatorMap f g))

/-- Group isomorphisms preserve commutator length. -/
@[simp, grind =]
theorem commutatorLength_mulEquiv (e : G ≃* H) (g : ↥(_root_.commutator G)) :
    commutatorLength (commutatorMap (e : G →* H) g) = commutatorLength g :=
  commutatorLength_map_of_leftInverse (gInv := e.symm.toMonoidHom) (by ext; simp) g

/-- Group isomorphisms preserve commutator width. -/
theorem commutatorWidth_mulEquiv (e : G ≃* H) :
    commutatorWidth G = commutatorWidth H := by
  refine le_antisymm ?_ ?_
  · rw [commutatorWidth_le_iff]
    intro g
    rw [← commutatorLength_mulEquiv e g]
    exact le_commutatorWidth _
  · rw [commutatorWidth_le_iff]
    intro h
    rw [← commutatorLength_mulEquiv e.symm h]
    exact le_commutatorWidth _

/-- Stable commutator length is preserved when `f : G →* H` admits a left inverse
`gInv : H →* G`. -/
theorem stableCommutatorLength_map_of_leftInverse {f : G →* H} {gInv : H →* G}
    (hfg : gInv.comp f = MonoidHom.id G) (g : ↥(_root_.commutator G)) :
    stableCommutatorLength (commutatorMap f g) = stableCommutatorLength g := by
  have hcomp : commutatorMap gInv (commutatorMap f g) = g := by
    rw [← commutatorMap_comp, hfg, commutatorMap_id]
  exact le_antisymm (stableCommutatorLength_map_le f g)
    (by simpa [hcomp] using stableCommutatorLength_map_le gInv (commutatorMap f g))

/-- Group isomorphisms preserve stable commutator length. -/
@[simp, grind =]
theorem stableCommutatorLength_mulEquiv (e : G ≃* H) (g : ↥(_root_.commutator G)) :
    stableCommutatorLength (commutatorMap (e : G →* H) g) = stableCommutatorLength g :=
  stableCommutatorLength_map_of_leftInverse (gInv := e.symm.toMonoidHom) (by ext; simp) g

/-- On a direct product `G × H`, the commutator length of `(g, h)` equals
`max (commutatorLength g) (commutatorLength h)`. -/
theorem commutatorLength_prod (g : ↥(_root_.commutator G)) (h : ↥(_root_.commutator H)) :
    commutatorLength
        ⟨((g : G), (h : H)), by
          have hp : _root_.commutator (G × H) =
              (_root_.commutator G).prod (_root_.commutator H) := by
            rw [commutator_def, commutator_def, commutator_def, ← Subgroup.commutator_prod_prod]
            simp
          rw [hp]
          exact ⟨g.property, h.property⟩⟩ =
      max (commutatorLength g) (commutatorLength h) := by
  let gh : ↥(_root_.commutator (G × H)) :=
    ⟨((g : G), (h : H)), by
      have hp : _root_.commutator (G × H) = (_root_.commutator G).prod (_root_.commutator H) := by
        rw [commutator_def, commutator_def, commutator_def, ← Subgroup.commutator_prod_prod]
        simp
      rw [hp]
      exact ⟨g.property, h.property⟩⟩
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨lg, hlg_len, hlg_prod⟩ :=
      (isCommutatorProduct_commutatorLength g).mono
        (le_max_left (commutatorLength g) (commutatorLength h))
    obtain ⟨lh, hlh_len, hlh_prod⟩ :=
      (isCommutatorProduct_commutatorLength h).mono
        (le_max_right (commutatorLength g) (commutatorLength h))
    refine commutatorLength_le_of_isCommutatorProduct ?_
    refine ⟨(lg.zip lh).map fun pq ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2)),
      by simp [hlg_len, hlh_len], ?_⟩
    have hzip_prod : ∀ (l₁ : List (G × G)) (l₂ : List (H × H)),
        l₁.length = l₂.length →
        (((l₁.zip l₂).map fun pq ↦ ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))).map
          fun p ↦ ⁅p.1, p.2⁆).prod =
        ((l₁.map fun p ↦ ⁅p.1, p.2⁆).prod, (l₂.map fun p ↦ ⁅p.1, p.2⁆).prod) := by
      intro l₁
      induction l₁ with
      | nil =>
        intro l₂ hl₂
        rw [List.length_eq_zero_iff.mp hl₂.symm]
        rfl
      | cons p₁ tl₁ ih =>
        intro l₂ hl₂
        rcases l₂ with _ | ⟨p₂, tl₂⟩
        · simp at hl₂
        · simp only [List.length_cons, Nat.add_right_cancel_iff] at hl₂
          simp only [List.zip_cons_cons, List.map_cons, List.prod_cons, ih tl₂ hl₂]
          ext <;> rfl
    rw [hzip_prod lg lh (hlg_len.trans hlh_len.symm), hlg_prod, hlh_prod]
  · have h1 := commutatorLength_map_le (MonoidHom.fst G H) gh
    have heq1 : commutatorMap (MonoidHom.fst G H) gh = g := by ext; rfl
    rwa [heq1] at h1
  · have h2 := commutatorLength_map_le (MonoidHom.snd G H) gh
    have heq2 : commutatorMap (MonoidHom.snd G H) gh = h := by ext; rfl
    rwa [heq2] at h2

variable (G H) in
/-- The commutator width of a direct product `G × H` equals
`max (commutatorWidth G) (commutatorWidth H)`. -/
theorem commutatorWidth_prod :
    commutatorWidth (G × H) = max (commutatorWidth G) (commutatorWidth H) := by
  have hp : _root_.commutator (G × H) = (_root_.commutator G).prod (_root_.commutator H) := by
    rw [commutator_def, commutator_def, commutator_def, ← Subgroup.commutator_prod_prod]
    simp
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [commutatorWidth_le_iff]
    rintro ⟨⟨g, h⟩, hgh⟩
    have hmem : (g, h) ∈ (_root_.commutator G).prod (_root_.commutator H) := hp ▸ hgh
    rcases hmem with ⟨hg, hh⟩
    rw [commutatorLength_prod ⟨g, hg⟩ ⟨h, hh⟩]
    rcases le_total (commutatorLength ⟨g, hg⟩) (commutatorLength ⟨h, hh⟩) with hgh_le | hhg_le
    · rw [max_eq_right hgh_le]
      exact (le_commutatorWidth ⟨h, hh⟩).trans (le_max_right _ _)
    · rw [max_eq_left hhg_le]
      exact (le_commutatorWidth ⟨g, hg⟩).trans (le_max_left _ _)
  · rw [commutatorWidth_le_iff]
    intro g
    have hcl := commutatorLength_prod g (1 : ↥(_root_.commutator H))
    rw [commutatorLength_one, Nat.max_zero] at hcl
    rw [← hcl]
    exact le_commutatorWidth _
  · rw [commutatorWidth_le_iff]
    intro h
    have hcl := commutatorLength_prod (1 : ↥(_root_.commutator G)) h
    rw [commutatorLength_one, Nat.zero_max] at hcl
    rw [← hcl]
    exact le_commutatorWidth _

/-- A group `G` has commutator width `0` if and only if `G` is commutative. -/
theorem commutatorWidth_eq_zero_iff : commutatorWidth G = 0 ↔ IsMulCommutative G := by
  rw [← nonpos_iff_eq_zero, commutatorWidth_le_iff, ← commutator_eq_bot_iff G,
    Subgroup.eq_bot_iff_forall]
  refine ⟨fun h g hg ↦ ?_, fun h ⟨g, hg⟩ ↦ ?_⟩
  · have hcl0 : commutatorLength ⟨g, hg⟩ = 0 := by
      exact_mod_cast nonpos_iff_eq_zero.mp (h ⟨g, hg⟩)
    exact congrArg Subtype.val (commutatorLength_eq_zero_iff.mp hcl0)
  · have hg1 : (⟨g, hg⟩ : ↥(_root_.commutator G)) = 1 := Subtype.ext (h g hg)
    rw [hg1, commutatorLength_one]
    rfl

/-- A group `G` has commutator width at most `1` if and only if every element of
`_root_.commutator G` is a single simple commutator. -/
theorem commutatorWidth_le_one_iff :
    commutatorWidth G ≤ 1 ↔ (↑(_root_.commutator G) : Set G) = commutatorSet G := by
  rw [commutatorWidth_le_iff]
  refine ⟨fun h ↦ Subset.antisymm (fun g hg ↦ ?_) ?_, fun h ⟨g, hg⟩ ↦ ?_⟩
  · have hle : commutatorLength ⟨g, hg⟩ ≤ 1 := by exact_mod_cast h ⟨g, hg⟩
    exact isCommutatorProduct_one_iff_mem_commutatorSet.mp (commutatorLength_le_iff.mp hle)
  · rintro _ ⟨a, b, rfl⟩
    exact Subgroup.commutator_mem_commutator trivial trivial
  · have hmem : g ∈ commutatorSet G := h ▸ (hg : g ∈ (↑(_root_.commutator G) : Set G))
    have hle : commutatorLength ⟨g, hg⟩ ≤ 1 :=
      commutatorLength_le_iff.mpr (isCommutatorProduct_one_iff_mem_commutatorSet.mpr hmem)
    exact_mod_cast hle

/-- Stable commutator length is invariant under conjugation by any `x : G`. -/
@[simp, grind =]
theorem stableCommutatorLength_conj (x : G) (g : ↥(_root_.commutator G)) :
    stableCommutatorLength (conjCommutator x g) = stableCommutatorLength g := by
  have hpow : ∀ n : ℕ,
      commutatorLength (conjCommutator x g ^ n) = commutatorLength (g ^ n) := fun n ↦ by
    rw [← conjCommutator_pow, commutatorLength_conj]
  simp only [stableCommutatorLength_def, hpow]

/-- Stable commutator length is invariant under group inversion. -/
@[simp, grind =]
theorem stableCommutatorLength_inv (g : ↥(_root_.commutator G)) :
    stableCommutatorLength g⁻¹ = stableCommutatorLength g := by
  have hpow : ∀ n : ℕ, commutatorLength (g⁻¹ ^ n) = commutatorLength (g ^ n) := fun n ↦ by
    rw [inv_pow, commutatorLength_inv]
  simp only [stableCommutatorLength_def, hpow]

/-- Stable commutator length is homogeneous with respect to natural powers:
`scl(g ^ k) = k * scl(g)`. -/
@[simp, grind =]
theorem stableCommutatorLength_pow (g : ↥(_root_.commutator G)) (k : ℕ) :
    stableCommutatorLength (g ^ k) = (k : ℝ) * stableCommutatorLength g := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
    have ht1 := tendsto_commutatorLength_div_atTop (g ^ k)
    have ht_sub : Tendsto (fun n : ℕ ↦ (commutatorLength (g ^ (k * n)) : ℝ) / ((k * n : ℕ) : ℝ))
        atTop (𝓝 (stableCommutatorLength g)) :=
      (tendsto_commutatorLength_div_atTop g).comp
        (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left k h)
          fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hk_pos⟩)
    have ht2 := ht_sub.const_mul (k : ℝ)
    have hcongr : (fun n : ℕ ↦ (commutatorLength ((g ^ k) ^ n) : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ ↦ (k : ℝ) * ((commutatorLength (g ^ (k * n)) : ℝ) / ((k * n : ℕ) : ℝ))) := by
      refine (eventually_gt_atTop 0).mono fun n _ ↦ ?_
      dsimp only
      rw [← pow_mul, Nat.cast_mul]
      have hk0 : (k : ℝ) ≠ 0 := hkR.ne'
      field_simp
    exact tendsto_nhds_unique ht1 (ht2.congr' hcongr.symm)

/-- Stable commutator length is positively homogeneous with respect to integer powers:
`scl(g ^ k) = |k| * scl(g)` for all `k : ℤ`. -/
@[simp, grind =]
theorem stableCommutatorLength_zpow (g : ↥(_root_.commutator G)) (k : ℤ) :
    stableCommutatorLength (g ^ k) = |(k : ℝ)| * stableCommutatorLength g := by
  cases k with
  | ofNat n =>
    have hpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp [abs_of_nonneg hpos]
  | negSucc n =>
    rw [zpow_negSucc, stableCommutatorLength_inv, stableCommutatorLength_pow]
    have hneg : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hneg, abs_neg, abs_of_nonneg hpos]

/-- Any torsion element `g ∈ _root_.commutator G` has `stableCommutatorLength g = 0`. -/
theorem stableCommutatorLength_eq_zero_of_isOfFinOrder {g : ↥(_root_.commutator G)}
    (hg : IsOfFinOrder (g : G)) : stableCommutatorLength g = 0 := by
  obtain ⟨m, hm_pos, hm1⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have hgm : g ^ m = 1 := Subtype.ext hm1
  have hpow := stableCommutatorLength_pow g m
  rw [hgm, stableCommutatorLength_one] at hpow
  exact (mul_eq_zero.mp hpow.symm).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')

/-- On any finite group `G`, `stableCommutatorLength` vanishes identically on
`_root_.commutator G`. -/
theorem stableCommutatorLength_eq_zero_of_finite [Finite G] (g : ↥(_root_.commutator G)) :
    stableCommutatorLength g = 0 :=
  stableCommutatorLength_eq_zero_of_isOfFinOrder (isOfFinOrder_of_finite (g : G))

end CommutatorLength

end Group

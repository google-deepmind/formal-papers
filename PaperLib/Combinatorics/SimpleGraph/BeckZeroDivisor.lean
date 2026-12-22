module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith

/-!
# Beck's Zero-Divisor Graph, Diameter Dichotomy, and Threshold Property

This module develops Beck's zero-divisor graph `SimpleGraph.beckZeroDivisorGraph R` on the full
underlying type of a commutative monoid with zero `R` (distinct `x ≠ y` are adjacent iff
`x * y = 0`), establishing:

1. **Definition, decidability, and Anderson–Livingston embedding (`def:bzdg_beck_graph`,
   `prop:bzdg_al_embedding`)**:
   - `SimpleGraph.beckZeroDivisorGraph`, its definitional and adjacency API
     (`SimpleGraph.beckZeroDivisorGraph_def`, `SimpleGraph.beckZeroDivisorGraph_adj`), decidable
     adjacency (`SimpleGraph.instDecidableRelBeckZeroDivisorGraphAdj`), and the canonical induced
     subgraph embedding `SimpleGraph.zeroDivisorGraphEmbeddingBeck` of the Anderson–Livingston
     zero-divisor graph `SimpleGraph.zeroDivisorGraph R` on nonzero zero divisors.
2. **Functoriality (`prop:bzdg_functoriality`)**:
   - Graph isomorphisms `MulEquiv.beckZeroDivisorGraphIso` and `RingEquiv.beckZeroDivisorGraphIso`
     (with evaluation, identity, inverse, and composition lemmas) and induced embeddings
     `MonoidWithZeroHom.beckZeroDivisorGraphEmbedding` and
     `RingHom.beckZeroDivisorGraphEmbedding` for injective homomorphisms.
3. **Universal zero, connectivity, diameter dichotomy, and radius (`thm:bzdg_metric_dichotomy`)**:
   - `0 : R` is a universal vertex (`SimpleGraph.isUniversal_zero_beckZeroDivisorGraph`), making
     `SimpleGraph.beckZeroDivisorGraph R` connected with extended diameter at most `2`
     (`SimpleGraph.beckZeroDivisorGraph_connected`,
     `SimpleGraph.beckZeroDivisorGraph_edist_le_two`,
     `SimpleGraph.beckZeroDivisorGraph_ediam_le_two`,
     `SimpleGraph.beckZeroDivisorGraph_diam_le_two`),
     radius `1` when `[Nontrivial R]` (`SimpleGraph.beckZeroDivisorGraph_eccent_zero`,
     `SimpleGraph.beckZeroDivisorGraph_radius_eq_one`), and exact characterizations of completeness
     and the diameter `1` versus `2` dichotomy (`SimpleGraph.beckZeroDivisorGraph_eq_top_iff`,
     `SimpleGraph.beckZeroDivisorGraph_ediam_eq_one_iff`,
     `SimpleGraph.beckZeroDivisorGraph_ediam_eq_two_iff`), witnessed on `ZMod 2` and `ZMod 4`.
4. **Star characterization under `NoZeroDivisors` and threshold property (`thm:bzdg_star_threshold`,
   `prop:bzdg_threshold_witnesses`)**:
   - Under `[NoZeroDivisors R]`, `SimpleGraph.beckZeroDivisorGraph R` equals `SimpleGraph.starGraph`
     centered at `0` (`SimpleGraph.beckZeroDivisorGraph_eq_starGraph`) and is therefore a threshold
     graph (`SimpleGraph.beckZeroDivisorGraph_isThresholdGraph_of_noZeroDivisors`), witnessed on
     `ZMod 5` and `ZMod 4` (showing `NoZeroDivisors` is sufficient but not necessary) and contrasted
     with the non-threshold witness `ZMod 12`.

## Main declarations

* `SimpleGraph.beckZeroDivisorGraph`, `SimpleGraph.zeroDivisorGraphEmbeddingBeck`
* `MulEquiv.beckZeroDivisorGraphIso`, `RingEquiv.beckZeroDivisorGraphIso`,
  `MonoidWithZeroHom.beckZeroDivisorGraphEmbedding`, `RingHom.beckZeroDivisorGraphEmbedding`
* `SimpleGraph.isUniversal_zero_beckZeroDivisorGraph`, `SimpleGraph.beckZeroDivisorGraph_connected`,
  `SimpleGraph.beckZeroDivisorGraph_edist_le_two`, `SimpleGraph.beckZeroDivisorGraph_dist_le_two`,
  `SimpleGraph.beckZeroDivisorGraph_ediam_le_two`, `SimpleGraph.beckZeroDivisorGraph_diam_le_two`,
  `SimpleGraph.beckZeroDivisorGraph_eccent_zero`, `SimpleGraph.beckZeroDivisorGraph_radius_eq_one`,
  `SimpleGraph.beckZeroDivisorGraph_eq_top_iff`,
  `SimpleGraph.beckZeroDivisorGraph_ediam_eq_one_iff`,
  `SimpleGraph.beckZeroDivisorGraph_ediam_eq_two_iff`
* `SimpleGraph.beckZeroDivisorGraph_adj_iff_of_noZeroDivisors`,
  `SimpleGraph.beckZeroDivisorGraph_eq_starGraph`, `SimpleGraph.isThresholdGraph_starGraph`,
  `SimpleGraph.beckZeroDivisorGraph_isThresholdGraph_of_noZeroDivisors`,
  `SimpleGraph.isThresholdGraph_beckZeroDivisorGraph_zmod_five`,
  `SimpleGraph.isThresholdGraph_beckZeroDivisorGraph_zmod_four`,
  `SimpleGraph.not_isThresholdGraph_beckZeroDivisorGraph_zmod_twelve`

## References

* Rameez Raja, Samir Ahmad Wagay, *Realization of zero-divisor graphs of finite commutative
  rings as threshold graphs*, arXiv:2203.14217 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Beck's Zero-Divisor Graph and the Anderson–Livingston Embedding -/

namespace SimpleGraph

section BeckDefinition

/-- **Beck's zero-divisor graph** on a commutative monoid with zero `R`: distinct elements
`x ≠ y` are adjacent if and only if `x * y = 0`. -/
def beckZeroDivisorGraph (R : Type*) [CommMonoidWithZero R] : SimpleGraph R where
  Adj x y := x ≠ y ∧ x * y = 0
  symm := ⟨fun (x y : R) h ↦ ⟨h.1.symm, mul_comm x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `SimpleGraph.beckZeroDivisorGraph`. -/
theorem beckZeroDivisorGraph_def (R : Type*) [CommMonoidWithZero R] :
    beckZeroDivisorGraph R =
      { Adj := fun x y ↦ x ≠ y ∧ x * y = 0
        symm := ⟨fun (x y : R) h ↦ ⟨h.1.symm, mul_comm x y ▸ h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Logical characterization of adjacency in `SimpleGraph.beckZeroDivisorGraph`. -/
@[simp, grind =]
theorem beckZeroDivisorGraph_adj {R : Type*} [CommMonoidWithZero R] {x y : R} :
    (beckZeroDivisorGraph R).Adj x y ↔ x ≠ y ∧ x * y = 0 :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.beckZeroDivisorGraph R` for `[DecidableEq R]`. -/
instance instDecidableRelBeckZeroDivisorGraphAdj (R : Type*) [CommMonoidWithZero R]
    [DecidableEq R] : DecidableRel (beckZeroDivisorGraph R).Adj :=
  fun _ _ ↦ decidable_of_iff _ beckZeroDivisorGraph_adj.symm

/-- Canonical induced embedding of the Anderson–Livingston zero-divisor graph
`SimpleGraph.zeroDivisorGraph R` on nonzero zero divisors into Beck's zero-divisor graph
`SimpleGraph.beckZeroDivisorGraph R`. -/
def zeroDivisorGraphEmbeddingBeck (R : Type*) [CommMonoidWithZero R] :
    zeroDivisorGraph R ↪g beckZeroDivisorGraph R where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := by
    intro x y
    dsimp
    rw [beckZeroDivisorGraph_adj, zeroDivisorGraph_adj_iff_val_ne]

/-- Evaluation of `SimpleGraph.zeroDivisorGraphEmbeddingBeck` at a nonzero zero divisor. -/
@[simp]
theorem zeroDivisorGraphEmbeddingBeck_apply {R : Type*} [CommMonoidWithZero R]
    (x : Ring.nonZeroZeroDivisors R) :
    zeroDivisorGraphEmbeddingBeck R x = x.val := by
  rfl

end BeckDefinition

end SimpleGraph

/-! ### 2. Functoriality for Multiplicative Equivalences, Ring Equivalences, and Embeddings -/

namespace MulEquiv

section BeckZeroDivisorGraph

variable {M N P : Type*} [CommMonoidWithZero M] [CommMonoidWithZero N] [CommMonoidWithZero P]

private lemma map_eq_zero_iff_of_commMonoidWithZero (e : M ≃* N) {x : M} : e x = 0 ↔ x = 0 := by
  have h0 : e 0 = 0 := by
    calc e 0 = e (0 * e.symm 0) := by rw [zero_mul]
      _ = e 0 * e (e.symm 0) := map_mul e 0 (e.symm 0)
      _ = 0 := by rw [e.apply_symm_apply, mul_zero]
  rw [← h0, e.injective.eq_iff]

/-- A multiplicative equivalence `e : M ≃* N` between commutative monoids with zero induces an
isomorphism between their Beck zero-divisor graphs. -/
def beckZeroDivisorGraphIso (e : M ≃* N) :
    SimpleGraph.beckZeroDivisorGraph M ≃g SimpleGraph.beckZeroDivisorGraph N where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    change (SimpleGraph.beckZeroDivisorGraph N).Adj (e x) (e y) ↔
      (SimpleGraph.beckZeroDivisorGraph M).Adj x y
    rw [SimpleGraph.beckZeroDivisorGraph_adj, SimpleGraph.beckZeroDivisorGraph_adj,
      e.injective.ne_iff, ← map_mul, e.map_eq_zero_iff_of_commMonoidWithZero]

/-- Evaluation of `MulEquiv.beckZeroDivisorGraphIso` at `x : M`. -/
@[simp]
theorem beckZeroDivisorGraphIso_apply (e : M ≃* N) (x : M) :
    e.beckZeroDivisorGraphIso x = e x := by
  rfl

/-- Inverse evaluation of `MulEquiv.beckZeroDivisorGraphIso` at `y : N`. -/
@[simp]
theorem beckZeroDivisorGraphIso_symm_apply (e : M ≃* N) (y : N) :
    e.beckZeroDivisorGraphIso.symm y = e.symm y := by
  rfl

/-- The identity multiplicative equivalence induces the identity isomorphism on Beck's
zero-divisor graph. -/
@[simp]
theorem beckZeroDivisorGraphIso_refl :
    (MulEquiv.refl M).beckZeroDivisorGraphIso = SimpleGraph.Iso.refl := by
  ext; rfl

/-- Inversion of graph isomorphisms commutes with `MulEquiv.beckZeroDivisorGraphIso`. -/
theorem beckZeroDivisorGraphIso_symm (e : M ≃* N) :
    e.beckZeroDivisorGraphIso.symm = e.symm.beckZeroDivisorGraphIso := by
  ext; rfl

/-- Composition of multiplicative equivalences commutes with `MulEquiv.beckZeroDivisorGraphIso`. -/
@[simp]
theorem beckZeroDivisorGraphIso_trans (e₁ : M ≃* N) (e₂ : N ≃* P) :
    (e₁.trans e₂).beckZeroDivisorGraphIso =
      e₁.beckZeroDivisorGraphIso.trans e₂.beckZeroDivisorGraphIso := by
  ext; rfl

end BeckZeroDivisorGraph

end MulEquiv

namespace RingEquiv

section BeckZeroDivisorGraph

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring equivalence `e : R ≃+* S` induces a graph isomorphism between Beck's zero-divisor
graphs. -/
def beckZeroDivisorGraphIso (e : R ≃+* S) :
    SimpleGraph.beckZeroDivisorGraph R ≃g SimpleGraph.beckZeroDivisorGraph S :=
  e.toMulEquiv.beckZeroDivisorGraphIso

/-- Evaluation of `RingEquiv.beckZeroDivisorGraphIso` at `x : R`. -/
@[simp]
theorem beckZeroDivisorGraphIso_apply (e : R ≃+* S) (x : R) :
    e.beckZeroDivisorGraphIso x = e x := by
  rfl

/-- Inverse evaluation of `RingEquiv.beckZeroDivisorGraphIso` at `y : S`. -/
@[simp]
theorem beckZeroDivisorGraphIso_symm_apply (e : R ≃+* S) (y : S) :
    e.beckZeroDivisorGraphIso.symm y = e.symm y := by
  rfl

end BeckZeroDivisorGraph

end RingEquiv

namespace RingHom

section BeckZeroDivisorGraph

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- An injective ring homomorphism `f : R →+* S` induces an induced graph embedding of Beck's
zero-divisor graphs. -/
def beckZeroDivisorGraphEmbedding {f : R →+* S} (hf : Function.Injective f) :
    SimpleGraph.beckZeroDivisorGraph R ↪g SimpleGraph.beckZeroDivisorGraph S where
  toFun := f
  inj' := hf
  map_rel_iff' {x y} := by
    change (SimpleGraph.beckZeroDivisorGraph S).Adj (f x) (f y) ↔
      (SimpleGraph.beckZeroDivisorGraph R).Adj x y
    rw [SimpleGraph.beckZeroDivisorGraph_adj, SimpleGraph.beckZeroDivisorGraph_adj,
      hf.ne_iff, ← map_mul, map_eq_zero_iff f hf]

/-- Evaluation of `RingHom.beckZeroDivisorGraphEmbedding` at `x : R`. -/
@[simp]
theorem beckZeroDivisorGraphEmbedding_apply {f : R →+* S} (hf : Function.Injective f) (x : R) :
    beckZeroDivisorGraphEmbedding hf x = f x := by
  rfl

end BeckZeroDivisorGraph

end RingHom

/-! ### 3. Universal Zero, Connectivity, Diameter Dichotomy, and Radius -/

namespace SimpleGraph

section BeckMetric

/-- The element `0 : R` is a universal vertex in `SimpleGraph.beckZeroDivisorGraph R`. -/
theorem isUniversal_zero_beckZeroDivisorGraph (R : Type*) [CommMonoidWithZero R] :
    (beckZeroDivisorGraph R).IsUniversal (0 : R) :=
  fun x hx ↦ beckZeroDivisorGraph_adj.mpr ⟨hx, zero_mul x⟩

/-- `SimpleGraph.beckZeroDivisorGraph R` is connected for every commutative monoid with zero `R`.
-/
theorem beckZeroDivisorGraph_connected (R : Type*) [CommMonoidWithZero R] :
    (beckZeroDivisorGraph R).Connected :=
  Connected.of_isUniversal (isUniversal_zero_beckZeroDivisorGraph R)

/-- The extended diameter of `SimpleGraph.beckZeroDivisorGraph R` is at most `2`. -/
theorem beckZeroDivisorGraph_ediam_le_two (R : Type*) [CommMonoidWithZero R] :
    (beckZeroDivisorGraph R).ediam ≤ 2 := by
  have h0 : (beckZeroDivisorGraph R).eccent (0 : R) ≤ 1 :=
    (eccent_le_one_iff (0 : R)).mpr (isUniversal_zero_beckZeroDivisorGraph R)
  calc
    (beckZeroDivisorGraph R).ediam ≤ 2 * (beckZeroDivisorGraph R).eccent (0 : R) :=
      ediam_le_two_mul_eccent (0 : R)
    _ ≤ 2 * 1 := by gcongr
    _ = 2 := mul_one 2

/-- The integer diameter of `SimpleGraph.beckZeroDivisorGraph R` is at most `2`. -/
theorem beckZeroDivisorGraph_diam_le_two (R : Type*) [CommMonoidWithZero R] :
    (beckZeroDivisorGraph R).diam ≤ 2 :=
  ENat.toNat_le_of_le_natCast (beckZeroDivisorGraph_ediam_le_two R)

/-- Any two elements of `R` are at extended distance at most `2` in
`SimpleGraph.beckZeroDivisorGraph R`. -/
theorem beckZeroDivisorGraph_edist_le_two (R : Type*) [CommMonoidWithZero R] (x y : R) :
    (beckZeroDivisorGraph R).edist x y ≤ 2 :=
  edist_le_ediam.trans (beckZeroDivisorGraph_ediam_le_two R)

/-- Any two elements of `R` are at integer distance at most `2` in
`SimpleGraph.beckZeroDivisorGraph R`. -/
theorem beckZeroDivisorGraph_dist_le_two (R : Type*) [CommMonoidWithZero R] (x y : R) :
    (beckZeroDivisorGraph R).dist x y ≤ 2 :=
  ENat.toNat_le_of_le_natCast (beckZeroDivisorGraph_edist_le_two R x y)

/-- In `SimpleGraph.beckZeroDivisorGraph R`, the integer distance casts to the extended distance. -/
theorem natCast_dist_beckZeroDivisorGraph (R : Type*) [CommMonoidWithZero R] (x y : R) :
    ((beckZeroDivisorGraph R).dist x y : ℕ∞) = (beckZeroDivisorGraph R).edist x y :=
  (beckZeroDivisorGraph_connected R x y).coe_dist_eq_edist

/-- In `SimpleGraph.beckZeroDivisorGraph R`, the integer diameter casts to the extended diameter. -/
theorem natCast_diam_beckZeroDivisorGraph (R : Type*) [CommMonoidWithZero R] :
    ((beckZeroDivisorGraph R).diam : ℕ∞) = (beckZeroDivisorGraph R).ediam :=
  natCast_diam_eq_ediam_iff.mpr <|
    ne_top_of_le_ne_top (by simp) (beckZeroDivisorGraph_ediam_le_two R)

/-- In a nontrivial commutative monoid with zero `R`, the vertex `0` has eccentricity `1` in
`SimpleGraph.beckZeroDivisorGraph R`. -/
theorem beckZeroDivisorGraph_eccent_zero (R : Type*) [CommMonoidWithZero R] [Nontrivial R] :
    (beckZeroDivisorGraph R).eccent (0 : R) = 1 :=
  (eccent_eq_one_iff (0 : R)).mpr (isUniversal_zero_beckZeroDivisorGraph R)

/-- In a nontrivial commutative monoid with zero `R`, `SimpleGraph.beckZeroDivisorGraph R` has
radius `1`. -/
theorem beckZeroDivisorGraph_radius_eq_one (R : Type*) [CommMonoidWithZero R] [Nontrivial R] :
    (beckZeroDivisorGraph R).radius = 1 :=
  le_antisymm (radius_le_eccent.trans_eq (beckZeroDivisorGraph_eccent_zero R))
    (Order.one_le_iff_ne_zero.mpr radius_ne_zero_of_nontrivial)

/-- Two vertices `x, y : R` lie at extended distance `2` in `SimpleGraph.beckZeroDivisorGraph R`
if and only if `x ≠ y` and `x * y ≠ 0`. -/
theorem beckZeroDivisorGraph_edist_eq_two_iff {R : Type*} [CommMonoidWithZero R] {x y : R} :
    (beckZeroDivisorGraph R).edist x y = 2 ↔ x ≠ y ∧ x * y ≠ 0 := by
  have hle : (beckZeroDivisorGraph R).dist x y ≤ 2 := beckZeroDivisorGraph_dist_le_two R x y
  have hcoe := natCast_dist_beckZeroDivisorGraph R x y
  refine ⟨fun h ↦ ⟨fun heq ↦ by simp [heq] at h, fun hmul ↦ ?_⟩, fun ⟨hne, hmul⟩ ↦ ?_⟩
  · have hne : x ≠ y := fun heq ↦ by simp [heq] at h
    have hadj : (beckZeroDivisorGraph R).Adj x y := beckZeroDivisorGraph_adj.mpr ⟨hne, hmul⟩
    have h1 := edist_eq_one_iff_adj.mpr hadj
    rw [h] at h1
    exact absurd h1 (by decide)
  · have hd0 : (beckZeroDivisorGraph R).dist x y ≠ 0 := fun hd ↦ hne <| by
      simpa [hd] using hcoe.symm
    have hd1 : (beckZeroDivisorGraph R).dist x y ≠ 1 := fun hd ↦ hmul <| by
      have hadj : (beckZeroDivisorGraph R).Adj x y := by
        rw [← edist_eq_one_iff_adj, ← hcoe, hd]; rfl
      exact (beckZeroDivisorGraph_adj.mp hadj).2
    rw [← hcoe, show (beckZeroDivisorGraph R).dist x y = 2 by omega]
    rfl

/-- Two vertices `x, y : R` lie at integer distance `2` in `SimpleGraph.beckZeroDivisorGraph R`
if and only if `x ≠ y` and `x * y ≠ 0`. -/
theorem beckZeroDivisorGraph_dist_eq_two_iff {R : Type*} [CommMonoidWithZero R] {x y : R} :
    (beckZeroDivisorGraph R).dist x y = 2 ↔ x ≠ y ∧ x * y ≠ 0 := by
  rw [← ENat.natCast_inj, natCast_dist_beckZeroDivisorGraph, Nat.cast_ofNat,
    beckZeroDivisorGraph_edist_eq_two_iff]

/-- `SimpleGraph.beckZeroDivisorGraph R` is complete if and only if distinct elements multiply to
`0`. -/
theorem beckZeroDivisorGraph_eq_top_iff_mul_eq_zero (R : Type*) [CommMonoidWithZero R] :
    beckZeroDivisorGraph R = ⊤ ↔ ∀ x y : R, x ≠ y → x * y = 0 := by
  rw [eq_top_iff_forall_ne_adj]
  exact ⟨fun h x y hne ↦ (beckZeroDivisorGraph_adj.mp (h x y hne)).2,
    fun h x y hne ↦ beckZeroDivisorGraph_adj.mpr ⟨hne, h x y hne⟩⟩

/-- `SimpleGraph.beckZeroDivisorGraph R` is complete if and only if every element of `R` equals
`0` or `1`. -/
theorem beckZeroDivisorGraph_eq_top_iff (R : Type*) [CommMonoidWithZero R] :
    beckZeroDivisorGraph R = ⊤ ↔ ∀ x : R, x = 0 ∨ x = 1 := by
  rw [beckZeroDivisorGraph_eq_top_iff_mul_eq_zero]
  refine ⟨fun h x ↦ ?_, fun h x y hne ↦ ?_⟩
  · by_cases hx1 : x = 1
    · exact Or.inr hx1
    · exact Or.inl (by simpa using h x 1 hx1)
  · rcases h x with rfl | rfl
    · exact zero_mul y
    · rcases h y with rfl | rfl
      · exact mul_zero 1
      · exact absurd rfl hne

/-- `SimpleGraph.beckZeroDivisorGraph R` has extended diameter `1` if and only if `R` is
nontrivial and every element of `R` equals `0` or `1`. -/
theorem beckZeroDivisorGraph_ediam_eq_one_iff (R : Type*) [CommMonoidWithZero R] :
    (beckZeroDivisorGraph R).ediam = 1 ↔ Nontrivial R ∧ ∀ x : R, x = 0 ∨ x = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hn, hall⟩ ↦ ?_⟩
  · have : Nontrivial R := nontrivial_of_ediam_ne_zero (by rw [h]; exact one_ne_zero)
    exact ⟨this, (beckZeroDivisorGraph_eq_top_iff R).mp (ediam_eq_one.mp h)⟩
  · exact ediam_eq_one.mpr ((beckZeroDivisorGraph_eq_top_iff R).mpr hall)

/-- `SimpleGraph.beckZeroDivisorGraph R` has integer diameter `1` if and only if `R` is nontrivial
and every element of `R` equals `0` or `1`. -/
theorem beckZeroDivisorGraph_diam_eq_one_iff (R : Type*) [CommMonoidWithZero R] :
    (beckZeroDivisorGraph R).diam = 1 ↔ Nontrivial R ∧ ∀ x : R, x = 0 ∨ x = 1 := by
  rw [← ENat.natCast_inj, natCast_diam_beckZeroDivisorGraph, Nat.cast_one,
    beckZeroDivisorGraph_ediam_eq_one_iff]

/-- `SimpleGraph.beckZeroDivisorGraph R` has extended diameter `2` if and only if `R` contains
an element distinct from both `0` and `1`. -/
theorem beckZeroDivisorGraph_ediam_eq_two_iff (R : Type*) [CommMonoidWithZero R] :
    (beckZeroDivisorGraph R).ediam = 2 ↔ ∃ x : R, x ≠ 0 ∧ x ≠ 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx0, hx1⟩ ↦ ?_⟩
  · by_contra! hall
    cases subsingleton_or_nontrivial R with
    | inl hsub =>
      have h0 : (beckZeroDivisorGraph R).ediam = 0 := ediam_eq_zero_of_subsingleton
      rw [h] at h0
      exact absurd h0 (by decide)
    | inr hnontriv =>
      have h1 : (beckZeroDivisorGraph R).ediam = 1 :=
        (beckZeroDivisorGraph_ediam_eq_one_iff R).mpr
          ⟨hnontriv, fun x ↦ or_iff_not_imp_left.mpr (hall x)⟩
      rw [h] at h1
      exact absurd h1 (by decide)
  · have hd2 : (beckZeroDivisorGraph R).edist x 1 = 2 :=
      beckZeroDivisorGraph_edist_eq_two_iff.mpr ⟨hx1, by simpa using hx0⟩
    exact le_antisymm (beckZeroDivisorGraph_ediam_le_two R) (hd2 ▸ edist_le_ediam)

/-- `SimpleGraph.beckZeroDivisorGraph R` has integer diameter `2` if and only if `R` contains an
element distinct from both `0` and `1`. -/
theorem beckZeroDivisorGraph_diam_eq_two_iff (R : Type*) [CommMonoidWithZero R] :
    (beckZeroDivisorGraph R).diam = 2 ↔ ∃ x : R, x ≠ 0 ∧ x ≠ 1 := by
  rw [← ENat.natCast_inj, natCast_diam_beckZeroDivisorGraph, Nat.cast_ofNat,
    beckZeroDivisorGraph_ediam_eq_two_iff]

/-- Finite diameter-`1` witness: `SimpleGraph.beckZeroDivisorGraph (ZMod 2)` has extended
diameter `1`. -/
theorem beckZeroDivisorGraph_zmod_two_ediam :
    (beckZeroDivisorGraph (ZMod 2)).ediam = 1 :=
  (beckZeroDivisorGraph_ediam_eq_one_iff (ZMod 2)).mpr ⟨inferInstance, by decide⟩

/-- Finite distance-`2` witness: in `SimpleGraph.beckZeroDivisorGraph (ZMod 4)`, the vertices
`1` and `3` have extended distance `2` since `1 * 3 = 3 ≠ 0`. -/
theorem beckZeroDivisorGraph_zmod_four_edist_one_three :
    (beckZeroDivisorGraph (ZMod 4)).edist 1 3 = 2 :=
  beckZeroDivisorGraph_edist_eq_two_iff.mpr ⟨by decide, by decide⟩

/-- Finite diameter-`2` witness: `SimpleGraph.beckZeroDivisorGraph (ZMod 4)` has extended
diameter `2`. -/
theorem beckZeroDivisorGraph_zmod_four_ediam :
    (beckZeroDivisorGraph (ZMod 4)).ediam = 2 :=
  le_antisymm (beckZeroDivisorGraph_ediam_le_two (ZMod 4))
    (beckZeroDivisorGraph_zmod_four_edist_one_three ▸ edist_le_ediam)

/-- Finite integer-diameter-`2` witness: `SimpleGraph.beckZeroDivisorGraph (ZMod 4)` has
diameter `2`. -/
theorem beckZeroDivisorGraph_zmod_four_diam :
    (beckZeroDivisorGraph (ZMod 4)).diam = 2 :=
  congrArg ENat.toNat beckZeroDivisorGraph_zmod_four_ediam

end BeckMetric

/-! ### 4. Star Structure under `NoZeroDivisors` and Threshold Property -/

section BeckStarAndThreshold

/-- When `R` has no nonzero zero divisors (`NoZeroDivisors R`), two vertices are adjacent in
`SimpleGraph.beckZeroDivisorGraph R` if and only if they are distinct and at least one equals
`0`. -/
theorem beckZeroDivisorGraph_adj_iff_of_noZeroDivisors {R : Type*} [CommMonoidWithZero R]
    [NoZeroDivisors R] {x y : R} :
    (beckZeroDivisorGraph R).Adj x y ↔ x ≠ y ∧ (x = 0 ∨ y = 0) := by
  rw [beckZeroDivisorGraph_adj, mul_eq_zero]

/-- Whenever `R` has no nonzero zero divisors (`NoZeroDivisors R`),
`SimpleGraph.beckZeroDivisorGraph R` equals the star graph `SimpleGraph.starGraph (0 : R)`
centered at `0`. -/
theorem beckZeroDivisorGraph_eq_starGraph (R : Type*) [CommMonoidWithZero R] [NoZeroDivisors R] :
    beckZeroDivisorGraph R = starGraph (0 : R) := by
  ext x y
  rw [beckZeroDivisorGraph_adj_iff_of_noZeroDivisors, starGraph_adj]

/-- Whenever `R` has no nonzero zero divisors (`NoZeroDivisors R`),
`SimpleGraph.beckZeroDivisorGraph R` is a threshold graph (realized by weight `1` at `0` and
weight `0` elsewhere, with threshold `0`). -/
theorem beckZeroDivisorGraph_isThresholdGraph_of_noZeroDivisors (R : Type*)
    [CommMonoidWithZero R] [NoZeroDivisors R] :
    (beckZeroDivisorGraph R).IsThresholdGraph := by
  classical
  refine ⟨fun x ↦ if x = 0 then (1 : ℝ) else 0, 0, ?_⟩
  ext x y
  rw [beckZeroDivisorGraph_adj_iff_of_noZeroDivisors, weightedThresholdGraph_adj]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

/-- Non-degenerate integral-domain witness: `SimpleGraph.beckZeroDivisorGraph (ZMod 5)` is a
threshold graph. -/
theorem isThresholdGraph_beckZeroDivisorGraph_zmod_five :
    (beckZeroDivisorGraph (ZMod 5)).IsThresholdGraph := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact beckZeroDivisorGraph_isThresholdGraph_of_noZeroDivisors (ZMod 5)

/-- Non-domain threshold witness: `SimpleGraph.beckZeroDivisorGraph (ZMod 4)` is a threshold
graph, even though `ZMod 4` has zero divisors (`2 * 2 = 0`). -/
theorem isThresholdGraph_beckZeroDivisorGraph_zmod_four :
    (beckZeroDivisorGraph (ZMod 4)).IsThresholdGraph := by
  have hstar : ∀ x y : ZMod 4, (x ≠ y ∧ x * y = 0) ↔ (x ≠ y ∧ (x = 0 ∨ y = 0)) := by decide
  refine ⟨fun x ↦ if x = 0 then (1 : ℝ) else 0, 0, ?_⟩
  ext x y
  rw [beckZeroDivisorGraph_adj, weightedThresholdGraph_adj, hstar x y]
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

/-- `NoZeroDivisors` is sufficient but not necessary for `SimpleGraph.IsThresholdGraph`:
`SimpleGraph.beckZeroDivisorGraph (ZMod 4)` is a threshold graph while `ZMod 4` fails
`NoZeroDivisors`. -/
theorem isThresholdGraph_and_not_noZeroDivisors_zmod_four :
    (beckZeroDivisorGraph (ZMod 4)).IsThresholdGraph ∧ ¬ NoZeroDivisors (ZMod 4) := by
  refine ⟨isThresholdGraph_beckZeroDivisorGraph_zmod_four, fun _ ↦ ?_⟩
  have hmul : (2 : ZMod 4) * 2 = 0 := by decide
  rcases eq_zero_or_eq_zero_of_mul_eq_zero hmul with h2 | h2 <;> exact absurd h2 (by decide)

/-- Non-threshold witness: `SimpleGraph.beckZeroDivisorGraph (ZMod 12)` is not a threshold graph,
because `3, 4, 6, 2` exhibit `3 * 4 = 0`, `6 * 2 = 0`, `3 * 6 ≠ 0`, and `4 * 2 ≠ 0`. -/
theorem not_isThresholdGraph_beckZeroDivisorGraph_zmod_twelve :
    ¬ (beckZeroDivisorGraph (ZMod 12)).IsThresholdGraph := by
  rintro ⟨w, t, h⟩
  have h34 : t < w 3 + w 4 :=
    (weightedThresholdGraph_adj.mp (h ▸ beckZeroDivisorGraph_adj.mpr ⟨by decide, by decide⟩)).2
  have h62 : t < w 6 + w 2 :=
    (weightedThresholdGraph_adj.mp (h ▸ beckZeroDivisorGraph_adj.mpr ⟨by decide, by decide⟩)).2
  have h36 : ¬ (t < w 3 + w 6) := fun hlt ↦ by
    have hadj : (beckZeroDivisorGraph (ZMod 12)).Adj 3 6 :=
      h.symm ▸ weightedThresholdGraph_adj.mpr ⟨by decide, hlt⟩
    exact (by decide : (3 : ZMod 12) * 6 ≠ 0) (beckZeroDivisorGraph_adj.mp hadj).2
  have h42 : ¬ (t < w 4 + w 2) := fun hlt ↦ by
    have hadj : (beckZeroDivisorGraph (ZMod 12)).Adj 4 2 :=
      h.symm ▸ weightedThresholdGraph_adj.mpr ⟨by decide, hlt⟩
    exact (by decide : (4 : ZMod 12) * 2 ≠ 0) (beckZeroDivisorGraph_adj.mp hadj).2
  linarith

end BeckStarAndThreshold

end SimpleGraph

module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality

/-!
# Binary Affine Subspaces, Invertibility Bounds, and Multiscale Flag Isolation

This module develops textbook results on affine subspaces over finite fields with emphasis on the
binary field `ZMod 2`:

1. **Boolean-to-`ZMod 2` algebraic bridges**: ring isomorphism `Bool ≃+* ZMod 2` (with respect to
   `BooleanRing Bool`) and coordinatewise additive equivalence `(Fin n → Bool) ≃+ (Fin n → ZMod 2)`.
2. **Cardinality and linear-equation presentations of affine subspaces**: every nonempty affine
   subspace `W` over a finite field `K` has cardinality `|K| ^ dim W`, and every nonempty affine
   subspace of `Fin d → K` of codimension `r = d - dim W` is cut out by `r` linearly independent
   linear forms.
3. **Uniform binary matrix invertibility and dimension-free affine hashing**: at least `1 / 4` of
   all `m × m` matrices over `ZMod 2` are invertible, and choosing a codimension `i ∈ {0, …, d}`
   uniformly followed by a uniform `i × n` matrix over `ZMod 2` isolates a unique element of any
   nonempty affine subspace `W ⊆ (Fin n → ZMod 2)` of dimension at most `d` with probability at
   least `1 / (4 * (d + 1))`.
4. **Multiscale affine-flag singleton intersection bound**: for every subset `T` of
   `Fin d → ZMod 2`, summing the singleton-intersection probabilities `Pr_{K_s}[|T ∩ K_s| = 1]`
   over uniformly random affine `s`-subspaces for `0 ≤ s < d` yields at most `2 - 2 ^ (1 - d) ≤ 2`.

All declarations are proved under standard Lean axioms.

## Main definitions

* `PaperLib.BinaryAffine.boolRingEquivZMod2`: ring isomorphism `Bool ≃+* ZMod 2`.
* `PaperLib.BinaryAffine.bitVecAddEquivF2`: additive equivalence
  `(Fin n → Bool) ≃+ (Fin n → ZMod 2)`.
* `PaperLib.BinaryAffine.IsAffineFlatOfDim`: predicate that a finite subset of `Fin d → ZMod 2` is a
  nonempty affine subspace of dimension `s`.
* `PaperLib.BinaryAffine.affineFinset`: point `Finset` of an affine subspace of `Fin n → ZMod 2`.
* `PaperLib.BinaryAffine.affineFlatsOfDim`: the `Finset` of all affine `s`-subspaces of
  `Fin d → ZMod 2`.

## Main results

* `PaperLib.BinaryAffine.card_affineSubspace_of_nonempty`:
  `Nat.card W = Fintype.card K ^ finrank W`.
* `PaperLib.BinaryAffine.exists_linearIndependent_presentation`: linear-equation presentation of any
  nonempty affine subspace of `Fin d → K`.
* `PaperLib.BinaryAffine.two_pow_le_four_mul_card_isUnit_matrix`: at least `1 / 4` of `m × m`
  matrices over `ZMod 2` are units.
* `PaperLib.BinaryAffine.two_pow_le_four_mul_card_affine_inter_ker_eq_one`: uniform `m × n` binary
  linear maps isolate any `m`-dimensional nonempty affine subspace with probability `≥ 1 / 4`.
* `PaperLib.BinaryAffine.inv_four_mul_succ_le_avg_prob_zeroHash`: dimension-free affine hashing
  isolates any nonempty affine subspace of dimension at most `d` with probability at least
  `1 / (4 * (d + 1))`.
* `PaperLib.BinaryAffine.sum_prob_inter_affineFlatsOfDim_eq_one_le`: multiscale affine-flag
  singleton sum is at most `2 - 2 ^ (1 - (d : ℤ))`.

## References

* L. G. Valiant and V. V. Vazirani, *NP is as easy as detecting unique solutions*, Theoretical
  Computer Science **47** (1986), 85–93, `doi:10.1016/0304-3975(86)90135-0`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications **20**, Cambridge University Press, 1997, `ISBN 978-0-521-39231-0`.
* Sebastian Ben Daniel, *Constant-Probability Witness Isolation Implies
  $\mathrm{NP}\subseteq\mathrm{P/poly}$*, arXiv:2609.29302 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.BinaryAffine

open scoped BigOperators

/-! ### 1. Boolean Ring and `ZMod 2` Coordinate Equivalences -/

/-- The canonical ring isomorphism between `Bool` (equipped with `BooleanRing Bool`, where addition
is XOR and multiplication is AND) and `ZMod 2`. -/
@[expose, simps]
def boolRingEquivZMod2 : Bool ≃+* ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> rfl
  map_mul' a b := by cases a <;> cases b <;> decide
  map_add' a b := by cases a <;> cases b <;> decide

/-- Coordinatewise additive equivalence between Boolean bit-vectors `Fin n → Bool` and the binary
vector space `Fin n → ZMod 2`. -/
@[expose, simps]
def bitVecAddEquivF2 (n : ℕ) : (Fin n → Bool) ≃+ (Fin n → ZMod 2) where
  toFun x i := boolRingEquivZMod2 (x i)
  invFun v i := boolRingEquivZMod2.symm (v i)
  left_inv x := funext fun i => boolRingEquivZMod2.left_inv (x i)
  right_inv v := funext fun i => boolRingEquivZMod2.right_inv (v i)
  map_add' x y := funext fun i => boolRingEquivZMod2.map_add (x i) (y i)

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

/-! ### 2. Cardinality and Equation Presentations of Finite Affine Subspaces -/

section FiniteFieldAffine

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every nonempty affine subspace `W` of a finite vector space `V` over a finite field `K` has
cardinality `Fintype.card K ^ Module.finrank K W.direction`. -/
theorem card_affineSubspace_of_nonempty [Fintype K] [Finite V] (W : AffineSubspace K V)
    (hW : (W : Set V).Nonempty) :
    Nat.card W = Fintype.card K ^ Module.finrank K W.direction := by
  have : Finite W.direction := Subtype.finite
  have : Module.Finite K W.direction := Module.Finite.of_finite
  exact AffineSubspace.card_eq_pow_finrank_direction hW

/-- Every nonempty affine subspace `W` of `Fin d → K` of dimension `s = finrank K W.direction` is
cut out by `d - s` linearly independent linear forms `λ_a : (Fin d → K) →ₗ[K] K` and scalars
`β_a : K`. -/
theorem exists_linearIndependent_presentation {d : ℕ} (W : AffineSubspace K (Fin d → K))
    (hW : (W : Set (Fin d → K)).Nonempty) :
    ∃ (lam : Fin (d - Module.finrank K W.direction) → ((Fin d → K) →ₗ[K] K))
      (beta : Fin (d - Module.finrank K W.direction) → K),
      LinearIndependent K lam ∧
      ∀ t : Fin d → K, t ∈ W ↔ ∀ a, lam a t = beta a := by
  obtain ⟨p₀, hp₀⟩ := hW
  set U := W.direction
  have hsum : Module.finrank K ((Fin d → K) ⧸ U) + Module.finrank K U = d := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_quotient_add_finrank U
  have hq : Module.finrank K ((Fin d → K) ⧸ U) = d - Module.finrank K U := by omega
  let b : Module.Basis (Fin (d - Module.finrank K U)) K ((Fin d → K) ⧸ U) :=
    Module.finBasisOfFinrankEq K ((Fin d → K) ⧸ U) hq
  let lam : Fin (d - Module.finrank K U) → ((Fin d → K) →ₗ[K] K) :=
    fun a => (b.coord a).comp U.mkQ
  let beta : Fin (d - Module.finrank K U) → K := fun a => lam a p₀
  refine ⟨lam, beta, ?_, fun t => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hq_surj : Function.Surjective U.mkQ := Submodule.mkQ_surjective U
    have hcoord : ∑ a, g a • b.coord a = 0 := by
      apply LinearMap.ext
      intro q
      obtain ⟨v, rfl⟩ := hq_surj q
      simpa [lam, LinearMap.sum_apply, LinearMap.smul_apply] using
        LinearMap.congr_fun hg v
    intro a
    simpa [b.repr_self, Finsupp.single_apply] using LinearMap.congr_fun hcoord (b a)
  · have hmem : t ∈ W ↔ t - p₀ ∈ U := by
      rw [← vsub_eq_sub]
      exact ⟨fun ht => AffineSubspace.vsub_mem_direction ht hp₀,
        fun hu => by simpa using AffineSubspace.vadd_mem_of_mem_direction hu hp₀⟩
    rw [hmem, ← Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h0 a
      have hsub : lam a (t - p₀) = 0 := by
        simp [lam, Submodule.mkQ_apply, h0]
      simpa [beta, map_sub, sub_eq_zero] using hsub
    · intro hall
      apply b.ext_elem
      intro a
      have hsub : lam a (t - p₀) = 0 := by
        simp [beta, map_sub, hall a]
      simpa [lam, Module.Basis.coord_apply, Submodule.mkQ_apply] using hsub

end FiniteFieldAffine

/-! ### 3. Singletons, Pairs, and Affine Flats over `ZMod 2` -/

/-- A finite subset `K` of `Fin d → ZMod 2` is an affine `s`-flat if it is the underlying set of a
nonempty `AffineSubspace (ZMod 2) (Fin d → ZMod 2)` of direction `finrank` equal to `s`. -/
@[expose]
def IsAffineFlatOfDim (d s : ℕ) (K : Finset (Fin d → ZMod 2)) : Prop :=
  ∃ W : AffineSubspace (ZMod 2) (Fin d → ZMod 2),
    (W : Set (Fin d → ZMod 2)).Nonempty ∧
    Module.finrank (ZMod 2) W.direction = s ∧
    (K : Set (Fin d → ZMod 2)) = (W : Set (Fin d → ZMod 2))

/-- Characterization of `IsAffineFlatOfDim`. -/
theorem isAffineFlatOfDim_iff {d s : ℕ} {K : Finset (Fin d → ZMod 2)} :
    IsAffineFlatOfDim d s K ↔
      ∃ W : AffineSubspace (ZMod 2) (Fin d → ZMod 2),
        (W : Set (Fin d → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) W.direction = s ∧
        (K : Set (Fin d → ZMod 2)) = (W : Set (Fin d → ZMod 2)) :=
  Iff.rfl

/-- Every affine `s`-flat in `Fin d → ZMod 2` has cardinality `2 ^ s`. -/
theorem IsAffineFlatOfDim.card_eq {d s : ℕ} {K : Finset (Fin d → ZMod 2)}
    (hK : IsAffineFlatOfDim d s K) : K.card = 2 ^ s := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨W, hWne, hdim, hset⟩ := hK
  have hcard := AffineSubspace.card_eq_pow_finrank_direction (K := ZMod 2) hWne
  have heq : Nat.card W = K.card := by
    classical
    let eWK : W ≃ K :=
      { toFun := fun x => ⟨x.val, Finset.mem_coe.mp ((Set.ext_iff.mp hset x.val).mpr x.property)⟩
        invFun := fun x => ⟨x.val, (Set.ext_iff.mp hset x.val).mp (Finset.mem_coe.mpr x.property)⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    rw [Nat.card_congr eWK, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← heq, hcard, ZMod.card 2, hdim]

/-- Every affine `s`-flat in `Fin d → ZMod 2` has `s ≤ d`. -/
theorem IsAffineFlatOfDim.le_dim {d s : ℕ} {K : Finset (Fin d → ZMod 2)}
    (hK : IsAffineFlatOfDim d s K) : s ≤ d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨W, -, hdim, -⟩ := hK
  rw [← hdim]
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le W.direction

/-- The `Finset` of points of an affine subspace `W` of `Fin n → ZMod 2`. -/
noncomputable def affineFinset {n : ℕ} (W : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    Finset (Fin n → ZMod 2) :=
  have := Classical.propDecidable
  Finset.univ.filter (· ∈ W)

/-- Membership in `affineFinset W` is membership in `W`. -/
@[simp]
theorem mem_affineFinset {n : ℕ} {W : AffineSubspace (ZMod 2) (Fin n → ZMod 2)}
    {x : Fin n → ZMod 2} :
    x ∈ affineFinset W ↔ x ∈ W := by
  classical
  simp [affineFinset]

/-- The `Finset` of all affine `s`-subspaces of `Fin d → ZMod 2`, represented by their point
sets. -/
noncomputable def affineFlatsOfDim (d s : ℕ) : Finset (Finset (Fin d → ZMod 2)) :=
  have := Classical.propDecidable
  Finset.univ.filter (IsAffineFlatOfDim d s)

/-- Membership in `affineFlatsOfDim d s` is `IsAffineFlatOfDim d s`. -/
theorem mem_affineFlatsOfDim {d s : ℕ} {K : Finset (Fin d → ZMod 2)} :
    K ∈ affineFlatsOfDim d s ↔ IsAffineFlatOfDim d s K := by
  classical
  simp [affineFlatsOfDim]

/-- Every singleton `{x}` in `Fin d → ZMod 2` is an affine `0`-flat. -/
theorem isAffineFlatOfDim_zero_singleton {d : ℕ} (x : Fin d → ZMod 2) :
    IsAffineFlatOfDim d 0 {x} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let W : AffineSubspace (ZMod 2) (Fin d → ZMod 2) := AffineSubspace.mk' x ⊥
  refine ⟨W, ⟨x, AffineSubspace.self_mem_mk' x ⊥⟩, ?_, ?_⟩
  · dsimp only [W]
    rw [AffineSubspace.direction_mk']
    exact finrank_bot (ZMod 2) (Fin d → ZMod 2)
  · ext z
    simp [W, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]

/-- The `0`-dimensional affine flats of `Fin d → ZMod 2` are precisely the singletons. -/
theorem isAffineFlatOfDim_zero_iff {d : ℕ} {K : Finset (Fin d → ZMod 2)} :
    IsAffineFlatOfDim d 0 K ↔ K.card = 1 := by
  constructor
  · intro hK
    simpa using hK.card_eq
  · intro hcard
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    exact isAffineFlatOfDim_zero_singleton x

/-- Every `2`-element subset `{x, y}` (`x ≠ y`) in `Fin d → ZMod 2` is an affine `1`-flat. -/
theorem isAffineFlatOfDim_one_pair {d : ℕ} {x y : Fin d → ZMod 2} (hxy : x ≠ y) :
    IsAffineFlatOfDim d 1 {x, y} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U : Submodule (ZMod 2) (Fin d → ZMod 2) := Submodule.span (ZMod 2) {y - x}
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hdim : Module.finrank (ZMod 2) U = 1 := finrank_span_singleton hne
  let W : AffineSubspace (ZMod 2) (Fin d → ZMod 2) := AffineSubspace.mk' x U
  refine ⟨W, ⟨x, AffineSubspace.self_mem_mk' x U⟩, ?_, ?_⟩
  · dsimp only [W]
    rw [AffineSubspace.direction_mk']
    exact hdim
  · ext z
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      SetLike.mem_coe, W, AffineSubspace.mem_mk', vsub_eq_sub, U, Submodule.mem_span_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rintro ⟨c, hc⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · simp only [zero_smul] at hc
        left
        exact sub_eq_zero.mp hc.symm
      · simp only [one_smul] at hc
        right
        exact (sub_left_inj.mp hc).symm

/-- Over `ZMod 2`, the `1`-dimensional affine flats of `Fin d → ZMod 2` are precisely the
`2`-element subsets. -/
theorem isAffineFlatOfDim_one_iff {d : ℕ} {K : Finset (Fin d → ZMod 2)} :
    IsAffineFlatOfDim d 1 K ↔ K.card = 2 := by
  constructor
  · intro hK
    simpa using hK.card_eq
  · intro hcard
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    exact isAffineFlatOfDim_one_pair hxy

/-- `affineFlatsOfDim d 1` equals the powerset of size `2` of `Fin d → ZMod 2`. -/
theorem affineFlatsOfDim_one_eq_powersetCard_two (d : ℕ) :
    affineFlatsOfDim d 1 = (Finset.univ : Finset (Fin d → ZMod 2)).powersetCard 2 := by
  ext K
  rw [mem_affineFlatsOfDim, isAffineFlatOfDim_one_iff, Finset.mem_powersetCard]
  simp

/-- `affineFlatsOfDim d 0` equals the powerset of size `1` of `Fin d → ZMod 2`. -/
theorem affineFlatsOfDim_zero_eq_powersetCard_one (d : ℕ) :
    affineFlatsOfDim d 0 = (Finset.univ : Finset (Fin d → ZMod 2)).powersetCard 1 := by
  ext K
  rw [mem_affineFlatsOfDim, isAffineFlatOfDim_zero_iff, Finset.mem_powersetCard]
  simp

/-- For every `s ≤ d`, `affineFlatsOfDim d s` is nonempty. -/
theorem affineFlatsOfDim_nonempty {d s : ℕ} (hs : s ≤ d) :
    (affineFlatsOfDim d s).Nonempty := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let emb : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun u j => if h : j.val < s then u ⟨j.val, h⟩ else 0
      map_add' := fun u v => funext fun j => by
        by_cases h : j.val < s <;> simp [h]
      map_smul' := fun c u => funext fun j => by
        by_cases h : j.val < s <;> simp [h, mul_zero] }
  have hinj : Function.Injective emb := by
    intro u v huv
    funext i
    have := congrFun huv ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩
    simpa [emb, i.isLt] using this
  let U : Submodule (ZMod 2) (Fin d → ZMod 2) := LinearMap.range emb
  have hdim : Module.finrank (ZMod 2) U = s := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let W : AffineSubspace (ZMod 2) (Fin d → ZMod 2) := AffineSubspace.mk' 0 U
  let K : Finset (Fin d → ZMod 2) := Finset.univ.filter (· ∈ W)
  refine ⟨K, mem_affineFlatsOfDim.mpr ⟨W, ⟨0, AffineSubspace.self_mem_mk' 0 U⟩, ?_, ?_⟩⟩
  · dsimp only [W]
    rw [AffineSubspace.direction_mk']
    exact hdim
  · ext x
    simp [K]

/-! ### 4. Binary Matrix Invertibility and Dimension-Free Affine Hashing -/

/-- Every fiber of a surjective `AddMonoidHom` between finite additive groups has the same size,
so preimages of any `Finset` preserve cardinality proportions. -/
private theorem card_filter_mem_of_surjective_addMonoidHom {G H : Type*}
    [AddGroup G] [Fintype G] [AddGroup H] [Fintype H] [DecidableEq H]
    (φ : G →+ H) (hsurj : Function.Surjective φ) (S : Finset H) :
    (Finset.univ.filter fun g : G => φ g ∈ S).card * Fintype.card H =
      S.card * Fintype.card G := by
  classical
  set K0 := (Finset.univ.filter fun k : G => φ k = 0).card
  have hfiber (y : H) : (Finset.univ.filter fun g : G => φ g = y).card = K0 := by
    obtain ⟨g₀, rfl⟩ := hsurj y
    refine Finset.card_bij (fun g _ => -g₀ + g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      rw [map_add, map_neg, hg, neg_add_cancel]
    · intro g₁ _ g₂ _ h
      exact add_left_cancel h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨g₀ + k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hk]⟩,
        neg_add_cancel_left g₀ k⟩
  have htot : Fintype.card G = Fintype.card H * K0 := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := φ) (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset H))
      (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, hfiber, Finset.sum_const, smul_eq_mul] at hpart
    exact hpart
  have hsub : (Finset.univ.filter fun g : G => φ g ∈ S).card = S.card * K0 := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := φ) (s := Finset.univ.filter fun g : G => φ g ∈ S) (t := S)
      (fun _ hg => (Finset.mem_filter.mp hg).2)
    have hcongr : ∀ y ∈ S,
        ((Finset.univ.filter fun g : G => φ g ∈ S).filter fun g => φ g = y).card = K0 := by
      intro y hy
      rw [Finset.filter_filter]
      have heq : (Finset.univ.filter fun g : G => φ g ∈ S ∧ φ g = y) =
          Finset.univ.filter fun g : G => φ g = y := by
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl
        exact hy
      rw [heq, hfiber y]
    rw [hpart, Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  rw [htot, hsub]
  ring

/-- For every `m : ℕ`, `∏ j ∈ range m, (1 - 2 ^ (-(j + 1))) ≥ 1 / 4`. -/
theorem quarter_le_prod_one_sub_two_zpow (m : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ j ∈ Finset.range m, (1 - (2 : ℝ) ^ (-((j : ℤ) + 1))) := by
  rcases m with _ | m
  · norm_num
  · rw [Finset.prod_range_succ']
    have hfirst : 1 - (2 : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1)) = 1 / 2 := by norm_num
    rw [hfirst]
    suffices htail : (1 / 2 : ℝ) ≤
        ∏ k ∈ Finset.range m, (1 - (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 1))) by
      linarith
    have hweier : ∀ n : ℕ,
        1 - ∑ k ∈ Finset.range n, (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 1)) ≤
          ∏ k ∈ Finset.range n, (1 - (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 1))) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ]
        set a := (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) + 1))
        set S := ∑ k ∈ Finset.range n, (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 1))
        set P := ∏ k ∈ Finset.range n, (1 - (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 1)))
        have ha0 : 0 ≤ a := zpow_nonneg (by norm_num) _
        have ha1 : a ≤ 1 := by
          dsimp only [a]
          exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => zpow_nonneg (by norm_num) _
        calc 1 - (S + a) = (1 - S) * (1 - a) - S * a := by ring
          _ ≤ (1 - S) * (1 - a) := by nlinarith
          _ ≤ P * (1 - a) := mul_le_mul_of_nonneg_right ih (by linarith)
    have hgeom : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (2 : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) + 1)) =
          1 / 2 - (1 / 2 : ℝ) ^ (n + 1) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hpow : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℤ) + 1)) = (1 / 2 : ℝ) ^ (n + 2) := by
          have hexp : -(((n + 1 : ℕ) : ℤ) + 1) = -((n + 2 : ℕ) : ℤ) := by omega
          rw [hexp, zpow_neg, zpow_natCast, one_div, inv_pow]
        rw [hpow]
        ring
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    linarith [hweier m, hgeom m]

section ClassicalMatrixHashing

/-- At least `1 / 4` of all `m × m` matrices over `ZMod 2` are invertible:
`2 ^ (m * m) ≤ 4 * #{A : Matrix (Fin m) (Fin m) (ZMod 2) | IsUnit A}`. -/
theorem two_pow_le_four_mul_card_isUnit_matrix (m : ℕ) :
    2 ^ (m * m) ≤
      4 * ((Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod 2))).filter IsUnit).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Uset := @Finset.filter (Matrix (Fin m) (Fin m) (ZMod 2)) IsUnit
    (Classical.decPred IsUnit) Finset.univ
  let eGL : GL (Fin m) (ZMod 2) ≃ Uset :=
    { toFun := fun g => ⟨g.val, @Finset.mem_filter _ _ (Classical.decPred IsUnit) _ _ |>.mpr
        ⟨Finset.mem_univ _, g.isUnit⟩⟩
      invFun := fun A => (@Finset.mem_filter _ _
          (Classical.decPred IsUnit) _ _ |>.mp A.property).2.unit
      left_inv := fun g => Units.ext rfl
      right_inv := fun A => Subtype.ext rfl }
  have hGL : Uset.card = ∏ i : Fin m, (2 ^ m - 2 ^ (i : ℕ)) := by
    have h1 := Matrix.card_GL_field (n := m) (𝔽 := ZMod 2)
    rw [ZMod.card 2, Nat.card_congr eGL, Nat.card_eq_fintype_card, Fintype.card_coe] at h1
    exact h1
  have hreal : ((2 : ℝ) ^ (m * m)) * (1 / 4) ≤ (Uset.card : ℝ) := by
    rw [hGL, Nat.cast_prod,
      Fin.prod_univ_eq_prod_range (fun k => ((2 ^ m - 2 ^ k : ℕ) : ℝ)) m]
    have hrefl := Finset.prod_range_reflect
      (fun j => (2 : ℝ) ^ m * (1 - (2 : ℝ) ^ (-((j : ℤ) + 1)))) m
    have hterm : ∀ k ∈ Finset.range m,
        ((2 ^ m - 2 ^ k : ℕ) : ℝ) =
          (2 : ℝ) ^ m * (1 - (2 : ℝ) ^ (-(((m - 1 - k : ℕ) : ℤ) + 1))) := by
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hle : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hkm.le
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_sub, mul_one]
      congr 1
      have hexp : -(((m - 1 - k : ℕ) : ℤ) + 1) = (k : ℤ) - (m : ℤ) := by omega
      rw [hexp, ← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hsum : (m : ℤ) + ((k : ℤ) - (m : ℤ)) = (k : ℤ) := by ring
      rw [hsum, zpow_natCast]
    rw [Finset.prod_congr rfl hterm, hrefl, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_range, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (quarter_le_prod_one_sub_two_zpow m) (by positivity)
  have h4 : ((2 : ℝ) ^ (m * m)) ≤ 4 * (Uset.card : ℝ) := by linarith
  have hU_eq : Uset = (Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod 2))).filter IsUnit := by
    ext A; simp [Uset]
  rw [← hU_eq]
  exact_mod_cast h4

/-- For any nonempty affine subspace `W` of `Fin n → ZMod 2` of dimension
`m = Module.finrank (ZMod 2) W.direction`, at least `1 / 4` of all `m × n` matrices `A` over
`ZMod 2` satisfy `#{x ∈ W | A.mulVec x = 0} = 1`. -/
theorem two_pow_le_four_mul_card_affine_inter_ker_eq_one {n m : ℕ}
    (W : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hW : (W : Set (Fin n → ZMod 2)).Nonempty)
    (hm : Module.finrank (ZMod 2) W.direction = m) :
    2 ^ (m * n) ≤
      4 * ((Finset.univ : Finset (Matrix (Fin m) (Fin n) (ZMod 2))).filter fun A =>
        ((affineFinset W).filter fun x => A.mulVec x = 0).card = 1).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Uset := (Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod 2))).filter IsUnit
  have hbound : 2 ^ (m * m) ≤ 4 * Uset.card := two_pow_le_four_mul_card_isUnit_matrix m
  classical
  obtain ⟨v₀, hv₀⟩ := hW
  set U := W.direction
  let bU : Module.Basis (Fin m) (ZMod 2) U := Module.finBasisOfFinrankEq (ZMod 2) U hm
  let res : Matrix (Fin m) (Fin n) (ZMod 2) →+ Matrix (Fin m) (Fin m) (ZMod 2) :=
    { toFun := fun A r c => A.mulVec (bU c : Fin n → ZMod 2) r
      map_zero' := by ext r c; simp [Matrix.zero_mulVec]
      map_add' := fun A B => by funext r c; rw [Matrix.add_mulVec]; rfl }
  have hsurj : Function.Surjective res := by
    intro B
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    let fU : U →ₗ[ZMod 2] (Fin m → ZMod 2) := bU.constr (ZMod 2) fun c r => B r c
    let hlin : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2) :=
      (LinearMap.coprod fU 0).comp (Submodule.prodEquivOfIsCompl U U' hU').symm.toLinearMap
    let A : Matrix (Fin m) (Fin n) (ZMod 2) := fun r j => hlin (Pi.single j 1) r
    have hmul : ∀ v : Fin n → ZMod 2, A.mulVec v = hlin v := by
      intro v
      have hv_eq : ∑ j : Fin n, v j • (Pi.single j 1 : Fin n → ZMod 2) = v := by
        ext k
        simp [Pi.single_apply]
      conv_rhs => rw [← hv_eq, map_sum]
      ext r
      simp [A, Matrix.mulVec, dotProduct, map_smul, Finset.sum_apply, mul_comm]
    refine ⟨A, funext fun r => funext fun c => ?_⟩
    have hbc : hlin (bU c : Fin n → ZMod 2) = fU (bU c) := by
      simp [hlin]
    change A.mulVec (bU c : Fin n → ZMod 2) r = B r c
    rw [hmul, hbc]
    simp only [fU, Module.Basis.constr_apply_fintype, Module.Basis.equivFun_self,
      Finset.sum_apply]
    refine (Finset.sum_eq_single c (fun c' _ hc' => ?_)
      (fun hc => absurd (Finset.mem_univ c) hc)).trans ?_
    · simp [hc'.symm]
    · simp
  have hiso_of_unit : ∀ A : Matrix (Fin m) (Fin n) (ZMod 2), IsUnit (res A) →
      ((affineFinset W).filter fun x => A.mulVec x = 0).card = 1 := by
    intro A hUnit
    let uB : GL (Fin m) (ZMod 2) := hUnit.unit
    have huB_val : (uB : Matrix (Fin m) (Fin m) (ZMod 2)) = res A := rfl
    have hres_mul : ∀ y : Fin m → ZMod 2,
        (res A).mulVec y = A.mulVec (∑ c : Fin m, y c • (bU c : Fin n → ZMod 2)) := by
      intro y
      ext r
      simp only [res, AddMonoidHom.coe_mk, Matrix.mulVec, dotProduct,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ c : Fin m, (∑ j : Fin n, A r j * (bU c : Fin n → ZMod 2) j) * y c
          = ∑ c : Fin m, ∑ j : Fin n, A r j * (y c * (bU c : Fin n → ZMod 2) j) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin n, A r j * ∑ c : Fin m, y c * (bU c : Fin n → ZMod 2) j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    let y₀ : Fin m → ZMod 2 :=
      ((uB⁻¹ : GL (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2)).mulVec (-A.mulVec v₀)
    let u₀ : U := ∑ c : Fin m, y₀ c • bU c
    let x₀ : Fin n → ZMod 2 := (u₀ : Fin n → ZMod 2) + v₀
    have hx₀_mem : x₀ ∈ W := by
      simpa [x₀, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction u₀.property hv₀
    have hu₀_val : (u₀ : Fin n → ZMod 2) = ∑ c : Fin m, y₀ c • (bU c : Fin n → ZMod 2) := by
      simp [u₀]
    have hx₀_ker : A.mulVec x₀ = 0 := by
      rw [show x₀ = (∑ c : Fin m, y₀ c • (bU c : Fin n → ZMod 2)) + v₀ by simp [x₀, hu₀_val],
        Matrix.mulVec_add, ← hres_mul, ← huB_val, Matrix.mulVec_mulVec]
      have hmul_inv : (uB : Matrix (Fin m) (Fin m) (ZMod 2)) *
          ((uB⁻¹ : GL (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2)) = 1 :=
        Units.mul_inv uB
      rw [hmul_inv, Matrix.one_mulVec, neg_add_cancel]
    refine Finset.card_eq_one.mpr ⟨x₀, ?_⟩
    ext x
    simp only [Finset.mem_filter, mem_affineFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hxW, hxA⟩ => ?_, fun h => h ▸ ⟨hx₀_mem, hx₀_ker⟩⟩
    have hxv : x - v₀ ∈ U := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxW hv₀
    let y : Fin m → ZMod 2 := bU.repr ⟨x - v₀, hxv⟩
    have hx_decomp : (∑ c : Fin m, y c • (bU c : Fin n → ZMod 2)) = x - v₀ := by
      calc (∑ c : Fin m, y c • (bU c : Fin n → ZMod 2))
          = ∑ c : Fin m, U.subtype (y c • bU c) := rfl
        _ = U.subtype (∑ c : Fin m, y c • bU c) := (map_sum U.subtype _ _).symm
        _ = x - v₀ := congrArg Subtype.val (bU.sum_repr ⟨x - v₀, hxv⟩)
    have hy_eq : (res A).mulVec y = -A.mulVec v₀ := by
      rw [hres_mul, hx_decomp, Matrix.mulVec_sub, hxA, zero_sub]
    have hy_y₀ : y = y₀ := by
      calc y = (1 : Matrix (Fin m) (Fin m) (ZMod 2)).mulVec y := (Matrix.one_mulVec y).symm
        _ = ((((uB⁻¹ : GL (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2)) *
              (uB : Matrix (Fin m) (Fin m) (ZMod 2)))).mulVec y := by
              rw [Units.inv_mul]
        _ = ((uB⁻¹ : GL (Fin m) (ZMod 2)) : Matrix (Fin m) (Fin m) (ZMod 2)).mulVec
              ((res A).mulVec y) := by
              rw [Matrix.mulVec_mulVec, huB_val]
        _ = y₀ := by rw [hy_eq]
    have hx_sub : x - v₀ = x₀ - v₀ := by
      rw [← hx_decomp, hy_y₀]
      simp [x₀, hu₀_val]
    exact sub_left_inj.mp hx_sub
  have hsub_card : (Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) =>
      res A ∈ Uset).card ≤
      (Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) =>
        ((affineFinset W).filter fun x => A.mulVec x = 0).card = 1).card := by
    refine Finset.card_le_card fun A hA => ?_
    simp only [Uset, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
    exact hiso_of_unit A hA
  have hfib := card_filter_mem_of_surjective_addMonoidHom res hsurj Uset
  have hcardM : ∀ a b : ℕ, Fintype.card (Matrix (Fin a) (Fin b) (ZMod 2)) = 2 ^ (a * b) := by
    intro a b
    change Fintype.card (Fin a → Fin b → ZMod 2) = 2 ^ (a * b)
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm]
  rw [hcardM m m, hcardM m n] at hfib
  have hmul_le : 2 ^ (m * n) * 2 ^ (m * m) ≤
      4 * (Finset.univ.filter fun A : Matrix (Fin m) (Fin n) (ZMod 2) =>
        res A ∈ Uset).card * 2 ^ (m * m) := by
    calc 2 ^ (m * n) * 2 ^ (m * m)
        = 2 ^ (m * m) * 2 ^ (m * n) := mul_comm _ _
      _ ≤ (4 * Uset.card) * 2 ^ (m * n) := Nat.mul_le_mul_right _ hbound
      _ = 4 * (Uset.card * 2 ^ (m * n)) := by ring
      _ = 4 * ((Finset.univ.filter fun A => res A ∈ Uset).card * 2 ^ (m * m)) := by rw [← hfib]
      _ = 4 * (Finset.univ.filter fun A => res A ∈ Uset).card * 2 ^ (m * m) := by ring
  have hcancel := Nat.le_of_mul_le_mul_right hmul_le (by positivity : 0 < 2 ^ (m * m))
  refine hcancel.trans (Nat.mul_le_mul_left 4 (hsub_card.trans_eq ?_))
  congr 1

/-- Real-probability form of `two_pow_le_four_mul_card_affine_inter_ker_eq_one`. -/
theorem quarter_le_prob_affine_inter_ker_eq_one {n m : ℕ}
    (W : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hW : (W : Set (Fin n → ZMod 2)).Nonempty)
    (hm : Module.finrank (ZMod 2) W.direction = m) :
    (1 / 4 : ℝ) ≤
      (((Finset.univ : Finset (Matrix (Fin m) (Fin n) (ZMod 2))).filter fun A =>
        ((affineFinset W).filter fun x => A.mulVec x = 0).card = 1).card : ℝ) /
        (2 : ℝ) ^ (m * n) := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have h : ((2 : ℝ) ^ (m * n)) ≤
      4 * (((Finset.univ : Finset (Matrix (Fin m) (Fin n) (ZMod 2))).filter fun A =>
        ((affineFinset W).filter fun x => A.mulVec x = 0).card = 1).card : ℝ) := by
    exact_mod_cast two_pow_le_four_mul_card_affine_inter_ker_eq_one W hW hm
  linarith

/-- **Dimension-free affine hashing lower bound**: choosing `i ∈ {0, …, d}` uniformly and then a
uniform `i × n` matrix `A` over `ZMod 2` isolates a unique point of any nonempty affine subspace
`W ⊆ (Fin n → ZMod 2)` of dimension at most `d` with probability at least `1 / (4 * (d + 1))`. -/
theorem inv_four_mul_succ_le_avg_prob_zeroHash {n d : ℕ}
    (W : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hW : (W : Set (Fin n → ZMod 2)).Nonempty)
    (hd : Module.finrank (ZMod 2) W.direction ≤ d) :
    (1 : ℝ) / (4 * ((d : ℝ) + 1)) ≤
      (1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1),
        (((Finset.univ : Finset (Matrix (Fin i.val) (Fin n) (ZMod 2))).filter fun A =>
          ((affineFinset W).filter fun x => A.mulVec x = 0).card = 1).card : ℝ) /
          (2 : ℝ) ^ (i.val * n) := by
  obtain ⟨m, hm, hmd⟩ : ∃ m : ℕ, Module.finrank (ZMod 2) W.direction = m ∧ m ≤ d := ⟨_, rfl, hd⟩
  obtain ⟨probAt, hprobAt⟩ : ∃ f : ℕ → ℝ, ∀ k : ℕ,
      f k = (((Finset.univ : Finset (Matrix (Fin k) (Fin n) (ZMod 2))).filter fun A =>
        ((affineFinset W).filter fun x => A.mulVec x = 0).card = 1).card : ℝ) /
        (2 : ℝ) ^ (k * n) := ⟨_, fun _ => rfl⟩
  rw [Finset.sum_congr rfl fun i _ => (hprobAt i.val).symm]
  have hsingle : (1 / 4 : ℝ) ≤ ∑ i : Fin (d + 1), probAt i.val := by
    have hq4 : (1 / 4 : ℝ) ≤ probAt m :=
      (quarter_le_prob_affine_inter_ker_eq_one W hW hm).trans_eq (hprobAt m).symm
    refine hq4.trans ?_
    exact Finset.single_le_sum (f := fun i : Fin (d + 1) => probAt i.val)
      (fun i _ => by
        rw [hprobAt]
        exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
      (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hmd⟩)
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := Nat.cast_add_one_pos d
  have hd_ne : (d : ℝ) + 1 ≠ 0 := ne_of_gt hd_pos
  have hdiv : (1 : ℝ) / (4 * ((d : ℝ) + 1)) = (1 / ((d : ℝ) + 1)) * (1 / 4) := by
    field_simp [hd_ne]
  rw [hdiv]
  exact mul_le_mul_of_nonneg_left hsingle (one_div_nonneg.mpr hd_pos.le)

end ClassicalMatrixHashing

/-! ### 5. Multiscale Affine-Flag Singleton Intersection Bound -/

/-- The underlying linear map `L.linear` of an injective affine map `L` on `Fin d₁ → ZMod 2` is
injective. -/
private theorem linear_injective_of_affine_injective {d₁ d₂ : ℕ}
    (L : (Fin d₁ → ZMod 2) →ᵃ[ZMod 2] (Fin d₂ → ZMod 2)) (hL : Function.Injective L) :
    Function.Injective L.linear := by
  intro u v huv
  have h0 : L (u +ᵥ (0 : Fin d₁ → ZMod 2)) = L (v +ᵥ (0 : Fin d₁ → ZMod 2)) := by
    rw [AffineMap.map_vadd, AffineMap.map_vadd, huv]
  simpa using hL h0

/-- Image of an affine `s`-flat under an injective affine map is an affine `s`-flat. -/
private theorem isAffineFlatOfDim_finsetMap {d₁ d₂ s : ℕ}
    (L : (Fin d₁ → ZMod 2) →ᵃ[ZMod 2] (Fin d₂ → ZMod 2)) (hL : Function.Injective L)
    {K : Finset (Fin d₁ → ZMod 2)} (hK : IsAffineFlatOfDim d₁ s K) :
    IsAffineFlatOfDim d₂ s (K.map ⟨L, hL⟩) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨W, hWne, hdim, hset⟩ := hK
  refine ⟨W.map L, hWne.image L, ?_, ?_⟩
  · have hcomp_inj : Function.Injective (L.linear.comp W.direction.subtype) :=
      (linear_injective_of_affine_injective L hL).comp Subtype.val_injective
    have hrange : (W.map L).direction = LinearMap.range (L.linear.comp W.direction.subtype) := by
      rw [AffineSubspace.map_direction]
      ext v
      simp
    rw [hrange, LinearMap.finrank_range_of_inj hcomp_inj, hdim]
  · ext x
    simp [AffineSubspace.coe_map, ← hset]

/-- For every point `p : Fin d → ZMod 2` and `s ≤ d`, the fraction of affine `s`-flats containing
`p` equals `2 ^ s / 2 ^ d`. -/
theorem prob_mem_affineFlatsOfDim_eq {d s : ℕ} (hs : s ≤ d) (p : Fin d → ZMod 2) :
    (((affineFlatsOfDim d s).filter fun K => p ∈ K).card : ℝ) /
      ((affineFlatsOfDim d s).card : ℝ) = (2 : ℝ) ^ s / (2 : ℝ) ^ d := by
  classical
  let cnt (q : Fin d → ZMod 2) : ℕ := ((affineFlatsOfDim d s).filter fun K => q ∈ K).card
  have hcnt_eq : ∀ q : Fin d → ZMod 2, cnt q = cnt 0 := by
    intro q
    let tr : (Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun x => x + q
        linear := LinearMap.id
        map_vadd' := fun p v => by simp [vadd_eq_add]; abel }
    have htr_inj : Function.Injective tr := fun x y h => add_right_cancel (h : x + q = y + q)
    let trInv : (Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun x => x - q
        linear := LinearMap.id
        map_vadd' := fun p v => by simp [vadd_eq_add, add_sub_assoc] }
    have htrInv_inj : Function.Injective trInv :=
      fun x y h => sub_left_inj.mp (h : x - q = y - q)
    symm
    refine Finset.card_bij (fun K _ => K.map ⟨tr, htr_inj⟩) ?_ ?_ ?_
    · intro K hK
      simp only [Finset.mem_filter, mem_affineFlatsOfDim] at hK ⊢
      refine ⟨isAffineFlatOfDim_finsetMap tr htr_inj hK.1, ?_⟩
      exact Finset.mem_map.mpr ⟨0, hK.2, by simp [tr]⟩
    · intro K₁ _ K₂ _ h
      ext x
      have := Finset.ext_iff.mp h (tr x)
      simpa [htr_inj.eq_iff] using this
    · intro K hK
      simp only [Finset.mem_filter, mem_affineFlatsOfDim] at hK
      refine ⟨K.map ⟨trInv, htrInv_inj⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_affineFlatsOfDim]
        refine ⟨isAffineFlatOfDim_finsetMap trInv htrInv_inj hK.1, ?_⟩
        exact Finset.mem_map.mpr ⟨q, hK.2, by simp [trInv]⟩
      · ext x
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          simpa [tr, trInv] using hz
        · intro hx
          exact ⟨trInv x, ⟨x, hx, rfl⟩, by simp [tr, trInv]⟩
  have hdouble : 2 ^ d * cnt p = (affineFlatsOfDim d s).card * 2 ^ s := by
    have h1 : ∑ q : Fin d → ZMod 2, cnt q = ∑ K ∈ affineFlatsOfDim d s, K.card := by
      simp only [cnt, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : ∑ q : Fin d → ZMod 2, cnt q = 2 ^ d * cnt p := by
      have hcongr : ∀ q ∈ (Finset.univ : Finset (Fin d → ZMod 2)), cnt q = cnt p :=
        fun q _ => (hcnt_eq q).trans (hcnt_eq p).symm
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        ZMod.card 2, Fintype.card_fin, smul_eq_mul]
    have h3 : ∑ K ∈ affineFlatsOfDim d s, K.card = (affineFlatsOfDim d s).card * 2 ^ s := by
      have hcongr : ∀ K ∈ affineFlatsOfDim d s, K.card = 2 ^ s :=
        fun K hK => (mem_affineFlatsOfDim.mp hK).card_eq
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    omega
  have hne : (affineFlatsOfDim d s).card ≠ 0 :=
    Finset.card_ne_zero.mpr (affineFlatsOfDim_nonempty hs)
  have hreal : (2 : ℝ) ^ d * (cnt p : ℝ) = ((affineFlatsOfDim d s).card : ℝ) * (2 : ℝ) ^ s := by
    exact_mod_cast hdouble
  have hcard_pos : ((affineFlatsOfDim d s).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne
  have h2d_pos : ((2 : ℝ) ^ d) ≠ 0 := by positivity
  field_simp [hcard_pos, h2d_pos]
  linarith

/-- Hyperplane point-set `{x : Fin (d + 1) → ZMod 2 | α ⬝ᵥ x = β}`. -/
private def hypFlat {d : ℕ} (α : Fin (d + 1) → ZMod 2) (β : ZMod 2) :
    Finset (Fin (d + 1) → ZMod 2) :=
  Finset.univ.filter fun x => α ⬝ᵥ x = β

/-- Affine parameterization `(Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin (d + 1) → ZMod 2)` of the hyperplane
`α ⬝ᵥ x = β` given a coordinate `k₀` with `α k₀ = 1`. -/
private def punchLift {d : ℕ} (α : Fin (d + 1) → ZMod 2) (k₀ : Fin (d + 1)) (β : ZMod 2) :
    (Fin d → ZMod 2) →ᵃ[ZMod 2] (Fin (d + 1) → ZMod 2) :=
  let lin : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin (d + 1) → ZMod 2) :=
    { toFun := fun y => k₀.insertNth (-∑ j : Fin d, α (k₀.succAbove j) * y j) y
      map_add' := fun y₁ y₂ => funext fun i => by
        refine Fin.succAboveCases k₀ ?_ (fun j => ?_) i
        · rw [Pi.add_apply, k₀.insertNth_apply_same, k₀.insertNth_apply_same,
            k₀.insertNth_apply_same]
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        · rw [Pi.add_apply, k₀.insertNth_apply_succAbove, k₀.insertNth_apply_succAbove,
            k₀.insertNth_apply_succAbove, Pi.add_apply]
      map_smul' := fun c y => funext fun i => by
        refine Fin.succAboveCases k₀ ?_ (fun j => ?_) i
        · rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, k₀.insertNth_apply_same,
            k₀.insertNth_apply_same]
          have hsum : ∑ j : Fin d, α (k₀.succAbove j) * ((c • y) j) =
              c * ∑ j : Fin d, α (k₀.succAbove j) * y j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [hsum]
          ring
        · rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, k₀.insertNth_apply_succAbove,
            k₀.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul] }
  { toFun := fun y => lin y + (Pi.single k₀ β : Fin (d + 1) → ZMod 2)
    linear := lin
    map_vadd' := fun p v => by simp [vadd_eq_add, map_add, add_assoc] }

private theorem punchLift_succAbove {d : ℕ} (α : Fin (d + 1) → ZMod 2) (k₀ : Fin (d + 1))
    (β : ZMod 2) (y : Fin d → ZMod 2) (j : Fin d) :
    punchLift α k₀ β y (k₀.succAbove j) = y j := by
  change ((k₀.insertNth (-∑ u : Fin d, α (k₀.succAbove u) * y u) y : Fin (d + 1) → ZMod 2) +
    (Pi.single k₀ β : Fin (d + 1) → ZMod 2)) (k₀.succAbove j) = y j
  rw [Pi.add_apply, k₀.insertNth_apply_succAbove, Pi.single_eq_of_ne (Fin.succAbove_ne k₀ j),
    add_zero]

private theorem punchLift_injective {d : ℕ} (α : Fin (d + 1) → ZMod 2) (k₀ : Fin (d + 1))
    (β : ZMod 2) : Function.Injective (punchLift α k₀ β) := by
  intro y₁ y₂ h
  funext j
  have := congrFun h (k₀.succAbove j)
  rwa [punchLift_succAbove, punchLift_succAbove] at this

private theorem punchLift_mem_hypFlat {d : ℕ} {α : Fin (d + 1) → ZMod 2} {k₀ : Fin (d + 1)}
    (hk₀ : α k₀ = 1) (β : ZMod 2) (y : Fin d → ZMod 2) :
    punchLift α k₀ β y ∈ hypFlat α β := by
  rw [hypFlat, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [dotProduct, Fin.sum_univ_succAbove _ k₀]
  have hk_val : punchLift α k₀ β y k₀ = β - ∑ j : Fin d, α (k₀.succAbove j) * y j := by
    change ((k₀.insertNth (-∑ u : Fin d, α (k₀.succAbove u) * y u) y : Fin (d + 1) → ZMod 2) +
      (Pi.single k₀ β : Fin (d + 1) → ZMod 2)) k₀ = _
    rw [Pi.add_apply, k₀.insertNth_apply_same, Pi.single_eq_same]
    ring
  have hj_val : ∑ j : Fin d, α (k₀.succAbove j) * punchLift α k₀ β y (k₀.succAbove j) =
      ∑ j : Fin d, α (k₀.succAbove j) * y j :=
    Finset.sum_congr rfl fun j _ => by rw [punchLift_succAbove]
  rw [hk_val, hj_val, hk₀, one_mul, sub_add_cancel]

private theorem punchLift_surjOn_hypFlat {d : ℕ} {α : Fin (d + 1) → ZMod 2} {k₀ : Fin (d + 1)}
    (hk₀ : α k₀ = 1) (β : ZMod 2) {x : Fin (d + 1) → ZMod 2} (hx : x ∈ hypFlat α β) :
    punchLift α k₀ β (fun j => x (k₀.succAbove j)) = x := by
  have hdot : α ⬝ᵥ x = β := (Finset.mem_filter.mp hx).2
  rw [dotProduct, Fin.sum_univ_succAbove _ k₀, hk₀, one_mul] at hdot
  have hxk : x k₀ = β - ∑ j : Fin d, α (k₀.succAbove j) * x (k₀.succAbove j) :=
    eq_sub_of_add_eq hdot
  funext i
  refine Fin.succAboveCases k₀ ?_ (fun j => punchLift_succAbove α k₀ β _ j) i
  change ((k₀.insertNth (-∑ u : Fin d, α (k₀.succAbove u) * x (k₀.succAbove u))
    (fun j => x (k₀.succAbove j)) : Fin (d + 1) → ZMod 2) +
    (Pi.single k₀ β : Fin (d + 1) → ZMod 2)) k₀ = x k₀
  rw [Pi.add_apply, k₀.insertNth_apply_same, Pi.single_eq_same, hxk]
  ring

/-- Every nonzero functional `α` and offset `β` defines an affine `d`-flat of
`Fin (d + 1) → ZMod 2`, and `(α, β) ↦ hypFlat α β` is a bijection onto
`affineFlatsOfDim (d + 1) d`. -/
private theorem hypFlat_bij_affineFlatsOfDim (d : ℕ) :
    let Phyp := ((Finset.univ : Finset (Fin (d + 1) → ZMod 2)).filter (· ≠ 0)) ×ˢ
      (Finset.univ : Finset (ZMod 2))
    Finset.image (fun p : (Fin (d + 1) → ZMod 2) × ZMod 2 => hypFlat p.1 p.2) Phyp =
      affineFlatsOfDim (d + 1) d ∧
    Set.InjOn (fun p : (Fin (d + 1) → ZMod 2) × ZMod 2 => hypFlat p.1 p.2) Phyp := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  intro Phyp
  have hex_k₀ : ∀ {α : Fin (d + 1) → ZMod 2}, α ≠ 0 → ∃ k₀, α k₀ = 1 := by
    intro α hα
    by_contra! hall
    apply hα
    funext i
    exact (zmod2_eq_zero_or_one (α i)).resolve_right (hall i)
  have hmem_flat : ∀ p ∈ Phyp, hypFlat p.1 p.2 ∈ affineFlatsOfDim (d + 1) d := by
    rintro ⟨α, β⟩ hp
    have hα : α ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    obtain ⟨k₀, hk₀⟩ := hex_k₀ hα
    let L := punchLift α k₀ β
    have hLinj := punchLift_injective α k₀ β
    have huniv : IsAffineFlatOfDim d d Finset.univ := by
      refine ⟨⊤, ⟨0, trivial⟩, ?_, by simp⟩
      rw [AffineSubspace.direction_top, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have hmap := isAffineFlatOfDim_finsetMap L hLinj huniv
    have heq : (Finset.univ : Finset (Fin d → ZMod 2)).map ⟨L, hLinj⟩ = hypFlat α β := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
      exact ⟨fun ⟨y, hy⟩ => hy ▸ punchLift_mem_hypFlat hk₀ β y,
        fun hx => ⟨fun j => x (k₀.succAbove j), punchLift_surjOn_hypFlat hk₀ β hx⟩⟩
    rw [heq] at hmap
    exact mem_affineFlatsOfDim.mpr hmap
  have hinj : Set.InjOn (fun p : (Fin (d + 1) → ZMod 2) × ZMod 2 => hypFlat p.1 p.2) Phyp := by
    rintro ⟨α₁, β₁⟩ hp₁ ⟨α₂, β₂⟩ _ heq
    dsimp only at heq
    have hα₁ : α₁ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    obtain ⟨k₀, hk₀⟩ := hex_k₀ hα₁
    let x₀ := punchLift α₁ k₀ β₁ 0
    have hx₁ : x₀ ∈ hypFlat α₁ β₁ := punchLift_mem_hypFlat hk₀ β₁ 0
    have hx₂ : x₀ ∈ hypFlat α₂ β₂ := heq ▸ hx₁
    have hb₁ : α₁ ⬝ᵥ x₀ = β₁ := (Finset.mem_filter.mp hx₁).2
    have hb₂ : α₂ ⬝ᵥ x₀ = β₂ := (Finset.mem_filter.mp hx₂).2
    have hα_eq : α₁ = α₂ := by
      funext i
      have hiff : α₁ i = 0 ↔ α₂ i = 0 := by
        have hmem := Finset.ext_iff.mp heq (x₀ + (Pi.single i 1 : Fin (d + 1) → ZMod 2))
        simp only [hypFlat, Finset.mem_filter, Finset.mem_univ, true_and, dotProduct_add,
          hb₁, hb₂, dotProduct_single, mul_one, add_eq_left] at hmem
        exact hmem
      rcases zmod2_eq_zero_or_one (α₁ i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (α₂ i) with h2 | h2
      · exact h1.trans h2.symm
      · exact absurd (hiff.mp h1) (by rw [h2]; exact zmod2_one_ne_zero)
      · exact absurd (hiff.mpr h2) (by rw [h1]; exact zmod2_one_ne_zero)
      · exact h1.trans h2.symm
    subst hα_eq
    exact Prod.ext rfl (hb₁.symm.trans hb₂)
  refine ⟨Finset.Subset.antisymm ?_ ?_, hinj⟩
  · intro H hH
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
    exact hmem_flat p hp
  · intro H hH
    obtain ⟨W, hWne, hdim, hset⟩ := mem_affineFlatsOfDim.mp hH
    obtain ⟨lam, beta, hli, hpres⟩ := exists_linearIndependent_presentation W hWne
    let idx0 : Fin (d + 1 - Module.finrank (ZMod 2) W.direction) := ⟨0, by omega⟩
    let l₀ := lam idx0
    let β₀ := beta idx0
    have hl₀_ne : l₀ ≠ 0 := hli.ne_zero idx0
    let α : Fin (d + 1) → ZMod 2 := fun i => l₀ (Pi.single i 1 : Fin (d + 1) → ZMod 2)
    have hdot : ∀ x : Fin (d + 1) → ZMod 2, α ⬝ᵥ x = l₀ x := by
      intro x
      have hx_eq : ∑ i : Fin (d + 1), x i • (Pi.single i 1 : Fin (d + 1) → ZMod 2) = x := by
        ext k
        simp [Pi.single_apply]
      conv_rhs => rw [← hx_eq, map_sum]
      simp [α, dotProduct, map_smul, mul_comm]
    have hα_ne : α ≠ 0 := by
      intro h0
      apply hl₀_ne
      ext x
      simp [← hdot, h0]
    refine Finset.mem_image.mpr ⟨(α, β₀), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα_ne⟩,
        Finset.mem_univ _⟩
    · ext x
      have hxW : x ∈ H ↔ x ∈ W := by
        simpa using Set.ext_iff.mp hset x
      simp only [hypFlat, Finset.mem_filter, Finset.mem_univ, true_and, hdot, hxW, hpres]
      constructor
      · intro h0 a
        have ha : a = idx0 := Fin.ext (by omega)
        exact ha ▸ h0
      · intro h0
        exact h0 idx0

private theorem sum_range_two_pow (n : ℕ) :
    (∑ s ∈ Finset.range n, (2 : ℝ) ^ s) = (2 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_range_succ, ihm, pow_succ]
    ring

private def hypPairs (d : ℕ) : Finset ((Fin (d + 1) → ZMod 2) × ZMod 2) :=
  ((Finset.univ : Finset (Fin (d + 1) → ZMod 2)).filter (· ≠ 0)) ×ˢ
    (Finset.univ : Finset (ZMod 2))

private theorem card_hypPairs_pos (d : ℕ) : (0 : ℝ) < (hypPairs d).card := by
  have hcard : (hypPairs d).card = 2 * (2 ^ (d + 1) - 1) := by
    rw [hypPairs, Finset.card_product, Finset.card_univ, ZMod.card 2, mul_comm]
    congr 1
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (d + 1) → ZMod 2))) (· ≠ 0)
    simp only [not_ne_iff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
      Finset.card_singleton, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin] at h
    omega
  rw [hcard]
  have : 2 ≤ 2 ^ (d + 1) := Nat.le_self_pow (by omega) 2
  exact Nat.cast_pos.mpr (by omega)

private theorem exists_coord_eq_one {d : ℕ} {α : Fin (d + 1) → ZMod 2} (hα : α ≠ 0) :
    ∃ k₀ : Fin (d + 1), α k₀ = 1 := by
  by_contra! hall
  apply hα
  funext i
  exact (zmod2_eq_zero_or_one (α i)).resolve_right (hall i)

private noncomputable def hypCoord {d : ℕ} (α : Fin (d + 1) → ZMod 2) : Fin (d + 1) :=
  if h : α ≠ 0 then Classical.choose (exists_coord_eq_one h) else ⟨0, Nat.succ_pos d⟩

private theorem hypCoord_spec {d : ℕ} {α : Fin (d + 1) → ZMod 2} (hα : α ≠ 0) :
    α (hypCoord α) = 1 := by
  rw [hypCoord, dite_eq_left hα]
  exact Classical.choose_spec (exists_coord_eq_one hα)

private theorem card_hypPairs_superset_eq {d s : ℕ}
    {K : Finset (Fin (d + 1) → ZMod 2)} (hK : K ∈ affineFlatsOfDim (d + 1) s) :
    ((hypPairs d).filter fun p => K ⊆ hypFlat p.1 p.2).card = 2 ^ (d + 1 - s) - 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  obtain ⟨W, hWne, hdim, hset⟩ := mem_affineFlatsOfDim.mp hK
  obtain ⟨x₀, hx₀W⟩ := hWne
  have hx₀K : x₀ ∈ K := Finset.mem_coe.mp ((Set.ext_iff.mp hset x₀).mpr hx₀W)
  set U := W.direction
  have hs_le : s ≤ d + 1 := by
    rw [← hdim]
    exact (Submodule.finrank_le U).trans_eq
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let bU : Module.Basis (Fin s) (ZMod 2) U := Module.finBasisOfFinrankEq (ZMod 2) U hdim
  let evalU : (Fin (d + 1) → ZMod 2) →+ (Fin s → ZMod 2) :=
    { toFun := fun α c => α ⬝ᵥ (bU c : Fin (d + 1) → ZMod 2)
      map_zero' := funext fun _ => zero_dotProduct _
      map_add' := fun α₁ α₂ => funext fun c => add_dotProduct α₁ α₂ _ }
  have hevalU_surj : Function.Surjective evalU := by
    intro y
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    let fU : U →ₗ[ZMod 2] ZMod 2 := bU.constr (ZMod 2) y
    let hlin : (Fin (d + 1) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.coprod fU 0).comp (Submodule.prodEquivOfIsCompl U U' hU').symm.toLinearMap
    let α : Fin (d + 1) → ZMod 2 := fun i => hlin (Pi.single i 1 : Fin (d + 1) → ZMod 2)
    have hdot : ∀ v : Fin (d + 1) → ZMod 2, α ⬝ᵥ v = hlin v := by
      intro v
      have hv_eq : ∑ i : Fin (d + 1), v i • (Pi.single i 1 : _) = v := by
        ext k; simp [Pi.single_apply]
      conv_rhs => rw [← hv_eq, map_sum]
      simp [α, dotProduct, map_smul, mul_comm]
    refine ⟨α, funext fun c => ?_⟩
    change α ⬝ᵥ (bU c : Fin (d + 1) → ZMod 2) = y c
    rw [hdot]
    simp [hlin, fU]
  have hker_card : ((Finset.univ : Finset (Fin (d + 1) → ZMod 2)).filter
      fun α => evalU α = 0).card = 2 ^ (d + 1 - s) := by
    have hfib := card_filter_mem_of_surjective_addMonoidHom evalU hevalU_surj {0}
    simp only [Finset.mem_singleton, Finset.card_singleton, one_mul, Fintype.card_fun,
      ZMod.card 2, Fintype.card_fin] at hfib
    have hpow : 2 ^ (d + 1) = 2 ^ (d + 1 - s) * 2 ^ s := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hpow] at hfib
    exact Nat.eq_of_mul_eq_mul_right (by positivity) hfib
  have hbij : ((hypPairs d).filter fun p => K ⊆ hypFlat p.1 p.2).card =
      ((Finset.univ : Finset (Fin (d + 1) → ZMod 2)).filter
        fun α => α ≠ 0 ∧ evalU α = 0).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨α, β⟩ hp
      simp only [hypPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, and_true] at hp ⊢
      refine ⟨hp.1, funext fun c => ?_⟩
      have hβ : α ⬝ᵥ x₀ = β := (Finset.mem_filter.mp (hp.2 hx₀K)).2
      have hmemW : (bU c : Fin (d + 1) → ZMod 2) + x₀ ∈ K := by
        have hw := AffineSubspace.vadd_mem_of_mem_direction (bU c).property hx₀W
        rw [vadd_eq_add] at hw
        exact Finset.mem_coe.mp ((Set.ext_iff.mp hset _).mpr hw)
      have hβ' : α ⬝ᵥ ((bU c : Fin (d + 1) → ZMod 2) + x₀) = β :=
        (Finset.mem_filter.mp (hp.2 hmemW)).2
      rw [dotProduct_add, hβ, add_eq_right] at hβ'
      exact hβ'
    · rintro ⟨α₁, β₁⟩ hp₁ ⟨α₂, β₂⟩ hp₂ hα
      dsimp only at hα
      subst hα
      have h₁ : α₁ ⬝ᵥ x₀ = β₁ :=
        (Finset.mem_filter.mp ((Finset.mem_filter.mp hp₁).2 hx₀K)).2
      have h₂ : α₁ ⬝ᵥ x₀ = β₂ :=
        (Finset.mem_filter.mp ((Finset.mem_filter.mp hp₂).2 hx₀K)).2
      exact Prod.ext rfl (h₁.symm.trans h₂)
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
      refine ⟨(α, α ⬝ᵥ x₀), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα.1⟩, Finset.mem_univ _⟩, ?_⟩, rfl⟩
      intro x hxK
      rw [hypFlat, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hxW : x ∈ W := (Set.ext_iff.mp hset x).mp (Finset.mem_coe.mpr hxK)
      have hxu : x - x₀ ∈ U := by
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxW hx₀W
      have hx_decomp :
          (∑ c : Fin s, (bU.repr ⟨x - x₀, hxu⟩) c • (bU c : Fin (d + 1) → ZMod 2)) =
            x - x₀ := by
        calc (∑ c : Fin s, (bU.repr ⟨x - x₀, hxu⟩) c • (bU c : Fin (d + 1) → ZMod 2))
            = ∑ c : Fin s, U.subtype ((bU.repr ⟨x - x₀, hxu⟩) c • bU c) := rfl
          _ = U.subtype (∑ c : Fin s, (bU.repr ⟨x - x₀, hxu⟩) c • bU c) :=
              (map_sum U.subtype _ _).symm
          _ = x - x₀ := congrArg Subtype.val (bU.sum_repr ⟨x - x₀, hxu⟩)
      have hzero : α ⬝ᵥ (x - x₀) = 0 := by
        rw [← hx_decomp, dotProduct_sum]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hc : α ⬝ᵥ (bU c : Fin (d + 1) → ZMod 2) = 0 := congrFun hα.2 c
        rw [dotProduct_smul, smul_eq_mul, hc, mul_zero]
      rw [dotProduct_sub, sub_eq_zero] at hzero
      exact hzero
  rw [hbij]
  have hrem : ((Finset.univ : Finset (Fin (d + 1) → ZMod 2)).filter fun α => evalU α = 0) =
      insert 0 ((Finset.univ : Finset (Fin (d + 1) → ZMod 2)).filter
        fun α => α ≠ 0 ∧ evalU α = 0) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h0 : α = 0
    · subst h0; simp
    · simp [h0]
  have hnotmem : (0 : Fin (d + 1) → ZMod 2) ∉
      ((Finset.univ : Finset (Fin (d + 1) → ZMod 2)).filter
        fun α => α ≠ 0 ∧ evalU α = 0) := by simp
  have hcard_ins := congrArg Finset.card hrem
  rw [hker_card, Finset.card_insert_of_notMem hnotmem] at hcard_ins
  omega

private theorem prob_inter_affineFlatsOfDim_succ_lt_eq {d s : ℕ} (hsd : s < d)
    (T : Finset (Fin (d + 1) → ZMod 2)) :
    (((affineFlatsOfDim (d + 1) s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
      ((affineFlatsOfDim (d + 1) s).card : ℝ) =
    (∑ p ∈ hypPairs d,
      (((affineFlatsOfDim d s).filter fun K₀ =>
        (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
          punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1).card : ℝ) /
        ((affineFlatsOfDim d s).card : ℝ)) / ((hypPairs d).card : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  have hbij_hyp : ∀ p ∈ hypPairs d,
      ∀ (Q : Finset (Fin (d + 1) → ZMod 2) → Prop) [DecidablePred Q],
        ((affineFlatsOfDim (d + 1) s).filter fun K => K ⊆ hypFlat p.1 p.2 ∧ Q K).card =
        ((affineFlatsOfDim d s).filter fun K₀ =>
          Q (K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
            punchLift_injective p.1 (hypCoord p.1) p.2⟩)).card := by
    intro p hp Q _
    have hp1 : p.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hk₀ : p.1 (hypCoord p.1) = 1 := hypCoord_spec hp1
    let proj : (Fin (d + 1) → ZMod 2) →ᵃ[ZMod 2] (Fin d → ZMod 2) :=
      let plin : (Fin (d + 1) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
        { toFun := fun x j => x ((hypCoord p.1).succAbove j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      plin.toAffineMap
    symm
    refine Finset.card_bij
      (fun K₀ _ => K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
        punchLift_injective p.1 (hypCoord p.1) p.2⟩) ?_ ?_ ?_
    · intro K₀ hK₀
      simp only [Finset.mem_filter, mem_affineFlatsOfDim] at hK₀ ⊢
      refine ⟨isAffineFlatOfDim_finsetMap _ _ hK₀.1, ?_, hK₀.2⟩
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
      exact punchLift_mem_hypFlat hk₀ p.2 y
    · intro K₁ _ K₂ _ h
      ext y
      have := Finset.ext_iff.mp h (punchLift p.1 (hypCoord p.1) p.2 y)
      simpa [(punchLift_injective p.1 (hypCoord p.1) p.2).eq_iff] using this
    · intro K hK
      simp only [Finset.mem_filter, mem_affineFlatsOfDim] at hK
      obtain ⟨⟨W, hWne, hdim, hset⟩, hsub, hQK⟩ := hK
      have hinjOn : Set.InjOn proj K := by
        intro x₁ hx₁ x₂ hx₂ hproj
        rw [← punchLift_surjOn_hypFlat hk₀ p.2 (hsub hx₁),
          ← punchLift_surjOn_hypFlat hk₀ p.2 (hsub hx₂)]
        exact congrArg (punchLift p.1 (hypCoord p.1) p.2) hproj
      let K₀ := K.image proj
      have hmap_eq : K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
          punchLift_injective p.1 (hypCoord p.1) p.2⟩ = K := by
        ext x
        simp only [K₀, Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          simpa [proj, punchLift_surjOn_hypFlat hk₀ p.2 (hsub hz)] using hz
        · intro hx
          exact ⟨proj x, ⟨x, hx, rfl⟩, punchLift_surjOn_hypFlat hk₀ p.2 (hsub hx)⟩
      have hK₀_flat : IsAffineFlatOfDim d s K₀ := by
        refine ⟨W.map proj, hWne.image proj, ?_, ?_⟩
        · have hcomp_inj : Function.Injective (proj.linear.comp W.direction.subtype) := by
            intro u₁ u₂ h
            obtain ⟨x₀, hx₀W⟩ := hWne
            have h1K : (u₁ : Fin (d + 1) → ZMod 2) + x₀ ∈ K := by
              have hw := AffineSubspace.vadd_mem_of_mem_direction u₁.property hx₀W
              rw [vadd_eq_add] at hw
              exact Finset.mem_coe.mp ((Set.ext_iff.mp hset _).mpr hw)
            have h2K : (u₂ : Fin (d + 1) → ZMod 2) + x₀ ∈ K := by
              have hw := AffineSubspace.vadd_mem_of_mem_direction u₂.property hx₀W
              rw [vadd_eq_add] at hw
              exact Finset.mem_coe.mp ((Set.ext_iff.mp hset _).mpr hw)
            have hp_eq : proj ((u₁ : _) + x₀) = proj ((u₂ : _) + x₀) := by
              simpa [proj, map_add] using congrArg (· + proj x₀) h
            exact Subtype.ext (add_right_cancel (hinjOn h1K h2K hp_eq))
          have hrange : AffineSubspace.direction (W.map proj) =
              LinearMap.range (proj.linear.comp W.direction.subtype) := by
            rw [AffineSubspace.map_direction]
            ext v
            simp
          rw [hrange, LinearMap.finrank_range_of_inj hcomp_inj, hdim]
        · ext y
          simp [K₀, AffineSubspace.coe_map, ← hset]
      refine ⟨K₀, Finset.mem_filter.mpr ⟨mem_affineFlatsOfDim.mpr hK₀_flat, ?_⟩, hmap_eq⟩
      rw [hmap_eq]
      exact hQK
  have htot_inc : (hypPairs d).card * (affineFlatsOfDim d s).card =
      (affineFlatsOfDim (d + 1) s).card * (2 ^ (d + 1 - s) - 1) := by
    have lhs_eq : ∑ p ∈ hypPairs d,
        ((affineFlatsOfDim (d + 1) s).filter fun K => K ⊆ hypFlat p.1 p.2 ∧ True).card =
        (hypPairs d).card * (affineFlatsOfDim d s).card := by
      have hcongr : ∀ p ∈ hypPairs d,
          ((affineFlatsOfDim (d + 1) s).filter fun K => K ⊆ hypFlat p.1 p.2 ∧ True).card =
          (affineFlatsOfDim d s).card := by
        intro p hp
        rw [hbij_hyp p hp (fun _ => True), Finset.filter_true]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    have rhs_eq : ∑ p ∈ hypPairs d,
        ((affineFlatsOfDim (d + 1) s).filter fun K => K ⊆ hypFlat p.1 p.2 ∧ True).card =
        (affineFlatsOfDim (d + 1) s).card * (2 ^ (d + 1 - s) - 1) := by
      simp only [and_true, Finset.card_filter]
      rw [Finset.sum_comm]
      have hcongr : ∀ K ∈ affineFlatsOfDim (d + 1) s,
          (∑ p ∈ hypPairs d, if K ⊆ hypFlat p.1 p.2 then 1 else 0) = 2 ^ (d + 1 - s) - 1 := by
        intro K hK
        rw [← Finset.card_filter]
        exact card_hypPairs_superset_eq hK
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    exact lhs_eq.symm.trans rhs_eq
  have hnum_inc : (∑ p ∈ hypPairs d,
      ((affineFlatsOfDim d s).filter fun K₀ =>
        (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
          punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1).card) =
      ((affineFlatsOfDim (d + 1) s).filter fun K => (T ∩ K).card = 1).card *
        (2 ^ (d + 1 - s) - 1) := by
    have hcongr1 : ∀ p ∈ hypPairs d,
        ((affineFlatsOfDim d s).filter fun K₀ =>
          (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
            punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1).card =
        ((affineFlatsOfDim (d + 1) s).filter fun K =>
          K ⊆ hypFlat p.1 p.2 ∧ (T ∩ K).card = 1).card :=
      fun p hp => (hbij_hyp p hp (fun K => (T ∩ K).card = 1)).symm
    rw [Finset.sum_congr rfl hcongr1]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hsplit : ∀ K ∈ affineFlatsOfDim (d + 1) s,
        (∑ p ∈ hypPairs d, if K ⊆ hypFlat p.1 p.2 ∧ (T ∩ K).card = 1 then 1 else 0) =
        (if (T ∩ K).card = 1 then 1 else 0) * (2 ^ (d + 1 - s) - 1) := by
      intro K hK
      by_cases h1 : (T ∩ K).card = 1
      · simp only [h1, and_true, ↓reduceIte, one_mul, ← Finset.card_filter]
        exact card_hypPairs_superset_eq hK
      · simp [h1]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul]
  have hcard_d : ((affineFlatsOfDim d s).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (affineFlatsOfDim_nonempty hsd.le))
  have hcard_d1 : ((affineFlatsOfDim (d + 1) s).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (affineFlatsOfDim_nonempty (by omega)))
  rw [← Finset.sum_div, div_right_comm, ← Nat.cast_sum]
  have htot_R : ((hypPairs d).card : ℝ) * ((affineFlatsOfDim d s).card : ℝ) =
      ((affineFlatsOfDim (d + 1) s).card : ℝ) * ((2 ^ (d + 1 - s) - 1 : ℕ) : ℝ) := by
    exact_mod_cast htot_inc
  have hnum_R : ((∑ p ∈ hypPairs d,
      ((affineFlatsOfDim d s).filter fun K₀ =>
        (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
          punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1).card : ℕ) : ℝ) =
      (((affineFlatsOfDim (d + 1) s).filter fun K => (T ∩ K).card = 1).card : ℝ) *
        ((2 ^ (d + 1 - s) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnum_inc
  rw [hnum_R]
  have hPhyp_ne : ((hypPairs d).card : ℝ) ≠ 0 := ne_of_gt (card_hypPairs_pos d)
  rw [div_div, eq_div_iff (mul_ne_zero hPhyp_ne hcard_d)]
  calc (((affineFlatsOfDim (d + 1) s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
        ((affineFlatsOfDim (d + 1) s).card : ℝ) *
        (((hypPairs d).card : ℝ) * ((affineFlatsOfDim d s).card : ℝ))
      = (((affineFlatsOfDim (d + 1) s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
          ((affineFlatsOfDim (d + 1) s).card : ℝ) *
          (((affineFlatsOfDim (d + 1) s).card : ℝ) *
            ((2 ^ (d + 1 - s) - 1 : ℕ) : ℝ)) := by rw [htot_R]
    _ = (((affineFlatsOfDim (d + 1) s).filter fun K => (T ∩ K).card = 1).card : ℝ) *
          ((2 ^ (d + 1 - s) - 1 : ℕ) : ℝ) := by
          field_simp [hcard_d1]

/-- **Multiscale affine-flag singleton intersection bound**: for every `d : ℕ` and every subset
`T : Finset (Fin d → ZMod 2)`, summing the uniform singleton-intersection probabilities across all
dimensions `0 ≤ s < d` gives at most `2 - 2 ^ (1 - (d : ℤ))`. -/
theorem sum_prob_inter_affineFlatsOfDim_eq_one_le (d : ℕ) (T : Finset (Fin d → ZMod 2)) :
    (∑ s ∈ Finset.range d,
      (((affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
        ((affineFlatsOfDim d s).card : ℝ)) ≤
      2 - (2 : ℝ) ^ (1 - (d : ℤ)) := by
  classical
  induction d with
  | zero =>
    norm_num
  | succ d ih =>
    obtain ⟨himg, hinj⟩ := hypFlat_bij_affineFlatsOfDim d
    have hPhyp_eq : ((Finset.univ : Finset (Fin (d + 1) → ZMod 2)).filter (· ≠ 0)) ×ˢ
        (Finset.univ : Finset (ZMod 2)) = hypPairs d := by
      ext p; simp [hypPairs]
    rw [hPhyp_eq] at himg hinj
    have hPhyp_pos : (0 : ℝ) < (hypPairs d).card := card_hypPairs_pos d
    have htop_term :
        (((affineFlatsOfDim (d + 1) d).filter fun K => (T ∩ K).card = 1).card : ℝ) /
          ((affineFlatsOfDim (d + 1) d).card : ℝ) =
        (∑ p ∈ hypPairs d, if (T ∩ hypFlat p.1 p.2).card = 1 then (1 : ℝ) else 0) /
          ((hypPairs d).card : ℝ) := by
      have hcard_eq : (affineFlatsOfDim (d + 1) d).card = (hypPairs d).card := by
        rw [← himg, Finset.card_image_of_injOn hinj]
      have hfilt_eq : ((affineFlatsOfDim (d + 1) d).filter fun K => (T ∩ K).card = 1).card =
          ((hypPairs d).filter fun p => (T ∩ hypFlat p.1 p.2).card = 1).card := by
        symm
        refine Finset.card_bij (fun p _ => hypFlat p.1 p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨himg ▸ Finset.mem_image_of_mem _ hp.1, hp.2⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          exact hinj (Finset.mem_filter.mp hp₁).1 (Finset.mem_filter.mp hp₂).1 heq
        · intro K hK
          obtain ⟨hK_mem, hK_one⟩ := Finset.mem_filter.mp hK
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (himg ▸ hK_mem)
          exact ⟨p, Finset.mem_filter.mpr ⟨hp, hK_one⟩, rfl⟩
      rw [hcard_eq, hfilt_eq, Finset.card_filter, Nat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have hlow_term : ∀ s ∈ Finset.range d,
        (((affineFlatsOfDim (d + 1) s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
          ((affineFlatsOfDim (d + 1) s).card : ℝ) =
        (∑ p ∈ hypPairs d,
          (((affineFlatsOfDim d s).filter fun K₀ =>
            (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
              punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1).card : ℝ) /
            ((affineFlatsOfDim d s).card : ℝ)) / ((hypPairs d).card : ℝ) :=
      fun _ hs_mem => prob_inter_affineFlatsOfDim_succ_lt_eq (Finset.mem_range.mp hs_mem) T
    rw [Finset.sum_range_succ, htop_term, Finset.sum_congr rfl hlow_term, ← Finset.sum_div,
      ← add_div]
    have hswap : (∑ x ∈ Finset.range d, ∑ p ∈ hypPairs d,
        (((affineFlatsOfDim d x).filter fun K₀ =>
          (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
            punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1).card : ℝ) /
          ((affineFlatsOfDim d x).card : ℝ)) +
        ∑ p ∈ hypPairs d, (if (T ∩ hypFlat p.1 p.2).card = 1 then (1 : ℝ) else 0) =
        ∑ p ∈ hypPairs d, ((if (T ∩ hypFlat p.1 p.2).card = 1 then (1 : ℝ) else 0) +
          ∑ s ∈ Finset.range d,
            (((affineFlatsOfDim d s).filter fun K₀ =>
              (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
                punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1).card : ℝ) /
              ((affineFlatsOfDim d s).card : ℝ)) := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => add_comm _ _
    rw [hswap, div_le_iff₀ hPhyp_pos]
    have htarget_eq : (2 - (2 : ℝ) ^ (1 - ((d + 1 : ℕ) : ℤ))) * ((hypPairs d).card : ℝ) =
        ∑ _p ∈ hypPairs d, (2 - (2 : ℝ) ^ (-(d : ℤ))) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      congr 1
      omega
    rw [htarget_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp1 : p.1 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hk₀ : p.1 (hypCoord p.1) = 1 := hypCoord_spec hp1
    let T' : Finset (Fin d → ZMod 2) :=
      Finset.univ.filter fun y => punchLift p.1 (hypCoord p.1) p.2 y ∈ T
    have hcard_pull : ∀ K₀ : Finset (Fin d → ZMod 2),
        (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
          punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = (T' ∩ K₀).card := by
      intro K₀
      have heq : T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
          punchLift_injective p.1 (hypCoord p.1) p.2⟩ =
          (T' ∩ K₀).map ⟨punchLift p.1 (hypCoord p.1) p.2,
            punchLift_injective p.1 (hypCoord p.1) p.2⟩ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk, T',
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hxT, y, hyK, rfl⟩
          exact ⟨y, ⟨hxT, hyK⟩, rfl⟩
        · rintro ⟨y, ⟨hyT, hyK⟩, rfl⟩
          exact ⟨hyT, y, hyK, rfl⟩
      rw [heq, Finset.card_map]
    have hcard_hyp : (T ∩ hypFlat p.1 p.2).card = T'.card := by
      have huniv_map : (Finset.univ : Finset (Fin d → ZMod 2)).map
          ⟨punchLift p.1 (hypCoord p.1) p.2,
            punchLift_injective p.1 (hypCoord p.1) p.2⟩ = hypFlat p.1 p.2 := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
        exact ⟨fun ⟨y, hy⟩ => hy ▸ punchLift_mem_hypFlat hk₀ p.2 y,
          fun hx => ⟨fun j => x ((hypCoord p.1).succAbove j),
            punchLift_surjOn_hypFlat hk₀ p.2 hx⟩⟩
      rw [← huniv_map, hcard_pull, Finset.inter_univ]
    have hsum_simp : (∑ s ∈ Finset.range d,
        (((affineFlatsOfDim d s).filter fun K₀ =>
          (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
            punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1).card : ℝ) /
          ((affineFlatsOfDim d s).card : ℝ)) =
        ∑ s ∈ Finset.range d,
          (((affineFlatsOfDim d s).filter fun K₀ => (T' ∩ K₀).card = 1).card : ℝ) /
            ((affineFlatsOfDim d s).card : ℝ) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hf_eq : ((affineFlatsOfDim d s).filter fun K₀ =>
          (T ∩ K₀.map ⟨punchLift p.1 (hypCoord p.1) p.2,
            punchLift_injective p.1 (hypCoord p.1) p.2⟩).card = 1) =
          (affineFlatsOfDim d s).filter fun K₀ => (T' ∩ K₀).card = 1 :=
        Finset.filter_congr fun K₀ _ => by rw [hcard_pull K₀]
      rw [hf_eq]
    rw [hcard_hyp, hsum_simp]
    rcases eq_or_ne T'.card 1 with hT1 | hTne1
    · obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hT1
      simp only [hT1, ↓reduceIte]
      have hpt : ∀ s ∈ Finset.range d,
          (((affineFlatsOfDim d s).filter fun K₀ => (T' ∩ K₀).card = 1).card : ℝ) /
            ((affineFlatsOfDim d s).card : ℝ) = (2 : ℝ) ^ s / (2 : ℝ) ^ d := by
        intro s hs
        have hfilt : ((affineFlatsOfDim d s).filter fun K₀ => (T' ∩ K₀).card = 1) =
            (affineFlatsOfDim d s).filter fun K₀ => y₀ ∈ K₀ := by
          refine Finset.filter_congr fun K₀ _ => ?_
          rw [hy₀]
          by_cases hy : y₀ ∈ K₀ <;> simp [hy]
        rw [hfilt]
        exact prob_mem_affineFlatsOfDim_eq (Finset.mem_range.mp hs).le y₀
      rw [Finset.sum_congr rfl hpt, ← Finset.sum_div, sum_range_two_pow d]
      have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      have hpow_inv : (2 : ℝ) ^ (-(d : ℤ)) = 1 / (2 : ℝ) ^ d := by
        rw [zpow_neg, zpow_natCast, one_div]
      rw [hpow_inv]
      field_simp [h2d_ne]
      linarith
    · simp only [hTne1, ↓reduceIte, zero_add]
      refine (ih T').trans ?_
      have hle : (2 : ℝ) ^ (-(d : ℤ)) ≤ (2 : ℝ) ^ (1 - (d : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith

/-- Corollary of `sum_prob_inter_affineFlatsOfDim_eq_one_le`: the multiscale singleton sum is at
most `2`. -/
theorem sum_prob_inter_affineFlatsOfDim_eq_one_le_two (d : ℕ) (T : Finset (Fin d → ZMod 2)) :
    (∑ s ∈ Finset.range d,
      (((affineFlatsOfDim d s).filter fun K => (T ∩ K).card = 1).card : ℝ) /
        ((affineFlatsOfDim d s).card : ℝ)) ≤ 2 := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (d : ℤ)) := zpow_nonneg (by norm_num) _
  linarith [sum_prob_inter_affineFlatsOfDim_eq_one_le d T]

example : (affineFlatsOfDim 2 1).card = 6 := by
  rw [affineFlatsOfDim_one_eq_powersetCard_two, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
  decide

end PaperLib.BinaryAffine

module

public import PaperLib.GroupTheory.FreeGroup.FreeFactor
public import TauCeti.GroupTheory.FreeGroup.GeodesicEdges

import PaperLib.GroupTheory.Equations.PowerEquation
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Hyperbolic Axes in the Cayley Tree of a Free Group

This module defines the bi-infinite hyperbolic axis `FreeGroup.axisEdges` (and its basis-relative
version `FreeGroupBasis.axisEdges`) of a nontrivial element in the Cayley tree of a free group,
together with the axis intersection length `FreeGroupBasis.axisInterLength`, conjugation, inversion,
and integer-power invariance of axes, integer parameterization of cyclically reduced axes, and
order-convexity of axis intersections.

## Main declarations

- `FreeGroup.cayleyLetterEdge`, `FreeGroup.rawAxis`, `FreeGroup.axisEdges`,
  `FreeGroupBasis.axisEdges`, `FreeGroupBasis.axisInterLength`,
  `FreeGroup.cayleyLetterEdge_leftMul`, `FreeGroup.cayleyLetterEdge_eq_iff`,
  `FreeGroup.geodesicEdges_mk_singleton`, `FreeGroup.geodesicEdges_mul_mk_singleton_of_norm`,
  `FreeGroup.leftMul_prodMap_injective`, `FreeGroup.set_image_prodMap_leftMul_comp`,
  `FreeGroup.axisEdges_eq_of_decidableEq`:
  Cayley tree edge encodings, raw bi-infinite periodic edge sets of cyclically reduced words,
  hyperbolic axis edge sets, and their intersection cardinalities in `ℕ∞`.
- `FreeGroup.zpow_ne_one_of_isCyclicallyReduced`,
  `FreeGroup.geodesicEdges_pow_of_isCyclicallyReduced`, `FreeGroup.rawAxis_one`,
  `FreeGroup.geodesicEdges_subset_rawAxis`, `FreeGroup.rawAxis_inv`, `FreeGroup.rawAxis_zpow`,
  `FreeGroup.rawAxis_conj_of_isCyclicallyReduced`,
  `FreeGroup.axisEdges_eq_image_rawAxis_reduceCyclically`, `FreeGroup.axisEdges_one`,
  `FreeGroup.axisEdges_of_isCyclicallyReduced`, `FreeGroup.axisEdges_conj`,
  `FreeGroup.axisEdges_inv`, `FreeGroup.axisEdges_zpow`, `FreeGroupBasis.axisEdges_one`,
  `FreeGroupBasis.axisEdges_of_isCyclicallyReduced`, `FreeGroupBasis.axisEdges_conj`,
  `FreeGroupBasis.axisEdges_inv`, `FreeGroupBasis.axisEdges_zpow`,
  `FreeGroupBasis.axisInterLength_comm`, `FreeGroupBasis.axisInterLength_self_of_ne_one`:
  invariance of axes under conjugation, inversion, and nonzero integer powers, and basic
  intersection properties.
- `FreeGroup.mem_geodesicEdges_iff_exists_idx`, `FreeGroup.axisVertex`, `FreeGroup.axisLetter`,
  `FreeGroup.axisEdge`, `FreeGroup.axisSeg`, `FreeGroup.axisVertex_add_one`,
  `FreeGroup.axisVertex_add_nat`, `FreeGroup.not_bar_axisLetter_add_one`,
  `FreeGroup.isReduced_axisSeg`, `FreeGroup.axisVertex_injective`,
  `FreeGroup.range_axisEdge_eq_rawAxis`, `FreeGroup.axisEdge_injective`,
  `FreeGroup.leftMul_rawAxis_order_convex`, `FreeGroup.rawAxis_order_convex`,
  `FreeGroup.exists_leftMul_interval_of_le_encard_inter`,
  `FreeGroup.exists_interval_of_le_encard_inter`:
  integer parameterization of cyclically reduced axes, order-convexity of intersections in the
  Cayley tree, and extraction of contiguous intervals of axis edges.

## References

* Dongxiao Zhao, Qiang Zhang, *A note on test elements for monomorphisms of free groups*,
  arXiv:2408.13449 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

/-! ### Hyperbolic Axis Definitions -/

namespace FreeGroup

/-- The undirected edge in the Cayley tree of `FreeGroup ι` traversed by reading the signed
generator `x : ι × Bool` starting from vertex `y : FreeGroup ι`, encoded as `(z, i)` for the edge
joining `z` and `z * FreeGroup.of i`. -/
def cayleyLetterEdge {ι : Type*} (y : FreeGroup ι) (x : ι × Bool) : FreeGroup ι × ι :=
  (if x.2 then y else y * mk [x], x.1)

/-- Definitional unfolding of `FreeGroup.cayleyLetterEdge`. -/
theorem cayleyLetterEdge_def {ι : Type*} (y : FreeGroup ι) (x : ι × Bool) :
    cayleyLetterEdge y x = (if x.2 then y else y * mk [x], x.1) := by rfl

/-- The bi-infinite union of `x ^ n`-translates (`n : ℤ`) of `geodesicEdges x` in the Cayley
tree of `FreeGroup ι`. When `x ≠ 1` is cyclically reduced, `rawAxis x` coincides with
`axisEdges x`. -/
noncomputable def rawAxis {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) :
    Set (FreeGroup ι × ι) :=
  ⋃ n : ℤ, ((geodesicEdges x).image (Prod.map (x ^ n * ·) id) : Set (FreeGroup ι × ι))

/-- Definitional unfolding of `FreeGroup.rawAxis`. -/
theorem rawAxis_def {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) :
    rawAxis x =
      ⋃ n : ℤ, ((geodesicEdges x).image (Prod.map (x ^ n * ·) id) : Set (FreeGroup ι × ι)) := by
  rfl

/-- The set of undirected edges in the Cayley tree `Cay(FreeGroup ι, ι)` forming the hyperbolic
axis of `x : FreeGroup ι`. An edge joining `y` and `y * FreeGroup.of i` is encoded as
`(y, i) : FreeGroup ι × ι`. For `x = 1` the axis is empty; for `x ≠ 1` with cyclic reduction
`x = c * x₀ * c⁻¹`, it is the bi-infinite union of `x₀^n`-translates of `geodesicEdges x₀`
shifted on the left by `c`. -/
noncomputable def axisEdges {ι : Type*} (x : FreeGroup ι) : Set (FreeGroup ι × ι) := by
  classical
  exact if x = 1 then ∅ else
    let c := mk (reduceCyclically.conjugator x.toWord)
    let x₀ := mk (reduceCyclically x.toWord)
    ⋃ n : ℤ, ((geodesicEdges x₀).image (Prod.map (c * x₀ ^ n * ·) id) : Set (FreeGroup ι × ι))

/-- Definitional unfolding of `FreeGroup.axisEdges`. -/
theorem axisEdges_def {ι : Type*} (x : FreeGroup ι) :
    axisEdges x = by
      classical
      exact if x = 1 then ∅ else
        let c := mk (reduceCyclically.conjugator x.toWord)
        let x₀ := mk (reduceCyclically x.toWord)
        ⋃ n : ℤ,
          ((geodesicEdges x₀).image (Prod.map (c * x₀ ^ n * ·) id) : Set (FreeGroup ι × ι)) := by
  rfl

end FreeGroup

namespace FreeGroupBasis

/-- The hyperbolic axis edge set of `a : G` in the Cayley tree with respect to the free basis
`b : FreeGroupBasis ι G`. -/
noncomputable def axisEdges {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (a : G) : Set (FreeGroup ι × ι) :=
  FreeGroup.axisEdges (b.repr a)

/-- Definitional unfolding of `FreeGroupBasis.axisEdges`. -/
theorem axisEdges_def {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (a : G) :
    b.axisEdges a = FreeGroup.axisEdges (b.repr a) := by rfl

/-- The edge cardinality in `ℕ∞` of the intersection of the hyperbolic axes of `a` and `w` with
respect to `b : FreeGroupBasis ι G`. -/
noncomputable def axisInterLength {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (a w : G) : ℕ∞ :=
  (b.axisEdges a ∩ b.axisEdges w).encard

/-- Definitional unfolding of `FreeGroupBasis.axisInterLength`. -/
theorem axisInterLength_def {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (a w : G) :
    b.axisInterLength a w = (b.axisEdges a ∩ b.axisEdges w).encard := by rfl

end FreeGroupBasis

/-! ### Axis Invariance and Basic Properties -/

namespace FreeGroup

/-- Left translation of `cayleyLetterEdge` shifts the vertex coordinate. -/
theorem cayleyLetterEdge_leftMul {ι : Type*} (g y : FreeGroup ι) (x : ι × Bool) :
    cayleyLetterEdge (g * y) x = Prod.map (g * ·) id (cayleyLetterEdge y x) := by
  cases x with
  | mk i b => cases b <;> simp [cayleyLetterEdge_def, mul_assoc]

/-- Equality criterion for Cayley tree step edges. -/
theorem cayleyLetterEdge_eq_iff {ι : Type*} (y₁ y₂ : FreeGroup ι) (l₁ l₂ : ι × Bool) :
    cayleyLetterEdge y₁ l₁ = cayleyLetterEdge y₂ l₂ ↔
      (y₁ = y₂ ∧ l₁ = l₂) ∨ (y₁ = y₂ * mk [l₂] ∧ l₁ = SignedGen.bar l₂) := by
  rcases l₁ with ⟨a₁, b₁⟩
  rcases l₂ with ⟨a₂, b₂⟩
  simp only [cayleyLetterEdge_def, Prod.mk.injEq, SignedGen.bar_mk]
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, and_false, or_false, and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨mul_right_cancel (h2 ▸ h1), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ rfl, h2⟩⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, and_false, false_or, and_true]
    have hinv : mk [(a₂, false)] = (mk [(a₂, true)])⁻¹ := by
      simpa using mk_singleton_bar (a₂, true)
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨by rw [← h1, hinv, inv_mul_cancel_right], rfl⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨by rw [h1, hinv, mul_inv_cancel_right], rfl⟩
  · simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Bool.not_false, and_false,
      false_or, and_true]
  · simp only [↓reduceIte, Bool.true_eq_false, Bool.not_true, and_false, or_false, and_true]

/-- Geodesic edge set of a single signed generator `mk [x]`. -/
theorem geodesicEdges_mk_singleton {ι : Type*} [DecidableEq ι] (x : ι × Bool) :
    geodesicEdges (mk [x]) = {cayleyLetterEdge 1 x} := by
  rcases x with ⟨a, _ | _⟩
  · have hinv : mk [(a, false)] = (of a)⁻¹ := by
      simpa [of] using mk_singleton_bar (a, true)
    rw [hinv, geodesicEdges_inv_of]
    simp [cayleyLetterEdge_def, hinv]
  · change geodesicEdges (of a) = {cayleyLetterEdge 1 (a, true)}
    rw [geodesicEdges_of]
    rfl

/-- Appending a non-cancelling signed generator inserts a single edge into `geodesicEdges`. -/
theorem geodesicEdges_mul_mk_singleton_of_norm {ι : Type*} [DecidableEq ι]
    {g : FreeGroup ι} {x : ι × Bool} (hn : norm (g * mk [x]) = norm g + 1) :
    geodesicEdges (g * mk [x]) = insert (cayleyLetterEdge g x) (geodesicEdges g) := by
  have hsub : geodesicEdges g ⊆ geodesicEdges (g * mk [x]) := by
    rw [geodesicEdges_subset_iff]
    have hmul : g⁻¹ * (g * mk [x]) = mk [x] := inv_mul_cancel_left g (mk [x])
    have hnx : norm (mk [x]) = 1 := by
      rw [norm, toWord_mk, IsReduced.singleton.reduce_eq, List.length_singleton]
    rw [hmul, hnx, hn]
  have hcoc : geodesicEdges (g * mk [x]) =
      symmDiff (geodesicEdges g) {cayleyLetterEdge g x} := by
    rw [geodesicEdges_mul, geodesicEdges_mk_singleton, Finset.image_singleton,
      ← cayleyLetterEdge_leftMul, mul_one]
  rw [hcoc] at hsub ⊢
  ext e
  have he := @hsub e
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert] at he ⊢
  grind

/-- Left multiplication on Cayley edge sets is injective. -/
theorem leftMul_prodMap_injective {ι : Type*} (g : FreeGroup ι) :
    Function.Injective (Prod.map (g * ·) (id : ι → ι)) :=
  (mul_right_injective g).prodMap Function.injective_id

/-- Composition law for left translations on Cayley edge sets. -/
theorem set_image_prodMap_leftMul_comp {ι : Type*}
    (g h : FreeGroup ι) (S : Set (FreeGroup ι × ι)) :
    (Prod.map (g * ·) id) '' ((Prod.map (h * ·) id) '' S) =
      (Prod.map (g * h * ·) id) '' S := by
  ext ⟨y, i⟩
  simp [mul_assoc]

/-- Evaluation of `FreeGroup.axisEdges` using an ambient `[DecidableEq ι]` instance. -/
theorem axisEdges_eq_of_decidableEq {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) :
    axisEdges x = if x = 1 then ∅ else
      let c := mk (reduceCyclically.conjugator x.toWord)
      let x₀ := mk (reduceCyclically x.toWord)
      ⋃ n : ℤ,
        ((geodesicEdges x₀).image (Prod.map (c * x₀ ^ n * ·) id) : Set (FreeGroup ι × ι)) := by
  by_cases hx : x = 1
  · simp [axisEdges, hx]
  · simp only [axisEdges, hx, ↓reduceIte]
    congr!

/-- The raw periodic axis of the identity element is empty. -/
@[simp, grind =]
theorem rawAxis_one {ι : Type*} [DecidableEq ι] : rawAxis (1 : FreeGroup ι) = ∅ := by
  simp [rawAxis_def]

/-- The geodesic edges from `1` to `x` are contained in `rawAxis x`. -/
theorem geodesicEdges_subset_rawAxis {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) :
    (geodesicEdges x : Set (FreeGroup ι × ι)) ⊆ rawAxis x := by
  intro e he
  rw [rawAxis_def]
  refine Set.mem_iUnion.mpr ⟨0, ?_⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, he, by ext <;> simp⟩)

/-- Inversion preserves `FreeGroup.rawAxis`. -/
@[simp, grind =]
theorem rawAxis_inv {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) :
    rawAxis x⁻¹ = rawAxis x := by
  ext e
  simp only [rawAxis_def, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, geodesicEdges_inv]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, _, ⟨e₀, he₀, rfl⟩, rfl⟩
    refine ⟨-n - 1, e₀, he₀, ?_⟩
    have hp : (x ^ n)⁻¹ * x⁻¹ = x ^ (-n - 1) := by
      rw [← zpow_neg, ← zpow_sub_one]
    ext <;> simp [← mul_assoc, hp]
  · rintro ⟨n, e₀, he₀, rfl⟩
    refine ⟨-n - 1, (x⁻¹ * e₀.1, e₀.2), ⟨e₀, he₀, rfl⟩, ?_⟩
    have hp : x ^ (1 + n) * x⁻¹ = x ^ n := by
      rw [add_comm, zpow_add_one, mul_inv_cancel_right]
    ext <;> simp [← mul_assoc, hp]

/-- Nonzero integer powers of nontrivial cyclically reduced elements remain nontrivial. -/
theorem zpow_ne_one_of_isCyclicallyReduced {ι : Type*} [DecidableEq ι]
    {x : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord) (hx_ne : x ≠ 1)
    {k : ℤ} (hk : k ≠ 0) :
    x ^ k ≠ 1 := by
  have hnorm_pos : 0 < norm x := by
    rw [norm, List.length_pos_iff]
    exact mt toWord_eq_nil_iff.mp hx_ne
  cases k with
  | ofNat n =>
    have hn : 0 < n := Nat.pos_of_ne_zero (by simpa using hk)
    intro h1
    change x ^ (n : ℤ) = 1 at h1
    have h0 := congrArg norm h1
    rw [zpow_natCast, norm_pow_of_isCyclicallyReduced hx n, norm_one] at h0
    nlinarith
  | negSucc n =>
    rw [zpow_negSucc, inv_ne_one]
    intro h1
    have h0 := congrArg norm h1
    rw [norm_pow_of_isCyclicallyReduced hx (n + 1), norm_one] at h0
    nlinarith

/-- Decomposition of `geodesicEdges (x ^ m)` into `m` translates of `geodesicEdges x` when `x` is
cyclically reduced. -/
theorem geodesicEdges_pow_of_isCyclicallyReduced {ι : Type*} [DecidableEq ι]
    {x : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord) (m : ℕ) :
    geodesicEdges (x ^ m) =
      (Finset.range m).biUnion fun k ↦ (geodesicEdges x).image (Prod.map (x ^ k * ·) id) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : geodesicEdges (x ^ m) ⊆ geodesicEdges (x ^ (m + 1)) := by
      rw [geodesicEdges_subset_iff]
      have hmul : (x ^ m)⁻¹ * x ^ (m + 1) = x := by rw [pow_succ, inv_mul_cancel_left]
      rw [hmul, norm_pow_of_isCyclicallyReduced hx m, norm_pow_of_isCyclicallyReduced hx (m + 1)]
      ring
    have hcoc : geodesicEdges (x ^ (m + 1)) =
        symmDiff (geodesicEdges (x ^ m)) ((geodesicEdges x).image (Prod.map (x ^ m * ·) id)) := by
      rw [pow_succ, geodesicEdges_mul]
    rw [hcoc] at hsub
    have hunion : symmDiff (geodesicEdges (x ^ m))
        ((geodesicEdges x).image (Prod.map (x ^ m * ·) id)) =
        geodesicEdges (x ^ m) ∪ (geodesicEdges x).image (Prod.map (x ^ m * ·) id) := by
      ext e
      have he := @hsub e
      simp only [Finset.mem_symmDiff, Finset.mem_union] at he ⊢
      grind
    rw [hcoc, hunion, ih, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

private lemma rawAxis_pow_nat {ι : Type*} [DecidableEq ι]
    {x : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord) {m : ℕ} (hm : m ≠ 0) :
    rawAxis (x ^ m) = rawAxis x := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  ext e
  simp only [rawAxis_def, geodesicEdges_pow_of_isCyclicallyReduced hx, Finset.mem_coe,
    Finset.mem_image, Finset.mem_biUnion, Finset.mem_range, Set.mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, _, ⟨j, hj, e₀, he₀, rfl⟩, rfl⟩
    refine ⟨n * (m : ℤ) + (j : ℤ), e₀, he₀, ?_⟩
    have hp : (x ^ m) ^ n * (x ^ j * e₀.1) = x ^ (n * (m : ℤ) + (j : ℤ)) * e₀.1 := by
      rw [zpow_add, mul_comm n (m : ℤ), zpow_mul, zpow_natCast, zpow_natCast, mul_assoc]
    ext <;> simp [hp]
  · rintro ⟨q, e₀, he₀, rfl⟩
    have hmod_nonneg : 0 ≤ q % (m : ℤ) := Int.emod_nonneg q (ne_of_gt hm_pos)
    have hmod_lt : (q % (m : ℤ)).toNat < m := by
      have hlt : q % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos q hm_pos
      omega
    refine ⟨q / (m : ℤ), Prod.map (x ^ (q % (m : ℤ)).toNat * ·) id e₀,
      ⟨(q % (m : ℤ)).toNat, hmod_lt, e₀, he₀, rfl⟩, ?_⟩
    have hdiv : (m : ℤ) * (q / (m : ℤ)) + ((q % (m : ℤ)).toNat : ℤ) = q := by
      rw [Int.toNat_of_nonneg hmod_nonneg]
      exact Int.mul_ediv_add_emod q (m : ℤ)
    have hp : (x ^ m) ^ (q / (m : ℤ)) * (x ^ (q % (m : ℤ)).toNat * e₀.1) = x ^ q * e₀.1 := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add, hdiv]
    ext <;> simp [hp]

/-- Nonzero integer powers preserve `FreeGroup.rawAxis` for cyclically reduced elements. -/
theorem rawAxis_zpow {ι : Type*} [DecidableEq ι]
    {x : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord) {k : ℤ} (hk : k ≠ 0) :
    rawAxis (x ^ k) = rawAxis x := by
  cases k with
  | ofNat n =>
    have hn : n ≠ 0 := by simpa using hk
    simpa using rawAxis_pow_nat hx hn
  | negSucc n =>
    rw [zpow_negSucc, rawAxis_inv]
    exact rawAxis_pow_nat hx (Nat.succ_ne_zero n)

section ConjRawAxisHelpers

private lemma rawAxis_conj_letter_of_head {ι : Type*} [DecidableEq ι]
    {x : FreeGroup ι} {l : ι × Bool} {u₁ : List (ι × Bool)}
    (hx : IsCyclicallyReduced x.toWord) (hhead : x.toWord = (l.1, !l.2) :: u₁) :
    rawAxis (mk [l] * x * (mk [l])⁻¹) = (Prod.map (mk [l] * ·) id) '' rawAxis x := by
  set y := mk [l] * x * (mk [l])⁻¹
  have hbar : mk [(l.1, !l.2)] = (mk [l])⁻¹ := by
    rw [← SignedGen.bar_mk, mk_singleton_bar]
  have hx_eq : x = (mk [l])⁻¹ * mk u₁ := by
    rw [← mk_toWord (x := x), hhead, ← List.singleton_append, ← mul_mk, inv_mk_singleton]
  have hy_eq : y = mk u₁ * (mk [l])⁻¹ := by
    dsimp only [y]
    rw [hx_eq, ← mul_assoc (mk [l]), mul_inv_cancel, one_mul]
  have hred_x : IsReduced ((l.1, !l.2) :: u₁) := hhead ▸ hx.isReduced
  have hred_u₁ : IsReduced u₁ := hred_x.infix ⟨[(l.1, !l.2)], [], by simp⟩
  have hred_y : IsReduced (u₁ ++ [(l.1, !l.2)]) := by
    have hrot : ((l.1, !l.2) :: u₁) ~r (u₁ ++ [(l.1, !l.2)]) :=
      (List.isRotated_concat (l.1, !l.2) u₁).symm
    exact (hrot.isCyclicallyReduced_iff.mp (hhead ▸ hx)).isReduced
  have hgeod_x : geodesicEdges x =
      geodesicEdges (mk [(l.1, !l.2)]) ∪
        (geodesicEdges (mk u₁)).image (Prod.map ((mk [l])⁻¹ * ·) id) := by
    have hsub : geodesicEdges (mk [(l.1, !l.2)]) ⊆ geodesicEdges x := by
      rw [geodesicEdges_subset_iff]
      have hmul : (mk [(l.1, !l.2)])⁻¹ * x = mk u₁ := by
        rw [hx_eq, hbar, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hmul, norm, norm, norm, hhead, toWord_mk, toWord_mk,
        IsReduced.singleton.reduce_eq, hred_u₁.reduce_eq]
      simp only [List.length_cons, List.length_nil]
      omega
    have hcoc : geodesicEdges x =
        symmDiff (geodesicEdges (mk [(l.1, !l.2)]))
          ((geodesicEdges (mk u₁)).image (Prod.map ((mk [l])⁻¹ * ·) id)) := by
      conv_lhs => rw [hx_eq, ← hbar]
      exact geodesicEdges_mul _ _
    rw [hcoc] at hsub
    ext e
    have he := @hsub e
    simp only [hcoc, Finset.mem_symmDiff, Finset.mem_union] at he ⊢
    grind
  have hgeod_y : geodesicEdges y =
      geodesicEdges (mk u₁) ∪
        (geodesicEdges (mk [(l.1, !l.2)])).image (Prod.map (mk u₁ * ·) id) := by
    have hsub : geodesicEdges (mk u₁) ⊆ geodesicEdges y := by
      rw [geodesicEdges_subset_iff]
      have hmul : (mk u₁)⁻¹ * y = mk [(l.1, !l.2)] := by
        rw [hy_eq, inv_mul_cancel_left, hbar]
      rw [hmul, norm, norm, norm, hy_eq, ← hbar, mul_mk,
        toWord_mk, toWord_mk, toWord_mk, hred_y.reduce_eq, hred_u₁.reduce_eq,
        IsReduced.singleton.reduce_eq]
      simp
    have hcoc : geodesicEdges y =
        symmDiff (geodesicEdges (mk u₁))
          ((geodesicEdges (mk [(l.1, !l.2)])).image (Prod.map (mk u₁ * ·) id)) := by
      conv_lhs => rw [hy_eq, ← hbar]
      exact geodesicEdges_mul _ _
    rw [hcoc] at hsub
    ext e
    have he := @hsub e
    simp only [hcoc, Finset.mem_symmDiff, Finset.mem_union] at he ⊢
    grind
  have hconj_zpow (n : ℤ) : mk [l] * x ^ n = y ^ n * mk [l] := by
    have hyn : y ^ n = mk [l] * x ^ n * (mk [l])⁻¹ := by
      dsimp only [y]
      rw [conj_zpow]
    rw [hyn, inv_mul_cancel_right]
  ext e
  simp only [rawAxis_def, hgeod_x, hgeod_y, Finset.coe_union, Finset.coe_image, Set.image_union,
    Set.mem_iUnion, Set.mem_union, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, (⟨e₀, he₀, rfl⟩ | ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩)⟩
    · refine ⟨Prod.map (x ^ n * ·) id (Prod.map ((mk [l])⁻¹ * ·) id e₀),
        ⟨n, Or.inr ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩⟩, ?_⟩
      ext
      · dsimp only [Prod.map]
        rw [← mul_assoc, ← mul_assoc, hconj_zpow n, mul_inv_cancel_right]
      · rfl
    · refine ⟨Prod.map (x ^ (n + 1) * ·) id e₀,
        ⟨n + 1, Or.inl ⟨e₀, he₀, rfl⟩⟩, ?_⟩
      have hp : y ^ (n + 1) * mk [l] = y ^ n * mk u₁ := by
        rw [zpow_add_one, mul_assoc, hy_eq, inv_mul_cancel_right]
      ext
      · dsimp only [Prod.map]
        rw [← mul_assoc, hconj_zpow (n + 1), hp, mul_assoc]
      · rfl
  · rintro ⟨_, ⟨n, (⟨e₀, he₀, rfl⟩ | ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩)⟩, rfl⟩
    · refine ⟨n - 1, Or.inr ⟨Prod.map (mk u₁ * ·) id e₀, ⟨e₀, he₀, rfl⟩, ?_⟩⟩
      have hp : y ^ (n - 1) * mk u₁ = y ^ n * mk [l] := by
        rw [← sub_add_cancel n 1, zpow_add_one, mul_assoc, hy_eq, inv_mul_cancel_right,
          sub_add_cancel]
      ext <;> simp [← mul_assoc, hp, hconj_zpow n]
    · refine ⟨n, Or.inl ⟨e₀, he₀, ?_⟩⟩
      ext
      · dsimp only [Prod.map]
        rw [← mul_assoc, ← mul_assoc, hconj_zpow n, mul_inv_cancel_right]
      · rfl

private lemma rawAxis_conj_letter {ι : Type*} [DecidableEq ι]
    {x : FreeGroup ι} {l : ι × Bool}
    (hx : IsCyclicallyReduced x.toWord)
    (hy : IsCyclicallyReduced (mk [l] * x * (mk [l])⁻¹).toWord) :
    rawAxis (mk [l] * x * (mk [l])⁻¹) = (Prod.map (mk [l] * ·) id) '' rawAxis x := by
  rcases eq_or_ne x 1 with rfl | hx_ne
  · have h1 : mk [l] * (1 : FreeGroup ι) * (mk [l])⁻¹ = 1 := by
      rw [mul_one, mul_inv_cancel]
    rw [h1, rawAxis_one, Set.image_empty]
  by_cases hhead : x.toWord.head? = some (l.1, !l.2)
  · obtain ⟨u₁, hu₁⟩ := List.head?_eq_some_iff.mp hhead
    exact rawAxis_conj_letter_of_head hx hu₁
  by_cases hlast : x.toWord.getLast? = some l
  · obtain ⟨u₀, hu₀⟩ := List.getLast?_eq_some_iff.mp hlast
    set y := mk [l] * x * (mk [l])⁻¹
    have hy_head : y.toWord.head? = some l := by
      have hy_eq : y = mk (l :: u₀) := by
        have hx_eq : x = mk u₀ * mk [l] := by rw [← mk_toWord (x := x), hu₀, mul_mk]
        dsimp only [y]
        rw [hx_eq, mul_assoc, mul_inv_cancel_right, mul_mk, List.singleton_append]
      have hred_y : IsReduced (l :: u₀) := by
        have hrot : (u₀ ++ [l]) ~r (l :: u₀) := List.isRotated_concat l u₀
        exact (hrot.isCyclicallyReduced_iff.mp (hu₀ ▸ hx)).isReduced
      rw [hy_eq, toWord_mk, hred_y.reduce_eq, List.head?_cons]
    obtain ⟨u₁, hu₁⟩ := List.head?_eq_some_iff.mp hy_head
    have hback := rawAxis_conj_letter_of_head (l := (l.1, !l.2)) hy (by simpa using hu₁)
    have hconj_back : mk [(l.1, !l.2)] * y * (mk [(l.1, !l.2)])⁻¹ = x := by
      rw [← SignedGen.bar_mk, mk_singleton_bar]
      dsimp only [y]
      group
    rw [hconj_back] at hback
    have himg := congrArg ((Prod.map (mk [l] * ·) id) '' ·) hback
    rw [set_image_prodMap_leftMul_comp, ← SignedGen.bar_mk, mk_singleton_bar,
      mul_inv_cancel] at himg
    have hid : (Prod.map (fun z : FreeGroup ι ↦ (1 : FreeGroup ι) * z) (id : ι → ι)) = id := by
      ext ⟨g, i⟩ <;> simp
    rw [hid, Set.image_id] at himg
    exact himg.symm
  · exfalso
    have hne_nil : x.toWord ≠ [] := fun h ↦ hx_ne (toWord_eq_nil_iff.mp h)
    have hred : IsReduced ([l] ++ x.toWord ++ invRev [l]) :=
      IsReduced.singleton.append_append_invRev hx.isReduced hne_nil
        (by simpa using hhead) (by simpa [eq_comm] using hlast)
    have heq : (mk [l] * x * (mk [l])⁻¹).toWord = [l] ++ x.toWord ++ invRev [l] := by
      conv_lhs => rw [← mk_toWord (x := x), inv_mk, mul_mk, mul_mk]
      rw [toWord_mk, hred.reduce_eq]
    exact not_isCyclicallyReduced_append_append_invRev (by simp) x.toWord (heq ▸ hy)

end ConjRawAxisHelpers

/-- If `x` and `y` are cyclically reduced and `u * x * u⁻¹ = y`, then `rawAxis y` is the left
translate of `rawAxis x` by `u`. -/
theorem rawAxis_conj_of_isCyclicallyReduced {ι : Type*} [DecidableEq ι]
    {u x y : FreeGroup ι}
    (hx : IsCyclicallyReduced x.toWord) (hy : IsCyclicallyReduced y.toWord)
    (h : u * x * u⁻¹ = y) :
    rawAxis y = (Prod.map (u * ·) id) '' rawAxis x := by
  suffices ∀ (n : ℕ) (w : List (ι × Bool)) (x : FreeGroup ι),
      w.length = n → IsReduced w → IsCyclicallyReduced x.toWord →
      IsCyclicallyReduced (mk w * x * (mk w)⁻¹).toWord →
      rawAxis (mk w * x * (mk w)⁻¹) = (Prod.map (mk w * ·) id) '' rawAxis x by
    have hres := this u.toWord.length u.toWord x rfl isReduced_toWord hx
      (by simpa [mk_toWord, h] using hy)
    simpa [mk_toWord, h] using hres
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w x hlen hw hx hyw
    rcases w.eq_nil_or_concat' with rfl | ⟨w₁, l, rfl⟩
    · simp only [← one_eq_mk, one_mul, inv_one, mul_one]
      ext ⟨g, i⟩
      simp
    have hw₁ : IsReduced w₁ := hw.infix ⟨[], [l], by simp⟩
    have hassoc : mk (w₁ ++ [l]) * x * (mk (w₁ ++ [l]))⁻¹ =
        mk w₁ * (mk [l] * x * (mk [l])⁻¹) * (mk w₁)⁻¹ := by
      rw [← mul_mk]
      group
    rw [hassoc] at hyw ⊢
    by_cases hx'_cyc : IsCyclicallyReduced (mk [l] * x * (mk [l])⁻¹).toWord
    · rw [ih w₁.length (by simp [← hlen]) w₁ (mk [l] * x * (mk [l])⁻¹) rfl hw₁ hx'_cyc hyw,
        rawAxis_conj_letter hx hx'_cyc, set_image_prodMap_leftMul_comp, ← mul_mk]
    · rcases w₁.eq_nil_or_concat' with rfl | ⟨w₂, l', rfl⟩
      · exfalso
        simp only [← one_eq_mk, one_mul, inv_one, mul_one] at hyw
        exact hx'_cyc hyw
      have hw₂ : IsReduced w₂ := hw₁.infix ⟨[], [l'], by simp⟩
      by_cases hcancel : l' = (l.1, !l.2)
      · subst hcancel
        have hmk_cancel : mk (w₂ ++ [(l.1, !l.2)] ++ [l]) = mk w₂ := by
          rw [← mul_mk, ← mul_mk, ← inv_mk_singleton, mul_assoc, inv_mul_cancel, mul_one]
        have hconj_eq :
            mk (w₂ ++ [(l.1, !l.2)]) * (mk [l] * x * (mk [l])⁻¹) *
              (mk (w₂ ++ [(l.1, !l.2)]))⁻¹ = mk w₂ * x * (mk w₂)⁻¹ := by
          rw [← hassoc, hmk_cancel]
        rw [hconj_eq] at hyw ⊢
        rw [ih w₂.length (by simp [← hlen]) w₂ x rfl hw₂ hx hyw]
        congr 1
        funext ⟨g, i⟩
        simp [← hmk_cancel]
      · exfalso
        rcases eq_or_ne x 1 with rfl | hx_ne
        · apply hx'_cyc
          have h1 : mk [l] * (1 : FreeGroup ι) * (mk [l])⁻¹ = 1 := by
            rw [mul_one, mul_inv_cancel]
          rw [h1, toWord_one, isCyclicallyReduced_iff_head_getLast]
          exact ⟨IsReduced.nil, by simp⟩
        have hne_nil : x.toWord ≠ [] := fun h ↦ hx_ne (toWord_eq_nil_iff.mp h)
        have hred_all :
            IsReduced ((w₂ ++ [l'] ++ [l]) ++ x.toWord ++ invRev (w₂ ++ [l'] ++ [l])) := by
          refine hw.append_append_invRev hx.isReduced hne_nil ?_ ?_
          · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.mem_def, Option.some.injEq]
            rintro _ rfl hhead
            apply hx'_cyc
            obtain ⟨tl, htl⟩ := List.head?_eq_some_iff.mp hhead
            have hy_eq : mk [l] * x * (mk [l])⁻¹ = mk (tl ++ [(l.1, !l.2)]) := by
              have hx_eq2 : x = (mk [l])⁻¹ * mk tl := by
                rw [← mk_toWord (x := x), htl, ← List.singleton_append, ← mul_mk, inv_mk_singleton]
              have hbar : (mk [l])⁻¹ = mk [(l.1, !l.2)] := by
                rw [← mk_singleton_bar, SignedGen.bar_mk]
              rw [hx_eq2, ← mul_assoc (mk [l]), mul_inv_cancel, one_mul, hbar, mul_mk]
            have hrot : ((l.1, !l.2) :: tl) ~r (tl ++ [(l.1, !l.2)]) :=
              (List.isRotated_concat _ _).symm
            have hcyc2 : IsCyclicallyReduced (tl ++ [(l.1, !l.2)]) :=
              hrot.isCyclicallyReduced_iff.mp (htl ▸ hx)
            rw [hy_eq, toWord_mk, hcyc2.isReduced.reduce_eq]
            exact hcyc2
          · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
              Option.mem_def, Option.some.injEq]
            rintro _ rfl hlast
            apply hx'_cyc
            obtain ⟨u₀, hu₀⟩ := List.getLast?_eq_some_iff.mp hlast
            have hy_eq : mk [l] * x * (mk [l])⁻¹ = mk (l :: u₀) := by
              have hx_eq : x = mk u₀ * mk [l] := by rw [← mk_toWord (x := x), hu₀, mul_mk]
              rw [hx_eq, mul_assoc, mul_inv_cancel_right, mul_mk, List.singleton_append]
            have hrot : (u₀ ++ [l]) ~r (l :: u₀) := List.isRotated_concat l u₀
            have hcyc2 : IsCyclicallyReduced (l :: u₀) :=
              hrot.isCyclicallyReduced_iff.mp (hu₀ ▸ hx)
            rw [hy_eq, toWord_mk, hcyc2.isReduced.reduce_eq]
            exact hcyc2
        have hyw_eq : (mk (w₂ ++ [l']) * (mk [l] * x * (mk [l])⁻¹) * (mk (w₂ ++ [l']))⁻¹).toWord =
            (w₂ ++ [l'] ++ [l]) ++ x.toWord ++ invRev (w₂ ++ [l'] ++ [l]) := by
          rw [← hassoc]
          conv_lhs => rw [← mk_toWord (x := x), inv_mk, mul_mk, mul_mk]
          rw [toWord_mk, hred_all.reduce_eq]
        exact not_isCyclicallyReduced_append_append_invRev (by simp) x.toWord (hyw_eq ▸ hyw)

/-- For `x ≠ 1`, `axisEdges x` is the left translate of `rawAxis (mk (reduceCyclically x.toWord))`
by `mk (reduceCyclically.conjugator x.toWord)`. -/
theorem axisEdges_eq_image_rawAxis_reduceCyclically {ι : Type*} [DecidableEq ι]
    {x : FreeGroup ι} (hx : x ≠ 1) :
    axisEdges x =
      (Prod.map (mk (reduceCyclically.conjugator x.toWord) * ·) id) ''
        rawAxis (mk (reduceCyclically x.toWord)) := by
  rw [axisEdges_eq_of_decidableEq]
  simp only [hx, ↓reduceIte]
  ext e
  simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Set.mem_image, rawAxis_def,
    Prod.exists, Prod.map_apply, id_eq, mul_assoc]
  refine ⟨fun ⟨n, a, b, h1, h2⟩ ↦ ⟨mk (reduceCyclically x.toWord) ^ n * a, b,
    ⟨n, a, b, h1, rfl⟩, h2⟩, ?_⟩
  rintro ⟨_, _, ⟨n, a, b, h1, h2⟩, h3⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  exact ⟨n, a, b, h1, h3⟩

/-- The hyperbolic axis of the identity element is empty. -/
@[simp, grind =]
theorem axisEdges_one {ι : Type*} : axisEdges (1 : FreeGroup ι) = ∅ := by
  classical
  rw [axisEdges_eq_of_decidableEq]
  simp

/-- For a cyclically reduced element `x : FreeGroup ι`, its hyperbolic axis is the bi-infinite
union of `x ^ n`-translates of `geodesicEdges x` (and `∅` if `x = 1`). -/
theorem axisEdges_of_isCyclicallyReduced {ι : Type*} [DecidableEq ι] {x : FreeGroup ι}
    (hx : IsCyclicallyReduced x.toWord) :
    axisEdges x = if x = 1 then ∅ else
      ⋃ n : ℤ, ((geodesicEdges x).image (Prod.map (x ^ n * ·) id) : Set (FreeGroup ι × ι)) := by
  rw [axisEdges_eq_of_decidableEq]
  split_ifs with hx1
  · rfl
  · have hconj : reduceCyclically.conjugator x.toWord = [] := by
      have h1 := reduceCyclically.conj_conjugator_reduceCyclically x.toWord
      have hlen := congrArg List.length h1
      simp only [List.length_append, invRev_length] at hlen
      have hcn : (reduceCyclically x.toWord).length = x.toWord.length := by
        simpa [cyclicNorm_eq_length_reduceCyclically, norm] using
          cyclicNorm_mk_of_isCyclicallyReduced hx
      exact List.length_eq_zero_iff.mp (by omega)
    have hred : reduceCyclically x.toWord = x.toWord := by
      have h1 := reduceCyclically.conj_conjugator_reduceCyclically x.toWord
      rw [hconj, List.nil_append, show invRev [] = [] from rfl, List.append_nil] at h1
      exact h1
    simp [hconj, hred, ← one_eq_mk, mk_toWord]

/-- Conjugating `x` by `g` translates the hyperbolic axis of `x` on the left by `g`. -/
theorem axisEdges_conj {ι : Type*} (g x : FreeGroup ι) :
    axisEdges (g * x * g⁻¹) = (Prod.map (g * ·) id) '' axisEdges x := by
  classical
  rcases eq_or_ne x 1 with rfl | hx_ne
  · simp
  have hgx_ne : g * x * g⁻¹ ≠ 1 := by
    intro h
    apply hx_ne
    have := congrArg (fun z ↦ g⁻¹ * z * g) h
    simpa [mul_assoc] using this
  let c := mk (reduceCyclically.conjugator x.toWord)
  let x₀ := mk (reduceCyclically x.toWord)
  let d := mk (reduceCyclically.conjugator (g * x * g⁻¹).toWord)
  let y₀ := mk (reduceCyclically (g * x * g⁻¹).toWord)
  have hconj_x : c * x₀ * c⁻¹ = x := by
    dsimp only [c, x₀]
    rw [inv_mk, mul_mk, mul_mk, reduceCyclically.conj_conjugator_reduceCyclically, mk_toWord]
  have hconj_y : d * y₀ * d⁻¹ = g * x * g⁻¹ := by
    dsimp only [d, y₀]
    rw [inv_mk, mul_mk, mul_mk, reduceCyclically.conj_conjugator_reduceCyclically, mk_toWord]
  have hrel : (d⁻¹ * g * c) * x₀ * (d⁻¹ * g * c)⁻¹ = y₀ := by
    have h1 : (g * c) * x₀ * (g * c)⁻¹ = d * y₀ * d⁻¹ := by
      rw [hconj_y, ← hconj_x]
      group
    have h2 := congrArg (fun z ↦ d⁻¹ * z * d) h1
    simpa [mul_assoc] using h2
  rw [axisEdges_eq_image_rawAxis_reduceCyclically hgx_ne,
    axisEdges_eq_image_rawAxis_reduceCyclically hx_ne]
  change (Prod.map (d * ·) id) '' rawAxis y₀ =
    (Prod.map (g * ·) id) '' ((Prod.map (c * ·) id) '' rawAxis x₀)
  rw [rawAxis_conj_of_isCyclicallyReduced (isCyclicallyReduced_mk_reduceCyclically x)
      (isCyclicallyReduced_mk_reduceCyclically (g * x * g⁻¹)) hrel,
    set_image_prodMap_leftMul_comp, set_image_prodMap_leftMul_comp]
  congr 1
  funext ⟨z, i⟩
  simp [mul_assoc]

/-- Inversion preserves the hyperbolic axis of any element in `FreeGroup ι`. -/
@[simp, grind =]
theorem axisEdges_inv {ι : Type*} (x : FreeGroup ι) :
    axisEdges x⁻¹ = axisEdges x := by
  classical
  rcases eq_or_ne x 1 with rfl | hx_ne
  · simp
  set c := mk (reduceCyclically.conjugator x.toWord)
  set x₀ := mk (reduceCyclically x.toWord)
  have hconj_x : c * x₀ * c⁻¹ = x := by
    rw [inv_mk, mul_mk, mul_mk, reduceCyclically.conj_conjugator_reduceCyclically, mk_toWord]
  have hxinv : x⁻¹ = c * x₀⁻¹ * c⁻¹ := by
    conv_lhs => rw [← hconj_x]
    group
  have hx₀_cyc := isCyclicallyReduced_mk_reduceCyclically x
  have hx₀inv_cyc : IsCyclicallyReduced x₀⁻¹.toWord := by
    rw [toWord_inv]
    exact isCyclicallyReduced_invRev hx₀_cyc
  have hx₀_ne : x₀ ≠ 1 := mk_reduceCyclically_ne_one_iff.mpr hx_ne
  have hx₀inv_ne : x₀⁻¹ ≠ 1 := inv_ne_one.mpr hx₀_ne
  rw [hxinv, axisEdges_conj, axisEdges_of_isCyclicallyReduced hx₀inv_cyc,
    axisEdges_eq_image_rawAxis_reduceCyclically hx_ne, ← rawAxis_def, rawAxis_inv]
  simp only [hx₀inv_ne, ↓reduceIte]
  dsimp only [c, x₀]

/-- Nonzero integer powers preserve the hyperbolic axis of any element in `FreeGroup ι`. -/
theorem axisEdges_zpow {ι : Type*} {x : FreeGroup ι} {k : ℤ} (hk : k ≠ 0) :
    axisEdges (x ^ k) = axisEdges x := by
  classical
  rcases eq_or_ne x 1 with rfl | hx_ne
  · simp
  set c := mk (reduceCyclically.conjugator x.toWord)
  set x₀ := mk (reduceCyclically x.toWord)
  have hconj_x : c * x₀ * c⁻¹ = x := by
    rw [inv_mk, mul_mk, mul_mk, reduceCyclically.conj_conjugator_reduceCyclically, mk_toWord]
  have hxzpow : x ^ k = c * x₀ ^ k * c⁻¹ := by
    conv_lhs => rw [← hconj_x]
    rw [conj_zpow]
  have hx₀_cyc := isCyclicallyReduced_mk_reduceCyclically x
  have hx₀_ne : x₀ ≠ 1 := mk_reduceCyclically_ne_one_iff.mpr hx_ne
  have hx₀k_ne : x₀ ^ k ≠ 1 := zpow_ne_one_of_isCyclicallyReduced hx₀_cyc hx₀_ne hk
  have hx₀k_cyc : IsCyclicallyReduced (x₀ ^ k).toWord := by
    cases k with
    | ofNat n =>
      change IsCyclicallyReduced (x₀ ^ (n : ℤ)).toWord
      rw [zpow_natCast, toWord_pow, (hx₀_cyc.flatten_replicate n).isReduced.reduce_eq]
      exact hx₀_cyc.flatten_replicate n
    | negSucc n =>
      rw [zpow_negSucc, toWord_inv, toWord_pow,
        (hx₀_cyc.flatten_replicate (n + 1)).isReduced.reduce_eq]
      exact isCyclicallyReduced_invRev (hx₀_cyc.flatten_replicate (n + 1))
  rw [hxzpow, axisEdges_conj, axisEdges_of_isCyclicallyReduced hx₀k_cyc,
    axisEdges_eq_image_rawAxis_reduceCyclically hx_ne, ← rawAxis_def, rawAxis_zpow hx₀_cyc hk]
  simp only [hx₀k_ne, ↓reduceIte]
  dsimp only [c, x₀]

end FreeGroup

namespace FreeGroupBasis

/-- The hyperbolic axis of `1 : G` with respect to any free basis `b` is empty. -/
@[simp, grind =]
theorem axisEdges_one {G : Type*} [Group G] {ι : Type*} (b : FreeGroupBasis ι G) :
    b.axisEdges 1 = ∅ := by
  simp [axisEdges_def]

/-- For an element `a : G` that is cyclically reduced with respect to `b`, `b.axisEdges a` is the
bi-infinite union of `(b.repr a) ^ n`-translates of `FreeGroup.geodesicEdges (b.repr a)`. -/
theorem axisEdges_of_isCyclicallyReduced {G : Type*} [Group G] {ι : Type*} [DecidableEq ι]
    (b : FreeGroupBasis ι G) {a : G} (ha : b.IsCyclicallyReduced a) :
    b.axisEdges a = if b.repr a = 1 then ∅ else
      ⋃ n : ℤ, ((FreeGroup.geodesicEdges (b.repr a)).image
        (Prod.map ((b.repr a) ^ n * ·) id) : Set (FreeGroup ι × ι)) := by
  rw [axisEdges_def,
    FreeGroup.axisEdges_of_isCyclicallyReduced (b.isCyclicallyReduced_iff_toWord.mp ha)]

/-- Conjugating `a` by `g` translates `b.axisEdges a` on the left by `b.repr g`. -/
theorem axisEdges_conj {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (g a : G) :
    b.axisEdges (g * a * g⁻¹) = (Prod.map (b.repr g * ·) id) '' b.axisEdges a := by
  simp [axisEdges_def, FreeGroup.axisEdges_conj]

/-- Inversion preserves `b.axisEdges`. -/
@[simp, grind =]
theorem axisEdges_inv {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (a : G) :
    b.axisEdges a⁻¹ = b.axisEdges a := by
  simp [axisEdges_def]

/-- Nonzero integer powers preserve `b.axisEdges`. -/
theorem axisEdges_zpow {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) {a : G} {k : ℤ} (hk : k ≠ 0) :
    b.axisEdges (a ^ k) = b.axisEdges a := by
  simp [axisEdges_def, FreeGroup.axisEdges_zpow hk]

/-- Symmetry of axis intersection length. -/
theorem axisInterLength_comm {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) (a w : G) :
    b.axisInterLength a w = b.axisInterLength w a := by
  simp [axisInterLength_def, Set.inter_comm]

/-- Any nontrivial element `a ≠ 1` has infinite self-intersection length `⊤`. -/
theorem axisInterLength_self_of_ne_one {G : Type*} [Group G] {ι : Type*}
    (b : FreeGroupBasis ι G) {a : G} (ha : a ≠ 1) :
    b.axisInterLength a a = ⊤ := by
  classical
  rw [axisInterLength_def, Set.inter_self, Set.encard_eq_top_iff]
  have hxa : b.repr a ≠ 1 := by simpa using ha
  set x := b.repr a
  set c := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator x.toWord)
  set x₀ := FreeGroup.mk (FreeGroup.reduceCyclically x.toWord)
  have hx₀_cyc : FreeGroup.IsCyclicallyReduced x₀.toWord := by
    have hcyc :=
      FreeGroup.reduceCyclically.isCyclicallyReduced (FreeGroup.isReduced_toWord (x := x))
    rw [FreeGroup.toWord_mk, hcyc.isReduced.reduce_eq]
    exact hcyc
  have hred0 : FreeGroup.IsReduced (FreeGroup.reduceCyclically x.toWord) :=
    (FreeGroup.reduceCyclically.isCyclicallyReduced (FreeGroup.isReduced_toWord (x := x))).isReduced
  have hx₀_ne : x₀ ≠ 1 := by
    rw [ne_eq, ← FreeGroup.toWord_eq_nil_iff, FreeGroup.toWord_mk,
      hred0.reduce_eq, FreeGroup.reduceCyclically_toWord_eq_nil_iff]
    exact hxa
  have hcard_pos : 0 < (FreeGroup.geodesicEdges x₀).card := by
    rw [FreeGroup.card_geodesicEdges, FreeGroup.norm, List.length_pos_iff]
    exact mt FreeGroup.toWord_eq_nil_iff.mp hx₀_ne
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hcard_pos
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℤ ↦ Prod.map (c * x₀ ^ n * ·) id e₀) ?_ ?_
  · intro n₁ n₂ h
    have h1 : c * x₀ ^ n₁ * e₀.1 = c * x₀ ^ n₂ * e₀.1 := congrArg Prod.fst h
    have h2 : x₀ ^ n₁ = x₀ ^ n₂ := mul_left_cancel (mul_right_cancel h1)
    by_contra hne
    have hdiff : x₀ ^ (n₁ - n₂) = 1 := by
      rw [zpow_sub, h2, mul_inv_cancel]
    exact FreeGroup.zpow_ne_one_of_isCyclicallyReduced hx₀_cyc hx₀_ne
      (sub_ne_zero.mpr hne) hdiff
  · intro n
    rw [axisEdges_def, FreeGroup.axisEdges_eq_of_decidableEq]
    simp only [show b.repr a ≠ 1 from hxa, ↓reduceIte]
    exact Set.mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩)⟩

end FreeGroupBasis

/-! ### Integer Axis Parameterization and Order-Convexity -/

namespace FreeGroup

section ParamHelpers

/-- Membership characterization of `geodesicEdges x` via reduced-word prefixes. -/
theorem mem_geodesicEdges_iff_exists_idx {ι : Type*} [DecidableEq ι]
    (x : FreeGroup ι) (e : FreeGroup ι × ι) :
    e ∈ geodesicEdges x ↔
      ∃ (j : ℕ) (hj : j < x.toWord.length),
        e = cayleyLetterEdge (mk (x.toWord.take j)) (x.toWord[j]'hj) := by
  induction x using induction_on_reduced with
  | one =>
    simp [geodesicEdges_one, toWord_one]
  | mul_mk_singleton g l hw ih =>
    have hn : norm (g * mk [l]) = norm g + 1 := by simp [norm, hw]
    rw [geodesicEdges_mul_mk_singleton_of_norm hn, Finset.mem_insert, ih]
    simp only [hw, List.length_append, List.length_singleton]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · refine ⟨g.toWord.length, Nat.lt_succ_self _, ?_⟩
        simp [mk_toWord]
      · refine ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
        rw [List.take_append_of_le_length (Nat.le_of_lt hj), List.getElem_append_left hj]
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · right
        refine ⟨j, hlt, ?_⟩
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.getElem_append_left hlt]
      · left
        simp [mk_toWord]

private def axisQuot {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) (t : ℤ) : ℤ :=
  t / (x.toWord.length : ℤ)

private def axisRem {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) (t : ℤ) : ℕ :=
  (t % (x.toWord.length : ℤ)).toNat

private lemma axisRem_lt {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1) (t : ℤ) :
    axisRem x t < x.toWord.length := by
  have hlen : 0 < x.toWord.length := List.length_pos_iff.mpr (mt toWord_eq_nil_iff.mp hx)
  have hm_pos : (0 : ℤ) < (x.toWord.length : ℤ) := Nat.cast_pos.mpr hlen
  have hlt : t % (x.toWord.length : ℤ) < (x.toWord.length : ℤ) := Int.emod_lt_of_pos t hm_pos
  have hnn : 0 ≤ t % (x.toWord.length : ℤ) := Int.emod_nonneg t (ne_of_gt hm_pos)
  dsimp only [axisRem]
  omega

private lemma axisQuot_mul_add_axisRem {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1)
    (t : ℤ) :
    axisQuot x t * (x.toWord.length : ℤ) + (axisRem x t : ℤ) = t := by
  have hlen : 0 < x.toWord.length := List.length_pos_iff.mpr (mt toWord_eq_nil_iff.mp hx)
  have hm_pos : (0 : ℤ) < (x.toWord.length : ℤ) := Nat.cast_pos.mpr hlen
  have hnn : 0 ≤ t % (x.toWord.length : ℤ) := Int.emod_nonneg t (ne_of_gt hm_pos)
  dsimp only [axisQuot, axisRem]
  rw [Int.toNat_of_nonneg hnn, mul_comm]
  exact Int.mul_ediv_add_emod t (x.toWord.length : ℤ)

end ParamHelpers

/-- The `t`-th vertex (`t : ℤ`) along the bi-infinite periodic axis of `x : FreeGroup ι`, obtained
by advancing `t` steps along the reduced word of `x` from `1`. -/
def axisVertex {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) (t : ℤ) : FreeGroup ι :=
  x ^ (t / (x.toWord.length : ℤ)) * mk (x.toWord.take (t % (x.toWord.length : ℤ)).toNat)

/-- Definitional unfolding of `FreeGroup.axisVertex`. -/
theorem axisVertex_def {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) (t : ℤ) :
    axisVertex x t =
      x ^ (t / (x.toWord.length : ℤ)) * mk (x.toWord.take (t % (x.toWord.length : ℤ)).toNat) := by
  rfl

/-- The `t`-th signed letter (`t : ℤ`) along the periodic reduced word of `x ≠ 1`. -/
def axisLetter {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1) (t : ℤ) :
    ι × Bool :=
  x.toWord[(t % (x.toWord.length : ℤ)).toNat]'(by exact axisRem_lt hx t)

/-- Definitional unfolding of `FreeGroup.axisLetter`. -/
theorem axisLetter_def {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1) (t : ℤ) :
    axisLetter hx t =
      x.toWord[(t % (x.toWord.length : ℤ)).toNat]'(by exact axisRem_lt hx t) := by
  rfl

/-- The `t`-th directed Cayley tree edge (`t : ℤ`) along the periodic axis of `x ≠ 1`. -/
def axisEdge {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1) (t : ℤ) :
    FreeGroup ι × ι :=
  cayleyLetterEdge (axisVertex x t) (axisLetter hx t)

/-- Definitional unfolding of `FreeGroup.axisEdge`. -/
theorem axisEdge_def {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1) (t : ℤ) :
    axisEdge hx t = cayleyLetterEdge (axisVertex x t) (axisLetter hx t) := by
  rfl

/-- The length-`d` subword of `FreeGroup.axisLetter hx` starting at integer position `t : ℤ`. -/
def axisSeg {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1) (t : ℤ) (d : ℕ) :
    List (ι × Bool) :=
  List.ofFn fun i : Fin d ↦ axisLetter hx (t + (i : ℤ))

/-- Definitional unfolding of `FreeGroup.axisSeg`. -/
theorem axisSeg_def {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1) (t : ℤ) (d : ℕ) :
    axisSeg hx t d = List.ofFn fun i : Fin d ↦ axisLetter hx (t + (i : ℤ)) := by
  rfl

/-- Advancing one step along the integer parameterization multiplies `axisVertex x t` on the right
by `mk [axisLetter hx t]`. -/
theorem axisVertex_add_one {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1)
    (t : ℤ) :
    axisVertex x (t + 1) = axisVertex x t * mk [axisLetter hx t] := by
  have hm : 0 < x.toWord.length := List.length_pos_iff.mpr (mt toWord_eq_nil_iff.mp hx)
  have hm_pos : (0 : ℤ) < (x.toWord.length : ℤ) := Nat.cast_pos.mpr hm
  have hr_lt : axisRem x t < x.toWord.length := axisRem_lt hx t
  have ht_eq : t + 1 =
      (x.toWord.length : ℤ) * axisQuot x t + ((axisRem x t + 1 : ℕ) : ℤ) := by
    have h0 := axisQuot_mul_add_axisRem hx t
    rw [mul_comm (x.toWord.length : ℤ)]
    omega
  by_cases hstep : axisRem x t + 1 < x.toWord.length
  · have hq : axisQuot x (t + 1) = axisQuot x t := by
      change (t + 1) / (x.toWord.length : ℤ) = axisQuot x t
      rw [ht_eq, Int.mul_add_ediv_left _ _ (ne_of_gt hm_pos),
        Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hstep), add_zero]
    have hr : axisRem x (t + 1) = axisRem x t + 1 := by
      change ((t + 1) % (x.toWord.length : ℤ)).toNat = axisRem x t + 1
      rw [ht_eq, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hstep), Int.toNat_natCast]
    rw [axisVertex_def, axisVertex_def, axisLetter_def]
    change x ^ axisQuot x (t + 1) * mk (x.toWord.take (axisRem x (t + 1))) =
      x ^ axisQuot x t * mk (x.toWord.take (axisRem x t)) * mk [x.toWord[axisRem x t]'hr_lt]
    rw [hq, hr, List.take_add_one, List.getElem?_eq_getElem hr_lt, Option.toList_some,
      ← mul_mk, mul_assoc]
  · have hrm : axisRem x t + 1 = x.toWord.length := by omega
    have ht_eq' : t + 1 = (x.toWord.length : ℤ) * (axisQuot x t + 1) + 0 := by
      rw [ht_eq, hrm]; ring
    have hq : axisQuot x (t + 1) = axisQuot x t + 1 := by
      change (t + 1) / (x.toWord.length : ℤ) = axisQuot x t + 1
      rw [ht_eq', Int.mul_add_ediv_left _ _ (ne_of_gt hm_pos)]
      simp [axisQuot]
    have hr : axisRem x (t + 1) = 0 := by
      change ((t + 1) % (x.toWord.length : ℤ)).toNat = 0
      rw [ht_eq', Int.mul_add_emod_self_left]
      simp
    have htake : x.toWord.take (axisRem x t) ++ [axisLetter hx t] = x.toWord := by
      rw [axisLetter_def]
      change x.toWord.take (axisRem x t) ++ [x.toWord[axisRem x t]'hr_lt] = x.toWord
      rw [← Option.toList_some, ← List.getElem?_eq_getElem hr_lt, ← List.take_add_one, hrm,
        List.take_length]
    rw [axisVertex_def, axisVertex_def]
    change x ^ axisQuot x (t + 1) * mk (x.toWord.take (axisRem x (t + 1))) =
      x ^ axisQuot x t * mk (x.toWord.take (axisRem x t)) * mk [axisLetter hx t]
    rw [hq, hr, List.take_zero, ← one_eq_mk, mul_one, mul_assoc, mul_mk, htake, mk_toWord,
      zpow_add_one]

/-- Advancing `d : ℕ` steps along the integer parameterization multiplies `axisVertex x t` on the
right by `mk (axisSeg hx t d)`. -/
theorem axisVertex_add_nat {ι : Type*} [DecidableEq ι] {x : FreeGroup ι} (hx : x ≠ 1)
    (t : ℤ) (d : ℕ) :
    axisVertex x (t + (d : ℤ)) = axisVertex x t * mk (axisSeg hx t d) := by
  induction d with
  | zero => simp [axisSeg_def, ← one_eq_mk]
  | succ d ih =>
    have hstep : t + ((d + 1 : ℕ) : ℤ) = (t + (d : ℤ)) + 1 := by omega
    rw [hstep, axisVertex_add_one hx, ih]
    conv_rhs => rw [axisSeg_def, List.ofFn_succ']
    rw [List.concat_eq_append, ← mul_mk, ← mul_assoc]
    rfl

/-- Consecutive letters along the periodic axis of a nontrivial cyclically reduced element do not
form a cancelling inverse pair. -/
theorem not_bar_axisLetter_add_one {ι : Type*} [DecidableEq ι] {x : FreeGroup ι}
    (hx : IsCyclicallyReduced x.toWord) (hx_ne : x ≠ 1) (t : ℤ) :
    axisLetter hx_ne (t + 1) ≠ SignedGen.bar (axisLetter hx_ne t) := by
  have hm : 0 < x.toWord.length := List.length_pos_iff.mpr (mt toWord_eq_nil_iff.mp hx_ne)
  have hm_pos : (0 : ℤ) < (x.toWord.length : ℤ) := Nat.cast_pos.mpr hm
  have hr_lt : axisRem x t < x.toWord.length := axisRem_lt hx_ne t
  have ht_eq : t + 1 =
      (x.toWord.length : ℤ) * axisQuot x t + ((axisRem x t + 1 : ℕ) : ℤ) := by
    have h0 := axisQuot_mul_add_axisRem hx_ne t
    rw [mul_comm (x.toWord.length : ℤ)]
    omega
  by_cases hstep : axisRem x t + 1 < x.toWord.length
  · have hr : axisRem x (t + 1) = axisRem x t + 1 := by
      change ((t + 1) % (x.toWord.length : ℤ)).toNat = axisRem x t + 1
      rw [ht_eq, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hstep), Int.toNat_natCast]
    rw [axisLetter_def, axisLetter_def]
    change x.toWord[axisRem x (t + 1)]'(axisRem_lt hx_ne (t + 1)) ≠
      SignedGen.bar (x.toWord[axisRem x t]'hr_lt)
    simp only [hr]
    have hchain := List.isChain_iff_getElem.mp hx.isReduced (axisRem x t) hstep
    intro hbar
    have h1 : x.toWord[axisRem x t].1 = x.toWord[axisRem x t + 1].1 := by simp [hbar]
    have h2 := hchain h1
    rw [hbar] at h2
    rcases x.toWord[axisRem x t] with ⟨_, _ | _⟩ <;> simp at h2
  · have hrm : axisRem x t + 1 = x.toWord.length := by omega
    have ht_eq' : t + 1 = (x.toWord.length : ℤ) * (axisQuot x t + 1) + 0 := by
      rw [ht_eq, hrm]; ring
    have hr : axisRem x (t + 1) = 0 := by
      change ((t + 1) % (x.toWord.length : ℤ)).toNat = 0
      rw [ht_eq', Int.mul_add_emod_self_left]
      simp
    rw [axisLetter_def, axisLetter_def]
    change x.toWord[axisRem x (t + 1)]'(axisRem_lt hx_ne (t + 1)) ≠
      SignedGen.bar (x.toWord[axisRem x t]'hr_lt)
    simp only [hr]
    have hlast : x.toWord.getLast? = some (x.toWord[axisRem x t]'hr_lt) := by
      rw [List.getLast?_eq_getElem?]
      have hidx : x.toWord.length - 1 = axisRem x t := by omega
      simp [hidx]
    have hhead : x.toWord.head? = some (x.toWord[0]'hm) := by
      rw [List.head?_eq_getElem?]
      simp [hm]
    have hcyc := hx.2 _ hlast _ hhead
    intro hbar
    have h1 : x.toWord[axisRem x t].1 = x.toWord[0].1 := by simp [hbar]
    have h2 := hcyc h1
    rw [hbar] at h2
    rcases x.toWord[axisRem x t] with ⟨_, _ | _⟩ <;> simp at h2

/-- Every finite subsegment `FreeGroup.axisSeg hx_ne t d` along a nontrivial cyclically reduced
axis is a reduced word. -/
theorem isReduced_axisSeg {ι : Type*} [DecidableEq ι] {x : FreeGroup ι}
    (hx : IsCyclicallyReduced x.toWord) (hx_ne : x ≠ 1) (t : ℤ) (d : ℕ) :
    IsReduced (axisSeg hx_ne t d) := by
  rw [IsReduced, List.isChain_iff_getElem]
  intro i hi
  simp only [axisSeg_def, List.length_ofFn] at hi
  simp only [axisSeg_def, List.getElem_ofFn]
  have hstep : t + ((i + 1 : ℕ) : ℤ) = (t + (i : ℤ)) + 1 := by omega
  rw [hstep]
  have hne := not_bar_axisLetter_add_one hx hx_ne (t + (i : ℤ))
  intro h1
  by_contra h2
  apply hne
  ext
  · exact h1.symm
  · rw [SignedGen.bar_snd]
    rcases hb1 : (axisLetter hx_ne (t + (i : ℤ))).2 with _ | _ <;>
      rcases hb2 : (axisLetter hx_ne ((t + (i : ℤ)) + 1)).2 with _ | _ <;>
      simp_all

/-- For a nontrivial cyclically reduced element `x`, the vertex parameterization
`FreeGroup.axisVertex x : ℤ → FreeGroup ι` is injective. -/
theorem axisVertex_injective {ι : Type*} [DecidableEq ι] {x : FreeGroup ι}
    (hx : IsCyclicallyReduced x.toWord) (hx_ne : x ≠ 1) :
    Function.Injective (axisVertex x) := by
  intro t₁ t₂ h
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exfalso
    set d : ℕ := (t₂ - t₁).toNat
    have hd_pos : 0 < d := by omega
    have ht₂ : t₂ = t₁ + (d : ℤ) := by omega
    have hnorm : norm ((axisVertex x t₁)⁻¹ * axisVertex x (t₁ + (d : ℤ))) = d := by
      rw [axisVertex_add_nat hx_ne t₁ d, inv_mul_cancel_left, norm, toWord_mk,
        (isReduced_axisSeg hx hx_ne t₁ d).reduce_eq, axisSeg_def, List.length_ofFn]
    rw [← ht₂, h, inv_mul_cancel, norm_one] at hnorm
    omega
  · rfl
  · exfalso
    set d : ℕ := (t₁ - t₂).toNat
    have hd_pos : 0 < d := by omega
    have ht₁ : t₁ = t₂ + (d : ℤ) := by omega
    have hnorm : norm ((axisVertex x t₂)⁻¹ * axisVertex x (t₂ + (d : ℤ))) = d := by
      rw [axisVertex_add_nat hx_ne t₂ d, inv_mul_cancel_left, norm, toWord_mk,
        (isReduced_axisSeg hx hx_ne t₂ d).reduce_eq, axisSeg_def, List.length_ofFn]
    rw [← ht₁, h, inv_mul_cancel, norm_one] at hnorm
    omega

/-- The image of `FreeGroup.axisEdge hx_ne : ℤ → FreeGroup ι × ι` is `FreeGroup.rawAxis x`. -/
theorem range_axisEdge_eq_rawAxis {ι : Type*} [DecidableEq ι] {x : FreeGroup ι}
    (hx_ne : x ≠ 1) :
    Set.range (axisEdge hx_ne) = rawAxis x := by
  have hm : 0 < x.toWord.length := List.length_pos_iff.mpr (mt toWord_eq_nil_iff.mp hx_ne)
  have hm_pos : (0 : ℤ) < (x.toWord.length : ℤ) := Nat.cast_pos.mpr hm
  ext e
  simp only [Set.mem_range, rawAxis_def, Set.mem_iUnion, Finset.mem_coe,
    mem_geodesicEdges_iff_exists_idx, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    refine ⟨axisQuot x t, cayleyLetterEdge (mk (x.toWord.take (axisRem x t)))
      (x.toWord[axisRem x t]'(axisRem_lt hx_ne t)),
      ⟨axisRem x t, axisRem_lt hx_ne t, rfl⟩, ?_⟩
    rw [axisEdge_def, axisVertex_def, axisLetter_def, cayleyLetterEdge_leftMul]
    rfl
  · rintro ⟨q, _, ⟨j, hj, rfl⟩, rfl⟩
    refine ⟨(x.toWord.length : ℤ) * q + (j : ℤ), ?_⟩
    have hq : axisQuot x ((x.toWord.length : ℤ) * q + (j : ℤ)) = q := by
      dsimp only [axisQuot]
      rw [Int.mul_add_ediv_left _ _ (ne_of_gt hm_pos),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    have hr : axisRem x ((x.toWord.length : ℤ) * q + (j : ℤ)) = j := by
      dsimp only [axisRem]
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    rw [axisEdge_def, axisVertex_def, axisLetter_def]
    change cayleyLetterEdge (x ^ axisQuot x ((x.toWord.length : ℤ) * q + (j : ℤ)) *
      mk (x.toWord.take (axisRem x ((x.toWord.length : ℤ) * q + (j : ℤ)))))
      (x.toWord[axisRem x ((x.toWord.length : ℤ) * q + (j : ℤ))]'(axisRem_lt hx_ne _)) = _
    simp only [hq, hr, cayleyLetterEdge_leftMul]

/-- For a nontrivial cyclically reduced element `x`, the edge parameterization
`FreeGroup.axisEdge hx_ne : ℤ → FreeGroup ι × ι` is injective. -/
theorem axisEdge_injective {ι : Type*} [DecidableEq ι] {x : FreeGroup ι}
    (hx : IsCyclicallyReduced x.toWord) (hx_ne : x ≠ 1) :
    Function.Injective (axisEdge hx_ne) := by
  intro t₁ t₂ h
  rw [axisEdge_def, axisEdge_def] at h
  rcases (cayleyLetterEdge_eq_iff _ _ _ _).mp h with ⟨hv, _⟩ | ⟨hv, hl⟩
  · exact axisVertex_injective hx hx_ne hv
  · exfalso
    rw [← axisVertex_add_one hx_ne t₂] at hv
    have ht : t₁ = t₂ + 1 := axisVertex_injective hx hx_ne hv
    subst ht
    exact not_bar_axisLetter_add_one hx hx_ne t₂ hl

section OrderConvexHelpers

private lemma geodesicEdges_mk_axisSeg {ι : Type*} [DecidableEq ι] {x : FreeGroup ι}
    (hx : IsCyclicallyReduced x.toWord) (hx_ne : x ≠ 1) (t : ℤ) (d : ℕ) :
    (geodesicEdges (mk (axisSeg hx_ne t d)) : Set (FreeGroup ι × ι)) =
      (Prod.map ((axisVertex x t)⁻¹ * ·) id) ''
        (axisEdge hx_ne '' {u : ℤ | t ≤ u ∧ u < t + (d : ℤ)}) := by
  induction d with
  | zero =>
    have hempty : {u : ℤ | t ≤ u ∧ u < t + ((0 : ℕ) : ℤ)} = ∅ := by ext u; simp
    rw [hempty]
    simp [axisSeg_def, ← one_eq_mk]
  | succ d ih =>
    have hstep : mk (axisSeg hx_ne t (d + 1)) =
        mk (axisSeg hx_ne t d) * mk [axisLetter hx_ne (t + (d : ℤ))] := by
      rw [axisSeg_def, axisSeg_def, List.ofFn_succ', List.concat_eq_append, ← mul_mk]
      rfl
    have hn : norm (mk (axisSeg hx_ne t d) * mk [axisLetter hx_ne (t + (d : ℤ))]) =
        norm (mk (axisSeg hx_ne t d)) + 1 := by
      rw [← hstep, norm, toWord_mk, (isReduced_axisSeg hx hx_ne t (d + 1)).reduce_eq, norm,
        toWord_mk, (isReduced_axisSeg hx hx_ne t d).reduce_eq, axisSeg_def, axisSeg_def,
        List.length_ofFn, List.length_ofFn]
    rw [hstep, geodesicEdges_mul_mk_singleton_of_norm hn, Finset.coe_insert, ih]
    have hedge : cayleyLetterEdge (mk (axisSeg hx_ne t d)) (axisLetter hx_ne (t + (d : ℤ))) =
        Prod.map ((axisVertex x t)⁻¹ * ·) id (axisEdge hx_ne (t + (d : ℤ))) := by
      have hv : mk (axisSeg hx_ne t d) = (axisVertex x t)⁻¹ * axisVertex x (t + (d : ℤ)) := by
        rw [axisVertex_add_nat hx_ne t d, inv_mul_cancel_left]
      rw [hv, cayleyLetterEdge_leftMul, axisEdge_def]
    rw [hedge]
    ext e
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩)
      · exact ⟨axisEdge hx_ne (t + (d : ℤ)), ⟨t + (d : ℤ), ⟨by omega, by omega⟩, rfl⟩, rfl⟩
      · exact ⟨axisEdge hx_ne u, ⟨u, ⟨hu1, by omega⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, ⟨hu1, hu2⟩, rfl⟩, rfl⟩
      by_cases hud : u = t + (d : ℤ)
      · subst hud; exact Or.inl rfl
      · exact Or.inr ⟨axisEdge hx_ne u, ⟨u, ⟨hu1, by omega⟩, rfl⟩, rfl⟩

private lemma geodesicEdges_subset_of_mem_edge {ι : Type*} [DecidableEq ι]
    {g y : FreeGroup ι} {i : ι} (he : (y, i) ∈ geodesicEdges g) :
    geodesicEdges y ⊆ geodesicEdges g ∧ geodesicEdges (y * of i) ⊆ geodesicEdges g := by
  have hm := (mem_geodesicEdges_iff (g := g) (y := y) (a := i)).mp he
  exact ⟨geodesicEdges_subset_iff.mpr hm.1, geodesicEdges_subset_iff.mpr hm.2⟩

private lemma shifted_axisVertex_geodesicEdges_subset {ι : Type*} [DecidableEq ι]
    {y g : FreeGroup ι} {u : ℤ} (hy_ne : y ≠ 1) (h : FreeGroup ι)
    (he : Prod.map (h * ·) id (axisEdge hy_ne u) ∈ geodesicEdges g) :
    geodesicEdges (h * axisVertex y u) ⊆ geodesicEdges g ∧
      geodesicEdges (h * axisVertex y (u + 1)) ⊆ geodesicEdges g := by
  obtain ⟨h1, h2⟩ := geodesicEdges_subset_of_mem_edge he
  simp only [id_eq] at h1 h2
  rw [axisVertex_add_one hy_ne u]
  rcases hlt : axisLetter hy_ne u with ⟨i, b⟩
  rw [hlt] at h1 h2
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have hinv : mk [(i, false)] = (of i)⁻¹ := by
      simpa [of] using mk_singleton_bar (i, true)
    rw [hinv, mul_assoc, inv_mul_cancel_right] at h2
    exact ⟨h2, h1⟩
  · simp only [↓reduceIte] at h1 h2
    rw [← mul_assoc]
    exact ⟨h1, h2⟩

private lemma exists_finset_subset_of_le_encard {α : Type*}
    {S : Set α} {d : ℕ} (hcard : (d : ℕ∞) ≤ S.encard) :
    ∃ F : Finset α, (F : Set α) ⊆ S ∧ F.card = d := by
  classical
  induction d generalizing S with
  | zero => exact ⟨∅, by simp, rfl⟩
  | succ d ih =>
    have hpos : 0 < S.encard := lt_of_lt_of_le (by simp) hcard
    obtain ⟨x, hx⟩ := Set.encard_pos.mp hpos
    have hcard' : (d : ℕ∞) ≤ (S \ {x}).encard := by
      rw [Set.encard_sdiff_singleton_of_mem hx]
      rw [Nat.cast_add, Nat.cast_one] at hcard
      have hsub := tsub_le_tsub_right hcard 1
      simpa using hsub
    obtain ⟨F, hFS, hFcard⟩ := ih hcard'
    have hxF : x ∉ F := fun hmem ↦ (hFS hmem).2 rfl
    refine ⟨insert x F, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hx (hFS.trans Set.sdiff_subset)
    · rw [Finset.card_insert_of_notMem hxF, hFcard]

end OrderConvexHelpers

/-- **Left-translated order-convexity of axis intersections in the Cayley tree**: if `x` and `y`
are cyclically reduced with `y ≠ 1`, `h : FreeGroup ι`, and the left-translated `t₁`-th and
`t₂`-th edges (`t₁ ≤ t ≤ t₂`) of `rawAxis y` both lie in `rawAxis x`, then the left-translated
`t`-th edge also lies in `rawAxis x`. -/
theorem leftMul_rawAxis_order_convex {ι : Type*} [DecidableEq ι]
    {x y : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord)
    (hy : IsCyclicallyReduced y.toWord) (hy_ne : y ≠ 1) (h : FreeGroup ι)
    {t₁ t t₂ : ℤ} (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂)
    (he₁ : Prod.map (h * ·) id (axisEdge hy_ne t₁) ∈ rawAxis x)
    (he₂ : Prod.map (h * ·) id (axisEdge hy_ne t₂) ∈ rawAxis x) :
    Prod.map (h * ·) id (axisEdge hy_ne t) ∈ rawAxis x := by
  obtain ⟨N₁, hN₁⟩ : ∃ N : ℤ,
      Prod.map (h * ·) id (axisEdge hy_ne t₁) ∈
        (geodesicEdges x).image (Prod.map (x ^ N * ·) id) := by
    simpa [rawAxis_def] using he₁
  obtain ⟨N₂, hN₂⟩ : ∃ N : ℤ,
      Prod.map (h * ·) id (axisEdge hy_ne t₂) ∈
        (geodesicEdges x).image (Prod.map (x ^ N * ·) id) := by
    simpa [rawAxis_def] using he₂
  set N₀ : ℤ := min N₁ N₂
  set D : ℕ := (max N₁ N₂ - N₀).toNat + 1
  set g : FreeGroup ι := x ^ D
  have hpow_sub (N : ℤ) (hN : N₀ ≤ N) (hN_max : N ≤ max N₁ N₂) :
      (geodesicEdges x).image (Prod.map (x ^ N * ·) id) ⊆
        (geodesicEdges g).image (Prod.map (x ^ N₀ * ·) id) := by
    intro e' he'
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'
    refine Finset.mem_image.mpr ⟨Prod.map (x ^ ((N - N₀).toNat) * ·) id e₀, ?_, ?_⟩
    · rw [geodesicEdges_pow_of_isCyclicallyReduced hx D]
      refine Finset.mem_biUnion.mpr ⟨(N - N₀).toNat, Finset.mem_range.mpr (by omega), ?_⟩
      exact Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩
    · have hexp : N₀ + ((N - N₀).toNat : ℤ) = N := by omega
      have hp : x ^ N₀ * (x ^ ((N - N₀).toNat) * e₀.1) = x ^ N * e₀.1 := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add, hexp]
      ext <;> simp [hp]
  have he₁_g : Prod.map ((x ^ (-N₀) * h) * ·) id (axisEdge hy_ne t₁) ∈ geodesicEdges g := by
    have hm := hpow_sub N₁ (min_le_left _ _) (le_max_left _ _) hN₁
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hm
    have h1 : x ^ N₀ * e'.1 = h * (axisEdge hy_ne t₁).1 := congrArg Prod.fst heq
    have h2 : e'.2 = (axisEdge hy_ne t₁).2 := by simpa using congrArg Prod.snd heq
    have h3 : (x ^ (-N₀) * h) * (axisEdge hy_ne t₁).1 = e'.1 := by
      rw [zpow_neg, mul_assoc, ← h1, inv_mul_cancel_left]
    have heq' : Prod.map ((x ^ (-N₀) * h) * ·) id (axisEdge hy_ne t₁) = e' :=
      Prod.ext (by simpa using h3) (by simpa using h2.symm)
    rwa [heq']
  have he₂_g : Prod.map ((x ^ (-N₀) * h) * ·) id (axisEdge hy_ne t₂) ∈ geodesicEdges g := by
    have hm := hpow_sub N₂ (min_le_right _ _) (le_max_right _ _) hN₂
    obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hm
    have h1 : x ^ N₀ * e'.1 = h * (axisEdge hy_ne t₂).1 := congrArg Prod.fst heq
    have h2 : e'.2 = (axisEdge hy_ne t₂).2 := by simpa using congrArg Prod.snd heq
    have h3 : (x ^ (-N₀) * h) * (axisEdge hy_ne t₂).1 = e'.1 := by
      rw [zpow_neg, mul_assoc, ← h1, inv_mul_cancel_left]
    have heq' : Prod.map ((x ^ (-N₀) * h) * ·) id (axisEdge hy_ne t₂) = e' :=
      Prod.ext (by simpa using h3) (by simpa using h2.symm)
    rwa [heq']
  set P : FreeGroup ι := (x ^ (-N₀) * h) * axisVertex y t₁
  set Q : FreeGroup ι := (x ^ (-N₀) * h) * axisVertex y (t₂ + 1)
  have hP_sub : geodesicEdges P ⊆ geodesicEdges g :=
    (shifted_axisVertex_geodesicEdges_subset hy_ne (x ^ (-N₀) * h) he₁_g).1
  have hQ_sub : geodesicEdges Q ⊆ geodesicEdges g :=
    (shifted_axisVertex_geodesicEdges_subset hy_ne (x ^ (-N₀) * h) he₂_g).2
  set d : ℕ := (t₂ + 1 - t₁).toNat
  have hd_eq : t₂ + 1 = t₁ + (d : ℤ) := by omega
  have hPQ : P⁻¹ * Q = mk (axisSeg hy_ne t₁ d) := by
    dsimp only [P, Q]
    rw [hd_eq, axisVertex_add_nat hy_ne t₁ d]
    group
  have ht_mem : Prod.map ((axisVertex y t₁)⁻¹ * ·) id (axisEdge hy_ne t) ∈
      geodesicEdges (P⁻¹ * Q) := by
    rw [hPQ]
    have hset := geodesicEdges_mk_axisSeg hy hy_ne t₁ d
    have hmem_set : Prod.map ((axisVertex y t₁)⁻¹ * ·) id (axisEdge hy_ne t) ∈
        (geodesicEdges (mk (axisSeg hy_ne t₁ d)) : Set (FreeGroup ι × ι)) := by
      rw [hset]
      exact ⟨axisEdge hy_ne t, ⟨t, ⟨ht₁, by omega⟩, rfl⟩, rfl⟩
    exact Finset.mem_coe.mp hmem_set
  rw [geodesicEdges_inv_mul] at ht_mem
  obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp ht_mem
  have he'_g : e' ∈ geodesicEdges g := by
    have hp := @hP_sub e'
    have hq := @hQ_sub e'
    simp only [Finset.mem_symmDiff] at he'
    grind
  have he_eq : Prod.map (h * ·) id (axisEdge hy_ne t) = Prod.map (x ^ N₀ * ·) id e' := by
    have h1 : P⁻¹ * e'.1 = (axisVertex y t₁)⁻¹ * (axisEdge hy_ne t).1 := congrArg Prod.fst heq'
    have h2 : e'.2 = (axisEdge hy_ne t).2 := by simpa using congrArg Prod.snd heq'
    have hPinv : P⁻¹ = (axisVertex y t₁)⁻¹ * (h⁻¹ * x ^ N₀) := by
      dsimp only [P]
      group
    rw [hPinv, mul_assoc] at h1
    have h3 : (h⁻¹ * x ^ N₀) * e'.1 = (axisEdge hy_ne t).1 := mul_left_cancel h1
    have h4 : h * (axisEdge hy_ne t).1 = x ^ N₀ * e'.1 := by
      rw [← h3, ← mul_assoc, mul_inv_cancel_left]
    exact Prod.ext (by simpa using h4) (by simpa using h2.symm)
  rw [geodesicEdges_pow_of_isCyclicallyReduced hx D, Finset.mem_biUnion] at he'_g
  obtain ⟨k, _, he'k⟩ := he'_g
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he'k
  rw [he_eq, rawAxis_def]
  refine Set.mem_iUnion.mpr ⟨N₀ + (k : ℤ), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e₀, he₀, ?_⟩)⟩
  have hp : x ^ N₀ * (x ^ k * e₀.1) = x ^ (N₀ + (k : ℤ)) * e₀.1 := by
    rw [zpow_add, zpow_natCast, mul_assoc]
  exact Prod.ext (by simpa using hp.symm) rfl

/-- **Order-convexity of axis intersections in the Cayley tree**: if `x` and `y` are cyclically
reduced with `y ≠ 1`, and the `t₁`-th and `t₂`-th edges (`t₁ ≤ t ≤ t₂`) of `rawAxis y` both lie
in `rawAxis x`, then the `t`-th edge of `rawAxis y` also lies in `rawAxis x`. -/
theorem rawAxis_order_convex {ι : Type*} [DecidableEq ι]
    {x y : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord)
    (hy : IsCyclicallyReduced y.toWord) (hy_ne : y ≠ 1)
    {t₁ t t₂ : ℤ} (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂)
    (he₁ : axisEdge hy_ne t₁ ∈ rawAxis x) (he₂ : axisEdge hy_ne t₂ ∈ rawAxis x) :
    axisEdge hy_ne t ∈ rawAxis x := by
  have hpm : ∀ p : FreeGroup ι × ι, Prod.map ((1 : FreeGroup ι) * ·) id p = p :=
    fun ⟨g, i⟩ ↦ Prod.ext (one_mul g) rfl
  have h1 := leftMul_rawAxis_order_convex hx hy hy_ne 1 ht₁ ht₂
    ((hpm (axisEdge hy_ne t₁)).symm ▸ he₁) ((hpm (axisEdge hy_ne t₂)).symm ▸ he₂)
  exact hpm (axisEdge hy_ne t) ▸ h1

/-- If `x` and `y` are cyclically reduced with `y ≠ 1` and `rawAxis x` intersects the left
`h`-translate of `rawAxis y` in at least `d ≥ 1` edges, then `rawAxis x` contains a contiguous
block of `d` left-translated edges `Prod.map (h * ·) id (axisEdge hy_ne (t₀ + i))`
(`0 ≤ i < d`). -/
theorem exists_leftMul_interval_of_le_encard_inter {ι : Type*} [DecidableEq ι]
    {x y : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord)
    (hy : IsCyclicallyReduced y.toWord) (hy_ne : y ≠ 1) (h : FreeGroup ι)
    {d : ℕ} (hd : 1 ≤ d)
    (hcard : (d : ℕ∞) ≤ (rawAxis x ∩ ((Prod.map (h * ·) id) '' rawAxis y)).encard) :
    ∃ t₀ : ℤ, ∀ i < d, Prod.map (h * ·) id (axisEdge hy_ne (t₀ + (i : ℤ))) ∈ rawAxis x := by
  let S : Set ℤ := {t : ℤ | Prod.map (h * ·) id (axisEdge hy_ne t) ∈ rawAxis x}
  have himg : ((Prod.map (h * ·) id) ∘ axisEdge hy_ne) '' S =
      rawAxis x ∩ ((Prod.map (h * ·) id) '' rawAxis y) := by
    ext e
    simp only [S, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff,
      ← range_axisEdge_eq_rawAxis hy_ne, Set.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, axisEdge hy_ne t, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨he, _, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, he, rfl⟩
  have hinj : Function.Injective ((Prod.map (h * ·) id) ∘ axisEdge hy_ne) :=
    (leftMul_prodMap_injective h).comp (axisEdge_injective hy hy_ne)
  have hS_encard : (d : ℕ∞) ≤ S.encard := by
    rw [← hinj.encard_image, himg]
    exact hcard
  obtain ⟨F, hFS, hFcard⟩ := exists_finset_subset_of_le_encard hS_encard
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  let t₀ := F.min' hFne
  let t₁ := F.max' hFne
  have hF_sub : F ⊆ Finset.Icc t₀ t₁ := fun u hu ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le F u hu, Finset.le_max' F u hu⟩
  have hIcc_card : d ≤ (Finset.Icc t₀ t₁).card := hFcard ▸ Finset.card_le_card hF_sub
  rw [Int.card_Icc] at hIcc_card
  refine ⟨t₀, fun i hi ↦ ?_⟩
  have ht₀ : Prod.map (h * ·) id (axisEdge hy_ne t₀) ∈ rawAxis x := hFS (Finset.min'_mem F hFne)
  have ht₁ : Prod.map (h * ·) id (axisEdge hy_ne t₁) ∈ rawAxis x := hFS (Finset.max'_mem F hFne)
  exact leftMul_rawAxis_order_convex hx hy hy_ne h (by omega) (by omega) ht₀ ht₁

/-- If `x` and `y` are cyclically reduced with `y ≠ 1` and their raw axes intersect in at
least `d ≥ 1` edges, then `rawAxis x` contains a contiguous block of `d` edges
`axisEdge hy_ne (t₀ + i)` (`0 ≤ i < d`) along `rawAxis y`. -/
theorem exists_interval_of_le_encard_inter {ι : Type*} [DecidableEq ι]
    {x y : FreeGroup ι} (hx : IsCyclicallyReduced x.toWord)
    (hy : IsCyclicallyReduced y.toWord) (hy_ne : y ≠ 1)
    {d : ℕ} (hd : 1 ≤ d) (hcard : (d : ℕ∞) ≤ (rawAxis x ∩ rawAxis y).encard) :
    ∃ t₀ : ℤ, ∀ i < d, axisEdge hy_ne (t₀ + (i : ℤ)) ∈ rawAxis x := by
  have hpm : Prod.map ((1 : FreeGroup ι) * ·) (id : ι → ι) = id := by
    ext ⟨g, i⟩ <;> simp
  have hcard' : (d : ℕ∞) ≤
      (rawAxis x ∩ ((Prod.map ((1 : FreeGroup ι) * ·) id) '' rawAxis y)).encard := by
    rwa [hpm, Set.image_id]
  obtain ⟨t₀, ht₀⟩ := exists_leftMul_interval_of_le_encard_inter hx hy hy_ne 1 hd hcard'
  exact ⟨t₀, fun i hi ↦ by have hi' := ht₀ i hi; rwa [hpm, id_eq] at hi'⟩

end FreeGroup

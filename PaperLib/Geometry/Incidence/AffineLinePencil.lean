module

public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.Restrict
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Affine Lines, Line-Closed Subsets, and Finite-Field Line Pencils

Intrinsic affine-geometric theory of one-dimensional affine lines over division rings, line-closed
subsets over $\mathbb{F}_3$, and finite-field line-pencil incidence counting:

1. **Affine lines over division rings (`AffineSubspace.IsLine`)**: nonemptiness, nontriviality,
   unique determination by two distinct points (`AffineSubspace.isLine_affineSpan_pair`,
   `AffineSubspace.IsLine.eq_affineSpan_pair`, `AffineSubspace.IsLine.eq_of_mem_of_ne`), invariance
   under affine equivalences and subspace restriction, finite-field cardinality
   `Nat.card L = Nat.card K`, and ternary three-point parameterization over `ZMod 3`.
2. **Line-closed subsets over $\mathbb{F}_3$ (`AffineSubspace.IsLineClosed`)**: characterization
   showing every line-closed subset of an affine space over `ZMod 3` is an affine subspace equal to
   its own affine span (`AffineSubspace.eq_affineSpan_of_isLineClosed`).
3. **Finite-field line pencils and incidence counting (`AffineSubspace.lines`,
   `AffineSubspace.linesThrough`)**: exact pencil cardinality formula
   `(Nat.card K - 1) * (linesThrough K p).card = Nat.card K ^ Module.finrank K V - 1` and its
   specialization `(3 ^ Module.finrank (ZMod 3) V - 1) / 2` over `ZMod 3`.

## Main declarations

* `AffineSubspace.finite_of_finiteDimensional`: finiteness of finite-dimensional affine spaces over
  finite division rings.
* `AffineSubspace.IsLine`, `AffineSubspace.isLine_def`, `AffineSubspace.isLine_iff`,
  `AffineSubspace.IsLine.ne_bot`, `AffineSubspace.IsLine.nonempty`,
  `AffineSubspace.IsLine.nontrivial`, `AffineSubspace.isLine_affineSpan_pair`,
  `AffineSubspace.IsLine.eq_affineSpan_pair`, `AffineSubspace.IsLine.eq_of_mem_of_ne`,
  `AffineSubspace.existsUnique_isLine_of_ne`, `AffineSubspace.isLine_map_affineEquiv`,
  `AffineSubspace.isLine_subtype_iff`, `AffineSubspace.IsLine.natCard_eq`,
  `AffineSubspace.IsLine.card_eq`.
* `AffineSubspace.mem_affineSpan_pair_zmod_three_iff`,
  `AffineSubspace.mem_affineSpan_pair_zmod_three_iff_add`,
  `AffineSubspace.mem_affineSpan_pair_zmod_three_of_add_eq_zero`,
  `AffineSubspace.add_eq_zero_of_mem_affineSpan_pair_zmod_three`,
  `AffineSubspace.IsLine.three_points_zmod_three`,
  `AffineSubspace.IsLine.eq_insert_pair_zmod_three`.
* `AffineSubspace.IsLineClosed`, `AffineSubspace.isLineClosed_def`,
  `AffineSubspace.isLineClosed_iff`, `AffineSubspace.eq_affineSpan_of_isLineClosed`,
  `AffineSubspace.eq_of_subset_of_affineSpan_le_of_isLineClosed`,
  `AffineSubspace.eq_top_of_affineSpan_eq_top_of_isLineClosed`.
* `AffineSubspace.lines`, `AffineSubspace.lines_def`, `AffineSubspace.mem_lines_iff`,
  `AffineSubspace.linesThrough`, `AffineSubspace.linesThrough_def`,
  `AffineSubspace.mem_linesThrough_iff`, `AffineSubspace.linesThrough_eq_filter_lines`,
  `AffineSubspace.map_linesThrough_affineEquiv`, `AffineSubspace.card_linesThrough_affineEquiv`,
  `AffineSubspace.linesThrough_subtype_eq`, `AffineSubspace.card_linesThrough_subtype`,
  `AffineSubspace.mul_card_linesThrough_eq_natCard_sub_one`,
  `AffineSubspace.mul_card_linesThrough`, `AffineSubspace.card_linesThrough_zmod_three`,
  `AffineSubspace.card_linesThrough_fin_zmod_three`.

## References

* Oliver Dawson, Oleg Shuvaev, José Felipe Voloch, *Greedy capsets*, arXiv:2502.06005 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace AffineSubspace

/-! ### 1. Affine Lines Over Division Rings -/

/-- Any affine space modeled on a finite-dimensional vector space over a finite division ring is
finite. -/
theorem finite_of_finiteDimensional (K V P : Type*) [DivisionRing K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddTorsor V P] : Finite P := by
  have hfinDir : Module.Finite K (⊤ : AffineSubspace K P).direction :=
    Module.Finite.of_injective (⊤ : AffineSubspace K P).direction.subtype Subtype.val_injective
  have hfinTop : Finite (⊤ : AffineSubspace K P) :=
    finite_of_moduleFinite (K := K) (⊤ : AffineSubspace K P)
  exact (Equiv.Set.univ P).finite_iff.mp hfinTop

section DivisionRingLines

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- An affine subspace `L` of `P` over a division ring `K` is an **affine line** if its direction
submodule has `K`-dimension `1`. -/
def IsLine (L : AffineSubspace K P) : Prop :=
  Module.finrank K L.direction = 1

/-- Definitional unfolding of `AffineSubspace.IsLine`. -/
lemma isLine_def (L : AffineSubspace K P) : L.IsLine = (Module.finrank K L.direction = 1) := by
  unfold IsLine
  rfl

/-- Characterization of `AffineSubspace.IsLine`. -/
@[simp, grind =]
lemma isLine_iff {L : AffineSubspace K P} : L.IsLine ↔ Module.finrank K L.direction = 1 := by
  unfold IsLine
  rfl

/-- The direction submodule of an affine line has `K`-dimension `1`. -/
lemma IsLine.finrank_direction {L : AffineSubspace K P} (hL : L.IsLine) :
    Module.finrank K L.direction = 1 :=
  (isLine_iff.mp hL)

/-- The direction submodule of an affine line is finite-dimensional over `K`. -/
lemma IsLine.finite_direction {L : AffineSubspace K P} (hL : L.IsLine) :
    Module.Finite K L.direction :=
  Module.finite_of_finrank_pos (by rw [hL.finrank_direction]; exact one_pos)

/-- An affine line is never `⊥`. -/
lemma IsLine.ne_bot {L : AffineSubspace K P} (hL : L.IsLine) : L ≠ ⊥ := by
  rintro rfl
  rw [isLine_iff, direction_bot, finrank_bot] at hL
  exact zero_ne_one hL

/-- Every affine line is nonempty. -/
lemma IsLine.nonempty {L : AffineSubspace K P} (hL : L.IsLine) : (L : Set P).Nonempty :=
  (nonempty_iff_ne_bot L).mpr hL.ne_bot

/-- Every affine line contains at least two distinct points. -/
lemma IsLine.nontrivial {L : AffineSubspace K P} (hL : L.IsLine) : Nontrivial L := by
  obtain ⟨p, hp⟩ := hL.nonempty
  have hdir : L.direction ≠ ⊥ := fun hbot ↦ by
    rw [isLine_iff, hbot, finrank_bot] at hL
    exact zero_ne_one hL
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir
  refine ⟨⟨⟨p, hp⟩, ⟨v +ᵥ p, vadd_mem_of_mem_direction hvL hp⟩, fun heq ↦ hv0 ?_⟩⟩
  have hvp : v +ᵥ p = p := (Subtype.ext_iff.mp heq).symm
  rw [← vadd_vsub v p, hvp, vsub_self]

/-- Given any affine line `L` and any point `p : P`, there exists a point `q ∈ L` with `q ≠ p`. -/
lemma IsLine.exists_ne_mem {L : AffineSubspace K P} (hL : L.IsLine) (p : P) :
    ∃ q ∈ L, q ≠ p := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hL.nontrivial
  by_cases hxp : x = p
  · exact ⟨y, hy, fun hyp ↦ hxy (Subtype.ext (hxp.trans hyp.symm))⟩
  · exact ⟨x, hx, hxp⟩

/-- The affine span of two distinct points is an affine line. -/
theorem isLine_affineSpan_pair {p q : P} (hpq : p ≠ q) : (line[K, p, q]).IsLine := by
  rw [isLine_iff, direction_affineSpan, vectorSpan_pair,
    finrank_span_singleton (vsub_ne_zero.mpr hpq)]

/-- An affine line containing two distinct points `p ≠ q` equals `line[K, p, q]`. -/
theorem IsLine.eq_affineSpan_pair {L : AffineSubspace K P} (hL : L.IsLine) {p q : P}
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : line[K, p, q] = L := by
  have : Module.Finite K L.direction := hL.finite_direction
  exact ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq
      (direction_le (affineSpan_le.mpr (Set.pair_subset hp hq)))
      ((isLine_affineSpan_pair hpq).finrank_direction.trans hL.finrank_direction.symm))
    ⟨p, left_mem_affineSpan_pair K p q, hp⟩

/-- Two affine lines sharing two distinct points are equal. -/
theorem IsLine.eq_of_mem_of_ne {L₁ L₂ : AffineSubspace K P} (hL₁ : L₁.IsLine) (hL₂ : L₂.IsLine)
    {p q : P} (hpq : p ≠ q) (hp₁ : p ∈ L₁) (hq₁ : q ∈ L₁) (hp₂ : p ∈ L₂) (hq₂ : q ∈ L₂) :
    L₁ = L₂ :=
  (hL₁.eq_affineSpan_pair hp₁ hq₁ hpq).symm.trans (hL₂.eq_affineSpan_pair hp₂ hq₂ hpq)

/-- Any two distinct points lie on a unique affine line. -/
theorem existsUnique_isLine_of_ne {p q : P} (hpq : p ≠ q) :
    ∃! L : AffineSubspace K P, L.IsLine ∧ p ∈ L ∧ q ∈ L :=
  ⟨line[K, p, q],
    ⟨isLine_affineSpan_pair hpq, left_mem_affineSpan_pair K p q, right_mem_affineSpan_pair K p q⟩,
    fun _ ⟨hL', hp, hq⟩ ↦ (hL'.eq_affineSpan_pair hp hq hpq).symm⟩

/-- Affine equivalences preserve affine lines. -/
theorem isLine_map_affineEquiv {V' P' : Type*} [AddCommGroup V'] [Module K V'] [AddTorsor V' P']
    (e : P ≃ᵃ[K] P') (L : AffineSubspace K P) : (L.map e.toAffineMap).IsLine ↔ L.IsLine := by
  rw [isLine_iff, isLine_iff, map_direction]
  change Module.finrank K ↥(Submodule.map (e.linear : V →ₗ[K] V') L.direction) = 1 ↔
    Module.finrank K ↥L.direction = 1
  rw [(e.linear.submoduleMap L.direction).finrank_eq]

/-- The image of an affine line under an affine equivalence is an affine line. -/
lemma IsLine.map {V' P' : Type*} [AddCommGroup V'] [Module K V'] [AddTorsor V' P']
    {L : AffineSubspace K P} (hL : L.IsLine) (e : P ≃ᵃ[K] P') : (L.map e.toAffineMap).IsLine :=
  (isLine_map_affineEquiv e L).mpr hL

/-- An affine subspace of a nonempty affine subspace `H` is an affine line in `H` if and only if
its ambient image in `P` is an affine line. -/
theorem isLine_subtype_iff {H : AffineSubspace K P} [Nonempty H] (L : AffineSubspace K H) :
    L.IsLine ↔ (L.map H.subtype).IsLine := by
  rw [isLine_iff, isLine_iff, map_direction,
    show H.subtype.linear = H.direction.subtype from rfl, Submodule.finrank_map_subtype_eq]

/-- Over a finite division ring, every affine line is finite. -/
lemma IsLine.finite [Finite K] {L : AffineSubspace K P} (hL : L.IsLine) : Finite L := by
  have : Module.Finite K L.direction := hL.finite_direction
  exact finite_of_moduleFinite L

/-- Over a division ring `K`, every affine line has `Nat.card L = Nat.card K`. -/
theorem IsLine.natCard_eq {L : AffineSubspace K P} (hL : L.IsLine) :
    Nat.card L = Nat.card K := by
  have : Module.Finite K L.direction := hL.finite_direction
  rw [natCard_eq_pow_finrank_direction hL.nonempty, hL.finrank_direction, pow_one]

/-- Over a finite division ring `K` with `[Fintype K]`, any finite instance on an affine line `L`
has `Fintype.card L = Fintype.card K`. -/
theorem IsLine.card_eq [Fintype K] {L : AffineSubspace K P} (hL : L.IsLine) [Fintype L] :
    Fintype.card L = Fintype.card K := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hL.natCard_eq]

variable (K) in
/-- A subset `S ⊆ P` is **line-closed** over `K` if for all `p, q ∈ S`, the affine span
`line[K, p, q]` is contained in `S`. -/
def IsLineClosed (S : Set P) : Prop :=
  ∀ ⦃p q : P⦄, p ∈ S → q ∈ S → (line[K, p, q] : Set P) ⊆ S

variable (K) in
/-- Definitional unfolding of `AffineSubspace.IsLineClosed`. -/
lemma isLineClosed_def (S : Set P) :
    IsLineClosed K S = (∀ ⦃p q : P⦄, p ∈ S → q ∈ S → (line[K, p, q] : Set P) ⊆ S) := by
  unfold IsLineClosed
  rfl

variable (K) in
/-- Characterization of `AffineSubspace.IsLineClosed`. -/
@[simp, grind =]
lemma isLineClosed_iff {S : Set P} :
    IsLineClosed K S ↔ ∀ ⦃p q : P⦄, p ∈ S → q ∈ S → (line[K, p, q] : Set P) ⊆ S := by
  unfold IsLineClosed
  rfl

end DivisionRingLines

/-! ### 2. Ternary Lines and Line-Closed Subsets Over `ZMod 3` -/

section ZModThreeLines

private lemma zmod_three_cases (c : ZMod 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  revert c; decide

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

/-- Over `ZMod 3`, a point `x` lies in `line[ZMod 3, p, q]` if and only if `x = p`, `x = q`, or
`x = (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p`. -/
theorem mem_affineSpan_pair_zmod_three_iff (p q x : P) :
    x ∈ line[ZMod 3, p, q] ↔
      x = p ∨ x = q ∨ x = (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p := by
  rw [← vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair (ZMod 3) p q),
    direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    rcases zmod_three_cases c with rfl | rfl | rfl
    · exact Or.inl (vsub_eq_zero_iff_eq.mp (by simpa using hc.symm))
    · rw [one_smul] at hc
      refine Or.inr (Or.inr ?_)
      rw [neg_one_smul, neg_vsub_eq_vsub_rev, hc, vsub_vadd]
    · have h2 : (2 : ZMod 3) = -1 := by decide
      rw [h2, neg_one_smul, neg_vsub_eq_vsub_rev] at hc
      exact Or.inr (Or.inl (vsub_left_cancel hc.symm))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp [neg_vsub_eq_vsub_rev]⟩
    · exact ⟨1, by simp [neg_vsub_eq_vsub_rev]⟩

/-- In a `ZMod 3`-module `V`, `x ∈ line[ZMod 3, p, q]` holds if and only if
`x = p ∨ x = q ∨ x = -p - q`. -/
theorem mem_affineSpan_pair_zmod_three_iff_add (p q x : V) :
    x ∈ line[ZMod 3, p, q] ↔ x = p ∨ x = q ∨ x = -p - q := by
  rw [mem_affineSpan_pair_zmod_three_iff]
  have h11 : (1 : ZMod 3) + 1 = (-1 : ZMod 3) := by decide
  have h3 : (-1 : ZMod 3) • (q - p) + p = -p - q := by
    calc (-1 : ZMod 3) • (q - p) + p
        = -q + (1 : ZMod 3) • p + (1 : ZMod 3) • p := by simp [sub_eq_add_neg, add_comm]
      _ = -q + ((1 : ZMod 3) + 1) • p := by rw [add_assoc, ← add_smul]
      _ = -p - q := by rw [h11, neg_one_smul]; abel
  rw [vsub_eq_sub, vadd_eq_add, h3]

/-- In a `ZMod 3`-module `V`, if `p + q + r = 0`, then `r ∈ line[ZMod 3, p, q]`. -/
lemma mem_affineSpan_pair_zmod_three_of_add_eq_zero {p q r : V} (h : p + q + r = 0) :
    r ∈ line[ZMod 3, p, q] := by
  rw [mem_affineSpan_pair_zmod_three_iff_add]
  refine Or.inr (Or.inr ?_)
  have hr : r = -(p + q) := eq_neg_of_add_eq_zero_right h
  simpa [sub_eq_add_neg, add_comm] using hr

/-- In a `ZMod 3`-module `V`, three pairwise distinct collinear points satisfy `p + q + r = 0`. -/
lemma add_eq_zero_of_mem_affineSpan_pair_zmod_three {p q r : V} (hpr : p ≠ r) (hqr : q ≠ r)
    (hr : r ∈ line[ZMod 3, p, q]) : p + q + r = 0 := by
  rcases (mem_affineSpan_pair_zmod_three_iff_add p q r).mp hr with rfl | rfl | rfl
  · exact absurd rfl hpr
  · exact absurd rfl hqr
  · abel

private lemma third_point_ne_left {p q : P} (hpq : p ≠ q) :
    (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p ≠ p := by
  intro heq
  have hv : (-1 : ZMod 3) • (q -ᵥ p) = 0 := by
    rw [← vadd_vsub ((-1 : ZMod 3) • (q -ᵥ p)) p, heq, vsub_self]
  exact hpq (vsub_eq_zero_iff_eq.mp ((smul_eq_zero.mp hv).resolve_left (by decide))).symm

private lemma third_point_ne_right {p q : P} (hpq : p ≠ q) :
    (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p ≠ q := by
  intro heq
  have hsub : (-1 : ZMod 3) • (q -ᵥ p) = q -ᵥ p := by
    rw [← vadd_vsub ((-1 : ZMod 3) • (q -ᵥ p)) p, heq]
  have hv : (1 : ZMod 3) • (q -ᵥ p) = 0 := by
    have h1 : ((-1 : ZMod 3) - 1) = (1 : ZMod 3) := by decide
    rw [← h1, sub_smul, one_smul, hsub, sub_self]
  exact hpq (vsub_eq_zero_iff_eq.mp (by simpa using hv)).symm

/-- Over `ZMod 3`, any affine line `L` containing two distinct points `p ≠ q` consists of `p`, `q`,
and a third distinct point `r`. -/
theorem IsLine.three_points_zmod_three {L : AffineSubspace (ZMod 3) P} (hL : L.IsLine)
    {p q : P} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    ∃ r ∈ L, r ≠ p ∧ r ≠ q ∧ (L : Set P) = {p, q, r} := by
  let r : P := (-1 : ZMod 3) • (q -ᵥ p) +ᵥ p
  have hspan : line[ZMod 3, p, q] = L := hL.eq_affineSpan_pair hp hq hpq
  have hrL : r ∈ L := by
    rw [← hspan, mem_affineSpan_pair_zmod_three_iff]
    exact Or.inr (Or.inr rfl)
  refine ⟨r, hrL, third_point_ne_left hpq, third_point_ne_right hpq, ?_⟩
  ext x
  rw [SetLike.mem_coe, ← hspan, mem_affineSpan_pair_zmod_three_iff]
  simp [r]

/-- Over `ZMod 3`, an affine line containing three pairwise distinct points equals `{p, q, r}`. -/
theorem IsLine.eq_insert_pair_zmod_three {L : AffineSubspace (ZMod 3) P} (hL : L.IsLine)
    {p q r : P} (hp : p ∈ L) (hq : q ∈ L) (hr : r ∈ L)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (L : Set P) = {p, q, r} := by
  obtain ⟨r', _, _, _, hset⟩ := hL.three_points_zmod_three hp hq hpq
  have hr_mem : r ∈ ({p, q, r'} : Set P) := hset ▸ hr
  rcases hr_mem with rfl | rfl | rfl
  · exact absurd rfl hpr
  · exact absurd rfl hqr
  · exact hset

/-- Every line-closed subset of an affine space over `ZMod 3` is an affine subspace equal to its
own affine span. -/
theorem eq_affineSpan_of_isLineClosed {S : Set P} (hS : IsLineClosed (ZMod 3) S) :
    S = (affineSpan (ZMod 3) S : Set P) := by
  rcases Set.eq_empty_or_nonempty S with rfl | ⟨p₀, hp₀⟩
  · simp
  · have hneg : ∀ v : V, v +ᵥ p₀ ∈ S → (-v) +ᵥ p₀ ∈ S := by
      intro v hv
      have hsub := hS hp₀ hv
      have hmem : (-1 : ZMod 3) • ((v +ᵥ p₀) -ᵥ p₀) +ᵥ p₀ ∈ line[ZMod 3, p₀, v +ᵥ p₀] :=
        (mem_affineSpan_pair_zmod_three_iff p₀ (v +ᵥ p₀) _).mpr (Or.inr (Or.inr rfl))
      have hpt : (-1 : ZMod 3) • ((v +ᵥ p₀) -ᵥ p₀) +ᵥ p₀ = (-v) +ᵥ p₀ := by
        rw [vadd_vsub, neg_one_smul]
      exact hpt ▸ hsub hmem
    let W : Submodule (ZMod 3) V :=
      { carrier := {v : V | v +ᵥ p₀ ∈ S}
        zero_mem' := by simpa using hp₀
        add_mem' := by
          intro u w hu hw
          have hsub := hS hu hw
          have hmem : (-1 : ZMod 3) • ((w +ᵥ p₀) -ᵥ (u +ᵥ p₀)) +ᵥ (u +ᵥ p₀) ∈
              line[ZMod 3, u +ᵥ p₀, w +ᵥ p₀] :=
            (mem_affineSpan_pair_zmod_three_iff (u +ᵥ p₀) (w +ᵥ p₀) _).mpr (Or.inr (Or.inr rfl))
          have hpt : (-1 : ZMod 3) • ((w +ᵥ p₀) -ᵥ (u +ᵥ p₀)) +ᵥ (u +ᵥ p₀) =
              (-(u + w)) +ᵥ p₀ := by
            rw [vadd_vsub_vadd_cancel_right, vadd_vadd]
            congr 1
            have h11 : (1 : ZMod 3) + 1 = (-1 : ZMod 3) := by decide
            calc (-1 : ZMod 3) • (w - u) + u
                = -w + (1 : ZMod 3) • u + (1 : ZMod 3) • u := by simp [sub_eq_add_neg, add_comm]
              _ = -w + ((1 : ZMod 3) + 1) • u := by rw [add_assoc, ← add_smul]
              _ = -(u + w) := by rw [h11, neg_one_smul]; abel
          have hneg_mem : (-(u + w)) +ᵥ p₀ ∈ S := hpt ▸ hsub hmem
          simpa using hneg (-(u + w)) hneg_mem
        smul_mem' := by
          intro c v hv
          have hc : c = 0 ∨ c = 1 ∨ c = -1 := by clear hv; revert c; decide
          rcases hc with rfl | rfl | rfl
          · simpa using hp₀
          · simpa using hv
          · simpa using hneg v hv }
    let H : AffineSubspace (ZMod 3) P := mk' p₀ W
    have hSH : (H : Set P) = S := by
      ext x
      simp only [H, SetLike.mem_coe, mem_mk', W, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, vsub_vadd]
    have hEq : affineSpan (ZMod 3) S = H := by
      refine le_antisymm (affineSpan_le.mpr (fun x hx ↦ hSH.symm ▸ hx)) fun x hx ↦ ?_
      rw [← vsub_right_mem_direction_iff_mem (mem_affineSpan (ZMod 3) hp₀), direction_affineSpan]
      have hxS : x ∈ S := hSH ▸ hx
      exact vsub_mem_vectorSpan (ZMod 3) hxS hp₀
    rw [hEq, hSH]

/-- If a line-closed subset `S` over `ZMod 3` is contained in an affine subspace `H` and affinely
spans `H`, then `S = H`. -/
theorem eq_of_subset_of_affineSpan_le_of_isLineClosed {S : Set P} {H : AffineSubspace (ZMod 3) P}
    (hSH : S ⊆ H) (hspan : H ≤ affineSpan (ZMod 3) S) (hS : IsLineClosed (ZMod 3) S) :
    S = H := by
  have hEq : affineSpan (ZMod 3) S = H := le_antisymm (affineSpan_le.mpr hSH) hspan
  rw [eq_affineSpan_of_isLineClosed hS, hEq]

/-- If a line-closed subset `S` over `ZMod 3` affinely spans the whole space, then
`S = Set.univ`. -/
theorem eq_top_of_affineSpan_eq_top_of_isLineClosed {S : Set P}
    (hspan : affineSpan (ZMod 3) S = ⊤) (hS : IsLineClosed (ZMod 3) S) :
    S = Set.univ := by
  rw [eq_affineSpan_of_isLineClosed hS, hspan, top_coe]

end ZModThreeLines

/-! ### 3. Finite-Field Line Pencils and Incidence Counting -/

section FiniteFieldLineCounting

variable {K V P : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddTorsor V P]

variable (K P) in
/-- The finite set of all affine lines in a finite affine space `P` over a division ring `K`. -/
noncomputable def lines [Finite P] : Finset (AffineSubspace K P) := by
  classical
  let instP : Fintype P := Fintype.ofFinite P
  exact (Finset.univ (α := P)).offDiag.image fun pq ↦ line[K, pq.1, pq.2]

variable (K P) in
/-- Definitional unfolding of `AffineSubspace.lines`. -/
lemma lines_def [Finite P] :
    lines K P = by
      classical
      let instP : Fintype P := Fintype.ofFinite P
      exact (Finset.univ (α := P)).offDiag.image fun pq ↦ line[K, pq.1, pq.2] := by
  unfold lines
  rfl

/-- Membership characterization for `AffineSubspace.lines`. -/
@[simp, grind =]
lemma mem_lines_iff [Finite P] {L : AffineSubspace K P} : L ∈ lines K P ↔ L.IsLine := by
  classical
  simp only [lines, Finset.mem_image, Finset.mem_offDiag, Finset.mem_univ, true_and, Prod.exists]
  refine ⟨?_, fun hL ↦ ?_⟩
  · rintro ⟨p, q, hpq, rfl⟩
    exact isLine_affineSpan_pair hpq
  · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq⟩ := hL.nontrivial
    exact ⟨p, q, fun heq ↦ hpq (Subtype.ext heq), hL.eq_affineSpan_pair hp hq
      (fun heq ↦ hpq (Subtype.ext heq))⟩

variable (K) in
/-- The finite set of all affine lines in `P` passing through a point `p : P`. -/
noncomputable def linesThrough [Finite P] (p : P) : Finset (AffineSubspace K P) := by
  classical
  let instP : Fintype P := Fintype.ofFinite P
  exact (Finset.univ.erase p).image fun q ↦ line[K, p, q]

variable (K) in
/-- Definitional unfolding of `AffineSubspace.linesThrough`. -/
lemma linesThrough_def [Finite P] (p : P) :
    linesThrough K p = by
      classical
      let instP : Fintype P := Fintype.ofFinite P
      exact (Finset.univ.erase p).image fun q ↦ line[K, p, q] := by
  unfold linesThrough
  rfl

/-- Membership characterization for `AffineSubspace.linesThrough`. -/
@[simp, grind =]
lemma mem_linesThrough_iff [Finite P] {p : P} {L : AffineSubspace K P} :
    L ∈ linesThrough K p ↔ L.IsLine ∧ p ∈ L := by
  classical
  simp only [linesThrough, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  refine ⟨?_, fun ⟨hL, hpL⟩ ↦ ?_⟩
  · rintro ⟨q, hqp, rfl⟩
    exact ⟨isLine_affineSpan_pair hqp.symm, left_mem_affineSpan_pair K p q⟩
  · obtain ⟨q, hqL, hqp⟩ := hL.exists_ne_mem p
    exact ⟨q, hqp, hL.eq_affineSpan_pair hpL hqL hqp.symm⟩

/-- `linesThrough K p` is the filter of `lines K P` to lines containing `p`. -/
lemma linesThrough_eq_filter_lines [Finite P] (p : P) :
    linesThrough K p = by classical exact (lines K P).filter fun L ↦ p ∈ L := by
  classical
  ext L
  simp [mem_linesThrough_iff, mem_lines_iff]

/-- Affine equivalences map `linesThrough K p` onto `linesThrough K (e p)`. -/
theorem map_linesThrough_affineEquiv {V' P' : Type*} [AddCommGroup V'] [Module K V']
    [AddTorsor V' P'] [Finite P] [Finite P'] (e : P ≃ᵃ[K] P') (p : P) :
    (linesThrough K p).map
        ⟨fun L ↦ L.map e.toAffineMap, fun s₁ s₂ h ↦ by
          ext x; have := SetLike.ext_iff.mp h (e x); simpa [e.injective.eq_iff] using this⟩ =
      linesThrough K (e p) := by
  ext L'
  simp only [Finset.mem_map, mem_linesThrough_iff]
  refine ⟨?_, fun ⟨hL', hepL'⟩ ↦ ?_⟩
  · rintro ⟨L, ⟨hL, hpL⟩, rfl⟩
    exact ⟨hL.map e, mem_map.mpr ⟨p, hpL, rfl⟩⟩
  · refine ⟨L'.map e.symm.toAffineMap, ⟨hL'.map e.symm, mem_map.mpr ⟨e p, hepL', by simp⟩⟩, ?_⟩
    change (L'.map e.symm.toAffineMap).map e.toAffineMap = L'
    rw [map_map]
    ext x
    simp

/-- Affine equivalences preserve the cardinality of `linesThrough K p`. -/
theorem card_linesThrough_affineEquiv {V' P' : Type*} [AddCommGroup V'] [Module K V']
    [AddTorsor V' P'] [Finite P] [Finite P'] (e : P ≃ᵃ[K] P') (p : P) :
    (linesThrough K (e p)).card = (linesThrough K p).card := by
  rw [← map_linesThrough_affineEquiv e p, Finset.card_map]

/-- For a nonempty affine subspace `H` and `p : H`, the lines in `H` through `p` embed via
`AffineSubspace.map H.subtype` onto the lines in `P` through `(p : P)` contained in `H`. -/
theorem linesThrough_subtype_eq [Finite P] {H : AffineSubspace K P} [Nonempty H] (p : H) :
    (linesThrough K p).map
        ⟨fun L ↦ L.map H.subtype, fun s₁ s₂ h ↦ by
          ext x; have := SetLike.ext_iff.mp h (x : P); simpa using this⟩ =
      by classical exact (linesThrough K (p : P)).filter fun L ↦ L ≤ H := by
  classical
  ext L'
  simp only [Finset.mem_map, Finset.mem_filter, mem_linesThrough_iff]
  refine ⟨?_, fun ⟨⟨hL', hpL'⟩, hLH⟩ ↦ ?_⟩
  · rintro ⟨L, ⟨hL, hpL⟩, rfl⟩
    refine ⟨⟨(isLine_subtype_iff L).mp hL, mem_map.mpr ⟨p, hpL, rfl⟩⟩, fun x hx ↦ ?_⟩
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact y.property
  · have hEq : (L'.comap H.subtype).map H.subtype = L' := by
      ext x
      simp only [mem_map, mem_comap, subtype_apply, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hLH hx, hx⟩⟩
    refine ⟨L'.comap H.subtype, ⟨?_, hpL'⟩, hEq⟩
    rw [isLine_subtype_iff, hEq]
    exact hL'

/-- The number of lines in `H` through `p : H` equals the number of lines in `P` through `(p : P)`
contained in `H`. -/
theorem card_linesThrough_subtype [Finite P] {H : AffineSubspace K P} [Nonempty H] (p : H) :
    (linesThrough K p).card =
      by classical exact ((linesThrough K (p : P)).filter fun L ↦ L ≤ H).card := by
  rw [← linesThrough_subtype_eq p, Finset.card_map]

/-- Over any finite division ring `K`, `(Nat.card K - 1) * (linesThrough K p).card = Nat.card P - 1`
for every point `p : P`. -/
theorem mul_card_linesThrough_eq_natCard_sub_one [Finite K] [Finite P] (p : P) :
    (Nat.card K - 1) * (linesThrough K p).card = Nat.card P - 1 := by
  classical
  let instP : Fintype P := Fintype.ofFinite P
  let s : Finset P := Finset.univ.erase p
  have hmaps : ∀ q ∈ s, line[K, p, q] ∈ linesThrough K p := fun q hq ↦ by
    rw [mem_linesThrough_iff]
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    exact ⟨isLine_affineSpan_pair hqp.symm, left_mem_affineSpan_pair K p q⟩
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun q : P ↦ line[K, p, q]) hmaps
  have hs_card : s.card = Nat.card P - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Nat.card_eq_fintype_card]
  have hconst : ∀ L ∈ linesThrough K p,
      (s.filter fun q ↦ line[K, p, q] = L).card = Nat.card K - 1 := by
    intro L hL
    rw [mem_linesThrough_iff] at hL
    rcases hL with ⟨hL, hpL⟩
    have hfinL : Finite L := hL.finite
    let instL : Fintype L := Fintype.ofFinite L
    have hcardL : Fintype.card L = Nat.card K := by
      rw [← Nat.card_eq_fintype_card, hL.natCard_eq]
    have hbij : (s.filter fun q ↦ line[K, p, q] = L).card =
        (Finset.univ.erase (⟨p, hpL⟩ : L)).card := by
      refine Finset.card_bij (fun q hq ↦ ⟨q, ?_⟩) ?_ ?_ ?_
      · have hspan := (Finset.mem_filter.mp hq).2
        rw [← hspan]
        exact right_mem_affineSpan_pair K p q
      · intro q hq
        have hne : q ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
        exact Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro q₁ _ q₂ _ h
        exact congrArg Subtype.val h
      · rintro ⟨q, hqL⟩ hq
        have hne : q ≠ p := fun h ↦ (Finset.mem_erase.mp hq).1 (Subtype.ext h)
        refine ⟨q, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩, hL.eq_affineSpan_pair hpL hqL hne.symm⟩,
          rfl⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcardL]
  rw [hs_card, Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
  exact hfib.symm

/-- Over a finite division ring `K`, in any finite-dimensional affine space `P` modeled on `V`,
`(Nat.card K - 1) * (linesThrough K p).card = Nat.card K ^ Module.finrank K V - 1`. -/
theorem mul_card_linesThrough [Finite K] [FiniteDimensional K V] [Finite P] (p : P) :
    (Nat.card K - 1) * (linesThrough K p).card = Nat.card K ^ Module.finrank K V - 1 := by
  rw [mul_card_linesThrough_eq_natCard_sub_one p]
  have hP : Nat.card P = Nat.card K ^ Module.finrank K V := by
    have hfinTop : Module.Finite K (⊤ : AffineSubspace K P).direction :=
      Module.Finite.of_injective (⊤ : AffineSubspace K P).direction.subtype Subtype.val_injective
    have htop : Nat.card (⊤ : AffineSubspace K P) =
        Nat.card K ^ Module.finrank K (⊤ : AffineSubspace K P).direction :=
      natCard_eq_pow_finrank_direction ⟨p, mem_top K V p⟩
    have heqTop : Nat.card P = Nat.card (⊤ : AffineSubspace K P) :=
      Nat.card_congr (Equiv.Set.univ P).symm
    have : Nonempty P := ⟨p⟩
    rw [heqTop, htop, direction_top, finrank_top]
  rw [hP]

end FiniteFieldLineCounting

section ZModThreeLineCounting

variable {V P : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddTorsor V P]

/-- Over `ZMod 3`, the number of lines in a finite-dimensional affine space `P` passing through
any point `p : P` equals `(3 ^ Module.finrank (ZMod 3) V - 1) / 2`. -/
theorem card_linesThrough_zmod_three [FiniteDimensional (ZMod 3) V] [Finite P] (p : P) :
    (linesThrough (ZMod 3) p).card = (3 ^ Module.finrank (ZMod 3) V - 1) / 2 := by
  have hmul := mul_card_linesThrough (K := ZMod 3) (V := V) p
  have hcard : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  rw [hcard] at hmul
  omega

/-- Over `ZMod 3`, the number of lines in `Fin n → ZMod 3` passing through any point `p` equals
`(3 ^ n - 1) / 2`. -/
theorem card_linesThrough_fin_zmod_three (n : ℕ) (p : Fin n → ZMod 3) :
    (linesThrough (ZMod 3) p).card = (3 ^ n - 1) / 2 := by
  simpa [Module.finrank_fin_fun] using
    card_linesThrough_zmod_three (V := Fin n → ZMod 3) p

end ZModThreeLineCounting

end AffineSubspace

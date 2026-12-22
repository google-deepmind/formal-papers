module

public import PaperLib.LinearAlgebra.LinearSet.BlockingSet

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Essential Points, Minimal Blocking Sets, Brouwer–Schrijver Bound, and Szőnyi's Theorem

Essential points and inclusion-minimal projective blocking sets, small planar blocking sets, the
Brouwer–Schrijver affine blocking set lower bound (`|S| ≥ 2q - 1`), and Szőnyi's theorem on the
existence and uniqueness of a minimal `2`-blocking set contained in any planar `2`-blocking set of
cardinality at most `2q`.

## Main declarations

* `Projectivization.IsEssentialPoint`: predicate stating that `p ∈ B` and `B \ {p}` is not a
  `k`-blocking set, with `isEssentialPoint_def`, `isEssentialPoint_iff`,
  `IsEssentialPoint.mem`, `IsEssentialPoint.not_isBlockingSet_sdiff`,
  `isEssentialPoint_of_isTangentLineAt`, and
  `isEssentialPoint_finrank_sub_one_of_isTangentLineAt`.
* `Projectivization.IsMinimalBlockingSet`: predicate stating that `B` is a `k`-blocking set all
  of whose points are essential, with `isMinimalBlockingSet_def`, `isMinimalBlockingSet_iff`,
  `IsMinimalBlockingSet.isBlockingSet`, `IsMinimalBlockingSet.isEssentialPoint`,
  `isMinimalBlockingSet_iff_minimal`, and `exists_minimal_blockingSet_subset`.
* `Projectivization.IsSmallPlanarBlockingSet`: predicate stating that `B ⊆ ℙ K V` is a
  `2`-blocking set over a finite field `K` of order `q = Nat.card K` with
  `2 * B.ncard < 3 * (q + 1)`, with `isSmallPlanarBlockingSet_def`,
  `isSmallPlanarBlockingSet_iff`, `IsSmallPlanarBlockingSet.isBlockingSet`, and
  `IsSmallPlanarBlockingSet.two_mul_ncard_lt`.
* `Projectivization.brouwer_schrijver_affine_blocking_card`: the **Brouwer–Schrijver theorem**
  (1978) proving `2 * Nat.card K - 1 ≤ S.ncard` for every subset `S : Set (K × K)` meeting all
  affine lines `{(x, y) | a * x + b * y = c}` with `(a, b) ≠ (0, 0)` over a finite field `K`,
  proved via Alon's Combinatorial Nullstellensatz.
* `Projectivization.exists_unique_minimal_blockingSet_of_ncard_le_two_mul`: **Szőnyi's theorem**
  (1997) proving that in `ℙ K V` (`Module.finrank K V = 3`) over a finite field `K`, if
  `IsBlockingSet 2 B` and `B.ncard ≤ 2 * Nat.card K`, then `{p ∈ B | IsEssentialPoint 2 B p}`
  is the unique minimal `2`-blocking set contained in `B`.
* `Projectivization.exists_isSmallPlanarBlockingSet_and_isMinimalBlockingSet_fin_three_zmod_two`,
  `Projectivization.exists_not_isMinimalBlockingSet_and_essentialPoints_eq_fin_three_zmod_two`:
  concrete non-vacuity and separation witnesses in `ℙ (ZMod 2) (Fin 3 → ZMod 2)`.

## References

* Sam Adriaensen, Peter Sziklai, Zsuzsa Weiner, *A note on short minimal codes from
  subgeometries*, arXiv:2511.15372 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### Essential Points and Minimal Blocking Sets -/

section EssentialAndMinimal

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A point `p : ℙ K V` is an *essential point* of `B : Set (ℙ K V)` with respect to
`k`-blocking if `p ∈ B` and removing `p` destroys the `k`-blocking property:
`¬ IsBlockingSet k (B \ {p})`. -/
def IsEssentialPoint (k : ℕ) (B : Set (ℙ K V)) (p : ℙ K V) : Prop :=
  p ∈ B ∧ ¬ IsBlockingSet k (B \ {p})

/-- Definitional unfolding of `Projectivization.IsEssentialPoint`. -/
theorem isEssentialPoint_def (k : ℕ) (B : Set (ℙ K V)) (p : ℙ K V) :
    IsEssentialPoint k B p ↔ p ∈ B ∧ ¬ IsBlockingSet k (B \ {p}) :=
  Iff.rfl

@[simp, grind =] theorem isEssentialPoint_iff {k : ℕ} {B : Set (ℙ K V)} {p : ℙ K V} :
    IsEssentialPoint k B p ↔ p ∈ B ∧ ¬ IsBlockingSet k (B \ {p}) :=
  Iff.rfl

/-- An essential point of `B` belongs to `B`. -/
theorem IsEssentialPoint.mem {k : ℕ} {B : Set (ℙ K V)} {p : ℙ K V}
    (h : IsEssentialPoint k B p) : p ∈ B :=
  h.1

/-- Removing an essential point from `B` leaves a set that is not `k`-blocking. -/
theorem IsEssentialPoint.not_isBlockingSet_sdiff {k : ℕ} {B : Set (ℙ K V)} {p : ℙ K V}
    (h : IsEssentialPoint k B p) : ¬ IsBlockingSet k (B \ {p}) :=
  h.2

/-- Every point `p` admitting a tangent line `L` (`IsTangentLineAt L B p`) is an essential
point of `B` with respect to line-blocking (`k = 2`). -/
theorem isEssentialPoint_of_isTangentLineAt {L : Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V}
    (h : IsTangentLineAt L B p) : IsEssentialPoint 2 B p := by
  refine ⟨h.mem_set, fun hblk ↦ ?_⟩
  obtain ⟨q, hqL, hqB, hqp⟩ := (isBlockingSet_iff.mp hblk) L h.1
  have hq_eq : q ∈ ({p} : Set (ℙ K V)) := h.2 ▸ ⟨hqL, hqB⟩
  exact hqp hq_eq

/-- In a projective plane (`Module.finrank K V = 3`), every point admitting a tangent line to
`B` is an essential point of `B` with respect to hyperplane-blocking
(`k = Module.finrank K V - 1 = 2`). -/
theorem isEssentialPoint_finrank_sub_one_of_isTangentLineAt
    (hdim : Module.finrank K V = 3) {L : Subspace K V} {B : Set (ℙ K V)} {p : ℙ K V}
    (h : IsTangentLineAt L B p) : IsEssentialPoint (Module.finrank K V - 1) B p := by
  rw [hdim]
  exact isEssentialPoint_of_isTangentLineAt h

/-- A subset `B ⊆ ℙ K V` is a *minimal `k`-blocking set* if `B` is a `k`-blocking set and every
point of `B` is essential. -/
def IsMinimalBlockingSet (k : ℕ) (B : Set (ℙ K V)) : Prop :=
  IsBlockingSet k B ∧ ∀ p ∈ B, IsEssentialPoint k B p

/-- Definitional unfolding of `Projectivization.IsMinimalBlockingSet`. -/
theorem isMinimalBlockingSet_def (k : ℕ) (B : Set (ℙ K V)) :
    IsMinimalBlockingSet k B ↔ IsBlockingSet k B ∧ ∀ p ∈ B, IsEssentialPoint k B p :=
  Iff.rfl

@[simp, grind =] theorem isMinimalBlockingSet_iff {k : ℕ} {B : Set (ℙ K V)} :
    IsMinimalBlockingSet k B ↔ IsBlockingSet k B ∧ ∀ p ∈ B, IsEssentialPoint k B p :=
  Iff.rfl

/-- A minimal `k`-blocking set is a `k`-blocking set. -/
theorem IsMinimalBlockingSet.isBlockingSet {k : ℕ} {B : Set (ℙ K V)}
    (h : IsMinimalBlockingSet k B) : IsBlockingSet k B :=
  h.1

/-- Every point of a minimal `k`-blocking set is essential. -/
theorem IsMinimalBlockingSet.isEssentialPoint {k : ℕ} {B : Set (ℙ K V)}
    (h : IsMinimalBlockingSet k B) {p : ℙ K V} (hp : p ∈ B) : IsEssentialPoint k B p :=
  h.2 p hp

/-- `IsMinimalBlockingSet k B` is equivalent to set-inclusion minimality among `k`-blocking
sets. -/
theorem isMinimalBlockingSet_iff_minimal {k : ℕ} {B : Set (ℙ K V)} :
    IsMinimalBlockingSet k B ↔
      IsBlockingSet k B ∧ ∀ B' ⊆ B, IsBlockingSet k B' → B' = B := by
  refine ⟨fun h ↦ ⟨h.isBlockingSet, fun B' hsub hB' ↦ ?_⟩, fun ⟨hB, hmin⟩ ↦ ⟨hB, fun p hp ↦ ?_⟩⟩
  · apply Set.Subset.antisymm hsub
    intro p hpB
    by_contra hpB'
    have hsub' : B' ⊆ B \ {p} := fun q hq ↦ ⟨hsub hq, fun hqp ↦ hpB' (hqp ▸ hq)⟩
    exact (h.isEssentialPoint hpB).not_isBlockingSet_sdiff (hB'.mono hsub')
  · refine ⟨hp, fun hBsdiff ↦ ?_⟩
    have heq := hmin (B \ {p}) Set.sdiff_subset hBsdiff
    have hp_mem : p ∈ B \ {p} := heq.symm ▸ hp
    exact hp_mem.2 rfl

/-- Every finite `k`-blocking set `B ⊆ ℙ K V` contains a minimal `k`-blocking set `B' ⊆ B`. -/
theorem exists_minimal_blockingSet_subset {k : ℕ} {B : Set (ℙ K V)}
    (hfin : B.Finite) (hB : IsBlockingSet k B) :
    ∃ B' ⊆ B, IsMinimalBlockingSet k B' := by
  suffices ∀ n : ℕ, ∀ B : Set (ℙ K V), B.Finite → B.ncard = n → IsBlockingSet k B →
      ∃ B' ⊆ B, IsMinimalBlockingSet k B' from this _ B hfin rfl hB
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hfin hcard hB
    by_cases hmin : ∀ p ∈ B, IsEssentialPoint k B p
    · exact ⟨B, Set.Subset.rfl, hB, hmin⟩
    · push Not at hmin
      obtain ⟨p, hpB, hp_not⟩ := hmin
      have hBsdiff : IsBlockingSet k (B \ {p}) := by
        by_contra hnot
        exact hp_not ⟨hpB, hnot⟩
      have hfin' : (B \ {p}).Finite := hfin.sdiff
      have hpos : 0 < B.ncard := (Set.ncard_pos hfin).mpr ⟨p, hpB⟩
      have hlt : (B \ {p}).ncard < n := by
        rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hpB), Set.ncard_singleton, hcard]
        omega
      obtain ⟨B', hB'sub, hB'min⟩ := ih (B \ {p}).ncard hlt (B \ {p}) hfin' rfl hBsdiff
      exact ⟨B', hB'sub.trans Set.sdiff_subset, hB'min⟩

end EssentialAndMinimal

/-! ### Small Planar Blocking Sets -/

section SmallPlanar

/-- A point set `B : Set (ℙ K V)` over a field `K` (with `q = Nat.card K`) is a
*small planar blocking set* if `B` is a `2`-blocking set with `2 * B.ncard < 3 * (q + 1)`
(strictly smaller than `(3 / 2) * (q + 1)` when `K` is finite). -/
def IsSmallPlanarBlockingSet (K : Type*) [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] (B : Set (ℙ K V)) : Prop :=
  IsBlockingSet 2 B ∧ 2 * B.ncard < 3 * (Nat.card K + 1)

/-- Definitional unfolding of `Projectivization.IsSmallPlanarBlockingSet`. -/
theorem isSmallPlanarBlockingSet_def (K : Type*) [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] (B : Set (ℙ K V)) :
    IsSmallPlanarBlockingSet K B ↔ IsBlockingSet 2 B ∧ 2 * B.ncard < 3 * (Nat.card K + 1) :=
  Iff.rfl

@[simp, grind =] theorem isSmallPlanarBlockingSet_iff {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {B : Set (ℙ K V)} :
    IsSmallPlanarBlockingSet K B ↔ IsBlockingSet 2 B ∧ 2 * B.ncard < 3 * (Nat.card K + 1) :=
  Iff.rfl

/-- A small planar blocking set is a `2`-blocking set. -/
theorem IsSmallPlanarBlockingSet.isBlockingSet {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {B : Set (ℙ K V)}
    (h : IsSmallPlanarBlockingSet K B) : IsBlockingSet 2 B :=
  h.1

/-- The cardinality bound `2 * B.ncard < 3 * (Nat.card K + 1)` for a small planar blocking set. -/
theorem IsSmallPlanarBlockingSet.two_mul_ncard_lt {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {B : Set (ℙ K V)}
    (h : IsSmallPlanarBlockingSet K B) : 2 * B.ncard < 3 * (Nat.card K + 1) :=
  h.2

end SmallPlanar

/-! ### Brouwer–Schrijver Affine Blocking Set Lower Bound -/

section BrouwerSchrijver

private lemma pow_natCard_sub_one_eq_one {K : Type*} [Field K] [Finite K] {x : K} (hx : x ≠ 0) :
    x ^ (Nat.card K - 1) = 1 := by
  have : Fintype K := Fintype.ofFinite K
  have : DecidableEq K := Classical.decEq K
  let u : Kˣ := Units.mk0 x hx
  have hu : u ^ Fintype.card Kˣ = 1 := pow_card_eq_one
  have hcard : Fintype.card Kˣ = Nat.card K - 1 := by
    rw [Fintype.card_units, Nat.card_eq_fintype_card]
  rw [hcard] at hu
  exact congrArg Units.val hu

private lemma totalDegree_C_mul_X_pow_le {K : Type*} [CommRing K] [Nontrivial K]
    (c : K) (i : Fin 2) (k : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X i ^ k : MvPolynomial (Fin 2) K).totalDegree ≤ k := by
  open MvPolynomial in
  calc (C c * X i ^ k : MvPolynomial (Fin 2) K).totalDegree
      ≤ (C c).totalDegree + (X i ^ k : MvPolynomial (Fin 2) K).totalDegree := totalDegree_mul _ _
    _ = 0 + k := by rw [totalDegree_C, totalDegree_X_pow]
    _ = k := zero_add k

private lemma totalDegree_affineLinear_le_one {K : Type*} [CommRing K] [Nontrivial K] (p : K × K) :
    (MvPolynomial.C p.1 * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C p.2 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1 := by
  open MvPolynomial in
  let f₀ : MvPolynomial (Fin 2) K := C p.1 * X 0
  let f₁ : MvPolynomial (Fin 2) K := C p.2 * X 1
  have h1 : (f₀ + f₁ - C (1 : K)).totalDegree ≤ (f₀ + f₁).totalDegree := totalDegree_sub_C_le _ _
  have h2 : (f₀ + f₁).totalDegree ≤ max f₀.totalDegree f₁.totalDegree := totalDegree_add f₀ f₁
  have h3 : f₀.totalDegree ≤ 1 := by simpa [f₀] using totalDegree_C_mul_X_pow_le p.1 0 1
  have h4 : f₁.totalDegree ≤ 1 := by simpa [f₁] using totalDegree_C_mul_X_pow_le p.2 1 1
  rw [map_one] at h1
  change (f₀ + f₁ - 1).totalDegree ≤ 1
  omega

private lemma totalDegree_prod_affineLinear_le {K : Type*} [CommRing K] [Nontrivial K]
    (T : Finset (K × K)) :
    (∏ p ∈ T, (MvPolynomial.C p.1 * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C p.2 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 2) K)).totalDegree ≤
      T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
    calc ((MvPolynomial.C p.1 * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C p.2 * MvPolynomial.X 1 - 1) *
          ∏ r ∈ s, (MvPolynomial.C r.1 * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C r.2 * MvPolynomial.X 1 - 1)).totalDegree
        ≤ (MvPolynomial.C p.1 * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C p.2 * MvPolynomial.X 1 - 1).totalDegree +
          (∏ r ∈ s, (MvPolynomial.C r.1 * MvPolynomial.X (0 : Fin 2) +
            MvPolynomial.C r.2 * MvPolynomial.X 1 - 1)).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + s.card := Nat.add_le_add (totalDegree_affineLinear_le_one p) ih
      _ = s.card + 1 := Nat.add_comm 1 s.card

private lemma totalDegree_one_sub_X_pow {K : Type*} [CommRing K] [Nontrivial K]
    (i : Fin 2) {m : ℕ} (hm : 0 < m) :
    (1 - MvPolynomial.X i ^ m : MvPolynomial (Fin 2) K).totalDegree = m := by
  open MvPolynomial in
  have heq : (1 - X i ^ m : MvPolynomial (Fin 2) K) = - X i ^ m + C 1 := by
    rw [map_one, sub_eq_add_neg, add_comm]
  have hlt : (C (1 : K) : MvPolynomial (Fin 2) K).totalDegree <
      (- X i ^ m : MvPolynomial (Fin 2) K).totalDegree := by
    rw [totalDegree_C, totalDegree_neg, totalDegree_X_pow]
    exact hm
  rw [heq, totalDegree_add_eq_left_of_totalDegree_lt hlt, totalDegree_neg, totalDegree_X_pow]

/-- **Brouwer–Schrijver theorem (1978)**: over a finite field `K` of order `q = Nat.card K`, any
subset `S : Set (K × K)` meeting every affine line `{(x, y) | a * x + b * y = c}` with
`(a, b) ≠ (0, 0)` has cardinality at least `2 * Nat.card K - 1`. -/
theorem brouwer_schrijver_affine_blocking_card {K : Type*} [Field K] [Finite K]
    {S : Set (K × K)}
    (hS : ∀ (a b c : K), (a, b) ≠ (0, 0) → ∃ p ∈ S, a * p.1 + b * p.2 = c) :
    2 * Nat.card K - 1 ≤ S.ncard := by
  classical
  have : Fintype K := Fintype.ofFinite K
  open MvPolynomial in
  have hq_gt : 1 < Nat.card K := Finite.one_lt_card
  set q : ℕ := Nat.card K
  set m : ℕ := q - 1
  have hm_pos : 0 < m := by omega
  by_contra hlt
  push Not at hlt
  obtain ⟨p₀, hp₀, _⟩ := hS 1 0 0 (by simp)
  let shift : K × K → K × K := fun p ↦ (p.1 - p₀.1, p.2 - p₀.2)
  have hshift_inj : Function.Injective shift := by
    intro p p' h
    exact Prod.ext (sub_left_inj.mp (congrArg Prod.fst h)) (sub_left_inj.mp (congrArg Prod.snd h))
  let S' : Set (K × K) := shift '' S
  have h0S' : (0, 0) ∈ S' := ⟨p₀, hp₀, by simp [shift]⟩
  have hS'_card : S'.ncard = S.ncard := Set.ncard_image_of_injective S hshift_inj
  have hS'_blk : ∀ (a b c : K), (a, b) ≠ (0, 0) → ∃ p ∈ S', a * p.1 + b * p.2 = c := by
    intro a b c hab
    obtain ⟨p, hpS, hp_eq⟩ := hS a b (c + (a * p₀.1 + b * p₀.2)) hab
    refine ⟨shift p, ⟨p, hpS, rfl⟩, ?_⟩
    dsimp only [shift]
    linear_combination hp_eq
  let T : Finset (K × K) := (Set.toFinite (S' \ {(0, 0)})).toFinset
  have hT_card : T.card ≤ 2 * q - 3 := by
    have h1 : T.card = (S' \ {(0, 0)}).ncard := (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
    have h2 : (S' \ {(0, 0)}).ncard = S'.ncard - 1 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr h0S'), Set.ncard_singleton]
    omega
  let lin : K × K → MvPolynomial (Fin 2) K := fun p ↦ C p.1 * X 0 + C p.2 * X 1 - 1
  let P : MvPolynomial (Fin 2) K := ∏ p ∈ T, lin p
  let c₀ : K := (-1 : K) ^ T.card
  let Q : MvPolynomial (Fin 2) K := C c₀ * (1 - X 0 ^ m) * (1 - X 1 ^ m)
  let F : MvPolynomial (Fin 2) K := P - Q
  have heval_zero : ∀ s : Fin 2 → K, eval s F = 0 := by
    intro s
    by_cases hs0 : s 0 = 0 ∧ s 1 = 0
    · have hP : eval s P = c₀ := by
        simp only [P, map_prod, lin, map_sub, map_add, map_mul, eval_C, eval_X, map_one,
          hs0.1, hs0.2, mul_zero, add_zero, zero_sub, Finset.prod_const, c₀]
      have hQ : eval s Q = c₀ := by simp [Q, hs0.1, hs0.2, zero_pow (Nat.ne_of_gt hm_pos)]
      simp [F, hP, hQ]
    · have hab : (s 0, s 1) ≠ (0, 0) := fun h ↦ hs0 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      obtain ⟨p, hpS', hp_eq⟩ := hS'_blk (s 0) (s 1) 1 hab
      have hp0 : p ≠ (0, 0) := by rintro rfl; simp at hp_eq
      have hpT : p ∈ T := (Set.Finite.mem_toFinset _).mpr ⟨hpS', hp0⟩
      have hlin_p : eval s (lin p) = 0 := by
        simp only [lin, map_sub, map_add, map_mul, eval_C, eval_X, map_one]
        linear_combination hp_eq
      have hP : eval s P = 0 := by
        simp only [P, map_prod]; exact Finset.prod_eq_zero hpT hlin_p
      have hQ_fac : (1 - s 0 ^ m) * (1 - s 1 ^ m) = 0 := by
        by_cases hs0' : s 0 = 0
        · rw [pow_natCard_sub_one_eq_one (fun h ↦ hs0 ⟨hs0', h⟩), sub_self, mul_zero]
        · rw [pow_natCard_sub_one_eq_one hs0', sub_self, zero_mul]
      have hQ : eval s Q = 0 := by
        simp only [Q, map_mul, map_sub, map_one, map_pow, eval_C, eval_X]
        rw [mul_assoc, hQ_fac, mul_zero]
      simp [F, hP, hQ]
  let t : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 m
  have ht0 : t 0 = m := by simp [t]
  have ht1 : t 1 = m := by simp [t]
  have ht_deg : Finsupp.degree t = 2 * q - 2 := by
    rw [map_add Finsupp.degree, Finsupp.degree_single, Finsupp.degree_single]; omega
  have hP_deg : P.totalDegree < 2 * q - 2 := by
    have hle := totalDegree_prod_affineLinear_le T
    change P.totalDegree ≤ T.card at hle; omega
  have hc₀_ne : c₀ ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hQ_deg : Q.totalDegree = 2 * q - 2 := by
    have h0_deg := totalDegree_one_sub_X_pow (K := K) 0 hm_pos
    have h1_deg := totalDegree_one_sub_X_pow (K := K) 1 hm_pos
    have h0_ne : (1 - X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) K) ≠ 0 := fun h ↦ by
      rw [h, totalDegree_zero] at h0_deg; omega
    have h1_ne : (1 - X (1 : Fin 2) ^ m : MvPolynomial (Fin 2) K) ≠ 0 := fun h ↦ by
      rw [h, totalDegree_zero] at h1_deg; omega
    have hc_ne : (C c₀ : MvPolynomial (Fin 2) K) ≠ 0 := C_ne_zero.mpr hc₀_ne
    have hc0_ne : (C c₀ * (1 - X (0 : Fin 2) ^ m) : MvPolynomial (Fin 2) K) ≠ 0 :=
      mul_ne_zero hc_ne h0_ne
    dsimp only [Q]
    rw [totalDegree_mul_of_isDomain hc0_ne h1_ne,
      totalDegree_mul_of_isDomain hc_ne h0_ne, totalDegree_C, h0_deg, h1_deg]
    omega
  have hF_deg : F.totalDegree = Finsupp.degree t := by
    have hnegQ_deg : (-Q).totalDegree = 2 * q - 2 := by rw [totalDegree_neg, hQ_deg]
    have hF_eq : F = P + (-Q) := sub_eq_add_neg P Q
    rw [hF_eq, totalDegree_add_eq_right_of_totalDegree_lt (by omega), hnegQ_deg, ht_deg]
  have hP_coeff : P.coeff t = 0 :=
    coeff_eq_zero_of_totalDegree_lt (by change P.totalDegree < Finsupp.degree t; omega)
  have hQ_coeff : Q.coeff t = c₀ := by
    have hQ_exp : Q = C c₀ - C c₀ * X 0 ^ m - C c₀ * X 1 ^ m +
        C c₀ * (X 0 ^ m * X 1 ^ m) := by dsimp only [Q]; ring
    have hd0 : (C c₀ : MvPolynomial (Fin 2) K).totalDegree < Finsupp.degree t := by
      rw [totalDegree_C]; omega
    have hd1 : (C c₀ * X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) K).totalDegree <
        Finsupp.degree t :=
      lt_of_le_of_lt (totalDegree_C_mul_X_pow_le c₀ 0 m) (by omega)
    have hd2 : (C c₀ * X (1 : Fin 2) ^ m : MvPolynomial (Fin 2) K).totalDegree <
        Finsupp.degree t :=
      lt_of_le_of_lt (totalDegree_C_mul_X_pow_le c₀ 1 m) (by omega)
    have hc0 : (C c₀ : MvPolynomial (Fin 2) K).coeff t = 0 := coeff_eq_zero_of_totalDegree_lt hd0
    have hc1 : (C c₀ * X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) K).coeff t = 0 :=
      coeff_eq_zero_of_totalDegree_lt hd1
    have hc2 : (C c₀ * X (1 : Fin 2) ^ m : MvPolynomial (Fin 2) K).coeff t = 0 :=
      coeff_eq_zero_of_totalDegree_lt hd2
    have hmon : (C c₀ * (X (0 : Fin 2) ^ m * X 1 ^ m) : MvPolynomial (Fin 2) K) =
        monomial t c₀ := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        C_mul_monomial, mul_one]
    rw [hQ_exp]
    change (C c₀ : MvPolynomial (Fin 2) K).coeff t -
        (C c₀ * X (0 : Fin 2) ^ m : MvPolynomial (Fin 2) K).coeff t -
        (C c₀ * X (1 : Fin 2) ^ m : MvPolynomial (Fin 2) K).coeff t +
        (C c₀ * (X (0 : Fin 2) ^ m * X 1 ^ m) : MvPolynomial (Fin 2) K).coeff t = c₀
    rw [hc0, hc1, hc2, hmon, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    ring
  have hF_coeff : F.coeff t ≠ 0 := by
    change P.coeff t - Q.coeff t ≠ 0
    rw [hP_coeff, hQ_coeff, zero_sub]
    exact neg_ne_zero.mpr hc₀_ne
  obtain ⟨s, _, hs_ne⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero F t hF_coeff hF_deg
    (fun _ ↦ Finset.univ) (fun i ↦ by fin_cases i <;> simp [ht0, ht1, m, q, Fintype.card_pos])
  exact hs_ne (heval_zero s)

end BrouwerSchrijver

/-! ### Szőnyi's Theorem on Unique Minimal Planar Blocking Sets of Size `≤ 2q` -/

section SzonyiUniqueMinimal

private def infinityLine (K : Type*) [Field K] : Subspace K (Fin 3 → K) :=
  (LinearMap.ker (LinearMap.proj (2 : Fin 3))).projectivization

private lemma submodule_infinityLine (K : Type*) [Field K] :
    (infinityLine K).submodule = LinearMap.ker (LinearMap.proj (2 : Fin 3)) :=
  Subspace.submodule.apply_symm_apply _

private lemma finrank_infinityLine (K : Type*) [Field K] :
    Module.finrank K (infinityLine K).submodule = 2 := by
  rw [submodule_infinityLine]
  have hsurj : Function.Surjective (LinearMap.proj (2 : Fin 3) : (Fin 3 → K) →ₗ[K] K) :=
    fun r ↦ ⟨![0, 0, r], rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.proj (2 : Fin 3) : (Fin 3 → K) →ₗ[K] K)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h
  omega

private lemma mem_infinityLine_mk_iff {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0) :
    mk K v hv ∈ infinityLine K ↔ v 2 = 0 := by
  rw [← Subspace.mem_submodule_iff _ hv, submodule_infinityLine, LinearMap.mem_ker,
    LinearMap.proj_apply]

private lemma affineVec_ne_zero {K : Type*} [Field K] (x y : K) : (![x, y, 1] : Fin 3 → K) ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  simp at h2

private def affineChart {K : Type*} [Field K] (p : K × K) : ℙ K (Fin 3 → K) :=
  mk K ![p.1, p.2, 1] (affineVec_ne_zero p.1 p.2)

private lemma affineChart_injective {K : Type*} [Field K] :
    Function.Injective (affineChart (K := K)) := by
  intro p p' h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp h
  have h2 : (c : K) * 1 = 1 := by simpa using congrFun hc 2
  have hc1 : (c : K) = 1 := mul_one (c : K) ▸ h2
  have h0 : (c : K) * p'.1 = p.1 := by simpa using congrFun hc 0
  have h1 : (c : K) * p'.2 = p.2 := by simpa using congrFun hc 1
  rw [hc1, one_mul] at h0 h1
  exact Prod.ext h0.symm h1.symm

private lemma exists_affineChart_eq_of_notMem_infinityLine {K : Type*} [Field K]
    {q : ℙ K (Fin 3 → K)} (hq : q ∉ infinityLine K) :
    ∃ p : K × K, affineChart p = q := by
  induction q using ind with
  | h v hv =>
    have hv2 : v 2 ≠ 0 := fun h0 ↦ hq ((mem_infinityLine_mk_iff hv).mpr h0)
    refine ⟨((v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1), ?_⟩
    rw [affineChart, mk_eq_mk_iff']
    refine ⟨Units.mk0 (v 2)⁻¹ (inv_ne_zero hv2), ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · simp [inv_mul_cancel₀ hv2]

private lemma exists_tangentLine_mem_infinityLine {K : Type*} [Field K] [Finite K]
    {B : Set (ℙ K (Fin 3 → K))} (hB : IsBlockingSet 2 B)
    (hdiff : (B \ (infinityLine K : Set (ℙ K (Fin 3 → K)))).ncard ≤ 2 * Nat.card K - 2) :
    ∃ (L' : Subspace K (Fin 3 → K)) (p : ℙ K (Fin 3 → K)),
      p ∈ infinityLine K ∧ IsTangentLineAt L' B p := by
  have hq_gt : 1 < Nat.card K := Finite.one_lt_card
  let S : Set (K × K) :=
    affineChart ⁻¹' (B \ (infinityLine K : Set (ℙ K (Fin 3 → K))))
  have himg : affineChart '' S = B \ (infinityLine K : Set (ℙ K (Fin 3 → K))) := by
    ext q
    simp only [Set.mem_image, Set.mem_preimage, S]
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨p, hp, rfl⟩; exact hp
    · obtain ⟨p, rfl⟩ := exists_affineChart_eq_of_notMem_infinityLine hq.2
      exact ⟨p, hq, rfl⟩
  have hS_card : S.ncard < 2 * Nat.card K - 1 := by
    rw [← Set.ncard_image_of_injective S affineChart_injective, himg]
    omega
  have hnot_blk : ¬ ∀ (a b c : K), (a, b) ≠ (0, 0) → ∃ p ∈ S, a * p.1 + b * p.2 = c :=
    fun h ↦ (not_le_of_gt hS_card) (brouwer_schrijver_affine_blocking_card h)
  push Not at hnot_blk
  obtain ⟨a, b, c, hab, hmiss⟩ := hnot_blk
  let φ : (Fin 3 → K) →ₗ[K] K :=
    a • LinearMap.proj (0 : Fin 3) + b • LinearMap.proj 1 - c • LinearMap.proj 2
  let L' : Subspace K (Fin 3 → K) := (LinearMap.ker φ).projectivization
  have hL'_sub : L'.submodule = LinearMap.ker φ := Subspace.submodule.apply_symm_apply _
  have hφ_surj : Function.Surjective φ := by
    intro r
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext ha hb0)
      refine ⟨![0, b⁻¹ * r, 0], ?_⟩
      simp [φ, ha, mul_inv_cancel_left₀ hb]
    · refine ⟨![a⁻¹ * r, 0, 0], ?_⟩
      simp [φ, mul_inv_cancel_left₀ ha]
  have hL'_dim : Module.finrank K L'.submodule = 2 := by
    rw [hL'_sub]
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega
  have hL'_ne : L' ≠ infinityLine K := by
    intro heq
    have hsub_eq : LinearMap.ker φ = LinearMap.ker (LinearMap.proj (2 : Fin 3)) := by
      rw [← hL'_sub, ← submodule_infinityLine, heq]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext ha hb0)
      have hmem : (![0, 1, 0] : Fin 3 → K) ∈ LinearMap.ker φ := by rw [hsub_eq]; rfl
      rw [LinearMap.mem_ker] at hmem; simp [φ, ha, hb] at hmem
    · have hmem : (![1, 0, 0] : Fin 3 → K) ∈ LinearMap.ker φ := by rw [hsub_eq]; rfl
      rw [LinearMap.mem_ker] at hmem; simp [φ, ha] at hmem
  have hL'_miss : ∀ q ∈ L', q ∈ B → q ∈ infinityLine K := by
    intro q hqL' hqB
    by_contra hq_inf
    obtain ⟨p, rfl⟩ := exists_affineChart_eq_of_notMem_infinityLine hq_inf
    have hmem_ker : ![p.1, p.2, 1] ∈ LinearMap.ker φ := by
      rw [← hL'_sub]; exact (Subspace.mem_submodule_iff L' (affineVec_ne_zero p.1 p.2)).mpr hqL'
    rw [LinearMap.mem_ker] at hmem_ker
    have heq : a * p.1 + b * p.2 - c = 0 := by simpa [φ] using hmem_ker
    exact hmiss p ⟨hqB, hq_inf⟩ (sub_eq_zero.mp heq)
  obtain ⟨p, hpL', hpB⟩ := (isBlockingSet_iff.mp hB) L' hL'_dim
  have hp_inf : p ∈ infinityLine K := hL'_miss p hpL' hpB
  have hinf_dim : Module.finrank K (infinityLine K ⊓ L').submodule = 1 := by
    have hgrass := Subspace.finrank_sup_add_finrank_inf_eq (infinityLine K) L'
    rw [finrank_infinityLine, hL'_dim] at hgrass
    have hsup_le : Module.finrank K (infinityLine K ⊔ L').submodule ≤ 3 := by
      have h := Submodule.finrank_le (infinityLine K ⊔ L').submodule
      rwa [Module.finrank_fin_fun] at h
    have hsub_le : (infinityLine K ⊓ L').submodule ≤ (infinityLine K).submodule := by
      rw [Subspace.submodule_inf]; exact inf_le_left
    have hlt : (infinityLine K ⊓ L').submodule < (infinityLine K).submodule := by
      refine lt_of_le_of_ne hsub_le fun heq ↦ hL'_ne ?_
      rw [Subspace.submodule_inf, inf_eq_left] at heq
      exact Subspace.submodule.injective
        (Submodule.eq_of_le_of_finrank_eq heq ((finrank_infinityLine K).trans hL'_dim.symm)).symm
    have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
    rw [finrank_infinityLine] at hfin_lt
    omega
  have hmeet_eq : ∀ q ∈ infinityLine K, q ∈ L' →
      q.submodule = (infinityLine K ⊓ L').submodule := by
    intro q hq1 hq2
    apply Submodule.eq_of_le_of_finrank_eq
    · have hq_in : q ∈ (infinityLine K ⊓ L').submodule.projectivization := by
        rw [Submodule.projectivization, Subspace.submodule.symm_apply_apply]; exact ⟨hq1, hq2⟩
      exact (Submodule.mem_projectivization_iff_submodule_le _ q).mp hq_in
    · rw [q.finrank_submodule, hinf_dim]
  refine ⟨L', p, hp_inf, hL'_dim, ?_⟩
  ext q
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨hqL', hqB⟩ ↦ ?_, fun hq ↦ hq ▸ ⟨hpL', hpB⟩⟩
  exact submodule_injective
    ((hmeet_eq q (hL'_miss q hqL' hqB) hqL').trans (hmeet_eq p hp_inf hpL').symm)

private lemma exists_line_equiv_infinityLine {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {L : Subspace K V}
    (hL : Module.finrank K L.submodule = 2) :
    ∃ e : V ≃ₗ[K] (Fin 3 → K),
      Subspace.map e.toLinearMap e.injective L = infinityLine K := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L.submodule
  have hW_dim : Module.finrank K W = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L.submodule W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hL, hdim] at h; omega
  let bL : Module.Basis (Fin 2) K L.submodule := Module.finBasisOfFinrankEq K L.submodule hL
  let bW : Module.Basis (Fin 1) K W := Module.finBasisOfFinrankEq K W hW_dim
  let g : (Fin 3 → K) →ₗ[K] V :=
    (LinearMap.proj (0 : Fin 3)).smulRight (bL 0 : V) +
      (LinearMap.proj (1 : Fin 3)).smulRight (bL 1 : V) +
      (LinearMap.proj (2 : Fin 3)).smulRight (bW 0 : V)
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsum : c 0 • (bL 0 : V) + c 1 • (bL 1 : V) + c 2 • (bW 0 : V) = 0 := by simpa [g] using hc
    have heq_neg : c 0 • (bL 0 : V) + c 1 • (bL 1 : V) = -(c 2 • (bW 0 : V)) :=
      eq_neg_of_add_eq_zero_left hsum
    have hLW : c 0 • (bL 0 : V) + c 1 • (bL 1 : V) ∈ L.submodule ⊓ W :=
      ⟨L.submodule.add_mem (L.submodule.smul_mem _ (bL 0).property) (L.submodule.smul_mem _
          (bL 1).property),
        heq_neg ▸ W.neg_mem (W.smul_mem _ (bW 0).property)⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hLW
    have hc2_vec : c 2 • (bW 0 : V) = 0 := neg_eq_zero.mp (heq_neg ▸ hLW)
    have hc2 : c 2 = 0 := (smul_eq_zero.mp hc2_vec).resolve_right
      (fun h0 ↦ bW.ne_zero 0 (Subtype.ext h0))
    have hli := Fintype.linearIndependent_iff.mp bL.linearIndependent
    have hsum2 : ∑ i : Fin 2, ![c 0, c 1] i • bL i = 0 := by
      rw [Fin.sum_univ_two]; exact Subtype.ext hLW
    have hc0 : c 0 = 0 := by simpa using hli ![c 0, c 1] hsum2 0
    have hc1 : c 1 = 0 := by simpa using hli ![c 0, c 1] hsum2 1
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> assumption
  have hg_surj : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, hdim])).mp hg_inj
  let φ : (Fin 3 → K) ≃ₗ[K] V := LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
  refine ⟨φ.symm, ?_⟩
  apply Subspace.submodule.injective
  rw [Subspace.submodule_map, submodule_infinityLine]
  apply Submodule.eq_of_le_of_finrank_eq
  · intro w hw
    obtain ⟨u, huL, rfl⟩ := Submodule.mem_map.mp hw
    have htop : (⟨u, huL⟩ : L.submodule) ∈ Submodule.span K (Set.range bL) := by
      rw [bL.span_eq]; trivial
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp htop
    have ha' : a 0 • (bL 0 : V) + a 1 • (bL 1 : V) = u := by
      have := congrArg Subtype.val ha; rwa [Fin.sum_univ_two] at this
    have hu_eq : u = φ ![a 0, a 1, 0] := by
      change u = g ![a 0, a 1, 0]; dsimp only [g]; simp [ha']
    change φ.symm u ∈ LinearMap.ker (LinearMap.proj (2 : Fin 3))
    rw [hu_eq, φ.symm_apply_apply, LinearMap.mem_ker]; rfl
  · rw [(φ.symm.submoduleMap L.submodule).finrank_eq.symm, hL,
      ← submodule_infinityLine, finrank_infinityLine]

/-- **Szőnyi's theorem (1997)**: in a projective plane `ℙ K V` (`Module.finrank K V = 3`) over a
finite field `K` of order `q = Nat.card K`, if `B : Set (ℙ K V)` is a `2`-blocking set with
`B.ncard ≤ 2 * Nat.card K`, then `{p ∈ B | IsEssentialPoint 2 B p}` is a minimal `2`-blocking
set, and it is the **unique** minimal `2`-blocking set contained in `B`. -/
theorem exists_unique_minimal_blockingSet_of_ncard_le_two_mul
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hB : IsBlockingSet 2 B) (hcard : B.ncard ≤ 2 * Nat.card K) :
    IsMinimalBlockingSet 2 {p ∈ B | IsEssentialPoint 2 B p} ∧
      ∀ B' ⊆ B, IsMinimalBlockingSet 2 B' → B' = {p ∈ B | IsEssentialPoint 2 B p} := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  let E : Set (ℙ K V) := {p ∈ B | IsEssentialPoint 2 B p}
  have hE_blk : IsBlockingSet 2 E := by
    intro L hL
    have hLB_ne : ((L : Set (ℙ K V)) ∩ B).Nonempty := hB L hL
    by_cases hLB_le : ((L : Set (ℙ K V)) ∩ B).ncard ≤ 1
    · have hLB_pos : 0 < ((L : Set (ℙ K V)) ∩ B).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr hLB_ne
      obtain ⟨p, hp_eq⟩ := Set.ncard_eq_one.mp (by omega : ((L : Set (ℙ K V)) ∩ B).ncard = 1)
      have hp_mem : p ∈ ({p} : Set (ℙ K V)) := rfl
      rw [← hp_eq] at hp_mem
      exact ⟨p, hp_mem.1, hp_mem.2, isEssentialPoint_of_isTangentLineAt ⟨hL, hp_eq⟩⟩
    · have hpart : ((L : Set (ℙ K V)) ∩ B).ncard + (B \ (L : Set (ℙ K V))).ncard = B.ncard := by
        rw [Set.inter_comm]
        exact Set.ncard_inter_add_ncard_sdiff_eq_ncard B (L : Set (ℙ K V)) (Set.toFinite B)
      have hdiff_le : (B \ (L : Set (ℙ K V))).ncard ≤ 2 * Nat.card K - 2 := by omega
      obtain ⟨e, heL⟩ := exists_line_equiv_infinityLine hdim hL
      let B₁ : Set (ℙ K (Fin 3 → K)) := mapEquiv e '' B
      have hB₁_blk : IsBlockingSet 2 B₁ := (isBlockingSet_mapEquiv_image_iff e).mpr hB
      have himg_diff : mapEquiv e '' (B \ (L : Set (ℙ K V))) =
          B₁ \ (infinityLine K : Set (ℙ K (Fin 3 → K))) := by
        rw [Set.image_sdiff (mapEquiv e).injective, ← heL, Subspace.coe_map]; rfl
      have hB₁_diff : (B₁ \ (infinityLine K : Set (ℙ K (Fin 3 → K)))).ncard ≤
          2 * Nat.card K - 2 := by
        rw [← himg_diff, Set.ncard_image_of_injective _ (mapEquiv e).injective]; exact hdiff_le
      obtain ⟨L', q, hq_inf, hq_tang⟩ := exists_tangentLine_mem_infinityLine hB₁_blk hB₁_diff
      let p : ℙ K V := (mapEquiv e).symm q
      have hpL : p ∈ L := by
        have hq_map : mapEquiv e p ∈ Subspace.map e.toLinearMap e.injective L := by
          rw [(mapEquiv e).apply_symm_apply, heL]; exact hq_inf
        obtain ⟨p', hp'L, hp'q⟩ := (Subspace.mem_map_iff _ _ _).mp hq_map
        exact ((mapEquiv e).injective hp'q) ▸ hp'L
      have htang_p : IsTangentLineAt (Subspace.map e.symm.toLinearMap e.symm.injective L') B p := by
        have h1 := (isTangentLineAt_mapEquiv_iff e.symm).mpr hq_tang
        have himg_B : mapEquiv e.symm '' B₁ = B := by
          dsimp only [B₁]
          rw [← mapEquiv_symm, ← Set.image_comp, Equiv.symm_comp_self, Set.image_id]
        have hp_eq : mapEquiv e.symm q = p := by dsimp only [p]; rw [mapEquiv_symm]
        rwa [himg_B, hp_eq] at h1
      have hp_ess : IsEssentialPoint 2 B p := isEssentialPoint_of_isTangentLineAt htang_p
      exact ⟨p, hpL, hp_ess.mem, hp_ess⟩
  have hE_min : IsMinimalBlockingSet 2 E := ⟨hE_blk, fun p hpE ↦ ⟨hpE, fun hEsdiff ↦
    hpE.2.not_isBlockingSet_sdiff (hEsdiff.mono (Set.sdiff_subset_sdiff_left fun _ h ↦ h.1))⟩⟩
  refine ⟨hE_min, fun B' hB'B hB'min ↦ ?_⟩
  have hEB' : E ⊆ B' := fun p hpE ↦ by
    by_contra hpB'
    exact hpE.2.not_isBlockingSet_sdiff
      (hB'min.isBlockingSet.mono fun q hq ↦ ⟨hB'B hq, fun hqp ↦ hpB' (hqp ▸ hq)⟩)
  exact ((isMinimalBlockingSet_iff_minimal.mp hB'min).2 E hEB' hE_blk).symm

end SzonyiUniqueMinimal

/-! ### Concrete Non-Vacuity and Separation Witnesses in `ℙ (ZMod 2) (Fin 3 → ZMod 2)` -/

section ConcreteWitnesses

private lemma stdF2_ne_zero (i : Fin 3) : (Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2) ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp at hi

private def stdF2Point (i : Fin 3) : ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
  mk (ZMod 2) (Pi.single i 1) (stdF2_ne_zero i)

private lemma stdF2Point_ne_of_ne {i j : Fin 3} (hij : i ≠ j) :
    stdF2Point i ≠ stdF2Point j := by
  dsimp only [stdF2Point]
  intro heq
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 2) _ _ _ _).mp heq
  have hi := congrFun hc i
  simp [Pi.single_eq_of_ne hij] at hi

private lemma stdF2Point_notMem_joinLine {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) :
    stdF2Point k ∉ joinLine (stdF2Point i) (stdF2Point j) := by
  intro hk
  dsimp only [stdF2Point] at hk
  rw [← Subspace.mem_submodule_iff _ (stdF2_ne_zero k), submodule_joinLine, submodule_mk,
    submodule_mk, Submodule.mem_sup] at hk
  obtain ⟨u, hu, v, hv, huv⟩ := hk
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h := congrFun huv k
  simp [Pi.single_eq_of_ne hik.symm, Pi.single_eq_of_ne hjk.symm] at h

private noncomputable def stdF2Line : Subspace (ZMod 2) (Fin 3 → ZMod 2) :=
  joinLine (stdF2Point 0) (stdF2Point 1)

private lemma finrank_stdF2Line : Module.finrank (ZMod 2) stdF2Line.submodule = 2 :=
  finrank_submodule_joinLine_eq_two_iff.mpr (stdF2Point_ne_of_ne (by decide))

private lemma ncard_stdF2Line : (stdF2Line : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))).ncard = 3 := by
  rw [ncard_subspace_eq_qSum, finrank_stdF2Line, Nat.card_zmod, qSum_succ, qSum_one]
  norm_num

private lemma isMinimalBlockingSet_stdF2Line :
    IsMinimalBlockingSet 2 (stdF2Line : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) := by
  have hdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  refine ⟨?_, fun p hp ↦ ⟨hp, fun hblk ↦ ?_⟩⟩
  · apply isBlockingSet_subspace_of_le
    rw [hdim, finrank_stdF2Line]
    omega
  · have hbb := bose_burton_card_le (by omega : 1 ≤ 2) (by rw [hdim]; omega) hblk
    rw [hdim, Nat.card_zmod, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hp),
      Set.ncard_singleton, ncard_stdF2Line] at hbb
    simp [qSum_succ] at hbb

/-- In the Fano plane `ℙ (ZMod 2) (Fin 3 → ZMod 2)`, a projective line (`3` points) is both a
small planar blocking set (`2 * 3 < 3 * (2 + 1)`) and a minimal `2`-blocking set. -/
theorem exists_isSmallPlanarBlockingSet_and_isMinimalBlockingSet_fin_three_zmod_two :
    ∃ B : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      IsSmallPlanarBlockingSet (ZMod 2) B ∧ IsMinimalBlockingSet 2 B := by
  refine ⟨(stdF2Line : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))),
    ⟨isMinimalBlockingSet_stdF2Line.isBlockingSet, ?_⟩, isMinimalBlockingSet_stdF2Line⟩
  rw [ncard_stdF2Line, Nat.card_zmod]
  omega

/-- Adding one off-line point to a projective line in `ℙ (ZMod 2) (Fin 3 → ZMod 2)` yields a
`4`-point `2`-blocking set (`4 ≤ 2 * 2`) that is not minimal, whose essential points coincide
strictly with the `3`-point line. -/
theorem exists_not_isMinimalBlockingSet_and_essentialPoints_eq_fin_three_zmod_two :
    ∃ (L : Subspace (ZMod 2) (Fin 3 → ZMod 2)) (B : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))),
      IsBlockingSet 2 B ∧
        B.ncard ≤ 2 * Nat.card (ZMod 2) ∧
        ¬ IsMinimalBlockingSet 2 B ∧
        (L : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ⊂ B ∧
        {p ∈ B | IsEssentialPoint 2 B p} = (L : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) := by
  let B : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)) :=
    (stdF2Line : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ∪ {stdF2Point 2}
  have hp₂ : stdF2Point 2 ∉ (stdF2Line : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) :=
    stdF2Point_notMem_joinLine (by decide) (by decide)
  have hcardB : B.ncard = 4 := by
    dsimp only [B]
    rw [Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hp₂) (Set.toFinite _) (Set.toFinite _),
      ncard_stdF2Line, Set.ncard_singleton]
  have hblkB : IsBlockingSet 2 B :=
    isMinimalBlockingSet_stdF2Line.isBlockingSet.mono Set.subset_union_left
  have hle4 : B.ncard ≤ 2 * Nat.card (ZMod 2) := by rw [hcardB, Nat.card_zmod]
  have hssub : (stdF2Line : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ⊂ B :=
    ⟨Set.subset_union_left, fun hsub ↦ hp₂ (hsub (Or.inr rfl))⟩
  have hnot_min : ¬ IsMinimalBlockingSet 2 B := by
    intro hminB
    have hsdiff : B \ {stdF2Point 2} = (stdF2Line : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, B]
      refine ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_right hne, fun hx ↦ ⟨Or.inl hx, fun h ↦ hp₂ (h ▸ hx)⟩⟩
    exact (hminB.isEssentialPoint (Or.inr rfl : stdF2Point 2 ∈ B)).not_isBlockingSet_sdiff
      (hsdiff ▸ isMinimalBlockingSet_stdF2Line.isBlockingSet)
  have hdim : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := Module.finrank_fin_fun (ZMod 2)
  have huniq := (exists_unique_minimal_blockingSet_of_ncard_le_two_mul hdim hblkB hle4).2
    (stdF2Line : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2))) Set.subset_union_left
    isMinimalBlockingSet_stdF2Line
  exact ⟨stdF2Line, B, hblkB, hle4, hnot_min, hssub, huniq.symm⟩

end ConcreteWitnesses

end Projectivization

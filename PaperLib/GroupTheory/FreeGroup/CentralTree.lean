module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Rank
public import TauCeti.Data.List.CommonPrefix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.FreeGroup.Rank
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# The Central Tree Property, Free Bases, and Word-Metric Counting in Free Groups

This module develops the central tree property for tuples in a free group `FreeGroup α`,
proves that every tuple satisfying the central tree property freely generates a free subgroup
of rank equal to the tuple size, and establishes exact and asymptotic counting formulas for
word-metric spheres, balls, and prefix-sharing subsets in finitely generated free groups.

## Main declarations

- `FreeGroup.signedElem`: maps a signed index `(i, b) : ι × Bool` to `u i` or `(u i)⁻¹`.
- `FreeGroup.lcp`: longest common prefix length of the reduced words of two elements of
  `FreeGroup α`, together with the exact product formula `FreeGroup.toWord_mul_eq_take_append_drop`
  and the self-overlap bound `FreeGroup.two_mul_lcp_self_inv_lt`.
- `FreeGroup.HasCentralTreeProperty`: pairwise cancellation bound
  `2 * lcp (signedElem u p) (signedElem u q) < min (u p.1).toWord.length (u q.1).toWord.length`
  for all distinct signed indices `p ≠ q`.
- `FreeGroup.tupleMinLength`, `FreeGroup.tupleMaxLcp`,
  `FreeGroup.hasCentralTreeProperty_of_two_mul_tupleMaxLcp_lt`: uniform finite-tuple extrema
  and implication into `FreeGroup.HasCentralTreeProperty`.
- `FreeGroup.lift_injective_of_hasCentralTreeProperty`, `FreeGroup.centralTreeBasis`,
  `FreeGroup.rank_closure_eq_nat_card_of_hasCentralTreeProperty`,
  `FreeGroup.rank_closure_eq_of_hasCentralTreeProperty`: injectivity of `FreeGroup.lift u`,
  explicit `FreeGroupBasis` of `Subgroup.closure (Set.range u)`, and exact rank formula.
- `FreeGroup.wordSphere`, `FreeGroup.wordBall`, `FreeGroup.wordSphereFinset`,
  `FreeGroup.wordBallFinset`: word-metric spheres and balls as sets and finite sets.
- `FreeGroup.card_wordSphereFinset_zero`, `FreeGroup.card_wordSphereFinset_succ`,
  `FreeGroup.card_wordBallFinset`, `FreeGroup.card_wordBallFinset_mul_sub_one_add_one`,
  `FreeGroup.card_wordBallFinset_ge_pow`, `FreeGroup.card_wordBallFinset_le_two_mul_pow`,
  `FreeGroup.card_wordBallFinset_le_mul_pow`, `FreeGroup.card_wordBallFinset_mul_pow_le`:
  exact and two-sided exponential cardinality formulas for spheres and balls.
- `FreeGroup.card_wordSphereFinset_lcp_ge_eq`, `FreeGroup.card_wordSphereFinset_lcp_ge`,
  `FreeGroup.card_wordSphereFinset_lcp_inv_ge`, `FreeGroup.card_wordBallFinset_lcp_ge_sum`,
  `FreeGroup.card_wordBallFinset_lcp_ge`, `FreeGroup.card_wordBallFinset_lcp_inv_ge_sum`,
  `FreeGroup.card_wordBallFinset_lcp_inv_ge`, `FreeGroup.card_wordSphereFinset_lcp_self_inv_ge`:
  exact and upper-bound prefix-sharing counts on spheres and balls.

## References

* Alex Bishop, Michal Ferov, *Density of Metric Small Cancellation in Finitely Presented
  Groups*, arXiv:2002.07356 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FreeGroup

section SignedElem

variable {α ι : Type*}

/-- Given a family $u : \iota \to F_\alpha$ and a signed index $p = (i, b) \in \iota \times
\mathrm{Bool}$, `signedElem u p` equals $u(i)$ if $b = \mathrm{true}$ and $u(i)^{-1}$ if
$b = \mathrm{false}$. -/
def signedElem (u : ι → FreeGroup α) (p : ι × Bool) : FreeGroup α :=
  if p.2 then u p.1 else (u p.1)⁻¹

/-- Definitional unfolding of `FreeGroup.signedElem`. -/
lemma signedElem_def (u : ι → FreeGroup α) (p : ι × Bool) :
    signedElem u p = if p.2 then u p.1 else (u p.1)⁻¹ := rfl

@[simp, grind =]
lemma signedElem_true (u : ι → FreeGroup α) (i : ι) : signedElem u (i, true) = u i := rfl

@[simp, grind =]
lemma signedElem_false (u : ι → FreeGroup α) (i : ι) : signedElem u (i, false) = (u i)⁻¹ := rfl

@[simp, grind =]
lemma signedElem_inv (u : ι → FreeGroup α) (p : ι × Bool) :
    (signedElem u p)⁻¹ = signedElem u (p.1, !p.2) := by
  rcases p with ⟨i, _ | _⟩ <;> simp [signedElem]

@[simp, grind =]
lemma length_toWord_signedElem [DecidableEq α] (u : ι → FreeGroup α) (p : ι × Bool) :
    (signedElem u p).toWord.length = (u p.1).toWord.length := by
  rcases p with ⟨i, _ | _⟩ <;> simp [signedElem]

@[simp, grind =]
lemma norm_signedElem [DecidableEq α] (u : ι → FreeGroup α) (p : ι × Bool) :
    norm (signedElem u p) = norm (u p.1) := by
  rcases p with ⟨i, _ | _⟩ <;> simp [signedElem]

/-- Evaluating `FreeGroup.lift u` on a one-letter word `mk [p]` yields `signedElem u p`. -/
theorem lift_mk_singleton_central_tree (u : ι → FreeGroup α) (p : ι × Bool) :
    lift u (mk [p]) = signedElem u p := by
  rcases p with ⟨i, _ | _⟩
  · change lift u ((of i)⁻¹) = (u i)⁻¹
    simp
  · change lift u (of i) = u i
    simp

/-- The range of `FreeGroup.lift u` equals `Subgroup.closure (Set.range u)`. -/
theorem range_lift (u : ι → FreeGroup α) :
    (lift u).range = Subgroup.closure (Set.range u) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    induction w using FreeGroup.induction_on with
    | one =>
      rw [MonoidHom.map_one]
      exact Subgroup.one_mem _
    | of i =>
      rw [lift_apply_of]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    | inv_of i _ =>
      rw [MonoidHom.map_inv, lift_apply_of]
      exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨i, rfl⟩)
    | mul x y hx hy =>
      rw [MonoidHom.map_mul]
      exact Subgroup.mul_mem _ hx hy
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨of i, by simp⟩

private lemma invRev_take_eq_drop (l : List (α × Bool)) (n : ℕ) :
    (invRev l).take n = invRev (l.drop (l.length - n)) := by
  simp only [invRev, List.take_reverse, List.map_drop, List.length_map]

private lemma isReduced_take {l : List (α × Bool)} (hl : IsReduced l) (n : ℕ) :
    IsReduced (l.take n) :=
  hl.infix (List.take_prefix n l).isInfix

private lemma isReduced_drop {l : List (α × Bool)} (hl : IsReduced l) (n : ℕ) :
    IsReduced (l.drop n) :=
  hl.infix (List.drop_suffix n l).isInfix

private lemma card_filter_inv_eq {S : Finset (FreeGroup α)}
    (hS : ∀ w, w⁻¹ ∈ S ↔ w ∈ S) (P : FreeGroup α → Prop) [DecidablePred P] :
    (S.filter fun w ↦ P w⁻¹).card = (S.filter P).card := by
  refine Finset.card_bij (fun w _ ↦ w⁻¹) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨(hS w).mpr hw.1, hw.2⟩
  · intro w₁ _ w₂ _ h
    exact inv_injective h
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    exact ⟨w⁻¹, ⟨(hS w).mpr hw.1, by simpa using hw.2⟩, inv_inv w⟩

end SignedElem

section LCP

variable {α : Type*} [DecidableEq α]

/-- The length of the longest common prefix of the reduced words of two elements of
`FreeGroup α`. -/
def lcp (x y : FreeGroup α) : ℕ :=
  List.commonPrefixLength x.toWord y.toWord

/-- Definitional unfolding of `FreeGroup.lcp`. -/
lemma lcp_def (x y : FreeGroup α) : lcp x y = List.commonPrefixLength x.toWord y.toWord := rfl

/-- Longest common prefix length is symmetric. -/
theorem lcp_comm (x y : FreeGroup α) : lcp x y = lcp y x :=
  List.commonPrefixLength_comm x.toWord y.toWord

@[simp, grind =]
lemma lcp_self (x : FreeGroup α) : lcp x x = x.toWord.length :=
  List.commonPrefixLength_self x.toWord

@[simp, grind =]
lemma lcp_one_left (x : FreeGroup α) : lcp 1 x = 0 :=
  List.commonPrefixLength_nil_left x.toWord

@[simp, grind =]
lemma lcp_one_right (x : FreeGroup α) : lcp x 1 = 0 :=
  List.commonPrefixLength_nil_right x.toWord

/-- A natural number $n$ is at most `lcp x y` if and only if both reduced words have length at
least $n$ and agree on their first $n$ letters. -/
theorem le_lcp_iff {x y : FreeGroup α} {n : ℕ} :
    n ≤ lcp x y ↔ n ≤ x.toWord.length ∧ n ≤ y.toWord.length ∧ x.toWord.take n = y.toWord.take n :=
  List.le_commonPrefixLength_iff

/-- `lcp x y` does not exceed the reduced word length of `x`. -/
theorem lcp_le_length_left (x y : FreeGroup α) : lcp x y ≤ x.toWord.length :=
  List.commonPrefixLength_le_length_left x.toWord y.toWord

/-- `lcp x y` does not exceed the reduced word length of `y`. -/
theorem lcp_le_length_right (x y : FreeGroup α) : lcp x y ≤ y.toWord.length :=
  List.commonPrefixLength_le_length_right x.toWord y.toWord

/-- The reduced words of `x` and `y` agree on their prefix of length `lcp x y`. -/
theorem take_lcp_eq (x y : FreeGroup α) :
    x.toWord.take (lcp x y) = y.toWord.take (lcp x y) :=
  List.take_commonPrefixLength_eq x.toWord y.toWord

/-- The ultrametric inequality for longest common prefix lengths in a free group. -/
theorem min_lcp_le (x y z : FreeGroup α) : min (lcp x y) (lcp y z) ≤ lcp x z :=
  List.min_commonPrefixLength_le x.toWord y.toWord z.toWord

/-- The Gromov-product identity relating `norm (x⁻¹ * y)` and `lcp x y`. -/
theorem norm_inv_mul_add_two_mul_lcp (x y : FreeGroup α) :
    norm (x⁻¹ * y) + 2 * lcp x y = norm x + norm y :=
  norm_inv_mul_add_two_mul_commonPrefixLength x y

/-- The reduced word of `x * y` is obtained by deleting the last `d = lcp x⁻¹ y` letters of
`x.toWord` and the first `d` letters of `y.toWord`, and concatenating the remainders. -/
theorem toWord_mul_eq_take_append_drop (x y : FreeGroup α) :
    (x * y).toWord = x.toWord.take (x.toWord.length - lcp x⁻¹ y) ++ y.toWord.drop (lcp x⁻¹ y) := by
  set d := lcp x⁻¹ y
  have hd_left : d ≤ x.toWord.length := by
    simpa [toWord_inv, invRev_length] using lcp_le_length_left x⁻¹ y
  have hd_right : d ≤ y.toWord.length := lcp_le_length_right x⁻¹ y
  have htake : (invRev x.toWord).take d = y.toWord.take d := by
    simpa [toWord_inv] using take_lcp_eq x⁻¹ y
  set x₁ := x.toWord.take (x.toWord.length - d)
  set x₂ := x.toWord.drop (x.toWord.length - d)
  set y₂ := y.toWord.drop d
  have hx_split : x₁ ++ x₂ = x.toWord := List.take_append_drop (x.toWord.length - d) x.toWord
  have hinv_x₂ : invRev x₂ = y.toWord.take d := by
    rw [← htake, invRev_take_eq_drop]
  have hmul : x * y = mk (x₁ ++ y₂) := by
    calc
      x * y = mk x.toWord * mk y.toWord := by rw [mk_toWord, mk_toWord]
      _ = mk (x₁ ++ x₂) * mk (y.toWord.take d ++ y₂) := by
        rw [hx_split, List.take_append_drop]
      _ = mk x₁ * mk x₂ * ((mk x₂)⁻¹ * mk y₂) := by
        rw [← hinv_x₂, ← mul_mk, ← mul_mk, ← inv_mk]
      _ = mk x₁ * mk y₂ := by
        rw [mul_assoc, ← mul_assoc (mk x₂), mul_inv_cancel, one_mul]
      _ = mk (x₁ ++ y₂) := mul_mk
  have hred : IsReduced (x₁ ++ y₂) := by
    refine List.isChain_append.2 ⟨isReduced_take isReduced_toWord _,
      isReduced_drop isReduced_toWord _, fun a ha b hb hne ↦ ?_⟩
    by_contra hbool
    have hcontra : d + 1 ≤ lcp x⁻¹ y := by
      have ha_inv : (invRev x₁).head? = some (a.1, !a.2) := by
        simp [invRev, List.head?_reverse, Option.mem_def.mp ha]
      have hab : b = (a.1, !a.2) := by
        rcases a with ⟨a₁, a₂⟩
        rcases b with ⟨b₁, b₂⟩
        simp only [Prod.mk.injEq] at hne hbool ⊢
        exact ⟨hne.symm, by cases a₂ <;> cases b₂ <;> simp_all⟩
      have hlen_x₁ : 1 ≤ x₁.length := by
        cases hnil : x₁ with
        | nil => simp [hnil] at ha
        | cons _ _ => simp
      have hlen_y₂ : 1 ≤ y₂.length := by
        cases hnil : y₂ with
        | nil => simp [hnil] at hb
        | cons _ _ => simp
      have hd1_left : d + 1 ≤ x⁻¹.toWord.length := by
        have hx₁_len : x₁.length = x.toWord.length - d := by
          simp [x₁]
        simp only [toWord_inv, invRev_length]
        omega
      have hd1_right : d + 1 ≤ y.toWord.length := by
        have hy₂_len : y₂.length = y.toWord.length - d := List.length_drop
        omega
      rw [le_lcp_iff]
      refine ⟨hd1_left, hd1_right, ?_⟩
      have hinv_split : x⁻¹.toWord = invRev x₂ ++ invRev x₁ := by
        rw [toWord_inv, ← hx_split, invRev_append]
      have hy_split : y.toWord = y.toWord.take d ++ y₂ := (List.take_append_drop d y.toWord).symm
      have hlen_inv_x₂ : (invRev x₂).length = d := by
        rw [invRev_length]
        simp only [x₂, List.length_drop]
        omega
      have hlen_ytake : (y.toWord.take d).length = d := List.length_take_of_le hd_right
      have htake_inv : x⁻¹.toWord.take (d + 1) = invRev x₂ ++ [(a.1, !a.2)] := by
        rw [hinv_split, List.take_append, hlen_inv_x₂, Nat.add_sub_cancel_left]
        rw [List.take_of_length_le (by omega)]
        congr 1
        cases hxs : invRev x₁ with
        | nil => simp [hxs] at ha_inv
        | cons hd tl =>
          simp only [hxs, List.head?_cons, Option.some.injEq] at ha_inv
          simp [ha_inv]
      have htake_y : y.toWord.take (d + 1) = y.toWord.take d ++ [b] := by
        conv_lhs => rw [hy_split]
        rw [List.take_append, hlen_ytake, Nat.add_sub_cancel_left]
        rw [List.take_of_length_le (by omega)]
        congr 1
        cases hys : y₂ with
        | nil => simp [hys] at hb
        | cons hd tl =>
          have hb' := Option.mem_def.mp hb
          simp only [hys, List.head?_cons, Option.some.injEq] at hb'
          simp [hb']
      rw [htake_inv, htake_y, hinv_x₂, hab]
    omega
  rw [hmul, toWord_mk, hred.reduce_eq]

/-- In a product `x * y`, the prefix of `x.toWord` of length `x.toWord.length - lcp x⁻¹ y`
survives as a prefix of `(x * y).toWord`. -/
theorem take_sub_lcp_prefix_toWord_mul (x y : FreeGroup α) :
    x.toWord.take (x.toWord.length - lcp x⁻¹ y) <+: (x * y).toWord := by
  rw [toWord_mul_eq_take_append_drop]
  exact List.prefix_append _ _

/-- For every nontrivial element `x : FreeGroup α`, a reduced word and its inverse share strictly
fewer than half of their letters as a common prefix. -/
theorem two_mul_lcp_self_inv_lt {x : FreeGroup α} (hx : x ≠ 1) :
    2 * lcp x x⁻¹ < x.toWord.length := by
  by_contra h
  push Not at h
  set n := x.toWord.length
  have hn_pos : 0 < n := List.length_pos_of_ne_nil (by simpa using hx)
  set c := lcp x x⁻¹
  have htake : x.toWord.take c = (invRev x.toWord).take c := by
    simpa [toWord_inv] using take_lcp_eq x x⁻¹
  have hget : ∀ i (hi : i < c) (hi' : i < n) (hj' : n - 1 - i < n),
      x.toWord[i]'hi' = ((x.toWord[n - 1 - i]'hj').1, !(x.toWord[n - 1 - i]'hj').2) := by
    intro i hi hi' hj'
    have h1 : (x.toWord.take c)[i]'(by simp; omega) = x.toWord[i]'hi' := List.getElem_take
    have h2 : ((invRev x.toWord).take c)[i]'(by simp [invRev_length]; omega) =
        (invRev x.toWord)[i]'(by simp [invRev_length]; omega) := List.getElem_take
    have h3 : (invRev x.toWord)[i]'(by simp [invRev_length]; omega) =
        ((x.toWord[n - 1 - i]'hj').1, !(x.toWord[n - 1 - i]'hj').2) := by
      simp [invRev, List.getElem_reverse, n]
    rw [← h1, ← h3, ← h2]
    congr 1
  by_cases hpar : n % 2 = 0
  · set m := n / 2
    have hm_pos : 1 ≤ m := by omega
    have hm_le_c : m ≤ c := by omega
    have hmid := hget (m - 1) (by omega) (by omega) (by omega)
    have hidx : n - 1 - (m - 1) = m := by omega
    have hchain := (List.isChain_iff_getElem.1 (isReduced_toWord (x := x))) (m - 1) (by omega)
    have hstep : m - 1 + 1 = m := by omega
    simp only [hstep] at hchain
    have hmid' : x.toWord[m - 1]'(by omega) =
        ((x.toWord[m]'(by omega)).1, !(x.toWord[m]'(by omega)).2) := by
      simpa [hidx] using hmid
    have hbool : (x.toWord[m - 1]'(by omega)).2 = (x.toWord[m]'(by omega)).2 :=
      hchain (by simp [hmid'])
    rw [hmid'] at hbool
    cases hval : (x.toWord[m]'(by omega)).2 <;> simp [hval] at hbool
  · set m := n / 2
    have hm_lt_c : m < c := by omega
    have hmid := hget m hm_lt_c (by omega) (by omega)
    have hidx : n - 1 - m = m := by omega
    have hself : x.toWord[m]'(by omega) =
        ((x.toWord[m]'(by omega)).1, !(x.toWord[m]'(by omega)).2) := by
      simpa [hidx] using hmid
    have hbool : (x.toWord[m]'(by omega)).2 = !(x.toWord[m]'(by omega)).2 :=
      congrArg Prod.snd hself
    cases hval : (x.toWord[m]'(by omega)).2 <;> simp [hval] at hbool

end LCP

section CentralTreeProperty

variable {α ι : Type*} [DecidableEq α]

/-- A tuple `u : ι → FreeGroup α` has the **central tree property** if for any two distinct signed
indices `p ≠ q : ι × Bool`, twice the longest common prefix length of `signedElem u p` and
`signedElem u q` is strictly smaller than `min (u p.1).toWord.length (u q.1).toWord.length`. -/
def HasCentralTreeProperty (u : ι → FreeGroup α) : Prop :=
  ∀ p q : ι × Bool, p ≠ q →
    2 * lcp (signedElem u p) (signedElem u q) < min (u p.1).toWord.length (u q.1).toWord.length

/-- Definitional unfolding of `FreeGroup.HasCentralTreeProperty`. -/
lemma hasCentralTreeProperty_def (u : ι → FreeGroup α) :
    HasCentralTreeProperty u =
      (∀ p q : ι × Bool, p ≠ q →
        2 * lcp (signedElem u p) (signedElem u q) <
          min (u p.1).toWord.length (u q.1).toWord.length) := rfl

/-- Characterization of `FreeGroup.HasCentralTreeProperty`. -/
@[grind =]
lemma hasCentralTreeProperty_iff (u : ι → FreeGroup α) :
    HasCentralTreeProperty u ↔
      ∀ p q : ι × Bool, p ≠ q →
        2 * lcp (signedElem u p) (signedElem u q) <
          min (u p.1).toWord.length (u q.1).toWord.length := Iff.rfl

namespace HasCentralTreeProperty

variable {u : ι → FreeGroup α}

/-- Pairwise longest common prefix bound from the central tree property. -/
lemma two_mul_lcp_lt (hu : HasCentralTreeProperty u) {p q : ι × Bool} (hpq : p ≠ q) :
    2 * lcp (signedElem u p) (signedElem u q) <
      min (u p.1).toWord.length (u q.1).toWord.length :=
  hu p q hpq

/-- Every element in a tuple with the central tree property has positive reduced word length. -/
lemma toWord_length_pos (hu : HasCentralTreeProperty u) (i : ι) :
    0 < (u i).toWord.length := by
  have h := hu (i, true) (i, false) (by simp)
  simp only [min_self] at h
  omega

/-- Every element in a tuple with the central tree property is nontrivial. -/
lemma ne_one (hu : HasCentralTreeProperty u) (i : ι) : u i ≠ 1 := by
  intro h
  have hpos := hu.toWord_length_pos i
  simp [h] at hpos

/-- Every signed element of a tuple with the central tree property is nontrivial. -/
lemma signedElem_ne_one (hu : HasCentralTreeProperty u) (p : ι × Bool) :
    signedElem u p ≠ 1 := by
  rcases p with ⟨i, _ | _⟩
  · simpa using hu.ne_one i
  · simpa using hu.ne_one i

/-- The signed elements of a tuple with the central tree property are pairwise distinct. -/
theorem signedElem_injective (hu : HasCentralTreeProperty u) :
    Function.Injective (signedElem u) := by
  intro p q hpq
  by_contra hne
  have hlt := hu p q hne
  rw [hpq, lcp_self, length_toWord_signedElem] at hlt
  omega

/-- A tuple with the central tree property is injective. -/
theorem injective (hu : HasCentralTreeProperty u) : Function.Injective u := by
  intro i j hij
  have h : (i, true) = (j, true) := hu.signedElem_injective (by simpa using hij)
  exact congrArg Prod.fst h

/-- Pulling back a tuple with the central tree property along an injective reindexing preserves
the central tree property. -/
theorem comp_injective {ι' : Type*} (hu : HasCentralTreeProperty u) {f : ι' → ι}
    (hf : Function.Injective f) :
    HasCentralTreeProperty (u ∘ f) := by
  intro p q hpq
  have hpq' : (f p.1, p.2) ≠ (f q.1, q.2) := by
    intro h
    rcases p with ⟨i, b₁⟩
    rcases q with ⟨j, b₂⟩
    simp only [Prod.mk.injEq] at h
    exact hpq (Prod.ext (hf h.1) h.2)
  have h1 : signedElem (u ∘ f) p = signedElem u (f p.1, p.2) := by
    rcases p with ⟨i, _ | _⟩ <;> rfl
  have h2 : signedElem (u ∘ f) q = signedElem u (f q.1, q.2) := by
    rcases q with ⟨j, _ | _⟩ <;> rfl
  rw [h1, h2]
  exact hu (f p.1, p.2) (f q.1, q.2) hpq'

end HasCentralTreeProperty

/-- Reindexing by an equivalence preserves the central tree property. -/
theorem hasCentralTreeProperty_comp_equiv_iff {ι' : Type*} (u : ι → FreeGroup α) (e : ι' ≃ ι) :
    HasCentralTreeProperty (u ∘ e) ↔ HasCentralTreeProperty u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_injective e.injective⟩
  have h' := h.comp_injective e.symm.injective
  have heq : (u ∘ e) ∘ e.symm = u := by
    funext i
    simp
  rwa [heq] at h'

/-- Positive witness: the canonical generators `FreeGroup.of : α → FreeGroup α` satisfy the
central tree property for any alphabet `α` (in particular on nontrivial alphabets such as
`Fin 2`). -/
theorem hasCentralTreeProperty_of :
    HasCentralTreeProperty (of : α → FreeGroup α) := by
  intro p q hpq
  have hword : ∀ r : α × Bool, (signedElem (of : α → FreeGroup α) r).toWord = [r] := by
    rintro ⟨a, _ | _⟩ <;> simp [invRev]
  rw [lcp_def, hword p, hword q]
  simp [hpq]

/-- Negative witness: over any nontrivial index type `ι`, a constant tuple never satisfies the
central tree property. -/
theorem not_hasCentralTreeProperty_const [Nontrivial ι] (x : FreeGroup α) :
    ¬ HasCentralTreeProperty (fun _ : ι ↦ x) := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hlt := h (i, true) (j, true) (by simp [hij])
  simp only [signedElem_true, lcp_self, min_self] at hlt
  omega

section FiniteTupleExtrema

variable [Fintype ι]

/-- The minimum reduced word length of a nonempty finite tuple in `FreeGroup α`. -/
def tupleMinLength [Nonempty ι] (u : ι → FreeGroup α) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i).toWord.length

/-- Definitional unfolding of `FreeGroup.tupleMinLength`. -/
lemma tupleMinLength_def [Nonempty ι] (u : ι → FreeGroup α) :
    tupleMinLength u = Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i).toWord.length := rfl

/-- `tupleMinLength u` is at most the reduced word length of each component `u i`. -/
lemma tupleMinLength_le [Nonempty ι] (u : ι → FreeGroup α) (i : ι) :
    tupleMinLength u ≤ (u i).toWord.length :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- A natural number `k` is at most `tupleMinLength u` iff every entry of `u` has word length at
least `k`. -/
@[grind =]
theorem le_tupleMinLength_iff [Nonempty ι] (u : ι → FreeGroup α) {k : ℕ} :
    k ≤ tupleMinLength u ↔ ∀ i : ι, k ≤ (u i).toWord.length := by
  simp [tupleMinLength_def]

/-- A natural number `k` is strictly less than `tupleMinLength u` iff every entry of `u` has word
length strictly greater than `k`. -/
@[grind =]
theorem lt_tupleMinLength_iff [Nonempty ι] (u : ι → FreeGroup α) {k : ℕ} :
    k < tupleMinLength u ↔ ∀ i : ι, k < (u i).toWord.length := by
  simp [tupleMinLength_def]

/-- The maximum longest common prefix length over all pairs of distinct signed indices `p ≠ q`
in a finite tuple `u : ι → FreeGroup α`. -/
noncomputable def tupleMaxLcp (u : ι → FreeGroup α) : ℕ := by
  classical
  exact Finset.univ.sup fun p : ι × Bool ↦
    Finset.univ.sup fun q : ι × Bool ↦
      if p = q then 0 else lcp (signedElem u p) (signedElem u q)

/-- Definitional unfolding of `FreeGroup.tupleMaxLcp` under decidable equality on `ι`. -/
lemma tupleMaxLcp_def [DecidableEq ι] (u : ι → FreeGroup α) :
    tupleMaxLcp u = Finset.univ.sup fun p : ι × Bool ↦
      Finset.univ.sup fun q : ι × Bool ↦
        if p = q then 0 else lcp (signedElem u p) (signedElem u q) := by
  unfold tupleMaxLcp
  congr!

/-- For distinct signed indices `p ≠ q`, `lcp (signedElem u p) (signedElem u q)` is at most
`tupleMaxLcp u`. -/
theorem lcp_le_tupleMaxLcp (u : ι → FreeGroup α) {p q : ι × Bool} (hpq : p ≠ q) :
    lcp (signedElem u p) (signedElem u q) ≤ tupleMaxLcp u := by
  classical
  unfold tupleMaxLcp
  refine le_trans ?_ (Finset.le_sup (f := fun p' : ι × Bool ↦
    Finset.univ.sup fun q' : ι × Bool ↦
      if p' = q' then 0 else lcp (signedElem u p') (signedElem u q')) (Finset.mem_univ p))
  have h := Finset.le_sup (f := fun q' : ι × Bool ↦
    if p = q' then 0 else lcp (signedElem u p) (signedElem u q')) (Finset.mem_univ q)
  simpa [hpq] using h

/-- `tupleMaxLcp u ≤ k` iff every pair of distinct signed elements of `u` has common prefix length
at most `k`. -/
@[grind =]
theorem tupleMaxLcp_le_iff (u : ι → FreeGroup α) {k : ℕ} :
    tupleMaxLcp u ≤ k ↔ ∀ p q : ι × Bool, p ≠ q → lcp (signedElem u p) (signedElem u q) ≤ k := by
  classical
  constructor
  · intro h p q hpq
    exact (lcp_le_tupleMaxLcp u hpq).trans h
  · intro h
    unfold tupleMaxLcp
    refine Finset.sup_le fun p _ ↦ Finset.sup_le fun q _ ↦ ?_
    split_ifs with hpq
    · exact Nat.zero_le k
    · exact h p q hpq

/-- Over a nonempty finite index type, `tupleMaxLcp u < k` iff every pair of distinct signed
elements of `u` has common prefix length strictly less than `k`. -/
theorem tupleMaxLcp_lt_iff [Nonempty ι] (u : ι → FreeGroup α) {k : ℕ} :
    tupleMaxLcp u < k ↔ ∀ p q : ι × Bool, p ≠ q → lcp (signedElem u p) (signedElem u q) < k := by
  cases k with
  | zero =>
    constructor
    · intro h; omega
    · intro h
      obtain ⟨i⟩ := ‹Nonempty ι›
      have h0 := h (i, true) (i, false) (by simp)
      omega
  | succ k =>
    simp only [Nat.lt_succ_iff, tupleMaxLcp_le_iff]

/-- If `2 * tupleMaxLcp u < tupleMinLength u`, then `u` satisfies `HasCentralTreeProperty`. -/
theorem hasCentralTreeProperty_of_two_mul_tupleMaxLcp_lt [Nonempty ι] {u : ι → FreeGroup α}
    (h : 2 * tupleMaxLcp u < tupleMinLength u) :
    HasCentralTreeProperty u := by
  intro p q hpq
  have hlcp := lcp_le_tupleMaxLcp u hpq
  have hmin1 := tupleMinLength_le u p.1
  have hmin2 := tupleMinLength_le u q.1
  omega

end FiniteTupleExtrema

section FreeBasis

/-- For any tuple `u : ι → FreeGroup α` with the central tree property and any nonempty reduced
word `p :: L` in `ι × Bool`, strictly more than half of the leading factor `(signedElem u p).toWord`
survives as a prefix of `(lift u (mk (p :: L))).toWord`. -/
theorem take_half_succ_prefix_toWord_lift {u : ι → FreeGroup α} (hu : HasCentralTreeProperty u)
    (p : ι × Bool) (L : List (ι × Bool)) (hL : IsReduced (p :: L)) :
    (signedElem u p).toWord.take ((u p.1).toWord.length / 2 + 1) <+:
      (lift u (mk (p :: L))).toWord := by
  induction L generalizing p with
  | nil =>
    rw [lift_mk_singleton_central_tree]
    exact List.take_prefix _ _
  | cons q L' ih =>
    have hL' : IsReduced (q :: L') := hL.infix (List.suffix_cons p (q :: L')).isInfix
    have hpq : q ≠ (p.1, !p.2) := ne_inv_of_isReduced_cons_cons hL
    have hy_pref := ih q hL'
    set x := signedElem u p
    set y := lift u (mk (q :: L'))
    have hmul : lift u (mk (p :: q :: L')) = x * y := by
      have hcons : mk (p :: q :: L') = mk [p] * mk (q :: L') := by
        rw [mul_mk, List.singleton_append]
      rw [hcons, MonoidHom.map_mul, lift_mk_singleton_central_tree]
    rw [hmul]
    set c := lcp x⁻¹ (signedElem u q)
    have hc : 2 * c < min (u p.1).toWord.length (u q.1).toWord.length := by
      have hxinv : x⁻¹ = signedElem u (p.1, !p.2) := signedElem_inv u p
      simpa [c, hxinv] using hu (p.1, !p.2) q (Ne.symm hpq)
    set d := lcp x⁻¹ y
    have hdc : d ≤ c := by
      by_contra hd_gt
      have hc1_le_d : c + 1 ≤ d := by omega
      have hc1_le_len_q : c + 1 ≤ (signedElem u q).toWord.length := by
        rw [length_toWord_signedElem]; omega
      have hc1_le_half_q : c + 1 ≤ (u q.1).toWord.length / 2 + 1 := by omega
      have htake_qy : (signedElem u q).toWord.take (c + 1) = y.toWord.take (c + 1) := by
        obtain ⟨t, ht⟩ := hy_pref
        have hlen :
            c + 1 ≤ ((signedElem u q).toWord.take ((u q.1).toWord.length / 2 + 1)).length := by
          rw [List.length_take]
          omega
        have h1 : ((signedElem u q).toWord.take ((u q.1).toWord.length / 2 + 1)).take (c + 1) =
            (signedElem u q).toWord.take (c + 1) := by
          rw [List.take_take, Nat.min_eq_left hc1_le_half_q]
        rw [← h1, ← ht, List.take_append_of_le_length hlen]
      obtain ⟨hx_len, _, htake_xy⟩ := le_lcp_iff.mp hc1_le_d
      have hle_c : c + 1 ≤ c := le_lcp_iff.mpr ⟨hx_len, hc1_le_len_q, htake_xy.trans htake_qy.symm⟩
      omega
    have hpref_mul : x.toWord.take (x.toWord.length - d) <+: (x * y).toWord :=
      take_sub_lcp_prefix_toWord_mul x y
    have hk_le : (u p.1).toWord.length / 2 + 1 ≤ x.toWord.length - d := by
      have hx_len : x.toWord.length = (u p.1).toWord.length := length_toWord_signedElem u p
      omega
    have htake_pref : x.toWord.take ((u p.1).toWord.length / 2 + 1) <+:
        x.toWord.take (x.toWord.length - d) := by
      have heq : (x.toWord.take (x.toWord.length - d)).take ((u p.1).toWord.length / 2 + 1) =
          x.toWord.take ((u p.1).toWord.length / 2 + 1) := by
        rw [List.take_take, Nat.min_eq_left hk_le]
      rw [← heq]
      exact List.take_prefix _ _
    exact htake_pref.trans hpref_mul

/-- **Central tree freeness**: if `u : ι → FreeGroup α` satisfies `HasCentralTreeProperty`, then
the canonical homomorphism `FreeGroup.lift u : FreeGroup ι →* FreeGroup α` is injective. -/
theorem lift_injective_of_hasCentralTreeProperty {u : ι → FreeGroup α}
    (hu : HasCentralTreeProperty u) :
    Function.Injective (lift u) := by
  classical
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw_ne
  have hnil : w.toWord ≠ [] := by simpa using hw_ne
  cases hword : w.toWord with
  | nil => exact hnil hword
  | cons p L =>
    have hred : IsReduced (p :: L) := hword ▸ isReduced_toWord (x := w)
    have hmk : mk (p :: L) = w := by rw [← hword, mk_toWord]
    have hpref := take_half_succ_prefix_toWord_lift hu p L hred
    rw [hmk, hw, toWord_one] at hpref
    have hlen_zero :
        ((signedElem u p).toWord.take ((u p.1).toWord.length / 2 + 1)).length = 0 := by
      simpa using hpref.length_le
    rw [List.length_take, length_toWord_signedElem] at hlen_zero
    have hpos := hu.toWord_length_pos p.1
    omega

/-- A tuple `u : ι → FreeGroup α` satisfying the central tree property forms a `FreeGroupBasis`
of the subgroup `Subgroup.closure (Set.range u)` it generates. -/
noncomputable def centralTreeBasis {u : ι → FreeGroup α} (hu : HasCentralTreeProperty u) :
    FreeGroupBasis ι (Subgroup.closure (Set.range u)) :=
  FreeGroupBasis.ofRepr <|
    (MulEquiv.subgroupCongr (range_lift u)).symm.trans
      (MulEquiv.ofBijective (lift u).rangeRestrict
        ⟨fun _ _ h ↦ lift_injective_of_hasCentralTreeProperty hu (congrArg Subtype.val h),
          (lift u).rangeRestrict_surjective⟩).symm

/-- Evaluating `centralTreeBasis hu` at `i : ι` recovers `u i` in `FreeGroup α`. -/
@[simp, grind =]
theorem centralTreeBasis_apply_val {u : ι → FreeGroup α} (hu : HasCentralTreeProperty u) (i : ι) :
    (centralTreeBasis hu i : FreeGroup α) = u i := by
  change ((centralTreeBasis hu).repr.symm (of i) : FreeGroup α) = u i
  simp only [centralTreeBasis, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    MulEquiv.subgroupCongr_apply]
  change ((lift u).rangeRestrict (of i) : FreeGroup α) = u i
  simp

/-- If a finite family `u : ι → FreeGroup α` satisfies `HasCentralTreeProperty`, then the rank of
`Subgroup.closure (Set.range u)` equals `Nat.card ι`. -/
theorem rank_closure_eq_nat_card_of_hasCentralTreeProperty [Finite ι] {u : ι → FreeGroup α}
    (hu : HasCentralTreeProperty u) :
    Group.rank (Subgroup.closure (Set.range u)) = Nat.card ι := by
  let b := centralTreeBasis hu
  have : Group.FG (Subgroup.closure (Set.range u)) := b.fg_iff_finite.mpr inferInstance
  exact b.rank_eq_nat_card

/-- If a `Fintype`-indexed family `u : ι → FreeGroup α` satisfies `HasCentralTreeProperty`, then
the rank of `Subgroup.closure (Set.range u)` equals `Fintype.card ι`. -/
theorem rank_closure_eq_of_hasCentralTreeProperty [Fintype ι] {u : ι → FreeGroup α}
    (hu : HasCentralTreeProperty u) :
    Group.rank (Subgroup.closure (Set.range u)) = Fintype.card ι := by
  rw [rank_closure_eq_nat_card_of_hasCentralTreeProperty hu, Nat.card_eq_fintype_card]

end FreeBasis

end CentralTreeProperty

section WordMetricCounting

variable (α : Type*) [DecidableEq α]

/-- The sphere of radius `r` in `FreeGroup α` with respect to reduced word length. -/
def wordSphere (r : ℕ) : Set (FreeGroup α) :=
  {w | w.toWord.length = r}

/-- The closed ball of radius `r` in `FreeGroup α` with respect to reduced word length. -/
def wordBall (r : ℕ) : Set (FreeGroup α) :=
  {w | w.toWord.length ≤ r}

/-- Definitional unfolding of `FreeGroup.wordSphere`. -/
lemma wordSphere_def (r : ℕ) : wordSphere α r = {w : FreeGroup α | w.toWord.length = r} := rfl

/-- Definitional unfolding of `FreeGroup.wordBall`. -/
lemma wordBall_def (r : ℕ) : wordBall α r = {w : FreeGroup α | w.toWord.length ≤ r} := rfl

@[simp, grind =]
lemma mem_wordSphere_iff {r : ℕ} {w : FreeGroup α} :
    w ∈ wordSphere α r ↔ w.toWord.length = r := Iff.rfl

@[simp, grind =]
lemma mem_wordBall_iff {r : ℕ} {w : FreeGroup α} :
    w ∈ wordBall α r ↔ w.toWord.length ≤ r := Iff.rfl

@[simp]
theorem wordSphere_zero : wordSphere α 0 = {1} := by
  ext w
  simp [toWord_eq_nil_iff]

@[simp]
theorem wordBall_zero : wordBall α 0 = {1} := by
  ext w
  simp [toWord_eq_nil_iff]

lemma inv_mem_wordSphere_iff {r : ℕ} {w : FreeGroup α} :
    w⁻¹ ∈ wordSphere α r ↔ w ∈ wordSphere α r := by
  simp

lemma inv_mem_wordBall_iff {r : ℕ} {w : FreeGroup α} :
    w⁻¹ ∈ wordBall α r ↔ w ∈ wordBall α r := by
  simp

/-- A word-metric sphere of radius `l ≤ r` is contained in the ball of radius `r`. -/
theorem wordSphere_subset_wordBall {l r : ℕ} (h : l ≤ r) :
    wordSphere α l ⊆ wordBall α r := by
  intro w hw
  simp only [mem_wordSphere_iff] at hw
  simp only [mem_wordBall_iff]
  omega

/-- Word-metric balls are monotone in the radius. -/
theorem wordBall_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    wordBall α r₁ ⊆ wordBall α r₂ := by
  intro w hw
  exact le_trans hw h

/-- The closed ball of radius `r` is the union of spheres of radius at most `r`. -/
theorem wordBall_eq_biUnion_wordSphere (r : ℕ) :
    wordBall α r = ⋃ l ≤ r, wordSphere α l := by
  ext w
  simp

section FinsetCounting

variable [Fintype α]

/-- The finite set of all elements of `FreeGroup α` of reduced word length `r`, constructed
recursively by appending non-cancelling letters on the right. -/
def wordSphereFinset : ℕ → Finset (FreeGroup α)
  | 0 => {1}
  | r + 1 =>
    (wordSphereFinset r).biUnion fun w ↦
      (Finset.univ.filter fun a : α × Bool ↦ w.toWord.getLast? ≠ some (a.1, !a.2)).image
        fun a ↦ w * mk [a]

/-- The finite set of all elements of `FreeGroup α` of reduced word length at most `r`. -/
def wordBallFinset (r : ℕ) : Finset (FreeGroup α) :=
  (Finset.range (r + 1)).biUnion (wordSphereFinset α)

@[simp, grind =]
lemma wordSphereFinset_zero : wordSphereFinset α 0 = {1} := rfl

/-- Recursive unfolding of `FreeGroup.wordSphereFinset` at `r + 1`. -/
lemma wordSphereFinset_succ (r : ℕ) :
    wordSphereFinset α (r + 1) =
      (wordSphereFinset α r).biUnion fun w ↦
        (Finset.univ.filter fun a : α × Bool ↦ w.toWord.getLast? ≠ some (a.1, !a.2)).image
          fun a ↦ w * mk [a] := rfl

/-- Definitional unfolding of `FreeGroup.wordBallFinset`. -/
lemma wordBallFinset_def (r : ℕ) :
    wordBallFinset α r = (Finset.range (r + 1)).biUnion (wordSphereFinset α) := rfl

/-- Membership in `wordSphereFinset α r` is equivalent to having reduced word length `r`. -/
@[simp, grind =]
theorem mem_wordSphereFinset_iff {r : ℕ} {w : FreeGroup α} :
    w ∈ wordSphereFinset α r ↔ w.toWord.length = r := by
  induction r generalizing w with
  | zero =>
    simp [wordSphereFinset, toWord_eq_nil_iff]
  | succ r ih =>
    simp only [wordSphereFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, ih]
    constructor
    · rintro ⟨w', hw', a, ha, rfl⟩
      rw [toWord_mul_mk_eq a.1 a.2 w', ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
      simp [hw']
    · intro hw
      have hne : w.toWord ≠ [] := by
        intro hnil
        simp [hnil] at hw
      set a := w.toWord.getLast hne
      set l := w.toWord.dropLast
      have hsplit : l ++ [a] = w.toWord := List.dropLast_append_getLast hne
      have hl_red : IsReduced l := isReduced_toWord.infix (List.dropLast_prefix _).isInfix
      have hl_len : l.length = r := by
        have := congrArg List.length hsplit
        simp at this
        omega
      refine ⟨mk l, ?_, a, ?_, ?_⟩
      · rw [toWord_mk, hl_red.reduce_eq, hl_len]
      · rw [toWord_mk, hl_red.reduce_eq]
        intro hlast
        have hchain := (List.isChain_append.1 (hsplit ▸ isReduced_toWord (x := w))).2.2
        have hbad : (a.1, !a.2).2 = a.2 :=
          hchain (a.1, !a.2) (Option.mem_def.mpr hlast) a (by simp) rfl
        cases h : a.2 <;> simp [h] at hbad
      · rw [mul_mk, hsplit, mk_toWord]

/-- Membership in `wordBallFinset α r` is equivalent to having reduced word length at most `r`. -/
@[simp, grind =]
theorem mem_wordBallFinset_iff {r : ℕ} {w : FreeGroup α} :
    w ∈ wordBallFinset α r ↔ w.toWord.length ≤ r := by
  simp [wordBallFinset, mem_wordSphereFinset_iff]

@[simp, norm_cast]
theorem coe_wordSphereFinset (r : ℕ) :
    (wordSphereFinset α r : Set (FreeGroup α)) = wordSphere α r := by
  ext w
  simp

@[simp, norm_cast]
theorem coe_wordBallFinset (r : ℕ) :
    (wordBallFinset α r : Set (FreeGroup α)) = wordBall α r := by
  ext w
  simp

@[simp]
theorem wordBallFinset_zero : wordBallFinset α 0 = {1} := by
  ext w
  simp [toWord_eq_nil_iff]

lemma inv_mem_wordSphereFinset_iff {r : ℕ} {w : FreeGroup α} :
    w⁻¹ ∈ wordSphereFinset α r ↔ w ∈ wordSphereFinset α r := by
  simp

lemma inv_mem_wordBallFinset_iff {r : ℕ} {w : FreeGroup α} :
    w⁻¹ ∈ wordBallFinset α r ↔ w ∈ wordBallFinset α r := by
  simp

/-- Spheres of distinct radii are disjoint. -/
theorem disjoint_wordSphereFinset {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) :
    Disjoint (wordSphereFinset α r₁) (wordSphereFinset α r₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [mem_wordSphereFinset_iff] at hw₁ hw₂
  exact h (hw₁.symm.trans hw₂)

/-- `wordSphereFinset α l` is a subset of `wordBallFinset α r` whenever `l ≤ r`. -/
theorem wordSphereFinset_subset_wordBallFinset {l r : ℕ} (h : l ≤ r) :
    wordSphereFinset α l ⊆ wordBallFinset α r := by
  intro w hw
  rw [mem_wordSphereFinset_iff] at hw
  rw [mem_wordBallFinset_iff]
  omega

/-- `wordBallFinset α` is monotone in the radius. -/
theorem wordBallFinset_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    wordBallFinset α r₁ ⊆ wordBallFinset α r₂ := by
  intro w hw
  rw [mem_wordBallFinset_iff] at hw ⊢
  omega

private lemma card_validNextLetters (b : α × Bool) :
    (Finset.univ.filter fun a : α × Bool ↦ a ≠ (b.1, !b.2)).card = 2 * Fintype.card α - 1 := by
  have heq : (Finset.univ.filter fun a : α × Bool ↦ a ≠ (b.1, !b.2)) =
      Finset.univ.erase (b.1, !b.2) := by
    ext a
    simp
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, mul_comm]

private lemma card_rightExtensions {w : FreeGroup α} (hw : w.toWord ≠ []) :
    ((Finset.univ.filter fun a : α × Bool ↦ w.toWord.getLast? ≠ some (a.1, !a.2)).image
      fun a ↦ w * mk [a]).card = 2 * Fintype.card α - 1 := by
  set b := w.toWord.getLast hw
  have hlast : w.toWord.getLast? = some b := List.getLast?_eq_some_getLast hw
  rw [Finset.card_image_of_injective]
  · have hfilt : (Finset.univ.filter fun a : α × Bool ↦
        w.toWord.getLast? ≠ some (a.1, !a.2)) =
        Finset.univ.filter fun a : α × Bool ↦ a ≠ (b.1, !b.2) := by
      ext ⟨a₁, a₂⟩
      simp only [hlast, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Option.some.injEq]
      rcases b with ⟨b₁, b₂⟩
      simp only [Prod.mk.injEq]
      constructor <;> intro h ⟨h1, h2⟩ <;> apply h
      · exact ⟨h1.symm, by cases a₂ <;> cases b₂ <;> simp at h2 ⊢⟩
      · exact ⟨h1.symm, by cases a₂ <;> cases b₂ <;> simp at h2 ⊢⟩
    rw [hfilt, card_validNextLetters]
  · intro a₁ a₂ ha
    have hmk : mk [a₁] = mk [a₂] := mul_left_cancel ha
    have hword : ([a₁] : List (α × Bool)) = [a₂] := by
      simpa using congrArg toWord hmk
    exact List.cons.inj hword |>.1

/-- For any nontrivial element `w₀ : FreeGroup α` and any `m : ℕ`, the number of reduced words of
length `w₀.toWord.length + m` beginning with `w₀.toWord` is `(2 * Fintype.card α - 1) ^ m`. -/
theorem card_wordSphereFinset_filter_prefix {w₀ : FreeGroup α} (hw₀ : w₀ ≠ 1) (m : ℕ) :
    ((wordSphereFinset α (w₀.toWord.length + m)).filter
      fun w ↦ w₀.toWord <+: w.toWord).card = (2 * Fintype.card α - 1) ^ m := by
  induction m with
  | zero =>
    have heq : (wordSphereFinset α (w₀.toWord.length + 0)).filter
        (fun w ↦ w₀.toWord <+: w.toWord) = {w₀} := by
      ext w
      simp only [Nat.add_zero, Finset.mem_filter, mem_wordSphereFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, ⟨t, ht⟩⟩
        have ht_nil : t = [] := by
          have := congrArg List.length ht
          simp only [List.length_append, hlen] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst ht_nil
        rw [List.append_nil] at ht
        exact toWord_injective ht.symm
      · rintro rfl
        exact ⟨rfl, List.prefix_rfl⟩
    rw [heq, Finset.card_singleton, pow_zero]
  | succ m ih =>
    set S := (wordSphereFinset α (w₀.toWord.length + m)).filter fun w ↦ w₀.toWord <+: w.toWord
    set extSet : FreeGroup α → Finset (FreeGroup α) := fun w ↦
      (Finset.univ.filter fun a : α × Bool ↦ w.toWord.getLast? ≠ some (a.1, !a.2)).image
        fun a ↦ w * mk [a]
    have hbi : (wordSphereFinset α (w₀.toWord.length + (m + 1))).filter
        (fun w ↦ w₀.toWord <+: w.toWord) = S.biUnion extSet := by
      ext w
      simp only [Finset.mem_filter, mem_wordSphereFinset_iff, Finset.mem_biUnion, S, extSet,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlen, hpref⟩
        have hne : w.toWord ≠ [] := by
          intro hnil
          simp [hnil] at hlen
        set a := w.toWord.getLast hne
        set l := w.toWord.dropLast
        have hsplit : l ++ [a] = w.toWord := List.dropLast_append_getLast hne
        have hl_red : IsReduced l := isReduced_toWord.infix (List.dropLast_prefix _).isInfix
        have hl_len : l.length = w₀.toWord.length + m := by
          have := congrArg List.length hsplit
          simp at this
          omega
        have hpref_l : w₀.toWord <+: l := by
          obtain ⟨t, ht⟩ := hpref
          cases ht_cases : t using List.reverseRecOn with
          | nil =>
            rw [ht_cases, List.append_nil] at ht
            have := congrArg List.length ht
            omega
          | append_singleton t' b =>
            rw [ht_cases, ← List.append_assoc] at ht
            have heql : w₀.toWord ++ t' = l := by
              have h1 := congrArg List.dropLast ht
              simp only [List.dropLast_concat] at h1
              exact h1
            exact ⟨t', heql⟩
        refine ⟨mk l, ⟨?_, ?_⟩, a, ?_, ?_⟩
        · rw [toWord_mk, hl_red.reduce_eq, hl_len]
        · rw [toWord_mk, hl_red.reduce_eq]
          exact hpref_l
        · rw [toWord_mk, hl_red.reduce_eq]
          intro hlast
          have hchain := (List.isChain_append.1 (hsplit ▸ isReduced_toWord (x := w))).2.2
          have hbad : (a.1, !a.2).2 = a.2 :=
            hchain (a.1, !a.2) (Option.mem_def.mpr hlast) a (by simp) rfl
          cases h : a.2 <;> simp [h] at hbad
        · rw [mul_mk, hsplit, mk_toWord]
      · rintro ⟨w', ⟨hw'_len, hw'_pref⟩, a, ha, rfl⟩
        rw [toWord_mul_mk_eq a.1 a.2 w', ite_eq_right_iff.mpr fun h ↦ (ha h).elim,
          List.concat_eq_append]
        exact ⟨by simp [hw'_len]; omega, hw'_pref.trans (List.prefix_append _ _)⟩
    have hdisj : Set.PairwiseDisjoint (S : Set (FreeGroup α)) extSet := by
      intro w₁ hw₁ w₂ hw₂ hne
      change Disjoint (extSet w₁) (extSet w₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [extSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      obtain ⟨a₁, ha₁, rfl⟩ := hz₁
      obtain ⟨a₂, ha₂, hzw⟩ := hz₂
      have hw_eq : (w₁ * mk [a₁]).toWord = (w₂ * mk [a₂]).toWord := congrArg toWord hzw.symm
      rw [toWord_mul_mk_eq a₁.1 a₁.2 w₁, ite_eq_right_iff.mpr fun h ↦ (ha₁ h).elim,
        toWord_mul_mk_eq a₂.1 a₂.2 w₂, ite_eq_right_iff.mpr fun h ↦ (ha₂ h).elim] at hw_eq
      have hdrop : w₁.toWord = w₂.toWord := by
        have := congrArg List.dropLast hw_eq
        simpa using this
      exact hne (toWord_injective hdrop)
    have hcard_ext : ∀ w ∈ S, (extSet w).card = 2 * Fintype.card α - 1 := by
      intro w hw
      simp only [S, Finset.mem_filter, mem_wordSphereFinset_iff] at hw
      have hw_ne : w.toWord ≠ [] := by
        have hpos : 0 < w₀.toWord.length := List.length_pos_of_ne_nil (by simpa using hw₀)
        intro hnil
        simp [hnil] at hw
        omega
      exact card_rightExtensions α hw_ne
    rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_ext, Finset.sum_const,
      smul_eq_mul, ih, pow_succ]

/-- The sphere of radius `0` in `FreeGroup α` has cardinality `1`. -/
theorem card_wordSphereFinset_zero : (wordSphereFinset α 0).card = 1 := by
  simp

/-- The sphere of radius `r + 1` in `FreeGroup α` has cardinality
`2 * Fintype.card α * (2 * Fintype.card α - 1) ^ r`. -/
theorem card_wordSphereFinset_succ (r : ℕ) :
    (wordSphereFinset α (r + 1)).card =
      2 * Fintype.card α * (2 * Fintype.card α - 1) ^ r := by
  let fiber : α × Bool → Finset (FreeGroup α) := fun a ↦
    (wordSphereFinset α ((mk [a]).toWord.length + r)).filter fun w ↦ (mk [a]).toWord <+: w.toWord
  have hmem_fiber : ∀ (a : α × Bool) (w : FreeGroup α),
      w ∈ fiber a ↔ w.toWord.length = 1 + r ∧ [a] <+: w.toWord := by
    intro a w
    change w ∈ (wordSphereFinset α ((mk [a]).toWord.length + r)).filter
      (fun w ↦ (mk [a]).toWord <+: w.toWord) ↔ _
    rw [Finset.mem_filter, mem_wordSphereFinset_iff]
    simp
  have hbi : wordSphereFinset α (r + 1) = (Finset.univ : Finset (α × Bool)).biUnion fiber := by
    ext w
    rw [mem_wordSphereFinset_iff, Finset.mem_biUnion]
    constructor
    · intro hw
      cases hword : w.toWord with
      | nil => simp [hword] at hw
      | cons a l =>
        refine ⟨a, Finset.mem_univ a, (hmem_fiber a w).mpr ⟨?_, ⟨l, hword.symm⟩⟩⟩
        rw [hword, List.length_cons] at hw ⊢
        omega
    · rintro ⟨a, -, hwa⟩
      have hlen := ((hmem_fiber a w).mp hwa).1
      omega
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (α × Bool)) : Set (α × Bool)) fiber := by
    intro a₁ _ a₂ _ hne
    change Disjoint (fiber a₁) (fiber a₂)
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨t₁, ht₁⟩ := ((hmem_fiber a₁ w).mp hw₁).2
    obtain ⟨t₂, ht₂⟩ := ((hmem_fiber a₂ w).mp hw₂).2
    have hcons : a₁ :: t₁ = a₂ :: t₂ := by
      simpa using ht₁.trans ht₂.symm
    exact hne (List.cons.inj hcons).1
  have hcard_fiber : ∀ a : α × Bool, (fiber a).card = (2 * Fintype.card α - 1) ^ r := by
    intro a
    have hne : mk [a] ≠ 1 := by
      intro h
      have := congrArg toWord h
      simp at this
    exact card_wordSphereFinset_filter_prefix α hne r
  rw [hbi, Finset.card_biUnion hdisj, Finset.sum_congr rfl (fun a _ ↦ hcard_fiber a),
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul,
    mul_comm (Fintype.card α) 2]

/-- Exact cardinality of the closed word-metric ball of radius `r` in `FreeGroup α`. -/
theorem card_wordBallFinset (r : ℕ) :
    (wordBallFinset α r).card =
      1 + ∑ l ∈ Finset.range r, 2 * Fintype.card α * (2 * Fintype.card α - 1) ^ l := by
  rw [wordBallFinset_def, Finset.card_biUnion]
  · rw [Finset.sum_range_succ', card_wordSphereFinset_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ card_wordSphereFinset_succ α l
  · intro l₁ _ l₂ _ hne
    exact disjoint_wordSphereFinset α hne

/-- Closed-form identity `(k - 1) * |B(r)| + 1 = k * (2k - 1) ^ r` for `k = Fintype.card α ≥ 1`. -/
theorem card_wordBallFinset_mul_sub_one_add_one (hk : 1 ≤ Fintype.card α) (r : ℕ) :
    (Fintype.card α - 1) * (wordBallFinset α r).card + 1 =
      Fintype.card α * (2 * Fintype.card α - 1) ^ r := by
  set k := Fintype.card α
  induction r with
  | zero =>
    rw [card_wordBallFinset, Finset.range_zero, Finset.sum_empty, add_zero, mul_one, pow_zero,
      mul_one]
    omega
  | succ r ih =>
    have hstep : (wordBallFinset α (r + 1)).card =
        (wordBallFinset α r).card + 2 * k * (2 * k - 1) ^ r := by
      rw [card_wordBallFinset, card_wordBallFinset, Finset.sum_range_succ, add_assoc]
    rw [hstep, mul_add, add_right_comm, ih, pow_succ]
    have hcoeff : k + (k - 1) * (2 * k) = k * (2 * k - 1) := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
      have h1 : 1 + m - 1 = m := by omega
      have h2 : 2 * (1 + m) - 1 = 2 * m + 1 := by omega
      rw [hm, h1, h2]
      ring
    calc
      k * (2 * k - 1) ^ r + (k - 1) * (2 * k * (2 * k - 1) ^ r)
          = (k + (k - 1) * (2 * k)) * (2 * k - 1) ^ r := by ring
      _ = k * (2 * k - 1) * (2 * k - 1) ^ r := by rw [hcoeff]
      _ = k * ((2 * k - 1) ^ r * (2 * k - 1)) := by ring

/-- Lower bound `(2k - 1) ^ r ≤ |B(r)|` for `k = Fintype.card α ≥ 2`. -/
theorem card_wordBallFinset_ge_pow (hk : 2 ≤ Fintype.card α) (r : ℕ) :
    (2 * Fintype.card α - 1) ^ r ≤ (wordBallFinset α r).card := by
  cases r with
  | zero =>
    simp
  | succ r =>
    have hsub := Finset.card_le_card (wordSphereFinset_subset_wordBallFinset α (le_refl (r + 1)))
    rw [card_wordSphereFinset_succ] at hsub
    have h1 : (2 * Fintype.card α - 1) ^ (r + 1) ≤
        2 * Fintype.card α * (2 * Fintype.card α - 1) ^ r := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    exact h1.trans hsub

/-- Sharp upper bound `|B(r)| ≤ 2 * (2k - 1) ^ r` for `k = Fintype.card α ≥ 2`. -/
theorem card_wordBallFinset_le_two_mul_pow (hk : 2 ≤ Fintype.card α) (r : ℕ) :
    (wordBallFinset α r).card ≤ 2 * (2 * Fintype.card α - 1) ^ r := by
  have hid := card_wordBallFinset_mul_sub_one_add_one α (by omega) r
  have hle : (Fintype.card α - 1) * (wordBallFinset α r).card ≤
      (Fintype.card α - 1) * (2 * (2 * Fintype.card α - 1) ^ r) := by
    have hk2 : Fintype.card α ≤ (Fintype.card α - 1) * 2 := by omega
    calc
      (Fintype.card α - 1) * (wordBallFinset α r).card
          ≤ Fintype.card α * (2 * Fintype.card α - 1) ^ r := by omega
      _ ≤ (Fintype.card α - 1) * 2 * (2 * Fintype.card α - 1) ^ r :=
          Nat.mul_le_mul_right _ hk2
      _ = (Fintype.card α - 1) * (2 * (2 * Fintype.card α - 1) ^ r) := by ring
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- Exponential upper bound `|B(r)| ≤ 3 * (2k - 1) ^ r` for `k = Fintype.card α ≥ 2`. -/
theorem card_wordBallFinset_le_mul_pow (hk : 2 ≤ Fintype.card α) (r : ℕ) :
    (wordBallFinset α r).card ≤ 3 * (2 * Fintype.card α - 1) ^ r :=
  (card_wordBallFinset_le_two_mul_pow α hk r).trans
    (Nat.mul_le_mul_right _ (by decide))

/-- Ball growth comparison `|B(r₁)| * (2k - 1) ^ (r₂ - r₁) ≤ |B(r₂)|` for `k ≥ 2` and `r₁ ≤ r₂`. -/
theorem card_wordBallFinset_mul_pow_le (hk : 2 ≤ Fintype.card α) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    (wordBallFinset α r₁).card * (2 * Fintype.card α - 1) ^ (r₂ - r₁) ≤
      (wordBallFinset α r₂).card := by
  set k := Fintype.card α
  set q := 2 * k - 1
  have hid₁ : (k - 1) * (wordBallFinset α r₁).card + 1 = k * q ^ r₁ :=
    card_wordBallFinset_mul_sub_one_add_one α (by omega) r₁
  have hid₂ : (k - 1) * (wordBallFinset α r₂).card + 1 = k * q ^ r₂ :=
    card_wordBallFinset_mul_sub_one_add_one α (by omega) r₂
  have hq_pos : 1 ≤ q ^ (r₂ - r₁) := Nat.one_le_pow _ _ (by omega)
  have hmul : (k - 1) * ((wordBallFinset α r₁).card * q ^ (r₂ - r₁)) ≤
      (k - 1) * (wordBallFinset α r₂).card := by
    have hpow : q ^ r₁ * q ^ (r₂ - r₁) = q ^ r₂ := by
      rw [← pow_add, Nat.add_sub_of_le h]
    have h1 : (k - 1) * (wordBallFinset α r₁).card * q ^ (r₂ - r₁) + q ^ (r₂ - r₁) =
        k * q ^ r₂ := by
      calc
        (k - 1) * (wordBallFinset α r₁).card * q ^ (r₂ - r₁) + q ^ (r₂ - r₁)
            = ((k - 1) * (wordBallFinset α r₁).card + 1) * q ^ (r₂ - r₁) := by ring
        _ = k * q ^ r₁ * q ^ (r₂ - r₁) := by rw [hid₁]
        _ = k * (q ^ r₁ * q ^ (r₂ - r₁)) := by ring
        _ = k * q ^ r₂ := by rw [hpow]
    have h2 : (k - 1) * ((wordBallFinset α r₁).card * q ^ (r₂ - r₁)) =
        (k - 1) * (wordBallFinset α r₁).card * q ^ (r₂ - r₁) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Exact count of words in `wordSphereFinset α l` sharing a prefix of length at least `p` with
`x` when `1 ≤ p ≤ l` and `p ≤ x.toWord.length`. -/
theorem card_wordSphereFinset_lcp_ge_eq (x : FreeGroup α) {p l : ℕ} (hp : 1 ≤ p) (hpl : p ≤ l)
    (hx : p ≤ x.toWord.length) :
    ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp x w).card =
      (2 * Fintype.card α - 1) ^ (l - p) := by
  set w₀ := mk (x.toWord.take p)
  have hw₀_red : IsReduced (x.toWord.take p) := isReduced_take isReduced_toWord p
  have hw₀_word : w₀.toWord = x.toWord.take p := by
    rw [toWord_mk, hw₀_red.reduce_eq]
  have hw₀_len : w₀.toWord.length = p := by
    rw [hw₀_word, List.length_take_of_le hx]
  have hw₀_ne : w₀ ≠ 1 := by
    intro h
    simp [h] at hw₀_len
    omega
  have hfilt : ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp x w) =
      (wordSphereFinset α (w₀.toWord.length + (l - p))).filter fun w ↦ w₀.toWord <+: w.toWord := by
    have hsum : w₀.toWord.length + (l - p) = l := by omega
    rw [hsum]
    ext w
    simp only [Finset.mem_filter, mem_wordSphereFinset_iff, le_lcp_iff, hw₀_word]
    constructor
    · rintro ⟨hlen, _, _, htake⟩
      refine ⟨hlen, ?_⟩
      rw [htake]
      exact List.take_prefix p w.toWord
    · rintro ⟨hlen, ⟨t, ht⟩⟩
      refine ⟨hlen, hx, by omega, ?_⟩
      have htake_w : w.toWord.take p = x.toWord.take p := by
        rw [← ht, List.take_append_of_le_length (by rw [List.length_take_of_le hx])]
        rw [List.take_take, min_self]
      exact htake_w.symm
  rw [hfilt, card_wordSphereFinset_filter_prefix α hw₀_ne (l - p)]

/-- Upper bound on the number of words in `wordSphereFinset α l` sharing a prefix of length at
least `p` with `x`, for `1 ≤ p ≤ l`. -/
theorem card_wordSphereFinset_lcp_ge (x : FreeGroup α) {p l : ℕ} (hp : 1 ≤ p) (hpl : p ≤ l) :
    ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp x w).card ≤
      (2 * Fintype.card α - 1) ^ (l - p) := by
  by_cases hx : p ≤ x.toWord.length
  · exact (card_wordSphereFinset_lcp_ge_eq α x hp hpl hx).le
  · have hempty : ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp x w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ hle
      exact hx ((le_lcp_iff.mp hle).1)
    simp [hempty]

/-- Upper bound on the number of words `w ∈ wordSphereFinset α l` whose inverse shares a prefix
of length at least `p` with `x`, for `1 ≤ p ≤ l`. -/
theorem card_wordSphereFinset_lcp_inv_ge (x : FreeGroup α) {p l : ℕ} (hp : 1 ≤ p) (hpl : p ≤ l) :
    ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp x w⁻¹).card ≤
      (2 * Fintype.card α - 1) ^ (l - p) := by
  rw [card_filter_inv_eq (S := wordSphereFinset α l) (fun _ ↦ inv_mem_wordSphereFinset_iff α)
    (fun w ↦ p ≤ lcp x w)]
  exact card_wordSphereFinset_lcp_ge α x hp hpl

/-- Sum upper bound on the number of words in `wordBallFinset α r` sharing a prefix of length at
least `p` with `x`, for `1 ≤ p ≤ r`. -/
theorem card_wordBallFinset_lcp_ge_sum (x : FreeGroup α) {p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) :
    ((wordBallFinset α r).filter fun w ↦ p ≤ lcp x w).card ≤
      ∑ j ∈ Finset.range (r - p + 1), (2 * Fintype.card α - 1) ^ j := by
  have hbi : ((wordBallFinset α r).filter fun w ↦ p ≤ lcp x w) =
      (Finset.Icc p r).biUnion fun l ↦ (wordSphereFinset α l).filter fun w ↦ p ≤ lcp x w := by
    ext w
    simp only [Finset.mem_filter, mem_wordBallFinset_iff, Finset.mem_biUnion, Finset.mem_Icc,
      mem_wordSphereFinset_iff]
    constructor
    · rintro ⟨hlen, hlcp⟩
      exact ⟨w.toWord.length, ⟨(le_lcp_iff.mp hlcp).2.1, hlen⟩, rfl, hlcp⟩
    · rintro ⟨l, ⟨_, hlr⟩, hlen, hlcp⟩
      exact ⟨hlen.le.trans hlr, hlcp⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc p r : Set ℕ)
      (fun l ↦ (wordSphereFinset α l).filter fun w ↦ p ≤ lcp x w) := by
    intro l₁ _ l₂ _ hne
    exact (disjoint_wordSphereFinset α hne).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  rw [hbi, Finset.card_biUnion hdisj]
  calc
    ∑ l ∈ Finset.Icc p r, ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp x w).card
        ≤ ∑ l ∈ Finset.Icc p r, (2 * Fintype.card α - 1) ^ (l - p) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          exact card_wordSphereFinset_lcp_ge α x hp (Finset.mem_Icc.mp hl).1
    _ = ∑ j ∈ Finset.range (r - p + 1), (2 * Fintype.card α - 1) ^ j := by
          refine Finset.sum_bij (fun l _ ↦ l - p) ?_ ?_ ?_ ?_
          · intro l hl
            rw [Finset.mem_Icc] at hl
            rw [Finset.mem_range]
            omega
          · intro l₁ hl₁ l₂ hl₂ h
            rw [Finset.mem_Icc] at hl₁ hl₂
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨j + p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro l _
            rfl

private lemma geom_sum_le_two_mul_pow {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), q ^ j ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hmul : 2 * q ^ m ≤ q ^ m * q := by
      rw [mul_comm (q ^ m) q]
      exact Nat.mul_le_mul_right _ hq
    have hpow_le : q ^ m * q + q ^ m * q = 2 * (q ^ m * q) := by ring
    omega

/-- Exponential upper bound on the number of words in `wordBallFinset α r` sharing a prefix of
length at least `p` with `x`, for `2 ≤ Fintype.card α` and `1 ≤ p ≤ r`. -/
theorem card_wordBallFinset_lcp_ge (hk : 2 ≤ Fintype.card α) (x : FreeGroup α) {p r : ℕ}
    (hp : 1 ≤ p) (hpr : p ≤ r) :
    ((wordBallFinset α r).filter fun w ↦ p ≤ lcp x w).card ≤
      2 * (2 * Fintype.card α - 1) ^ (r - p) :=
  (card_wordBallFinset_lcp_ge_sum α x hp hpr).trans
    (geom_sum_le_two_mul_pow (by omega) (r - p))

/-- Sum upper bound on the number of words `w ∈ wordBallFinset α r` whose inverse shares a prefix
of length at least `p` with `x`, for `1 ≤ p ≤ r`. -/
theorem card_wordBallFinset_lcp_inv_ge_sum (x : FreeGroup α) {p r : ℕ} (hp : 1 ≤ p) (hpr : p ≤ r) :
    ((wordBallFinset α r).filter fun w ↦ p ≤ lcp x w⁻¹).card ≤
      ∑ j ∈ Finset.range (r - p + 1), (2 * Fintype.card α - 1) ^ j := by
  rw [card_filter_inv_eq (S := wordBallFinset α r) (fun _ ↦ inv_mem_wordBallFinset_iff α)
    (fun w ↦ p ≤ lcp x w)]
  exact card_wordBallFinset_lcp_ge_sum α x hp hpr

/-- Exponential upper bound on the number of words `w ∈ wordBallFinset α r` whose inverse shares a
prefix of length at least `p` with `x`, for `2 ≤ Fintype.card α` and `1 ≤ p ≤ r`. -/
theorem card_wordBallFinset_lcp_inv_ge (hk : 2 ≤ Fintype.card α) (x : FreeGroup α) {p r : ℕ}
    (hp : 1 ≤ p) (hpr : p ≤ r) :
    ((wordBallFinset α r).filter fun w ↦ p ≤ lcp x w⁻¹).card ≤
      2 * (2 * Fintype.card α - 1) ^ (r - p) := by
  rw [card_filter_inv_eq (S := wordBallFinset α r) (fun _ ↦ inv_mem_wordBallFinset_iff α)
    (fun w ↦ p ≤ lcp x w)]
  exact card_wordBallFinset_lcp_ge α hk x hp hpr

/-- Self-overlap count bound on a sphere: at most a `(2 * Fintype.card α - 1)⁻ᵖ` fraction of
words `w ∈ wordSphereFinset α l` satisfy `p ≤ lcp w w⁻¹`. -/
theorem card_wordSphereFinset_lcp_self_inv_ge (p l : ℕ) :
    ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp w w⁻¹).card *
      (2 * Fintype.card α - 1) ^ p ≤ (wordSphereFinset α l).card := by
  cases p with
  | zero =>
    simp
  | succ p' =>
    set p := p' + 1
    by_cases h2p : 2 * p < l
    · -- Every `w` in the filter is uniquely determined by its prefix of length `l - p`.
      have hcard_le : ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp w w⁻¹).card ≤
          (wordSphereFinset α (l - p)).card := by
        refine Finset.card_le_card_of_injOn (fun w ↦ mk (w.toWord.take (l - p))) ?_ ?_
        · intro w hw
          simp only [Finset.mem_coe, Finset.mem_filter, mem_wordSphereFinset_iff] at hw ⊢
          rw [toWord_mk, (isReduced_take isReduced_toWord _).reduce_eq,
            List.length_take_of_le (by omega)]
        · intro w₁ hw₁ w₂ hw₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, mem_wordSphereFinset_iff] at hw₁ hw₂
          have htake_lp : w₁.toWord.take (l - p) = w₂.toWord.take (l - p) := by
            have := congrArg toWord heq
            rwa [toWord_mk, toWord_mk, (isReduced_take isReduced_toWord _).reduce_eq,
              (isReduced_take isReduced_toWord _).reduce_eq] at this
          have htake_p : w₁.toWord.take p = w₂.toWord.take p := by
            have h1 : (w₁.toWord.take (l - p)).take p = w₁.toWord.take p := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            have h2 : (w₂.toWord.take (l - p)).take p = w₂.toWord.take p := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [← h1, ← h2, htake_lp]
          have hdrop : ∀ w : FreeGroup α, w.toWord.length = l → p ≤ lcp w w⁻¹ →
              w.toWord.drop (l - p) = invRev (w.toWord.take p) := by
            intro w hlen hlcp
            have h1 := (le_lcp_iff.mp hlcp).2.2
            rw [toWord_inv, invRev_take_eq_drop, hlen] at h1
            have := congrArg invRev h1
            simpa [invRev_invRev] using this.symm
          have hword_eq : w₁.toWord = w₂.toWord := by
            rw [← List.take_append_drop (l - p) w₁.toWord,
              ← List.take_append_drop (l - p) w₂.toWord,
              htake_lp, hdrop w₁ hw₁.1 hw₁.2, hdrop w₂ hw₂.1 hw₂.2, htake_p]
          exact toWord_injective hword_eq
      have hsphere_lp : (wordSphereFinset α (l - p)).card =
          2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (l - p - 1) := by
        conv_lhs => rw [show l - p = (l - p - 1) + 1 by omega]
        exact card_wordSphereFinset_succ α (l - p - 1)
      have hsphere_l : (wordSphereFinset α l).card =
          2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega]
        exact card_wordSphereFinset_succ α (l - 1)
      calc
        ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp w w⁻¹).card *
            (2 * Fintype.card α - 1) ^ p
            ≤ (wordSphereFinset α (l - p)).card * (2 * Fintype.card α - 1) ^ p :=
              Nat.mul_le_mul_right _ hcard_le
        _ = 2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (l - p - 1) *
              (2 * Fintype.card α - 1) ^ p := by rw [hsphere_lp]
        _ = 2 * Fintype.card α * (2 * Fintype.card α - 1) ^ (l - p - 1 + p) := by
              rw [mul_assoc, ← pow_add]
        _ = (wordSphereFinset α l).card := by
              rw [hsphere_l, show l - p - 1 + p = l - 1 by omega]
    · have hempty : ((wordSphereFinset α l).filter fun w ↦ p ≤ lcp w w⁻¹) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w hw hlcp
        rw [mem_wordSphereFinset_iff] at hw
        have hw_ne : w ≠ 1 := by
          intro h
          have := (le_lcp_iff.mp hlcp).1
          simp [h, p] at this
        have hlt := two_mul_lcp_self_inv_lt hw_ne
        omega
      simp [hempty]

end FinsetCounting

end WordMetricCounting

end FreeGroup

module

public import PaperLib.Order.Lattice.AntichainBirkhoff
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Bounded Compositions, Dominance Distributive Lattice, and Generalized Fibonacci Enumeration

This module develops $p$-bounded integer compositions under the dominance order
(`BoundedComposition n p`), establishing their distributive lattice structure, boundedness for
`p ≥ 1`, generalized $p$-Fibonacci enumeration, and the Birkhoff equinumerosity of meet- and
join-irreducible elements in finite bounded distributive lattices:

1. **Bounded compositions and prefix sums**: `BoundedComposition n p` packages compositions of $n$
   whose parts lie in $[1, p]$, together with constructors `ofList`, `cons`, `cast`, extremal
   compositions `ones` and `greedy`, and prefix-sum embedding `prefixSum` and inverse
   `ofPrefixSums`.
2. **Dominance distributive lattice**: Ordering by prefix sums gives a finite distributive lattice
   (`DistribLattice (BoundedComposition n p)`, and `BoundedOrder` for `[NeZero p]`) with `⊥ = ones`
   and `⊤ = greedy`.
3. **Generalized $p$-Fibonacci enumeration**: Recursive sequence `generalizedFib p n` and two-sided
   extension `generalizedFibZ p k`, proving
   `card_boundedComposition : Fintype.card (BoundedComposition n p) = generalizedFib p n`.
4. **Irreducibles in finite bounded distributive lattices**: Canonical equivalence
   `infIrredEquivSupIrred` proving `natCard_infIrred_eq_natCard_supIrred` and
   `card_infIrred_eq_card_supIrred` via Birkhoff duality.

## Main declarations

- `Combinatorics.BoundedComposition`, `Combinatorics.BoundedComposition.ofList`,
  `Combinatorics.BoundedComposition.ones`, `Combinatorics.BoundedComposition.greedy`: bounded
  compositions of $n$ with parts in $[1, p]$ and extremal elements.
- `Combinatorics.BoundedComposition.prefixSum`, `Combinatorics.BoundedComposition.ofPrefixSums`,
  `Combinatorics.BoundedComposition.instPartialOrder`,
  `Combinatorics.BoundedComposition.instDistribLattice`,
  `Combinatorics.BoundedComposition.instBoundedOrder`: prefix-sum dominance order and finite
  distributive lattice structure.
- `Combinatorics.generalizedFib`, `Combinatorics.generalizedFibZ`,
  `Combinatorics.card_boundedComposition`: generalized $p$-Fibonacci sequence and enumeration.
- `Combinatorics.infIrredEquivSupIrred`, `Combinatorics.natCard_infIrred_eq_natCard_supIrred`,
  `Combinatorics.card_infIrred_eq_card_supIrred`: equinumerosity of meet- and join-irreducible
  elements in finite bounded distributive lattices.

## References

* Nathanaël Hassler, *A bijection between edges of the Turán graph and irreducible elements in
  the dominance order lattice*, arXiv:2601.20590 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

/-! ### Bounded compositions and prefix sums -/

/-- A $p$-bounded composition of $n$ is a `Composition n` whose parts are all at most `p`. -/
@[ext]
structure BoundedComposition (n p : ℕ) where
  /-- The underlying integer composition of `n`. -/
  toComposition : Composition n
  /-- Upper bound `b ≤ p` on every part `b`. -/
  blocks_le : ∀ {b : ℕ}, b ∈ toComposition.blocks → b ≤ p
  deriving DecidableEq

namespace BoundedComposition

/-- Two bounded compositions of `n` are equal iff their block lists are equal. -/
theorem ext_blocks {n p : ℕ} {c₁ c₂ : BoundedComposition n p}
    (h : c₁.toComposition.blocks = c₂.toComposition.blocks) : c₁ = c₂ := by
  cases c₁
  cases c₂
  simp only [mk.injEq]
  exact Composition.ext h

/-- Characterization of equality of bounded compositions by block lists. -/
theorem ext_blocks_iff {n p : ℕ} {c₁ c₂ : BoundedComposition n p} :
    c₁ = c₂ ↔ c₁.toComposition.blocks = c₂.toComposition.blocks :=
  ⟨fun h ↦ h ▸ rfl, ext_blocks⟩

/-- The coercion from `BoundedComposition n p` to `Composition n` is injective. -/
theorem toComposition_injective {n p : ℕ} :
    Function.Injective (toComposition (n := n) (p := p)) := by
  intro c₁ c₂ h
  cases c₁
  cases c₂
  simp only [mk.injEq]
  exact h

/-- Membership of `BoundedComposition n p` inside `Composition n` as a subtype. -/
def subtypeEquiv (n p : ℕ) :
    BoundedComposition n p ≃ {c : Composition n // ∀ {b : ℕ}, b ∈ c.blocks → b ≤ p} where
  toFun c := ⟨c.toComposition, c.blocks_le⟩
  invFun c := ⟨c.val, c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `BoundedComposition n p` inherited from `Composition n`. -/
instance instFintype (n p : ℕ) : Fintype (BoundedComposition n p) :=
  Fintype.ofEquiv _ (subtypeEquiv n p).symm

/-- Construct a `BoundedComposition n p` from a list of positive integers bounded by `p` summing
to `n`. -/
def ofList (n p : ℕ) (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hle : ∀ b ∈ l, b ≤ p)
    (hsum : l.sum = n) : BoundedComposition n p where
  toComposition := ⟨l, fun hb ↦ hpos _ hb, hsum⟩
  blocks_le hb := hle _ hb

/-- Definitional unfolding of `BoundedComposition.ofList`. -/
lemma ofList_def (n p : ℕ) (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hle : ∀ b ∈ l, b ≤ p)
    (hsum : l.sum = n) :
    (ofList n p l hpos hle hsum).toComposition = ⟨l, fun hb ↦ hpos _ hb, hsum⟩ :=
  rfl

/-- Block list of a `BoundedComposition` built with `ofList`. -/
@[simp, grind =]
theorem blocks_ofList (n p : ℕ) (l : List ℕ) (hpos : ∀ b ∈ l, 0 < b) (hle : ∀ b ∈ l, b ≤ p)
    (hsum : l.sum = n) : (ofList n p l hpos hle hsum).toComposition.blocks = l :=
  rfl

/-- Prepend a single part `i ∈ [1, p]` to a bounded composition of `n`. -/
def cons {i n p : ℕ} (hi_pos : 0 < i) (hi_le : i ≤ p) (c : BoundedComposition n p) :
    BoundedComposition (i + n) p :=
  ofList (i + n) p (i :: c.toComposition.blocks)
    (fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hi_pos) c.toComposition.blocks_pos)
    (fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ hi_le) c.blocks_le)
    (by simp)

/-- Block list of `BoundedComposition.cons`. -/
@[simp, grind =]
theorem blocks_cons {i n p : ℕ} (hi_pos : 0 < i) (hi_le : i ≤ p)
    (c : BoundedComposition n p) :
    (c.cons hi_pos hi_le).toComposition.blocks = i :: c.toComposition.blocks :=
  rfl

/-- Cast a bounded composition of `m` to `BoundedComposition n p` along `m = n`. -/
def cast {m n p : ℕ} (c : BoundedComposition m p) (hmn : m = n) : BoundedComposition n p where
  toComposition := c.toComposition.cast hmn
  blocks_le hb := c.blocks_le hb

/-- Block list of `BoundedComposition.cast`. -/
@[simp, grind =]
theorem blocks_cast {m n p : ℕ} (c : BoundedComposition m p) (hmn : m = n) :
    (c.cast hmn).toComposition.blocks = c.toComposition.blocks :=
  rfl

/-- For `p ≥ 1` (`[NeZero p]`), the all-ones bounded composition `(1, ..., 1)` of `n`. -/
def ones (n p : ℕ) [NeZero p] : BoundedComposition n p where
  toComposition := Composition.ones n
  blocks_le {b} hb := by
    rw [Composition.ones_blocks, List.mem_replicate] at hb
    exact hb.2 ▸ NeZero.pos p

/-- Underlying composition of `BoundedComposition.ones`. -/
@[simp, grind =]
theorem toComposition_ones (n p : ℕ) [NeZero p] :
    (ones n p).toComposition = Composition.ones n :=
  rfl

/-- For `p ≥ 1` (`[NeZero p]`), the greedy bounded composition `(p, ..., p, n % p)` of `n`
omitting the remainder if `p ∣ n`. -/
def greedy (n p : ℕ) [NeZero p] : BoundedComposition n p :=
  ofList n p (List.replicate (n / p) p ++ if n % p = 0 then [] else [n % p])
    (fun b hb ↦ by
      rcases List.mem_append.mp hb with h1 | h2
      · rw [(List.mem_replicate.mp h1).2]; exact NeZero.pos p
      · split_ifs at h2 with hr
        · simp at h2
        · simp only [List.mem_singleton] at h2; exact h2 ▸ Nat.pos_of_ne_zero hr)
    (fun b hb ↦ by
      rcases List.mem_append.mp hb with h1 | h2
      · exact (List.mem_replicate.mp h1).2.le
      · split_ifs at h2 with hr
        · simp at h2
        · simp only [List.mem_singleton] at h2
          exact h2 ▸ (Nat.mod_lt n (NeZero.pos p)).le)
    (by
      have hdiv : (n / p) * p + n % p = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n p
      split_ifs with hr
      · simp only [List.append_nil, List.sum_replicate, smul_eq_mul]
        rw [hr, add_zero] at hdiv
        exact hdiv
      · simp only [List.sum_append, List.sum_replicate, smul_eq_mul, List.sum_singleton]
        exact hdiv)

/-- Block list of `BoundedComposition.greedy`. -/
@[simp, grind =]
theorem blocks_greedy (n p : ℕ) [NeZero p] :
    (greedy n p).toComposition.blocks =
      List.replicate (n / p) p ++ if n % p = 0 then [] else [n % p] :=
  rfl

/-- Prefix sums of `BoundedComposition.greedy`. -/
theorem sizeUpTo_greedy (n p k : ℕ) [NeZero p] :
    (greedy n p).toComposition.sizeUpTo k = min (p * k) n := by
  have hp : 0 < p := NeZero.pos p
  by_cases hkn : k ≤ n / p
  · rw [Composition.sizeUpTo, blocks_greedy,
      List.take_append_of_le_length (by rw [List.length_replicate]; exact hkn),
      List.take_replicate, Nat.min_eq_left hkn, List.sum_replicate, smul_eq_mul, mul_comm k p]
    have hmul : p * k ≤ n := (Nat.mul_le_mul_left p hkn).trans (Nat.mul_div_le n p)
    exact (Nat.min_eq_left hmul).symm
  · have hge : n / p + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hkn)
    have hlen : (greedy n p).toComposition.length ≤ k := by
      rw [Composition.length, blocks_greedy, List.length_append, List.length_replicate]
      split_ifs <;> simp <;> omega
    rw [(greedy n p).toComposition.sizeUpTo_ofLength_le k hlen]
    have hlt : n < p * k := by
      have hmod : n % p < p := Nat.mod_lt n hp
      have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
      calc
        n < p * (n / p) + p := by omega
        _ = p * (n / p + 1) := (Nat.mul_succ p (n / p)).symm
        _ ≤ p * k := Nat.mul_le_mul_left p hge
    exact (Nat.min_eq_right hlt.le).symm

/-- Every `BoundedComposition 0 p` equals the empty list composition. -/
theorem eq_empty_of_zero {p : ℕ} (c : BoundedComposition 0 p) : c.toComposition.blocks = [] := by
  cases h : c.toComposition.blocks with
  | nil => rfl
  | cons a t =>
    have hp := c.toComposition.blocks_pos (i := a) (by simp [h])
    have hs := c.toComposition.blocks_sum
    simp [h] at hs
    omega

/-- The singleton `BoundedComposition 0 p` has unique element `[]`. -/
instance instUniqueZero (p : ℕ) : Unique (BoundedComposition 0 p) where
  default := ofList 0 p [] (fun _ h ↦ by simp at h) (fun _ h ↦ by simp at h) rfl
  uniq c := ext_blocks (by simp [eq_empty_of_zero])

/-- For `n > 0` (`[NeZero n]`), there are no `0`-bounded compositions of `n`. -/
instance instIsEmptyPosZero (n : ℕ) [NeZero n] : IsEmpty (BoundedComposition n 0) where
  false c := by
    have hpos : 0 < c.toComposition.length := Composition.length_pos_of_pos _ (NeZero.pos n)
    have hmem : c.toComposition.blocks[0] ∈ c.toComposition.blocks := List.getElem_mem hpos
    have h1 := c.toComposition.blocks_pos hmem
    have h2 := c.blocks_le hmem
    omega

/-- For `n > 0`, `BoundedComposition n 0` is empty. -/
theorem isEmpty_of_pos_zero {n : ℕ} (hn : 0 < n) : IsEmpty (BoundedComposition n 0) :=
  let _ : NeZero n := NeZero.of_pos hn
  inferInstance

/-- Prefix-sum vector on `Fin (n + 1)` associated with `c : BoundedComposition n p`. -/
def prefixSum {n p : ℕ} (c : BoundedComposition n p) (k : Fin (n + 1)) : ℕ :=
  c.toComposition.sizeUpTo k

/-- Definitional unfolding of `BoundedComposition.prefixSum`. -/
lemma prefixSum_def {n p : ℕ} (c : BoundedComposition n p) (k : Fin (n + 1)) :
    c.prefixSum k = c.toComposition.sizeUpTo k :=
  rfl

/-- Evaluation of `prefixSum` at `k : Fin (n + 1)`. -/
theorem prefixSum_apply {n p : ℕ} (c : BoundedComposition n p) (k : Fin (n + 1)) :
    c.prefixSum k = c.toComposition.sizeUpTo k :=
  rfl

/-- Prefix sum at `0` vanishes. -/
@[simp, grind =]
theorem prefixSum_zero {n p : ℕ} (c : BoundedComposition n p) : c.prefixSum 0 = 0 := by
  simp [prefixSum_apply]

/-- Prefix sum at `Fin.last n` equals `n`. -/
@[simp, grind =]
theorem prefixSum_last {n p : ℕ} (c : BoundedComposition n p) :
    c.prefixSum (Fin.last n) = n := by
  simpa [prefixSum_apply] using c.toComposition.sizeUpTo_ofLength_le n c.toComposition.length_le

/-- Prefix sums are monotone. -/
theorem monotone_prefixSum {n p : ℕ} (c : BoundedComposition n p) : Monotone c.prefixSum :=
  fun _ _ hab ↦ c.toComposition.monotone_sizeUpTo (Fin.le_def.mp hab)

private theorem sizeUpTo_strictMono_lt_length {n : ℕ} (c : Composition n) {i j : ℕ}
    (hij : i < j) (hil : i < c.length) : c.sizeUpTo i < c.sizeUpTo j :=
  lt_of_lt_of_le (c.sizeUpTo_strict_mono hil) (c.monotone_sizeUpTo hij)

private theorem lt_length_of_sizeUpTo_lt {n : ℕ} (c : Composition n) {i : ℕ}
    (hi : c.sizeUpTo i < n) : i < c.length := by
  by_contra h
  have := c.sizeUpTo_ofLength_le i (Nat.le_of_not_gt h)
  omega

/-- Prefix sums increase strictly while below `n`. -/
theorem prefixSum_strict_of_lt {n p : ℕ} (c : BoundedComposition n p) {i j : Fin (n + 1)}
    (hij : i < j) (hi : c.prefixSum i < n) : c.prefixSum i < c.prefixSum j :=
  sizeUpTo_strictMono_lt_length c.toComposition hij (lt_length_of_sizeUpTo_lt _ hi)

/-- Adjacent prefix sums increase by at most `p`. -/
theorem prefixSum_succ_le_add {n p : ℕ} (c : BoundedComposition n p) (k : Fin n) :
    c.prefixSum k.succ ≤ c.prefixSum k.castSucc + p := by
  simp only [prefixSum_apply, Fin.val_succ, Fin.val_castSucc]
  by_cases hk : (k : ℕ) < c.toComposition.length
  · rw [c.toComposition.sizeUpTo_succ hk]
    exact Nat.add_le_add_left (c.blocks_le (List.getElem_mem hk)) _
  · have hge : c.toComposition.length ≤ k := Nat.le_of_not_gt hk
    rw [c.toComposition.sizeUpTo_ofLength_le k hge,
      c.toComposition.sizeUpTo_ofLength_le (k + 1) (Nat.le_succ_of_le hge)]
    omega

private theorem length_eq_of_prefixSum_eq {n p : ℕ} {c₁ c₂ : BoundedComposition n p}
    (h : c₁.prefixSum = c₂.prefixSum) : c₁.toComposition.length = c₂.toComposition.length := by
  by_contra hne
  wlog hlt : c₁.toComposition.length < c₂.toComposition.length
  · exact this h.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hne))
  have hl1 : c₁.toComposition.length ≤ n := c₁.toComposition.length_le
  let k : Fin (n + 1) := ⟨c₁.toComposition.length, Nat.lt_succ_of_le hl1⟩
  have h1 : c₁.prefixSum k = n := c₁.toComposition.sizeUpTo_ofLength_le _ le_rfl
  have h2 : c₂.prefixSum k < c₂.toComposition.sizeUpTo c₂.toComposition.length :=
    sizeUpTo_strictMono_lt_length c₂.toComposition hlt hlt
  rw [Composition.sizeUpTo_length] at h2
  have hk := congrFun h k
  omega

/-- Prefix-sum vectors uniquely determine bounded compositions. -/
theorem prefixSum_injective {n p : ℕ} :
    Function.Injective (prefixSum (n := n) (p := p)) := by
  intro c₁ c₂ h
  have hlen : c₁.toComposition.length = c₂.toComposition.length := length_eq_of_prefixSum_eq h
  refine ext_blocks (List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_)
  have hi_n : i + 1 ≤ n := Nat.le_trans hi₁ c₁.toComposition.length_le
  let k₀ : Fin (n + 1) := ⟨i, by omega⟩
  let k₁ : Fin (n + 1) := ⟨i + 1, by omega⟩
  have h0 := congrFun h k₀
  have h1 := congrFun h k₁
  simp only [prefixSum_apply, k₀, k₁] at h0 h1
  rw [c₁.toComposition.sizeUpTo_succ hi₁, c₂.toComposition.sizeUpTo_succ hi₂] at h1
  omega

private theorem lower_fin_card_iff {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hlower : ∀ {i j : Fin n}, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ (i : ℕ) < #(Finset.univ.filter P) := by
  let m := #(Finset.univ.filter P)
  have hsub : Finset.univ.filter P = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m := by
    have hm_le : m ≤ n := by
      simpa [m] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) P
    have hcard_lt : #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m) = m := by
      simpa using Finset.card_bij (s := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m)
        (t := Finset.range m) (fun j _ ↦ (j : ℕ))
        (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        fun a ha ↦ ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hm_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
    by_contra hne
    have hnot : ¬ (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m) ⊆ Finset.univ.filter P :=
      fun hsub' ↦ hne (Finset.eq_of_subset_of_card_le hsub' hcard_lt.ge).symm
    obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp hnot
    have ha_lt : (a : ℕ) < m := (Finset.mem_filter.mp ha1).2
    have ha_nP : ¬ P a := fun hPa ↦ ha2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPa⟩)
    have hsub_a : Finset.univ.filter P ⊆ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < a := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hba
      exact ha_nP (hlower (Fin.le_def.mpr (Nat.le_of_not_lt hba)) (Finset.mem_filter.mp hb).2)
    have hle_a : m ≤ (a : ℕ) := by
      calc
        m ≤ #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (a : ℕ)) := Finset.card_le_card hsub_a
        _ ≤ #(Finset.range (a : ℕ)) := Finset.card_le_card_of_injOn Fin.val
          (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) fun _ _ _ _ h ↦ Fin.ext h
        _ = (a : ℕ) := Finset.card_range _
    omega
  constructor
  · intro hPi
    have hm : i ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩
    rw [hsub, Finset.mem_filter] at hm
    exact hm.2
  · intro hi_lt
    have hm : i ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_lt⟩
    rw [← hsub, Finset.mem_filter] at hm
    exact hm.2

private theorem sum_take_ofFn_sub {n m : ℕ} (hm : m ≤ n) (s : Fin (n + 1) → ℕ)
    (hmono : Monotone s) (k : ℕ) (hk : k ≤ m) :
    ((List.ofFn fun i : Fin m ↦
        s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩).take k).sum =
      s ⟨k, by omega⟩ - s 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_m : k < m := hk
    have htake :
        (List.ofFn fun i : Fin m ↦ s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩).take (k + 1) =
          (List.ofFn fun i : Fin m ↦ s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩).take k ++
            [s ⟨k + 1, by omega⟩ - s ⟨k, by omega⟩] := by
      rw [List.take_succ_eq_append_getElem (by simpa)]
      simp [List.getElem_ofFn]
    rw [htake, List.sum_append, List.sum_singleton, ih hk_m.le]
    have h0k : s 0 ≤ s ⟨k, by omega⟩ := hmono (Fin.zero_le _)
    have hkk : s ⟨k, by omega⟩ ≤ s ⟨k + 1, by omega⟩ :=
      hmono (Fin.le_def.mpr (Nat.le_succ k))
    omega

private theorem ofPrefixSums_eq_n {n : ℕ} (s : Fin (n + 1) → ℕ) (hlast : s (Fin.last n) = n)
    (hmono : Monotone s) :
    let m := #(Finset.univ.filter fun i : Fin n ↦ s i.castSucc < n)
    ∀ hm : m ≤ n, s ⟨m, Nat.lt_succ_of_le hm⟩ = n := by
  intro m hm
  have hlower := lower_fin_card_iff (P := fun i : Fin n ↦ s i.castSucc < n)
    (fun {i j} hij hj ↦ lt_of_le_of_lt (hmono (Fin.le_def.mpr (Fin.le_def.mp hij))) hj)
  by_cases hmn : m = n
  · have hfl : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simpa using hmn)
    rw [hfl, hlast]
  · have hmlt : m < n := lt_of_le_of_ne hm hmn
    have hnlt : ¬ s (⟨m, hmlt⟩ : Fin n).castSucc < n :=
      fun hc ↦ Nat.lt_irrefl _ ((hlower ⟨m, hmlt⟩).mp hc)
    have hle_last : s ⟨m, Nat.lt_succ_of_le hm⟩ ≤ n := by
      simpa [hlast] using hmono (Fin.le_last _)
    exact le_antisymm hle_last (Nat.le_of_not_gt hnlt)

end BoundedComposition

end Combinatorics

namespace Combinatorics

namespace BoundedComposition

@[expose] public section

/-- Reconstruct a `BoundedComposition n p` from a valid prefix-sum vector on `Fin (n + 1)`. -/
def ofPrefixSums {n p : ℕ} (s : Fin (n + 1) → ℕ) (h0 : s 0 = 0)
    (hlast : s (Fin.last n) = n) (hmono : Monotone s)
    (hstrict : ∀ {i j : Fin (n + 1)}, i < j → s i < n → s i < s j)
    (hstep : ∀ k : Fin n, s k.succ ≤ s k.castSucc + p) :
    BoundedComposition n p :=
  let m : ℕ := #(Finset.univ.filter fun i : Fin n ↦ s i.castSucc < n)
  let hm_le : m ≤ n := by
    simpa [m] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  let blocks : List ℕ :=
    List.ofFn fun i : Fin m ↦ s ⟨i.val + 1, by omega⟩ - s ⟨i.val, by omega⟩
  ofList n p blocks
    (fun b hb ↦ by
      rw [List.mem_ofFn'] at hb
      obtain ⟨⟨i, hi⟩, rfl⟩ := hb
      have hlower : ∀ k : Fin n, s k.castSucc < n ↔ (k : ℕ) < m :=
        lower_fin_card_iff
          (fun {a b} hab hb' ↦ lt_of_le_of_lt (hmono (Fin.le_def.mpr (Fin.le_def.mp hab))) hb')
      have hi_lt : s (⟨i, by omega⟩ : Fin n).castSucc < n := (hlower ⟨i, by omega⟩).mpr hi
      have hst : s ⟨i, by omega⟩ < s ⟨i + 1, by omega⟩ :=
        hstrict (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (Fin.lt_def.mpr (by simp)) hi_lt
      exact Nat.sub_pos_of_lt hst)
    (fun b hb ↦ by
      rw [List.mem_ofFn'] at hb
      obtain ⟨⟨i, hi⟩, rfl⟩ := hb
      have hk : s ⟨i + 1, by omega⟩ ≤ s ⟨i, by omega⟩ + p := hstep ⟨i, by omega⟩
      exact Nat.sub_le_iff_le_add'.mpr hk)
    (by
      have hm_val : s ⟨m, Nat.lt_succ_of_le hm_le⟩ = n := ofPrefixSums_eq_n s hlast hmono hm_le
      have hs := sum_take_ofFn_sub hm_le s hmono m le_rfl
      rw [List.take_of_length_le (by simp), h0, Nat.sub_zero, hm_val] at hs
      exact hs)

/-- `prefixSum` recovers `s` from `ofPrefixSums s`. -/
@[simp]
theorem prefixSum_ofPrefixSums {n p : ℕ} (s : Fin (n + 1) → ℕ) (h0 : s 0 = 0)
    (hlast : s (Fin.last n) = n) (hmono : Monotone s)
    (hstrict : ∀ {i j : Fin (n + 1)}, i < j → s i < n → s i < s j)
    (hstep : ∀ k : Fin n, s k.succ ≤ s k.castSucc + p) (k : Fin (n + 1)) :
    (ofPrefixSums s h0 hlast hmono hstrict hstep).prefixSum k = s k := by
  dsimp [ofPrefixSums, prefixSum, Composition.sizeUpTo]
  set m := #(Finset.univ.filter fun i : Fin n ↦ s i.castSucc < n)
  have hm_le : m ≤ n := by
    simpa [m] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  have hm_val : s ⟨m, Nat.lt_succ_of_le hm_le⟩ = n := ofPrefixSums_eq_n s hlast hmono hm_le
  by_cases hk : (k : ℕ) ≤ m
  · rw [sum_take_ofFn_sub hm_le s hmono k hk, h0, Nat.sub_zero]
  · have hm_lt : m < k := Nat.lt_of_not_ge hk
    have hsum := sum_take_ofFn_sub hm_le s hmono m le_rfl
    rw [List.take_of_length_le (by simp), h0, Nat.sub_zero, hm_val] at hsum
    rw [List.take_of_length_le (by simp; omega), hsum]
    have hmk : (⟨m, Nat.lt_succ_of_le hm_le⟩ : Fin (n + 1)) ≤ k := Fin.le_def.mpr hm_lt.le
    have h1 : n ≤ s k := by simpa [hm_val] using hmono hmk
    have h2 : s k ≤ n := by simpa [hlast] using hmono (Fin.le_last k)
    exact (le_antisymm h2 h1).symm

/-! ### Dominance partial order, distributive lattice, and bounded order -/

/-- The dominance partial order on `BoundedComposition n p`:
`c₁ ≤ c₂` iff every prefix sum of `c₁` is at most the corresponding prefix sum of `c₂`. -/
instance instPartialOrder (n p : ℕ) : PartialOrder (BoundedComposition n p) where
  le c₁ c₂ := ∀ k : Fin (n + 1), c₁.prefixSum k ≤ c₂.prefixSum k
  le_refl _ _ := le_rfl
  le_trans _ _ _ h12 h23 k := le_trans (h12 k) (h23 k)
  le_antisymm _ _ h12 h21 :=
    prefixSum_injective (funext fun k ↦ le_antisymm (h12 k) (h21 k))

/-- Decidability of the dominance order on `BoundedComposition n p`. -/
instance instDecidableLE (n p : ℕ) : DecidableLE (BoundedComposition n p) :=
  fun c₁ c₂ ↦ inferInstanceAs (Decidable (∀ k : Fin (n + 1), c₁.prefixSum k ≤ c₂.prefixSum k))

/-- Dominance order characterized by `prefixSum`. -/
@[simp, grind =]
theorem le_iff_prefixSum {n p : ℕ} {c₁ c₂ : BoundedComposition n p} :
    c₁ ≤ c₂ ↔ ∀ k : Fin (n + 1), c₁.prefixSum k ≤ c₂.prefixSum k :=
  Iff.rfl

/-- Dominance order characterized over all natural numbers `k : ℕ`. -/
theorem le_iff_sizeUpTo {n p : ℕ} {c₁ c₂ : BoundedComposition n p} :
    c₁ ≤ c₂ ↔ ∀ k : ℕ, c₁.toComposition.sizeUpTo k ≤ c₂.toComposition.sizeUpTo k := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ h k⟩
  by_cases hk : k ≤ n
  · exact h ⟨k, Nat.lt_succ_of_le hk⟩
  · have hk' : n ≤ k := Nat.le_of_not_ge hk
    rw [c₁.toComposition.sizeUpTo_ofLength_le k (c₁.toComposition.length_le.trans hk'),
      c₂.toComposition.sizeUpTo_ofLength_le k (c₂.toComposition.length_le.trans hk')]

/-- Dominance order characterized up to `min c₁.length c₂.length`, matching the classical
definition over parts $1 \le k \le \min(m, \ell)$. -/
theorem le_iff_min_length {n p : ℕ} {c₁ c₂ : BoundedComposition n p} :
    c₁ ≤ c₂ ↔ ∀ k ≤ min c₁.toComposition.length c₂.toComposition.length,
      c₁.toComposition.sizeUpTo k ≤ c₂.toComposition.sizeUpTo k := by
  rw [le_iff_sizeUpTo]
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  by_cases hk : k ≤ min c₁.toComposition.length c₂.toComposition.length
  · exact h k hk
  · have hlt : min c₁.toComposition.length c₂.toComposition.length < k := Nat.lt_of_not_ge hk
    rcases le_total c₁.toComposition.length c₂.toComposition.length with h12 | h21
    · rw [Nat.min_eq_left h12] at hlt
      by_cases h2k : c₂.toComposition.length ≤ k
      · rw [c₂.toComposition.sizeUpTo_ofLength_le k h2k]
        exact c₁.toComposition.sizeUpTo_le k
      · have hk2 : k < c₂.toComposition.length := Nat.lt_of_not_ge h2k
        have hlen1_lt2 : c₁.toComposition.length < c₂.toComposition.length := hlt.trans hk2
        have hn_le : n ≤ c₂.toComposition.sizeUpTo c₁.toComposition.length := by
          simpa [Composition.sizeUpTo_length] using h c₁.toComposition.length (le_min le_rfl h12)
        have hlt_n := sizeUpTo_strictMono_lt_length c₂.toComposition hlen1_lt2 hlen1_lt2
        rw [Composition.sizeUpTo_length] at hlt_n
        omega
    · rw [Nat.min_eq_right h21] at hlt
      rw [c₂.toComposition.sizeUpTo_ofLength_le k hlt.le]
      exact c₁.toComposition.sizeUpTo_le k

private theorem lt_prefixSum_of_min_lt {n p : ℕ} (c₁ c₂ : BoundedComposition n p)
    {i j : Fin (n + 1)} (hij : i < j) (hmin : min (c₁.prefixSum i) (c₂.prefixSum i) < n) :
    min (c₁.prefixSum i) (c₂.prefixSum i) < c₁.prefixSum j := by
  by_cases hc : c₁.prefixSum i < n
  · exact lt_of_le_of_lt (min_le_left _ _) (c₁.prefixSum_strict_of_lt hij hc)
  · have hle : c₁.prefixSum i ≤ n :=
      calc
        c₁.prefixSum i ≤ c₁.prefixSum (Fin.last n) := c₁.monotone_prefixSum (Fin.le_last i)
        _ = n := c₁.prefixSum_last
    have heq : c₁.prefixSum i = n := le_antisymm hle (Nat.le_of_not_gt hc)
    calc
      min (c₁.prefixSum i) (c₂.prefixSum i) < n := hmin
      _ = c₁.prefixSum i := heq.symm
      _ ≤ c₁.prefixSum j := c₁.monotone_prefixSum hij.le

private theorem min_prefixSums_strict {n p : ℕ} (c₁ c₂ : BoundedComposition n p)
    {i j : Fin (n + 1)} (hij : i < j) (hmin : min (c₁.prefixSum i) (c₂.prefixSum i) < n) :
    min (c₁.prefixSum i) (c₂.prefixSum i) < min (c₁.prefixSum j) (c₂.prefixSum j) :=
  lt_min
    (lt_prefixSum_of_min_lt c₁ c₂ hij hmin)
    (by
      simpa [min_comm] using
        lt_prefixSum_of_min_lt c₂ c₁ hij (by simpa [min_comm] using hmin))

private theorem min_prefixSums_step {n p : ℕ} (c₁ c₂ : BoundedComposition n p) (k : Fin n) :
    min (c₁.prefixSum k.succ) (c₂.prefixSum k.succ) ≤
      min (c₁.prefixSum k.castSucc) (c₂.prefixSum k.castSucc) + p := by
  rcases le_total (c₁.prefixSum k.castSucc) (c₂.prefixSum k.castSucc) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (c₁.prefixSum_succ_le_add k)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (c₂.prefixSum_succ_le_add k)

/-- Meet in the dominance lattice, defined by pointwise minimum of prefix sums. -/
instance instMin (n p : ℕ) : Min (BoundedComposition n p) where
  min c₁ c₂ :=
    ofPrefixSums (fun k ↦ min (c₁.prefixSum k) (c₂.prefixSum k))
      (by rw [c₁.prefixSum_zero, c₂.prefixSum_zero, min_self])
      (by rw [c₁.prefixSum_last, c₂.prefixSum_last, min_self])
      (fun _ _ h ↦ min_le_min (c₁.monotone_prefixSum h) (c₂.monotone_prefixSum h))
      (fun hij hmin ↦ by exact min_prefixSums_strict c₁ c₂ hij hmin)
      (fun k ↦ by exact min_prefixSums_step c₁ c₂ k)

/-- Join in the dominance lattice, defined by pointwise maximum of prefix sums. -/
instance instMax (n p : ℕ) : Max (BoundedComposition n p) where
  max c₁ c₂ :=
    ofPrefixSums (fun k ↦ max (c₁.prefixSum k) (c₂.prefixSum k))
      (by rw [c₁.prefixSum_zero, c₂.prefixSum_zero, max_self])
      (by rw [c₁.prefixSum_last, c₂.prefixSum_last, max_self])
      (fun _ _ h ↦ max_le_max (c₁.monotone_prefixSum h) (c₂.monotone_prefixSum h))
      (fun {i j} hij hmax ↦ by
        rcases max_lt_iff.mp hmax with ⟨h1, h2⟩
        rcases le_total (c₁.prefixSum i) (c₂.prefixSum i) with h | h
        · rw [max_eq_right h]
          exact lt_max_of_lt_right (c₂.prefixSum_strict_of_lt hij h2)
        · rw [max_eq_left h]
          exact lt_max_of_lt_left (c₁.prefixSum_strict_of_lt hij h1))
      (fun k ↦ max_le
        ((c₁.prefixSum_succ_le_add k).trans (Nat.add_le_add_right (le_max_left _ _) p))
        ((c₂.prefixSum_succ_le_add k).trans (Nat.add_le_add_right (le_max_right _ _) p)))

/-- Prefix sums of a meet equal the pointwise minimum of the prefix sums. -/
@[simp, grind =]
theorem prefixSum_min {n p : ℕ} (c₁ c₂ : BoundedComposition n p) (k : Fin (n + 1)) :
    (c₁ ⊓ c₂).prefixSum k = min (c₁.prefixSum k) (c₂.prefixSum k) := by
  exact prefixSum_ofPrefixSums _ _ _ _
    (fun hij hmin ↦ min_prefixSums_strict c₁ c₂ hij hmin)
    (fun k ↦ min_prefixSums_step c₁ c₂ k) k

/-- Prefix sums of a join equal the pointwise maximum of the prefix sums. -/
@[simp, grind =]
theorem prefixSum_max {n p : ℕ} (c₁ c₂ : BoundedComposition n p) (k : Fin (n + 1)) :
    (c₁ ⊔ c₂).prefixSum k = max (c₁.prefixSum k) (c₂.prefixSum k) :=
  prefixSum_ofPrefixSums _ _ _ _ _ _ k

/-- Finite distributive lattice structure on `BoundedComposition n p` under dominance order. -/
instance instDistribLattice (n p : ℕ) : DistribLattice (BoundedComposition n p) :=
  Function.Injective.distribLattice prefixSum prefixSum_injective
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ lt_iff_le_not_ge)
    (fun a b ↦ funext fun k ↦ prefixSum_max a b k)
    (fun a b ↦ funext fun k ↦ prefixSum_min a b k)

private theorem min_le_sizeUpTo {n : ℕ} (c : Composition n) (k : ℕ) : min k n ≤ c.sizeUpTo k := by
  by_cases hk : k ≤ c.length
  · refine le_trans (min_le_left _ _) ?_
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < c.length := hk
      rw [c.sizeUpTo_succ hk_lt]
      have hpos : 1 ≤ c.blocks[k] := c.blocks_pos (List.getElem_mem hk_lt)
      have := ih hk_lt.le
      omega
  · rw [c.sizeUpTo_ofLength_le k (Nat.le_of_not_ge hk)]
    exact min_le_right _ _

private theorem sizeUpTo_le_mul {n p : ℕ} (c : BoundedComposition n p) (k : ℕ) :
    c.toComposition.sizeUpTo k ≤ min (p * k) n := by
  refine le_min ?_ (c.toComposition.sizeUpTo_le k)
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < c.toComposition.length
    · rw [c.toComposition.sizeUpTo_succ hk]
      have hle := c.blocks_le (List.getElem_mem hk)
      have hmul : p * k + p = p * (k + 1) := Nat.mul_succ p k |>.symm
      omega
    · rw [c.toComposition.sizeUpTo_ofLength_le (k + 1) (by omega),
        ← c.toComposition.sizeUpTo_ofLength_le k (Nat.le_of_not_gt hk)]
      exact le_trans ih (Nat.mul_le_mul_left p (Nat.le_succ k))

private theorem sizeUpTo_ones (n k : ℕ) : (Composition.ones n).sizeUpTo k = min k n := by
  rw [Composition.sizeUpTo, Composition.ones_blocks, List.take_replicate, List.sum_replicate,
    smul_eq_mul, mul_one]

/-- Bounded order on `BoundedComposition n p` when `p ≥ 1` (`[NeZero p]`), with `⊥ = ones n p`
and `⊤ = greedy n p`. -/
instance instBoundedOrder (n p : ℕ) [NeZero p] : BoundedOrder (BoundedComposition n p) where
  bot := ones n p
  bot_le c k := by
    simp only [prefixSum_apply, toComposition_ones, sizeUpTo_ones]
    exact min_le_sizeUpTo c.toComposition k
  top := greedy n p
  le_top c k := by
    simp only [prefixSum_apply, sizeUpTo_greedy]
    exact sizeUpTo_le_mul c k

/-- The least element of `BoundedComposition n p` (`[NeZero p]`) is `BoundedComposition.ones`. -/
@[simp, grind =]
theorem bot_eq_ones (n p : ℕ) [NeZero p] : (⊥ : BoundedComposition n p) = ones n p :=
  rfl

/-- The greatest element of `BoundedComposition n p` (`[NeZero p]`) is `BoundedComposition.greedy`.
-/
@[simp, grind =]
theorem top_eq_greedy (n p : ℕ) [NeZero p] : (⊤ : BoundedComposition n p) = greedy n p :=
  rfl

end

end BoundedComposition

end Combinatorics

namespace Combinatorics

@[expose] public section

/-! ### Generalized $p$-Fibonacci enumeration -/

/-- The generalized $p$-Fibonacci sequence $(F_n^p)_{n \ge 0}$, defined recursively by
$F_0^p = 1$ and $F_n^p = \sum_{i=1}^{\min(p, n)} F_{n-i}^p$ for $n \ge 1$. -/
def generalizedFib (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ i ∈ (Finset.Icc 1 (min p (n + 1))).attach, generalizedFib p (n + 1 - i.val)
decreasing_by
  have := Finset.mem_Icc.mp i.property
  omega

/-- Base case `F_0^p = 1` of the generalized $p$-Fibonacci sequence. -/
@[simp, grind =]
theorem generalizedFib_zero (p : ℕ) : generalizedFib p 0 = 1 := by
  rw [generalizedFib]

/-- Recurrence relation $F_{n+1}^p = \sum_{i=1}^{\min(p, n+1)} F_{n+1-i}^p$. -/
@[simp, grind =]
theorem generalizedFib_succ (p n : ℕ) :
    generalizedFib p (n + 1) =
      ∑ i ∈ Finset.Icc 1 (min p (n + 1)), generalizedFib p (n + 1 - i) := by
  rw [generalizedFib, Finset.sum_attach _ (fun i ↦ generalizedFib p (n + 1 - i))]

/-- Two-sided extension $(F_k^p)_{k \in \mathbb{Z}}$ of `generalizedFib`, vanishing at negative
indices. -/
def generalizedFibZ (p : ℕ) (k : ℤ) : ℕ :=
  if k < 0 then 0 else generalizedFib p k.toNat

/-- Vanishing of `generalizedFibZ` at negative integer indices. -/
@[simp, grind =]
theorem generalizedFibZ_neg (p : ℕ) {k : ℤ} (hk : k < 0) : generalizedFibZ p k = 0 := by
  simp [generalizedFibZ, hk]

/-- Agreement of `generalizedFibZ` with `generalizedFib` on nonnegative integers. -/
@[simp, grind =]
theorem generalizedFibZ_ofNat (p n : ℕ) : generalizedFibZ p (n : ℤ) = generalizedFib p n := by
  simp [generalizedFibZ]

/-- Recurrence $F_n^p = \sum_{i=1}^p F_{n-i}^p$ over integers $n \ge 1$. -/
theorem generalizedFibZ_pos (p : ℕ) {n : ℤ} (hn : 0 < n) :
    generalizedFibZ p n = ∑ i ∈ Finset.Icc (1 : ℤ) p, generalizedFibZ p (n - i) := by
  lift n to ℕ using hn.le
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp at hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [generalizedFibZ_ofNat, generalizedFib_succ]
  have hsplit : Finset.Icc (1 : ℤ) p =
      Finset.Icc (1 : ℤ) (min p (m + 1) : ℕ) ∪
        Finset.Ioc ((min p (m + 1) : ℕ) : ℤ) (p : ℤ) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (min p (m + 1) : ℕ))
      (Finset.Ioc ((min p (m + 1) : ℕ) : ℤ) (p : ℤ)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ x ∈ Finset.Ioc ((min p (m + 1) : ℕ) : ℤ) (p : ℤ),
      generalizedFibZ p ((m + 1 : ℕ) - x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Finset.mem_Ioc] at hx
    exact generalizedFibZ_neg p (by omega)
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun (i : ℕ) _ ↦ (i : ℤ))
    (fun i hi ↦ by have hi' := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun a₁ a₂ _ _ h ↦ Nat.cast_inj.mp h)
    (fun b hb ↦ by
      have hb' := Finset.mem_Icc.mp hb
      refine ⟨b.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    (fun i hi ↦ ?_)
  have hi' := Finset.mem_Icc.mp hi
  have hsub : ((m + 1 : ℕ) : ℤ) - (i : ℤ) = ((m + 1 - i : ℕ) : ℤ) := by omega
  rw [hsub, generalizedFibZ_ofNat]

private theorem heq_of_blocks_eq {m₁ m₂ p : ℕ} (hm : m₁ = m₂)
    {c₁ : BoundedComposition m₁ p} {c₂ : BoundedComposition m₂ p}
    (hb : c₁.toComposition.blocks = c₂.toComposition.blocks) : c₁ ≍ c₂ := by
  subst hm
  exact heq_of_eq (BoundedComposition.ext_blocks hb)

/-- Exact cardinality of `BoundedComposition n p`: $|\mathbb{F}_n^p| = F_n^p$. -/
theorem card_boundedComposition (n p : ℕ) :
    Fintype.card (BoundedComposition n p) = generalizedFib p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Fintype.card_unique, generalizedFib_zero]
    | succ n =>
      let e : BoundedComposition (n + 1) p ≃
          Σ i : Finset.Icc 1 (min p (n + 1)), BoundedComposition (n + 1 - i.val) p :=
        { toFun := fun c ↦
            let hpos : 0 < c.toComposition.length :=
              c.toComposition.length_pos_of_pos (Nat.succ_pos n)
            let head := c.toComposition.blocks[0]
            have hhead_mem : head ∈ c.toComposition.blocks := List.getElem_mem hpos
            have hhead_pos : 1 ≤ head := c.toComposition.blocks_pos hhead_mem
            have hhead_le_p : head ≤ p := c.blocks_le hhead_mem
            have hsum_eq : head + c.toComposition.blocks.tail.sum = n + 1 := by
              have hne : c.toComposition.blocks ≠ [] := by
                intro he; simp [Composition.length, he] at hpos
              obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
              have hs := c.toComposition.blocks_sum
              simpa [head, ht] using hs
            have hi : head ∈ Finset.Icc 1 (min p (n + 1)) :=
              Finset.mem_Icc.mpr ⟨hhead_pos, le_min hhead_le_p (by omega)⟩
            ⟨⟨head, hi⟩, BoundedComposition.ofList (n + 1 - head) p c.toComposition.blocks.tail
              (fun b hb ↦ c.toComposition.blocks_pos (List.mem_of_mem_tail hb))
              (fun b hb ↦ c.blocks_le (List.mem_of_mem_tail hb))
              (by omega)⟩
          invFun := fun ⟨i, c'⟩ ↦
            have hi' := Finset.mem_Icc.mp i.property
            have hi_le_n : i.val ≤ n + 1 := hi'.2.trans (min_le_right _ _)
            (c'.cons (by omega) (le_trans hi'.2 (min_le_left _ _))).cast (by omega)
          left_inv := fun c ↦ by
            refine BoundedComposition.ext_blocks ?_
            simp only [BoundedComposition.blocks_cast, BoundedComposition.blocks_cons,
              BoundedComposition.blocks_ofList]
            have hpos : 0 < c.toComposition.length :=
              c.toComposition.length_pos_of_pos (Nat.succ_pos n)
            have hne : c.toComposition.blocks ≠ [] := by
              intro he; simp [Composition.length, he] at hpos
            obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
            simp [ht]
          right_inv := fun ⟨i, c'⟩ ↦ by
            have hi' := Finset.mem_Icc.mp i.property
            have hi_le_n : i.val ≤ n + 1 := hi'.2.trans (min_le_right _ _)
            refine Sigma.ext (Subtype.ext ?_) ?_
            · simp
            · refine heq_of_blocks_eq (by simp) (by simp) }
      rw [Fintype.card_congr e, Fintype.card_sigma, generalizedFib_succ]
      rw [← Finset.sum_coe_sort (Finset.Icc 1 (min p (n + 1)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi' := Finset.mem_Icc.mp i.property
      exact ih (n + 1 - i.val) (by omega)

end

end Combinatorics

namespace Combinatorics

public section

/-! ### Equinumerosity of meet- and join-irreducibles in finite bounded distributive lattices -/

/-- Canonical bijection between meet-irreducible and join-irreducible elements in any finite
bounded distributive lattice, constructed via Birkhoff duality. -/
noncomputable def infIrredEquivSupIrred (L : Type*) [DistribLattice L] [BoundedOrder L]
    [Finite L] :
    {x : L // InfIrred x} ≃ {y : L // SupIrred y} :=
  let P := {y : L // SupIrred y}
  let complDual : LowerSet P ≃o (LowerSet Pᵒᵈ)ᵒᵈ :=
    { toFun := fun I ↦ OrderDual.toDual
        ⟨OrderDual.ofDual ⁻¹' (I : Set P)ᶜ, I.lower.compl.toDual⟩
      invFun := fun J ↦
        let J' : LowerSet Pᵒᵈ := OrderDual.ofDual J
        ⟨(OrderDual.toDual ⁻¹' (J' : Set Pᵒᵈ))ᶜ, J'.lower.ofDual.compl⟩
      left_inv := fun I ↦ SetLike.ext fun _ ↦ not_not
      right_inv := fun J ↦ OrderDual.ofDual.injective (SetLike.ext fun _ ↦ not_not)
      map_rel_iff' := fun {I₁ I₂} ↦ by
        change (OrderDual.ofDual ⁻¹' (I₂ : Set P)ᶜ) ⊆ (OrderDual.ofDual ⁻¹' (I₁ : Set P)ᶜ) ↔
          (I₁ : Set P) ⊆ (I₂ : Set P)
        refine ⟨fun h x hx ↦ ?_, fun h x hx h1 ↦ hx (h h1)⟩
        by_contra hnx
        exact h (a := OrderDual.toDual x) hnx hx }
  let e₁ : {x : L // InfIrred x} ≃o {I : LowerSet P // InfIrred I} :=
    (OrderIso.lowerSetSupIrredOfFinite L).infIrredCongr
  let e₂ : {I : LowerSet P // InfIrred I} ≃o {J : (LowerSet Pᵒᵈ)ᵒᵈ // InfIrred J} :=
    complDual.infIrredCongr
  let e₃ : {J : (LowerSet Pᵒᵈ)ᵒᵈ // InfIrred J} ≃ {K : LowerSet Pᵒᵈ // SupIrred K} :=
    { toFun := fun J ↦ ⟨OrderDual.ofDual J.val, supIrred_ofDual.mpr J.property⟩
      invFun := fun K ↦ ⟨OrderDual.toDual K.val, infIrred_toDual.mpr K.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₄ : {K : LowerSet Pᵒᵈ // SupIrred K} ≃ Pᵒᵈ :=
    (OrderIso.supIrredLowerSet (α := Pᵒᵈ)).symm.toEquiv
  let e₅ : Pᵒᵈ ≃ P :=
    OrderDual.ofDual
  e₁.toEquiv.trans (e₂.toEquiv.trans (e₃.trans (e₄.trans e₅)))

/-- In any finite bounded distributive lattice, the number of meet-irreducible elements equals the
number of join-irreducible elements (`Nat.card`). -/
theorem natCard_infIrred_eq_natCard_supIrred (L : Type*) [DistribLattice L] [BoundedOrder L]
    [Finite L] :
    Nat.card {x : L // InfIrred x} = Nat.card {y : L // SupIrred y} :=
  Nat.card_congr (infIrredEquivSupIrred L)

/-- In any finite bounded distributive lattice (`[Fintype L]`), the finset of meet-irreducible
elements has the same cardinality as the finset of join-irreducible elements. -/
theorem card_infIrred_eq_card_supIrred (L : Type*) [DistribLattice L] [BoundedOrder L]
    [Fintype L] [DecidablePred (InfIrred : L → Prop)] [DecidablePred (SupIrred : L → Prop)] :
    #{x : L | InfIrred x} = #{y : L | SupIrred y} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (infIrredEquivSupIrred L)

end

end Combinatorics

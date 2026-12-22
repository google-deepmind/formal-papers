module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Subword Complexity, First Occurrence Positions, and Second-Moment Cauchy–Schwarz Bounds

This module develops the combinatorics of contiguous subwords, occurrence counts, first
occurrence positions, and second-moment Cauchy–Schwarz bounds for finite words
$w : \mathrm{Fin}\ n \to \alpha$:

1. **Contiguous subwords, list factor bridges, occurrence counts, and subword complexity**:
   length-$k$ subwords `Tuple.subwordOfLe` and `Tuple.subwordAt`, exact correspondence with
   `List.ofFn` slices and `List.IsInfix` factors via `List.subwordSet` and
   `List.subwordComplexity`, occurrence sets `Tuple.subwordOccurrences`, occurrence counts
   `Tuple.subwordCount`, occurring subword sets `Tuple.subwordSet`, and subword complexity
   `Tuple.subwordComplexity`.
2. **Prefix compatibility and stepwise monotonicity**: restricting length-$(k + 1)$ subwords via
   `Fin.init` proves $\mathcal{C}_k(w) \le \mathcal{C}_{k+1}(w) + 1$ and
   $\mathcal{C}_{k'}(w) \ge \mathcal{C}_k(w) - (k' - k)$ for $k \le k'$.
3. **First occurrence positions and canonical witness sets**: minimum occurrence indices
   `Tuple.firstSubwordPosition` and canonical witness sets `Tuple.distinctSubwordPositions` of
   cardinality $\mathcal{C}_k(w)$ carrying pairwise distinct length-$k$ subwords, together with
   the partition identity $\sum_{\xi \in \mathcal{S}_k(w)} |w|_\xi = n + 1 - k$.
4. **Second moment and Cauchy–Schwarz**: the second moment
   `Tuple.subwordSecondMoment` ($\Sigma_k^n(w) = \sum_{\xi \in \alpha^k} |w|_\xi^2$), the
   Cauchy–Schwarz lower bound $(n + 1 - k)^2 \le \mathcal{C}_k(w) \cdot \Sigma_k^n(w)$, and the
   ordered collision-pair identity.

## Main declarations

* `Tuple.subwordOfLe`, `Tuple.subwordAt`: bounded-offset and window-indexed length-$k$ subwords
  of a finite word $w : \mathrm{Fin}\ n \to \alpha$.
* `Tuple.subwordOccurrences`, `Tuple.subwordCount`: occurrence index finset $\mathrm{Occ}(w, \xi)$
  and occurrence count $|w|_\xi$.
* `Tuple.subwordSet`, `Tuple.subwordComplexity`, `List.subwordSet`, `List.subwordComplexity`:
  distinct length-$t$ subword sets and subword complexities for tuple words and list words.
* `Tuple.ofFn_subwordOfLe`, `Tuple.ofFn_subwordAt`, `Tuple.ofFn_isInfix_iff_mem_subwordSet`,
  `Tuple.image_ofFn_subwordSet`, `Tuple.listSubwordComplexity_ofFn`: bridge theorems between tuple
  subwords and list slices/infixes.
* `Tuple.subwordAt_castSucc_eq_init`, `Tuple.subwordComplexity_le_succ`,
  `Tuple.subwordComplexity_le_add_sub`, `Tuple.subwordComplexity_sub_le`: stepwise monotonicity
  of subword complexity.
* `Tuple.firstSubwordPosition`, `Tuple.distinctSubwordPositions`: minimum occurrence index of each
  occurring factor and canonical distinct-subword position set $\mathcal{P}_k(w)$.
* `Tuple.subwordSecondMoment`,
  `Tuple.sq_sub_add_one_le_subwordComplexity_mul_subwordSecondMoment`,
  `Tuple.subwordSecondMoment_eq_sum_boole_subwordAt_eq`: second moment $\Sigma_k^n(w)$, its
  Cauchy–Schwarz lower bound, and its collision-pair representation.

## References

* Kuan Cheng, Elena Grigorescu, Xin Li, Madhu Sudan, Minshen Zhu, *On k-Mer-Based and Maximum
  Likelihood Estimation Algorithms for Trace Reconstruction*, arXiv:2308.14993 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section SubwordExtraction

namespace Tuple

variable {α : Type*}

/-- Given a finite word $w : \mathrm{Fin}\ n \to \alpha$ and natural numbers $i, k \in \mathbb{N}$
with $i + k \le n$, `Tuple.subwordOfLe w hi` is the bounded-offset length-$k$ contiguous subword
$w_{[i, i + k)}$ defined by $w_{[i, i + k)}(r) = w(i + r)$ for $r \in \mathrm{Fin}\ k$. -/
def subwordOfLe {n i k : ℕ} (w : Fin n → α) (hi : i + k ≤ n) : Fin k → α :=
  fun r ↦ w ⟨i + r.val, by omega⟩

/-- Definitional unfolding of `Tuple.subwordOfLe w hi`. -/
theorem subwordOfLe_def {n i k : ℕ} (w : Fin n → α) (hi : i + k ≤ n) :
    subwordOfLe w hi = fun r ↦ w ⟨i + r.val, by omega⟩ :=
  rfl

/-- Evaluation formula for `Tuple.subwordOfLe w hi` at coordinate $r \in \mathrm{Fin}\ k$. -/
@[simp, grind =]
theorem subwordOfLe_apply {n i k : ℕ} (w : Fin n → α) (hi : i + k ≤ n) (r : Fin k) :
    subwordOfLe w hi r = w ⟨i + r.val, by omega⟩ :=
  rfl

/-- Every length-$0$ bounded-offset subword `Tuple.subwordOfLe w hi` equals `Fin.elim0`. -/
@[simp]
theorem subwordOfLe_zero_right {n i : ℕ} (w : Fin n → α) (hi : i + 0 ≤ n) :
    subwordOfLe w hi = Fin.elim0 := by
  ext r
  exact r.elim0

/-- Taking the full length-$n$ subword starting at offset $0$ recovers $w$. -/
@[simp]
theorem subwordOfLe_zero_left {n : ℕ} (w : Fin n → α) (hn : 0 + n ≤ n) :
    subwordOfLe w hn = w := by
  ext r
  simp

/-- Given a finite word $w : \mathrm{Fin}\ n \to \alpha$, a subword length $k \in \mathbb{N}$, and
a starting window index $i \in \mathrm{Fin}(n + 1 - k)$, `Tuple.subwordAt w k i` is the length-$k$
contiguous subword $w_{[i, i + k)}$ defined by $w_{[i, i + k)}(r) = w(i + r)$. -/
def subwordAt {n : ℕ} (w : Fin n → α) (k : ℕ) (i : Fin (n + 1 - k)) : Fin k → α :=
  fun r ↦ w ⟨i.val + r.val, by omega⟩

/-- Definitional unfolding of `Tuple.subwordAt w k i`. -/
theorem subwordAt_def {n : ℕ} (w : Fin n → α) (k : ℕ) (i : Fin (n + 1 - k)) :
    subwordAt w k i = fun r ↦ w ⟨i.val + r.val, by omega⟩ :=
  rfl

/-- Evaluation formula for `Tuple.subwordAt w k i` at coordinate $r \in \mathrm{Fin}\ k$. -/
@[simp, grind =]
theorem subwordAt_apply {n : ℕ} (w : Fin n → α) (k : ℕ) (i : Fin (n + 1 - k)) (r : Fin k) :
    subwordAt w k i r = w ⟨i.val + r.val, by omega⟩ :=
  rfl

/-- Every window-indexed subword `Tuple.subwordAt w k i` coincides with `Tuple.subwordOfLe w` at
offset $i.\mathrm{val}$. -/
theorem subwordAt_eq_subwordOfLe {n : ℕ} (w : Fin n → α) (k : ℕ) (i : Fin (n + 1 - k))
    (hi : i.val + k ≤ n := by omega) :
    subwordAt w k i = subwordOfLe w hi :=
  rfl

/-- Every length-$0$ subword `Tuple.subwordAt w 0 i` equals the unique empty tuple `Fin.elim0`. -/
@[simp]
theorem subwordAt_zero {n : ℕ} (w : Fin n → α) (i : Fin (n + 1 - 0)) :
    subwordAt w 0 i = Fin.elim0 := by
  ext r
  exact r.elim0

/-- Converting `Tuple.subwordOfLe w hi` to a list via `List.ofFn` yields the contiguous list slice
`((List.ofFn w).drop i).take k`. -/
@[simp]
theorem ofFn_subwordOfLe {n i k : ℕ} (w : Fin n → α) (hi : i + k ≤ n) :
    List.ofFn (subwordOfLe w hi) = ((List.ofFn w).drop i).take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left (by omega : k ≤ n - i)]
  · intro r hr₁ hr₂
    simp

/-- Converting `Tuple.subwordAt w k i` to a list via `List.ofFn` yields the contiguous list slice
`((List.ofFn w).drop i.val).take k`. -/
@[simp]
theorem ofFn_subwordAt {n : ℕ} (w : Fin n → α) (k : ℕ) (i : Fin (n + 1 - k)) :
    List.ofFn (subwordAt w k i) = ((List.ofFn w).drop i.val).take k :=
  ofFn_subwordOfLe w (by have := i.isLt; omega)

/-- Composing a function $f : \alpha \to \beta$ with a finite word $w$ commutes with
`Tuple.subwordOfLe`. -/
@[simp]
theorem comp_subwordOfLe {β : Type*} {n i k : ℕ} (f : α → β) (w : Fin n → α) (hi : i + k ≤ n) :
    f ∘ subwordOfLe w hi = subwordOfLe (f ∘ w) hi :=
  rfl

/-- Composing a function $f : \alpha \to \beta$ with a finite word $w$ commutes with
`Tuple.subwordAt`. -/
@[simp]
theorem comp_subwordAt {β : Type*} {n : ℕ} (f : α → β) (w : Fin n → α) (k : ℕ)
    (i : Fin (n + 1 - k)) :
    f ∘ subwordAt w k i = subwordAt (f ∘ w) k i :=
  rfl

/-- For every window index $i \in \mathrm{Fin}(n + 1 - (k + 1))$, the length-$k$ subword of $w$ at
offset $i$ equals the initial prefix `Fin.init` of the length-$(k + 1)$ subword at $i$. -/
theorem subwordAt_castSucc_eq_init {n k : ℕ} (w : Fin n → α) (i : Fin (n + 1 - (k + 1))) :
    subwordAt w k ⟨i.val, by omega⟩ = Fin.init (subwordAt w (k + 1) i) := by
  ext r
  rfl

end Tuple

end SubwordExtraction

section ListSubwordFactors

namespace List

variable {α : Type*} [DecidableEq α]

/-- The finset $\mathcal{S}_t^{\mathrm{list}}(u)$ of distinct contiguous factors
`(u.drop i).take t` of length $t$ occurring in a finite list `u : List α`. -/
def subwordSet (t : ℕ) (u : List α) : Finset (List α) :=
  (Finset.range (u.length + 1 - t)).image fun i ↦ (u.drop i).take t

/-- Definitional unfolding of `List.subwordSet t u`. -/
theorem subwordSet_def (t : ℕ) (u : List α) :
    u.subwordSet t = (Finset.range (u.length + 1 - t)).image fun i ↦ (u.drop i).take t :=
  rfl

/-- A list `v : List α` belongs to `u.subwordSet t` if and only if `v = (u.drop i).take t` for
some starting offset $i < |u| + 1 - t$. -/
theorem mem_subwordSet_iff_exists_take_drop {t : ℕ} {u v : List α} :
    v ∈ u.subwordSet t ↔ ∃ i, i < u.length + 1 - t ∧ (u.drop i).take t = v := by
  simp [subwordSet]

/-- A list `v : List α` belongs to `u.subwordSet t` if and only if `v` is a contiguous infix of
`u` and `v.length = t`. -/
@[simp, grind =]
theorem mem_subwordSet (t : ℕ) (u v : List α) :
    v ∈ u.subwordSet t ↔ v <:+: u ∧ v.length = t := by
  rw [mem_subwordSet_iff_exists_take_drop]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(List.take_prefix t (u.drop i)).isInfix.trans (List.drop_suffix i u).isInfix, ?_⟩
    simp [Nat.min_eq_left (by omega : t ≤ u.length - i)]
  · rintro ⟨⟨s, r, hsr⟩, hlen⟩
    have hlen_u : s.length + (t + r.length) = u.length := by
      have h := congr_arg List.length hsr
      simpa [List.length_append, hlen] using h
    refine ⟨s.length, by omega, ?_⟩
    rw [← hsr, List.append_assoc, List.drop_left]
    exact List.take_left' hlen

/-- The list subword complexity $\mathcal{C}_t^{\mathrm{list}}(u)$ of a finite list `u : List α`
at length $t$, defined as the cardinality of `u.subwordSet t`. -/
def subwordComplexity (t : ℕ) (u : List α) : ℕ :=
  (u.subwordSet t).card

/-- Definitional unfolding of `List.subwordComplexity t u`. -/
theorem subwordComplexity_def (t : ℕ) (u : List α) :
    u.subwordComplexity t = (u.subwordSet t).card :=
  rfl

/-- The empty list contains no contiguous subwords of positive length $t + 1$. -/
@[simp]
theorem subwordSet_nil_succ (t : ℕ) : ([] : List α).subwordSet (t + 1) = ∅ := by
  simp [subwordSet]

/-- The list subword complexity of `[]` at any positive length $t + 1$ is $0$. -/
@[simp]
theorem subwordComplexity_nil_succ (t : ℕ) : ([] : List α).subwordComplexity (t + 1) = 0 := by
  simp [subwordComplexity]

end List

end ListSubwordFactors

section SubwordOccurrencesAndComplexity

namespace Tuple

variable {α : Type*} [DecidableEq α]

/-- For a finite word $w : \mathrm{Fin}\ n \to \alpha$ and a target word
$\xi : \mathrm{Fin}\ k \to \alpha$, `Tuple.subwordOccurrences w ξ` is the finset
$\mathrm{Occ}(w, \xi)$ of starting window indices $i \in \mathrm{Fin}(n + 1 - k)$ at which the
length-$k$ subword of $w$ equals $\xi$. -/
def subwordOccurrences {n k : ℕ} (w : Fin n → α) (ξ : Fin k → α) :
    Finset (Fin (n + 1 - k)) :=
  Finset.univ.filter fun i ↦ subwordAt w k i = ξ

/-- Definitional unfolding of `Tuple.subwordOccurrences w ξ`. -/
theorem subwordOccurrences_def {n k : ℕ} (w : Fin n → α) (ξ : Fin k → α) :
    subwordOccurrences w ξ = Finset.univ.filter fun i ↦ subwordAt w k i = ξ :=
  rfl

/-- A window index $i \in \mathrm{Fin}(n + 1 - k)$ belongs to `Tuple.subwordOccurrences w ξ` if and
only if `Tuple.subwordAt w k i = ξ`. -/
@[simp, grind =]
theorem mem_subwordOccurrences {n k : ℕ} (w : Fin n → α) (ξ : Fin k → α)
    (i : Fin (n + 1 - k)) :
    i ∈ subwordOccurrences w ξ ↔ subwordAt w k i = ξ := by
  simp [subwordOccurrences]

/-- The occurrence count $|w|_\xi$ of a target factor $\xi : \mathrm{Fin}\ k \to \alpha$ in a
finite word $w : \mathrm{Fin}\ n \to \alpha$, defined as the cardinality of
`Tuple.subwordOccurrences w ξ`. -/
def subwordCount {n k : ℕ} (w : Fin n → α) (ξ : Fin k → α) : ℕ :=
  (subwordOccurrences w ξ).card

/-- Definitional unfolding of `Tuple.subwordCount w ξ`. -/
theorem subwordCount_def {n k : ℕ} (w : Fin n → α) (ξ : Fin k → α) :
    subwordCount w ξ = (subwordOccurrences w ξ).card :=
  rfl

/-- For $k \le n$, the occurrence count $|w|_\xi$ equals the cardinality of the filtered integer
interval $[0, n - k] \cap \mathbb{N}$ of offsets $i$ where $w_{[i, i + k)} = \xi$. -/
theorem subwordCount_eq_card_Iic_filter {n k : ℕ} (w : Fin n → α) (ξ : Fin k → α)
    (hk : k ≤ n) :
    subwordCount w ξ =
      ((Finset.Iic (n - k)).attach.filter
        fun i ↦ subwordOfLe (i := i.val) w
          (by have := Finset.mem_Iic.mp i.property; omega) = ξ).card := by
  rw [subwordCount_def, subwordOccurrences_def]
  refine Finset.card_bij (fun i _ ↦ ⟨i.val, Finset.mem_Iic.mpr (by omega)⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    ext
    exact congr_arg Subtype.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hj
    have hj_le : j.val ≤ n - k := Finset.mem_Iic.mp j.property
    refine ⟨⟨j.val, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj

/-- The finset $\mathcal{S}_t(w)$ of distinct contiguous subwords of length $t$ occurring in a
finite word $w : \mathrm{Fin}\ n \to \alpha$. -/
def subwordSet {n : ℕ} (t : ℕ) (w : Fin n → α) : Finset (Fin t → α) :=
  Finset.univ.image (subwordAt w t)

/-- Definitional unfolding of `Tuple.subwordSet t w`. -/
theorem subwordSet_def {n : ℕ} (t : ℕ) (w : Fin n → α) :
    subwordSet t w = Finset.univ.image (subwordAt w t) :=
  rfl

/-- A tuple $\xi : \mathrm{Fin}\ t \to \alpha$ belongs to `Tuple.subwordSet t w` if and only if
$\xi$ occurs as `Tuple.subwordAt w t i` for some window index $i \in \mathrm{Fin}(n + 1 - t)$. -/
@[simp, grind =]
theorem mem_subwordSet {n : ℕ} (t : ℕ) (w : Fin n → α) (ξ : Fin t → α) :
    ξ ∈ subwordSet t w ↔ ∃ i : Fin (n + 1 - t), subwordAt w t i = ξ := by
  simp [subwordSet]

/-- A tuple $\xi : \mathrm{Fin}\ t \to \alpha$ belongs to `Tuple.subwordSet t w` if and only if
its associated list `List.ofFn ξ` is a contiguous infix of `List.ofFn w`. -/
theorem ofFn_isInfix_iff_mem_subwordSet {n t : ℕ} (w : Fin n → α) (ξ : Fin t → α) :
    List.ofFn ξ <:+: List.ofFn w ↔ ξ ∈ subwordSet t w := by
  rw [mem_subwordSet]
  constructor
  · rintro ⟨s, u, hsu⟩
    have hlen : s.length + (t + u.length) = n := by
      have h := congr_arg List.length hsu
      simpa [List.length_append] using h
    refine ⟨⟨s.length, by omega⟩, List.ofFn_injective ?_⟩
    rw [ofFn_subwordAt, ← hsu, List.append_assoc, List.drop_left]
    exact List.take_left' List.length_ofFn
  · rintro ⟨i, rfl⟩
    rw [ofFn_subwordAt]
    exact (List.take_prefix t ((List.ofFn w).drop i.val)).isInfix.trans
      (List.drop_suffix i.val (List.ofFn w)).isInfix

/-- A factor $\xi : \mathrm{Fin}\ t \to \alpha$ belongs to `Tuple.subwordSet t w` if and only if
its occurrence count `Tuple.subwordCount w ξ` is at least $1$. -/
theorem mem_subwordSet_iff_one_le_subwordCount {n : ℕ} (t : ℕ) (w : Fin n → α) (ξ : Fin t → α) :
    ξ ∈ subwordSet t w ↔ 1 ≤ subwordCount w ξ := by
  rw [mem_subwordSet, subwordCount, Nat.succ_le_iff, Finset.card_pos, Finset.Nonempty]
  simp [subwordOccurrences]

/-- Every factor $\xi \notin \mathcal{S}_t(w)$ has occurrence count $|w|_\xi = 0$. -/
theorem subwordCount_eq_zero_of_notMem_subwordSet {n t : ℕ} {w : Fin n → α} {ξ : Fin t → α}
    (hξ : ξ ∉ subwordSet t w) :
    subwordCount w ξ = 0 := by
  rw [mem_subwordSet_iff_one_le_subwordCount] at hξ
  omega

/-- The subword complexity $\mathcal{C}_t(w)$ of a finite word $w : \mathrm{Fin}\ n \to \alpha$ at
length $t$, defined as the cardinality of `Tuple.subwordSet t w`. -/
def subwordComplexity {n : ℕ} (t : ℕ) (w : Fin n → α) : ℕ :=
  (subwordSet t w).card

/-- Definitional unfolding of `Tuple.subwordComplexity t w`. -/
theorem subwordComplexity_def {n : ℕ} (t : ℕ) (w : Fin n → α) :
    subwordComplexity t w = (subwordSet t w).card :=
  rfl

/-- Mapping `Tuple.subwordSet t w` under `List.ofFn` yields `(List.ofFn w).subwordSet t`. -/
theorem image_ofFn_subwordSet {n : ℕ} (t : ℕ) (w : Fin n → α) :
    (subwordSet t w).image List.ofFn = (List.ofFn w).subwordSet t := by
  ext v
  simp only [Finset.mem_image, mem_subwordSet, List.mem_subwordSet_iff_exists_take_drop,
    List.length_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.val, i.isLt, (ofFn_subwordAt w t i).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨subwordAt w t ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, ofFn_subwordAt w t ⟨i, hi⟩⟩

/-- For any finite list `u : List α`, `u.subwordSet t` equals the image under `List.ofFn` of
`Tuple.subwordSet t u.get`. -/
theorem listSubwordSet_eq_image_ofFn_subwordSet (t : ℕ) (u : List α) :
    u.subwordSet t = (subwordSet t u.get).image List.ofFn := by
  simpa using (image_ofFn_subwordSet t u.get).symm

/-- Converting a tuple word `w : Fin n → α` to `List.ofFn w` preserves subword complexity at every
length $t \in \mathbb{N}$. -/
@[simp, grind =]
theorem listSubwordComplexity_ofFn {n : ℕ} (t : ℕ) (w : Fin n → α) :
    (List.ofFn w).subwordComplexity t = subwordComplexity t w := by
  rw [List.subwordComplexity_def, ← image_ofFn_subwordSet,
    Finset.card_image_of_injective _ List.ofFn_injective, subwordComplexity_def]

/-- For any finite list `u : List α`, `u.subwordComplexity t` agrees with the tuple subword
complexity `Tuple.subwordComplexity t u.get`. -/
theorem listSubwordComplexity_eq_subwordComplexity_get (t : ℕ) (u : List α) :
    u.subwordComplexity t = subwordComplexity t u.get := by
  simpa using listSubwordComplexity_ofFn t u.get

/-- For any finite word $w : \mathrm{Fin}\ n \to \alpha$ and length $t \in \mathbb{N}$, the subword
complexity $\mathcal{C}_t(w)$ is at most the number of starting windows $n + 1 - t$. -/
theorem subwordComplexity_le_sub {n : ℕ} (t : ℕ) (w : Fin n → α) :
    subwordComplexity t w ≤ n + 1 - t := by
  calc
    subwordComplexity t w =
        ((Finset.univ : Finset (Fin (n + 1 - t))).image (subwordAt w t)).card :=
      rfl
    _ ≤ (Finset.univ : Finset (Fin (n + 1 - t))).card := Finset.card_image_le
    _ = n + 1 - t := by simp

/-- Whenever $n < t$, a word of length $n$ contains no length-$t$ subwords, so
$\mathcal{C}_t(w) = 0$. -/
theorem subwordComplexity_eq_zero_of_lt {n t : ℕ} (w : Fin n → α) (h : n < t) :
    subwordComplexity t w = 0 := by
  have hle := subwordComplexity_le_sub t w
  omega

/-- Every finite word $w : \mathrm{Fin}\ n \to \alpha$ has length-$0$ subword complexity $1$. -/
@[simp]
theorem subwordComplexity_zero {n : ℕ} (w : Fin n → α) :
    subwordComplexity 0 w = 1 := by
  have hle : subwordSet 0 w ⊆ {Fin.elim0} := by
    intro ξ hξ
    rw [mem_subwordSet] at hξ
    rcases hξ with ⟨i, rfl⟩
    simp
  have hge : ({Fin.elim0} : Finset (Fin 0 → α)) ⊆ subwordSet 0 w := by
    intro ξ hξ
    rw [Finset.mem_singleton.mp hξ, mem_subwordSet]
    exact ⟨⟨0, by omega⟩, subwordAt_zero w ⟨0, by omega⟩⟩
  rw [subwordComplexity_def, Finset.Subset.antisymm hle hge, Finset.card_singleton]

/-- Whenever $t \le n$, any finite word $w : \mathrm{Fin}\ n \to \alpha$ contains at least one
length-$t$ subword, so $1 \le \mathcal{C}_t(w)$. -/
theorem one_le_subwordComplexity {n t : ℕ} (w : Fin n → α) (ht : t ≤ n) :
    1 ≤ subwordComplexity t w := by
  rw [subwordComplexity_def, Nat.succ_le_iff, Finset.card_pos]
  exact ⟨subwordAt w t ⟨0, by omega⟩, (mem_subwordSet t w _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩

/-- For $t \le n$ and any symbol $a \in \alpha$, the constant word `fun _ : Fin n ↦ a` has subword
complexity $\mathcal{C}_t = 1$. -/
@[simp]
theorem subwordComplexity_const {n t : ℕ} (a : α) (ht : t ≤ n) :
    subwordComplexity t (fun _ : Fin n ↦ a) = 1 := by
  apply le_antisymm
  · have hsub : subwordSet t (fun _ : Fin n ↦ a) ⊆ {fun _ : Fin t ↦ a} := by
      intro ξ hξ
      rw [mem_subwordSet] at hξ
      rcases hξ with ⟨_, rfl⟩
      exact Finset.mem_singleton.mpr rfl
    exact (Finset.card_le_card hsub).trans (by simp)
  · exact one_le_subwordComplexity (fun _ : Fin n ↦ a) ht

/-- Applying an injective alphabet map $f : \alpha \to \beta$ preserves subword complexity at
every length $t \in \mathbb{N}$. -/
theorem subwordComplexity_comp_of_injective {β : Type*} [DecidableEq β] {n : ℕ} {f : α → β}
    (hf : Function.Injective f) (t : ℕ) (w : Fin n → α) :
    subwordComplexity t (f ∘ w) = subwordComplexity t w := by
  have himg : subwordSet t (f ∘ w) = (subwordSet t w).image (fun ξ ↦ f ∘ ξ) := by
    ext η
    simp only [mem_subwordSet, Finset.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨subwordAt w t i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  have hinj : Function.Injective (fun ξ : Fin t → α ↦ f ∘ ξ) := fun ξ₁ ξ₂ h ↦ by
    ext r
    exact hf (congr_fun h r)
  rw [subwordComplexity_def, himg, Finset.card_image_of_injective _ hinj, subwordComplexity_def]

/-- Over any `[Nontrivial α]` alphabet and word length $n \ge 2$, there exists a word
$w : \mathrm{Fin}\ n \to \alpha$ with length-$1$ subword complexity $\mathcal{C}_1(w) > 1$. -/
theorem exists_subwordComplexity_gt_one [Nontrivial α] {n : ℕ} (hn : 2 ≤ n) :
    ∃ w : Fin n → α, 1 < subwordComplexity 1 w := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let w : Fin n → α := fun i ↦ if i.val = 0 then a else b
  refine ⟨w, ?_⟩
  have hmem0 : (fun _ : Fin 1 ↦ a) ∈ subwordSet 1 w := by
    rw [mem_subwordSet]
    refine ⟨⟨0, by omega⟩, ?_⟩
    ext r
    simp [w]
  have hmem1 : (fun _ : Fin 1 ↦ b) ∈ subwordSet 1 w := by
    rw [mem_subwordSet]
    refine ⟨⟨1, by omega⟩, ?_⟩
    ext r
    simp [w]
  have hne : (fun _ : Fin 1 ↦ a) ≠ (fun _ : Fin 1 ↦ b) := by
    intro h
    exact hab (congr_fun h 0)
  exact Finset.one_lt_card.mpr ⟨_, hmem0, _, hmem1, hne⟩

/-- Concrete minimal-complexity witness on `Fin 3 → Bool` achieving $\mathcal{C}_2(w) = 1$. -/
theorem exists_subwordComplexity_eq_one_bool :
    ∃ w : Fin 3 → Bool, subwordComplexity 2 w = 1 :=
  ⟨fun _ ↦ false, subwordComplexity_const false (by decide)⟩

/-- Concrete maximal-window-complexity witness on `Fin 3 → Bool` achieving $\mathcal{C}_2(w) = 2$.
-/
theorem exists_subwordComplexity_eq_two_bool :
    ∃ w : Fin 3 → Bool, subwordComplexity 2 w = 2 :=
  ⟨fun i ↦ decide (i.val = 0), by decide⟩

/-- Increasing the subword length from $k$ to $k + 1$ decreases the subword complexity of a finite
word $w : \mathrm{Fin}\ n \to \alpha$ by at most $1$:
$\mathcal{C}_k(w) \le \mathcal{C}_{k+1}(w) + 1$. -/
theorem subwordComplexity_le_succ {n : ℕ} (k : ℕ) (w : Fin n → α) :
    subwordComplexity k w ≤ subwordComplexity (k + 1) w + 1 := by
  by_cases hk : k ≤ n
  · have hsub : subwordSet k w ⊆
        insert (subwordAt w k ⟨n - k, by omega⟩) ((subwordSet (k + 1) w).image Fin.init) := by
      intro ξ hξ
      rw [mem_subwordSet] at hξ
      rcases hξ with ⟨i, rfl⟩
      by_cases hi : i.val < n - k
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        refine ⟨subwordAt w (k + 1) ⟨i.val, by omega⟩, ?_, ?_⟩
        · exact (mem_subwordSet (k + 1) w _).mpr ⟨⟨i.val, by omega⟩, rfl⟩
        · exact (subwordAt_castSucc_eq_init w ⟨i.val, by omega⟩).symm
      · have hi_lt : i.val < n + 1 - k := i.isLt
        have hi_eq : i = ⟨n - k, by omega⟩ := by
          ext
          simpa using by omega
        rw [hi_eq]
        exact Finset.mem_insert_self _ _
    calc
      subwordComplexity k w = (subwordSet k w).card := rfl
      _ ≤ (insert (subwordAt w k ⟨n - k, by omega⟩)
            ((subwordSet (k + 1) w).image Fin.init)).card := Finset.card_le_card hsub
      _ ≤ ((subwordSet (k + 1) w).image Fin.init).card + 1 := Finset.card_insert_le _ _
      _ ≤ (subwordSet (k + 1) w).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = subwordComplexity (k + 1) w + 1 := rfl
  · rw [subwordComplexity_eq_zero_of_lt w (by omega)]
    omega

/-- For any finite word $w : \mathrm{Fin}\ n \to \alpha$ and subword lengths $k \le k'$,
$\mathcal{C}_k(w) \le \mathcal{C}_{k'}(w) + (k' - k)$. -/
theorem subwordComplexity_le_add_sub {n k k' : ℕ} (w : Fin n → α) (hk : k ≤ k') :
    subwordComplexity k w ≤ subwordComplexity k' w + (k' - k) := by
  induction k', hk using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have hstep := subwordComplexity_le_succ m w
    omega

/-- For any finite word $w : \mathrm{Fin}\ n \to \alpha$ and subword lengths $k \le k'$,
$\mathcal{C}_k(w) - (k' - k) \le \mathcal{C}_{k'}(w)$ in $\mathbb{N}$. -/
theorem subwordComplexity_sub_le {n k k' : ℕ} (w : Fin n → α) (hk : k ≤ k') :
    subwordComplexity k w - (k' - k) ≤ subwordComplexity k' w := by
  have h := subwordComplexity_le_add_sub w hk
  omega

/-- Integer formulation of subword complexity monotonicity: for any finite word
$w : \mathrm{Fin}\ n \to \alpha$ and $k \le k'$,
$\mathcal{C}_k(w) - (k' - k) \le \mathcal{C}_{k'}(w)$ in $\mathbb{Z}$. -/
theorem subwordComplexity_sub_le_int {n k k' : ℕ} (w : Fin n → α) (hk : k ≤ k') :
    (subwordComplexity k w : ℤ) - ((k' : ℤ) - (k : ℤ)) ≤ (subwordComplexity k' w : ℤ) := by
  have h := subwordComplexity_le_add_sub w hk
  omega

end Tuple

end SubwordOccurrencesAndComplexity

section DistinctSubwordPositions

namespace Tuple

variable {α : Type*} [DecidableEq α]

/-- Given a finite word $w : \mathrm{Fin}\ n \to \alpha$ and an occurring subword
$\xi \in \mathcal{S}_k(w)$, `Tuple.firstSubwordPosition w ξ` is the minimum starting window index
$p_w(\xi) = \min \mathrm{Occ}(w, \xi) \in \mathrm{Fin}(n + 1 - k)$ at which $\xi$ occurs in $w$.
-/
def firstSubwordPosition {n k : ℕ} (w : Fin n → α) (ξ : subwordSet k w) : Fin (n + 1 - k) :=
  (subwordOccurrences w ξ.val).min' (by
    rw [← Finset.card_pos]
    exact (mem_subwordSet_iff_one_le_subwordCount k w ξ.val).mp ξ.property)

/-- Definitional unfolding of `Tuple.firstSubwordPosition w ξ`. -/
theorem firstSubwordPosition_def {n k : ℕ} (w : Fin n → α) (ξ : subwordSet k w) :
    firstSubwordPosition w ξ =
      (subwordOccurrences w ξ.val).min' (by
        rw [← Finset.card_pos]
        exact (mem_subwordSet_iff_one_le_subwordCount k w ξ.val).mp ξ.property) :=
  rfl

/-- The first occurrence position $p_w(\xi)$ belongs to $\mathrm{Occ}(w, \xi)$. -/
theorem firstSubwordPosition_mem_subwordOccurrences {n k : ℕ} (w : Fin n → α)
    (ξ : subwordSet k w) :
    firstSubwordPosition w ξ ∈ subwordOccurrences w ξ.val :=
  Finset.min'_mem (subwordOccurrences w ξ.val) _

/-- Minimality of `Tuple.firstSubwordPosition w ξ`: if `Tuple.subwordAt w k i = ξ.1`, then
`firstSubwordPosition w ξ ≤ i`. -/
theorem firstSubwordPosition_le {n k : ℕ} (w : Fin n → α) (ξ : subwordSet k w)
    {i : Fin (n + 1 - k)} (hi : subwordAt w k i = ξ.val) :
    firstSubwordPosition w ξ ≤ i :=
  Finset.min'_le (subwordOccurrences w ξ.val) i ((mem_subwordOccurrences w ξ.val i).mpr hi)

/-- Evaluating `Tuple.subwordAt w k` at `Tuple.firstSubwordPosition w ξ` recovers $\xi$. -/
@[simp, grind =]
theorem subwordAt_firstSubwordPosition {n k : ℕ} (w : Fin n → α) (ξ : subwordSet k w) :
    subwordAt w k (firstSubwordPosition w ξ) = ξ.val :=
  (mem_subwordOccurrences w ξ.val _).mp (firstSubwordPosition_mem_subwordOccurrences w ξ)

/-- The first-occurrence map $p_w : \mathcal{S}_k(w) \to \mathrm{Fin}(n + 1 - k)$ is injective. -/
theorem firstSubwordPosition_injective {n k : ℕ} (w : Fin n → α) :
    Function.Injective (firstSubwordPosition (k := k) w) := by
  intro ξ₁ ξ₂ h
  ext1
  rw [← subwordAt_firstSubwordPosition w ξ₁, ← subwordAt_firstSubwordPosition w ξ₂, h]

/-- The finset $\mathcal{P}_k(w) \subseteq \mathrm{Fin}(n + 1 - k)$ of canonical first-occurrence
positions of all distinct length-$k$ subwords of $w : \mathrm{Fin}\ n \to \alpha$. -/
def distinctSubwordPositions {n : ℕ} (k : ℕ) (w : Fin n → α) : Finset (Fin (n + 1 - k)) :=
  (subwordSet k w).attach.image (firstSubwordPosition w)

/-- Definitional unfolding of `Tuple.distinctSubwordPositions k w`. -/
theorem distinctSubwordPositions_def {n : ℕ} (k : ℕ) (w : Fin n → α) :
    distinctSubwordPositions k w = (subwordSet k w).attach.image (firstSubwordPosition w) :=
  rfl

/-- A window index $i \in \mathrm{Fin}(n + 1 - k)$ belongs to `Tuple.distinctSubwordPositions k w`
if and only if $i$ is the first occurrence position of some occurring factor $\xi \in
\mathcal{S}_k(w)$. -/
@[simp, grind =]
theorem mem_distinctSubwordPositions {n : ℕ} (k : ℕ) (w : Fin n → α) (i : Fin (n + 1 - k)) :
    i ∈ distinctSubwordPositions k w ↔
      ∃ ξ : subwordSet k w, firstSubwordPosition w ξ = i := by
  simp [distinctSubwordPositions]

/-- The cardinality of `Tuple.distinctSubwordPositions k w` equals the subword complexity
`Tuple.subwordComplexity k w`. -/
@[simp, grind =]
theorem card_distinctSubwordPositions {n : ℕ} (k : ℕ) (w : Fin n → α) :
    (distinctSubwordPositions k w).card = subwordComplexity k w := by
  rw [distinctSubwordPositions_def,
    Finset.card_image_of_injective _ (firstSubwordPosition_injective w),
    Finset.card_attach, subwordComplexity_def]

/-- The image of `Tuple.distinctSubwordPositions k w` under `Tuple.subwordAt w k` equals
`Tuple.subwordSet k w`. -/
@[simp]
theorem image_subwordAt_distinctSubwordPositions {n : ℕ} (k : ℕ) (w : Fin n → α) :
    (distinctSubwordPositions k w).image (subwordAt w k) = subwordSet k w := by
  ext ξ
  simp only [distinctSubwordPositions_def, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨_, ⟨ξ', hξ', rfl⟩, rfl⟩
    simpa using hξ'
  · intro hξ
    exact ⟨firstSubwordPosition w ⟨ξ, hξ⟩, ⟨ξ, hξ, rfl⟩, subwordAt_firstSubwordPosition w ⟨ξ, hξ⟩⟩

/-- The subword extraction map `Tuple.subwordAt w k` is injective on
`Tuple.distinctSubwordPositions k w`. -/
theorem injOn_distinctSubwordPositions {n : ℕ} (k : ℕ) (w : Fin n → α) :
    Set.InjOn (subwordAt w k) (distinctSubwordPositions k w) := by
  intro i₁ hi₁ i₂ hi₂ h
  simp only [distinctSubwordPositions_def, Finset.mem_coe, Finset.mem_image, Finset.mem_attach,
    true_and] at hi₁ hi₂
  rcases hi₁ with ⟨ξ₁, rfl⟩
  rcases hi₂ with ⟨ξ₂, rfl⟩
  congr 1
  ext1
  simpa using h

/-- For any $m \le \mathcal{C}_k(w)$, there exists a subset
$S \subseteq \mathrm{Fin}(n + 1 - k)$ of cardinality $m$ on which `Tuple.subwordAt w k` is
injective. -/
theorem exists_finset_card_eq_injOn_subwordAt {n k m : ℕ} (w : Fin n → α)
    (hm : m ≤ subwordComplexity k w) :
    ∃ S : Finset (Fin (n + 1 - k)), S.card = m ∧ Set.InjOn (subwordAt w k) S := by
  rw [← card_distinctSubwordPositions k w] at hm
  rcases Finset.exists_subset_card_eq hm with ⟨S, hS_sub, hS_card⟩
  exact ⟨S, hS_card, (injOn_distinctSubwordPositions k w).mono hS_sub⟩

/-- Partition identity: summing `Tuple.subwordCount w ξ` over all occurring factors
$\xi \in \mathcal{S}_k(w)$ yields the total number of starting windows $n + 1 - k$. -/
theorem sum_subwordCount_subwordSet {n : ℕ} (k : ℕ) (w : Fin n → α) :
    ∑ ξ ∈ subwordSet k w, subwordCount w ξ = n + 1 - k := by
  have h := Finset.card_eq_sum_card_image (subwordAt w k)
    (Finset.univ : Finset (Fin (n + 1 - k)))
  simpa [subwordSet_def, subwordCount_def, subwordOccurrences_def] using h.symm

end Tuple

end DistinctSubwordPositions

section SubwordSecondMoment

namespace Tuple

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Over a finite alphabet $\alpha$, `Tuple.subwordSet t w` equals the finset of all words
$\xi \in \alpha^t$ with occurrence count $1 \le |w|_\xi$. -/
theorem subwordSet_eq_filter_one_le_subwordCount {n : ℕ} (t : ℕ) (w : Fin n → α) :
    subwordSet t w = Finset.univ.filter fun ξ : Fin t → α ↦ 1 ≤ subwordCount w ξ := by
  ext ξ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_subwordSet_iff_one_le_subwordCount]

/-- Over a finite alphabet $\alpha$, the subword complexity $\mathcal{C}_t(w)$ equals
$\#\{\xi \in \alpha^t \mid 1 \le |w|_\xi\}$. -/
theorem subwordComplexity_eq_card_filter_one_le_subwordCount {n : ℕ} (t : ℕ) (w : Fin n → α) :
    subwordComplexity t w =
      (Finset.univ.filter fun ξ : Fin t → α ↦ 1 ≤ subwordCount w ξ).card := by
  rw [subwordComplexity_def, subwordSet_eq_filter_one_le_subwordCount]

/-- Summing `Tuple.subwordCount w ξ` over all words $\xi \in \alpha^k$ yields $n + 1 - k$. -/
@[simp]
theorem sum_subwordCount {n : ℕ} (k : ℕ) (w : Fin n → α) :
    ∑ ξ : Fin k → α, subwordCount w ξ = n + 1 - k := by
  rw [← sum_subwordCount_subwordSet k w]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun ξ _ hξ ↦ ?_
  exact subwordCount_eq_zero_of_notMem_subwordSet hξ

/-- The second moment $\Sigma_k^n(w) = \sum_{\xi \in \alpha^k} |w|_\xi^2$ of length-$k$ subword
occurrence counts in a finite word $w : \mathrm{Fin}\ n \to \alpha$ over a finite alphabet
$\alpha$. -/
def subwordSecondMoment {n : ℕ} (k : ℕ) (w : Fin n → α) : ℕ :=
  ∑ ξ : Fin k → α, (subwordCount w ξ) ^ 2

/-- Definitional unfolding of `Tuple.subwordSecondMoment k w`. -/
theorem subwordSecondMoment_def {n : ℕ} (k : ℕ) (w : Fin n → α) :
    subwordSecondMoment k w = ∑ ξ : Fin k → α, (subwordCount w ξ) ^ 2 :=
  rfl

/-- Restricting the sum of squared occurrence counts to the support `Tuple.subwordSet k w` recovers
`Tuple.subwordSecondMoment k w`. -/
theorem subwordSecondMoment_eq_sum_subwordSet {n : ℕ} (k : ℕ) (w : Fin n → α) :
    subwordSecondMoment k w = ∑ ξ ∈ subwordSet k w, (subwordCount w ξ) ^ 2 := by
  rw [subwordSecondMoment_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun ξ _ hξ ↦ ?_
  rw [subwordCount_eq_zero_of_notMem_subwordSet hξ, sq, mul_zero]

/-- Whenever $n < k$, a word of length $n$ has zero length-$k$ windows, so
$\Sigma_k^n(w) = 0$. -/
theorem subwordSecondMoment_eq_zero_of_lt {n k : ℕ} (w : Fin n → α) (h : n < k) :
    subwordSecondMoment k w = 0 := by
  rw [subwordSecondMoment_eq_sum_subwordSet]
  have hempty : subwordSet k w = ∅ :=
    Finset.card_eq_zero.mp (subwordComplexity_eq_zero_of_lt w h)
  simp [hempty]

/-- Cauchy–Schwarz lower bound for the second moment of subword occurrence counts:
for any finite word $w : \mathrm{Fin}\ n \to \alpha$ and $k \in \mathbb{N}$,
$(n + 1 - k)^2 \le \mathcal{C}_k(w) \cdot \Sigma_k^n(w)$. -/
theorem sq_sub_add_one_le_subwordComplexity_mul_subwordSecondMoment {n : ℕ} (k : ℕ)
    (w : Fin n → α) :
    (n + 1 - k) ^ 2 ≤ subwordComplexity k w * subwordSecondMoment k w := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (subwordSet k w)
    (fun _ ↦ (1 : ℕ)) (fun ξ ↦ subwordCount w ξ)
  simpa [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
    sum_subwordCount_subwordSet, subwordComplexity_def, subwordSecondMoment_eq_sum_subwordSet]
    using hcs

/-- Collision-pair representation of the subword second moment: $\Sigma_k^n(w)$ equals the number
of ordered pairs of window indices $(i, j) \in \mathrm{Fin}(n + 1 - k)^2$ whose length-$k$
subwords in $w$ coincide. -/
theorem subwordSecondMoment_eq_sum_boole_subwordAt_eq {n : ℕ} (k : ℕ) (w : Fin n → α) :
    subwordSecondMoment k w =
      ∑ i : Fin (n + 1 - k), ∑ j : Fin (n + 1 - k),
        if subwordAt w k i = subwordAt w k j then 1 else 0 := by
  have hcount : ∀ ξ : Fin k → α,
      subwordCount w ξ = ∑ i : Fin (n + 1 - k), if subwordAt w k i = ξ then 1 else 0 := by
    intro ξ
    rw [subwordCount_def, subwordOccurrences_def, Finset.card_filter]
  simp only [subwordSecondMoment_def, hcount, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [eq_comm]

end Tuple

end SubwordSecondMoment

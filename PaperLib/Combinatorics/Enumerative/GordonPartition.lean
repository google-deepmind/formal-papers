module

public import PaperLib.NumberTheory.QSeries.AndrewsBivariate

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Gordon's Partition Theorem

This module proves Basil Gordon's 1961 partition theorem via George Andrews's 1966 bivariate
recurrence method, connecting the two Gordon partition families $A_{r, i}(n)$ and $B_{r, i}(n)$
to the formal Gordon product `PowerSeries.gordonProduct`, Andrews's bivariate series
`PowerSeries.andrewsJ`, and the formal Andrews--Gordon multisum `PowerSeries.andrewsGordonSum`:

1. **Modulus-restricted Gordon partitions ($A_{r, i}(n)$)**:
   `Nat.Partition.IsGordonA`, `Nat.Partition.gordonAPartitions`, `Nat.Partition.gordonACount`,
   `Nat.Partition.gordonASeries`, and the generating-series identity
   `Nat.Partition.gordonASeries_eq_gordonProduct_mul_partitionSeries` (over any commutative ring
   `R` and all `r, i : ℕ`).
2. **Difference-restricted Gordon partitions ($B_{r, i}(n)$)**:
   `Nat.Partition.IsGordonB`, the equivalence `Nat.Partition.isGordonB_iff_sort_diff_ge_two`
   with Gordon's sorted-part difference-$2$-at-distance-$(r - 1)$ condition,
   `Nat.Partition.gordonBPartitions`, `Nat.Partition.gordonBCount`, and the length-refined
   count `Nat.Partition.gordonBCountByLen`.
3. **Bivariate generating series, combinatorial recurrence, and uniqueness**:
   `Nat.Partition.gordonBSeriesBiv`, its initial values (`gordonBSeriesBiv_zero`,
   `constantCoeff_gordonBSeriesBiv`, `map_eval_zero_gordonBSeriesBiv`), the combinatorial shift
   recurrence `Nat.Partition.gordonBSeriesBiv_sub_pred` proved via an explicit bijection removing
   parts of size $1$ and decrementing all remaining parts by $1$, the uniqueness theorem
   `Nat.Partition.eq_of_andrews_recurrence` for Andrews's coupled system, and the exact
   identification `Nat.Partition.gordonBSeriesBiv_eq_andrewsJ`.
4. **Gordon's partition theorem and generating-series corollaries**:
   `Nat.Partition.gordonBSeries_eq_gordonProduct_mul_partitionSeries`,
   `Nat.Partition.gordonBSeries_mul_pentagonalSeries`, `Nat.Partition.gordon_partition_theorem`
   ($A_{r, i}(n) = B_{r, i}(n)$ for all $1 \le i \le r$ and $n \in \mathbb{N}$), and
   `Nat.Partition.gordonBSeries_eq_andrewsGordonSum` (for $2 \le r$ and $1 \le i \le r$).
5. **Non-vacuity witnesses**:
   positive and negative witnesses for `IsGordonA` and `IsGordonB`, and concrete evaluations of
   Gordon's theorem at $(r, i, n) = (2, 2, 5)$ and $(3, 3, 7)$.

## Main declarations

* `Nat.Partition.IsGordonA`, `Nat.Partition.isGordonA_iff`, `Nat.Partition.gordonAPartitions`,
  `Nat.Partition.gordonACount`, `Nat.Partition.gordonASeries`,
  `Nat.Partition.gordonASeries_mul_pentagonalSeries`,
  `Nat.Partition.gordonASeries_eq_gordonProduct_mul_partitionSeries`.
* `Nat.Partition.IsGordonB`, `Nat.Partition.isGordonB_iff`,
  `Nat.Partition.isGordonB_iff_sort_diff_ge_two`, `Nat.Partition.gordonBPartitions`,
  `Nat.Partition.gordonBCount`, `Nat.Partition.gordonBCountByLen`.
* `Nat.Partition.gordonBSeriesBiv`, `Nat.Partition.coeff_coeff_gordonBSeriesBiv`,
  `Nat.Partition.gordonBSeriesBiv_zero`, `Nat.Partition.constantCoeff_gordonBSeriesBiv`,
  `Nat.Partition.map_eval_zero_gordonBSeriesBiv`,
  `Nat.Partition.map_eval_one_gordonBSeriesBiv`,
  `Nat.Partition.gordonBSeriesBiv_sub_pred`, `Nat.Partition.eq_of_andrews_recurrence`,
  `Nat.Partition.gordonBSeriesBiv_eq_andrewsJ`.
* `Nat.Partition.gordonBSeries`, `Nat.Partition.gordonBSeries_eq_gordonProduct_mul_partitionSeries`,
  `Nat.Partition.gordonBSeries_mul_pentagonalSeries`, `Nat.Partition.gordon_partition_theorem`,
  `Nat.Partition.gordonBSeries_eq_andrewsGordonSum`.
* `Nat.Partition.isGordonA_witness`, `Nat.Partition.isGordonB_witness`,
  `Nat.Partition.gordon_two_two_five_witness`, `Nat.Partition.gordon_three_three_seven_witness`.

## References

* Pooneh Afsharijoo, Hussein Mourtada, *Neighborly partitions, hypergraphs and Gordon's
  identities*, arXiv:2309.13334 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ### Part 1: Modulus-Restricted Gordon Partitions ($A_{r, i}(n)$) -/

section GordonA

/-- Gordon's first partition condition: every part of `p` avoids the congruence classes
$0, \pm i \pmod{2 r + 1}$ selected by `PowerSeries.GordonModCond r i`. -/
def IsGordonA (r i : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ m ∈ p.parts, ¬ PowerSeries.GordonModCond r i m

/-- Decidability of `Nat.Partition.IsGordonA`. -/
instance instDecidableIsGordonA (r i : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsGordonA r i p) := by
  unfold IsGordonA; infer_instance

/-- Definitional characterization of `Nat.Partition.IsGordonA`. -/
@[grind =] theorem isGordonA_iff (r i : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGordonA r i p ↔ ∀ m ∈ p.parts, ¬ PowerSeries.GordonModCond r i m := Iff.rfl

/-- Finset of partitions of `n` satisfying `Nat.Partition.IsGordonA r i`. -/
def gordonAPartitions (r i n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsGordonA r i)

/-- Definitional formula for `Nat.Partition.gordonAPartitions`. -/
theorem gordonAPartitions_def (r i n : ℕ) :
    gordonAPartitions r i n = Finset.univ.filter (IsGordonA r i) := rfl

/-- Membership characterization for `Nat.Partition.gordonAPartitions`. -/
@[simp, grind =] theorem mem_gordonAPartitions {r i n : ℕ} {p : Nat.Partition n} :
    p ∈ gordonAPartitions r i n ↔ IsGordonA r i p := by
  simp [gordonAPartitions_def]

/-- `gordonAPartitions r i n` coincides with `Nat.Partition.restricted` for
`¬ PowerSeries.GordonModCond r i`. -/
theorem gordonAPartitions_eq_restricted (r i n : ℕ) :
    gordonAPartitions r i n = restricted n (fun m ↦ ¬ PowerSeries.GordonModCond r i m) := by
  ext p; simp [restricted, isGordonA_iff]

/-- Number $A_{r, i}(n)$ of partitions of `n` whose parts are not congruent to
$0, \pm i \pmod{2 r + 1}$. -/
def gordonACount (r i n : ℕ) : ℕ := (gordonAPartitions r i n).card

/-- Definitional formula for `Nat.Partition.gordonACount`. -/
theorem gordonACount_def (r i n : ℕ) : gordonACount r i n = (gordonAPartitions r i n).card := rfl

/-- At `n = 0`, the empty partition uniquely satisfies `IsGordonA r i`,
so `gordonACount r i 0 = 1`. -/
@[simp, grind =] theorem gordonACount_zero (r i : ℕ) : gordonACount r i 0 = 1 := by
  rw [gordonACount_def, show gordonAPartitions r i 0 = Finset.univ by
    ext p; simp only [mem_gordonAPartitions, Finset.mem_univ, iff_true, isGordonA_iff]
    rw [Subsingleton.elim p (Nat.Partition.indiscrete 0)]; simp,
    Finset.card_univ, Fintype.card_unique]

/-- Ordinary generating series $\sum_{n = 0}^{\infty} A_{r, i}(n) X^n$ in `R⟦X⟧`. -/
noncomputable def gordonASeries (R : Type*) [Semiring R] (r i : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (gordonACount r i n : R)

/-- Definitional formula for `Nat.Partition.gordonASeries`. -/
theorem gordonASeries_def (R : Type*) [Semiring R] (r i : ℕ) :
    gordonASeries R r i = PowerSeries.mk fun n ↦ (gordonACount r i n : R) := rfl

/-- Coefficient extraction for `Nat.Partition.gordonASeries`. -/
@[simp, grind =] theorem coeff_gordonASeries (R : Type*) [Semiring R] (r i n : ℕ) :
    PowerSeries.coeff n (gordonASeries R r i) = (gordonACount r i n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `Nat.Partition.gordonASeries R r i` is `1`. -/
@[simp] theorem constantCoeff_gordonASeries (R : Type*) [Semiring R] (r i : ℕ) :
    PowerSeries.constantCoeff (gordonASeries R r i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_gordonASeries, gordonACount_zero,
    Nat.cast_one]

/-- Product-form generating series identity: over any commutative ring `R` and for all `r, i : ℕ`,
`gordonASeries R r i * PowerSeries.pentagonalSeries R = PowerSeries.gordonProduct R r i`. -/
theorem gordonASeries_mul_pentagonalSeries (R : Type*) [CommRing R] (r i : ℕ) :
    gordonASeries R r i * PowerSeries.pentagonalSeries R = PowerSeries.gordonProduct R r i := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hA : HasProd
      (fun m : ℕ ↦ if ¬ PowerSeries.GordonModCond r i (m + 1)
        then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * j) else 1)
      (gordonASeries R r i) := by
    convert hasProd_powerSeriesMk_card_restricted R (fun m ↦ ¬ PowerSeries.GordonModCond r i m)
      using 1
    ext n
    rw [coeff_gordonASeries, PowerSeries.coeff_mk, gordonACount_def,
      gordonAPartitions_eq_restricted]
  have hmul := hA.mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hfac : (fun m : ℕ ↦
      (if ¬ PowerSeries.GordonModCond r i (m + 1)
        then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((m + 1) * j) else 1) *
      (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) =
    fun m : ℕ ↦
      if PowerSeries.GordonModCond r i (m + 1) then
        1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1)
      else 1 := by
    ext1 m
    by_cases hc : PowerSeries.GordonModCond r i (m + 1)
    · simp [hc]
    · simp only [hc, not_false_eq_true, ↓reduceIte]
      simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hfac] at hmul
  exact hmul.unique (PowerSeries.hasProd_gordonProduct R r i)

/-- Generating series of $A_{r, i}(n)$: over any commutative ring `R` and for all `r, i : ℕ`,
`gordonASeries R r i = PowerSeries.gordonProduct R r i * Nat.Partition.partitionSeries R`. -/
theorem gordonASeries_eq_gordonProduct_mul_partitionSeries (R : Type*) [CommRing R] (r i : ℕ) :
    gordonASeries R r i = PowerSeries.gordonProduct R r i * partitionSeries R := by
  rw [← gordonASeries_mul_pentagonalSeries R r i, mul_assoc, pentagonalSeries_mul_partitionSeries,
    mul_one]

end GordonA

/-! ### Part 2: Difference-Restricted Gordon Partitions ($B_{r, i}(n)$) -/

section GordonB

/-- Gordon's second partition condition in multiplicity form: the part `1` occurs fewer than `i`
times, and for every `ℓ ≥ 1`, consecutive parts `ℓ` and `ℓ + 1` together occur fewer than `r`
times. -/
def IsGordonB (r i : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  p.parts.count 1 < i ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → p.parts.count ℓ + p.parts.count (ℓ + 1) < r

/-- Bounded characterization of `Nat.Partition.IsGordonB` used for decidability. -/
theorem isGordonB_iff_bounded (r i : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGordonB r i p ↔
      p.parts.count 1 < i ∧
        (1 ≤ r ∧ ∀ ℓ ∈ Finset.Icc 1 n, p.parts.count ℓ + p.parts.count (ℓ + 1) < r) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, fun ℓ hℓ ↦ h2 ℓ (Finset.mem_Icc.mp hℓ).1⟩
    have := h2 1 le_rfl; omega
  · rintro ⟨h1, hr, h2⟩
    refine ⟨h1, fun ℓ hℓ ↦ ?_⟩
    by_cases hle : ℓ ≤ n
    · exact h2 ℓ (Finset.mem_Icc.mpr ⟨hℓ, hle⟩)
    · have hc1 : p.parts.count ℓ = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ by
        have := Multiset.le_sum_of_mem hmem; rw [p.parts_sum] at this; omega
      have hc2 : p.parts.count (ℓ + 1) = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ by
        have := Multiset.le_sum_of_mem hmem; rw [p.parts_sum] at this; omega
      omega

/-- Decidability of `Nat.Partition.IsGordonB`. -/
instance instDecidableIsGordonB (r i : ℕ) {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsGordonB r i p) :=
  decidable_of_iff' _ (isGordonB_iff_bounded r i p)

/-- Definitional characterization of `Nat.Partition.IsGordonB`. -/
@[grind =] theorem isGordonB_iff (r i : ℕ) {n : ℕ} (p : Nat.Partition n) :
    IsGordonB r i p ↔
      p.parts.count 1 < i ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → p.parts.count ℓ + p.parts.count (ℓ + 1) < r :=
  Iff.rfl

private lemma list_sort_ge_antitone {l : List ℕ} (hl : l.Pairwise (· ≥ ·))
    {a b : ℕ} (hab : a ≤ b) (hb : b < l.length) : l[b]'hb ≤ l[a]'(by omega) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hl a b (by omega) hb hlt

private lemma list_count_eq_card_filter_fin {l : List ℕ} (x : ℕ) :
    l.count x = #(Finset.univ.filter fun j : Fin l.length ↦ l[j] = x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, ih, Finset.card_filter, Finset.card_filter]
    have hsplit : (∑ i : Fin (a :: t).length, if (a :: t)[i] = x then 1 else 0) =
        (if a = x then 1 else 0) + ∑ i : Fin t.length, if t[i] = x then 1 else 0 := by
      exact Fin.sum_univ_succ (n := t.length)
        (f := fun j : Fin (t.length + 1) ↦ if (a :: t)[j] = x then 1 else 0)
    rw [hsplit]
    by_cases hax : a = x
    · subst hax; simp [add_comm]
    · simp [hax]

/-- Equivalence between the multiplicity formulation `IsGordonB r i p` and Gordon's classical
difference-at-distance-$(r - 1)$ condition on the nonincreasing list of parts
`b = p.parts.sort (· ≥ ·)`: for `1 ≤ r`, `IsGordonB r i p` holds if and only if `1` appears
fewer than `i` times and `b[j] - b[j + (r - 1)] ≥ 2` for every valid index `j`. -/
theorem isGordonB_iff_sort_diff_ge_two {r i n : ℕ} (hr : 1 ≤ r) (p : Nat.Partition n) :
    IsGordonB r i p ↔
      p.parts.count 1 < i ∧
        ∀ (j : ℕ) (hj : j + (r - 1) < (p.parts.sort (· ≥ ·)).length),
          (p.parts.sort (· ≥ ·))[j]'(by omega) - (p.parts.sort (· ≥ ·))[j + (r - 1)]'hj ≥ 2 := by
  set b := p.parts.sort (· ≥ ·)
  have hpair : b.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  have hcnt : ∀ x : ℕ, p.parts.count x = b.count x := fun x ↦ by
    have hcoe : (b : Multiset ℕ) = p.parts := Multiset.sort_eq p.parts (· ≥ ·)
    rw [← hcoe, Multiset.coe_count]
  rw [isGordonB_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmul j hj ↦ ?_, fun hdiff ℓ hℓ ↦ ?_⟩
  · by_contra! hlt
    have hj_b : j + (r - 1) < b.length := hj
    have hanti : b[j + (r - 1)]'hj_b ≤ b[j]'(by omega) :=
      list_sort_ge_antitone hpair (by omega) hj_b
    set ℓ := b[j + (r - 1)]'hj_b
    have hℓ_pos : 1 ≤ ℓ := p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj_b))
    have hle_ℓ1 : b[j]'(by omega) ≤ ℓ + 1 := by change b[j]'(by omega) - ℓ < 2 at hlt; omega
    have hsub : (Finset.Icc j (j + (r - 1))).attach.image
        (fun x ↦ (⟨x.val, by have := Finset.mem_Icc.mp x.property; omega⟩ : Fin b.length)) ⊆
        Finset.univ.filter (fun k : Fin b.length ↦ b[k] = ℓ ∨ b[k] = ℓ + 1) := by
      intro k hk
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_Icc] at hk
      obtain ⟨idx, ⟨h1, h2⟩, rfl⟩ := hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlo : ℓ ≤ b[idx]'(by omega) := list_sort_ge_antitone hpair h2 hj_b
      have hhi : b[idx]'(by omega) ≤ b[j]'(by omega) :=
        list_sort_ge_antitone hpair h1 (by omega)
      change b[idx]'(by omega) = ℓ ∨ b[idx]'(by omega) = ℓ + 1
      omega
    have hcard_lhs :
        #((Finset.Icc j (j + (r - 1))).attach.image
          (fun x ↦ (⟨x.val, by have :=
              Finset.mem_Icc.mp x.property; omega⟩ : Fin b.length))) = r := by
      rw [Finset.card_image_of_injective _ fun x y h ↦ Subtype.ext (congrArg Fin.val h),
        Finset.card_attach, Nat.card_Icc]
      omega
    have hcard_rhs :
        #(Finset.univ.filter (fun k : Fin b.length ↦ b[k] = ℓ ∨ b[k] = ℓ + 1)) =
          p.parts.count ℓ + p.parts.count (ℓ + 1) := by
      rw [hcnt ℓ, hcnt (ℓ + 1), list_count_eq_card_filter_fin ℓ,
        list_count_eq_card_filter_fin (ℓ + 1), ← Finset.card_union_of_disjoint]
      · congr 1; ext k; simp
      · rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hle_card := Finset.card_le_card hsub
    rw [hcard_lhs, hcard_rhs] at hle_card
    have := hmul ℓ hℓ_pos
    omega
  · by_contra! hge
    let S : Finset (Fin b.length) :=
      Finset.univ.filter (fun k : Fin b.length ↦ b[k] = ℓ ∨ b[k] = ℓ + 1)
    have hScard : #S = p.parts.count ℓ + p.parts.count (ℓ + 1) := by
      rw [hcnt ℓ, hcnt (ℓ + 1), list_count_eq_card_filter_fin ℓ,
        list_count_eq_card_filter_fin (ℓ + 1), ← Finset.card_union_of_disjoint]
      · congr 1; ext k; simp [S]
      · rw [Finset.disjoint_filter]; intro k _ h1 h2; omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let jmin : Fin b.length := S.min' hSne
    let jmax : Fin b.length := S.max' hSne
    have hjmin_mem : jmin ∈ S := Finset.min'_mem S hSne
    have hjmax_mem : jmax ∈ S := Finset.max'_mem S hSne
    have hSsub : S.image Fin.val ⊆ Finset.Icc jmin.val jmax.val := by
      intro idx hidx
      rw [Finset.mem_image] at hidx
      obtain ⟨k, hk, rfl⟩ := hidx
      exact Finset.mem_Icc.mpr ⟨S.min'_le k hk, S.le_max' k hk⟩
    have hcard_le : #S ≤ jmax.val + 1 - jmin.val := by
      have h1 := Finset.card_le_card hSsub
      rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at h1
      exact h1
    have hj_lt : jmin.val + (r - 1) < b.length := by omega
    have h2 : b[jmin.val]'(by omega) - b[jmin.val + (r - 1)]'hj_lt ≥ 2 := hdiff jmin.val hj_lt
    have hhi : b[jmin.val]'(by omega) ≤ ℓ + 1 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjmin_mem
      change b[jmin.val]'jmin.isLt = ℓ ∨ b[jmin.val]'jmin.isLt = ℓ + 1 at hjmin_mem
      omega
    have hlo : ℓ ≤ b[jmin.val + (r - 1)]'hj_lt := by
      have hstep : b[jmax.val]'jmax.isLt ≤ b[jmin.val + (r - 1)]'hj_lt :=
        list_sort_ge_antitone hpair (by omega) jmax.isLt
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjmax_mem
      change b[jmax.val]'jmax.isLt = ℓ ∨ b[jmax.val]'jmax.isLt = ℓ + 1 at hjmax_mem
      omega
    omega

/-- Finset of partitions of `n` satisfying `Nat.Partition.IsGordonB r i`. -/
def gordonBPartitions (r i n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (IsGordonB r i)

/-- Definitional formula for `Nat.Partition.gordonBPartitions`. -/
theorem gordonBPartitions_def (r i n : ℕ) :
    gordonBPartitions r i n = Finset.univ.filter (IsGordonB r i) := rfl

/-- Membership characterization for `Nat.Partition.gordonBPartitions`. -/
@[simp, grind =] theorem mem_gordonBPartitions {r i n : ℕ} {p : Nat.Partition n} :
    p ∈ gordonBPartitions r i n ↔ IsGordonB r i p := by
  simp [gordonBPartitions_def]

/-- Number $B_{r, i}(n)$ of difference-restricted Gordon partitions of `n`. -/
def gordonBCount (r i n : ℕ) : ℕ := (gordonBPartitions r i n).card

/-- Definitional formula for `Nat.Partition.gordonBCount`. -/
theorem gordonBCount_def (r i n : ℕ) : gordonBCount r i n = (gordonBPartitions r i n).card := rfl

/-- Number $b_{r, i}(m, n)$ of partitions `p ∈ gordonBPartitions r i n` having exactly `m` parts. -/
def gordonBCountByLen (r i n m : ℕ) : ℕ :=
  ((gordonBPartitions r i n).filter fun p ↦ p.parts.card = m).card

/-- Definitional formula for `Nat.Partition.gordonBCountByLen`. -/
theorem gordonBCountByLen_def (r i n m : ℕ) :
    gordonBCountByLen r i n m = ((gordonBPartitions r i n).filter fun p ↦ p.parts.card = m).card :=
  rfl

/-- Every partition of `n` has at most `n` parts. -/
private lemma parts_card_le_weight {n : ℕ} (p : Nat.Partition n) : p.parts.card ≤ n := by
  have hsum := p.parts_sum
  have h1 : p.parts.card * 1 ≤ p.parts.sum :=
    Multiset.card_nsmul_le_sum fun m hm ↦ p.parts_pos hm
  simpa [hsum] using h1

/-- If `n < m`, then `gordonBCountByLen r i n m = 0`. -/
theorem gordonBCountByLen_eq_zero_of_lt {r i n m : ℕ} (h : n < m) :
    gordonBCountByLen r i n m = 0 := by
  rw [gordonBCountByLen_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hcard
  have := parts_card_le_weight p
  omega

/-- For `i = 0`, no partition satisfies `IsGordonB r 0`, so `gordonBCountByLen r 0 n m = 0`. -/
@[simp, grind =] theorem gordonBCountByLen_zero_i (r n m : ℕ) :
    gordonBCountByLen r 0 n m = 0 := by
  rw [gordonBCountByLen_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [mem_gordonBPartitions, isGordonB_iff] at hp
  omega

/-- For `1 ≤ r` and `1 ≤ i`, at `n = 0` the empty partition has length `0`, so
`gordonBCountByLen r i 0 m = if m = 0 then 1 else 0`. -/
@[simp] theorem gordonBCountByLen_zero_n {r i : ℕ} (hr : 1 ≤ r) (hi : 1 ≤ i) (m : ℕ) :
    gordonBCountByLen r i 0 m = if m = 0 then 1 else 0 := by
  have hB0 : gordonBPartitions r i 0 = Finset.univ := by
    ext p; simp only [mem_gordonBPartitions, Finset.mem_univ, iff_true, isGordonB_iff]
    have hp : p = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
    subst hp
    refine ⟨by simp; omega, fun ℓ _ ↦ by simp; omega⟩
  rw [gordonBCountByLen_def, hB0]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [↓reduceIte]
    rw [show (Finset.univ.filter fun p : Nat.Partition 0 ↦ p.parts.card = 0) =
        Finset.univ by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [Subsingleton.elim p (Nat.Partition.indiscrete 0)]; simp,
      Finset.card_univ, Fintype.card_unique]
  · simp only [hm.ne', ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hcard
    have hp : p = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
    subst hp
    simp at hcard
    omega

/-- For `1 ≤ n`, no partition of `n` has `0` parts, so `gordonBCountByLen r i n 0 = 0`. -/
@[simp] theorem gordonBCountByLen_zero_m {r i n : ℕ} (hn : 1 ≤ n) :
    gordonBCountByLen r i n 0 = 0 := by
  rw [gordonBCountByLen_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hcard
  have hemp : p.parts = 0 := Multiset.card_eq_zero.mp hcard
  have hsum := p.parts_sum
  rw [hemp, Multiset.sum_zero] at hsum
  omega

/-- Summing `gordonBCountByLen r i n m` over `m ≤ n` recovers `gordonBCount r i n`. -/
theorem sum_gordonBCountByLen (r i n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), gordonBCountByLen r i n m = gordonBCount r i n := by
  rw [gordonBCount_def,
    Finset.card_eq_sum_card_fiberwise (f := fun p : Nat.Partition n ↦ p.parts.card)
      (t := Finset.range (n + 1))
      (fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (parts_card_le_weight p)))]
  rfl

/-- Ordinary generating series $\sum_{n = 0}^{\infty} B_{r, i}(n) X^n$ in `R⟦X⟧`. -/
noncomputable def gordonBSeries (R : Type*) [Semiring R] (r i : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (gordonBCount r i n : R)

/-- Definitional formula for `Nat.Partition.gordonBSeries`. -/
theorem gordonBSeries_def (R : Type*) [Semiring R] (r i : ℕ) :
    gordonBSeries R r i = PowerSeries.mk fun n ↦ (gordonBCount r i n : R) := rfl

/-- Coefficient extraction for `Nat.Partition.gordonBSeries`. -/
@[simp, grind =] theorem coeff_gordonBSeries (R : Type*) [Semiring R] (r i n : ℕ) :
    PowerSeries.coeff n (gordonBSeries R r i) = (gordonBCount r i n : R) :=
  PowerSeries.coeff_mk n _

end GordonB

/-! ### Part 3: Bivariate Generating Series, Combinatorial Recurrence, and Uniqueness -/

section BivariateRecurrence

/-- Bivariate generating series $\sum_{n = 0}^{\infty} \sum_{m = 0}^{n} b_{r, i}(m, n) x^m q^n$
in `(Polynomial R)⟦X⟧`, tracking partition weight in `q = PowerSeries.X` and partition length in
`x = Polynomial.X`. -/
noncomputable def gordonBSeriesBiv (R : Type*) [Semiring R] (r i : ℕ) : (Polynomial R)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (gordonBCountByLen r i n m : R)

/-- Definitional formula for `Nat.Partition.gordonBSeriesBiv`. -/
theorem gordonBSeriesBiv_def (R : Type*) [Semiring R] (r i : ℕ) :
    gordonBSeriesBiv R r i =
      PowerSeries.mk fun n ↦
        ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (gordonBCountByLen r i n m : R) := rfl

/-- Exact bivariate coefficient extraction for `Nat.Partition.gordonBSeriesBiv`. -/
@[simp, grind =] theorem coeff_coeff_gordonBSeriesBiv (R : Type*) [Semiring R] (r i n m : ℕ) :
    (PowerSeries.coeff n (gordonBSeriesBiv R r i)).coeff m = (gordonBCountByLen r i n m : R) := by
  rw [gordonBSeriesBiv_def, PowerSeries.coeff_mk, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  by_cases hmn : m ≤ n
  · rw [Finset.sum_eq_single m (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h.symm).elim)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
    simp
  · rw [Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ by
        have := Finset.mem_range.mp hk; omega,
      gordonBCountByLen_eq_zero_of_lt (by omega), Nat.cast_zero]

/-- Initial vanishing: `gordonBSeriesBiv R r 0 = 0`. -/
@[simp, grind =] theorem gordonBSeriesBiv_zero (R : Type*) [Semiring R] (r : ℕ) :
    gordonBSeriesBiv R r 0 = 0 :=
  PowerSeries.ext fun n ↦ AddMonoidAlgebra.ext <| Finsupp.ext fun m ↦ by simp

/-- Constant `q`-term of `gordonBSeriesBiv R r i` is `1` for `1 ≤ r` and `1 ≤ i`. -/
@[simp, grind =] theorem constantCoeff_gordonBSeriesBiv (R : Type*) [Semiring R]
    {r i : ℕ} (hr : 1 ≤ r) (hi : 1 ≤ i) :
    PowerSeries.constantCoeff (gordonBSeriesBiv R r i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  rw [coeff_coeff_gordonBSeriesBiv, gordonBCountByLen_zero_n hr hi m, Polynomial.coeff_one]
  split_ifs <;> simp

/-- Evaluating `gordonBSeriesBiv R r i` at `x = 0` yields `1` for `1 ≤ r` and `1 ≤ i`. -/
theorem map_eval_zero_gordonBSeriesBiv (R : Type*) [CommSemiring R]
    {r i : ℕ} (hr : 1 ≤ r) (hi : 1 ≤ i) :
    PowerSeries.map (Polynomial.evalRingHom (0 : R)) (gordonBSeriesBiv R r i) = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_coeff_gordonBSeriesBiv, PowerSeries.coeff_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gordonBCountByLen_zero_n hr hi 0]
  · simp [hn.ne', gordonBCountByLen_zero_m hn]

/-- Evaluating `gordonBSeriesBiv R r i` at `x = 1` recovers the univariate generating series
`gordonBSeries R r i`. -/
theorem map_eval_one_gordonBSeriesBiv (R : Type*) [CommSemiring R] (r i : ℕ) :
    PowerSeries.map (Polynomial.evalRingHom (1 : R)) (gordonBSeriesBiv R r i) =
      gordonBSeries R r i := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, gordonBSeriesBiv_def, PowerSeries.coeff_mk, map_sum,
    coeff_gordonBSeries, ← sum_gordonBCountByLen r i n, Nat.cast_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp

private def gordonDecrParts {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  (p.parts.filter (· ≠ 1)).map (· - 1)

private lemma gordonDecrParts_pos {n : ℕ} (p : Nat.Partition n) {x : ℕ}
    (hx : x ∈ gordonDecrParts p) : 0 < x := by
  rw [gordonDecrParts, Multiset.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Multiset.mem_filter] at hy
  have hypos := p.parts_pos hy.1
  omega

private lemma gordonDecrParts_card {n m k : ℕ} {p : Nat.Partition n}
    (hcard : p.parts.card = m) (hc1 : p.parts.count 1 = k) :
    (gordonDecrParts p).card = m - k := by
  rw [gordonDecrParts, Multiset.card_map]
  have htot := Multiset.filter_add_not (· = 1) p.parts
  have h1 : (p.parts.filter (· = 1)).card = p.parts.count 1 := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm
  have hcard_add := congrArg Multiset.card htot
  rw [Multiset.card_add, h1] at hcard_add
  have hnot : p.parts.filter (fun a ↦ ¬ a = 1) = p.parts.filter (· ≠ 1) := rfl
  rw [hnot] at hcard_add
  omega

private lemma gordonDecrParts_sum {n m k : ℕ} {p : Nat.Partition n}
    (hcard : p.parts.card = m) (hc1 : p.parts.count 1 = k) :
    (gordonDecrParts p).sum = n - m := by
  have hkm : k ≤ m := hc1 ▸ hcard ▸ Multiset.count_le_card 1 p.parts
  have hf_c := gordonDecrParts_card hcard hc1
  rw [gordonDecrParts, Multiset.card_map] at hf_c
  have htot := Multiset.filter_add_not (· = 1) p.parts
  have hsum_split := congrArg Multiset.sum htot
  rw [Multiset.sum_add, p.parts_sum] at hsum_split
  have h1_eq : p.parts.filter (· = 1) = Multiset.replicate k 1 := by
    rw [show p.parts.filter (· = 1) = p.parts.filter (1 = ·) from
      Multiset.filter_congr fun _ _ ↦ eq_comm, Multiset.filter_eq, hc1]
  have h1_sum : (p.parts.filter (· = 1)).sum = k := by
    rw [h1_eq, Multiset.sum_replicate, smul_eq_mul, mul_one]
  have hmap_sum : ((p.parts.filter (· ≠ 1)).map (· - 1)).sum +
      (p.parts.filter (· ≠ 1)).card = (p.parts.filter (· ≠ 1)).sum := by
    have h := Multiset.sum_map_add (m := p.parts.filter (· ≠ 1))
      (f := fun x ↦ x - 1) (g := fun _ ↦ 1)
    rw [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at h
    rw [← h]
    congr 1
    refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans (Multiset.map_id' _)
    rw [Multiset.mem_filter] at hx
    have := p.parts_pos hx.1
    omega
  have hnot_sum : (p.parts.filter (fun a ↦ ¬ a = 1)).sum = (p.parts.filter (· ≠ 1)).sum := rfl
  rw [hnot_sum, h1_sum] at hsum_split
  change ((p.parts.filter (· ≠ 1)).map (· - 1)).sum = n - m
  omega

private lemma gordonDecrParts_count {n : ℕ} (p : Nat.Partition n) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (gordonDecrParts p).count ℓ = p.parts.count (ℓ + 1) := by
  rw [gordonDecrParts, Multiset.count_map]
  have hfilt : (p.parts.filter (· ≠ 1)).filter (fun a ↦ ℓ = a - 1) =
      p.parts.filter (fun a ↦ ℓ + 1 = a) := by
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun a ha ↦ ?_
    have := p.parts_pos ha
    omega
  rw [hfilt, Multiset.count_eq_card_filter_eq]

private def gordonIncrParts (k : ℕ) {n' : ℕ} (q : Nat.Partition n') : Multiset ℕ :=
  Multiset.replicate k 1 + q.parts.map (· + 1)

private lemma gordonIncrParts_pos {k n' : ℕ} (q : Nat.Partition n') {x : ℕ}
    (hx : x ∈ gordonIncrParts k q) : 0 < x := by
  rw [gordonIncrParts, Multiset.mem_add] at hx
  rcases hx with hx | hx
  · rw [Multiset.mem_replicate] at hx; omega
  · rw [Multiset.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; omega

private lemma gordonIncrParts_count_one {k n' : ℕ} (q : Nat.Partition n') :
    (gordonIncrParts k q).count 1 = k := by
  rw [gordonIncrParts, Multiset.count_add, Multiset.count_replicate_self,
    Multiset.count_eq_zero.mpr]
  · omega
  · intro hmem
    rw [Multiset.mem_map] at hmem
    obtain ⟨y, hy, hy1⟩ := hmem
    have := q.parts_pos hy
    omega

private lemma gordonIncrParts_count_succ {k n' : ℕ} (q : Nat.Partition n') {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (gordonIncrParts k q).count (ℓ + 1) = q.parts.count ℓ := by
  rw [gordonIncrParts, Multiset.count_add, Multiset.count_replicate,
    ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add, Multiset.count_map]
  have hfilt : q.parts.filter (fun a ↦ ℓ + 1 = a + 1) = q.parts.filter (fun a ↦ ℓ = a) :=
    Multiset.filter_congr fun a _ ↦ by omega
  rw [hfilt, Multiset.count_eq_card_filter_eq]

/-- Bijective step of Andrews's 1966 proof: partitions `p ∈ gordonBPartitions r i n` of length `m`
with exactly `i - 1` parts equal to `1` correspond bijectively to partitions
`p' ∈ gordonBPartitions r (r - i + 1) (n - m)` of length `m - (i - 1)`, via removing all `1`s and
decrementing each remaining part by `1`. -/
private lemma card_gordonB_count_one_eq {r i n m : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    #((gordonBPartitions r i n).filter fun p ↦ p.parts.card = m ∧ p.parts.count 1 = i - 1) =
      if i - 1 ≤ m ∧ m ≤ n then gordonBCountByLen r (r - i + 1) (n - m) (m - (i - 1)) else 0 := by
  by_cases hcond : i - 1 ≤ m ∧ m ≤ n
  · simp only [hcond, and_self, ↓reduceIte, gordonBCountByLen_def]
    obtain ⟨hm1, hmn⟩ := hcond
    let S := (gordonBPartitions r i n).filter fun p ↦ p.parts.card = m ∧ p.parts.count 1 = i - 1
    let T := (gordonBPartitions r (r - i + 1) (n - m)).filter fun p ↦ p.parts.card = m - (i - 1)
    change #S = #T
    have hg_card : ∀ q ∈ T, (gordonIncrParts (i - 1) q).card = m := fun q hq ↦ by
      simp only [T, Finset.mem_filter] at hq
      rw [gordonIncrParts, Multiset.card_add, Multiset.card_replicate, Multiset.card_map, hq.2]
      omega
    have hg_sum : ∀ q ∈ T, (gordonIncrParts (i - 1) q).sum = n := fun q hq ↦ by
      simp only [T, Finset.mem_filter] at hq
      rw [gordonIncrParts, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
        smul_eq_mul, mul_one, q.parts_sum, hq.2]
      omega
    refine Finset.card_bij
      (fun (p : Nat.Partition n) (hp : p ∈ S) ↦
        (⟨gordonDecrParts p, fun hx ↦ gordonDecrParts_pos p hx,
          gordonDecrParts_sum (Finset.mem_filter.mp hp).2.1
            (Finset.mem_filter.mp hp).2.2⟩ : Nat.Partition (n - m))) ?_ ?_ ?_
    · intro p hp
      have hpS := hp
      simp only [S, Finset.mem_filter, mem_gordonBPartitions, isGordonB_iff] at hpS
      simp only [T, Finset.mem_filter, mem_gordonBPartitions, isGordonB_iff]
      refine ⟨⟨?_, fun ℓ hℓ ↦ ?_⟩, gordonDecrParts_card hpS.2.1 hpS.2.2⟩
      · rw [gordonDecrParts_count p le_rfl]
        have h12 := hpS.1.2 1 le_rfl
        omega
      · rw [gordonDecrParts_count p hℓ, gordonDecrParts_count p (by omega)]
        exact hpS.1.2 (ℓ + 1) (by omega)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hp₁S := hp₁; have hp₂S := hp₂
      simp only [S, Finset.mem_filter] at hp₁S hp₂S
      have hfeq : gordonDecrParts p₁ = gordonDecrParts p₂ := congrArg Nat.Partition.parts heq
      ext x
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [Multiset.count_eq_zero.mpr (fun h ↦ lt_irrefl 0 (p₁.parts_pos h)),
          Multiset.count_eq_zero.mpr (fun h ↦ lt_irrefl 0 (p₂.parts_pos h))]
      · rcases eq_or_ne x 1 with rfl | hx1
        · rw [hp₁S.2.2, hp₂S.2.2]
        · have hx2 : 1 ≤ x - 1 := by omega
          have h1 := gordonDecrParts_count p₁ (ℓ := x - 1) hx2
          have h2 := gordonDecrParts_count p₂ (ℓ := x - 1) hx2
          rw [show x - 1 + 1 = x by omega] at h1 h2
          rw [← h1, ← h2, hfeq]
    · intro q hq
      have hqT := hq
      simp only [T, Finset.mem_filter, mem_gordonBPartitions, isGordonB_iff] at hqT
      let p : Nat.Partition n :=
        { parts := gordonIncrParts (i - 1) q
          parts_pos := fun hx ↦ gordonIncrParts_pos q hx
          parts_sum := hg_sum q hq }
      have hpS : p ∈ S := by
        simp only [S, Finset.mem_filter, mem_gordonBPartitions, isGordonB_iff]
        refine ⟨⟨?_, fun ℓ hℓ ↦ ?_⟩, hg_card q hq, gordonIncrParts_count_one q⟩
        · change (gordonIncrParts (i - 1) q).count 1 < i
          rw [gordonIncrParts_count_one q]; omega
        · rcases eq_or_lt_of_le hℓ with rfl | hℓ2
          · change (gordonIncrParts (i - 1) q).count 1 + (gordonIncrParts (i - 1) q).count 2 < r
            rw [gordonIncrParts_count_one q, gordonIncrParts_count_succ q le_rfl]
            omega
          · change (gordonIncrParts (i - 1) q).count ℓ +
                (gordonIncrParts (i - 1) q).count (ℓ + 1) < r
            have hℓ1 : 1 ≤ ℓ - 1 := by omega
            have hc1 := gordonIncrParts_count_succ (k := i - 1) q (ℓ := ℓ - 1) hℓ1
            rw [show ℓ - 1 + 1 = ℓ by omega] at hc1
            rw [hc1, gordonIncrParts_count_succ q hℓ]
            have hq2 := hqT.1.2 (ℓ - 1) hℓ1
            rwa [show ℓ - 1 + 1 = ℓ by omega] at hq2
      refine ⟨p, hpS, ?_⟩
      ext x
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [Multiset.count_eq_zero.mpr (fun h ↦ lt_irrefl 0 (gordonDecrParts_pos p h)),
          Multiset.count_eq_zero.mpr (fun h ↦ lt_irrefl 0 (q.parts_pos h))]
      · change (gordonDecrParts p).count x = q.parts.count x
        rw [gordonDecrParts_count p (by omega)]
        exact gordonIncrParts_count_succ q (by omega)
  · simp only [hcond, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ ⟨hm, hc1⟩
    apply hcond
    refine ⟨?_, ?_⟩
    · have hle : p.parts.count 1 ≤ p.parts.card := Multiset.count_le_card 1 p.parts
      omega
    · have := parts_card_le_weight p
      omega

/-- **Combinatorial shift recurrence for `Nat.Partition.gordonBSeriesBiv`**: for `1 ≤ i ≤ r` and
any commutative ring `R`,
$B_{r, i}(x, q) - B_{r, i - 1}(x, q) = (x q)^{i - 1} \sigma(B_{r, r - i + 1}(x, q))$. -/
theorem gordonBSeriesBiv_sub_pred (R : Type*) [CommRing R] {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    gordonBSeriesBiv R r i - gordonBSeriesBiv R r (i - 1) =
      (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) *
        PowerSeries.shiftXQ R (gordonBSeriesBiv R r (r - i + 1)) := by
  refine PowerSeries.ext fun n ↦ AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  rw [map_sub, Polynomial.coeff_sub, coeff_coeff_gordonBSeriesBiv, coeff_coeff_gordonBSeriesBiv]
  have hrhs : (PowerSeries.coeff n
      ((PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) ^ (i - 1) *
        PowerSeries.shiftXQ R (gordonBSeriesBiv R r (r - i + 1)))).coeff m =
      if i - 1 ≤ m ∧ m ≤ n then
        (gordonBCountByLen r (r - i + 1) (n - m) (m - (i - 1)) : R)
      else 0 := by
    rw [show (PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) ^ (i - 1) *
          PowerSeries.shiftXQ R (gordonBSeriesBiv R r (r - i + 1)) =
        PowerSeries.X ^ (i - 1) * (PowerSeries.C (Polynomial.X ^ (i - 1)) *
          PowerSeries.shiftXQ R (gordonBSeriesBiv R r (r - i + 1))) by
      rw [mul_pow, map_pow]; ring]
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h1 h2
    · rw [PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with h3
      · rw [PowerSeries.coeff_coeff_shiftXQ]
        split_ifs with h4
        · rw [coeff_coeff_gordonBSeriesBiv,
            show n - (i - 1) - (m - (i - 1)) = n - m by omega]
        · omega
      · omega
    · rw [PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with h3
      · rw [PowerSeries.coeff_coeff_shiftXQ]
        split_ifs with h4
        · exfalso; exact h2 ⟨h3, by omega⟩
        · rfl
      · rfl
    · rw [Polynomial.coeff_zero]; exfalso; omega
    · rw [Polynomial.coeff_zero]
  rw [hrhs]
  have hsub : (gordonBPartitions r (i - 1) n).filter (fun p ↦ p.parts.card = m) ⊆
      (gordonBPartitions r i n).filter (fun p ↦ p.parts.card = m) := by
    intro p hp
    simp only [Finset.mem_filter, mem_gordonBPartitions, isGordonB_iff] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hsdiff :
      ((gordonBPartitions r i n).filter fun p ↦ p.parts.card = m) \
        ((gordonBPartitions r (i - 1) n).filter fun p ↦ p.parts.card = m) =
      (gordonBPartitions r i n).filter fun p ↦ p.parts.card = m ∧ p.parts.count 1 = i - 1 := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_gordonBPartitions, isGordonB_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hm⟩, hnot⟩
      refine ⟨⟨h1, h2⟩, hm, ?_⟩
      by_contra hne
      exact hnot ⟨⟨by omega, h2⟩, hm⟩
    · rintro ⟨⟨h1, h2⟩, hm, hc1⟩
      exact ⟨⟨⟨h1, h2⟩, hm⟩, fun h ↦ by omega⟩
  have hcard_eq : gordonBCountByLen r (i - 1) n m +
      #((gordonBPartitions r i n).filter fun p ↦ p.parts.card = m ∧ p.parts.count 1 = i - 1) =
      gordonBCountByLen r i n m := by
    rw [gordonBCountByLen_def, gordonBCountByLen_def, ← hsdiff, add_comm,
      Finset.card_sdiff_add_card_eq_card hsub]
  have hcast := congrArg (Nat.cast (R := R)) hcard_eq
  rw [Nat.cast_add, card_gordonB_count_one_eq hi1 hir] at hcast
  rw [← hcast, add_sub_cancel_left]
  split_ifs <;> simp

/-- Evaluating `PowerSeries.qPochXQInf R` at `x = 0` yields `1`. -/
private lemma map_eval_zero_qPochXQInf (R : Type*) [CommRing R] :
    PowerSeries.map (Polynomial.evalRingHom (0 : R)) (PowerSeries.qPochXQInf R) = 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.qPochXQInf_def, PowerSeries.coeff_mk,
    ← PowerSeries.coeff_map, map_prod]
  have hprod : (∏ m ∈ Finset.range n,
      PowerSeries.map (Polynomial.evalRingHom (0 : R))
        (1 - PowerSeries.C (Polynomial.X : Polynomial R) *
          (PowerSeries.X : (Polynomial R)⟦X⟧) ^ (m + 1))) = 1 :=
    Finset.prod_eq_one fun _ _ ↦ by simp
  rw [hprod]

/-- Evaluating `PowerSeries.andrewsH R r i` at `x = 0` yields `1` for `1 ≤ i ≤ r`. -/
private lemma map_eval_zero_andrewsH (R : Type*) [CommRing R] {r i : ℕ}
    (hi1 : 1 ≤ i) (hir : i ≤ r) :
    PowerSeries.map (Polynomial.evalRingHom (0 : R)) (PowerSeries.andrewsH R r i) = 1 := by
  refine PowerSeries.ext fun m ↦ ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_andrewsH, ← PowerSeries.coeff_map, map_sum]
  have hinv1 : PowerSeries.invOfUnit (1 : (Polynomial R)⟦X⟧) 1 = 1 := by
    simpa using PowerSeries.mul_invOfUnit (1 : (Polynomial R)⟦X⟧) 1 (map_one _)
  have hterm : ∀ n : ℕ,
      PowerSeries.map (Polynomial.evalRingHom (0 : R)) (PowerSeries.andrewsHTerm R r i n) =
        if n = 0 then 1 else 0 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [PowerSeries.andrewsHTerm_def, hinv1, zero_pow (by omega : i ≠ 0)]
    · simp only [hn.ne', ↓reduceIte, PowerSeries.andrewsHTerm_def]
      have hrn : r * n ≠ 0 := Nat.mul_ne_zero (by omega) hn.ne'
      simp [zero_pow hrn]
  simp_rw [hterm]
  rw [Finset.sum_eq_single 0 (fun n _ hn ↦ ite_eq_right_iff.mpr fun h ↦ (hn h).elim)
    (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0)]
  simp

/-- Evaluating `PowerSeries.andrewsJ R r i` at `x = 0` yields `1` for `1 ≤ i ≤ r`. -/
theorem map_eval_zero_andrewsJ (R : Type*) [CommRing R] {r i : ℕ}
    (hi1 : 1 ≤ i) (hir : i ≤ r) :
    PowerSeries.map (Polynomial.evalRingHom (0 : R)) (PowerSeries.andrewsJ R r i) = 1 := by
  have hinv : PowerSeries.map (Polynomial.evalRingHom (0 : R))
      (PowerSeries.invOfUnit (PowerSeries.qPochXQInf R) 1) = 1 := by
    have hm := congrArg (PowerSeries.map (Polynomial.evalRingHom (0 : R)))
      (PowerSeries.mul_invOfUnit (PowerSeries.qPochXQInf R) 1
        (PowerSeries.constantCoeff_qPochXQInf R))
    rw [map_mul, map_eval_zero_qPochXQInf R, one_mul, map_one] at hm
    exact hm
  rw [PowerSeries.andrewsJ_def, map_mul, map_eval_zero_andrewsH R hi1 hir, hinv, mul_one]

/-- **Uniqueness for Andrews's coupled bivariate recurrence**: over any commutative ring `R` and
for any `r ≥ 1`, two families `F, G : ℕ → (Polynomial R)⟦X⟧` satisfying the initial vanishing
`F 0 = G 0 = 0`, agreeing at `q = 0` (`constantCoeff`) and `x = 0` (`evalRingHom 0`), and obeying
Andrews's coupled recurrence for `1 ≤ i ≤ r` coincide identically for all `i ≤ r`. -/
theorem eq_of_andrews_recurrence {R : Type*} [CommRing R] {r : ℕ}
    {F G : ℕ → (Polynomial R)⟦X⟧}
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hconst : ∀ i, 1 ≤ i → i ≤ r →
      PowerSeries.constantCoeff (F i) = PowerSeries.constantCoeff (G i))
    (heval0 : ∀ i, 1 ≤ i → i ≤ r →
      PowerSeries.map (Polynomial.evalRingHom (0 : R)) (F i) =
        PowerSeries.map (Polynomial.evalRingHom (0 : R)) (G i))
    (hFrec : ∀ i, 1 ≤ i → i ≤ r →
      F i - F (i - 1) =
        (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) *
          PowerSeries.shiftXQ R (F (r - i + 1)))
    (hGrec : ∀ i, 1 ≤ i → i ≤ r →
      G i - G (i - 1) =
        (PowerSeries.C Polynomial.X * PowerSeries.X) ^ (i - 1) *
          PowerSeries.shiftXQ R (G (r - i + 1))) :
    ∀ i ≤ r, F i = G i := by
  have hcoeff : ∀ n : ℕ, ∀ i ≤ r, PowerSeries.coeff n (F i) = PowerSeries.coeff n (G i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · intro i hir
        rcases Nat.eq_zero_or_pos i with rfl | hi1
        · rw [hF0, hG0]
        · rw [PowerSeries.coeff_zero_eq_constantCoeff]
          exact hconst i hi1 hir
      · have hstep : ∀ i, 1 ≤ i → i ≤ r →
            PowerSeries.coeff n (F i) - PowerSeries.coeff n (F (i - 1)) =
              PowerSeries.coeff n (G i) - PowerSeries.coeff n (G (i - 1)) := by
          intro i hi1 hir
          rw [← map_sub, hFrec i hi1 hir, ← map_sub, hGrec i hi1 hir]
          refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
          have hre : ∀ H : (Polynomial R)⟦X⟧,
              (PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) ^ (i - 1) * H =
                PowerSeries.X ^ (i - 1) * (PowerSeries.C (Polynomial.X ^ (i - 1)) * H) :=
            fun H ↦ by rw [mul_pow, map_pow]; ring
          rw [hre, hre, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
          split_ifs with hni
          · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, Polynomial.coeff_X_pow_mul',
              Polynomial.coeff_X_pow_mul']
            split_ifs with hmi
            · rw [PowerSeries.coeff_coeff_shiftXQ, PowerSeries.coeff_coeff_shiftXQ]
              split_ifs with hle
              · by_cases hm0 : m = 0
                · have hi_eq : i = 1 := by omega
                  have hr_eq : r - 1 + 1 = r := by omega
                  rw [hm0, hi_eq, Nat.sub_self, Nat.sub_zero, Nat.sub_zero, hr_eq]
                  have hev := congrArg (PowerSeries.coeff n) (heval0 r (by omega) le_rfl)
                  simpa only [PowerSeries.coeff_map, Polynomial.coe_evalRingHom,
                    ← Polynomial.coeff_zero_eq_eval_zero] using hev
                · have hlt : n - (i - 1) - (m - (i - 1)) < n := by omega
                  rw [ih _ hlt (r - i + 1) (by omega)]
              · rfl
            · rfl
          · rfl
        intro i hir
        induction i with
        | zero => rw [hF0, hG0]
        | succ k ihk =>
          have hsub := hstep (k + 1) (Nat.succ_pos k) hir
          rw [Nat.add_sub_cancel] at hsub
          have hprev := ihk (by omega)
          rw [hprev] at hsub
          exact sub_left_inj.mp hsub
  intro i hir
  exact PowerSeries.ext fun n ↦ hcoeff n i hir

/-- **Identification of `gordonBSeriesBiv` with Andrews's bivariate series `andrewsJ`**: for
`1 ≤ r`, `i ≤ r`, and any commutative ring `R`,
`gordonBSeriesBiv R r i = PowerSeries.andrewsJ R r i`. -/
theorem gordonBSeriesBiv_eq_andrewsJ (R : Type*) [CommRing R] {r i : ℕ}
    (hr : 1 ≤ r) (hir : i ≤ r) :
    gordonBSeriesBiv R r i = PowerSeries.andrewsJ R r i :=
  eq_of_andrews_recurrence
    (gordonBSeriesBiv_zero R r)
    (PowerSeries.andrewsJ_zero R r)
    (fun j hj1 _ ↦ by
      rw [constantCoeff_gordonBSeriesBiv R hr hj1, PowerSeries.constantCoeff_andrewsJ R hj1])
    (fun j hj1 hjr ↦ by
      rw [map_eval_zero_gordonBSeriesBiv R hr hj1, map_eval_zero_andrewsJ R hj1 hjr])
    (fun j hj1 hjr ↦ gordonBSeriesBiv_sub_pred R hj1 hjr)
    (fun j hj1 hjr ↦ PowerSeries.andrewsJ_sub_pred R hj1 hjr)
    i hir

end BivariateRecurrence

/-! ### Part 4: Gordon's Partition Theorem and Generating-Series Identities -/

section GordonTheorem

/-- Generating series of $B_{r, i}(n)$: for `1 ≤ i ≤ r` and any commutative ring `R`,
`gordonBSeries R r i = PowerSeries.gordonProduct R r i * Nat.Partition.partitionSeries R`. -/
theorem gordonBSeries_eq_gordonProduct_mul_partitionSeries (R : Type*) [CommRing R]
    {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    gordonBSeries R r i = PowerSeries.gordonProduct R r i * partitionSeries R := by
  have hr : 1 ≤ r := hi1.trans hir
  rw [← map_eval_one_gordonBSeriesBiv R r i, gordonBSeriesBiv_eq_andrewsJ R hr hir,
    PowerSeries.map_eval_one_andrewsJ R hi1 hir]

/-- Product-form generating series identity for $B_{r, i}(n)$: for `1 ≤ i ≤ r` and any
commutative ring `R`,
`gordonBSeries R r i * PowerSeries.pentagonalSeries R = PowerSeries.gordonProduct R r i`. -/
theorem gordonBSeries_mul_pentagonalSeries (R : Type*) [CommRing R]
    {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    gordonBSeries R r i * PowerSeries.pentagonalSeries R = PowerSeries.gordonProduct R r i := by
  rw [gordonBSeries_eq_gordonProduct_mul_partitionSeries R hi1 hir, mul_assoc,
    partitionSeries_mul_pentagonalSeries, mul_one]

/-- **Gordon's Partition Theorem** (Gordon 1961): for all integers $1 \le i \le r$ (including the
degenerate case $r = i = 1$) and every $n \in \mathbb{N}$, the number $A_{r, i}(n)$ of partitions
of $n$ into parts $\not\equiv 0, \pm i \pmod{2 r + 1}$ equals the number $B_{r, i}(n)$ of
partitions of $n$ with at most $i - 1$ ones and at most $r - 1$ total parts in
$\{ \ell, \ell + 1 \}$ for every $\ell \ge 1$ (equivalently, $b_j - b_{j + r - 1} \ge 2$ on the
nonincreasing parts). -/
theorem gordon_partition_theorem {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) (n : ℕ) :
    gordonACount r i n = gordonBCount r i n := by
  have hser : gordonASeries ℤ r i = gordonBSeries ℤ r i := by
    rw [gordonASeries_eq_gordonProduct_mul_partitionSeries ℤ r i,
      gordonBSeries_eq_gordonProduct_mul_partitionSeries ℤ hi1 hir]
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  simp only [coeff_gordonASeries, coeff_gordonBSeries] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Identification of `gordonBSeries R r i` with the formal `(r - 1)`-fold Andrews--Gordon multisum
`PowerSeries.andrewsGordonSum R r i` for `2 ≤ r`, `1 ≤ i ≤ r`, over any commutative ring `R`. -/
theorem gordonBSeries_eq_andrewsGordonSum (R : Type*) [CommRing R]
    {r i : ℕ} (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hir : i ≤ r) :
    gordonBSeries R r i = PowerSeries.andrewsGordonSum R r i := by
  rw [gordonBSeries_eq_gordonProduct_mul_partitionSeries R hi1 hir,
    PowerSeries.andrewsGordonSum_eq_gordonProduct_mul_partitionSeries R hr hi1 hir]

end GordonTheorem

/-! ### Part 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive and negative witnesses for `Nat.Partition.IsGordonA` on the nontrivial type
`Nat.Partition 5` for `(r, i) = (2, 2)` (modulus `5`, forbidden residues `0, 2, 3`). -/
theorem isGordonA_witness :
    Nontrivial (Nat.Partition 5) ∧
      ∃ p₁ p₂ : Nat.Partition 5, IsGordonA 2 2 p₁ ∧ ¬ IsGordonA 2 2 p₂ := by
  let p₁ : Nat.Partition 5 := ofSums 5 {4, 1} rfl
  let p₂ : Nat.Partition 5 := ofSums 5 {5} rfl
  have hp₁ : IsGordonA 2 2 p₁ := by decide
  have hp₂ : ¬ IsGordonA 2 2 p₂ := by decide
  exact ⟨⟨⟨p₁, p₂, fun h ↦ hp₂ (h ▸ hp₁)⟩⟩, p₁, p₂, hp₁, hp₂⟩

/-- Positive and negative witnesses for `Nat.Partition.IsGordonB` on the nontrivial type
`Nat.Partition 5` for `(r, i) = (2, 2)` (at most one `1` and parts differing by at least `2`). -/
theorem isGordonB_witness :
    Nontrivial (Nat.Partition 5) ∧
      ∃ p₁ p₂ : Nat.Partition 5, IsGordonB 2 2 p₁ ∧ ¬ IsGordonB 2 2 p₂ := by
  let p₁ : Nat.Partition 5 := ofSums 5 {4, 1} rfl
  let p₂ : Nat.Partition 5 := ofSums 5 {3, 2} rfl
  have hp₁ : IsGordonB 2 2 p₁ := by decide
  have hp₂ : ¬ IsGordonB 2 2 p₂ := by decide
  exact ⟨⟨⟨p₁, p₂, fun h ↦ hp₂ (h ▸ hp₁)⟩⟩, p₁, p₂, hp₁, hp₂⟩

/-- Pentagonal recurrence for `gordonACount r i n` derived from
`gordonASeries_mul_pentagonalSeries`. -/
private lemma gordonACount_pentagonal_sum (r i n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (gordonACount r i k : ℤ) * PowerSeries.coeff (n - k) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.coeff n (PowerSeries.gordonProduct ℤ r i) := by
  have h := congrArg (PowerSeries.coeff n) (gordonASeries_mul_pentagonalSeries ℤ r i)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [coeff_gordonASeries] using h

private lemma coeff_pentagonal_small :
    PowerSeries.coeff 0 (PowerSeries.pentagonalSeries ℤ) = 1 ∧
    PowerSeries.coeff 1 (PowerSeries.pentagonalSeries ℤ) = -1 ∧
    PowerSeries.coeff 2 (PowerSeries.pentagonalSeries ℤ) = -1 ∧
    PowerSeries.coeff 3 (PowerSeries.pentagonalSeries ℤ) = 0 ∧
    PowerSeries.coeff 4 (PowerSeries.pentagonalSeries ℤ) = 0 ∧
    PowerSeries.coeff 5 (PowerSeries.pentagonalSeries ℤ) = 1 ∧
    PowerSeries.coeff 6 (PowerSeries.pentagonalSeries ℤ) = 0 ∧
    PowerSeries.coeff 7 (PowerSeries.pentagonalSeries ℤ) = 1 := by
  have hmem : ∀ (n : ℕ) (k : ℤ), pentagonal k = n →
      PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) = (Int.negOnePow k : ℤ) :=
    fun n k hk ↦ by rw [← hk, PowerSeries.coeff_pentagonalSeries_pentagonal]; rfl
  have hnot : ∀ n : ℕ, (∀ k : ℤ, -(n : ℤ) ≤ k → k ≤ n → k * (3 * k - 1) ≠ 2 * (n : ℤ)) →
      PowerSeries.coeff n (PowerSeries.pentagonalSeries ℤ) = 0 := fun n h ↦
    PowerSeries.coeff_pentagonalSeries_eq_zero ℤ fun ⟨k, hk⟩ ↦ by
      have ⟨h1, h2⟩ := neg_le_and_le_of_pentagonal_le hk.le
      exact h k h1 h2 (by rw [← two_mul_natCast_pentagonal, hk])
  have hp_eq : ∀ (n : ℕ) (k : ℤ), k * (3 * k - 1) = 2 * (n : ℤ) → pentagonal k = n := fun n k h ↦ by
    have := two_mul_natCast_pentagonal k
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hmem 0 0 (hp_eq 0 0 (by norm_num))
  · simpa using hmem 1 1 (hp_eq 1 1 (by norm_num))
  · simpa using hmem 2 (-1) (hp_eq 2 (-1) (by norm_num))
  · exact hnot 3 fun k h1 h2 ↦ by interval_cases k <;> norm_num
  · exact hnot 4 fun k h1 h2 ↦ by interval_cases k <;> norm_num
  · exact (hmem 5 2 (hp_eq 5 2 (by norm_num))).trans (by decide)
  · exact hnot 6 fun k h1 h2 ↦ by interval_cases k <;> norm_num
  · exact (hmem 7 (-2) (hp_eq 7 (-2) (by norm_num))).trans (by decide)

private lemma coeff_gordonProduct_small_zero {r i n : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r)
    (hn : ∀ k ∈ Finset.Icc (-2 : ℤ) 2,
      ((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat ≠ n)
    (hbd : n < 3 * (2 * r + 1) - 2 * i ∧ n < (2 * r + 1) + 2 * i) :
    PowerSeries.coeff n (PowerSeries.gordonProduct ℤ r i) = 0 := by
  refine PowerSeries.coeff_gordonProduct_eq_zero ℤ hi1 hir fun k hk ↦ ?_
  by_cases hmem : k ∈ Finset.Icc (-2 : ℤ) 2
  · exact hn k hmem hk
  · rw [Finset.mem_Icc] at hmem
    have heq : (2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k = n := by
      have := congrArg (Nat.cast (R := ℤ)) hk
      rwa [Int.toNat_of_nonneg (PowerSeries.gordonExp_nonneg hi1 hir k)] at this
    obtain ⟨m, hm⟩ := (Int.even_mul_succ_self k).two_dvd
    rw [show (2 * (r : ℤ) + 1) * k * (k + 1) / 2 = (2 * (r : ℤ) + 1) * m by
      rw [show (2 * (r : ℤ) + 1) * k * (k + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
        linear_combination (2 * (r : ℤ) + 1) * hm, Int.mul_ediv_cancel_left _ (by norm_num)]] at heq
    have hirz : (i : ℤ) ≤ r := by exact_mod_cast hir
    have hi1z : (1 : ℤ) ≤ i := by exact_mod_cast hi1
    have hbd1 : (n : ℤ) < 3 * (2 * (r : ℤ) + 1) - 2 * i := by omega
    have hbd2 : (n : ℤ) < (2 * (r : ℤ) + 1) + 2 * i := by omega
    rcases lt_or_ge k (-2) with hk1 | hk2
    · have : 3 ≤ m := by nlinarith
      nlinarith
    · have hk3 : 3 ≤ k := by omega
      have : 2 * k ≤ m := by nlinarith
      nlinarith

/-- Concrete Rogers--Ramanujan (`r = 2, i = 2, n = 5`) verification of Gordon's partition theorem:
$A_{2, 2}(5) = B_{2, 2}(5) = 2$ (parts $\equiv 1, 4 \pmod 5$: $4 + 1$ and $1 + 1 + 1 + 1 + 1$;
difference-$\ge 2$ partitions: $5$ and $4 + 1$). -/
theorem gordon_two_two_five_witness :
    gordonACount 2 2 5 = 2 ∧ gordonBCount 2 2 5 = 2 := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, _, _⟩ := coeff_pentagonal_small
  obtain ⟨_, hg1, hg2, hg3, hg5, _⟩ := PowerSeries.gordonProduct_two_two_low_coeffs
  have hg4 : PowerSeries.coeff 4 (PowerSeries.gordonProduct ℤ 2 2) = 0 :=
    coeff_gordonProduct_small_zero (by omega) (by omega) (by decide) (by omega)
  have hs1 := gordonACount_pentagonal_sum 2 2 1
  have hs2 := gordonACount_pentagonal_sum 2 2 2
  have hs3 := gordonACount_pentagonal_sum 2 2 3
  have hs4 := gordonACount_pentagonal_sum 2 2 4
  have hs5 := gordonACount_pentagonal_sum 2 2 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs1 hs2 hs3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs4 hs5
  simp only [gordonACount_zero, Nat.cast_one] at hs1 hs2 hs3 hs4 hs5
  norm_num only [Nat.reduceSub] at hs1 hs2 hs3 hs4 hs5
  rw [hp0, hp1, hg1] at hs1
  rw [hp0, hp1, hp2, hg2] at hs2
  rw [hp0, hp1, hp2, hp3, hg3] at hs3
  rw [hp0, hp1, hp2, hp3, hp4, hg4] at hs4
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hg5] at hs5
  have hA : gordonACount 2 2 5 = 2 := by omega
  have heq := gordon_partition_theorem (r := 2) (i := 2) (by omega) (by omega) 5
  exact ⟨hA, heq.symm.trans hA⟩

/-- Concrete modulus-$7$ (`r = 3, i = 3, n = 7`) verification of Gordon's partition theorem:
$A_{3, 3}(7) = B_{3, 3}(7) = 7$. -/
theorem gordon_three_three_seven_witness :
    gordonACount 3 3 7 = 7 ∧ gordonBCount 3 3 7 = 7 := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := coeff_pentagonal_small
  obtain ⟨_, hg1, hg2, hg3, hg5, hg7⟩ := PowerSeries.gordonProduct_three_three_low_coeffs
  have hg4 : PowerSeries.coeff 4 (PowerSeries.gordonProduct ℤ 3 3) = -1 := by
    have h := PowerSeries.coeff_gordonProduct_gordonExp ℤ (r := 3) (i := 3) (by omega) (by omega) 1
    rw [show ((2 * ((3 : ℕ) : ℤ) + 1) * 1 * (1 + 1) / 2 - ((3 : ℕ) : ℤ) * 1).toNat = 4 by
      decide] at h
    simpa using h
  have hg6 : PowerSeries.coeff 6 (PowerSeries.gordonProduct ℤ 3 3) = 0 :=
    coeff_gordonProduct_small_zero (by omega) (by omega) (by decide) (by omega)
  have hs1 := gordonACount_pentagonal_sum 3 3 1
  have hs2 := gordonACount_pentagonal_sum 3 3 2
  have hs3 := gordonACount_pentagonal_sum 3 3 3
  have hs4 := gordonACount_pentagonal_sum 3 3 4
  have hs5 := gordonACount_pentagonal_sum 3 3 5
  have hs6 := gordonACount_pentagonal_sum 3 3 6
  have hs7 := gordonACount_pentagonal_sum 3 3 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs1 hs2 hs3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs4 hs5 hs6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hs7
  simp only [gordonACount_zero, Nat.cast_one] at hs1 hs2 hs3 hs4 hs5 hs6 hs7
  norm_num only [Nat.reduceSub] at hs1 hs2 hs3 hs4 hs5 hs6 hs7
  rw [hp0, hp1, hg1] at hs1
  rw [hp0, hp1, hp2, hg2] at hs2
  rw [hp0, hp1, hp2, hp3, hg3] at hs3
  rw [hp0, hp1, hp2, hp3, hp4, hg4] at hs4
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hg5] at hs5
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hg6] at hs6
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hg7] at hs7
  have hA : gordonACount 3 3 7 = 7 := by exact_mod_cast (by linarith : (gordonACount 3 3 7 : ℤ) = 7)
  have heq := gordon_partition_theorem (r := 3) (i := 3) (by omega) (by omega) 7
  exact ⟨hA, heq.symm.trans hA⟩

end Witnesses

end Nat.Partition


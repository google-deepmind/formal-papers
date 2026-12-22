module

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.ZMod.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Almost $k$-Regular Overpartitions and Ballantine--Merca Congruences

Enumerative theory, generating functions, pentagonal bridges, and modulo-$2$ / modulo-$4$
arithmetic congruences for almost $k$-regular overpartitions (`\overline{B}_k(n)`), i.e.,
overpartitions `(p, S)` in which only parts not divisible by `k` may be overlined (`S`).

## Main declarations

- `Nat.Partition.IsAlmostRegularOverpartition`, `Nat.Partition.almostRegularOverpartitions`,
  `Nat.Partition.almostRegularOverpartitionCount`,
  `Nat.Partition.almostRegularOverpartitionSeries`:
  predicate, finite set, counting function `\overline{B}_k(n)`, and ordinary generating series
  in `R⟦X⟧`.
- `Nat.Partition.notDvdDistincts`, `Nat.Partition.notDvdDistinctsSeries`,
  `Nat.Partition.almostRegularOverpartitionsEquiv`,
  `Nat.Partition.almostRegularOverpartitionCount_eq_sum_antidiagonal`,
  `Nat.Partition.almostRegularOverpartitionCount_eq_sum_two_pow`,
  `Nat.Partition.almostRegularOverpartitionSeries_eq_notDvdDistinctsSeries_mul_partitionSeries`:
  Cauchy-convolution decomposition into distinct parts not divisible by `k` and unrestricted
  partitions, together with the fiberwise sum formula.
- `Nat.Partition.notDvdDistinctsSeries_mul_expand_distinctsSeries`,
  `Nat.Partition.almostRegularOverpartitionSeries_mul_expand_distinctsSeries`,
  `Nat.Partition.almostRegularOverpartitionSeries_mul_pentagonal_bridge`,
  `Nat.Partition.almostRegularOverpartitionSeries_three_mul_expand_six`:
  generating-series factorizations and denominator-free pentagonal bridges for `k ≠ 0` and `k = 3`.
- `Nat.Partition.almostRegularOverpartitionCount_zero`,
  `Nat.Partition.almostRegularOverpartitionCount_three_one`,
  `Nat.Partition.almostRegularOverpartitionCount_three_two`,
  `Nat.Partition.almostRegularOverpartitionCount_three_three`,
  `Nat.Partition.exists_isAlmostRegularOverpartition_and_not_three`:
  small exact evaluations of `\overline{B}_3(n)` and non-vacuity / non-tautology witnesses.
- `Nat.Partition.overpartitionSeries_mul_rescale_neg_one_ramanujanPhi`,
  `Nat.Partition.almostRegularOverpartitionCount_three_mod_two`,
  `Nat.Partition.almostRegularOverpartitionCount_three_mod_four`:
  Gauss–overpartition reciprocity `\overline{P}(X) \varphi(-X) = 1` and the Ballantine–Merca
  congruences `\overline{B}_3(3k + 1) ≡ 0 (mod 2)`, `\overline{B}_3(3k + 2) ≡ 0 (mod 2)`, and
  `\overline{B}_3(3k + 2) ≡ 0 (mod 4)`.

## References

* James A. Sellers, Roberto Tauraso, *Arithmetic properties of MacMahon-type sums of divisors*,
  arXiv:2411.11404 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PowerSeries (X expand rescale dissect pentagonalSeries ramanujanPhi)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Nat.Partition

/-! ### Private Helpers -/

private theorem sigma_sub_left_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × Nat.Partition (g a)}
    (h1 : x.1 = y.1) (h2 : x.2.1.val.parts = y.2.1.val.parts) (h3 : x.2.2.parts = y.2.2.parts) :
    x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, q₁⟩ := x; obtain ⟨a₂, ⟨p₂, _⟩, q₂⟩ := y
  dsimp at h1 h2 h3; subst h1
  exact congrArg (Sigma.mk a₁) (Prod.ext (Subtype.ext (Partition.ext h2)) (Partition.ext h3))

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem sum_filter_two_pow_eq_sum_image_sort (k n : ℕ) :
    ∑ p : Nat.Partition n, 2 ^ (p.parts.toFinset.filter fun a ↦ ¬ (k ∣ a)).card =
      ∑ w ∈ (Finset.univ : Finset (Nat.Partition n)).image (fun p ↦ p.parts.sort (· ≥ ·)),
        2 ^ (w.toFinset.filter fun a ↦ ¬ (k ∣ a)).card := by
  rw [Finset.sum_image fun a _ b _ h ↦ sort_parts_injective h]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
    ext a; simp [Multiset.mem_sort]
  rw [hfin]

private theorem image_sort_parts_two :
    (Finset.univ : Finset (Nat.Partition 2)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[2], [1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hw ↦ ?_⟩
  · subst hp
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hpos hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
  · rcases hw with rfl | rfl <;>
      exact ⟨ofList 2 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem image_sort_parts_three :
    (Finset.univ : Finset (Nat.Partition 3)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[3], [2, 1], [1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hw ↦ ?_⟩
  · subst hp
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 3 := sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hpos hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp_all <;> omega
  · rcases hw with rfl | rfl | rfl <;>
      exact ⟨ofList 3 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in Filter.atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d; rwa [nhds_discrete, Filter.tendsto_pure] at hd

private theorem expand_mul_comm {R : Type*} [CommRing R] {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (f : R⟦X⟧) :
    expand (a * b) (mul_ne_zero ha hb) f = expand (b * a) (mul_ne_zero hb ha) f := by
  ext n; simp only [PowerSeries.coeff_expand, Nat.mul_comm a b]

/-! ### Almost $k$-Regular Overpartitions -/

/-- A pair `(p, S)` is an almost `k`-regular overpartition of `n` if it is an overpartition of `n`
and no overlined part size in `S` is divisible by `k`. -/
def IsAlmostRegularOverpartition (k : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  IsOverpartition p S ∧ ∀ a ∈ S, ¬ (k ∣ a)

/-- Definitional unfolding of `Nat.Partition.IsAlmostRegularOverpartition`. -/
theorem isAlmostRegularOverpartition_def (k : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsAlmostRegularOverpartition k p S ↔ IsOverpartition p S ∧ ∀ a ∈ S, ¬ (k ∣ a) :=
  Iff.rfl

/-- Equivalence characterizing `Nat.Partition.IsAlmostRegularOverpartition`. -/
@[simp, grind =]
theorem isAlmostRegularOverpartition_iff (k : ℕ) {n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsAlmostRegularOverpartition k p S ↔ IsOverpartition p S ∧ ∀ a ∈ S, ¬ (k ∣ a) :=
  Iff.rfl

/-- Decidability of `Nat.Partition.IsAlmostRegularOverpartition`. -/
instance instDecidableIsAlmostRegularOverpartition (k : ℕ) {n : ℕ} (p : Nat.Partition n)
    (S : Finset ℕ) : Decidable (IsAlmostRegularOverpartition k p S) :=
  inferInstanceAs (Decidable (IsOverpartition p S ∧ ∀ a ∈ S, ¬ (k ∣ a)))

/-- The finite set of all almost `k`-regular overpartitions of `n`. -/
def almostRegularOverpartitions (k n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter fun x ↦ ∀ a ∈ x.2, ¬ (k ∣ a)

/-- Definitional unfolding of `Nat.Partition.almostRegularOverpartitions`. -/
theorem almostRegularOverpartitions_def (k n : ℕ) :
    almostRegularOverpartitions k n =
      (overpartitions n).filter fun x ↦ ∀ a ∈ x.2, ¬ (k ∣ a) :=
  rfl

/-- Membership characterization for `Nat.Partition.almostRegularOverpartitions`. -/
@[simp, grind =]
theorem mem_almostRegularOverpartitions {k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ almostRegularOverpartitions k n ↔ IsAlmostRegularOverpartition k x.1 x.2 := by
  simp [almostRegularOverpartitions_def]

/-- The counting function `\overline{B}_k(n)` of almost `k`-regular overpartitions of `n`. -/
def almostRegularOverpartitionCount (k n : ℕ) : ℕ :=
  (almostRegularOverpartitions k n).card

/-- Definitional unfolding of `Nat.Partition.almostRegularOverpartitionCount`. -/
theorem almostRegularOverpartitionCount_def (k n : ℕ) :
    almostRegularOverpartitionCount k n = (almostRegularOverpartitions k n).card :=
  rfl

/-- Ordinary generating series `∑_{n ≥ 0} \overline{B}_k(n) X^n ∈ R⟦X⟧` of almost `k`-regular
overpartitions. -/
noncomputable def almostRegularOverpartitionSeries (k : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (almostRegularOverpartitionCount k n : R)

/-- Definitional unfolding of `Nat.Partition.almostRegularOverpartitionSeries`. -/
lemma almostRegularOverpartitionSeries_def (k : ℕ) (R : Type*) [Semiring R] :
    almostRegularOverpartitionSeries k R =
      PowerSeries.mk fun n ↦ (almostRegularOverpartitionCount k n : R) :=
  rfl

/-- Coefficient extraction for `Nat.Partition.almostRegularOverpartitionSeries`. -/
@[simp, grind =]
lemma coeff_almostRegularOverpartitionSeries (k : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (almostRegularOverpartitionSeries k R).coeff n = (almostRegularOverpartitionCount k n : R) :=
  PowerSeries.coeff_mk n _

/-- Evaluation `\overline{B}_k(0) = 1` for every `k : ℕ`. -/
@[simp]
theorem almostRegularOverpartitionCount_zero (k : ℕ) :
    almostRegularOverpartitionCount k 0 = 1 := by
  have huniq : almostRegularOverpartitions k 0 = {(default, ∅)} := by
    ext ⟨p, S⟩
    simp only [mem_almostRegularOverpartitions, isAlmostRegularOverpartition_iff,
      isOverpartition_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hS, _⟩
      refine ⟨Subsingleton.elim p default, Finset.subset_empty.mp ?_⟩
      simpa using hS
    · rintro ⟨rfl, rfl⟩
      simp
  rw [almostRegularOverpartitionCount_def, huniq, Finset.card_singleton]

/-- Constant coefficient of `Nat.Partition.almostRegularOverpartitionSeries`. -/
@[simp]
lemma constantCoeff_almostRegularOverpartitionSeries (k : ℕ) (R : Type*) [Semiring R] :
    (almostRegularOverpartitionSeries k R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- Coefficientwise homomorphism map of `Nat.Partition.almostRegularOverpartitionSeries`. -/
@[simp]
lemma map_almostRegularOverpartitionSeries (k : ℕ) {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) :
    PowerSeries.map f (almostRegularOverpartitionSeries k R) =
      almostRegularOverpartitionSeries k S :=
  PowerSeries.ext fun _ ↦ by simp

/-- The finite set of partitions of `n` into distinct parts not divisible by `k`. -/
def notDvdDistincts (k n : ℕ) : Finset (Nat.Partition n) :=
  restricted n (fun a ↦ ¬ (k ∣ a)) ∩ distincts n

/-- Definitional unfolding of `Nat.Partition.notDvdDistincts`. -/
theorem notDvdDistincts_def (k n : ℕ) :
    notDvdDistincts k n = restricted n (fun a ↦ ¬ (k ∣ a)) ∩ distincts n :=
  rfl

/-- Membership characterization for `Nat.Partition.notDvdDistincts`. -/
@[simp, grind =]
theorem mem_notDvdDistincts {k n : ℕ} {p : Nat.Partition n} :
    p ∈ notDvdDistincts k n ↔ (∀ a ∈ p.parts, ¬ (k ∣ a)) ∧ p.parts.Nodup := by
  simp [notDvdDistincts_def, restricted, distincts]

/-- Ordinary generating series of partitions into distinct parts not divisible by `k`. -/
noncomputable def notDvdDistinctsSeries (k : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((notDvdDistincts k n).card : R)

/-- Definitional unfolding of `Nat.Partition.notDvdDistinctsSeries`. -/
lemma notDvdDistinctsSeries_def (k : ℕ) (R : Type*) [Semiring R] :
    notDvdDistinctsSeries k R = PowerSeries.mk fun n ↦ ((notDvdDistincts k n).card : R) :=
  rfl

/-- Coefficient extraction for `Nat.Partition.notDvdDistinctsSeries`. -/
@[simp, grind =]
lemma coeff_notDvdDistinctsSeries (k : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (notDvdDistinctsSeries k R).coeff n = ((notDvdDistincts k n).card : R) :=
  PowerSeries.coeff_mk n _

/-- Constant coefficient of `Nat.Partition.notDvdDistinctsSeries`. -/
@[simp]
lemma constantCoeff_notDvdDistinctsSeries (k : ℕ) (R : Type*) [Semiring R] :
    (notDvdDistinctsSeries k R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_notDvdDistinctsSeries,
    show notDvdDistincts k 0 = {default} by
      ext p; simp [Subsingleton.elim p default],
    Finset.card_singleton, Nat.cast_one]

/-- Coefficientwise homomorphism map of `Nat.Partition.notDvdDistinctsSeries`. -/
@[simp]
lemma map_notDvdDistinctsSeries (k : ℕ) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (notDvdDistinctsSeries k R) = notDvdDistinctsSeries k S :=
  PowerSeries.ext fun _ ↦ by simp

/-! ### Decomposition, Cauchy Convolution, and Generating-Series Identities -/

/-- Canonical bijection splitting an almost `k`-regular overpartition `(p, S)` of `n` into the
distinct partition formed by `S` (whose parts are not divisible by `k` and sum to `m ≤ n`) and
the remaining unrestricted partition `p.parts - S.val` of `n - m`. -/
def almostRegularOverpartitionsEquiv (k n : ℕ) :
    {x // x ∈ almostRegularOverpartitions k n} ≃
      Σ m : Fin (n + 1), {d // d ∈ notDvdDistincts k m.val} × Nat.Partition (n - m.val) where
  toFun x :=
    have hx := mem_almostRegularOverpartitions.mp x.property
    have hS : x.val.2 ⊆ x.val.1.parts.toFinset := isOverpartition_iff.mp hx.1
    have hle : x.val.2.val ≤ x.val.1.parts :=
      (Multiset.le_iff_subset x.val.2.nodup).mpr fun _ ha ↦ Multiset.mem_toFinset.mp (hS ha)
    have hsum_le : x.val.2.val.sum ≤ n := by
      have hadd := Multiset.sum_add (x.val.1.parts - x.val.2.val) x.val.2.val
      rw [Multiset.sub_add_cancel hle, x.val.1.parts_sum] at hadd
      omega
    let m : Fin (n + 1) := ⟨x.val.2.val.sum, Nat.lt_succ_of_le hsum_le⟩
    let d : Nat.Partition m.val :=
      ⟨x.val.2.val, fun hi ↦ x.val.1.parts_pos (Multiset.mem_toFinset.mp (hS hi)), rfl⟩
    let q : Nat.Partition (n - m.val) :=
      ⟨x.val.1.parts - x.val.2.val,
        fun hi ↦ x.val.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi),
        by change (x.val.1.parts - x.val.2.val).sum = n - x.val.2.val.sum
           have hadd := Multiset.sum_add (x.val.1.parts - x.val.2.val) x.val.2.val
           rw [Multiset.sub_add_cancel hle, x.val.1.parts_sum] at hadd
           omega⟩
    ⟨m, ⟨d, mem_notDvdDistincts.mpr ⟨fun a ha ↦ hx.2 a ha, x.val.2.nodup⟩⟩, q⟩
  invFun y :=
    have hm : y.1.val ≤ n := Nat.lt_succ_iff.mp y.1.isLt
    have hd := mem_notDvdDistincts.mp y.2.1.property
    let p : Nat.Partition n :=
      ⟨y.2.1.val.parts + y.2.2.parts,
        fun hi ↦ (Multiset.mem_add.mp hi).elim y.2.1.val.parts_pos y.2.2.parts_pos,
        by rw [Multiset.sum_add, y.2.1.val.parts_sum, y.2.2.parts_sum, Nat.add_sub_of_le hm]⟩
    ⟨(p, y.2.1.val.parts.toFinset), mem_almostRegularOverpartitions.mpr ⟨by
      rw [isOverpartition_iff]
      intro a ha; rw [Multiset.mem_toFinset] at ha ⊢; exact Multiset.mem_add.mpr (Or.inl ha),
      fun a ha ↦ hd.1 a (Multiset.mem_toFinset.mp ha)⟩⟩
  left_inv x := by
    obtain ⟨⟨p, S⟩, hx⟩ := x
    have hS : S ⊆ p.parts.toFinset :=
      isOverpartition_iff.mp (mem_almostRegularOverpartitions.mp hx).1
    have hle : S.val ≤ p.parts :=
      (Multiset.le_iff_subset S.nodup).mpr fun _ ha ↦ Multiset.mem_toFinset.mp (hS ha)
    refine Subtype.ext (Prod.ext (Partition.ext ?_) ?_)
    · dsimp; rw [add_comm, Multiset.sub_add_cancel hle]
    · dsimp; ext a; simp
  right_inv y := by
    obtain ⟨m, ⟨d, hd⟩, q⟩ := y
    have hnodup : d.parts.Nodup := (mem_notDvdDistincts.mp hd).2
    have hdedup : d.parts.dedup = d.parts := Multiset.dedup_eq_self.mpr hnodup
    refine sigma_sub_left_ext (Fin.ext ?_) ?_ ?_
    · dsimp; rw [hdedup, d.parts_sum]
    · dsimp; exact hdedup
    · dsimp; rw [hdedup, add_tsub_cancel_left]

@[simp]
theorem almostRegularOverpartitionsEquiv_apply_fst_val (k n : ℕ)
    (x : {x // x ∈ almostRegularOverpartitions k n}) :
    (almostRegularOverpartitionsEquiv k n x).1.val = x.val.2.sum id := by
  dsimp [almostRegularOverpartitionsEquiv]
  change x.val.2.val.sum = (x.val.2.val.map id).sum
  rw [Multiset.map_id]

@[simp]
theorem almostRegularOverpartitionsEquiv_apply_snd_fst_parts (k n : ℕ)
    (x : {x // x ∈ almostRegularOverpartitions k n}) :
    (almostRegularOverpartitionsEquiv k n x).2.1.val.parts = x.val.2.val := by
  dsimp [almostRegularOverpartitionsEquiv]

@[simp]
theorem almostRegularOverpartitionsEquiv_apply_snd_snd_parts (k n : ℕ)
    (x : {x // x ∈ almostRegularOverpartitions k n}) :
    (almostRegularOverpartitionsEquiv k n x).2.2.parts = x.val.1.parts - x.val.2.val := by
  dsimp [almostRegularOverpartitionsEquiv]

@[simp]
theorem almostRegularOverpartitionsEquiv_symm_apply_fst_parts (k n : ℕ)
    (y : Σ m : Fin (n + 1), {d // d ∈ notDvdDistincts k m.val} × Nat.Partition (n - m.val)) :
    ((almostRegularOverpartitionsEquiv k n).symm y).val.1.parts =
      y.2.1.val.parts + y.2.2.parts := by
  dsimp [almostRegularOverpartitionsEquiv]

@[simp]
theorem almostRegularOverpartitionsEquiv_symm_apply_snd (k n : ℕ)
    (y : Σ m : Fin (n + 1), {d // d ∈ notDvdDistincts k m.val} × Nat.Partition (n - m.val)) :
    ((almostRegularOverpartitionsEquiv k n).symm y).val.2 = y.2.1.val.parts.toFinset := by
  dsimp [almostRegularOverpartitionsEquiv]

/-- Cauchy convolution formula for `\overline{B}_k(n)` in antidiagonal form. -/
theorem almostRegularOverpartitionCount_eq_sum_antidiagonal (k n : ℕ) :
    almostRegularOverpartitionCount k n =
      ∑ x ∈ Finset.antidiagonal n,
        (notDvdDistincts k x.1).card * Fintype.card (Nat.Partition x.2) := by
  rw [almostRegularOverpartitionCount_def, ← Fintype.card_coe,
    Fintype.card_congr (almostRegularOverpartitionsEquiv k n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  rw [Fin.sum_univ_eq_sum_range
      (fun m ↦ (notDvdDistincts k m).card * Fintype.card (Nat.Partition (n - m))) (n + 1),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (notDvdDistincts k a).card * Fintype.card (Nat.Partition b))]

/-- Fiberwise formula expressing `\overline{B}_k(n)` as
`∑ p, 2 ^ (p.parts.toFinset.filter (¬ k ∣ ·)).card`. -/
theorem almostRegularOverpartitionCount_eq_sum_two_pow (k n : ℕ) :
    almostRegularOverpartitionCount k n =
      ∑ p : Nat.Partition n, 2 ^ (p.parts.toFinset.filter fun a ↦ ¬ (k ∣ a)).card := by
  let F : Finset (Nat.Partition n × Finset ℕ) :=
    ((Finset.univ : Finset (Nat.Partition n)).sigma fun p ↦
      (p.parts.toFinset.filter fun a ↦ ¬ (k ∣ a)).powerset).map
      ⟨fun x ↦ (x.1, x.2), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl⟩
  have hEq : almostRegularOverpartitions k n = F := by
    ext ⟨p, S⟩
    simp only [mem_almostRegularOverpartitions, isAlmostRegularOverpartition_iff,
      isOverpartition_iff, F, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hS1, hS2⟩; exact ⟨⟨p, S⟩, fun a ha ↦ Finset.mem_filter.mpr ⟨hS1 ha, hS2 a ha⟩, rfl⟩
    · rintro ⟨⟨p', S'⟩, hmem, hmk⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
      exact ⟨fun a ha ↦ (Finset.mem_filter.mp (hmem ha)).1,
        fun a ha ↦ (Finset.mem_filter.mp (hmem ha)).2⟩
  rw [almostRegularOverpartitionCount_def, hEq, Finset.card_map, Finset.card_sigma]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.card_powerset _

/-- Cauchy-convolution factorization
`almostRegularOverpartitionSeries k R = notDvdDistinctsSeries k R * partitionSeries R`
over any semiring `R`. -/
theorem almostRegularOverpartitionSeries_eq_notDvdDistinctsSeries_mul_partitionSeries
    (k : ℕ) (R : Type*) [Semiring R] :
    almostRegularOverpartitionSeries k R = notDvdDistinctsSeries k R * partitionSeries R := by
  ext n
  rw [coeff_almostRegularOverpartitionSeries, PowerSeries.coeff_mul,
    almostRegularOverpartitionCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_notDvdDistinctsSeries, coeff_partitionSeries]

private theorem mem_notDvdDistincts_iff_forall_toFinset {k n : ℕ} {p : Nat.Partition n} :
    p ∈ notDvdDistincts k n ↔ ∀ i ∈ p.parts.toFinset, ¬ (k ∣ i) ∧ p.parts.count i = 1 := by
  simp only [mem_notDvdDistincts, Multiset.mem_toFinset, Multiset.nodup_iff_count_le_one]
  refine ⟨fun ⟨hk, hd⟩ i hi ↦ ⟨hk i hi, ?_⟩, fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i ↦ ?_⟩⟩
  · have hge := Multiset.one_le_count_iff_mem.mpr hi; have hle := hd i; omega
  · by_cases hi : i ∈ p.parts
    · exact (h i hi).2.le
    · exact (Multiset.count_eq_zero_of_notMem hi).le.trans (Nat.zero_le 1)

private theorem hasProd_notDvdDistinctsSeries (k : ℕ) (R : Type*) [CommSemiring R]
    [TopologicalSpace R] :
    HasProd (fun i : ℕ ↦ if ¬ (k ∣ i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1)
      (notDvdDistinctsSeries k R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let w : ℕ → ℕ → R := fun i c ↦ if ¬ (k ∣ i) ∧ c = 1 then 1 else 0
  have hgf : HasProd (fun i : ℕ ↦ if ¬ (k ∣ i + 1) then (1 + X ^ (i + 1) : R⟦X⟧) else 1)
      (notDvdDistinctsSeries k R) := by
    convert hasProd_genFun w using 1
    · ext1 i; by_cases hi : ¬ (k ∣ i + 1)
      · rw [ite_eq_left hi, tsum_eq_single 0 fun j hj ↦ by simp [w, hj]]
        simp [w, hi]
      · rw [ite_eq_right hi]
        simp [w, hi]
    · ext n; rw [coeff_notDvdDistinctsSeries, coeff_genFun]
      simp_rw [Finsupp.prod, Multiset.toFinsupp_support, Multiset.toFinsupp_apply, w,
        Finset.prod_boole, ← mem_notDvdDistincts_iff_forall_toFinset]
      rw [Finset.sum_boole]
      congr 2; ext p; simp
  exact eventually_coeff_of_hasProd_discrete hgf d

/-- Product relation
`notDvdDistinctsSeries k R * expand k hk (distinctsSeries R) = distinctsSeries R`
for `k ≠ 0` over any commutative ring `R`. -/
theorem notDvdDistinctsSeries_mul_expand_distinctsSeries {k : ℕ} (hk : k ≠ 0) (R : Type*)
    [CommRing R] :
    notDvdDistinctsSeries k R * expand k hk (distinctsSeries R) = distinctsSeries R := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  let e : ℕ → ℕ := fun n ↦ k * (n + 1) - 1
  have he_inj : Function.Injective e := fun a b hab ↦ by
    have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk
    have ha1 : 1 ≤ k * (a + 1) := by nlinarith
    have hb1 : 1 ≤ k * (b + 1) := by nlinarith
    have hmul : k * (a + 1) = k * (b + 1) := by dsimp [e] at hab; omega
    exact Nat.succ_injective (Nat.mul_left_cancel hpos hmul)
  have he_range : ∀ i : ℕ, i ∈ Set.range e ↔ k ∣ i + 1 := fun i ↦ by
    refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
    · have : 1 ≤ k * (n + 1) := by have := Nat.pos_of_ne_zero hk; nlinarith
      dsimp [e] at hn; omega
    · rcases m with _ | n
      · omega
      · exact ⟨n, by dsimp [e]; omega⟩
  have hexp_sub : HasProd (fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (k * (n + 1))))
      (expand k hk (distinctsSeries R)) :=
    (PowerSeries.hasProd_expand_comp (hasProd_distinctsSeries R) k hk).congr_fun fun n ↦ by
      simp [← pow_mul]
  have hexp_full : HasProd (fun i : ℕ ↦ if k ∣ i + 1 then (1 + (X : R⟦X⟧) ^ (i + 1)) else 1)
      (expand k hk (distinctsSeries R)) := by
    refine (he_inj.hasProd_iff fun i hi ↦ ?_).mp (hexp_sub.congr_fun fun n ↦ ?_)
    · rw [ite_eq_right ((he_range i).not.mp hi)]
    · have hd : k ∣ e n + 1 := (he_range (e n)).mp ⟨n, rfl⟩
      have : 1 ≤ k * (n + 1) := by have := Nat.pos_of_ne_zero hk; nlinarith
      dsimp only [Function.comp_apply]
      rw [ite_eq_left hd, show e n + 1 = k * (n + 1) by dsimp [e]; omega]
  have hmul := (hasProd_notDvdDistinctsSeries k R).mul hexp_full
  refine hmul.unique ((hasProd_distinctsSeries R).congr_fun fun i ↦ ?_)
  by_cases hi : k ∣ i + 1 <;> simp [hi]

/-- Generating-series relation
`almostRegularOverpartitionSeries k R * expand k hk (distinctsSeries R) = overpartitionSeries R`
for `k ≠ 0` over any commutative ring `R`. -/
theorem almostRegularOverpartitionSeries_mul_expand_distinctsSeries {k : ℕ} (hk : k ≠ 0)
    (R : Type*) [CommRing R] :
    almostRegularOverpartitionSeries k R * expand k hk (distinctsSeries R) =
      overpartitionSeries R := by
  rw [almostRegularOverpartitionSeries_eq_notDvdDistinctsSeries_mul_partitionSeries,
    mul_right_comm, notDvdDistinctsSeries_mul_expand_distinctsSeries hk R,
    ← overpartitionSeries_eq_distinctsSeries_mul_partitionSeries]

/-- Denominator-free pentagonal bridge for almost `k`-regular overpartitions (`k ≠ 0`) over any
commutative ring `R`. -/
theorem almostRegularOverpartitionSeries_mul_pentagonal_bridge {k : ℕ} (hk : k ≠ 0) (R : Type*)
    [CommRing R] :
    almostRegularOverpartitionSeries k R * pentagonalSeries R ^ 2 *
        expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand k hk (pentagonalSeries R) := by
  have hexp : expand k hk (distinctsSeries R) * expand k hk (pentagonalSeries R) =
      expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries R) := by
    rw [← map_mul, distinctsSeries_mul_pentagonalSeries,
      ← PowerSeries.expand_mul k hk 2 (NeZero.ne 2), expand_mul_comm hk (NeZero.ne 2)]
  calc almostRegularOverpartitionSeries k R * pentagonalSeries R ^ 2 *
        expand (2 * k) (mul_ne_zero (NeZero.ne 2) hk) (pentagonalSeries R)
      = (almostRegularOverpartitionSeries k R * expand k hk (distinctsSeries R)) *
          pentagonalSeries R ^ 2 * expand k hk (pentagonalSeries R) := by
        rw [← hexp]; ring
    _ = (overpartitionSeries R * pentagonalSeries R ^ 2) * expand k hk (pentagonalSeries R) := by
        rw [almostRegularOverpartitionSeries_mul_expand_distinctsSeries hk R]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand k hk (pentagonalSeries R) := by
        rw [overpartitionSeries_mul_pentagonalSeries_sq]

/-- Specialization at `k = 3`:
`almostRegularOverpartitionSeries 3 R * expand 6 _ (pentagonalSeries R) =
overpartitionSeries R * expand 3 _ (pentagonalSeries R)`. -/
theorem almostRegularOverpartitionSeries_three_mul_expand_six (R : Type*) [CommRing R] :
    almostRegularOverpartitionSeries 3 R * expand 6 (NeZero.ne 6) (pentagonalSeries R) =
      overpartitionSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
  have h6 : expand 3 (NeZero.ne 3) (distinctsSeries R) *
      expand 3 (NeZero.ne 3) (pentagonalSeries R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) := by
    rw [← map_mul, distinctsSeries_mul_pentagonalSeries,
      ← PowerSeries.expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2)]
  calc almostRegularOverpartitionSeries 3 R * expand 6 (NeZero.ne 6) (pentagonalSeries R)
      = (almostRegularOverpartitionSeries 3 R * expand 3 (NeZero.ne 3) (distinctsSeries R)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
        rw [← h6]; ring
    _ = overpartitionSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R) := by
        rw [almostRegularOverpartitionSeries_mul_expand_distinctsSeries (NeZero.ne 3) R]

/-! ### Small Values and Non-Vacuity Witnesses -/

/-- Exact evaluation `\overline{B}_3(1) = 2`. -/
theorem almostRegularOverpartitionCount_three_one :
    almostRegularOverpartitionCount 3 1 = 2 := by
  rw [almostRegularOverpartitionCount_eq_sum_two_pow, Fintype.sum_unique]
  simp only [partition_one_parts, Multiset.toFinset_singleton]
  decide

/-- Exact evaluation `\overline{B}_3(2) = 4`. -/
theorem almostRegularOverpartitionCount_three_two :
    almostRegularOverpartitionCount 3 2 = 4 := by
  rw [almostRegularOverpartitionCount_eq_sum_two_pow, sum_filter_two_pow_eq_sum_image_sort,
    image_sort_parts_two]
  decide

/-- Exact evaluation `\overline{B}_3(3) = 7`. -/
theorem almostRegularOverpartitionCount_three_three :
    almostRegularOverpartitionCount 3 3 = 7 := by
  rw [almostRegularOverpartitionCount_eq_sum_two_pow, sum_filter_two_pow_eq_sum_image_sort,
    image_sort_parts_three]
  decide

/-- Non-vacuity and non-tautology witness for `IsAlmostRegularOverpartition 3` at `n = 3`. -/
theorem exists_isAlmostRegularOverpartition_and_not_three :
    (∃ p : Nat.Partition 3, ∃ S : Finset ℕ, IsAlmostRegularOverpartition 3 p S) ∧
      (∃ p : Nat.Partition 3, ∃ S : Finset ℕ, ¬ IsAlmostRegularOverpartition 3 p S) := by
  refine ⟨⟨ofList 3 [2, 1] (by decide) rfl, {2, 1}, ?_⟩, ⟨indiscrete 3, {3}, ?_⟩⟩
  · rw [isAlmostRegularOverpartition_iff, isOverpartition_iff]
    refine ⟨?_, by decide⟩
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simp [ofList]
  · simp [isAlmostRegularOverpartition_iff]

/-! ### Gauss Reciprocity and Ballantine--Merca Congruences -/

/-- Reciprocity `\overline{P}(X) \varphi(-X) = 1` over every commutative ring `R`. -/
theorem overpartitionSeries_mul_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    overpartitionSeries R * rescale (-1) (ramanujanPhi R) = 1 := by
  let _ : TopologicalSpace R := ⊥; have _ : DiscreteTopology R := ⟨rfl⟩
  refine (PowerSeries.isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul_right_cancel ?_
  rw [one_mul, mul_assoc, PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod, mul_assoc,
    ← sq, ← mul_pow, PowerSeries.tprod_one_sub_odd_mul_expand_two,
    overpartitionSeries_mul_pentagonalSeries_sq]

private theorem almostRegularOverpartitionCount_three_mod_two_aux {r : ℕ} (hr0 : 0 < r)
    (hr3 : r < 3) (k : ℕ) : almostRegularOverpartitionCount 3 (3 * k + r) ≡ 0 [MOD 2] := by
  have hover : overpartitionSeries (ZMod 2) = 1 := by
    ext n
    rcases n with _ | m
    · simp
    · have h2 : 2 ∣ overpartitionCount (m + 1) :=
        even_iff_two_dvd.mp (even_overpartitionCount_of_pos (Nat.succ_pos m))
      simp [PowerSeries.coeff_one, (ZMod.natCast_eq_zero_iff _ 2).mpr h2]
  have hrel := almostRegularOverpartitionSeries_three_mul_expand_six (ZMod 2)
  rw [hover, one_mul, PowerSeries.expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2)] at hrel
  have hd := congrArg (dissect 3 r) hrel
  rw [PowerSeries.dissect_mul_expand (NeZero.ne 3) hr3,
    PowerSeries.dissect_expand_of_pos_of_lt (NeZero.ne 3) hr0 hr3] at hd
  have hzero : dissect 3 r (almostRegularOverpartitionSeries 3 (ZMod 2)) = 0 := by
    have hmul := congrArg (· * expand 2 (NeZero.ne 2) (partitionSeries (ZMod 2))) hd
    rwa [zero_mul, mul_assoc, ← map_mul, pentagonalSeries_mul_partitionSeries, map_one,
      mul_one] at hmul
  have hcoeff := congrArg (PowerSeries.coeff k) hzero
  rw [PowerSeries.coeff_dissect, coeff_almostRegularOverpartitionSeries, map_zero,
    ← Nat.cast_zero] at hcoeff
  exact (ZMod.natCast_eq_natCast_iff _ 0 2).mp hcoeff

/-- **Ballantine--Merca parity congruences**: `\overline{B}_3(3k + 1) ≡ 0 (mod 2)` and
`\overline{B}_3(3k + 2) ≡ 0 (mod 2)` for every `k : ℕ`. -/
theorem almostRegularOverpartitionCount_three_mod_two (k : ℕ) :
    almostRegularOverpartitionCount 3 (3 * k + 1) ≡ 0 [MOD 2] ∧
      almostRegularOverpartitionCount 3 (3 * k + 2) ≡ 0 [MOD 2] :=
  ⟨almostRegularOverpartitionCount_three_mod_two_aux (by decide) (by decide) k,
    almostRegularOverpartitionCount_three_mod_two_aux (by decide) (by decide) k⟩

/-- **Ballantine--Merca mod-`4` congruence**: `\overline{B}_3(3k + 2) ≡ 0 (mod 4)` for every
`k : ℕ`. -/
theorem almostRegularOverpartitionCount_three_mod_four (k : ℕ) :
    almostRegularOverpartitionCount 3 (3 * k + 2) ≡ 0 [MOD 4] := by
  let S : (ZMod 4)⟦X⟧ :=
    PowerSeries.mk fun n ↦ if n = 0 then 0 else if Nat.sqrt n ^ 2 = n then (1 : ZMod 4) else 0
  have hphi : rescale (-1) (ramanujanPhi (ZMod 4)) = 1 + (2 : ZMod 4) • S := by
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_ramanujanPhi, map_add, PowerSeries.coeff_one,
      map_smul, PowerSeries.coeff_mk]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [hn0, ↓reduceIte, zero_add]
      by_cases hsq : Nat.sqrt n ^ 2 = n
      · simp only [hsq, ↓reduceIte, smul_eq_mul, mul_one]
        rcases Nat.even_or_odd n with h | h
        · rw [h.neg_one_pow, one_mul]
        · rw [h.neg_one_pow]; decide
      · simp [hsq]
  have hinv : (1 + (2 : ZMod 4) • S) * (1 - (2 : ZMod 4) • S) = 1 := by
    have hsq : ((2 : ZMod 4) • S) ^ 2 = 0 := by
      rw [PowerSeries.smul_eq_C_mul, mul_pow, ← map_pow, show (2 : ZMod 4) ^ 2 = 0 from rfl,
        map_zero, zero_mul]
    calc (1 + (2 : ZMod 4) • S) * (1 - (2 : ZMod 4) • S)
        = 1 - ((2 : ZMod 4) • S) ^ 2 := by ring
      _ = 1 := by rw [hsq, sub_zero]
  have hdisS : dissect 3 2 S = 0 := by
    ext n
    rw [PowerSeries.coeff_dissect, map_zero, PowerSeries.coeff_mk]
    have hnsq : Nat.sqrt (3 * n + 2) ^ 2 ≠ 3 * n + 2 := by
      intro h
      have hmod := congrArg (· % 3) h
      rw [Nat.pow_mod, Nat.mul_add_mod] at hmod
      have hm := Nat.mod_lt (Nat.sqrt (3 * n + 2)) (by decide : 0 < 3)
      interval_cases Nat.sqrt (3 * n + 2) % 3 <;> contradiction
    simp [hnsq]
  have heq : almostRegularOverpartitionSeries 3 (ZMod 4) *
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4))) =
      (1 - (2 : ZMod 4) • S) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) := by
    calc almostRegularOverpartitionSeries 3 (ZMod 4) *
          expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 4)))
        = (almostRegularOverpartitionSeries 3 (ZMod 4) *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 4))) *
            (rescale (-1) (ramanujanPhi (ZMod 4)) * (1 - (2 : ZMod 4) • S)) := by
          rw [hphi, hinv, mul_one, PowerSeries.expand_mul 3 (NeZero.ne 3) 2 (NeZero.ne 2)]
      _ = (overpartitionSeries (ZMod 4) * rescale (-1) (ramanujanPhi (ZMod 4))) *
            (1 - (2 : ZMod 4) • S) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) := by
          rw [almostRegularOverpartitionSeries_three_mul_expand_six]; ring
      _ = (1 - (2 : ZMod 4) • S) * expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 4)) := by
          rw [overpartitionSeries_mul_rescale_neg_one_ramanujanPhi, one_mul]
  have hd := congrArg (dissect 3 2) heq
  rw [PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide),
    PowerSeries.dissect_mul_expand (NeZero.ne 3) (by decide),
    PowerSeries.dissect_sub, PowerSeries.dissect_one_of_pos 3 (by decide),
    PowerSeries.dissect_smul, hdisS, smul_zero, sub_zero, zero_mul] at hd
  have hzero : dissect 3 2 (almostRegularOverpartitionSeries 3 (ZMod 4)) = 0 := by
    have hmul := congrArg (· * expand 2 (NeZero.ne 2) (partitionSeries (ZMod 4))) hd
    rwa [zero_mul, mul_assoc, ← map_mul, pentagonalSeries_mul_partitionSeries, map_one,
      mul_one] at hmul
  have hcoeff := congrArg (PowerSeries.coeff k) hzero
  rw [PowerSeries.coeff_dissect, coeff_almostRegularOverpartitionSeries, map_zero,
    ← Nat.cast_zero] at hcoeff
  exact (ZMod.natCast_eq_natCast_iff _ 0 4).mp hcoeff

end Nat.Partition

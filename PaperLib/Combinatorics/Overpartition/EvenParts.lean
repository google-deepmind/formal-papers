module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.Partition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.PowerSeries.Expand

import PaperLib.Combinatorics.Overpartition.GeneratingSeries
import PaperLib.Combinatorics.Overpartition.Regular
import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

/-!
# Integer Partitions into Even Parts

Enumerative foundations, halving bijection, ordinary generating formal power series, infinite
product representation, and analytic unit-disc generating-function evaluation for integer
partitions into even parts (`Nat.Partition.evenParts`) on `Nat.Partition`.

## Main declarations

- `Nat.Partition.evenParts`, `Nat.Partition.evenParts_def`, `Nat.Partition.mem_evenParts`:
  the finite set of partitions of `n` into even parts and its membership characterization.
- `Nat.Partition.evenPartitionCount`, `Nat.Partition.evenPartitionCount_def`,
  `Nat.Partition.evenPartitionCount_zero`, `Nat.Partition.evenPartitionCount_of_odd`:
  the counting function of partitions into even parts, its evaluation at `0`, and vanishing at odd
  integers.
- `Nat.Partition.evenPartsEquiv`, `Nat.Partition.evenPartsEquiv_apply_parts`,
  `Nat.Partition.evenPartsEquiv_symm_apply_parts`, `Nat.Partition.evenPartitionCount_two_mul`:
  the canonical halving equivalence `{p // p ∈ evenParts (2 * m)} ≃ Nat.Partition m` and the
  identity `evenPartitionCount (2 * m) = Fintype.card (Nat.Partition m)`.
- `Nat.Partition.evenPartitionSeries`, `Nat.Partition.evenPartitionSeries_def`,
  `Nat.Partition.coeff_evenPartitionSeries`, `Nat.Partition.constantCoeff_evenPartitionSeries`,
  `Nat.Partition.map_evenPartitionSeries`,
  `Nat.Partition.evenPartitionSeries_eq_expand_two_partitionSeries`:
  the ordinary generating series in `R⟦X⟧` and its `2`-expansion identity in terms of
  `Nat.Partition.partitionSeries`.
- `Nat.Partition.hasProd_evenPartitionSeries`, `Nat.Partition.evenPartitionSeries_eq_tprod`:
  infinite product representation $\prod_{n \ge 0} (1 - X^{2(n + 1)})^{-1}$ in
  `PowerSeries.WithPiTopology`.
- `Nat.Partition.summable_norm_evenPartitionCount_mul_pow`,
  `Nat.Partition.hasSum_evenPartitionSeries_eval`,
  `Nat.Partition.tsum_evenPartitionCount_eq_one_div_qPochhammerInf`:
  absolute convergence and analytic evaluation $(q^2; q^2)_\infty^{-1}$ on `‖q‖ < 1` over any
  complete normed field.
- `Nat.Partition.evenPartitionCount_one`, `Nat.Partition.evenPartitionCount_two`,
  `Nat.Partition.evenPartitionCount_four`, `Nat.Partition.exists_mem_evenParts_and_not_two`:
  small exact evaluations and explicit membership and non-membership examples at `n = 2`.

## References

* Sabi Biswas, Nipen Saikia, *Some restricted partition functions in terms of 2-adic valuation*,
  arXiv:2410.20064 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Nat.Partition

open Filter
open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology Topology

/-! ### Private Helpers -/

private theorem card_eq_one_zero (s : Finset (Nat.Partition 0)) (h : default ∈ s) : s.card = 1 := by
  rw [show s = {default} by ext p; simp [Subsingleton.elim p default, h], Finset.card_singleton]

private theorem even_sum_of_forall_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) : Even s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private theorem map_two_mul_div_two_of_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).map (2 * ·) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  obtain ⟨k, rfl⟩ := h a ha
  dsimp
  omega

private theorem map_div_two_map_two_mul (q : Multiset ℕ) : (q.map (2 * ·)).map (· / 2) = q := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id q]
  refine Multiset.map_congr rfl fun b _ ↦ ?_
  dsimp
  omega

private theorem sum_map_div_two_of_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).sum = s.sum / 2 := by
  have h1 : (Multiset.map (fun i ↦ 2 * i) (s.map (· / 2))).sum =
      2 * (Multiset.map (fun i ↦ i) (s.map (· / 2))).sum := Multiset.sum_map_mul_left
  rw [Multiset.map_id', map_two_mul_div_two_of_even h] at h1
  omega

private theorem hasProd_of_eventually_coeff_eq {R : Type*} [CommSemiring R] [TopologicalSpace R]
    {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : ∀ d : ℕ, ∀ᶠ s : Finset ℕ in atTop, (∏ i ∈ s, f i).coeff d = g.coeff d) :
    HasProd f g := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun d ↦ tendsto_nhds_of_eventually_eq (h d)

private theorem eventually_coeff_of_hasProd_discrete {R : Type*} [CommSemiring R]
    [TopologicalSpace R] [DiscreteTopology R] {f : ℕ → R⟦X⟧} {g : R⟦X⟧}
    (h : HasProd f g) (d : ℕ) :
    ∀ᶠ s : Finset ℕ in atTop, (∏ i ∈ s, f i).coeff d = g.coeff d := by
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at h
  have hd := h d
  rwa [nhds_discrete, tendsto_pure] at hd

private theorem eq_ringInverse_of_mul_eq_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (h : a * b = 1) : Ring.inverse b = a := by
  have hb : IsUnit b := .of_mul_eq_one_right a h
  calc Ring.inverse b = (a * b) * Ring.inverse b := by rw [h, one_mul]
    _ = a * (b * Ring.inverse b) := mul_assoc a b _
    _ = a := by rw [Ring.mul_inverse_cancel b hb, mul_one]

private theorem hasProd_partitionSeries_discrete (R : Type*) [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - PowerSeries.X ^ (n + 1) : R⟦X⟧))
      (partitionSeries R) :=
  (hasProd_partitionSeries R).congr_fun fun n ↦ by
    simpa only [pow_mul] using
      eq_ringInverse_of_mul_eq_one (R := R)
        (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero
          (f := (PowerSeries.X : R⟦X⟧) ^ (n + 1)) (by simp))

private def ofList (n : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    Nat.Partition n where
  parts := l
  parts_pos ha := hl _ (Multiset.mem_coe.mp ha)
  parts_sum := (Multiset.sum_coe l).trans hs

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem image_sort_parts_two :
    (Finset.univ : Finset (Nat.Partition 2)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
      {[2], [1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, rfl⟩
    have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
    have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦ p.parts_pos (by simpa using hx)
    have hsum : (p.parts.sort (· ≥ ·)).sum = 2 := sum_sort_parts p
    generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp_all <;> omega
  · rintro (rfl | rfl) <;> exact ⟨ofList 2 _ (by decide) rfl, sort_coe_of_pairwise (by decide)⟩

/-! ### Partitions into Even Parts and Halving Equivalence -/

/-- The finite set of partitions of `n` into even parts. -/
@[expose] def evenParts (n : ℕ) : Finset (Nat.Partition n) :=
  restricted n Even

/-- Definitional unfolding of `Nat.Partition.evenParts`. -/
theorem evenParts_def (n : ℕ) : evenParts n = restricted n Even :=
  rfl

/-- A partition `p` of `n` belongs to `evenParts n` if and only if all of its parts are even. -/
@[simp]
theorem mem_evenParts {n : ℕ} {p : Nat.Partition n} :
    p ∈ evenParts n ↔ ∀ a ∈ p.parts, Even a := by
  simp [evenParts_def, restricted]

/-- The counting function of partitions of `n` into even parts. -/
@[expose] def evenPartitionCount (n : ℕ) : ℕ :=
  (evenParts n).card

/-- Definitional unfolding of `Nat.Partition.evenPartitionCount`. -/
theorem evenPartitionCount_def (n : ℕ) :
    evenPartitionCount n = (evenParts n).card :=
  rfl

/-- The empty partition is the unique partition of `0` into even parts. -/
@[simp]
theorem evenPartitionCount_zero : evenPartitionCount 0 = 1 := by
  rw [evenPartitionCount_def, card_eq_one_zero _ (by simp)]

/-- No odd integer admits a partition into even parts. -/
theorem evenPartitionCount_of_odd {n : ℕ} (hn : Odd n) :
    evenPartitionCount n = 0 := by
  rw [evenPartitionCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hev : Even p.parts.sum := even_sum_of_forall_even (mem_evenParts.mp hp)
  rw [p.parts_sum] at hev
  exact (Nat.not_even_iff_odd.mpr hn) hev

/-- Canonical bijection between partitions of `2 * m` into even parts and unrestricted partitions
of `m`, obtained by halving and doubling parts. -/
def evenPartsEquiv (m : ℕ) : {p // p ∈ evenParts (2 * m)} ≃ Nat.Partition m where
  toFun x :=
    have hx : ∀ a ∈ x.val.parts, Even a := mem_evenParts.mp x.property
    { parts := x.val.parts.map (· / 2)
      parts_pos := fun ha ↦ by
        obtain ⟨a, ha_mem, rfl⟩ := Multiset.mem_map.mp ha
        have hpos := x.val.parts_pos ha_mem
        obtain ⟨k, rfl⟩ := hx a ha_mem
        omega
      parts_sum := by
        rw [sum_map_div_two_of_even hx, x.val.parts_sum]
        omega }
  invFun q :=
    ⟨{ parts := q.parts.map (2 * ·)
       parts_pos := fun ha ↦ by
         obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
         have hpos := q.parts_pos hb
         omega
       parts_sum := by
         have h1 : (Multiset.map (fun i ↦ 2 * i) q.parts).sum =
             2 * (Multiset.map (fun i ↦ i) q.parts).sum := Multiset.sum_map_mul_left
         rw [Multiset.map_id', q.parts_sum] at h1
         exact h1 },
     mem_evenParts.mpr fun a ha ↦ by
       obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
       exact even_two_mul b⟩
  left_inv x := Subtype.ext (Partition.ext (map_two_mul_div_two_of_even
      (mem_evenParts.mp x.property)))
  right_inv q := Partition.ext (map_div_two_map_two_mul q.parts)

/-- Halving the parts of a partition in `evenParts (2 * m)` gives the parts of its image under
`evenPartsEquiv m`. -/
@[simp]
theorem evenPartsEquiv_apply_parts (m : ℕ) (x : {p // p ∈ evenParts (2 * m)}) :
    (evenPartsEquiv m x).parts = x.val.parts.map (· / 2) := by
  dsimp [evenPartsEquiv]

/-- Doubling the parts of a partition `q : Nat.Partition m` gives the parts of
`(evenPartsEquiv m).symm q`. -/
@[simp]
theorem evenPartsEquiv_symm_apply_parts (m : ℕ) (q : Nat.Partition m) :
    ((evenPartsEquiv m).symm q).val.parts = q.parts.map (2 * ·) := by
  dsimp [evenPartsEquiv]

/-- The number of partitions of `2 * m` into even parts equals the unrestricted partition
number `p(m)`. -/
theorem evenPartitionCount_two_mul (m : ℕ) :
    evenPartitionCount (2 * m) = Fintype.card (Nat.Partition m) := by
  rw [evenPartitionCount_def, ← Fintype.card_coe, Fintype.card_congr (evenPartsEquiv m)]

/-! ### Generating Series and Infinite Product -/

/-- Ordinary generating formal power series
$\sum_{n \ge 0} p_{\mathrm{even}}(n) X^n \in R\llbracket X \rrbracket$ of partitions into even
parts. -/
@[expose] noncomputable def evenPartitionSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (evenPartitionCount n : R)

/-- Definitional unfolding of `Nat.Partition.evenPartitionSeries`. -/
theorem evenPartitionSeries_def (R : Type*) [Semiring R] :
    evenPartitionSeries R = PowerSeries.mk fun n ↦ (evenPartitionCount n : R) :=
  rfl

/-- The `n`-th coefficient of `evenPartitionSeries R` is `evenPartitionCount n`. -/
@[simp, grind =]
theorem coeff_evenPartitionSeries (R : Type*) [Semiring R] (n : ℕ) :
    (evenPartitionSeries R).coeff n = (evenPartitionCount n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant term of `evenPartitionSeries R` is `1`. -/
@[simp]
theorem constantCoeff_evenPartitionSeries (R : Type*) [Semiring R] :
    (evenPartitionSeries R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

/-- Applying a semiring homomorphism `f : R →+* S` maps `evenPartitionSeries R` to
`evenPartitionSeries S`. -/
@[simp]
theorem map_evenPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (evenPartitionSeries R) = evenPartitionSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Generating-series identity `evenPartitionSeries R = expand 2 (NeZero.ne 2) (partitionSeries R)`
over any commutative ring `R`. -/
theorem evenPartitionSeries_eq_expand_two_partitionSeries (R : Type*) [CommRing R] :
    evenPartitionSeries R = PowerSeries.expand 2 (NeZero.ne 2) (partitionSeries R) := by
  ext n
  rw [coeff_evenPartitionSeries, PowerSeries.coeff_expand 2 (NeZero.ne 2) (partitionSeries R)]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [evenPartitionCount_two_mul, coeff_partitionSeries, Nat.mul_div_cancel_left _ Nat.two_pos]
  · rw [evenPartitionCount_of_odd (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h)),
      Nat.cast_zero]

/-- Infinite product representation
$\prod_{n \ge 0} (1 - X^{2(n + 1)})^{-1} = \sum_{n \ge 0} p_{\mathrm{even}}(n) X^n$ in
`PowerSeries.WithPiTopology` over any topological commutative ring `R`. -/
theorem hasProd_evenPartitionSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd (fun n : ℕ ↦ Ring.inverse (1 - PowerSeries.X ^ (2 * (n + 1)) : R⟦X⟧))
      (evenPartitionSeries R) := by
  refine hasProd_of_eventually_coeff_eq fun d ↦ ?_
  let _ : TopologicalSpace R := ⊥
  have hdisc : DiscreteTopology R := ⟨rfl⟩
  have hexp : HasProd (fun n : ℕ ↦ Ring.inverse (1 - PowerSeries.X ^ (2 * (n + 1)) : R⟦X⟧))
      (PowerSeries.expand 2 (NeZero.ne 2) (partitionSeries R)) := by
    refine (PowerSeries.hasProd_expand_comp (hasProd_partitionSeries_discrete R)
      2 (NeZero.ne 2)).congr_fun fun n ↦ eq_ringInverse_of_mul_eq_one (R := R) ?_
    have hu : IsUnit (1 - PowerSeries.X ^ (n + 1) : R⟦X⟧) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
    have h1 : PowerSeries.expand 2 (NeZero.ne 2)
        (Ring.inverse (1 - PowerSeries.X ^ (n + 1) : R⟦X⟧) * (1 - PowerSeries.X ^ (n + 1))) =
          1 := by
      rw [Ring.inverse_mul_cancel _ hu, map_one]
    simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul] using h1
  rw [← evenPartitionSeries_eq_expand_two_partitionSeries] at hexp
  exact eventually_coeff_of_hasProd_discrete hexp d

/-- Equality form `evenPartitionSeries R = ∏' n, Ring.inverse (1 - X^{2(n + 1)})` over a
Hausdorff topological commutative ring `R`. -/
theorem evenPartitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    evenPartitionSeries R = ∏' n : ℕ, Ring.inverse (1 - PowerSeries.X ^ (2 * (n + 1)) : R⟦X⟧) :=
  (hasProd_evenPartitionSeries R).tprod_eq.symm

/-! ### Analytic Unit-Disc Evaluation -/

/-- Absolute summability of `∑_{n ≥ 0} evenPartitionCount n * q ^ n` over any normed field `𝕜`
for `‖q‖ < 1`. -/
theorem summable_norm_evenPartitionCount_mul_pow {𝕜 : Type*} [NormedField 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(evenPartitionCount n : 𝕜) * q ^ n‖) := by
  simpa only [evenPartitionCount_def, evenParts_def] using
    summable_norm_restricted_eval (𝕜 := 𝕜) Even hq

/-- Analytic evaluation of the even-part partition generating series on `‖q‖ < 1`:
`∑_{n ≥ 0} evenPartitionCount n * q ^ n = (q^2; q^2)_∞⁻¹`. -/
theorem hasSum_evenPartitionSeries_eval {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (evenPartitionCount n : 𝕜) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hp := hasSum_partitionSeries_eval (𝕜 := 𝕜) hq2
  let e : ℕ → ℕ := fun m ↦ 2 * m
  have he_inj : Function.Injective e := fun a b hab ↦ by
    dsimp only [e] at hab
    omega
  have hsupp : ∀ n : ℕ, n ∉ Set.range e → (evenPartitionCount n : 𝕜) * q ^ n = 0 := by
    intro n hn
    have hnot_even : ¬ Even n := fun ⟨m, hm⟩ ↦ hn ⟨m, by dsimp only [e]; omega⟩
    rw [evenPartitionCount_of_odd (Nat.not_even_iff_odd.mp hnot_even), Nat.cast_zero, zero_mul]
  rw [← he_inj.hasSum_iff hsupp]
  refine hp.congr_fun fun m ↦ ?_
  dsimp only [Function.comp_apply, e]
  rw [evenPartitionCount_two_mul, pow_mul]

/-- Analytic evaluation in `tsum` form on `‖q‖ < 1`:
`∑' n, evenPartitionCount n * q ^ n = 1 / (q^2; q^2)_∞`. -/
theorem tsum_evenPartitionCount_eq_one_div_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜]
    [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (evenPartitionCount n : 𝕜) * q ^ n) =
      1 / TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  rw [(hasSum_evenPartitionSeries_eval hq).tsum_eq, one_div]

/-! ### Concrete Evaluations -/

/-- Exact evaluation `evenPartitionCount 1 = 0`. -/
theorem evenPartitionCount_one : evenPartitionCount 1 = 0 :=
  evenPartitionCount_of_odd odd_one

/-- Exact evaluation `evenPartitionCount 2 = 1`. -/
theorem evenPartitionCount_two : evenPartitionCount 2 = 1 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, evenPartitionCount_two_mul, Fintype.card_unique]

/-- Exact evaluation `evenPartitionCount 4 = 2`. -/
theorem evenPartitionCount_four : evenPartitionCount 4 = 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, evenPartitionCount_two_mul, ← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (sort_parts_injective (n := 2)),
    image_sort_parts_two]
  decide

/-- At `n = 2`, there exist both a partition into even parts (`indiscrete 2`) and a partition
with an odd part (`1 + 1`). -/
theorem exists_mem_evenParts_and_not_two :
    (∃ p : Nat.Partition 2, p ∈ evenParts 2) ∧
      (∃ p : Nat.Partition 2, p ∉ evenParts 2) := by
  refine ⟨⟨indiscrete 2, by simp⟩, ⟨ofList 2 [1, 1] (by decide) rfl, fun h ↦ ?_⟩⟩
  exact (Nat.not_even_iff_odd.mpr odd_one)
    (mem_evenParts.mp h 1 (Multiset.mem_coe.mpr (show (1 : ℕ) ∈ [1, 1] by decide)))

end Nat.Partition

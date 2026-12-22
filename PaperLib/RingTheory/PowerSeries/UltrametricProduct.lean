module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.InfiniteSum.Field
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.RingTheory.PowerSeries.CoeffProd
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.GaussNorm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Preimage
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.RingTheory.PowerSeries.Rescale

/-!
# Formal Infinite Products and Ultrametric Uniform Convergence

This module develops formal infinite products $\prod_{i \in \iota} (1 + f_i(X)) \in R[\![X]\!]$
under cofinite high-order vanishing, coefficient norm estimates over ultrametric normed rings,
exact norm formulas for ultrametric infinite products over complete nonarchimedean normed fields,
and the evaluation and uniform-convergence bridge between formal infinite products and analytic
products on discs.

## Main declarations

* `PowerSeries.HasCofiniteOrderTendsto`: for every $n \in \mathbb{N}$, only finitely many indices
  $i \in \iota$ have a nonzero coefficient of degree $\le n$.
* `PowerSeries.infProdOneAdd`: the formal infinite product $\prod_{i \in \iota} (1 + f_i(X))$ in
  $R[\![X]\!]$, stabilizing in each degree to the finite subproduct over all factors active in
  degrees $\le n$.
* `PowerSeries.coeff_infProdOneAdd_eq_coeff_prod`, `PowerSeries.constantCoeff_infProdOneAdd_eq_one`,
  `PowerSeries.infProdOneAdd_eq_prod`, `PowerSeries.map_infProdOneAdd`,
  `PowerSeries.infProdOneAdd_pow`, `PowerSeries.infProdOneAdd_fiber`,
  `PowerSeries.infProdOneAdd_mul`, `PowerSeries.rescale_infProdOneAdd`: algebraic, functorial,
  fiber-regrouping, and rescaling API for `infProdOneAdd`.
* `PowerSeries.norm_coeff_infProdOneAdd_le`, `PowerSeries.norm_coeff_pow_le`: coefficient norm
  bounds `‖coeff k _‖ ≤ c ^ k` over ultrametric normed commutative rings.
* `PowerSeries.multipliable_one_add_of_tendsto_cofinite_zero`,
  `PowerSeries.norm_tprod_one_add_eq_one`, `PowerSeries.tprod_one_add_ne_zero`,
  `PowerSeries.norm_tprod_one_add_eq_prod`: unconditional convergence, exact norm formulas, and
  nonvanishing for ultrametric infinite products `∏' i, (1 + a i)`.
* `PowerSeries.summable_coeff_infProdOneAdd_mul_pow`,
  `PowerSeries.multipliable_one_add_eval_of_norm_coeff_le`,
  `PowerSeries.tsum_coeff_infProdOneAdd_mul_pow_eq_tprod`: formal-to-analytic evaluation bridge
  equating `∑' k, coeff k (infProdOneAdd _) * z ^ k` and `∏' i, (1 + (f i).eval z)`.
* `PowerSeries.tendstoUniformlyOn_sum_range_coeff_mul_pow`,
  `PowerSeries.tendstoUniformlyOn_prod_one_add_eval`,
  `PowerSeries.tendstoUniformlyOn_sum_range_add`,
  `PowerSeries.tendstoUniformlyOn_sum_range_mul`: uniform convergence on domains with uniform
  contraction `‖z_s‖ * c(s) ≤ ρ < 1` and closure under sums and products.

## References

* Ernst-Ulrich Gekeler, *Modular forms for \(\mathrm{GL}(r, \mathbb{F}_{q}[T])\): Hecke
  operators and growth of expansion coefficients*, arXiv:2511.01712 (2025) (source licensed
  under CC BY 4.0).
-/

public section

namespace PowerSeries

open Filter Finset
open scoped Topology

/-! ### Formal infinite products under cofinite high-order vanishing -/

section FormalProduct

variable {ι R : Type*} [CommRing R]

/-- A family `f : ι → R⟦X⟧` has cofinite high-order vanishing if for every degree `n : ℕ`, only
finitely many indices `i : ι` have a nonzero coefficient in some degree `k ≤ n`. -/
def HasCofiniteOrderTendsto (f : ι → R⟦X⟧) : Prop :=
  ∀ n : ℕ, {i : ι | ∃ k ≤ n, coeff k (f i) ≠ 0}.Finite

theorem hasCofiniteOrderTendsto_def (f : ι → R⟦X⟧) :
    HasCofiniteOrderTendsto f ↔ ∀ n : ℕ, {i : ι | ∃ k ≤ n, coeff k (f i) ≠ 0}.Finite :=
  Iff.rfl

theorem HasCofiniteOrderTendsto.finite_active {f : ι → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) (n : ℕ) :
    {i : ι | ∃ k ≤ n, coeff k (f i) ≠ 0}.Finite :=
  hf n

/-- `HasCofiniteOrderTendsto` holds trivially for any family over a finite index type. -/
theorem hasCofiniteOrderTendsto_of_finite [Finite ι] (f : ι → R⟦X⟧) :
    HasCofiniteOrderTendsto f :=
  fun _ ↦ Set.toFinite _

/-- Subfamilies indexed through functions with finite fibers preserve `HasCofiniteOrderTendsto`. -/
theorem HasCofiniteOrderTendsto.comp_of_finite_preimage {κ : Type*} {f : ι → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) {g : κ → ι} (hg : ∀ i, (g ⁻¹' {i}).Finite) :
    HasCofiniteOrderTendsto (f ∘ g) :=
  fun n ↦ (hf n).preimage' fun i _ ↦ hg i

/-- Ring homomorphisms preserve cofinite high-order vanishing. -/
theorem HasCofiniteOrderTendsto.map {S : Type*} [CommRing S] (φ : R →+* S) {f : ι → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) :
    HasCofiniteOrderTendsto (fun i ↦ PowerSeries.map φ (f i)) :=
  fun n ↦ (hf n).subset fun i ⟨k, hk, hne⟩ ↦
    ⟨k, hk, fun h0 ↦ hne (by rw [coeff_map, h0, map_zero])⟩

/-- Rescaling preserves cofinite high-order vanishing. -/
theorem HasCofiniteOrderTendsto.rescale (a : R) {f : ι → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) :
    HasCofiniteOrderTendsto (fun i ↦ PowerSeries.rescale a (f i)) :=
  fun n ↦ (hf n).subset fun i ⟨k, hk, hne⟩ ↦
    ⟨k, hk, fun h0 ↦ hne (by rw [coeff_rescale, h0, mul_zero])⟩

private theorem X_pow_dvd_pow_one_add_sub_one {g : R⟦X⟧} {n : ℕ}
    (hg : X ^ (n + 1) ∣ g) (m : ℕ) : X ^ (n + 1) ∣ (1 + g) ^ m - 1 := by
  have h1 := geom_sum₂_mul (1 + g) 1 m
  rw [one_pow, add_sub_cancel_left] at h1
  rw [← h1]; exact dvd_mul_of_dvd_right hg _

/-- If `f` has cofinite high-order vanishing, then so does `i ↦ (1 + f i) ^ m - 1`. -/
theorem HasCofiniteOrderTendsto.pow_sub_one {f : ι → R⟦X⟧} (hf : HasCofiniteOrderTendsto f)
    (m : ℕ) : HasCofiniteOrderTendsto (fun i ↦ (1 + f i) ^ m - 1) :=
  fun n ↦ (hf n).subset fun i ⟨k, hk, hne⟩ ↦ by_contra fun hi ↦
    have hdvd : X ^ (n + 1) ∣ f i := X_pow_dvd_iff.mpr fun d hd ↦
      by_contra fun hfj ↦ hi ⟨d, Nat.lt_succ_iff.mp hd, hfj⟩
    hne ((X_pow_dvd_iff.mp (X_pow_dvd_pow_one_add_sub_one hdvd m)) k (Nat.lt_succ_of_le hk))

/-- Disjoint unions (`Sum.elim`) preserve cofinite high-order vanishing. -/
theorem HasCofiniteOrderTendsto.sumElim {κ : Type*} {f : ι → R⟦X⟧} {g : κ → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) (hg : HasCofiniteOrderTendsto g) :
    HasCofiniteOrderTendsto (Sum.elim f g) := fun n ↦ by
  have hset : {x : ι ⊕ κ | ∃ k ≤ n, coeff k (Sum.elim f g x) ≠ 0} =
      Sum.inl '' {i : ι | ∃ k ≤ n, coeff k (f i) ≠ 0} ∪
      Sum.inr '' {j : κ | ∃ k ≤ n, coeff k (g j) ≠ 0} := by ext x; cases x <;> simp
  rw [hset]; exact ((hf n).image Sum.inl).union ((hg n).image Sum.inr)

private theorem X_pow_dvd_of_notMem_active {f : ι → R⟦X⟧} {s : Finset ι} {n : ℕ}
    (hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s) {i : ι} (hi : i ∉ s) :
    X ^ (n + 1) ∣ f i :=
  X_pow_dvd_iff.mpr fun d hd ↦ by_contra fun hne ↦ hi (hs i ⟨d, Nat.lt_succ_iff.mp hd, hne⟩)

private theorem X_pow_dvd_prod_one_add_sub_one {f : ι → R⟦X⟧} {s : Finset ι} {n : ℕ}
    (h : ∀ i ∈ s, X ^ (n + 1) ∣ f i) : X ^ (n + 1) ∣ (∏ i ∈ s, (1 + f i)) - 1 := by
  refine prod_induction (fun i ↦ 1 + f i) (fun a ↦ X ^ (n + 1) ∣ a - 1)
    (fun a b ha hb ↦ ?_) (by simp) fun i hi ↦ by simpa using h i hi
  have hmul := dvd_add (dvd_mul_of_dvd_right hb a) ha
  rwa [mul_sub_one, sub_add_sub_cancel] at hmul

/-- **Stabilization of finite subproducts.** Any two `Finset`s containing all indices active in
degrees `≤ n` yield the same `n`-th coefficient in `∏ (1 + f i)`. -/
theorem coeff_prod_one_add_eq_of_subset_active {f : ι → R⟦X⟧} {s t : Finset ι} {n : ℕ}
    (hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s)
    (ht : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ t) :
    coeff n (∏ i ∈ s, (1 + f i)) = coeff n (∏ i ∈ t, (1 + f i)) := by
  classical
  have hst : coeff n (∏ i ∈ s ∪ t, (1 + f i)) = coeff n (∏ i ∈ s, (1 + f i)) :=
    coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one subset_union_left fun i hi ↦ by
      rw [add_sub_cancel_left]; exact X_pow_dvd_of_notMem_active hs (mem_sdiff.mp hi).2
  have hts : coeff n (∏ i ∈ s ∪ t, (1 + f i)) = coeff n (∏ i ∈ t, (1 + f i)) :=
    coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one subset_union_right fun i hi ↦ by
      rw [add_sub_cancel_left]; exact X_pow_dvd_of_notMem_active ht (mem_sdiff.mp hi).2
  exact hst.symm.trans hts

/-- The formal infinite product `∏_{i ∈ ι} (1 + f i)` in `R⟦X⟧`. When
`HasCofiniteOrderTendsto f` holds, its `n`-th coefficient stabilizes to
`coeff n (∏ i ∈ s, (1 + f i))` for every `Finset` `s` containing all indices active in
degrees `≤ n`; otherwise it defaults to `1`. -/
noncomputable def infProdOneAdd (f : ι → R⟦X⟧) : R⟦X⟧ := by
  classical
  exact if hf : HasCofiniteOrderTendsto f then
    mk fun n ↦ coeff n (∏ i ∈ (hf n).toFinset, (1 + f i))
  else
    1

theorem infProdOneAdd_def (f : ι → R⟦X⟧) (hf : HasCofiniteOrderTendsto f) :
    infProdOneAdd f = mk fun n ↦ coeff n (∏ i ∈ (hf.finite_active n).toFinset, (1 + f i)) := by
  classical
  simp [infProdOneAdd, hf]

/-- **Coefficient stabilization of `infProdOneAdd`.** If `f` has cofinite high-order vanishing and
`s : Finset ι` contains every index with a nonzero coefficient in degrees `≤ n`, then the `n`-th
coefficient of `infProdOneAdd f` equals `coeff n (∏ i ∈ s, (1 + f i))`. -/
theorem coeff_infProdOneAdd_eq_coeff_prod {f : ι → R⟦X⟧} (hf : HasCofiniteOrderTendsto f)
    {s : Finset ι} {n : ℕ} (hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s) :
    coeff n (infProdOneAdd f) = coeff n (∏ i ∈ s, (1 + f i)) := by
  rw [infProdOneAdd_def f hf, coeff_mk]
  exact coeff_prod_one_add_eq_of_subset_active (fun i hi ↦ (hf n).mem_toFinset.mpr hi) hs

/-- When `HasCofiniteOrderTendsto f` holds and every `f i` has vanishing constant coefficient,
the constant coefficient of `infProdOneAdd f` is `1`. -/
@[simp, grind =]
theorem constantCoeff_infProdOneAdd_eq_one {f : ι → R⟦X⟧} (hf : HasCofiniteOrderTendsto f)
    (h0 : ∀ i, constantCoeff (f i) = 0) :
    constantCoeff (infProdOneAdd f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_infProdOneAdd_eq_coeff_prod hf (s := ∅)]
  · simp
  · intro i ⟨k, hk, hne⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact absurd (h0 i) (by rwa [← coeff_zero_eq_constantCoeff_apply])

/-- Over a finite index type, `infProdOneAdd f` coincides with `∏ i, (1 + f i)`. -/
@[simp, grind =]
theorem infProdOneAdd_eq_prod [Fintype ι] (f : ι → R⟦X⟧) :
    infProdOneAdd f = ∏ i, (1 + f i) := by
  ext n
  exact coeff_infProdOneAdd_eq_coeff_prod (hasCofiniteOrderTendsto_of_finite f) fun i _ ↦ mem_univ i

/-- A family of zero power series has `infProdOneAdd = 1`. -/
@[simp, grind =]
theorem infProdOneAdd_zero : infProdOneAdd (fun _ : ι ↦ (0 : R⟦X⟧)) = 1 := by
  have hf : HasCofiniteOrderTendsto (fun _ : ι ↦ (0 : R⟦X⟧)) := fun n ↦ by
    have : {i : ι | ∃ k ≤ n, coeff k (0 : R⟦X⟧) ≠ 0} = ∅ := by ext i; simp
    rw [this]; exact Set.finite_empty
  ext n
  rw [coeff_infProdOneAdd_eq_coeff_prod hf (s := ∅) (fun _ ⟨_, _, hne⟩ ↦ by simp at hne)]; simp

/-- Congruence for `infProdOneAdd`. -/
theorem infProdOneAdd_congr {f g : ι → R⟦X⟧} (h : ∀ i, f i = g i) :
    infProdOneAdd f = infProdOneAdd g := by rw [funext h]

/-- Reindexing `infProdOneAdd` along an equivalence of index types. -/
theorem infProdOneAdd_equiv {κ : Type*} (e : κ ≃ ι) {f : ι → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) : infProdOneAdd (f ∘ e) = infProdOneAdd f := by
  have hfe : HasCofiniteOrderTendsto (f ∘ e) := hf.comp_of_finite_preimage fun _ ↦
    Set.Subsingleton.finite fun _ ha _ hb ↦ e.injective (ha.trans hb.symm)
  ext n
  let s : Finset ι := (hf n).toFinset
  have hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s := fun i hi ↦ (hf n).mem_toFinset.mpr hi
  have hse : ∀ j, (∃ k ≤ n, coeff k ((f ∘ e) j) ≠ 0) → j ∈ s.map e.symm.toEmbedding :=
    fun j hj ↦ Finset.mem_map.mpr ⟨e j, hs (e j) hj, by simp⟩
  rw [coeff_infProdOneAdd_eq_coeff_prod hfe hse, coeff_infProdOneAdd_eq_coeff_prod hf hs]
  congr 1; rw [prod_map]; exact prod_congr rfl fun i _ ↦ by simp

/-- Ring homomorphisms commute with `infProdOneAdd`. -/
theorem map_infProdOneAdd {S : Type*} [CommRing S] (φ : R →+* S) {f : ι → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) :
    PowerSeries.map φ (infProdOneAdd f) = infProdOneAdd (fun i ↦ PowerSeries.map φ (f i)) := by
  ext n
  let s : Finset ι := (hf n).toFinset
  have hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s := fun i hi ↦ (hf n).mem_toFinset.mpr hi
  have hsφ : ∀ i, (∃ k ≤ n, coeff k (PowerSeries.map φ (f i)) ≠ 0) → i ∈ s :=
    fun i ⟨k, hk, hne⟩ ↦ hs i ⟨k, hk, fun h0 ↦ hne (by rw [coeff_map, h0, map_zero])⟩
  rw [coeff_map, coeff_infProdOneAdd_eq_coeff_prod hf hs,
    coeff_infProdOneAdd_eq_coeff_prod (hf.map φ) hsφ, ← coeff_map, map_prod]
  congr 1; exact prod_congr rfl fun i _ ↦ by simp

/-- Rescaling commutes with `infProdOneAdd`. -/
theorem rescale_infProdOneAdd (a : R) {f : ι → R⟦X⟧} (hf : HasCofiniteOrderTendsto f) :
    rescale a (infProdOneAdd f) = infProdOneAdd (fun i ↦ rescale a (f i)) := by
  ext n
  let s : Finset ι := (hf n).toFinset
  have hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s := fun i hi ↦ (hf n).mem_toFinset.mpr hi
  have hsa : ∀ i, (∃ k ≤ n, coeff k (rescale a (f i)) ≠ 0) → i ∈ s := fun i ⟨k, hk, hne⟩ ↦
    hs i ⟨k, hk, fun h0 ↦ hne (by rw [coeff_rescale, h0, mul_zero])⟩
  rw [coeff_rescale, coeff_infProdOneAdd_eq_coeff_prod hf hs,
    coeff_infProdOneAdd_eq_coeff_prod (hf.rescale a) hsa, ← coeff_rescale, map_prod]
  congr 1; exact prod_congr rfl fun i _ ↦ by simp

/-- Raising `infProdOneAdd f` to the `m`-th power equals
`infProdOneAdd (fun i ↦ (1 + f i) ^ m - 1)`. -/
theorem infProdOneAdd_pow {f : ι → R⟦X⟧} (hf : HasCofiniteOrderTendsto f) (m : ℕ) :
    (infProdOneAdd f) ^ m = infProdOneAdd (fun i ↦ (1 + f i) ^ m - 1) := by
  ext n
  let s : Finset ι := (hf n).toFinset
  have hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s := fun i hi ↦ (hf n).mem_toFinset.mpr hi
  have hsm : ∀ i, (∃ k ≤ n, coeff k ((1 + f i) ^ m - 1) ≠ 0) → i ∈ s := fun i ⟨k, hk, hne⟩ ↦
    by_contra fun hi ↦ hne ((X_pow_dvd_iff.mp
      (X_pow_dvd_pow_one_add_sub_one (X_pow_dvd_of_notMem_active hs hi) m)) k
      (Nat.lt_succ_of_le hk))
  rw [coeff_infProdOneAdd_eq_coeff_prod (hf.pow_sub_one m) hsm]
  have hprod : (∏ i ∈ s, (1 + ((1 + f i) ^ m - 1))) = (∏ i ∈ s, (1 + f i)) ^ m := by
    rw [← prod_pow]; exact prod_congr rfl fun i _ ↦ by ring
  rw [hprod]
  have hdiff : X ^ (n + 1) ∣ infProdOneAdd f - ∏ i ∈ s, (1 + f i) := X_pow_dvd_iff.mpr fun d hd ↦ by
    rw [map_sub, coeff_infProdOneAdd_eq_coeff_prod hf
      (fun i ⟨k, hk, hne⟩ ↦ hs i ⟨k, hk.trans (Nat.lt_succ_iff.mp hd), hne⟩), sub_self]
  have hpowdiff : X ^ (n + 1) ∣ (infProdOneAdd f) ^ m - (∏ i ∈ s, (1 + f i)) ^ m := by
    rw [← geom_sum₂_mul (infProdOneAdd f) (∏ i ∈ s, (1 + f i)) m]
    exact dvd_mul_of_dvd_right hdiff _
  have hcoeff := (X_pow_dvd_iff.mp hpowdiff) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at hcoeff

/-- **Product of two formal infinite products over a disjoint union.** -/
theorem infProdOneAdd_mul_sumElim {κ : Type*} {f : ι → R⟦X⟧} {g : κ → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) (hg : HasCofiniteOrderTendsto g) :
    infProdOneAdd f * infProdOneAdd g = infProdOneAdd (Sum.elim f g) := by
  ext n
  let s : Finset ι := (hf n).toFinset
  let t : Finset κ := (hg n).toFinset
  have hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s := fun i hi ↦ (hf n).mem_toFinset.mpr hi
  have ht : ∀ j, (∃ k ≤ n, coeff k (g j) ≠ 0) → j ∈ t := fun j hj ↦ (hg n).mem_toFinset.mpr hj
  have hst : ∀ x, (∃ k ≤ n, coeff k (Sum.elim f g x) ≠ 0) → x ∈ s.disjSum t := fun x hx ↦ by
    cases x with
    | inl i => exact mem_disjSum.mpr (Or.inl ⟨i, hs i hx, rfl⟩)
    | inr j => exact mem_disjSum.mpr (Or.inr ⟨j, ht j hx, rfl⟩)
  rw [coeff_infProdOneAdd_eq_coeff_prod (hf.sumElim hg) hst, prod_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 ≤ n := by have := mem_antidiagonal.mp hp; omega
  have hp2 : p.2 ≤ n := by have := mem_antidiagonal.mp hp; omega
  rw [coeff_infProdOneAdd_eq_coeff_prod hf (fun i ⟨k, hk, hne⟩ ↦ hs i ⟨k, hk.trans hp1, hne⟩),
    coeff_infProdOneAdd_eq_coeff_prod hg (fun j ⟨k, hk, hne⟩ ↦ ht j ⟨k, hk.trans hp2, hne⟩)]

/-- **Product of two formal infinite products over the same index type.** -/
theorem infProdOneAdd_mul {f g : ι → R⟦X⟧} (hf : HasCofiniteOrderTendsto f)
    (hg : HasCofiniteOrderTendsto g) :
    infProdOneAdd f * infProdOneAdd g = infProdOneAdd (fun i ↦ f i + g i + f i * g i) := by
  have hfg : HasCofiniteOrderTendsto (fun i ↦ f i + g i + f i * g i) := fun n ↦
    ((hf n).union (hg n)).subset fun i ⟨k, hk, hne⟩ ↦ by_contra fun hi ↦ by
      rw [Set.mem_union, not_or] at hi
      have hfd : X ^ (n + 1) ∣ f i := X_pow_dvd_iff.mpr fun d hd ↦
        by_contra fun h0 ↦ hi.1 ⟨d, Nat.lt_succ_iff.mp hd, h0⟩
      have hgd : X ^ (n + 1) ∣ g i := X_pow_dvd_iff.mpr fun d hd ↦
        by_contra fun h0 ↦ hi.2 ⟨d, Nat.lt_succ_iff.mp hd, h0⟩
      exact hne ((X_pow_dvd_iff.mp (dvd_add (dvd_add hfd hgd) (dvd_mul_of_dvd_left hfd _))) k
        (Nat.lt_succ_of_le hk))
  classical
  ext n
  let s : Finset ι := (hf n).toFinset ∪ (hg n).toFinset
  have hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s :=
    fun i hi ↦ mem_union_left _ ((hf n).mem_toFinset.mpr hi)
  have ht : ∀ i, (∃ k ≤ n, coeff k (g i) ≠ 0) → i ∈ s :=
    fun i hi ↦ mem_union_right _ ((hg n).mem_toFinset.mpr hi)
  have hst : ∀ i, (∃ k ≤ n, coeff k (f i + g i + f i * g i) ≠ 0) → i ∈ s :=
    fun i ⟨k, hk, hne⟩ ↦ by_contra fun hi ↦ by
      have hfd := X_pow_dvd_of_notMem_active hs hi
      have hgd := X_pow_dvd_of_notMem_active ht hi
      exact hne ((X_pow_dvd_iff.mp (dvd_add (dvd_add hfd hgd) (dvd_mul_of_dvd_left hfd _))) k
        (Nat.lt_succ_of_le hk))
  rw [coeff_infProdOneAdd_eq_coeff_prod hfg hst]
  have hprod : (∏ i ∈ s, (1 + (f i + g i + f i * g i))) =
      (∏ i ∈ s, (1 + f i)) * (∏ i ∈ s, (1 + g i)) := by
    rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ by ring
  rw [hprod, coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp1 : p.1 ≤ n := by have := mem_antidiagonal.mp hp; omega
  have hp2 : p.2 ≤ n := by have := mem_antidiagonal.mp hp; omega
  rw [coeff_infProdOneAdd_eq_coeff_prod hf (fun i ⟨k, hk, hne⟩ ↦ hs i ⟨k, hk.trans hp1, hne⟩),
    coeff_infProdOneAdd_eq_coeff_prod hg (fun i ⟨k, hk, hne⟩ ↦ ht i ⟨k, hk.trans hp2, hne⟩)]

/-- **Fiber regrouping of formal infinite products.** Grouping the factors of `infProdOneAdd f`
along the finite fibers of `π : ι → κ` produces the same formal power series. -/
theorem infProdOneAdd_fiber {κ : Type*} (π : ι → κ)
    (hfin : ∀ j : κ, (π ⁻¹' {j}).Finite) {f : ι → R⟦X⟧} (hf : HasCofiniteOrderTendsto f) :
    infProdOneAdd f =
      infProdOneAdd (fun j : κ ↦ (∏ i ∈ (hfin j).toFinset, (1 + f i)) - 1) := by
  classical
  have hg : HasCofiniteOrderTendsto
      (fun j : κ ↦ (∏ i ∈ (hfin j).toFinset, (1 + f i)) - 1) := fun n ↦
    ((hf n).image π).subset fun j ⟨k, hk, hne⟩ ↦ by_contra fun hj ↦ by
      have hdvd : ∀ i ∈ (hfin j).toFinset, X ^ (n + 1) ∣ f i := fun i hi ↦
        X_pow_dvd_iff.mpr fun d hd ↦ by_contra fun h0 ↦
          hj ⟨i, ⟨d, Nat.lt_succ_iff.mp hd, h0⟩, by simpa using (hfin j).mem_toFinset.mp hi⟩
      exact hne ((X_pow_dvd_iff.mp (X_pow_dvd_prod_one_add_sub_one hdvd)) k (Nat.lt_succ_of_le hk))
  ext n
  let t : Finset κ := (hf n).toFinset.image π
  let s : Finset ι := t.biUnion fun j ↦ (hfin j).toFinset
  have hs : ∀ i, (∃ k ≤ n, coeff k (f i) ≠ 0) → i ∈ s := fun i hi ↦
    mem_biUnion.mpr ⟨π i, mem_image_of_mem π ((hf n).mem_toFinset.mpr hi), by simp⟩
  have ht : ∀ j, (∃ k ≤ n, coeff k ((∏ i ∈ (hfin j).toFinset, (1 + f i)) - 1) ≠ 0) →
      j ∈ t := fun j ⟨k, hk, hne⟩ ↦ by_contra fun hj ↦ by
    have hdvd : ∀ i ∈ (hfin j).toFinset, X ^ (n + 1) ∣ f i := fun i hi ↦
      X_pow_dvd_iff.mpr fun d hd ↦ by_contra fun h0 ↦ by
        have hπ : π i = j := by simpa using (hfin j).mem_toFinset.mp hi
        exact hj (hπ ▸ mem_image_of_mem π
          ((hf n).mem_toFinset.mpr ⟨d, Nat.lt_succ_iff.mp hd, h0⟩))
    exact hne ((X_pow_dvd_iff.mp (X_pow_dvd_prod_one_add_sub_one hdvd)) k (Nat.lt_succ_of_le hk))
  rw [coeff_infProdOneAdd_eq_coeff_prod hf hs, coeff_infProdOneAdd_eq_coeff_prod hg ht]
  congr 1
  have hdisj : (t : Set κ).PairwiseDisjoint fun j ↦ (hfin j).toFinset := by
    intro j₁ _ j₂ _ hne
    change Disjoint (hfin j₁).toFinset (hfin j₂).toFinset
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 : π i = j₁ := by simpa using (hfin j₁).mem_toFinset.mp hi₁
    have h2 : π i = j₂ := by simpa using (hfin j₂).mem_toFinset.mp hi₂
    exact hne (h1.symm.trans h2)
  rw [prod_biUnion hdisj]
  exact prod_congr rfl fun j _ ↦ by ring

end FormalProduct

/-! ### Coefficient norm bounds in ultrametric normed rings -/

section UltrametricCoeffBounds

variable {ι R : Type*} [NormedCommRing R] [IsUltrametricDist R]

/-- **Ultrametric coefficient bound for products.** Over an ultrametric normed commutative ring,
if `‖coeff k f‖ ≤ c ^ k` and `‖coeff k g‖ ≤ c ^ k` (`0 ≤ c`), then `‖coeff k (f * g)‖ ≤ c ^ k`. -/
theorem norm_coeff_mul_le {f g : R⟦X⟧} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ k, ‖coeff k f‖ ≤ c ^ k) (hg : ∀ k, ‖coeff k g‖ ≤ c ^ k) (k : ℕ) :
    ‖coeff k (f * g)‖ ≤ c ^ k := by
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hc k) fun p hp ↦ ?_
  calc ‖coeff p.1 f * coeff p.2 g‖ ≤ ‖coeff p.1 f‖ * ‖coeff p.2 g‖ := norm_mul_le _ _
    _ ≤ c ^ p.1 * c ^ p.2 := mul_le_mul (hf p.1) (hg p.2) (norm_nonneg _) (pow_nonneg hc p.1)
    _ = c ^ k := by rw [← pow_add, mem_antidiagonal.mp hp]

/-- **Ultrametric coefficient bound for finite products of `1 + f i`.** If
`‖coeff k (f i)‖ ≤ c ^ k` and `constantCoeff (f i) = 0`, then
`‖coeff k (∏ i ∈ s, (1 + f i))‖ ≤ c ^ k`. -/
theorem norm_coeff_prod_one_add_le [NormOneClass R] {f : ι → R⟦X⟧} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i k, ‖coeff k (f i)‖ ≤ c ^ k) (h0 : ∀ i, constantCoeff (f i) = 0)
    (s : Finset ι) (k : ℕ) : ‖coeff k (∏ i ∈ s, (1 + f i))‖ ≤ c ^ k := by
  classical
  have hfac (i : ι) (m : ℕ) : ‖coeff m (1 + f i)‖ ≤ c ^ m := by
    rw [map_add]
    rcases eq_or_ne m 0 with rfl | hm
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_one, h0 i,
        add_zero, norm_one, pow_zero]
    · simp [coeff_one, hm, hf i m]
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rcases eq_or_ne k 0 with rfl | hk <;> simp [coeff_one, *, pow_nonneg hc]
  | insert a s ha ih =>
    rw [prod_insert ha]; exact norm_coeff_mul_le hc (hfac a) ih k

/-- **Ultrametric coefficient bound for `infProdOneAdd`.** Over an ultrametric normed commutative
ring with `‖1‖ = 1`, if `f` has cofinite high-order vanishing, `constantCoeff (f i) = 0`, and
`‖coeff k (f i)‖ ≤ c ^ k` (`0 ≤ c`), then `‖coeff k (infProdOneAdd f)‖ ≤ c ^ k` for all `k`. -/
theorem norm_coeff_infProdOneAdd_le [NormOneClass R] {f : ι → R⟦X⟧}
    (hf : HasCofiniteOrderTendsto f) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i k, ‖coeff k (f i)‖ ≤ c ^ k) (h0 : ∀ i, constantCoeff (f i) = 0)
    (k : ℕ) : ‖coeff k (infProdOneAdd f)‖ ≤ c ^ k := by
  rw [coeff_infProdOneAdd_eq_coeff_prod hf (s := (hf k).toFinset)
    fun i hi ↦ (hf k).mem_toFinset.mpr hi]
  exact norm_coeff_prod_one_add_le hc hbound h0 _ k

/-- **Ultrametric coefficient bound for powers.** Over an ultrametric normed commutative ring with
`‖1‖ = 1`, if `‖coeff k g‖ ≤ c ^ k` (`0 ≤ c`), then `‖coeff k (g ^ m)‖ ≤ c ^ k` for all `m, k`. -/
theorem norm_coeff_pow_le [NormOneClass R] {g : R⟦X⟧} {c : ℝ} (hc : 0 ≤ c)
    (hg : ∀ k, ‖coeff k g‖ ≤ c ^ k) (m k : ℕ) : ‖coeff k (g ^ m)‖ ≤ c ^ k := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero]; rcases eq_or_ne k 0 with rfl | hk <;> simp [coeff_one, *, pow_nonneg hc]
  | succ m ih =>
    rw [pow_succ]; exact norm_coeff_mul_le hc ih hg k

end UltrametricCoeffBounds

/-! ### Ultrametric infinite products in complete nonarchimedean normed fields -/

section UltrametricInfiniteProd

variable {ι K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- In an ultrametric seminormed commutative ring with `‖1‖ = 1`, if `‖a i‖ < 1` for every
`i ∈ s`, then `‖∏ i ∈ s, (1 + a i)‖ = 1`. -/
theorem norm_prod_one_add_eq_one {R : Type*} [SeminormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] {a : ι → R} {s : Finset ι} (ha : ∀ i ∈ s, ‖a i‖ < 1) :
    ‖∏ i ∈ s, (1 + a i)‖ = 1 :=
  TauCeti.norm_eq_one_of_norm_one_sub_lt_one <| by
    rw [norm_sub_rev]
    exact TauCeti.norm_prod_sub_one_lt s (fun i ↦ 1 + a i) zero_lt_one le_rfl fun i hi ↦ by
      simpa using ha i hi

private theorem norm_sub_le_max_ultra {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

/-- **Ultrametric infinite product convergence.** Over a complete ultrametric normed field `K`,
if `a : ι → K` tends to `0` along `cofinite`, then `i ↦ 1 + a i` is unconditionally
multipliable. -/
theorem multipliable_one_add_of_tendsto_cofinite_zero {a : ι → K}
    (ha : Tendsto a cofinite (𝓝 0)) : Multipliable (fun i ↦ 1 + a i) := by
  classical
  have hfin : {i : ι | 1 ≤ ‖a i‖}.Finite := by
    have hev : ∀ᶠ i in cofinite, ‖a i‖ < 1 :=
      (Metric.tendsto_nhds.mp ha 1 zero_lt_one).mono fun i hi ↦ by
        simpa [dist_zero_right] using hi
    exact (mem_cofinite.mp hev).subset fun i hi ↦ by
      simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using hi
  let s : Finset ι := hfin.toFinset
  have htail : Multipliable (fun i : (↑(s : Set ι)ᶜ : Type _) ↦ 1 + a i) := by
    have hlt : ∀ i : (↑(s : Set ι)ᶜ : Type _), ‖a i‖ < 1 := fun ⟨i, hi⟩ ↦
      by_contra fun hge ↦ hi (Finset.mem_coe.mpr (hfin.mem_toFinset.mpr (not_lt.mp hge)))
    have hcauchy :
        CauchySeq (fun t : Finset (↑(s : Set ι)ᶜ : Type _) ↦ ∏ i ∈ t, (1 + a i)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      let δ : ℝ := min ε 1
      have hδ0 : 0 < δ := lt_min hε zero_lt_one
      have hev : ∀ᶠ i in cofinite, ‖a i‖ < δ :=
        (Metric.tendsto_nhds.mp ha δ hδ0).mono fun i hi ↦ by simpa [dist_zero_right] using hi
      let u0 : Finset ι := (mem_cofinite.mp hev).toFinset
      let u : Finset (↑(s : Set ι)ᶜ : Type _) :=
        u0.preimage Subtype.val (Subtype.val_injective.injOn)
      refine ⟨u, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      have hclose (t : Finset (↑(s : Set ι)ᶜ : Type _)) (ht : u ⊆ t) :
          ‖∏ i ∈ t, (1 + a i) - ∏ i ∈ u, (1 + a i)‖ < δ := by
        have hsplit : ∏ i ∈ t, (1 + a i) = (∏ i ∈ u, (1 + a i)) * (∏ i ∈ t \ u, (1 + a i)) := by
          rw [mul_comm, prod_sdiff ht]
        rw [hsplit, ← mul_sub_one, norm_mul, norm_prod_one_add_eq_one (fun i _ ↦ hlt i), one_mul]
        refine TauCeti.norm_prod_sub_one_lt (t \ u) (fun i ↦ 1 + a i) hδ0 (min_le_right _ _)
          fun i hi ↦ ?_
        have hnotu0 : (i : ι) ∉ u0 := fun hmem ↦ (mem_sdiff.mp hi).2 (mem_preimage.mpr hmem)
        have hmem : (i : ι) ∈ {j : ι | ‖a j‖ < δ} :=
          by_contra fun hnot ↦ hnotu0 ((mem_cofinite.mp hev).mem_toFinset.mpr hnot)
        simpa using hmem
      rw [dist_eq_norm]
      calc ‖∏ i ∈ t₁, (1 + a i) - ∏ i ∈ t₂, (1 + a i)‖
          = ‖(∏ i ∈ t₁, (1 + a i) - ∏ i ∈ u, (1 + a i)) -
              (∏ i ∈ t₂, (1 + a i) - ∏ i ∈ u, (1 + a i))‖ := by ring_nf
        _ ≤ max ‖∏ i ∈ t₁, (1 + a i) - ∏ i ∈ u, (1 + a i)‖
              ‖∏ i ∈ t₂, (1 + a i) - ∏ i ∈ u, (1 + a i)‖ := norm_sub_le_max_ultra _ _
        _ < δ := max_lt (hclose t₁ ht₁) (hclose t₂ ht₂)
        _ ≤ ε := min_le_left _ _
    exact CompleteSpace.complete hcauchy
  have hhead : Multipliable (fun i : (↑(s : Set ι) : Type _) ↦ 1 + a i) := Multipliable.of_finite
  exact hhead.mul_compl htail

/-- If `a : ι → K` tends to `0` along `cofinite` and `‖a i‖ < 1` for every `i`, then
`‖∏' i, (1 + a i)‖ = 1`. -/
theorem norm_tprod_one_add_eq_one {a : ι → K} (ha : Tendsto a cofinite (𝓝 0))
    (hlt : ∀ i, ‖a i‖ < 1) : ‖∏' i, (1 + a i)‖ = 1 := by
  have hnorm :
      Tendsto (fun s : Finset ι ↦ ‖∏ i ∈ s, (1 + a i)‖) atTop (𝓝 ‖∏' i, (1 + a i)‖) :=
    Filter.Tendsto.norm (multipliable_one_add_of_tendsto_cofinite_zero ha).hasProd
  have hconst : (fun s : Finset ι ↦ ‖∏ i ∈ s, (1 + a i)‖) = fun _ ↦ (1 : ℝ) := by
    ext s; exact norm_prod_one_add_eq_one fun i _ ↦ hlt i
  rw [hconst] at hnorm
  exact tendsto_nhds_unique hnorm tendsto_const_nhds

/-- If `a : ι → K` tends to `0` along `cofinite` and `‖a i‖ < 1` for every `i`, then
`∏' i, (1 + a i) ≠ 0`. -/
theorem tprod_one_add_ne_zero {a : ι → K} (ha : Tendsto a cofinite (𝓝 0))
    (hlt : ∀ i, ‖a i‖ < 1) : ∏' i, (1 + a i) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_tprod_one_add_eq_one ha hlt]; exact one_ne_zero)

/-- **Exact norm formula for ultrametric infinite products.** If `a : ι → K` tends to `0` along
`cofinite` and `s : Finset ι` contains every index with `‖a i‖ ≥ 1`, then
`‖∏' i, (1 + a i)‖ = ∏ i ∈ s, ‖1 + a i‖`. -/
theorem norm_tprod_one_add_eq_prod {a : ι → K} (ha : Tendsto a cofinite (𝓝 0))
    {s : Finset ι} (hs : ∀ i, 1 ≤ ‖a i‖ → i ∈ s) :
    ‖∏' i, (1 + a i)‖ = ∏ i ∈ s, ‖1 + a i‖ := by
  rw [(multipliable_one_add_of_tendsto_cofinite_zero ha).norm_tprod]
  refine tprod_eq_prod fun i hi ↦ ?_
  have hlt : ‖a i‖ < 1 := by_contra fun hge ↦ hi (hs i (not_lt.mp hge))
  simpa [sub_neg_eq_add] using
    TauCeti.norm_one_sub_of_norm_lt_one (x := -a i) (by simpa using hlt)

/-- If `a : ι → K` tends to `0` along `cofinite` and `‖a i‖ ≤ ε < 1` for all `i`, then
`‖∏' i, (1 + a i) - 1‖ ≤ ε`. -/
theorem norm_tprod_one_add_sub_one_le {a : ι → K} (ha : Tendsto a cofinite (𝓝 0))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hle : ∀ i, ‖a i‖ ≤ ε) :
    ‖∏' i, (1 + a i) - 1‖ ≤ ε := by
  refine le_of_tendsto
    ((multipliable_one_add_of_tendsto_cofinite_zero ha).hasProd.sub_const 1).norm
    (Eventually.of_forall fun s ↦ ?_)
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε0
  | insert j s hj ih =>
    rw [prod_insert hj]
    set P : K := ∏ i ∈ s, (1 + a i) - 1
    calc ‖(1 + a j) * (∏ i ∈ s, (1 + a i)) - 1‖
        = ‖a j * P + a j + P‖ := by simp only [P]; ring_nf
      _ ≤ max (max ‖a j * P‖ ‖a j‖) ‖P‖ :=
        (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le_max (IsUltrametricDist.norm_add_le_max _ _) le_rfl)
      _ ≤ ε := max_le (max_le (by
        calc ‖a j * P‖ = ‖a j‖ * ‖P‖ := norm_mul _ _
          _ ≤ ε * ε := mul_le_mul (hle j) ih (norm_nonneg _) hε0
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hε1.le hε0
          _ = ε := mul_one ε) (hle j)) ih

end UltrametricInfiniteProd

/-! ### Bridge between formal infinite products and analytic evaluation -/

section EvaluationBridge

variable {ι K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- For `p : K[X]` with `‖p.coeff k‖ ≤ c ^ k` (`0 ≤ c`) and `p.coeff k = 0` for all `k ≤ n`,
we have `‖p.eval z‖ ≤ (‖z‖ * c) ^ (n + 1)` whenever `‖z‖ * c ≤ 1`. -/
theorem norm_eval_le_pow_of_coeff_eq_zero {p : Polynomial K} {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ k, ‖p.coeff k‖ ≤ c ^ k) {n : ℕ} (hvan : ∀ k ≤ n, p.coeff k = 0)
    {z : K} (hz : ‖z‖ * c ≤ 1) : ‖p.eval z‖ ≤ (‖z‖ * c) ^ (n + 1) := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (pow_nonneg (mul_nonneg (norm_nonneg z) hc) (n + 1)) fun k _ ↦ ?_
  by_cases hk : k ≤ n
  · rw [hvan k hk, zero_mul, norm_zero]
    exact pow_nonneg (mul_nonneg (norm_nonneg z) hc) (n + 1)
  · calc ‖p.coeff k * z ^ k‖ = ‖p.coeff k‖ * ‖z‖ ^ k := by rw [norm_mul, norm_pow]
      _ ≤ c ^ k * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right (hbound k) (pow_nonneg (norm_nonneg z) k)
      _ = (‖z‖ * c) ^ k := by rw [mul_pow, mul_comm]
      _ ≤ (‖z‖ * c) ^ (n + 1) :=
        pow_le_pow_of_le_one (mul_nonneg (norm_nonneg z) hc) hz (Nat.succ_le_of_lt (not_le.mp hk))

/-- For `f : ι → K[X]` satisfying `HasCofiniteOrderTendsto`, `‖(f i).coeff k‖ ≤ c ^ k`, and
`‖z‖ * c < 1`, the evaluations `(f i).eval z` tend to `0` along `cofinite`. -/
theorem tendsto_eval_cofinite_zero_of_norm_coeff_le {f : ι → Polynomial K}
    (hf : HasCofiniteOrderTendsto (fun i ↦ (f i : K⟦X⟧))) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i k, ‖(f i).coeff k‖ ≤ c ^ k) {z : K} (hz : ‖z‖ * c < 1) :
    Tendsto (fun i ↦ (f i).eval z) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hpow : Tendsto (fun n : ℕ ↦ (‖z‖ * c) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (norm_nonneg z) hc) hz).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hpow ε hε).exists
  have hnlt : (‖z‖ * c) ^ (n + 1) < ε := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (mul_nonneg (norm_nonneg z) hc) _)] at hn
  filter_upwards [(hf n).compl_mem_cofinite] with i hi
  rw [dist_zero_right]
  have hvan : ∀ k ≤ n, (f i).coeff k = 0 := fun k hk ↦
    by_contra fun hne ↦ hi ⟨k, hk, by simpa [Polynomial.coeff_coe] using hne⟩
  exact (norm_eval_le_pow_of_coeff_eq_zero hc (hbound i) hvan hz.le).trans_lt hnlt

variable [CompleteSpace K]

/-- For `f : ι → K[X]` satisfying `HasCofiniteOrderTendsto`, `(f i).coeff 0 = 0`,
`‖(f i).coeff k‖ ≤ c ^ k`, and `‖z‖ * c < 1`, the series `∑ coeff k (infProdOneAdd _) * z ^ k`
is summable. -/
theorem summable_coeff_infProdOneAdd_mul_pow {f : ι → Polynomial K}
    (hf : HasCofiniteOrderTendsto (fun i ↦ (f i : K⟦X⟧))) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i k, ‖(f i).coeff k‖ ≤ c ^ k) (h0 : ∀ i, (f i).coeff 0 = 0)
    {z : K} (hz : ‖z‖ * c < 1) :
    Summable (fun k ↦ coeff k (infProdOneAdd (fun i ↦ (f i : K⟦X⟧))) * z ^ k) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun k ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (norm_nonneg z) hc) hz)
  rw [norm_mul, norm_pow]
  have hcb : ‖coeff k (infProdOneAdd (fun i ↦ (f i : K⟦X⟧)))‖ ≤ c ^ k :=
    norm_coeff_infProdOneAdd_le hf hc
      (fun i m ↦ by simpa [Polynomial.coeff_coe] using hbound i m)
      (fun i ↦ by simpa [← coeff_zero_eq_constantCoeff_apply] using h0 i) k
  calc ‖coeff k (infProdOneAdd (fun i ↦ (f i : K⟦X⟧)))‖ * ‖z‖ ^ k
      ≤ c ^ k * ‖z‖ ^ k := mul_le_mul_of_nonneg_right hcb (pow_nonneg (norm_nonneg z) k)
    _ = (‖z‖ * c) ^ k := by rw [mul_pow, mul_comm]

/-- For `f : ι → K[X]` satisfying `HasCofiniteOrderTendsto`, `‖(f i).coeff k‖ ≤ c ^ k`, and
`‖z‖ * c < 1`, `∏' i, (1 + (f i).eval z)` converges unconditionally. -/
theorem multipliable_one_add_eval_of_norm_coeff_le {f : ι → Polynomial K}
    (hf : HasCofiniteOrderTendsto (fun i ↦ (f i : K⟦X⟧))) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i k, ‖(f i).coeff k‖ ≤ c ^ k) {z : K} (hz : ‖z‖ * c < 1) :
    Multipliable (fun i ↦ 1 + (f i).eval z) :=
  multipliable_one_add_of_tendsto_cofinite_zero
    (tendsto_eval_cofinite_zero_of_norm_coeff_le hf hc hbound hz)

/-- **Formal-to-analytic evaluation bridge.** For `f : ι → K[X]` with cofinite high-order
vanishing, `(f i).coeff 0 = 0`, `‖(f i).coeff k‖ ≤ c ^ k` (`0 ≤ c`), and `‖z‖ * c < 1`,
evaluating `infProdOneAdd (fun i ↦ (f i : K⟦X⟧))` at `z` equals `∏' i, (1 + (f i).eval z)`. -/
theorem tsum_coeff_infProdOneAdd_mul_pow_eq_tprod {f : ι → Polynomial K}
    (hf : HasCofiniteOrderTendsto (fun i ↦ (f i : K⟦X⟧))) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ i k, ‖(f i).coeff k‖ ≤ c ^ k) (h0 : ∀ i, (f i).coeff 0 = 0)
    {z : K} (hz : ‖z‖ * c < 1) :
    ∑' k, coeff k (infProdOneAdd (fun i ↦ (f i : K⟦X⟧))) * z ^ k =
      ∏' i, (1 + (f i).eval z) := by
  let F : K⟦X⟧ := infProdOneAdd (fun i ↦ (f i : K⟦X⟧))
  have hF0 : ∀ i, constantCoeff (f i : K⟦X⟧) = 0 :=
    fun i ↦ by simpa [← coeff_zero_eq_constantCoeff_apply] using h0 i
  have hFb : ∀ i k, ‖coeff k (f i : K⟦X⟧)‖ ≤ c ^ k :=
    fun i k ↦ by simpa [Polynomial.coeff_coe] using hbound i k
  have hsum := summable_coeff_infProdOneAdd_mul_pow hf hc hbound h0 hz
  have hm := multipliable_one_add_eval_of_norm_coeff_le hf hc hbound hz
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  have hpow : Tendsto (fun n : ℕ ↦ (‖z‖ * c) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (norm_nonneg z) hc) hz).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hpow ε hε).exists
  have hnlt : (‖z‖ * c) ^ (n + 1) < ε := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (mul_nonneg (norm_nonneg z) hc) _)] at hn
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hm.hasProd ε hε)
  classical
  let s : Finset ι := s₀ ∪ (hf n).toFinset
  have hs_act : ∀ i, (∃ k ≤ n, coeff k (f i : K⟦X⟧) ≠ 0) → i ∈ s :=
    fun i hi ↦ mem_union_right _ ((hf n).mem_toFinset.mpr hi)
  have hprod_close : ‖(∏ i ∈ s, (1 + (f i).eval z)) - ∏' i, (1 + (f i).eval z)‖ < ε := by
    rw [← dist_eq_norm]; exact hs₀ s subset_union_left
  let P : Polynomial K := ∏ i ∈ s, (1 + f i)
  have hP_eval : ∑' k, coeff k (P : K⟦X⟧) * z ^ k = ∏ i ∈ s, (1 + (f i).eval z) := by
    have h1 : (P : K⟦X⟧).evalAt z = Polynomial.aeval z P := evalAt_coe P z
    rw [evalAt_def] at h1
    simpa [P, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_id,
      Polynomial.eval_prod] using h1
  have hP_coe : (P : K⟦X⟧) = ∏ i ∈ s, (1 + (f i : K⟦X⟧)) := by
    change Polynomial.coeToPowerSeries.ringHom P = _; simp [P]
  have hP_sum : Summable (fun k ↦ coeff k (P : K⟦X⟧) * z ^ k) :=
    summable_of_ne_finset_zero (s := range (P.natDegree + 1)) fun k hk ↦ by
      rw [mem_range, not_lt] at hk
      rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_mul]
  have hdiff_bound :
      ‖(∑' k, coeff k F * z ^ k) - (∑' k, coeff k (P : K⟦X⟧) * z ^ k)‖ ≤
        (‖z‖ * c) ^ (n + 1) := by
    rw [← hsum.tsum_sub hP_sum]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (pow_nonneg (mul_nonneg (norm_nonneg z) hc) (n + 1)) fun k ↦ ?_
    by_cases hk : k ≤ n
    · have heq : coeff k F = coeff k (P : K⟦X⟧) := by
        rw [hP_coe]
        exact coeff_infProdOneAdd_eq_coeff_prod hf fun i ⟨m, hm, hne⟩ ↦
          hs_act i ⟨m, hm.trans hk, hne⟩
      rw [heq, sub_self, norm_zero]
      exact pow_nonneg (mul_nonneg (norm_nonneg z) hc) (n + 1)
    · have hFc : ‖coeff k F‖ ≤ c ^ k := norm_coeff_infProdOneAdd_le hf hc hFb hF0 k
      have hPc : ‖coeff k (P : K⟦X⟧)‖ ≤ c ^ k := by
        rw [hP_coe]; exact norm_coeff_prod_one_add_le hc hFb hF0 s k
      rw [← sub_mul, norm_mul, norm_pow]
      calc ‖coeff k F - coeff k (P : K⟦X⟧)‖ * ‖z‖ ^ k
          ≤ max ‖coeff k F‖ ‖coeff k (P : K⟦X⟧)‖ * ‖z‖ ^ k :=
            mul_le_mul_of_nonneg_right (norm_sub_le_max_ultra _ _) (pow_nonneg (norm_nonneg z) k)
        _ ≤ c ^ k * ‖z‖ ^ k :=
            mul_le_mul_of_nonneg_right (max_le hFc hPc) (pow_nonneg (norm_nonneg z) k)
        _ = (‖z‖ * c) ^ k := by rw [mul_pow, mul_comm]
        _ ≤ (‖z‖ * c) ^ (n + 1) :=
            pow_le_pow_of_le_one (mul_nonneg (norm_nonneg z) hc) hz.le
              (Nat.succ_le_of_lt (not_le.mp hk))
  rw [dist_eq_norm]
  calc ‖(∑' k, coeff k F * z ^ k) - ∏' i, (1 + (f i).eval z)‖
      = ‖((∑' k, coeff k F * z ^ k) - ∑' k, coeff k (P : K⟦X⟧) * z ^ k) +
          ((∏ i ∈ s, (1 + (f i).eval z)) - ∏' i, (1 + (f i).eval z))‖ := by
        rw [hP_eval, sub_add_sub_cancel]
    _ ≤ max ‖(∑' k, coeff k F * z ^ k) - ∑' k, coeff k (P : K⟦X⟧) * z ^ k‖
          ‖(∏ i ∈ s, (1 + (f i).eval z)) - ∏' i, (1 + (f i).eval z)‖ :=
        IsUltrametricDist.norm_add_le_max _ _
    _ ≤ ε := max_le (hdiff_bound.trans hnlt.le) hprod_close.le

end EvaluationBridge

/-! ### Uniform convergence of ultrametric power series and infinite products -/

section UniformConvergence

variable {α ι K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem tendsto_coeff_mul_pow_cofinite_zero {F : K⟦X⟧} {M c ρ : ℝ} (hM : 0 ≤ M)
    (hc : 0 ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hbound : ∀ k, ‖coeff k F‖ ≤ M * c ^ k)
    {z : K} (hz : ‖z‖ * c ≤ ρ) : Tendsto (fun k ↦ coeff k F * z ^ k) cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun k ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul M)
  rw [norm_mul, norm_pow]
  calc ‖coeff k F‖ * ‖z‖ ^ k
      ≤ M * c ^ k * ‖z‖ ^ k :=
        mul_le_mul_of_nonneg_right (hbound k) (pow_nonneg (norm_nonneg z) k)
    _ = M * (‖z‖ * c) ^ k := by rw [mul_pow]; ring
    _ ≤ M * ρ ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) hc) hz k) hM

/-- **Ultrametric tail bound for power-series partial sums.** If `‖coeff k F‖ ≤ M * c ^ k` for
all `k` (`0 ≤ M`, `0 ≤ c`) and `‖z‖ * c ≤ ρ < 1`, then the `N`-th partial sum approximates the
full series within `M * ρ ^ N`. -/
theorem norm_sum_range_sub_tsum_le {F : K⟦X⟧} {M c ρ : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hbound : ∀ k, ‖coeff k F‖ ≤ M * c ^ k)
    {z : K} (hz : ‖z‖ * c ≤ ρ) (N : ℕ) :
    ‖(∑ k ∈ range N, coeff k F * z ^ k) - ∑' k, coeff k F * z ^ k‖ ≤ M * ρ ^ N := by
  have hsum : Summable (fun k ↦ coeff k F * z ^ k) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_coeff_mul_pow_cofinite_zero hM hc hρ0 hρ1 hbound hz)
  have htail : (∑ k ∈ range N, coeff k F * z ^ k) - ∑' k, coeff k F * z ^ k =
      -(∑' k, coeff (k + N) F * z ^ (k + N)) := by
    rw [← hsum.sum_add_tsum_nat_add N]; ring
  rw [htail, norm_neg]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hM (pow_nonneg hρ0 N))
    fun k ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖coeff (k + N) F‖ * ‖z‖ ^ (k + N)
      ≤ M * c ^ (k + N) * ‖z‖ ^ (k + N) :=
        mul_le_mul_of_nonneg_right (hbound _) (pow_nonneg (norm_nonneg z) _)
    _ = M * (‖z‖ * c) ^ (k + N) := by rw [mul_pow]; ring
    _ ≤ M * ρ ^ (k + N) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) hc) hz _) hM
    _ ≤ M * ρ ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_add_left N k)) hM

/-- **Uniform convergence of partial sums of a family of power series on `S`.** If
`‖coeff k (F s)‖ ≤ M * (c s) ^ k` and `‖z s‖ * c s ≤ ρ < 1` uniformly for `s ∈ S`, then
`∑ k ∈ range N, coeff k (F s) * (z s) ^ k` converges uniformly on `S` to
`∑' k, coeff k (F s) * (z s) ^ k`. -/
theorem tendstoUniformlyOn_sum_range_coeff_mul_pow {S : Set α} {F : α → K⟦X⟧} {z : α → K}
    {c : α → ℝ} {M ρ : ℝ} (hM : 0 ≤ M) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hc : ∀ s ∈ S, 0 ≤ c s) (hbound : ∀ s ∈ S, ∀ k, ‖coeff k (F s)‖ ≤ M * (c s) ^ k)
    (hz : ∀ s ∈ S, ‖z s‖ * c s ≤ ρ) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ k ∈ range N, coeff k (F s) * (z s) ^ k)
      (fun s ↦ ∑' k, coeff k (F s) * (z s) ^ k) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hlim : Tendsto (fun N : ℕ ↦ M * ρ ^ N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul M
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with N hN s hs
  have hNlt : M * ρ ^ N < ε := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM (pow_nonneg hρ0 N))] at hN
  rw [dist_comm, dist_eq_norm]
  exact (norm_sum_range_sub_tsum_le hM (hc s hs) hρ0 hρ1 (hbound s hs) (hz s hs) N).trans_lt hNlt

/-- **Uniform convergence of finite subproducts on `S`.** Given a family `f : α → ι → K[X]` whose
vanishing order tends to infinity uniformly on `S`, with `‖(f s i).coeff k‖ ≤ (c s) ^ k`,
`(f s i).coeff 0 = 0`, and `‖z s‖ * c s ≤ ρ < 1` on `S`, the finite subproducts
`∏ i ∈ u, (1 + (f s i).eval (z s))` converge uniformly on `S` to
`∏' i, (1 + (f s i).eval (z s))`. -/
theorem tendstoUniformlyOn_prod_one_add_eval {S : Set α} {f : α → ι → Polynomial K}
    {z : α → K} {c : α → ℝ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc : ∀ s ∈ S, 0 ≤ c s)
    (hunif : ∀ n : ℕ, ∃ t : Finset ι,
      ∀ s ∈ S, ∀ i ∉ t, ∀ k ≤ n, (f s i).coeff k = 0)
    (hbound : ∀ s ∈ S, ∀ i k, ‖(f s i).coeff k‖ ≤ (c s) ^ k)
    (h0 : ∀ s ∈ S, ∀ i, (f s i).coeff 0 = 0) (hz : ∀ s ∈ S, ‖z s‖ * c s ≤ ρ) :
    TendstoUniformlyOn
      (fun (u : Finset ι) s ↦ ∏ i ∈ u, (1 + (f s i).eval (z s)))
      (fun s ↦ ∏' i, (1 + (f s i).eval (z s))) atTop S := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hlim : Tendsto (fun n : ℕ ↦ ρ ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  have hnlt : ρ ^ (n + 1) < ε := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0 _)] at hn
  obtain ⟨t, ht⟩ := hunif n
  refine eventually_atTop.mpr ⟨t, fun u hu s hs ↦ ?_⟩
  have hfs : HasCofiniteOrderTendsto (fun i ↦ (f s i : K⟦X⟧)) := fun m ↦ by
    obtain ⟨tm, htm⟩ := hunif m
    refine tm.finite_toSet.subset fun i ⟨k, hk, hne⟩ ↦
      by_contra fun hi ↦ hne (by simpa [Polynomial.coeff_coe] using htm s hs i hi k hk)
  have hzs : ‖z s‖ * c s < 1 := (hz s hs).trans_lt hρ1
  have hall_lt : ∀ i, ‖(f s i).eval (z s)‖ < 1 := fun i ↦ by
    have hle := norm_eval_le_pow_of_coeff_eq_zero (hc s hs) (hbound s hs i)
      (n := 0) (fun k hk ↦ by rw [Nat.eq_zero_of_le_zero hk]; exact h0 s hs i) hzs.le
    exact ((hle.trans_eq (pow_one _)).trans (hz s hs)).trans_lt hρ1
  have hcompl_le : ∀ i : (↑(u : Set ι)ᶜ : Type _),
      ‖(f s i).eval (z s)‖ ≤ ρ ^ (n + 1) := fun ⟨i, hi⟩ ↦
    (norm_eval_le_pow_of_coeff_eq_zero (hc s hs) (hbound s hs i)
      (ht s hs i fun hmem ↦ hi (Finset.mem_coe.mpr (hu hmem))) hzs.le).trans
      (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (hc s hs)) (hz s hs) _)
  have hcompl_tendsto :
      Tendsto (fun i : (↑(u : Set ι)ᶜ : Type _) ↦ (f s i).eval (z s)) cofinite (𝓝 0) :=
    (tendsto_eval_cofinite_zero_of_norm_coeff_le hfs (hc s hs) (hbound s hs) hzs).comp
      Subtype.val_injective.tendsto_cofinite
  let g : ι → K := fun i ↦ 1 + (f s i).eval (z s)
  have hm_head : Multipliable (g ∘ (Subtype.val : (↑(u : Set ι) : Type _) → ι)) :=
    Multipliable.of_finite
  have hm_compl : Multipliable (g ∘ (Subtype.val : (↑(u : Set ι)ᶜ : Type _) → ι)) :=
    multipliable_one_add_of_tendsto_cofinite_zero hcompl_tendsto
  have hsplit : (∏' i, g i) = (∏ i ∈ u, g i) * ∏' i : (↑(u : Set ι)ᶜ : Type _), g i := by
    rw [← hm_head.tprod_mul_tprod_compl hm_compl]; congr 1; rw [tprod_fintype]
    exact Finset.prod_coe_sort u g
  have htail_bound : ‖(∏' i : (↑(u : Set ι)ᶜ : Type _), g i) - 1‖ ≤ ρ ^ (n + 1) :=
    norm_tprod_one_add_sub_one_le hcompl_tendsto (pow_nonneg hρ0 _)
      (pow_lt_one₀ hρ0 hρ1 (Nat.succ_ne_zero n)) hcompl_le
  rw [dist_eq_norm]; change ‖(∏' i, g i) - ∏ i ∈ u, g i‖ < ε
  rw [hsplit, ← mul_sub_one, norm_mul, norm_prod_one_add_eq_one (fun i _ ↦ hall_lt i), one_mul]
  exact htail_bound.trans_lt hnlt

/-- **Closure of uniform power-series convergence under sums.** If two families of power series
have uniformly bounded weighted coefficients `‖coeff k (F s)‖ ≤ M₁ * (c s) ^ k` and
`‖coeff k (G s)‖ ≤ M₂ * (c s) ^ k` with `‖z s‖ * c s ≤ ρ < 1` on `S`, then the partial sums
of `F s + G s` converge uniformly on `S` to the sum of their limits. -/
theorem tendstoUniformlyOn_sum_range_add {S : Set α} {F G : α → K⟦X⟧} {z : α → K}
    {c : α → ℝ} {M₁ M₂ ρ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hc : ∀ s ∈ S, 0 ≤ c s)
    (hF : ∀ s ∈ S, ∀ k, ‖coeff k (F s)‖ ≤ M₁ * (c s) ^ k)
    (hG : ∀ s ∈ S, ∀ k, ‖coeff k (G s)‖ ≤ M₂ * (c s) ^ k) (hz : ∀ s ∈ S, ‖z s‖ * c s ≤ ρ) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ k ∈ range N, coeff k (F s + G s) * (z s) ^ k)
      (fun s ↦
        (∑' k, coeff k (F s) * (z s) ^ k) + ∑' k, coeff k (G s) * (z s) ^ k) atTop S := by
  have hFG : ∀ s ∈ S, ∀ k, ‖coeff k (F s + G s)‖ ≤ max M₁ M₂ * (c s) ^ k := fun s hs k ↦ by
    rw [map_add]
    calc ‖coeff k (F s) + coeff k (G s)‖
        ≤ max ‖coeff k (F s)‖ ‖coeff k (G s)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max (M₁ * (c s) ^ k) (M₂ * (c s) ^ k) := max_le_max (hF s hs k) (hG s hs k)
      _ = max M₁ M₂ * (c s) ^ k := (max_mul_of_nonneg M₁ M₂ (pow_nonneg (hc s hs) k)).symm
  have hunif :=
    tendstoUniformlyOn_sum_range_coeff_mul_pow (le_max_of_le_left hM₁) hρ0 hρ1 hc hFG hz
  refine hunif.congr_right fun s hs ↦ ?_
  have hsumF := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_coeff_mul_pow_cofinite_zero hM₁ (hc s hs) hρ0 hρ1 (hF s hs) (hz s hs))
  have hsumG := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_coeff_mul_pow_cofinite_zero hM₂ (hc s hs) hρ0 hρ1 (hG s hs) (hz s hs))
  simpa [map_add, add_mul] using hsumF.tsum_add hsumG

/-- **Closure of uniform power-series convergence under products.** If two families of power
series have uniformly bounded weighted coefficients `‖coeff k (F s)‖ ≤ M₁ * (c s) ^ k` and
`‖coeff k (G s)‖ ≤ M₂ * (c s) ^ k` with `‖z s‖ * c s ≤ ρ < 1` on `S`, then the partial sums
of `F s * G s` converge uniformly on `S` to the product of their limits. -/
theorem tendstoUniformlyOn_sum_range_mul {S : Set α} {F G : α → K⟦X⟧} {z : α → K}
    {c : α → ℝ} {M₁ M₂ ρ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hc : ∀ s ∈ S, 0 ≤ c s)
    (hF : ∀ s ∈ S, ∀ k, ‖coeff k (F s)‖ ≤ M₁ * (c s) ^ k)
    (hG : ∀ s ∈ S, ∀ k, ‖coeff k (G s)‖ ≤ M₂ * (c s) ^ k) (hz : ∀ s ∈ S, ‖z s‖ * c s ≤ ρ) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ k ∈ range N, coeff k (F s * G s) * (z s) ^ k)
      (fun s ↦
        (∑' k, coeff k (F s) * (z s) ^ k) * ∑' k, coeff k (G s) * (z s) ^ k) atTop S := by
  have hFG : ∀ s ∈ S, ∀ k, ‖coeff k (F s * G s)‖ ≤ (M₁ * M₂) * (c s) ^ k := fun s hs k ↦ by
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (mul_nonneg hM₁ hM₂) (pow_nonneg (hc s hs) k)) fun p hp ↦ ?_
    calc ‖coeff p.1 (F s) * coeff p.2 (G s)‖
        = ‖coeff p.1 (F s)‖ * ‖coeff p.2 (G s)‖ := norm_mul _ _
      _ ≤ (M₁ * (c s) ^ p.1) * (M₂ * (c s) ^ p.2) :=
          mul_le_mul (hF s hs p.1) (hG s hs p.2) (norm_nonneg _)
            (mul_nonneg hM₁ (pow_nonneg (hc s hs) p.1))
      _ = (M₁ * M₂) * (c s) ^ k := by rw [← mem_antidiagonal.mp hp, pow_add]; ring
  have hunif :=
    tendstoUniformlyOn_sum_range_coeff_mul_pow (mul_nonneg hM₁ hM₂) hρ0 hρ1 hc hFG hz
  refine hunif.congr_right fun s hs ↦ ?_
  have hFt := tendsto_coeff_mul_pow_cofinite_zero hM₁ (hc s hs) hρ0 hρ1 (hF s hs) (hz s hs)
  have hGt := tendsto_coeff_mul_pow_cofinite_zero hM₂ (hc s hs) hρ0 hρ1 (hG s hs) (hz s hs)
  have hsumF := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hFt
  have hsumG := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hGt
  have hprod : (∑' k, coeff k (F s) * (z s) ^ k) * (∑' k, coeff k (G s) * (z s) ^ k) =
      ∑' k, coeff k (F s * G s) * (z s) ^ k := by
    rw [hsumF.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsumG
      (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
        (tendsto_mul_cofinite_nhds_zero hFt hGt))]
    refine tsum_congr fun k ↦ ?_
    rw [coeff_mul, sum_mul]
    exact sum_congr rfl fun p hp ↦ by rw [← mem_antidiagonal.mp hp, pow_add]; ring
  exact hprod.symm

end UniformConvergence

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Positive witness for `HasCofiniteOrderTendsto` over `ℤ`: `n ↦ X ^ (n + 1)` has cofinite
high-order vanishing and nontrivial formal infinite product `∏_{n ≥ 0} (1 + X ^ (n + 1))`. -/
theorem exists_hasCofiniteOrderTendsto_int :
    ∃ f : ℕ → ℤ⟦X⟧, HasCofiniteOrderTendsto f ∧ coeff 1 (infProdOneAdd f) = 1 := by
  let f : ℕ → ℤ⟦X⟧ := fun n ↦ X ^ (n + 1)
  have hf : HasCofiniteOrderTendsto f := fun m ↦
    (Set.finite_Iio (m + 1)).subset fun n ⟨k, hk, hne⟩ ↦ by_contra fun hge ↦
      hne (by simp [f, coeff_X_pow, show k ≠ n + 1 by simp only [Set.mem_Iio] at hge; omega])
  refine ⟨f, hf, ?_⟩
  rw [coeff_infProdOneAdd_eq_coeff_prod hf (s := {0})]
  · simp [f]
  · intro i ⟨k, hk, hne⟩
    simp only [mem_singleton]
    exact by_contra fun hi ↦ hne (by simp [f, coeff_X_pow, show k ≠ i + 1 by omega])

/-- Negative witness for `HasCofiniteOrderTendsto` over `ℤ`: the constant family `n ↦ X` fails
cofinite high-order vanishing. -/
theorem exists_not_hasCofiniteOrderTendsto_int :
    ∃ f : ℕ → ℤ⟦X⟧, ¬ HasCofiniteOrderTendsto f := by
  refine ⟨fun _ ↦ X, fun hf ↦ ?_⟩
  have h1 : {i : ℕ | ∃ k ≤ 1, coeff k (X : ℤ⟦X⟧) ≠ 0} = Set.univ := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact ⟨1, le_rfl, by simp⟩
  have hfin := hf 1
  rw [h1] at hfin
  exact Set.infinite_univ hfin

/-- Concrete ultrametric witness over `ℚ_[2]`: for `f n = X ^ (n + 1)` and `z = 2 ∈ ℚ_[2]`
(`‖2‖ = 1/2 < 1`), the formal infinite product `∏ (1 + X ^ (n + 1))` evaluates at `2` to the
convergent `2`-adic infinite product `∏' n, (1 + 2 ^ (n + 1))` of norm `1`. -/
theorem witness_infProdOneAdd_padicTwo :
    let f : ℕ → Polynomial ℚ_[2] := fun n ↦ Polynomial.X ^ (n + 1)
    HasCofiniteOrderTendsto (fun n ↦ (f n : ℚ_[2]⟦X⟧)) ∧
      ∑' k, coeff k (infProdOneAdd (fun n ↦ (f n : ℚ_[2]⟦X⟧))) * (2 : ℚ_[2]) ^ k =
        ∏' n : ℕ, (1 + (2 : ℚ_[2]) ^ (n + 1)) ∧
      ‖∏' n : ℕ, (1 + (2 : ℚ_[2]) ^ (n + 1))‖ = 1 := by
  dsimp only
  let f : ℕ → Polynomial ℚ_[2] := fun n ↦ Polynomial.X ^ (n + 1)
  have hf : HasCofiniteOrderTendsto (fun n ↦ (f n : ℚ_[2]⟦X⟧)) := fun m ↦
    (Set.finite_Iio (m + 1)).subset fun n ⟨k, hk, hne⟩ ↦ by_contra fun hge ↦
      hne (by simp [f, show k ≠ n + 1 by simp only [Set.mem_Iio] at hge; omega])
  have hbound : ∀ n k, ‖(f n).coeff k‖ ≤ (1 : ℝ) ^ k := fun n k ↦ by
    simp only [f, Polynomial.coeff_X_pow, one_pow]; split_ifs <;> simp
  have h0 : ∀ n, (f n).coeff 0 = 0 := fun n ↦ by simp [f, Polynomial.coeff_X_pow]
  have hnorm2 : ‖(2 : ℚ_[2])‖ < 1 := by
    have hp : ‖((2 : ℕ) : ℚ_[2])‖ = (2 : ℝ)⁻¹ := Padic.norm_p
    norm_num at hp; linarith
  have hz : ‖(2 : ℚ_[2])‖ * 1 < 1 := by simpa using hnorm2
  have heval : ∀ n, (f n).eval (2 : ℚ_[2]) = (2 : ℚ_[2]) ^ (n + 1) := fun n ↦ by simp [f]
  refine ⟨hf, ?_, ?_⟩
  · simpa only [heval] using
      tsum_coeff_infProdOneAdd_mul_pow_eq_tprod hf zero_le_one hbound h0 hz
  · have htend : Tendsto (fun n : ℕ ↦ (2 : ℚ_[2]) ^ (n + 1)) cofinite (𝓝 0) := by
      simpa only [heval] using tendsto_eval_cofinite_zero_of_norm_coeff_le hf zero_le_one hbound hz
    exact norm_tprod_one_add_eq_one htend fun n ↦ by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hnorm2 (Nat.succ_ne_zero n)

end Witnesses

end PowerSeries

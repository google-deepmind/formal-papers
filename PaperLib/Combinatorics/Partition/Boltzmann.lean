module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Boltzmann Measures on Integer Partitions

Fristedt's (1993) Boltzmann conditioning device for integer partitions on
`Σ n : ℕ, Nat.Partition n`: Euler's partition product, Boltzmann and uniform measures with exact
conditioning, independent geometric part multiplicities, weighted characteristic products, and
lattice Fourier inversion.

## Main declarations

- `Nat.Partition.boltzmannZ`, `boltzmannZ_pos`, `multipliable_boltzmannZ`,
  `hasSum_boltzmannWeight_exp`, `tsum_card_partition_mul_exp`: Euler's partition product.
- `Nat.Partition.boltzmannMeasure`, `uniformMeasure`, `cond_boltzmannMeasure_size_comap_eq_uniform`,
  `cond_integral_boltzmannMeasure_size`: Boltzmann/uniform measures and exact conditioning.
- `Nat.Partition.multiplicity`, `multiplicity_zero`, `multiplicity_eq_zero_of_lt`,
  `sum_toFinset_mul_multiplicity`, `hasLaw_multiplicity_boltzmannMeasure`,
  `iIndepFun_multiplicity_boltzmannMeasure`: independent geometric part multiplicities.
- `Nat.Partition.boltzmannCharFunFactor_ne_zero`, `multipliable_boltzmannCharFunFactor`,
  `integral_exp_weighted_boltzmannMeasure`, `integral_size_eq_fourier_inversion`: characteristic
  product and lattice Fourier inversion.
- `Nat.Partition.boltzmannMeasure_nonvacuity_witness`: non-vacuity witness for `boltzmannMeasure 1`.

## References

* Asaf Cohen Antonir, Asaf Shapira, *Exact Limit Theorems for Restricted Integer Partitions*,
  arXiv:2104.02692 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Nat.Partition

/-- Discrete measurable space structure on `Nat.Partition n`. -/
instance instMeasurableSpace (n : ℕ) : MeasurableSpace (Nat.Partition n) := ⊤

/-- Every subset of `Nat.Partition n` is measurable. -/
instance instDiscreteMeasurableSpace (n : ℕ) : DiscreteMeasurableSpace (Nat.Partition n) :=
  ⟨fun _ ↦ trivial⟩

/-- Every subset of `Σ n : ℕ, Nat.Partition n` is measurable. -/
instance instDiscreteMeasurableSpaceSigma : DiscreteMeasurableSpace (Σ n : ℕ, Nat.Partition n) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial⟩

/-! ### Multiplicity-Sequence Equivalence and Product-to-Sum Identities -/

private lemma partition_sigma_ext {p q : Σ n : ℕ, Nat.Partition n} (h : p.2.parts = q.2.parts) :
    p = q := by
  rcases p with ⟨_, ⟨_, _, rfl⟩⟩
  rcases q with ⟨_, ⟨_, _, rfl⟩⟩
  dsimp only at h; subst h; rfl

private def partitionEquivFinsupp : (Σ n : ℕ, Nat.Partition n) ≃ (ℕ →₀ ℕ) where
  toFun p :=
    { support := p.2.parts.toFinset.image (· - 1)
      toFun k := p.2.parts.count (k + 1)
      mem_support_toFun k := by
        simp only [Finset.mem_image, Multiset.mem_toFinset, ne_eq, Multiset.count_eq_zero, not_not]
        exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ by rwa [Nat.sub_add_cancel (p.2.parts_pos hm)],
          fun hk ↦ ⟨k + 1, hk, Nat.add_sub_cancel k 1⟩⟩ }
  invFun m :=
    let parts : Multiset ℕ := ∑ k ∈ m.support, Multiset.replicate (m k) (k + 1)
    ⟨parts.sum, ⟨parts, fun hi ↦ by
      rcases Multiset.mem_sum.mp hi with ⟨_, _, hk⟩
      rw [Multiset.mem_replicate] at hk; omega, rfl⟩⟩
  left_inv p := partition_sigma_ext <| by
    ext m; dsimp only; rw [Multiset.count_sum']
    by_cases hmem : m ∈ p.2.parts
    · rw [Finset.sum_eq_single (m - 1)
        (fun _ _ hk ↦ by rw [Multiset.count_replicate]; split_ifs <;> [omega; rfl])
        (fun h ↦ (h (Finset.mem_image.mpr ⟨m, Multiset.mem_toFinset.mpr hmem, rfl⟩)).elim)]
      simp [Nat.sub_add_cancel (p.2.parts_pos hmem)]
    · rw [Multiset.count_eq_zero.mpr hmem]; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [Multiset.count_replicate]; split_ifs with h <;>
          [subst h; rfl]; exact Multiset.count_eq_zero.mpr hmem
  right_inv m := by
    ext k; simp only [Finsupp.coe_mk]; rw [Multiset.count_sum']
    by_cases hk : k ∈ m.support
    · rw [Finset.sum_eq_single k
        (fun _ _ _ ↦ by rw [Multiset.count_replicate]; split_ifs <;> [omega; rfl])
        (fun h ↦ (h hk).elim)]; simp
    · rw [Finsupp.notMem_support_iff.mp hk]; exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Multiset.count_replicate]; split_ifs with h <;> [skip; rfl]
        exact (hk ((show j = k by omega) ▸ hj)).elim

private lemma partitionEquivFinsupp_sum_size (p : Σ n : ℕ, Nat.Partition n) :
    ∑ k ∈ (partitionEquivFinsupp p).support, (partitionEquivFinsupp p k) * (k + 1) = p.1 := by
  simpa [partitionEquivFinsupp, Multiset.sum_sum, Multiset.sum_replicate] using
    congrArg Sigma.fst (partitionEquivFinsupp.left_inv p)

private lemma multipliable_one_sub_inv_of_summable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {w : ℕ → 𝕜} (hw1 : ∀ k, ‖w k‖ < 1)
    (hsum : Summable (fun k ↦ ‖w k‖)) :
    Multipliable (fun k : ℕ ↦ (1 - w k)⁻¹) ∧ (∏' k : ℕ, (1 - w k)) ≠ 0 := by
  have hne : ∏' k : ℕ, (1 - w k) ≠ 0 := by
    simpa only [sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable (f := fun k ↦ -w k)
      (fun k h0 ↦ by have hwk : w k = 1 := by linear_combination -h0
                     have := hw1 k; simp [hwk] at this)
      (by simpa only [norm_neg] using hsum)
  exact ⟨((multipliable_one_sub_of_summable hsum).hasProd.inv₀ hne).multipliable, hne⟩

private noncomputable def finsuppOfFin (N : ℕ) (f : Fin N → ℕ) : ℕ →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm f).mapDomain Fin.val

private lemma finsuppOfFin_apply_lt (N : ℕ) (f : Fin N → ℕ) {k : ℕ} (hk : k < N) :
    finsuppOfFin N f k = f ⟨k, hk⟩ := by
  simpa [finsuppOfFin] using Finsupp.mapDomain_apply_of_injective Fin.val_injective
    (Finsupp.equivFunOnFinite.symm f) ⟨k, hk⟩

private lemma finsuppOfFin_apply_ge (N : ℕ) (f : Fin N → ℕ) {k : ℕ} (hk : N ≤ k) :
    finsuppOfFin N f k = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ fun ⟨⟨_, _⟩, _⟩ ↦ by omega

private lemma finsuppOfFin_injective (N : ℕ) : Function.Injective (finsuppOfFin N) :=
  fun _ _ h ↦ funext fun ⟨k, hk⟩ ↦ by
    simpa [finsuppOfFin_apply_lt N _ hk] using congrArg (fun m : ℕ →₀ ℕ ↦ m k) h

private lemma hasSum_prod_fin_nonneg (N : ℕ) {f : ℕ → ℕ → ℝ}
    (hf0 : ∀ k < N, ∀ j, 0 ≤ f k j) (hfsum : ∀ k < N, Summable (f k)) :
    HasSum (fun g : Fin N → ℕ ↦ ∏ k : Fin N, f k (g k))
      (∏ k ∈ Finset.range N, ∑' j : ℕ, f k j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ihN := ih (fun k hk ↦ hf0 k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hfsum k (Nat.lt_succ_of_lt hk))
    rw [Finset.prod_range_succ]
    have hprod := ihN.mul (hfsum N (Nat.lt_succ_self N)).hasSum <|
      ihN.summable.mul_of_nonneg (hfsum N (Nat.lt_succ_self N))
        (fun _ ↦ Finset.prod_nonneg fun k _ ↦ hf0 k (Nat.lt_succ_of_lt k.isLt) _)
        (hf0 N (Nat.lt_succ_self N))
    let e : ((Fin N → ℕ) × ℕ) ≃ (Fin (N + 1) → ℕ) :=
      ⟨fun p ↦ Fin.snoc p.1 p.2, fun f ↦ (Fin.init f, f (Fin.last N)),
        fun _ ↦ by ext <;> simp [Fin.init_snoc, Fin.snoc_last], Fin.snoc_init_self⟩
    exact e.hasSum_iff.mp <| hprod.congr_fun fun _ ↦ by simp [e, Fin.prod_univ_castSucc]

private lemma hasSum_finsupp_prod_cylinder {r : ℕ → ℝ}
    (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∀ k, r k < 1)
    (hsum : Summable r) (S : Finset ℕ) (A : ℕ → Set ℕ) :
    HasSum (Set.indicator {m : ℕ →₀ ℕ | ∀ k ∈ S, m k ∈ A k}
        (fun m : ℕ →₀ ℕ ↦ ∏ k ∈ m.support, (r k) ^ (m k)))
      ((∏ k ∈ S, (1 - r k) * ∑' j : ℕ, Set.indicator (A k) (fun j ↦ (r k) ^ j) j) *
        ∏' k : ℕ, (1 - r k)⁻¹) := by
  classical
  let g : ℕ → ℕ → ℝ := fun k j ↦ Set.indicator (A k) (fun j ↦ (r k) ^ j) j
  let f : ℕ → ℕ → ℝ := fun k j ↦ if k ∈ S then g k j else (r k) ^ j
  have hg0 : ∀ k j, 0 ≤ g k j := fun k j ↦
    Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (hr0 k) _) j
  have hf0 : ∀ k j, 0 ≤ f k j := fun k j ↦ by
    dsimp only [f]; split_ifs <;> [exact hg0 k j; exact pow_nonneg (hr0 k) j]
  have hfsum : ∀ k, Summable (f k) := fun k ↦
    (summable_geometric_of_lt_one (hr0 k) (hr1 k)).of_nonneg_of_le (hf0 k) fun j ↦ by
      dsimp only [f, g]; split_ifs
      · rw [Set.indicator_apply]; split_ifs <;> [exact le_rfl; exact pow_nonneg (hr0 k) j]
      · exact le_rfl
  let c : ℝ := ∏ k ∈ S, (1 - r k) * ∑' j : ℕ, g k j
  refine (?_ : HasSum (fun m : ℕ →₀ ℕ ↦ ∏ k ∈ m.support ∪ S, f k (m k))
    (c * ∏' k : ℕ, (1 - r k)⁻¹)).congr_fun fun m ↦ by
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs with h
      · symm; rw [← Finset.prod_subset Finset.subset_union_left fun k _ hnm ↦ by
          have hm0 := Finsupp.notMem_support_iff.mp hnm
          dsimp only [f, g]; split_ifs with hkS <;>
            [rw [Set.indicator_of_mem (h k hkS), hm0, pow_zero]; rw [hm0, pow_zero]]]
        exact Finset.prod_congr rfl fun k _ ↦ by
          dsimp only [f, g]; split_ifs with hkS <;> [exact Set.indicator_of_mem (h k hkS) _; rfl]
      · push Not at h; rcases h with ⟨k, hkS, hkA⟩
        exact (Finset.prod_eq_zero (Finset.mem_union_right _ hkS)
          (by simp [f, g, hkS, Set.indicator_of_notMem hkA])).symm
  have hc0 : 0 ≤ c := Finset.prod_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (hr1 k).le) (tsum_nonneg (hg0 k))
  have htsum_eq : ∀ N : ℕ, S ⊆ Finset.range N →
      (∏ k ∈ Finset.range N, ∑' j : ℕ, f k j) =
        c * ∏ k ∈ Finset.range N, (1 - r k)⁻¹ := by
    intro N hSN
    have hfac : ∀ k ∈ Finset.range N, ∑' j : ℕ, f k j =
        (if k ∈ S then (1 - r k) * ∑' j : ℕ, g k j else 1) * (1 - r k)⁻¹ := fun k _ ↦ by
      by_cases hk : k ∈ S <;> simp only [f, hk, ↓reduceIte]
      · rw [mul_comm (1 - r k), mul_assoc, mul_inv_cancel₀ (sub_pos.mpr (hr1 k)).ne', mul_one]
      · rw [one_mul, tsum_geometric_of_lt_one (hr0 k) (hr1 k)]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib,
      ← Finset.prod_subset hSN fun _ _ hk ↦ by simp [hk]]
    congr 1; exact Finset.prod_congr rfl fun _ hk ↦ by simp [hk]
  have hprod_tendsto : Tendsto (fun N ↦ c * ∏ k ∈ Finset.range N, (1 - r k)⁻¹)
      atTop (𝓝 (c * ∏' k : ℕ, (1 - r k)⁻¹)) :=
    ((multipliable_one_sub_inv_of_summable
      (fun k ↦ by rw [Real.norm_of_nonneg (hr0 k)]; exact hr1 k)
      (hsum.congr fun k ↦
        (Real.norm_of_nonneg (hr0 k)).symm)).1.hasProd.tendsto_prod_nat).const_mul c
  have hmono : Monotone (fun N ↦ c * ∏ k ∈ Finset.range N, (1 - r k)⁻¹) :=
    monotone_nat_of_le_succ fun N ↦ by
      rw [Finset.prod_range_succ, ← mul_assoc]
      exact le_mul_of_one_le_right
        (mul_nonneg hc0 (Finset.prod_nonneg fun k _ ↦ inv_nonneg.mpr (by linarith [hr1 k])))
        ((one_le_inv₀ (by linarith [hr1 N])).mpr (by linarith [hr0 N]))
  have hprod_ofFin : ∀ N : ℕ, S ⊆ Finset.range N → ∀ g' : Fin N → ℕ,
      ∏ k ∈ (finsuppOfFin N g').support ∪ S, f k (finsuppOfFin N g' k) =
        ∏ k : Fin N, f k (g' k) := fun N hSN g' ↦ by
    have hsup : (finsuppOfFin N g').support ⊆ Finset.range N := fun k hk ↦
      Finset.mem_range.mpr <| by
        by_contra h
        exact Finsupp.mem_support_iff.mp hk (finsuppOfFin_apply_ge N g' (Nat.le_of_not_lt h))
    rw [Finset.prod_subset (Finset.union_subset hsup hSN) fun k _ hk ↦ by
        have hkS : k ∉ S := fun h ↦ hk (Finset.mem_union_right _ h)
        have hkm := Finsupp.notMem_support_iff.mp fun h ↦ hk (Finset.mem_union_left _ h)
        simp [f, hkS, hkm],
      ← Fin.prod_univ_eq_prod_range (fun k ↦ f k (finsuppOfFin N g' k)) N]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [finsuppOfFin_apply_lt N g' k.isLt]
  have hnn : ∀ m : ℕ →₀ ℕ, 0 ≤ ∏ k ∈ m.support ∪ S, f k (m k) :=
    fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _ _
  have hbound : ∀ F : Finset (ℕ →₀ ℕ),
      ∑ m ∈ F, ∏ k ∈ m.support ∪ S, f k (m k) ≤
        c * ∏' k : ℕ, (1 - r k)⁻¹ := fun F ↦ by
    let N : ℕ := max ((F.biUnion Finsupp.support).sup id + 1) (S.sup id + 1)
    have hSN : S ⊆ Finset.range N := fun _ hk ↦ Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) (le_max_right _ _))
    have hhas := hasSum_prod_fin_nonneg N (fun k _ ↦ hf0 k) (fun k _ ↦ hfsum k)
    let embed : (Fin N → ℕ) ↪ (ℕ →₀ ℕ) :=
      ⟨finsuppOfFin N, finsuppOfFin_injective N⟩
    have hF_sub : F ⊆ (F.image (fun m : ℕ →₀ ℕ ↦ fun k : Fin N ↦ m k)).map embed :=
      fun m hm ↦ Finset.mem_map.mpr
        ⟨fun k : Fin N ↦ m k, Finset.mem_image_of_mem _ hm, Finsupp.ext fun k ↦ by
          by_cases hk : k < N
          · simpa [embed] using finsuppOfFin_apply_lt N _ hk
          · simp only [embed, Function.Embedding.coeFn_mk,
              finsuppOfFin_apply_ge N _ (Nat.le_of_not_lt hk)]
            exact (Finsupp.notMem_support_iff.mp fun h ↦ hk <| lt_of_lt_of_le
              (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨m, hm, h⟩)))
              (le_max_left _ _)).symm⟩
    refine ((Finset.sum_le_sum_of_subset_of_nonneg hF_sub fun _ _ _ ↦ hnn _).trans ?_).trans
      (ge_of_tendsto hprod_tendsto (eventually_atTop.mpr ⟨N, fun _ hM ↦ hmono hM⟩))
    dsimp only
    rw [Finset.sum_map, ← htsum_eq N hSN, ← hhas.tsum_eq,
      show (Finset.image (fun m : ℕ →₀ ℕ ↦ fun k : Fin N ↦ m k) F).sum
          (fun g' ↦ ∏ k ∈ (embed g').support ∪ S, f k (embed g' k)) =
        ∑ g' ∈ F.image _, ∏ k : Fin N, f k (g' k) from
          Finset.sum_congr rfl fun g' _ ↦ hprod_ofFin N hSN g']
    exact hhas.summable.sum_le_tsum _ fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hf0 _ _
  have hsummable := summable_of_sum_le hnn hbound
  have hge : c * ∏' k : ℕ, (1 - r k)⁻¹ ≤
      ∑' m : ℕ →₀ ℕ, ∏ k ∈ m.support ∪ S, f k (m k) := by
    refine le_of_tendsto hprod_tendsto (eventually_atTop.mpr ⟨S.sup id + 1, fun N hN ↦ ?_⟩)
    have hSN : S ⊆ Finset.range N := fun _ hk ↦
      Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) hN)
    have hhas := hasSum_prod_fin_nonneg N (fun k _ ↦ hf0 k) (fun k _ ↦ hfsum k)
    rw [← htsum_eq N hSN, ← hhas.tsum_eq]
    exact hhas.summable.tsum_le_tsum_of_inj (finsuppOfFin N) (finsuppOfFin_injective N)
      (fun m _ ↦ hnn m) (fun g' ↦ (hprod_ofFin N hSN g').symm.le) hsummable
  exact (le_antisymm (le_of_tendsto hsummable.hasSum (Eventually.of_forall hbound)) hge) ▸
    hsummable.hasSum

/-! ### Boltzmann Partition Function, Measures, and Exact Conditioning -/

/-- Euler's partition generating function `Z(t) = ∏_{k ≥ 1} (1 - e^{-tk})^{-1}`. -/
noncomputable def boltzmannZ (t : ℝ) : ℝ := ∏' k : ℕ, (1 - Real.exp (-t * (k + 1)))⁻¹

/-- Definitional equality for `Nat.Partition.boltzmannZ`. -/
lemma boltzmannZ_def (t : ℝ) :
    boltzmannZ t = ∏' k : ℕ, (1 - Real.exp (-t * (k + 1)))⁻¹ := rfl

private lemma exp_neg_mul_succ_lt_one {t : ℝ} (ht : 0 < t) (k : ℕ) :
    Real.exp (-t * (k + 1)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)

/-- For `t > 0`, the Boltzmann geometric ratios `k ↦ e^{-t(k + 1)}` are summable. -/
theorem summable_exp_neg_mul_succ {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ Real.exp (-t * (k + 1))) :=
  ((summable_geometric_of_lt_one (Real.exp_nonneg (-t))
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (Real.exp (-t))).congr fun k ↦ by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

private lemma hasProd_boltzmannZ {t : ℝ} (ht : 0 < t) :
    0 < ∏' k : ℕ, (1 - Real.exp (-t * (k + 1))) ∧
      HasProd (fun k : ℕ ↦ (1 - Real.exp (-t * (k + 1)))⁻¹)
        (∏' k : ℕ, (1 - Real.exp (-t * (k + 1))))⁻¹ := by
  have hlog : Summable fun k : ℕ ↦ Real.log (1 - Real.exp (-t * (k + 1))) := by
    simpa only [sub_eq_add_neg] using
      Real.summable_log_one_add_of_summable (summable_exp_neg_mul_succ ht).neg
  have hpos : 0 < ∏' k : ℕ, (1 - Real.exp (-t * (k + 1))) := by
    rw [← Real.rexp_tsum_eq_tprod (fun k ↦ sub_pos.mpr (exp_neg_mul_succ_lt_one ht k)) hlog]
    exact Real.exp_pos _
  exact ⟨hpos, (multipliable_one_sub_of_summable (f := fun k : ℕ ↦ Real.exp (-t * (k + 1))) <|
    (summable_exp_neg_mul_succ ht).congr fun _ ↦
      (Real.norm_of_nonneg (Real.exp_nonneg _)).symm).hasProd.inv₀ hpos.ne'⟩

/-- For `t > 0`, the infinite product defining `boltzmannZ t` converges. -/
theorem multipliable_boltzmannZ {t : ℝ} (ht : 0 < t) :
    Multipliable (fun k : ℕ ↦ (1 - Real.exp (-t * (k + 1)))⁻¹) :=
  (hasProd_boltzmannZ ht).2.multipliable

/-- For `t > 0`, `boltzmannZ t > 0`. -/
theorem boltzmannZ_pos {t : ℝ} (ht : 0 < t) : 0 < boltzmannZ t := by
  rw [boltzmannZ_def, (hasProd_boltzmannZ ht).2.tprod_eq]
  exact inv_pos.mpr (hasProd_boltzmannZ ht).1

private lemma prod_exp_neg_partitionEquivFinsupp (t : ℝ) (p : Σ n : ℕ, Nat.Partition n) :
    ∏ k ∈ (partitionEquivFinsupp p).support,
        (Real.exp (-t * (k + 1))) ^ (partitionEquivFinsupp p k) = Real.exp (-t * p.1) := by
  have hpow : ∀ k : ℕ, (Real.exp (-t * (k + 1))) ^ (partitionEquivFinsupp p k) =
      Real.exp (-t * ((partitionEquivFinsupp p k : ℝ) * (k + 1))) := fun _ ↦ by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  simp_rw [hpow, ← Real.exp_sum, ← Finset.mul_sum]
  congr 2; exact_mod_cast partitionEquivFinsupp_sum_size p

/-- Euler's partition identity: for `t > 0`, the Boltzmann weights `e^{-t |λ|}` over all integer
partitions sum to `boltzmannZ t`. -/
theorem hasSum_boltzmannWeight_exp {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : Σ n : ℕ, Nat.Partition n ↦ Real.exp (-t * p.1)) (boltzmannZ t) := by
  have h := hasSum_finsupp_prod_cylinder (r := fun k ↦ Real.exp (-t * (k + 1)))
    (fun _ ↦ Real.exp_nonneg _) (exp_neg_mul_succ_lt_one ht) (summable_exp_neg_mul_succ ht)
    ∅ (fun _ ↦ Set.univ)
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true,
    Set.indicator_univ, Finset.prod_empty, one_mul, ← boltzmannZ_def] at h
  exact (partitionEquivFinsupp.hasSum_iff.mpr h).congr_fun
    fun p ↦ (prod_exp_neg_partitionEquivFinsupp t p).symm

/-- Grouping Euler's partition identity by size gives `∑' n, p(n) e^{-tn} = boltzmannZ t`. -/
theorem tsum_card_partition_mul_exp {t : ℝ} (ht : 0 < t) :
    ∑' n : ℕ, (Fintype.card (Nat.Partition n) : ℝ) * Real.exp (-t * n) = boltzmannZ t := by
  have hsum := hasSum_boltzmannWeight_exp ht
  rw [← hsum.tsum_eq, hsum.summable.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  exact tsum_congr fun _ ↦ by simp [tsum_fintype]

/-- Boltzmann probability measure on all partitions for `t > 0`, extended by `0` for `t ≤ 0`. -/
noncomputable def boltzmannMeasure (t : ℝ) : Measure (Σ n : ℕ, Nat.Partition n) :=
  if 0 < t then
    Measure.count.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-t * p.1) / boltzmannZ t))
  else 0

/-- Definitional equality for `Nat.Partition.boltzmannMeasure`. -/
lemma boltzmannMeasure_def (t : ℝ) :
    boltzmannMeasure t =
      if 0 < t then
        Measure.count.withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-t * p.1) / boltzmannZ t))
      else 0 := rfl

/-- For `t ≤ 0`, `boltzmannMeasure t` is totalized to the zero measure. -/
@[simp] lemma boltzmannMeasure_of_nonpos {t : ℝ} (ht : t ≤ 0) : boltzmannMeasure t = 0 := by
  rw [boltzmannMeasure_def]; split_ifs with h <;> [linarith; rfl]

/-- For `t > 0`, the Boltzmann mass of a single partition `p` is `e^{-t |p|} / Z(t)`. -/
@[simp] lemma boltzmannMeasure_singleton {t : ℝ} (ht : 0 < t) (p : Σ n : ℕ, Nat.Partition n) :
    boltzmannMeasure t {p} = ENNReal.ofReal (Real.exp (-t * p.1) / boltzmannZ t) := by
  simp only [boltzmannMeasure_def, ht, ↓reduceIte]
  rw [withDensity_apply _ (MeasurableSet.singleton p), Measure.restrict_singleton]; simp

/-- For `t > 0`, `boltzmannMeasure t` is a probability measure. -/
theorem isProbabilityMeasure_boltzmannMeasure {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (boltzmannMeasure t) := ⟨by
  simp only [boltzmannMeasure_def, ht, ↓reduceIte]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count]
  have hsum := (hasSum_boltzmannWeight_exp ht).div_const (boltzmannZ t)
  rw [div_self (boltzmannZ_pos ht).ne'] at hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ div_nonneg (Real.exp_nonneg _)
    (boltzmannZ_pos ht).le) hsum.summable, hsum.tsum_eq, ENNReal.ofReal_one]⟩

private lemma set_size_eq_finset_map (n : ℕ) :
    {p : Σ m : ℕ, Nat.Partition m | p.1 = n} =
      (((Finset.univ : Finset (Nat.Partition n)).map ⟨Sigma.mk n, sigma_mk_injective⟩ :
        Finset (Σ m : ℕ, Nat.Partition m)) : Set (Σ m : ℕ, Nat.Partition m)) := by
  ext ⟨m, q⟩; simp only [Set.mem_ofPred_eq, Finset.coe_map, Set.mem_image, Finset.coe_univ,
    Set.mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun h ↦ h ▸ ⟨q, rfl⟩, fun ⟨_, hq⟩ ↦ congrArg Sigma.fst hq.symm⟩

/-- For `t > 0`, the Boltzmann probability of having total size `n` is `p(n) e^{-tn} / Z(t)`. -/
theorem boltzmannMeasure_size_eq {t : ℝ} (ht : 0 < t) (n : ℕ) :
    boltzmannMeasure t {p : Σ m : ℕ, Nat.Partition m | p.1 = n} =
      ENNReal.ofReal
        ((Fintype.card (Nat.Partition n) : ℝ) * Real.exp (-t * n) / boltzmannZ t) := by
  rw [set_size_eq_finset_map n, ← sum_measure_singleton, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, boltzmannMeasure_singleton ht]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]

/-- For `t > 0` and every `n : ℕ`, `{p | p.1 = n}` has strictly positive Boltzmann probability. -/
theorem boltzmannMeasure_size_pos {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < boltzmannMeasure t {p : Σ m : ℕ, Nat.Partition m | p.1 = n} := by
  rw [boltzmannMeasure_size_eq ht n, ENNReal.ofReal_pos]
  exact _root_.div_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Real.exp_pos _))
    (boltzmannZ_pos ht)

/-- The uniform probability measure on `Nat.Partition n`. -/
noncomputable def uniformMeasure (n : ℕ) : Measure (Nat.Partition n) :=
  (Fintype.card (Nat.Partition n) : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional equality for `Nat.Partition.uniformMeasure`. -/
lemma uniformMeasure_def (n : ℕ) :
    uniformMeasure n = (Fintype.card (Nat.Partition n) : ℝ≥0∞)⁻¹ • Measure.count := rfl

/-- The uniform mass of any singleton partition of `n` is `p(n)⁻¹`. -/
@[simp] lemma uniformMeasure_singleton (n : ℕ) (p : Nat.Partition n) :
    uniformMeasure n {p} = (Fintype.card (Nat.Partition n) : ℝ≥0∞)⁻¹ := by
  rw [uniformMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

/-- `uniformMeasure n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_uniformMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformMeasure n) := ⟨by
  rw [uniformMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    smul_eq_mul]
  simpa using ENNReal.inv_mul_cancel (a := (Fintype.card (Nat.Partition n) : ℝ≥0∞))
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)⟩

/-- The real uniform probability of a set `s` of partitions of `n` is `|s| / p(n)`. -/
theorem uniformMeasure_real_set (n : ℕ) (s : Set (Nat.Partition n)) :
    (uniformMeasure n).real s = (s.ncard : ℝ) / (Fintype.card (Nat.Partition n) : ℝ) := by
  rw [measureReal_def, uniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.count_apply_finite s s.toFinite, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]

/-- Exact conditioning: conditioning `boltzmannMeasure t` on `{p | p.1 = n}` and pulling back along
`Sigma.mk n` yields `uniformMeasure n`, independently of `t > 0`. -/
theorem cond_boltzmannMeasure_size_comap_eq_uniform {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (boltzmannMeasure t)[| {p : Σ m : ℕ, Nat.Partition m | p.1 = n}].comap (Sigma.mk n) =
      uniformMeasure n := by
  refine Measure.ext_of_singleton fun lam ↦ ?_
  rw [Measure.comap_apply (Sigma.mk n) sigma_mk_injective
    (fun _ _ ↦ MeasurableSet.of_discrete) _ (MeasurableSet.singleton lam),
    Set.image_singleton, cond_apply MeasurableSet.of_discrete (boltzmannMeasure t) {⟨n, lam⟩},
    show {p : Σ m : ℕ, Nat.Partition m | p.1 = n} ∩ {⟨n, lam⟩} = {⟨n, lam⟩} by
      ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h], h⟩⟩,
    boltzmannMeasure_size_eq ht n, boltzmannMeasure_singleton ht, uniformMeasure_singleton,
    mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (_root_.div_pos (Real.exp_pos _)
      (boltzmannZ_pos ht))).ne' ENNReal.ofReal_ne_top, mul_one]

/-- Exact conditioning integral identity on `{p | p.1 = n}`. -/
theorem cond_integral_boltzmannMeasure_size {t : ℝ} (ht : 0 < t) (n : ℕ)
    (g : (Σ m : ℕ, Nat.Partition m) → ℂ) :
    (∫ p in {p : Σ m : ℕ, Nat.Partition m | p.1 = n}, g p ∂boltzmannMeasure t) /
        ((boltzmannMeasure t).real {p : Σ m : ℕ, Nat.Partition m | p.1 = n} : ℂ) =
      ∫ lam, g ⟨n, lam⟩ ∂uniformMeasure n := by
  let _ := isProbabilityMeasure_boltzmannMeasure ht
  rw [set_size_eq_finset_map n, setIntegral_finset _ IntegrableOn.finset, Finset.sum_map,
    integral_countable Integrable.of_finite, tsum_fintype, ← set_size_eq_finset_map n,
    measureReal_def, boltzmannMeasure_size_eq ht n,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
      (boltzmannZ_pos ht).le), Finset.sum_div]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, measureReal_def, boltzmannMeasure_singleton ht,
    uniformMeasure_singleton, ENNReal.toReal_ofReal (div_nonneg (Real.exp_nonneg _)
      (boltzmannZ_pos ht).le), ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  have hcard : ((Fintype.card (Nat.Partition n) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := Nat.Partition n)
  have hexp : (Real.exp (-t * n) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-t * n)).ne'
  have hZ : (boltzmannZ t : ℂ) ≠ 0 := by exact_mod_cast (boltzmannZ_pos ht).ne'
  push_cast; field_simp

/-! ### Independent Geometric Multiplicities -/

/-- The multiplicity of part `k` in a partition `p : Σ n : ℕ, Nat.Partition n`. -/
def multiplicity (k : ℕ) (p : Σ n : ℕ, Nat.Partition n) : ℕ := p.2.parts.count k

/-- Definitional equality for `Nat.Partition.multiplicity`. -/
lemma multiplicity_def (k : ℕ) (p : Σ n : ℕ, Nat.Partition n) :
    multiplicity k p = p.2.parts.count k := rfl

/-- Zero never occurs as a part of a partition. -/
@[simp] lemma multiplicity_zero (p : Σ n : ℕ, Nat.Partition n) : multiplicity 0 p = 0 :=
  Multiset.count_eq_zero.mpr fun h ↦ (p.2.parts_pos h).ne' rfl

/-- Any part strictly larger than the size of a partition has multiplicity zero. -/
theorem multiplicity_eq_zero_of_lt {p : Σ n : ℕ, Nat.Partition n} {k : ℕ} (hk : p.1 < k) :
    multiplicity k p = 0 :=
  Multiset.count_eq_zero.mpr fun h ↦ absurd (p.2.le_of_mem_parts h) (not_le.mpr hk)

/-- The size of a partition equals the weighted sum of its distinct parts by multiplicity. -/
theorem sum_toFinset_mul_multiplicity (p : Σ n : ℕ, Nat.Partition n) :
    ∑ k ∈ p.2.parts.toFinset, ((k : ℝ) * (multiplicity k p : ℝ)) = (p.1 : ℝ) := by
  have hnat : ∑ k ∈ p.2.parts.toFinset, k * multiplicity k p = p.1 := by
    have hms := congrArg Multiset.sum (Multiset.toFinset_sum_count_nsmul_eq p.2.parts)
    rw [Multiset.sum_sum, p.2.parts_sum] at hms
    simpa [multiplicity_def, Multiset.sum_nsmul, Multiset.sum_singleton, smul_eq_mul,
      mul_comm] using hms
  exact_mod_cast hnat

/-- For `t > 0` and `k ≥ 1`, the geometric parameter `1 - e^{-tk}` lies in `[0, 1]`. -/
lemma one_sub_exp_neg_mul_mem_unitInterval {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    1 - Real.exp (-t * k) ∈ Set.Icc (0 : ℝ) 1 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  exact ⟨by linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -t * k < 0)],
    by linarith [Real.exp_pos (-t * k)]⟩

/-- For `t > 0` and every `k : ℕ`, the geometric parameter `1 - e^{-t(k + 1)}` is nonzero in
`unitInterval`. -/
theorem one_sub_exp_succ_ne_zero {t : ℝ} (ht : 0 < t) (k : ℕ) :
    (⟨1 - Real.exp (-t * ((k + 1 : ℕ) : ℝ)),
      one_sub_exp_neg_mul_mem_unitInterval ht (Nat.succ_le_succ (Nat.zero_le k))⟩ :
      unitInterval) ≠ 0 := fun h0 ↦ by
  have hval : 1 - Real.exp (-t * (k + 1)) = 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using congrArg Subtype.val h0
  linarith [exp_neg_mul_succ_lt_one ht k, hval]

private lemma boltzmannMeasure_cylinder {t : ℝ} (ht : 0 < t)
    (S : Finset ℕ) (A : ℕ → Set ℕ) :
    boltzmannMeasure t
        {p : Σ n : ℕ, Nat.Partition n | ∀ k ∈ S, multiplicity (k + 1) p ∈ A k} =
      ∏ k ∈ S, geometricMeasure ⟨1 - Real.exp (-t * ((k + 1 : ℕ) : ℝ)),
          one_sub_exp_neg_mul_mem_unitInterval ht (Nat.succ_le_succ (Nat.zero_le k))⟩ (A k) := by
  classical
  let r : ℕ → ℝ := fun k ↦ Real.exp (-t * (k + 1))
  let g : ℕ → ℕ → ℝ := fun k j ↦ Set.indicator (A k) (fun j ↦ (r k) ^ j) j
  let E := {p : Σ n : ℕ, Nat.Partition n | ∀ k ∈ S, multiplicity (k + 1) p ∈ A k}
  have hr0 : ∀ k, 0 ≤ r k := fun _ ↦ Real.exp_nonneg _
  have hr1 : ∀ k, r k < 1 := exp_neg_mul_succ_lt_one ht
  have hg0 : ∀ k j, 0 ≤ g k j := fun k j ↦
    Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (hr0 k) _) j
  have hZpos := boltzmannZ_pos ht
  have hsum := (hasSum_finsupp_prod_cylinder hr0 hr1 (summable_exp_neg_mul_succ ht) S A).div_const
    (boltzmannZ t)
  rw [← boltzmannZ_def, mul_div_cancel_right₀ _ hZpos.ne'] at hsum
  have hlhs : boltzmannMeasure t E =
      ENNReal.ofReal (∏ k ∈ S, (1 - r k) * ∑' j : ℕ, g k j) := by
    simp only [boltzmannMeasure_def, ht, ↓reduceIte]
    rw [withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete, lintegral_count, ← hsum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun m ↦ div_nonneg
        (Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun k _ ↦ pow_nonneg (hr0 k) _) m)
        hZpos.le) hsum.summable, ← partitionEquivFinsupp.tsum_eq]
    refine tsum_congr fun p ↦ ?_
    have hmem : p ∈ E ↔
        partitionEquivFinsupp p ∈ {m : ℕ →₀ ℕ | ∀ k ∈ S, m k ∈ A k} := Iff.rfl
    by_cases hp : p ∈ E
    · simp only [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.mp hp)]
      dsimp only [r]; rw [prod_exp_neg_partitionEquivFinsupp t p]
    · simp only [Set.indicator_of_notMem hp, Set.indicator_of_notMem (hmem.not.mp hp),
        zero_div, ENNReal.ofReal_zero]
  rw [hlhs, ENNReal.ofReal_prod_of_nonneg fun k _ ↦
    mul_nonneg (sub_nonneg.mpr (hr1 k).le) (tsum_nonneg (hg0 k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hrk : Real.exp (-t * ((k + 1 : ℕ) : ℝ)) = r k := by
    simp only [r, Nat.cast_add, Nat.cast_one]
  have hgs : Summable (g k) :=
    (summable_geometric_of_lt_one (hr0 k) (hr1 k)).of_nonneg_of_le (hg0 k) fun j ↦ by
      dsimp only [g]; rw [Set.indicator_apply]; split_ifs <;> [exact le_rfl; positivity]
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (sub_nonneg.mpr (hr1 k).le) (hg0 k j)) (hgs.mul_left _),
    ← Measure.sum_smul_dirac (geometricMeasure _), Measure.sum_apply _ MeasurableSet.of_discrete]
  refine tsum_congr fun j ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    geometricMeasure_singleton (one_sub_exp_succ_ne_zero ht k) j]
  dsimp only [g]; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs
  · simp only [smul_eq_mul, Pi.one_apply, mul_one, hrk, sub_sub_cancel, mul_comm (1 - r k)]
  · simp

/-- Under `boltzmannMeasure t` (`t > 0`), `multiplicity k` (`k ≥ 1`) has law
`geometricMeasure (1 - e^{-tk})`. -/
theorem hasLaw_multiplicity_boltzmannMeasure {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (multiplicity k)
      (geometricMeasure ⟨1 - Real.exp (-t * k), one_sub_exp_neg_mul_mem_unitInterval ht hk⟩)
      (boltzmannMeasure t) where
  aemeasurable := Measurable.of_discrete.aemeasurable
  map_eq := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete hs,
      show multiplicity (m + 1) ⁻¹' s =
          {p | ∀ k ∈ ({m} : Finset ℕ), multiplicity (k + 1) p ∈ s}
        by ext p; simp]
    simpa only [Finset.prod_singleton] using boltzmannMeasure_cylinder ht {m} (fun _ ↦ s)

/-- Under `boltzmannMeasure t` (`t > 0`), `(multiplicity k)_{k : ℕ+}` are mutually independent. -/
theorem iIndepFun_multiplicity_boltzmannMeasure {t : ℝ} (ht : 0 < t) :
    iIndepFun (fun k : ℕ+ ↦ multiplicity k) (boltzmannMeasure t) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  let S' : Finset ℕ := S.image (fun k : ℕ+ ↦ (k : ℕ) - 1)
  let A : ℕ → Set ℕ := fun m ↦ sets ⟨m + 1, Nat.succ_pos m⟩
  have hk1 : ∀ k : ℕ+, (k : ℕ) - 1 + 1 = k := fun k ↦
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr k.ne_zero)
  have hmk : ∀ k : ℕ+, (⟨(k : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k := fun k ↦
    Subtype.ext (hk1 k)
  have hset_eq : (⋂ k ∈ S, multiplicity (k : ℕ) ⁻¹' sets k) =
      {p | ∀ m ∈ S', multiplicity (m + 1) p ∈ A m} := by
    ext p; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, S', Finset.mem_image]
    refine ⟨fun h m ⟨k, hkS, hkm⟩ ↦ ?_, fun h k hkS ↦ ?_⟩
    · subst hkm; dsimp only [A]; rw [hmk k, hk1 k]; exact h k hkS
    · have hmem := h ((k : ℕ) - 1) ⟨k, hkS, rfl⟩; dsimp only [A] at hmem
      rwa [hmk k, hk1 k] at hmem
  rw [hset_eq, boltzmannMeasure_cylinder ht S' A]
  dsimp only [S']
  rw [Finset.prod_image (g := fun k : ℕ+ ↦ (k : ℕ) - 1) fun (a : ℕ+) _ (b : ℕ+) _ hab ↦
    PNat.eq (by rw [← hk1 a, ← hk1 b]; exact congrArg (· + 1) hab)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hmap : (boltzmannMeasure t) (multiplicity (k : ℕ) ⁻¹' sets k) =
      geometricMeasure
        ⟨1 - Real.exp (-t * (k : ℕ)), one_sub_exp_neg_mul_mem_unitInterval ht k.property⟩
        (sets k) := by
    rw [← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    exact congrArg (fun μ ↦ μ (sets k)) (hasLaw_multiplicity_boltzmannMeasure ht k.property).map_eq
  rw [hmap]; dsimp only [A]; rw [hmk k]; congr 2; ext; simp [hk1 k]

/-! ### Weighted Characteristic Function and Lattice Fourier Inversion -/

private lemma norm_exp_I_mul_mul (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_mul_exp_I (a b : ℝ) :
    ‖(Real.exp a : ℂ) * Complex.exp (Complex.I * (b : ℂ))‖ = Real.exp a := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg a),
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Each factor of the Boltzmann weighted characteristic product is nonzero for `t > 0`. -/
theorem boltzmannCharFunFactor_ne_zero {t : ℝ} (ht : 0 < t) (α : ℕ → ℝ) (k : ℕ) :
    (1 - (Real.exp (-t * (k + 1)) : ℂ)) /
      (1 - (Real.exp (-t * (k + 1)) : ℂ) *
        Complex.exp (Complex.I * (α (k + 1) : ℂ))) ≠ 0 := by
  have hlt := exp_neg_mul_succ_lt_one ht k
  refine div_ne_zero (fun h ↦ ?_) (fun h ↦ ?_)
  · have hre : ((Real.exp (-t * (k + 1)) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_one]; linear_combination -h
    linarith [Complex.ofReal_injective hre]
  · have hnorm := congrArg norm (show (Real.exp (-t * (k + 1)) : ℂ) *
      Complex.exp (Complex.I * (α (k + 1) : ℂ)) = 1 by linear_combination -h)
    rw [norm_exp_mul_exp_I, norm_one] at hnorm; linarith

/-- For `t > 0` and any `α : ℕ → ℝ`, the infinite product of characteristic factors
converges. -/
theorem multipliable_boltzmannCharFunFactor {t : ℝ} (ht : 0 < t) (α : ℕ → ℝ) :
    Multipliable (fun k : ℕ ↦
      (1 - (Real.exp (-t * (k + 1)) : ℂ)) /
        (1 - (Real.exp (-t * (k + 1)) : ℂ) * Complex.exp (Complex.I * (α (k + 1) : ℂ)))) := by
  have hrsum := summable_exp_neg_mul_succ ht
  have hnum : Multipliable (fun k : ℕ ↦ (1 - (Real.exp (-t * (k + 1)) : ℂ))) :=
    multipliable_one_sub_of_summable (f := fun k : ℕ ↦ (Real.exp (-t * (k + 1)) : ℂ)) <|
      hrsum.congr fun _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hden_inv := (multipliable_one_sub_inv_of_summable
    (w := fun k : ℕ ↦
      (Real.exp (-t * (k + 1)) : ℂ) * Complex.exp (Complex.I * (α (k + 1) : ℂ)))
    (fun k ↦ by rw [norm_exp_mul_exp_I]; exact exp_neg_mul_succ_lt_one ht k)
    (hrsum.congr fun _ ↦ (norm_exp_mul_exp_I _ _).symm)).1
  exact (hnum.mul hden_inv).congr fun _ ↦ (div_eq_mul_inv _ _).symm

/-- General weighted product characteristic function under `boltzmannMeasure t`:
`E_t[exp(i ∑_k α(k) X_k)] = ∏_{k ≥ 1} (1 - e^{-tk}) / (1 - e^{-tk} e^{i α(k)})`. -/
theorem integral_exp_weighted_boltzmannMeasure {t : ℝ} (ht : 0 < t) (α : ℕ → ℝ) :
    ∫ p, Complex.exp (Complex.I *
        ∑ k ∈ p.2.parts.toFinset, (α k : ℂ) * (p.2.parts.count k : ℂ))
        ∂boltzmannMeasure t =
      ∏' k : ℕ, (1 - (Real.exp (-t * (k + 1)) : ℂ)) /
        (1 - (Real.exp (-t * (k + 1)) : ℂ) * Complex.exp (Complex.I * (α (k + 1) : ℂ))) := by
  let _ := isProbabilityMeasure_boltzmannMeasure ht
  let r : ℕ → ℂ := fun k ↦ Real.exp (-t * (k + 1))
  let ψ : ℕ → ℂ := fun k ↦
    (1 - r k) / (1 - r k * Complex.exp (Complex.I * (α (k + 1) : ℂ)))
  let F : ℕ → (Σ n : ℕ, Nat.Partition n) → ℂ := fun N p ↦
    ∏ k : Fin N, Complex.exp (Complex.I * (α (k.val + 1) : ℂ) * (multiplicity (k.val + 1) p : ℂ))
  have h1d : ∀ k : ℕ, ∫ p, Complex.exp (Complex.I * (α (k + 1) : ℂ) *
      (multiplicity (k + 1) p : ℂ)) ∂boltzmannMeasure t = ψ k := fun k ↦ by
    have hlaw := hasLaw_multiplicity_boltzmannMeasure ht (Nat.succ_le_succ (Nat.zero_le k))
    rw [(integral_map (Measurable.of_discrete (f := multiplicity (k + 1))).aemeasurable
      (f := fun j : ℕ ↦ Complex.exp (Complex.I * (α (k + 1) : ℂ) * (j : ℂ)))
      Measurable.of_discrete.aestronglyMeasurable).symm, hlaw.map_eq,
      integral_countable (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 <|
        Eventually.of_forall fun j ↦ by simpa using (norm_exp_I_mul_mul (α (k + 1)) j).le)]
    have hgeom := ((hasSum_geometric_of_norm_lt_one (ξ := r k * Complex.exp (Complex.I *
        (α (k + 1) : ℂ))) (by
      dsimp [r]; rw [norm_exp_mul_exp_I]; exact exp_neg_mul_succ_lt_one ht k)).mul_left
      (1 - r k)).tsum_eq
    rw [← div_eq_mul_inv] at hgeom; dsimp only [ψ]; rw [← hgeom]
    have hlt : Real.exp (-t * ((k + 1 : ℕ) : ℝ)) < 1 := by
      push_cast; exact exp_neg_mul_succ_lt_one ht k
    have hnn := Real.exp_nonneg (-t * ((k + 1 : ℕ) : ℝ))
    refine tsum_congr fun j ↦ ?_
    rw [measureReal_def, geometricMeasure_singleton (one_sub_exp_succ_ne_zero ht k) j,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (by linarith) j) (by linarith)),
      Complex.real_smul]
    simp only [r, Nat.cast_add, Nat.cast_one, sub_sub_cancel, mul_pow, ← Complex.ofReal_pow,
      ← Complex.exp_natCast_mul]; push_cast; ring_nf
  have hFN : ∀ N : ℕ,
      ∫ p, F N p ∂boltzmannMeasure t = ∏ k ∈ Finset.range N, ψ k := fun N ↦ by
    have hInd := (iIndepFun_multiplicity_boltzmannMeasure ht).precomp
      (g := fun i : Fin N ↦ (⟨i.val + 1, Nat.succ_pos i.val⟩ : ℕ+))
      (fun i j h ↦ Fin.ext (by have : i.val + 1 = j.val + 1 := congrArg Subtype.val h; omega))
    have hprod := hInd.integral_fun_prod_comp
      (f := fun i : Fin N ↦ fun j : ℕ ↦
        Complex.exp (Complex.I * (α (i.val + 1) : ℂ) * (j : ℂ)))
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    simp only [PNat.mk_coe] at hprod
    rw [show (fun p ↦ F N p) = _ from rfl, hprod, ← Fin.prod_univ_eq_prod_range _ N]
    exact Finset.prod_congr rfl fun i _ ↦ h1d i.val
  have hlim_int := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun p ↦ Complex.exp (Complex.I *
      ∑ k ∈ p.2.parts.toFinset, (α k : ℂ) * (p.2.parts.count k : ℂ)))
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    (integrable_const (μ := boltzmannMeasure t) (1 : ℝ))
    (fun N ↦ Eventually.of_forall fun p ↦ by
      dsimp only [F]; rw [norm_prod, Finset.prod_eq_one fun k _ ↦ by
        simpa using norm_exp_I_mul_mul (α (k.val + 1)) (multiplicity (k.val + 1) p)])
    (Eventually.of_forall fun p ↦ tendsto_const_nhds.congr' <|
      eventually_atTop.mpr ⟨p.1 + 1, fun N hN ↦ by
        dsimp only [F]
        rw [← Complex.exp_sum, Fin.sum_univ_eq_sum_range (fun k ↦ Complex.I *
          (α (k + 1) : ℂ) * (multiplicity (k + 1) p : ℂ)) N, Finset.mul_sum]
        congr 1
        have hsub : p.2.parts.toFinset ⊆ (Finset.range N).image (· + 1) := fun m hm ↦ by
          have hm_mem := Multiset.mem_toFinset.mp hm
          have := p.2.parts_pos hm_mem; have := p.2.le_of_mem_parts hm_mem
          exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        rw [Finset.sum_subset hsub fun m _ hnm ↦ by
              rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hnm)]; simp,
          Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [multiplicity_def]; ring⟩)
  exact tendsto_nhds_unique hlim_int
    ((multipliable_boltzmannCharFunFactor ht α).hasProd.tendsto_prod_nat.congr
      fun N ↦ (hFN N).symm)

private lemma integral_exp_I_int_mul (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [two_mul]
  · simp only [hm, ↓reduceIte]
    let c : ℂ := Complex.I * (m : ℂ)
    have hne : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (θ : ℂ))) θ :=
      fun θ _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c
        simpa [mul_div_cancel_right₀ _ hne] using h1.cexp.div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← sub_div,
      show Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) by
        rw [Complex.ofReal_neg, mul_neg, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨m, by dsimp [c]; ring⟩, sub_self, zero_div]

/-- Lattice Fourier inversion for conditioning on partition size. -/
theorem integral_size_eq_fourier_inversion {t : ℝ} (ht : 0 < t) (n : ℕ)
    {g : (Σ m : ℕ, Nat.Partition m) → ℂ} (hg : Integrable g (boltzmannMeasure t)) :
    ∫ p in {p : Σ m : ℕ, Nat.Partition m | p.1 = n}, g p ∂boltzmannMeasure t =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
            (∫ p, g p * Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ))
              ∂boltzmannMeasure t) := by
  let _ := isProbabilityMeasure_boltzmannMeasure ht
  have hpi : (-Real.pi : ℝ) ≤ Real.pi := by linarith [Real.pi_pos]
  let f : ℝ → (Σ m : ℕ, Nat.Partition m) → ℂ := fun θ p ↦
    g p * Complex.exp (Complex.I * (((p.1 : ℤ) - (n : ℤ) : ℤ) : ℂ) * (θ : ℂ))
  rw [intervalIntegral.integral_of_le hpi,
    show ∫ θ in Set.Ioc (-Real.pi) Real.pi, Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) *
        (∫ p, g p * Complex.exp (Complex.I * (θ : ℂ) * (p.1 : ℂ)) ∂boltzmannMeasure t) =
      ∫ θ in Set.Ioc (-Real.pi) Real.pi, ∫ p, f θ p ∂boltzmannMeasure t from
      setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only [f]; push_cast; rw [← mul_left_comm, ← Complex.exp_add]; congr 2; ring]
  have hprod_int : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod (boltzmannMeasure t)) :=
    (show Integrable (fun x : ℝ × (Σ m : ℕ, Nat.Partition m) ↦ ‖g x.2‖) _ by
      simpa only [one_mul] using
        (integrable_const (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (1 : ℝ)).mul_prod
          hg.norm).mono'
      ((measurable_from_prod_countable_left fun p ↦ (show Continuous (fun θ : ℝ ↦ f θ p) by
        dsimp only [f]; fun_prop).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun ⟨θ, p⟩ ↦ by
        simp only [Function.uncurry_apply_pair, f, norm_mul]
        simpa using (mul_le_mul_of_nonneg_left
          (norm_exp_I_mul_mul ((p.1 : ℤ) - (n : ℤ) : ℝ) θ).le (norm_nonneg (g p))))
  rw [integral_integral_swap hprod_int,
    show (fun p ↦ ∫ θ in Set.Ioc (-Real.pi) Real.pi, f θ p) =
      fun p ↦ (2 * Real.pi : ℂ) * Set.indicator {p | p.1 = n} g p from funext fun p ↦ by
        dsimp only [f]; rw [integral_const_mul, ← intervalIntegral.integral_of_le hpi,
          integral_exp_I_int_mul]
        by_cases hp : p.1 = n
        · simp [hp, mul_comm]
        · simp [show (p.1 : ℤ) - (n : ℤ) ≠ 0 by omega, hp],
    integral_const_mul, ← mul_assoc,
    show ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (2 * Real.pi : ℂ) = 1 by
      have hne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      push_cast; exact inv_mul_cancel₀ hne,
    one_mul, integral_indicator MeasurableSet.of_discrete]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness: `boltzmannMeasure 1` is a probability measure assigning strictly positive
mass to both the empty partition `⟨0, default⟩` and the singleton partition
`⟨1, indiscrete 1⟩`. -/
theorem boltzmannMeasure_nonvacuity_witness :
    IsProbabilityMeasure (boltzmannMeasure 1) ∧
      0 < boltzmannMeasure 1 {⟨0, default⟩} ∧
      0 < boltzmannMeasure 1 {⟨1, indiscrete 1⟩} := by
  have hpos : ∀ p, 0 < boltzmannMeasure 1 {p} := fun p ↦ by
    rw [boltzmannMeasure_singleton zero_lt_one, ENNReal.ofReal_pos]
    exact _root_.div_pos (Real.exp_pos _) (boltzmannZ_pos zero_lt_one)
  exact ⟨isProbabilityMeasure_boltzmannMeasure zero_lt_one, hpos _, hpos _⟩

end Nat.Partition

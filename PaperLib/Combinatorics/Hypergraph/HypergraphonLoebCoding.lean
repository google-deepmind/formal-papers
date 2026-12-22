module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonLoebNoise
public import PaperLib.Combinatorics.Hypergraph.HypergraphonSymmetricInternal

import PaperLib.Combinatorics.Hypergraph.HypergraphonRelIndep
import PaperLib.Combinatorics.HypergraphRegularity.DistributionalCoding
public import PaperLib.Combinatorics.HypergraphRegularity.SigmaCoding
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Ordered Dyadic Coding and Symmetric Kernel Factorization on Loeb Spaces

This module constructs the ordered dyadic coding of lower σ-algebras and proves the conditional
expectation factorization and telescoping identities on the Loeb ultraproduct space
`LoebSpace n k`:

1. **Ordered dyadic coding of lower σ-algebras (`exists_ord_coded_hierarchy`)**:
   constructing a symmetric hierarchy `𝒞Of` of finite-level ordered `s`-tuple sets
   (`1 ≤ s ≤ k - 1`) whose Cantor-coded random variables `ordCodeRV` generate all conditional
   distribution functions of the hierarchy and the conditional edge expectation
   `𝔼[1_{E(G)} | loebLower n k (FullIdx k)]`.
2. **Symmetric ordered random variables and conditional kernel
   (`symmOrdRV`, `raw_kernel_condExp`)**:
   transporting coded variables across injective maps `φ : Fin s ↪ Fin N` via `mapEmb` and
   factoring the conditional edge expectation through `symmOrdRV`.
3. **Telescoping conditional expectation over hypergraph edges (`telescope_edge_condExp_prod`)**:
   expressing the ultra-limit homomorphism density `ultraLim (fun m ↦ F.homDensity (G m))`
   as the Loeb expectation of the product of conditional kernels along `e ∈ F.edges`.

## Main declarations

* `UniformHypergraphon.bitSeries`
* `UniformHypergraphon.ordCodeRV`
* `UniformHypergraphon.exists_ord_coded_hierarchy`
* `UniformHypergraphon.edgeSubTuples`
* `UniformHypergraphon.symmOrdRV`
* `UniformHypergraphon.raw_kernel_condExp`
* `UniformHypergraphon.telescope_edge_condExp_prod`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Ordered dyadic coding of lower σ-algebras -/

section OrderedCoding

private lemma loebSub_empty {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) (k : ℕ) : loebSub n k ∅ = ⊥ := by
  rw [loebSub_eq]; refine le_antisymm (MeasurableSpace.generateFrom_le ?_) bot_le
  rintro A hA; rcases mem_internalAlgebra_iff.mp hA with ⟨C, rfl⟩
  have hdich : ∀ m, C m = ∅ ∨ C m = Finset.univ := fun m ↦ by
    by_cases hne : (C m).Nonempty
    · right; rcases hne with ⟨u, hu⟩; ext v
      simp only [Finset.mem_univ, iff_true]
      rwa [show v = u from funext fun i ↦ (Finset.notMem_empty i.val i.property).elim]
    · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
  have hunion : {m | C m = ∅} ∪ {m | C m = Finset.univ} ∈ (freeUltrafilter : Filter ℕ) := by
    rw [show {m | C m = ∅} ∪ {m | C m = Finset.univ} = Set.univ from by
      ext m; exact ⟨fun _ ↦ trivial, fun _ ↦ hdich m⟩]; exact Filter.univ_mem
  rcases Ultrafilter.union_mem_iff.mp hunion with hemp | huniv
  · rw [(internalSet_eq_empty_iff hn ∅ C).mpr hemp]; exact @MeasurableSet.empty _ ⊥
  · rw [show internalSet (∅ : Finset (Fin k)) C = Set.univ from by
      rw [← internalSet_univ (n := n) (∅ : Finset (Fin k))]
      exact (internalSet_eq_iff hn ∅ C (fun _ ↦ Finset.univ)).mpr huniv]
    exact @MeasurableSet.univ _ ⊥

private lemma loebLower_eq_generateFrom_idx {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    {S : Finset (Fin k)} (hSr : #S ≤ r) :
    loebLower n k S =
      MeasurableSpace.generateFrom
        (⋃ (e : LowerIdx k r) (_ : e.val ⊂ S), internalAlgebra n k e.val) := by
  refine le_antisymm ?_ ?_
  · rw [loebLower_eq]; refine iSup₂_le fun T hT ↦ ?_
    have hTS : T ⊂ S := Finset.mem_ssubsets.mp hT
    by_cases hTne : T.Nonempty
    · let e : LowerIdx k r := ⟨T, hTne, lt_of_lt_of_le (Finset.card_lt_card hTS) hSr⟩
      rw [loebSub_eq]
      exact MeasurableSpace.generateFrom_mono fun _ hA ↦ Set.mem_iUnion₂.mpr ⟨e, hTS, hA⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, loebSub_empty hn k]; exact bot_le
  · refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
    rcases Set.mem_iUnion₂.mp hA with ⟨e, heS, hAe⟩
    exact loebSub_le_loebLower heS A
      (by rw [loebSub_eq]; exact MeasurableSpace.measurableSet_generateFrom hAe)

lemma extract_lower_generators {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    {S : Finset (Fin k)} (hSr : #S ≤ r) {f : LoebSpace n k → ℝ}
    (hf : Measurable[loebLower n k S] f) :
    ∃ G : LowerIdx k r → Set (Set (LoebSpace n k)),
      (∀ e, G e ⊆ internalAlgebra n k e.val) ∧ (∀ e, (G e).Countable) ∧
      (∀ e, ¬ e.val ⊂ S → G e = ∅) ∧
      Measurable[⨆ (e : LowerIdx k r) (_ : e.val ⊂ S), MeasurableSpace.generateFrom (G e)] f := by
  classical
  rw [loebLower_eq_generateFrom_idx hn hSr] at hf
  obtain ⟨𝒢₀, h𝒢₀_sub, h𝒢₀_cnt, hf₀⟩ := exists_countable_subfamily_measurable hf
  let G : LowerIdx k r → Set (Set (LoebSpace n k)) := fun e ↦
    if e.val ⊂ S then 𝒢₀ ∩ internalAlgebra n k e.val else ∅
  refine ⟨G, fun e ↦ ?_, fun e ↦ ?_, fun e he ↦ by simp [G, he], ?_⟩
  · by_cases he : e.val ⊂ S <;> simp [G, he]
  · by_cases he : e.val ⊂ S
    · simp only [G, he, ↓reduceIte]; exact h𝒢₀_cnt.mono Set.inter_subset_left
    · simp [G, he]
  · refine hf₀.mono (MeasurableSpace.generateFrom_le fun A hA ↦ ?_) le_rfl
    rcases Set.mem_iUnion₂.mp (h𝒢₀_sub hA) with ⟨e, heS, hAe⟩
    have hAG : A ∈ G e := by simp only [G, heS, ↓reduceIte]; exact ⟨hA, hAe⟩
    exact (le_iSup₂_of_le e heS le_rfl : MeasurableSpace.generateFrom (G e) ≤ _) A
      (MeasurableSpace.measurableSet_generateFrom hAG)

/-- Pull back a finite-level family of `s`-tuples along the canonical order isomorphism
`Fin s ≃o S`. -/
def pullOrd {n : ℕ → ℕ} {N s : ℕ} (S : Finset (Fin N)) (hS : #S = s)
    (C : ∀ m, Finset (FullTuple (n m) s)) (m : ℕ) : Finset (S → Fin (n m)) :=
  (C m).map
    ⟨fun u v ↦ u ⟨(S.orderIsoOfFin hS).symm v, Finset.mem_univ _⟩,
     fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (S.orderIsoOfFin hS i.val)⟩

@[simp]
lemma pullOrd_def {n : ℕ → ℕ} {N s : ℕ} (S : Finset (Fin N)) (hS : #S = s)
    (C : ∀ m, Finset (FullTuple (n m) s)) (m : ℕ) :
    pullOrd S hS C m =
      (C m).map
        ⟨fun u v ↦ u ⟨(S.orderIsoOfFin hS).symm v, Finset.mem_univ _⟩,
         fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h (S.orderIsoOfFin hS i.val)⟩ := rfl

/-- Cantor-ternary encoding `∑' j, (P j ? 3^{-(j+1)} : 0)` of a sequence of propositions. -/
noncomputable def bitSeries (P : ℕ → Prop) : ℝ :=
  ∑' j : ℕ, @ite _ (P j) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0

@[simp]
lemma bitSeries_apply (P : ℕ → Prop) :
    bitSeries P =
      ∑' j : ℕ, @ite _ (P j) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0 := rfl

lemma summable_bitSeries (P : ℕ → Prop) :
    Summable (fun j : ℕ ↦ @ite _ (P j) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0) := by
  have hgeom : Summable (fun j : ℕ ↦ (3 : ℝ)⁻¹ ^ (j + 1)) := by
    have h0 : Summable (fun j : ℕ ↦ (3 : ℝ)⁻¹ ^ j) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    simpa only [pow_succ'] using h0.mul_left (3 : ℝ)⁻¹
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_) hgeom
  · by_cases h : P j <;> simp [h]
  · by_cases h : P j <;> simp [h]

lemma bitSeries_mem_Icc (P : ℕ → Prop) : bitSeries P ∈ Set.Icc (0 : ℝ) 1 := by
  have hgeom : Summable (fun j : ℕ ↦ (3 : ℝ)⁻¹ ^ (j + 1)) := by
    have h0 : Summable (fun j : ℕ ↦ (3 : ℝ)⁻¹ ^ j) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    simpa only [pow_succ'] using h0.mul_left (3 : ℝ)⁻¹
  constructor
  · exact tsum_nonneg fun j ↦ by by_cases h : P j <;> simp [h]
  · calc bitSeries P
        ≤ ∑' j : ℕ, (3 : ℝ)⁻¹ ^ (j + 1) :=
          (summable_bitSeries P).tsum_le_tsum
            (fun j ↦ by by_cases h : P j <;> simp [h]) hgeom
      _ = (3 : ℝ)⁻¹ * ∑' j : ℕ, (3 : ℝ)⁻¹ ^ j := by
          simp_rw [pow_succ']; exact tsum_mul_left
      _ = (3 : ℝ)⁻¹ * (1 - (3 : ℝ)⁻¹)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      _ ≤ 1 := by norm_num

lemma measurable_bitSeries {α : Type*} (C : ℕ → Set α) :
    Measurable[MeasurableSpace.generateFrom (Set.range C)]
      (fun x ↦ bitSeries (fun j ↦ x ∈ C j)) := by
  let part : ℕ → α → ℝ := fun N x ↦
    ∑ j ∈ Finset.range N, @ite _ (x ∈ C j) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0
  have hpart_meas : ∀ N, Measurable[MeasurableSpace.generateFrom (Set.range C)] (part N) := by
    intro N
    refine Finset.measurable_sum (Finset.range N) fun j _ ↦ ?_
    have hCj : MeasurableSet[MeasurableSpace.generateFrom (Set.range C)] (C j) :=
      MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩
    have hEq : (fun x ↦ @ite _ (x ∈ C j) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0) =
        (C j).indicator (fun _ ↦ (3 : ℝ)⁻¹ ^ (j + 1)) := by
      ext x; by_cases h : x ∈ C j <;> simp [h]
    rw [hEq]
    exact measurable_const.indicator hCj
  let _ : MeasurableSpace α := MeasurableSpace.generateFrom (Set.range C)
  exact measurable_of_tendsto_metrizable hpart_meas
    (tendsto_pi_nhds.mpr fun x ↦ (summable_bitSeries (fun j ↦ x ∈ C j)).hasSum.tendsto_sum_nat)

lemma mem_iff_fract_bitSeries (P : ℕ → Prop) (k : ℕ) :
    P k ↔ (1 / 4 : ℝ) < Int.fract ((3 : ℝ) ^ k * bitSeries P) := by
  classical
  let term : ℕ → ℝ := fun j ↦ @ite _ (P j) (Classical.propDecidable _) ((3 : ℝ)⁻¹ ^ (j + 1)) 0
  have hsum := summable_bitSeries P
  have hsplit := hsum.sum_add_tsum_nat_add (k + 1)
  have hhead : ∑ j ∈ Finset.range (k + 1), term j =
      (∑ j ∈ Finset.range k, term j) + term k := Finset.sum_range_succ term k
  have hmul : (3 : ℝ) ^ k * bitSeries P =
      (3 : ℝ) ^ k * (∑ j ∈ Finset.range k, term j) + (3 : ℝ) ^ k * term k +
        (3 : ℝ) ^ k * (∑' i : ℕ, term (i + (k + 1))) := by
    change (3 : ℝ) ^ k * (∑' j : ℕ, term j) = _
    rw [← hsplit, hhead]; ring
  have hint : ∃ M : ℤ, (3 : ℝ) ^ k * (∑ j ∈ Finset.range k, term j) = (M : ℝ) := by
    refine ⟨∑ j ∈ Finset.range k, if P j then (3 : ℤ) ^ (k - 1 - j) else 0, ?_⟩
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    dsimp only [term]
    by_cases hx : P j
    · simp only [hx, ↓reduceIte, Int.cast_pow, Int.cast_ofNat]
      have hpow : (3 : ℝ) ^ k = (3 : ℝ) ^ (k - 1 - j) * (3 : ℝ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    · simp [hx]
  rcases hint with ⟨M, hM⟩
  let R : ℝ := (3 : ℝ) ^ k * ∑' i : ℕ, term (i + (k + 1))
  have hR_nonneg : 0 ≤ R := mul_nonneg (by positivity) (tsum_nonneg fun i ↦ by
    dsimp only [term]; by_cases h : P (i + (k + 1)) <;> simp [h])
  have hR_le : R ≤ 1 / 6 := by
    have hgeom : Summable (fun i : ℕ ↦ (3 : ℝ)⁻¹ ^ (i + (k + 1) + 1)) := by
      have h0 : Summable (fun i : ℕ ↦ (3 : ℝ)⁻¹ ^ i) :=
        summable_geometric_of_lt_one (by positivity) (by norm_num)
      simpa only [← pow_add, Nat.add_assoc] using h0.mul_right ((3 : ℝ)⁻¹ ^ (k + 2))
    have htail_le : (∑' i : ℕ, term (i + (k + 1))) ≤
        ∑' i : ℕ, (3 : ℝ)⁻¹ ^ (i + (k + 1) + 1) := by
      refine (hsum.comp_injective (add_left_injective (k + 1))).tsum_le_tsum (fun i ↦ ?_) hgeom
      dsimp only [term]; by_cases h : P (i + (k + 1)) <;> simp [h]
    have hgeom_val : (∑' i : ℕ, (3 : ℝ)⁻¹ ^ (i + (k + 1) + 1)) =
        ((3 : ℝ)⁻¹ ^ (k + 2)) * (1 - (3 : ℝ)⁻¹)⁻¹ := by
      have heq : (fun i : ℕ ↦ (3 : ℝ)⁻¹ ^ (i + (k + 1) + 1)) =
          fun i : ℕ ↦ (3 : ℝ)⁻¹ ^ (k + 2) * (3 : ℝ)⁻¹ ^ i := by
        ext i; rw [← pow_add]; congr 1; omega
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    calc R ≤ (3 : ℝ) ^ k * (∑' i : ℕ, (3 : ℝ)⁻¹ ^ (i + (k + 1) + 1)) :=
          mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = (3 : ℝ) ^ k * (((3 : ℝ)⁻¹ ^ (k + 2)) * (1 - (3 : ℝ)⁻¹)⁻¹) := by rw [hgeom_val]
      _ = ((3 : ℝ) ^ k * ((3 : ℝ) ^ k)⁻¹) * (1 / 6) := by
          rw [inv_pow, pow_add]; field_simp; ring
      _ = 1 / 6 := by rw [mul_inv_cancel₀ (by positivity), one_mul]
  rw [hmul, hM]
  have hmid : (3 : ℝ) ^ k * term k = if P k then (1 / 3 : ℝ) else 0 := by
    dsimp only [term]
    by_cases hx : P k
    · simp only [hx, ↓reduceIte, pow_succ, inv_pow]; field_simp
    · simp [hx]
  rw [hmid]
  by_cases hx : P k
  · simp only [hx, ↓reduceIte, true_iff]
    have hadd : (M : ℝ) + 1 / 3 + R = (M : ℝ) + (1 / 3 + R) := by ring
    rw [hadd, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    linarith
  · simp only [hx, ↓reduceIte, add_zero, false_iff, not_lt]
    rw [Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hR_nonneg, by linarith⟩]
    linarith

lemma generateFrom_le_comap_bitSeries {α : Type*} (C : ℕ → Set α) :
    MeasurableSpace.generateFrom (Set.range C) ≤
      MeasurableSpace.comap (fun x ↦ bitSeries (fun j ↦ x ∈ C j)) inferInstance := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨{y : ℝ | (1 / 4 : ℝ) < Int.fract ((3 : ℝ) ^ k * y)}, ?_, ?_⟩
  · exact (measurable_fract.comp (measurable_const.mul measurable_id)) measurableSet_Ioi
  · ext x; exact (mem_iff_fract_bitSeries (fun j ↦ x ∈ C j) k).symm

/-- Order-pulled ternary code random variable on `LoebSpace n N` supported on `S` (`#S = s`). -/
noncomputable def ordCodeRV {n : ℕ → ℕ} {N s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s))
    (S : Finset (Fin N)) (hS : #S = s) (x : LoebSpace n N) : ℝ :=
  bitSeries fun j ↦ x ∈ internalSet S (pullOrd S hS (𝒞 j))

@[simp]
lemma ordCodeRV_apply {n : ℕ → ℕ} {N s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s))
    (S : Finset (Fin N)) (hS : #S = s) (x : LoebSpace n N) :
    ordCodeRV 𝒞 S hS x =
      bitSeries fun j ↦ x ∈ internalSet S (pullOrd S hS (𝒞 j)) := rfl

lemma measurable_ordCodeRV {n : ℕ → ℕ} {N s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s))
    (S : Finset (Fin N)) (hS : #S = s) :
    Measurable[loebSub n N S] (ordCodeRV 𝒞 S hS) := by
  refine (measurable_bitSeries _).mono ?_ le_rfl
  rw [loebSub_eq]; refine MeasurableSpace.generateFrom_mono ?_
  rintro _ ⟨j, rfl⟩; exact mem_internalAlgebra_iff.mpr ⟨_, rfl⟩

lemma comap_ordCodeRV_eq_generateFrom {n : ℕ → ℕ} {N s : ℕ}
    (𝒞 : ℕ → ∀ m, Finset (FullTuple (n m) s))
    (S : Finset (Fin N)) (hS : #S = s) :
    MeasurableSpace.comap (ordCodeRV 𝒞 S hS) inferInstance =
      MeasurableSpace.generateFrom
        (Set.range fun j ↦ internalSet S (pullOrd S hS (𝒞 j))) :=
  le_antisymm (measurable_bitSeries _).comap_le (generateFrom_le_comap_bitSeries _)

lemma exists_ord_seq_of_countable {n : ℕ → ℕ} {k s : ℕ}
    (H : ∀ d : LowerIdx k k, #d.val = s → Set (Set (LoebSpace n k)))
    (hH_sub : ∀ d hd, H d hd ⊆ internalAlgebra n k d.val)
    (hH_cnt : ∀ d hd, (H d hd).Countable) :
    ∃ 𝒞s : ℕ → ∀ m, Finset (FullTuple (n m) s),
      ∀ (d : LowerIdx k k) (hd : #d.val = s),
        MeasurableSpace.generateFrom (H d hd) ≤
          MeasurableSpace.comap (ordCodeRV 𝒞s d.val hd) inferInstance := by
  classical
  let D := {d : LowerIdx k k // #d.val = s}
  have : ∀ d : D, Countable (H d.val d.property) := fun d ↦ (hH_cnt d.val d.property).to_subtype
  let pullBack {d : LowerIdx k k} (hd : #d.val = s) (C : ∀ m, Finset (d.val → Fin (n m)))
      (m : ℕ) : Finset (FullTuple (n m) s) :=
    (C m).map ⟨fun u i ↦ u (d.val.orderIsoOfFin hd i.val),
      fun _ _ h ↦ funext fun v ↦ by
        simpa using congrFun h ⟨(d.val.orderIsoOfFin hd).symm v, Finset.mem_univ _⟩⟩
  have hpull_eq : ∀ {d : LowerIdx k k} (hd : #d.val = s) (C : ∀ m, Finset (d.val → Fin (n m))),
      pullOrd d.val hd (pullBack hd C) = C := fun {d} hd C ↦ by
    funext m; ext u
    dsimp only [pullOrd, pullBack]
    simp only [Finset.mem_map]
    refine ⟨fun ⟨_, ⟨v, hv, rfl⟩, hEq⟩ ↦ ?_, fun hu ↦ ⟨_, ⟨u, hu, rfl⟩, ?_⟩⟩
    · have hv_eq : v = u := funext fun v' ↦
        (congrArg v (OrderIso.apply_symm_apply (d.val.orderIsoOfFin hd) v')).symm.trans
          (congrFun hEq v')
      subst hv_eq; exact hv
    · funext v; exact congrArg u (OrderIso.apply_symm_apply (d.val.orderIsoOfFin hd) v)
  by_cases hne : Nonempty (Σ d : D, H d.val d.property)
  · obtain ⟨f, hf⟩ := exists_surjective_nat (Σ d : D, H d.val d.property)
    choose COf hCOf using fun x : Σ d : D, H d.val d.property ↦
      mem_internalAlgebra_iff.mp (hH_sub x.1.val x.1.property x.2.property)
    let 𝒞s : ℕ → ∀ m, Finset (FullTuple (n m) s) := fun j ↦ pullBack (f j).1.property (COf (f j))
    refine ⟨𝒞s, fun d hd ↦ ?_⟩
    rw [comap_ordCodeRV_eq_generateFrom]
    refine MeasurableSpace.generateFrom_mono fun A hA ↦ ?_
    let p₀ : D := ⟨d, hd⟩
    obtain ⟨j, hj⟩ := hf ⟨p₀, ⟨A, hA⟩⟩
    refine ⟨j, ?_⟩
    have hd_eq : (f j).1 = p₀ := congrArg Sigma.fst hj
    have hA_eq : (f j).2.val = A := congrArg (fun x : Σ d : D, H d.val d.property ↦ x.2.val) hj
    rw [← hA_eq, hCOf (f j)]; dsimp only [𝒞s]
    have hrew : ∀ (q p : D) (hp : p = q) (C : ∀ m, Finset (p.val.val → Fin (n m))),
        internalSet q.val.val (pullOrd q.val.val q.property (pullBack p.property C)) =
          internalSet p.val.val C := by
      intro q p hp C; cases hp; exact congrArg (internalSet q.val.val) (hpull_eq q.property C)
    exact hrew p₀ (f j).1 hd_eq (COf (f j))
  · exact ⟨fun _ _ ↦ ∅, fun d hd ↦ MeasurableSpace.generateFrom_le fun A hA ↦
      False.elim (hne ⟨⟨⟨d, hd⟩, ⟨A, hA⟩⟩⟩)⟩

/-- Ordered `k`-tuples in `Fin (n m)` whose image is a hyperedge of `G m`. -/
def edgeTuples {k : ℕ} {n : ℕ → ℕ}
    (G : ∀ m, UniformHypergraph k (Fin (n m))) (m : ℕ) : Finset (FullTuple (n m) k) :=
  Finset.univ.filter fun u : FullTuple (n m) k ↦ Finset.univ.image u ∈ (G m).edges

@[simp]
lemma edgeTuples_def {k : ℕ} {n : ℕ → ℕ}
    (G : ∀ m, UniformHypergraph k (Fin (n m))) (m : ℕ) :
    edgeTuples G m =
      Finset.univ.filter fun u : FullTuple (n m) k ↦ Finset.univ.image u ∈ (G m).edges := rfl

lemma exists_ord_coded_hierarchy {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ} (hk : 2 ≤ k)
    (G : ∀ m, UniformHypergraph k (Fin (n m))) :
    ∃ (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s)),
      let Y : LowerIdx k k → LoebSpace n k → ℝ := fun d ↦
        ordCodeRV (𝒞Of #d.val (Finset.card_pos.mpr d.property.1)
          (by have := d.property.2; omega)) d.val rfl
      Measurable[⨆ (d : LowerIdx k k) (_ : d.val ⊂ FullIdx k),
          MeasurableSpace.comap (Y d) inferInstance]
        ((loebMeasure n hn k)[(internalSet (FullIdx k) (edgeTuples G)).indicator
          (1 : LoebSpace n k → ℝ) | loebLower n k (FullIdx k)]) ∧
      ∀ (d : LowerIdx k k) (q : ℚ),
        Measurable[⨆ (c : LowerIdx k k) (_ : c.val ⊂ d.val),
            MeasurableSpace.comap (Y c) inferInstance]
          ((loebMeasure n hn k)[(Y d ⁻¹' Set.Iic (q : ℝ)).indicator
            (1 : LoebSpace n k → ℝ) | loebLower n k d.val]) := by
  classical
  have hstep : ∀ t : ℕ, t ≤ k →
      ∃ (𝒢 : LowerIdx k k → Set (Set (LoebSpace n k)))
        (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s)),
        (∀ d, 𝒢 d ⊆ internalAlgebra n k d.val) ∧ (∀ d, (𝒢 d).Countable) ∧
        (∀ (d : LowerIdx k k) (hs1 : 1 ≤ #d.val) (hs2 : #d.val ≤ k - 1),
          MeasurableSpace.generateFrom (𝒢 d) ≤
            MeasurableSpace.comap (ordCodeRV (𝒞Of #d.val hs1 hs2) d.val rfl) inferInstance) ∧
        Measurable[⨆ (d : LowerIdx k k) (_ : d.val ⊂ FullIdx k),
            MeasurableSpace.comap
              (ordCodeRV (𝒞Of #d.val (Finset.card_pos.mpr d.property.1)
                (by have := d.property.2; omega)) d.val rfl)
              inferInstance]
          ((loebMeasure n hn k)[(internalSet (FullIdx k) (edgeTuples G)).indicator
            (1 : LoebSpace n k → ℝ) | loebLower n k (FullIdx k)]) ∧
        (∀ d : LowerIdx k k, k - t ≤ #d.val → ∀ q : ℚ,
          Measurable[⨆ (c : LowerIdx k k) (_ : c.val ⊂ d.val),
              MeasurableSpace.comap
                (ordCodeRV (𝒞Of #c.val (Finset.card_pos.mpr c.property.1)
                  (by have := c.property.2; omega))
                  c.val rfl) inferInstance]
            ((loebMeasure n hn k)[
              (ordCodeRV (𝒞Of #d.val (Finset.card_pos.mpr d.property.1)
                (by have := d.property.2; omega))
                d.val rfl ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ) |
              loebLower n k d.val])) := by
    intro t; induction t with
    | zero =>
      intro _
      obtain ⟨G₀, hG₀_sub, hG₀_cnt, _, hG₀_meas⟩ :=
        extract_lower_generators hn (by rw [card_fullIdx])
          (stronglyMeasurable_condExp (μ := loebMeasure n hn k)
            (f := (internalSet (FullIdx k) (edgeTuples G)).indicator
              (1 : LoebSpace n k → ℝ))).measurable
      choose 𝒞s h𝒞s using fun (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ k - 1) ↦
        exists_ord_seq_of_countable (fun d _ ↦ G₀ d) (fun d _ ↦ hG₀_sub d) (fun d _ ↦ hG₀_cnt d)
      refine ⟨G₀, 𝒞s, hG₀_sub, hG₀_cnt, fun d hs1 hs2 ↦ h𝒞s #d.val hs1 hs2 d rfl, ?_,
        fun d hd _ ↦ by exfalso; have := d.property.2; omega⟩
      have hle_sup :
          (⨆ (d : LowerIdx k k) (_ : d.val ⊂ FullIdx k), MeasurableSpace.generateFrom (G₀ d)) ≤
          (⨆ (c : LowerIdx k k) (_ : c.val ⊂ FullIdx k),
            MeasurableSpace.comap
              (ordCodeRV (𝒞s #c.val (Finset.card_pos.mpr c.property.1)
                (by have := c.property.2; omega))
                c.val rfl) inferInstance) :=
        iSup₂_mono fun d _ ↦ h𝒞s #d.val (Finset.card_pos.mpr d.property.1)
          (by have := d.property.2; omega) d rfl
      exact hG₀_meas.mono hle_sup le_rfl
    | succ t ih =>
      intro ht
      obtain ⟨G₀, 𝒞Of, hG₀_sub, hG₀_cnt, hG₀_le, hF_meas, hCDF_prev⟩ := ih (Nat.le_of_succ_le ht)
      let s : ℕ := k - (t + 1)
      choose H hH_sub hH_cnt hH_zero hH_meas using fun (e : LowerIdx k k) (q : ℚ) ↦
        extract_lower_generators hn e.property.2.le
          (stronglyMeasurable_condExp (μ := loebMeasure n hn k)
            (f := (ordCodeRV (𝒞Of #e.val (Finset.card_pos.mpr e.property.1)
              (by have := e.property.2; omega))
              e.val rfl ⁻¹' Set.Iic (q : ℝ)).indicator (1 : LoebSpace n k → ℝ))).measurable
      let CGen : LowerIdx k k → Set (Set (LoebSpace n k)) := fun d ↦
        Set.range fun j : ℕ ↦
          internalSet d.val (pullOrd d.val rfl
            (𝒞Of #d.val (Finset.card_pos.mpr d.property.1) (by have := d.property.2; omega) j))
      let G' : LowerIdx k k → Set (Set (LoebSpace n k)) := fun d ↦
        G₀ d ∪ CGen d ∪ ⋃ (e : LowerIdx k k) (_ : #e.val = s) (q : ℚ), H e q d
      have hG'_sub : ∀ d, G' d ⊆ internalAlgebra n k d.val := fun d ↦
        Set.union_subset
          (Set.union_subset (hG₀_sub d)
            (by rintro _ ⟨j, rfl⟩; exact mem_internalAlgebra_iff.mpr ⟨_, rfl⟩))
          (Set.iUnion₂_subset fun e _ ↦ Set.iUnion_subset fun q ↦ hH_sub e q d)
      have hG'_cnt : ∀ d, (G' d).Countable := fun d ↦
        ((hG₀_cnt d).union (Set.countable_range _)).union (Set.countable_iUnion fun e ↦
          Set.countable_iUnion fun _ ↦ Set.countable_iUnion fun q ↦ hH_cnt e q d)
      have hG'_eq_ge : ∀ d : LowerIdx k k, s ≤ #d.val → G' d = G₀ d ∪ CGen d := fun d hd ↦ by
        ext A; simp only [G', Set.mem_union, Set.mem_iUnion, exists_prop, or_iff_left_iff_imp]
        rintro ⟨e, hes, q, hA⟩
        rw [hH_zero e q d (fun hde ↦ by have := Finset.card_lt_card hde; omega)] at hA
        exact False.elim hA
      choose 𝒞_raw h𝒞_raw using fun (s' : ℕ) (hs1 : 1 ≤ s') (hs2 : s' ≤ k - 1) ↦
        exists_ord_seq_of_countable (fun d _ ↦ G' d) (fun d _ ↦ hG'_sub d) (fun d _ ↦ hG'_cnt d)
      let 𝒞Of' : ∀ s' : ℕ, 1 ≤ s' → s' ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s') :=
        fun s' hs1 hs2 ↦ if s ≤ s' then 𝒞Of s' hs1 hs2 else 𝒞_raw s' hs1 hs2
      have hG'_le : ∀ (d : LowerIdx k k) (hs1 : 1 ≤ #d.val) (hs2 : #d.val ≤ k - 1),
          MeasurableSpace.generateFrom (G' d) ≤
            MeasurableSpace.comap (ordCodeRV (𝒞Of' #d.val hs1 hs2) d.val rfl) inferInstance :=
        fun d hs1 hs2 ↦ by
          dsimp only [𝒞Of']; split_ifs with hd
          · rw [hG'_eq_ge d hd]
            refine MeasurableSpace.generateFrom_le ?_
            rintro A (hA | ⟨j, rfl⟩)
            · exact hG₀_le d hs1 hs2 A (MeasurableSpace.measurableSet_generateFrom hA)
            · rw [comap_ordCodeRV_eq_generateFrom]
              exact MeasurableSpace.measurableSet_generateFrom ⟨j, rfl⟩
          · exact h𝒞_raw #d.val hs1 hs2 d rfl
      have hcomap_mono : ∀ (d : LowerIdx k k) (hs1 : 1 ≤ #d.val) (hs2 : #d.val ≤ k - 1),
          MeasurableSpace.comap (ordCodeRV (𝒞Of #d.val hs1 hs2) d.val rfl) inferInstance ≤
            MeasurableSpace.comap (ordCodeRV (𝒞Of' #d.val hs1 hs2) d.val rfl) inferInstance :=
        fun d hs1 hs2 ↦ by
          dsimp only [𝒞Of']; split_ifs
          · exact le_rfl
          · have hsub_gen : MeasurableSpace.comap (ordCodeRV (𝒞Of #d.val hs1 hs2) d.val rfl)
                inferInstance ≤ MeasurableSpace.generateFrom (G' d) := by
              rw [comap_ordCodeRV_eq_generateFrom]
              refine MeasurableSpace.generateFrom_mono ?_
              rintro _ ⟨j, rfl⟩
              exact Or.inl (Or.inr ⟨j, rfl⟩)
            exact hsub_gen.trans (h𝒞_raw #d.val hs1 hs2 d rfl)
      refine ⟨G', 𝒞Of', hG'_sub, hG'_cnt, hG'_le, ?_, fun e he q ↦ ?_⟩
      · exact hF_meas.mono (iSup₂_mono fun d _ ↦ hcomap_mono d _ _) le_rfl
      · rw [show 𝒞Of' #e.val (Finset.card_pos.mpr e.property.1) (by have := e.property.2; omega) =
          𝒞Of #e.val (Finset.card_pos.mpr e.property.1) (by have := e.property.2; omega) by
          simp only [𝒞Of', s, he, ↓reduceIte]]
        by_cases heq : #e.val = s
        · refine (hH_meas e q).mono (iSup₂_mono fun d _ ↦ ?_) le_rfl
          have hsub : H e q d ⊆ G' d := fun A hA ↦
            Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heq, Set.mem_iUnion.mpr ⟨q, hA⟩⟩⟩)
          exact (MeasurableSpace.generateFrom_mono hsub).trans (hG'_le d _ _)
        · exact (hCDF_prev e (by omega) q).mono (iSup₂_mono fun d _ ↦ hcomap_mono d _ _) le_rfl
  obtain ⟨_, 𝒞Of, _, _, _, hF, hCDF⟩ := hstep k le_rfl
  exact ⟨𝒞Of, hF, fun d q ↦ hCDF d (by simp) q⟩

end OrderedCoding

/-! ### Finite-cylinder transport and conditional edge expectation -/

section CylinderTransport

/-- Image of a coordinate subset `T : Finset (Fin k)` under an injection `ι : Fin k ↪ Fin r`. -/
def mapEmb {r k : ℕ} (ι : Fin k ↪ Fin r) (T : Finset (Fin k)) : Finset (Fin r) :=
  T.map ι

@[simp]
lemma mapEmb_def {r k : ℕ} (ι : Fin k ↪ Fin r) (T : Finset (Fin k)) :
    mapEmb ι T = T.map ι := rfl

lemma card_mapEmb {r k : ℕ} (ι : Fin k ↪ Fin r) (T : Finset (Fin k)) :
    #(mapEmb ι T) = #T :=
  Finset.card_map _

/-- Canonical bijection `T ≃ mapEmb ι T` induced by an injection `ι : Fin k ↪ Fin r`. -/
noncomputable def equivMapEmb {r k : ℕ} (ι : Fin k ↪ Fin r) (T : Finset (Fin k)) :
    T ≃ mapEmb ι T where
  toFun t := ⟨ι t.val, Finset.mem_map.mpr ⟨t.val, t.property, rfl⟩⟩
  invFun w := ⟨(Finset.mem_map.mp w.property).choose, (Finset.mem_map.mp w.property).choose_spec.1⟩
  left_inv t := by
    apply Subtype.ext; apply ι.injective
    have hm : ι t.val ∈ mapEmb ι T := Finset.mem_map.mpr ⟨t.val, t.property, rfl⟩
    exact (Finset.mem_map.mp hm).choose_spec.2
  right_inv w := by
    apply Subtype.ext; exact (Finset.mem_map.mp w.property).choose_spec.2

/-- Transport a finite-level cylinder family `C` from `T` to `mapEmb ι T`. -/
noncomputable def mapCEmb {n : ℕ → ℕ} {r k : ℕ} (ι : Fin k ↪ Fin r)
    (T : Finset (Fin k)) (C : ∀ m, Finset (T → Fin (n m))) (m : ℕ) :
    Finset (mapEmb ι T → Fin (n m)) :=
  (C m).map (Equiv.arrowCongr (equivMapEmb ι T) (Equiv.refl (Fin (n m)))).toEmbedding

@[simp]
lemma mapCEmb_def {n : ℕ → ℕ} {r k : ℕ} (ι : Fin k ↪ Fin r)
    (T : Finset (Fin k)) (C : ∀ m, Finset (T → Fin (n m))) (m : ℕ) :
    mapCEmb ι T C m =
      (C m).map (Equiv.arrowCongr (equivMapEmb ι T) (Equiv.refl (Fin (n m)))).toEmbedding := rfl

private lemma mapCEmb_compl {n : ℕ → ℕ} {r k : ℕ} (ι : Fin k ↪ Fin r)
    (T : Finset (Fin k)) (C : ∀ m, Finset (T → Fin (n m))) (m : ℕ) :
    mapCEmb ι T (fun m' ↦ Finset.univ \ C m') m = Finset.univ \ mapCEmb ι T C m := by
  let eArr := Equiv.arrowCongr (equivMapEmb ι T) (Equiv.refl (Fin (n m)))
  dsimp only [mapCEmb]; rw [Finset.map_sdiff]; congr 1
  ext u; simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨eArr.symm u, eArr.apply_symm_apply u⟩⟩

private lemma loebMeasure_mapCEmb_fullIdx {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {r k : ℕ}
    (ι : Fin k ↪ Fin r) (D : ∀ m, Finset (FullTuple (n m) k)) :
    (loebMeasure n hn r) (internalSet (mapEmb ι (FullIdx k)) (mapCEmb ι (FullIdx k) D)) =
      (loebMeasure n hn k) (internalSet (FullIdx k) D) := by
  have hreal : (loebMeasure n hn r).real
      (internalSet (mapEmb ι (FullIdx k)) (mapCEmb ι (FullIdx k) D)) =
      (loebMeasure n hn k).real (internalSet (FullIdx k) D) := by
    rw [loebMeasure_real_internalSet, loebMeasure_real_internalSet]
    congr 1; funext m
    simp only [mapCEmb, Finset.card_map, card_mapEmb, card_fullIdx]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private lemma biInter_mapCEmb_eq {n : ℕ → ℕ} {r k : ℕ} (ι : Fin k ↪ Fin r)
    {α : Type*} (s : Finset α) (T : α → Finset (Fin k))
    (C : ∀ i, ∀ m, Finset (T i → Fin (n m))) :
    (⋂ i ∈ s, internalSet (mapEmb ι (T i)) (mapCEmb ι (T i) (C i))) =
      internalSet (mapEmb ι (FullIdx k))
        (mapCEmb ι (FullIdx k) (fun m ↦ Finset.univ.filter fun u : FullTuple (n m) k ↦
          ∀ i ∈ s, (fun t : T i ↦ u ⟨t.val, Finset.mem_univ _⟩) ∈ C i m)) := by
  have hTS : ∀ i ∈ s, mapEmb ι (T i) ⊆ mapEmb ι (FullIdx k) := fun i _ v hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨t, _, rfl⟩
    exact Finset.mem_map.mpr ⟨t, Finset.mem_univ _, rfl⟩
  obtain ⟨D, hD_eq, hD_mem⟩ :=
    biInter_internalSet_eq_sub s (mapEmb ι (FullIdx k)) (fun i ↦ mapEmb ι (T i)) hTS
      (fun i ↦ mapCEmb ι (T i) (C i))
  rw [hD_eq]; congr 1; funext m
  let eFull := Equiv.arrowCongr (equivMapEmb ι (FullIdx k)) (Equiv.refl (Fin (n m)))
  ext u; rw [hD_mem m u]
  simp only [mapCEmb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.coe_toEmbedding]
  constructor
  · intro hu
    refine ⟨eFull.symm u, ?_, eFull.apply_symm_apply u⟩
    intro i hi
    rcases hu i hi with ⟨v, hv, hEq⟩
    have hv' : (fun t : T i ↦ (eFull.symm u) ⟨t.val, Finset.mem_univ _⟩) = v := by
      funext t
      have h1 := congrFun hEq ⟨ι t.val, Finset.mem_map.mpr ⟨t.val, t.property, rfl⟩⟩
      have h2 := congrArg v ((equivMapEmb ι (T i)).symm_apply_apply t)
      exact h1.symm.trans h2
    rwa [hv']
  · rintro ⟨u₀, hu₀, rfl⟩ i hi
    refine ⟨fun t : T i ↦ u₀ ⟨t.val, Finset.mem_univ _⟩, hu₀ i hi, ?_⟩
    funext w
    have hw_full : w.val ∈ mapEmb ι (FullIdx k) :=
      Finset.map_subset_map.mpr (Finset.subset_univ _) w.property
    have hw : ((equivMapEmb ι (T i)).symm w).val =
        ((equivMapEmb ι (FullIdx k)).symm ⟨w.val, hw_full⟩).val :=
      ι.injective ((Finset.mem_map.mp w.property).choose_spec.2.trans
        (Finset.mem_map.mp hw_full).choose_spec.2.symm)
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
    exact congrArg u₀ (Subtype.ext hw)

private lemma mem_internalSet_univ_sdiff {n : ℕ → ℕ} {k : ℕ} (S : Finset (Fin k))
    (C : ∀ m, Finset (S → Fin (n m))) (x : LoebSpace n k) :
    x ∈ internalSet S (fun m ↦ Finset.univ \ C m) ↔ x ∉ internalSet S C := by
  rw [← internalSet_sdiff, internalSet_univ, Set.mem_sdiff]
  simp

/-- Classical Boolean indicator of membership in `S : Set α`. -/
noncomputable def indBool {α : Type*} (S : Set α) (x : α) : Bool :=
  @decide (x ∈ S) (Classical.propDecidable _)

@[simp]
lemma indBool_eq_true {α : Type*} (S : Set α) (x : α) : indBool S x = true ↔ x ∈ S := by
  dsimp only [indBool]; exact iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

@[simp]
lemma indBool_eq_false {α : Type*} (S : Set α) (x : α) : indBool S x = false ↔ x ∉ S := by
  dsimp only [indBool]; exact @decide_eq_false_iff_not _ (Classical.propDecidable _)

lemma measurable_indBool {α : Type*} [MeasurableSpace α] {S : Set α}
    (hS : MeasurableSet S) : Measurable (indBool S) := by
  classical
  have heq : indBool S = fun x ↦ if x ∈ S then true else false := by
    funext x; by_cases hx : x ∈ S <;> simp [indBool, hx]
  rw [heq]
  exact Measurable.ite hS measurable_const measurable_const

lemma map_bit_cylinder_emb_eq {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {r k : ℕ}
    (ι : Fin k ↪ Fin r) {α : Type*} [Countable α]
    (T : α → Finset (Fin k)) (C : ∀ i, ∀ m, Finset (T i → Fin (n m))) :
    (loebMeasure n hn r).map
        (fun x : LoebSpace n r ↦ fun i : α ↦
          indBool (internalSet (mapEmb ι (T i)) (mapCEmb ι (T i) (C i))) x) =
      (loebMeasure n hn k).map
        (fun x : LoebSpace n k ↦ fun i : α ↦ indBool (internalSet (T i) (C i)) x) := by
  classical
  let Φr : LoebSpace n r → (α → Bool) := fun x i ↦
    indBool (internalSet (mapEmb ι (T i)) (mapCEmb ι (T i) (C i))) x
  let Φk : LoebSpace n k → (α → Bool) := fun x i ↦
    indBool (internalSet (T i) (C i)) x
  have hΦr_meas : Measurable Φr := Measurable.of_eval fun i ↦
    measurable_indBool (loebSub_le n r _ _ (measurableSet_loebSub_internalSet _ _))
  have hΦk_meas : Measurable Φk := Measurable.of_eval fun i ↦
    measurable_indBool (loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _))
  let 𝒞 : Set (Set (α → Bool)) :=
    {E | ∃ (s : Finset α) (b : s → Bool), E = {f : α → Bool | ∀ i : s, f i.val = b i}}
  have hgen :
      (inferInstance : MeasurableSpace (α → Bool)) = MeasurableSpace.generateFrom 𝒞 := by
    refine le_antisymm (iSup_le fun i ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro A ⟨S, _, rfl⟩
      by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
      · have hU : (fun f : α → Bool ↦ f i) ⁻¹' S = Set.univ := by
          ext f; cases hfi : f i <;> simp [ht, hf, hfi]
        rw [hU]; exact MeasurableSet.univ
      · have hT : (fun f : α → Bool ↦ f i) ⁻¹' S =
            {f : α → Bool | ∀ j : ({i} : Finset α), f j.val = true} := by
          ext f; cases hfi : f i <;> simp [ht, hf, hfi]
        rw [hT]; exact MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun _ ↦ true, rfl⟩
      · have hF : (fun f : α → Bool ↦ f i) ⁻¹' S =
            {f : α → Bool | ∀ j : ({i} : Finset α), f j.val = false} := by
          ext f; cases hfi : f i <;> simp [ht, hf, hfi]
        rw [hF]; exact MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun _ ↦ false, rfl⟩
      · have hE : (fun f : α → Bool ↦ f i) ⁻¹' S = ∅ := by
          ext f; cases hfi : f i <;> simp [ht, hf, hfi]
        rw [hE]; exact @MeasurableSet.empty (α → Bool) (MeasurableSpace.generateFrom 𝒞)
    · rintro _ ⟨s, b, rfl⟩
      have heq : {f : α → Bool | ∀ i : s, f i.val = b i} =
          ⋂ i : s, (fun f : α → Bool ↦ f i.val) ⁻¹' {b i} := by
        ext f; simp
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i.val (measurableSet_singleton (b i))
  have hpi : IsPiSystem 𝒞 := by
    rintro _ ⟨s₁, b₁, rfl⟩ _ ⟨s₂, b₂, rfl⟩ ⟨f₀, hf₁, hf₂⟩
    refine ⟨s₁ ∪ s₂, fun i ↦ f₀ i.val, ?_⟩
    ext f; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩ ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with hi | hi
      · rw [h1 ⟨i, hi⟩, hf₁ ⟨i, hi⟩]
      · rw [h2 ⟨i, hi⟩, hf₂ ⟨i, hi⟩]
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · rw [h ⟨i.val, Finset.mem_union_left s₂ i.property⟩, hf₁ i]
      · rw [h ⟨i.val, Finset.mem_union_right s₁ i.property⟩, hf₂ i]
  refine @ext_of_generate_finite (α → Bool) inferInstance _ _ 𝒞 hgen hpi inferInstance ?_ ?_
  · rintro _ ⟨s, b, rfl⟩
    have hs_meas : @MeasurableSet (α → Bool) MeasurableSpace.pi
        {f : α → Bool | ∀ i : s, f i.val = b i} := by
      have hgen' : (MeasurableSpace.pi : MeasurableSpace (α → Bool)) =
          MeasurableSpace.generateFrom 𝒞 := hgen
      rw [hgen']; exact MeasurableSpace.measurableSet_generateFrom ⟨s, b, rfl⟩
    rw [Measure.map_apply hΦr_meas hs_meas, Measure.map_apply hΦk_meas hs_meas]
    let Cb (i : α) : ∀ m, Finset (T i → Fin (n m)) :=
      if h : i ∈ s then if b ⟨i, h⟩ then C i else fun m ↦ Finset.univ \ C i m else C i
    have hpre_k : Φk ⁻¹' {f : α → Bool | ∀ i : s, f i.val = b i} =
        ⋂ i ∈ s, internalSet (T i) (Cb i) := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Φk]
      refine ⟨fun h i hi ↦ ?_, fun h ⟨i, hi⟩ ↦ ?_⟩
      · simp only [Cb, hi, ↓reduceDIte]
        have hxi := h ⟨i, hi⟩
        cases hbi : b ⟨i, hi⟩
        · rw [hbi] at hxi
          simp only [Bool.false_eq_true, ↓reduceIte, mem_internalSet_univ_sdiff]
          exact (indBool_eq_false _ _).mp hxi
        · rw [hbi] at hxi; simp only [↓reduceIte]; exact (indBool_eq_true _ _).mp hxi
      · have hxi := h i hi
        simp only [Cb, hi, ↓reduceDIte] at hxi
        cases hbi : b ⟨i, hi⟩
        · rw [hbi] at hxi
          simp only [Bool.false_eq_true, ↓reduceIte, mem_internalSet_univ_sdiff] at hxi
          exact (indBool_eq_false _ _).mpr hxi
        · rw [hbi] at hxi; simp only [↓reduceIte] at hxi; exact (indBool_eq_true _ _).mpr hxi
    have hpre_r : Φr ⁻¹' {f : α → Bool | ∀ i : s, f i.val = b i} =
        ⋂ i ∈ s, internalSet (mapEmb ι (T i)) (mapCEmb ι (T i) (Cb i)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Φr]
      refine ⟨fun h i hi ↦ ?_, fun h ⟨i, hi⟩ ↦ ?_⟩
      · simp only [Cb, hi, ↓reduceDIte]
        have hxi := h ⟨i, hi⟩
        have hcompl : mapCEmb ι (T i) (fun m ↦ Finset.univ \ C i m) =
            fun m ↦ Finset.univ \ mapCEmb ι (T i) (C i) m :=
          funext fun m ↦ mapCEmb_compl ι (T i) (C i) m
        cases hbi : b ⟨i, hi⟩
        · rw [hbi] at hxi
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hcompl, mem_internalSet_univ_sdiff]
          exact (indBool_eq_false _ _).mp hxi
        · rw [hbi] at hxi; simp only [↓reduceIte]
          exact (indBool_eq_true _ _).mp hxi
      · have hxi := h i hi
        simp only [Cb, hi, ↓reduceDIte] at hxi
        have hcompl : mapCEmb ι (T i) (fun m ↦ Finset.univ \ C i m) =
            fun m ↦ Finset.univ \ mapCEmb ι (T i) (C i) m :=
          funext fun m ↦ mapCEmb_compl ι (T i) (C i) m
        cases hbi : b ⟨i, hi⟩
        · rw [hbi] at hxi
          simp only [Bool.false_eq_true, ↓reduceIte] at hxi
          rw [hcompl, mem_internalSet_univ_sdiff] at hxi
          exact (indBool_eq_false _ _).mpr hxi
        · rw [hbi] at hxi; simp only [↓reduceIte] at hxi
          exact (indBool_eq_true _ _).mpr hxi
    obtain ⟨Dk, hDk_eq, hDk_mem⟩ :=
      biInter_internalSet_eq_sub s (FullIdx k) T (fun _ _ ↦ Finset.subset_univ _) Cb
    have hDk_filter : Dk = fun m ↦ Finset.univ.filter fun u : FullTuple (n m) k ↦
        ∀ i ∈ s, (fun t : T i ↦ u ⟨t.val, Finset.mem_univ _⟩) ∈ Cb i m := by
      funext m; ext u; simp [hDk_mem m u]
    rw [hpre_r, hpre_k, biInter_mapCEmb_eq, hDk_eq, hDk_filter, loebMeasure_mapCEmb_fullIdx]
  · rw [Measure.map_apply hΦr_meas MeasurableSet.univ,
      Measure.map_apply hΦk_meas MeasurableSet.univ,
      Set.preimage_univ, Set.preimage_univ, measure_univ, measure_univ]

private lemma strictMono_eq_of_image_eq {s r : ℕ} (f g : Fin s → Fin r)
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  funext i
  suffices h : ∀ m (hm : m < s), f ⟨m, hm⟩ = g ⟨m, hm⟩ from h i.val i.isLt
  intro m; induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hmem : f ⟨m, hm⟩ ∈ Finset.univ.image g :=
      him ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hgj⟩
    have hjs : j.val < s := j.isLt
    by_cases hlt : j.val < m
    · have hih : f j = g j := ih j.val hlt hjs
      rw [← hih] at hgj
      have hjm : j.val = m := Fin.mk.inj (hf.injective hgj)
      omega
    · by_cases hgt : m < j.val
      · have hmem' : g ⟨m, hm⟩ ∈ Finset.univ.image f :=
          him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)
        rcases Finset.mem_image.mp hmem' with ⟨l, _, hfl⟩
        have hls : l.val < s := l.isLt
        by_cases hlm : l.val < m
        · have hih : f l = g l := ih l.val hlm hls
          rw [hih] at hfl
          have hlm_eq : l.val = m := Fin.mk.inj (hg.injective hfl)
          omega
        · have hml : m ≤ l.val := Nat.not_lt.mp hlm
          have hle_ml : (⟨m, hm⟩ : Fin s) ≤ l := Fin.le_def.mpr hml
          have hlt_mj : (⟨m, hm⟩ : Fin s) < j := Fin.lt_def.mpr hgt
          have h1 : f ⟨m, hm⟩ ≤ f l := hf.monotone hle_ml
          have h2 : g ⟨m, hm⟩ < g j := hg hlt_mj
          rw [hfl] at h1
          rw [hgj] at h2
          exact absurd h1 (not_le.mpr h2)
      · have hjm : j.val = m := by omega
        have heq : j = ⟨m, hm⟩ := Fin.ext hjm
        rw [heq] at hgj
        exact hgj.symm

private lemma orderIsoOfFin_mapEmb {r k s : ℕ} (ι : Fin k ↪ Fin r) (hι : StrictMono ι)
    (d : Finset (Fin k)) (hd : #d = s) (i : Fin s) :
    (((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)) i).val =
      ι ((d.orderIsoOfFin hd i).val) := by
  let f : Fin s → Fin r := fun j ↦
    (((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)) j).val
  let g : Fin s → Fin r := fun j ↦ ι ((d.orderIsoOfFin hd j).val)
  have hf : StrictMono f := fun a b hab ↦
    ((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)).strictMono hab
  have hg : StrictMono g := fun a b hab ↦ hι ((d.orderIsoOfFin hd).strictMono hab)
  have him : Finset.univ.image f = Finset.univ.image g := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · let y := ((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)) j
      rcases Finset.mem_map.mp y.property with ⟨t, ht, hty⟩
      refine ⟨(d.orderIsoOfFin hd).symm ⟨t, ht⟩, ?_⟩
      dsimp only [g]
      rw [(d.orderIsoOfFin hd).apply_symm_apply]
      exact hty.trans hj
    · let y : mapEmb ι d :=
        ⟨ι ((d.orderIsoOfFin hd j).val),
          Finset.mem_map.mpr ⟨(d.orderIsoOfFin hd j).val, (d.orderIsoOfFin hd j).property, rfl⟩⟩
      refine ⟨((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)).symm y, ?_⟩
      dsimp only [f]
      rw [OrderIso.apply_symm_apply]
      exact hj
  exact congrFun (strictMono_eq_of_image_eq f g hf hg him) i

private lemma pullOrd_eq_mapCEmb_of_strictMono {n : ℕ → ℕ} {r k s : ℕ}
    (ι : Fin k ↪ Fin r) (hι : StrictMono ι) (d : Finset (Fin k)) (hd : #d = s)
    (C : ∀ m, Finset (FullTuple (n m) s)) :
    pullOrd (mapEmb ι d) ((card_mapEmb ι d).trans hd) C =
      mapCEmb ι d (pullOrd d hd C) := by
  funext m; ext u
  simp only [pullOrd, mapCEmb, Finset.mem_map, Equiv.coe_toEmbedding]
  have hidx_fn : ∀ w : mapEmb ι d,
      (d.orderIsoOfFin hd).symm ((equivMapEmb ι d).symm w) =
        ((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)).symm w := fun w ↦ by
    apply (d.orderIsoOfFin hd).injective
    apply Subtype.ext; apply ι.injective
    rw [(d.orderIsoOfFin hd).apply_symm_apply]
    have h1 : ι (((equivMapEmb ι d).symm w).val) = w.val :=
      congrArg Subtype.val ((equivMapEmb ι d).apply_symm_apply w)
    have h2 := orderIsoOfFin_mapEmb ι hι d hd
      (((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)).symm w)
    rw [OrderIso.apply_symm_apply] at h2
    exact h1.trans h2
  refine ⟨fun ⟨c, hc, hEq⟩ ↦ ⟨_, ⟨c, hc, rfl⟩, ?_⟩,
    fun ⟨_, ⟨c, hc, rfl⟩, hEq⟩ ↦ ⟨c, hc, ?_⟩⟩
  · funext w
    have h1 := congrFun hEq w
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl]
    have harg : (⟨(d.orderIsoOfFin hd).symm ((equivMapEmb ι d).symm w), Finset.mem_univ _⟩ :
        FullIdx s) =
        ⟨((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)).symm w, Finset.mem_univ _⟩ :=
      Subtype.ext (hidx_fn w)
    exact (congrArg c harg).trans h1
  · funext w
    have h1 := congrFun hEq w
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl] at h1
    have harg : (⟨((mapEmb ι d).orderIsoOfFin ((card_mapEmb ι d).trans hd)).symm w,
        Finset.mem_univ _⟩ : FullIdx s) =
        ⟨(d.orderIsoOfFin hd).symm ((equivMapEmb ι d).symm w), Finset.mem_univ _⟩ :=
      Subtype.ext (hidx_fn w).symm
    exact (congrArg c harg).trans h1

/-- Finite-level tuples on `e : Finset (Fin r)` whose image lies in `(G m).edges`. -/
def edgeSubTuples {k r : ℕ} {n : ℕ → ℕ}
    (G : ∀ m, UniformHypergraph k (Fin (n m))) (e : Finset (Fin r)) (m : ℕ) :
    Finset (e → Fin (n m)) :=
  Finset.univ.filter fun u : e → Fin (n m) ↦ Finset.univ.image u ∈ (G m).edges

@[simp]
lemma edgeSubTuples_def {k r : ℕ} {n : ℕ → ℕ}
    (G : ∀ m, UniformHypergraph k (Fin (n m))) (e : Finset (Fin r)) (m : ℕ) :
    edgeSubTuples G e m =
      Finset.univ.filter fun u : e → Fin (n m) ↦ Finset.univ.image u ∈ (G m).edges := rfl

/-- Order-invariant ternary code random variable evaluated on bounded subset `S ⊆ Fin r`. -/
noncomputable def symmOrdRV {n : ℕ → ℕ} {k : ℕ}
    (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    {r : ℕ} (S : BoundedSubIdx (Fin r) (k - 1)) : LoebSpace n r → ℝ :=
  ordCodeRV (𝒞Of #S.val S.property.1 S.property.2) S.val rfl

@[simp]
lemma symmOrdRV_apply {n : ℕ → ℕ} {k : ℕ}
    (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    {r : ℕ} (S : BoundedSubIdx (Fin r) (k - 1)) (x : LoebSpace n r) :
    symmOrdRV 𝒞Of S x = ordCodeRV (𝒞Of #S.val S.property.1 S.property.2) S.val rfl x := rfl

lemma measurable_symmOrdRV {n : ℕ → ℕ} {k : ℕ}
    (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    {r : ℕ} (S : BoundedSubIdx (Fin r) (k - 1)) :
    Measurable[loebSub n r S.val] (symmOrdRV 𝒞Of S) :=
  measurable_ordCodeRV _ _ _

/-- Embedding `Fin k ↪ Fin r` induced by a bijection `φ : Fin k ≃ e`. -/
def equivEmb {r k : ℕ} {e : Finset (Fin r)} (φ : Fin k ≃ e) : Fin k ↪ Fin r :=
  φ.toEmbedding.trans (Function.Embedding.subtype _)

@[simp]
lemma equivEmb_def {r k : ℕ} {e : Finset (Fin r)} (φ : Fin k ≃ e) :
    equivEmb φ = φ.toEmbedding.trans (Function.Embedding.subtype _) := rfl

lemma symmOrdRV_edgeOrderEmb_eq {n : ℕ → ℕ} {k : ℕ}
    (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    {r : ℕ} (e : Finset (Fin r)) (he : #e = k) (d : LowerIdx k k) (x : LoebSpace n r) :
    symmOrdRV 𝒞Of ⟨mapEmb (equivEmb (e.orderIsoOfFin he).toEquiv) d.val,
      by rw [card_mapEmb]; exact Finset.card_pos.mpr d.property.1,
      by rw [card_mapEmb]; have := d.property.2; omega⟩ x =
    bitSeries (fun j ↦
      x ∈ internalSet (mapEmb (equivEmb (e.orderIsoOfFin he).toEquiv) d.val)
        (mapCEmb (equivEmb (e.orderIsoOfFin he).toEquiv) d.val
          (pullOrd d.val rfl (𝒞Of #d.val (Finset.card_pos.mpr d.property.1)
            (by have := d.property.2; omega) j)))) := by
  dsimp only [symmOrdRV, ordCodeRV]
  congr 1; funext j; congr 2
  have hcard : #(mapEmb (e.orderEmbOfFin he).toEmbedding d.val) = #d.val := card_mapEmb _ d.val
  have haux : ∀ (s₀ : ℕ) (hs0 : #d.val = s₀)
      (hs1 : #(mapEmb (e.orderEmbOfFin he).toEmbedding d.val) = s₀)
      (h1 : 1 ≤ s₀) (h2 : s₀ ≤ k - 1),
      pullOrd (mapEmb (e.orderEmbOfFin he).toEmbedding d.val) hs1 (𝒞Of s₀ h1 h2 j) =
        mapCEmb (e.orderEmbOfFin he).toEmbedding d.val (pullOrd d.val rfl (𝒞Of #d.val
          (Finset.card_pos.mpr d.property.1) (by have := d.property.2; omega) j)) := by
    intro s₀ hs0; cases hs0; intro hs1 h1 h2
    exact pullOrd_eq_mapCEmb_of_strictMono (e.orderEmbOfFin he).toEmbedding
      (e.orderEmbOfFin he).strictMono d.val rfl (𝒞Of #d.val h1 h2 j)
  exact haux #(mapEmb (e.orderEmbOfFin he).toEmbedding d.val) hcard.symm rfl
    (by rw [hcard]; exact Finset.card_pos.mpr d.property.1)
    (by rw [hcard]; have := d.property.2; omega)

private lemma mapEmb_equivEmb_fullIdx {r k : ℕ} (e : Finset (Fin r)) (φ : Fin k ≃ e) :
    mapEmb (equivEmb φ) (FullIdx k) = e := by
  ext v
  simp only [mapEmb, equivEmb, FullIdx_def, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨i, hEq⟩ ↦ hEq ▸ (φ i).property, fun hv ↦ ⟨φ.symm ⟨v, hv⟩, by simp⟩⟩

private lemma mapCEmb_edgeTuples {k r : ℕ} {n : ℕ → ℕ}
    (G : ∀ m, UniformHypergraph k (Fin (n m))) {e : Finset (Fin r)} (φ : Fin k ≃ e) :
    internalSet (mapEmb (equivEmb φ) (FullIdx k))
        (mapCEmb (equivEmb φ) (FullIdx k) (edgeTuples G)) =
      internalSet e (edgeSubTuples G e) := by
  have haux : ∀ (S : Finset (Fin r)) (hS : mapEmb (equivEmb φ) (FullIdx k) = S),
      internalSet (mapEmb (equivEmb φ) (FullIdx k))
          (mapCEmb (equivEmb φ) (FullIdx k) (edgeTuples G)) =
        internalSet S (edgeSubTuples G S) := by
    intro S hS; subst hS; congr 1; funext m; ext u
    simp only [mapCEmb, edgeTuples, edgeSubTuples, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    let eArr := Equiv.arrowCongr (equivMapEmb (equivEmb φ) (FullIdx k))
      (Equiv.refl (Fin (n m)))
    have himg_eq : ∀ v : FullTuple (n m) k,
        Finset.univ.image (eArr v) = Finset.univ.image v := fun v ↦ by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, h⟩ ↦ ⟨(equivMapEmb (equivEmb φ) (FullIdx k)).symm a, h⟩,
        fun ⟨i, h⟩ ↦ ⟨equivMapEmb (equivEmb φ) (FullIdx k) i, by
          change v ((equivMapEmb (equivEmb φ) (FullIdx k)).symm
            (equivMapEmb (equivEmb φ) (FullIdx k) i)) = w
          rwa [Equiv.symm_apply_apply]⟩⟩
    refine ⟨fun ⟨v, hv, hEq⟩ ↦ ?_, fun hu ↦ ⟨eArr.symm u, ?_, eArr.apply_symm_apply u⟩⟩
    · rw [← hEq, himg_eq]; exact hv
    · have h1 := himg_eq (eArr.symm u); rw [eArr.apply_symm_apply] at h1; rwa [← h1]
  exact haux e (mapEmb_equivEmb_fullIdx e φ)

lemma raw_kernel_condExp {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k : ℕ} (hk : 2 ≤ k)
    (G : ∀ m, UniformHypergraph k (Fin (n m)))
    (𝒞Of : ∀ s : ℕ, 1 ≤ s → s ≤ k - 1 → ℕ → ∀ m, Finset (FullTuple (n m) s))
    (h₀ : (subIdx (r := k) (FullIdx k) → ℝ) → ℝ) (hh₀_meas : Measurable h₀)
    (hh₀_eq :
      (loebMeasure n hn k)[(internalSet (FullIdx k) (edgeTuples G)).indicator
        (1 : LoebSpace n k → ℝ) | loebLower n k (FullIdx k)] =
      fun x ↦ h₀ (fun d : subIdx (r := k) (FullIdx k) ↦
        symmOrdRV 𝒞Of (lowerIdxEquivBounded hk k d.val) x))
    {r : ℕ} (e : Finset (Fin r)) (he : #e = k) (φ : Fin k ≃ e) :
    (fun x : LoebSpace n r ↦
        max 0 (min 1 (h₀ (fun d : subIdx (r := k) (FullIdx k) ↦
          bitSeries (fun j ↦
            x ∈ internalSet (mapEmb (equivEmb φ) d.val.val)
              (mapCEmb (equivEmb φ) d.val.val (pullOrd d.val.val rfl
                (𝒞Of #d.val.val (Finset.card_pos.mpr d.val.property.1)
                  (by have := d.val.property.2; omega) j)))))))) =ᵐ[loebMeasure n hn r]
      (loebMeasure n hn r)[(internalSet e (edgeSubTuples G e)).indicator
        (1 : LoebSpace n r → ℝ) | loebLower n r e] := by
  classical
  let ι := equivEmb φ
  let μk := loebMeasure n hn k; let μr := loebMeasure n hn r
  let eIdx := lowerIdxEquivBounded hk k
  let f_edge : LoebSpace n k → ℝ :=
    μk[(internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) |
      loebLower n k (FullIdx k)]
  let C_Y : ∀ d : LowerIdx k k, ℕ → ∀ m, Finset (d.val → Fin (n m)) := fun d j ↦
    pullOrd d.val rfl (𝒞Of #d.val (Finset.card_pos.mpr d.property.1)
      (by have := d.property.2; omega) j)
  let Y : LowerIdx k k → LoebSpace n k → ℝ := fun d ↦ symmOrdRV 𝒞Of (eIdx d)
  let Yφ : LowerIdx k k → LoebSpace n r → ℝ := fun d x ↦
    bitSeries (fun j ↦ x ∈ internalSet (mapEmb ι d.val) (mapCEmb ι d.val (C_Y d j)))
  have hYφ_lower : ∀ d, Measurable[loebLower n r e] (Yφ d) := fun d ↦ by
    have hsub : mapEmb ι d.val ⊂ e :=
      ⟨fun v hv ↦ by rcases Finset.mem_map.mp hv with ⟨t, _, rfl⟩; exact (φ t).property,
       fun hsub' ↦ by
         have hle : #e ≤ #(mapEmb ι d.val) := Finset.card_le_card hsub'
         rw [card_mapEmb, he] at hle; have := d.property.2; omega⟩
    have hsub_le : MeasurableSpace.generateFrom
        (Set.range fun j ↦ internalSet (mapEmb ι d.val) (mapCEmb ι d.val (C_Y d j))) ≤
        loebSub n r (mapEmb ι d.val) := by
      rw [loebSub_eq]; refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨j, rfl⟩; exact mem_internalAlgebra_iff.mpr ⟨_, rfl⟩
    exact (measurable_bitSeries _).mono (hsub_le.trans (loebSub_le_loebLower hsub)) le_rfl
  have hf0 : (0 : LoebSpace n k → ℝ) ≤ᵐ[μk] f_edge :=
    condExp_nonneg (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hf1 : f_edge ≤ᵐ[μk] fun _ ↦ (1 : ℝ) := by
    have hle : (internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) ≤
        fun _ ↦ (1 : ℝ) := fun x ↦ by
      by_cases hx : x ∈ internalSet (FullIdx k) (edgeTuples G) <;> simp [hx]
    have hm := condExp_mono (μ := μk) (m := loebLower n k (FullIdx k))
      ((integrable_const (1 : ℝ)).indicator
        (loebSub_le n k (FullIdx k) _ (measurableSet_loebSub_internalSet _ _)))
      (integrable_const (1 : ℝ)) (Eventually.of_forall hle)
    rwa [condExp_const (loebLower_le n k (FullIdx k))] at hm
  let hφ : LoebSpace n r → ℝ := fun x ↦
    max 0 (min 1 (h₀ (fun d : subIdx (r := k) (FullIdx k) ↦ Yφ d.val x)))
  have hhφ_meas_lower : Measurable[loebLower n r e] hφ :=
    measurable_const.max (measurable_const.min
      (hh₀_meas.comp (@Measurable.of_eval _ _ _ (loebLower n r e) _ _ fun d ↦ hYφ_lower d.val)))
  have hhφ_Icc : ∀ x, hφ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq (loebLower_le n r e)
    ((integrable_const (1 : ℝ)).indicator
      (loebSub_le n r e _ (measurableSet_loebSub_internalSet _ _)))
    (fun A _ _ ↦ (Integrable.of_bound
      ((hhφ_meas_lower.mono (loebLower_le n r e) le_rfl).aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hhφ_Icc x).1]; exact (hhφ_Icc x).2)).integrableOn)
    ?_ (hhφ_meas_lower.aestronglyMeasurable)
  let ℐ := LowerIdx k k × ℕ
  let T_idx : ℐ → Finset (Fin k) := fun i ↦ i.1.val
  let C_idx : ∀ i : ℐ, ∀ m, Finset (T_idx i → Fin (n m)) := fun i ↦ C_Y i.1 i.2
  let decode : (ℐ → Bool) → (LowerIdx k k → ℝ) := fun b d ↦
    bitSeries (fun j : ℕ ↦ b (d, j) = true)
  have hdecode_meas : Measurable decode := Measurable.of_eval fun d ↦
    (measurable_bitSeries (fun j : ℕ ↦ {b : ℐ → Bool | b (d, j) = true})).mono
      (MeasurableSpace.generateFrom_le fun A hA ↦ by
        rcases hA with ⟨j, rfl⟩
        exact @measurable_pi_apply ℐ (fun _ ↦ Bool) _ (d, j) {true}
          (measurableSet_singleton true)) le_rfl
  let GenItem := Σ S : {S : Finset (Fin r) // S ⊂ e}, ∀ m, Finset (S.val → Fin (n m))
  let PiGen : Set (Set (LoebSpace n r)) :=
    {A | ∃ s : Finset GenItem, A = ⋂ p ∈ s, internalSet p.1.val p.2}
  have hgen_lower : loebLower n r e = MeasurableSpace.generateFrom PiGen := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [loebLower_eq]; refine iSup₂_le fun S hS ↦ ?_
      have hSe : S ⊂ e := Finset.mem_ssubsets.mp hS
      rw [loebSub_eq]; refine MeasurableSpace.generateFrom_mono fun A hA ↦ ?_
      rcases mem_internalAlgebra_iff.mp hA with ⟨C, rfl⟩
      exact ⟨{⟨⟨S, hSe⟩, C⟩}, by simp⟩
    · rintro _ ⟨s, rfl⟩
      exact MeasurableSet.biInter s.countable_toSet fun p _ ↦
        loebSub_le_loebLower p.1.property _ (measurableSet_loebSub_internalSet _ _)
  have hpi_lower : IsPiSystem PiGen := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ _
    exact ⟨s₁ ∪ s₂, by ext x; simp [or_imp, forall_and]⟩
  let ν₁ : Measure (LoebSpace n r) := μr.withDensity fun x ↦ ENNReal.ofReal (hφ x)
  let ν₂ : Measure (LoebSpace n r) := μr.restrict (internalSet e (edgeSubTuples G e))
  have : IsFiniteMeasure ν₁ := by
    refine ⟨?_⟩
    have hle : (fun x ↦ ENNReal.ofReal (hφ x)) ≤ fun _ ↦ 1 := fun x ↦
      ENNReal.ofReal_le_one.mpr (hhφ_Icc x).2
    calc ν₁ Set.univ = ∫⁻ x, ENNReal.ofReal (hφ x) ∂μr := by
          rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μr := lintegral_mono hle
      _ < ∞ := by simp [ENNReal.one_lt_top]
  have : IsFiniteMeasure ν₂ :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_lt_top _ _⟩
  have hagree_PiGen : ∀ A ∈ PiGen, ν₁ A = ν₂ A := by
    rintro _ ⟨s, rfl⟩
    let A_r : Set (LoebSpace n r) := ⋂ p ∈ s, internalSet p.1.val p.2
    have hA_r_meas : MeasurableSet A_r :=
      MeasurableSet.biInter s.countable_toSet fun p _ ↦
        loebSub_le n r _ _ (measurableSet_loebSub_internalSet _ _)
    let unmapS : ∀ {S : Finset (Fin r)}, S ⊆ e → Finset (Fin k) := fun {S} hSe ↦
      S.attach.map ⟨fun v ↦ φ.symm ⟨v.val, hSe v.property⟩, fun v₁ v₂ h ↦ by
        have h1 : (⟨v₁.val, hSe v₁.property⟩ : e) = ⟨v₂.val, hSe v₂.property⟩ := φ.symm.injective h
        exact Subtype.ext (congrArg (Subtype.val : e → Fin r) h1)⟩
    have hmap_unmap : ∀ {S : Finset (Fin r)} (hSe : S ⊆ e), mapEmb ι (unmapS hSe) = S := by
      intro S hSe; ext v
      simp only [mapEmb, unmapS, ι, equivEmb, Finset.mem_map]
      refine ⟨?_, fun hv ↦ ⟨φ.symm ⟨v, hSe hv⟩,
        ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩,
        Subtype.ext_iff.mp (φ.apply_symm_apply ⟨v, hSe hv⟩)⟩⟩
      rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨u, _, rfl⟩
      have happly : (φ.toEmbedding (φ.symm ⟨u.val, hSe u.property⟩)).val = u.val :=
        congrArg Subtype.val (φ.apply_symm_apply ⟨u.val, hSe u.property⟩)
      change ↑(φ.toEmbedding (φ.symm ⟨u.val, hSe u.property⟩)) ∈ S
      rw [happly]; exact u.property
    have hunmap_ssub : ∀ {S : Finset (Fin r)} (hSe : S ⊂ e),
        unmapS hSe.1 ⊂ FullIdx k := by
      intro S hSe; refine ⟨Finset.subset_univ _, fun hsub ↦ ?_⟩
      have hle : #(FullIdx k) ≤ #(unmapS hSe.1) := Finset.card_le_card hsub
      have hun : #(unmapS hSe.1) = #S := by
        dsimp only [unmapS]; rw [Finset.card_map, Finset.card_attach]
      have hlt : #S < #e := Finset.card_lt_card hSe
      rw [card_fullIdx, hun] at hle; omega
    let T_p : GenItem → Finset (Fin k) := fun p ↦ unmapS p.1.property.1
    let hmap_p_sub : ∀ p : GenItem, mapEmb ι (T_p p) = p.1.val := fun p ↦ hmap_unmap p.1.property.1
    let transportC : ∀ {S₁ S₂ : Finset (Fin r)}, S₁ = S₂ →
        (∀ m, Finset (S₂ → Fin (n m))) → (∀ m, Finset (S₁ → Fin (n m))) := by
      intro S₁ S₂ hEq; subst hEq; exact id
    let C_p : ∀ p : GenItem, ∀ m, Finset (T_p p → Fin (n m)) := fun p m ↦
      (transportC (hmap_p_sub p) p.2 m).map
        (Equiv.arrowCongr (equivMapEmb ι (T_p p)).symm (Equiv.refl (Fin (n m)))).toEmbedding
    have hmap_p : ∀ p : GenItem,
        internalSet p.1.val p.2 = internalSet (mapEmb ι (T_p p)) (mapCEmb ι (T_p p) (C_p p)) := by
      intro p
      have haux : ∀ (S : Finset (Fin r)) (hS : mapEmb ι (T_p p) = S)
          (Q : ∀ m, Finset (S → Fin (n m))),
          internalSet S Q =
            internalSet (mapEmb ι (T_p p))
              (mapCEmb ι (T_p p) (fun m ↦ (transportC hS Q m).map
                (Equiv.arrowCongr
                  (equivMapEmb ι (T_p p)).symm (Equiv.refl (Fin (n m)))).toEmbedding)) := by
        intro S hS; subst hS; intro Q; congr 1; funext m; ext u
        simp only [transportC, id_eq, mapCEmb, Finset.mem_map, Equiv.coe_toEmbedding]
        refine ⟨fun hu ↦ ⟨_, ⟨u, hu, rfl⟩, ?_⟩, fun ⟨_, ⟨v, hv, rfl⟩, hEq⟩ ↦ ?_⟩
        · funext w; exact congrArg u ((equivMapEmb ι (T_p p)).apply_symm_apply w)
        · have hvu : v = u := funext fun w ↦
            (congrArg v ((equivMapEmb ι (T_p p)).apply_symm_apply w)).symm.trans (congrFun hEq w)
          rwa [← hvu]
      exact haux p.1.val (hmap_p_sub p) p.2
    let A_k : Set (LoebSpace n k) := ⋂ p ∈ s, internalSet (T_p p) (C_p p)
    have hA_k_lower : MeasurableSet[loebLower n k (FullIdx k)] A_k :=
      MeasurableSet.biInter s.countable_toSet fun p _ ↦
        loebSub_le_loebLower (hunmap_ssub p.1.property) _ (measurableSet_loebSub_internalSet _ _)
    have hA_k_meas : MeasurableSet A_k := loebLower_le n k (FullIdx k) A_k hA_k_lower
    let ℐ' := ℐ ⊕ s ⊕ Unit
    have hCntI' : Countable ℐ' := inferInstance
    let T' : ℐ' → Finset (Fin k) :=
      Sum.elim T_idx (Sum.elim (fun p : s ↦ T_p p.val) (fun _ ↦ FullIdx k))
    let C' : ∀ i : ℐ', ∀ m, Finset (T' i → Fin (n m)) :=
      Sum.rec C_idx (Sum.rec (fun p : s ↦ C_p p.val) (fun _ ↦ edgeTuples G))
    let decode' : (ℐ' → Bool) → (LowerIdx k k → ℝ) × Bool × Bool := fun b ↦
      (decode (fun i ↦ b (Sum.inl i)),
       indBool {b' : ℐ' → Bool | ∀ p : s, b' (Sum.inr (Sum.inl p)) = true} b,
       b (Sum.inr (Sum.inr ())))
    have hset_eq : {b' : ℐ' → Bool | ∀ p : s, b' (Sum.inr (Sum.inl p)) = true} =
        ⋂ p : s, (fun f : ℐ' → Bool ↦ f (Sum.inr (Sum.inl p))) ⁻¹' {true} := by
      ext b'; simp
    have hdecode'_meas : Measurable decode' := by
      dsimp only [decode']
      rw [hset_eq]
      exact (hdecode_meas.comp (Measurable.of_eval fun i ↦
        measurable_pi_apply (Sum.inl i))).prodMk
        ((measurable_indBool (MeasurableSet.iInter fun p : s ↦
          @measurable_pi_apply ℐ' (fun _ ↦ Bool) _ (Sum.inr (Sum.inl p)) {true}
            (measurableSet_singleton true))).prodMk
          (measurable_pi_apply (Sum.inr (Sum.inr ()))))
    let Φk' : LoebSpace n k → (ℐ' → Bool) := fun x i ↦
      indBool (internalSet (T' i) (C' i)) x
    let Φr' : LoebSpace n r → (ℐ' → Bool) := fun x i ↦
      indBool (internalSet (mapEmb ι (T' i)) (mapCEmb ι (T' i) (C' i))) x
    have hΦk'_meas : Measurable Φk' := Measurable.of_eval fun i ↦
      measurable_indBool (loebSub_le n k _ _ (measurableSet_loebSub_internalSet _ _))
    have hΦr'_meas : Measurable Φr' := Measurable.of_eval fun i ↦
      measurable_indBool (loebSub_le n r _ _ (measurableSet_loebSub_internalSet _ _))
    have hjoint'_eq : μr.map (decode' ∘ Φr') = μk.map (decode' ∘ Φk') := by
      rw [← Measure.map_map hdecode'_meas hΦr'_meas, ← Measure.map_map hdecode'_meas hΦk'_meas,
        map_bit_cylinder_emb_eq hn ι T' C']
    have hdk : decode' ∘ Φk' =
        fun x ↦ (fun d ↦ Y d x, indBool A_k x,
          indBool (internalSet (FullIdx k) (edgeTuples G)) x) := by
      funext x
      refine Prod.ext (funext fun d ↦ ?_) (Prod.ext ?_ rfl)
      · dsimp only [Function.comp_apply, decode', decode, Φk', T', C', Sum.elim_inl,
          T_idx, C_idx, C_Y, Y, symmOrdRV, ordCodeRV]
        congr 1; funext j; exact propext (indBool_eq_true _ _)
      · dsimp only [Function.comp_apply, decode', Φk', T', C', Sum.elim_inr, Sum.elim_inl, A_k]
        by_cases hx : x ∈ ⋂ p ∈ s, internalSet (T_p p) (C_p p)
        · rw [(indBool_eq_true _ _).mpr hx]
          exact (indBool_eq_true _ _).mpr fun p ↦
            (indBool_eq_true _ _).mpr (Set.mem_iInter₂.mp hx p.val p.property)
        · rw [(indBool_eq_false _ _).mpr hx]
          exact (indBool_eq_false _ _).mpr fun hall ↦ hx
            (Set.mem_iInter₂.mpr fun p hp ↦ (indBool_eq_true _ _).mp (hall ⟨p, hp⟩))
    have hdr : decode' ∘ Φr' =
        fun x ↦ (fun d ↦ Yφ d x, indBool A_r x,
          indBool (internalSet e (edgeSubTuples G e)) x) := by
      funext x
      refine Prod.ext (funext fun d ↦ ?_) (Prod.ext ?_ ?_)
      · dsimp only [Function.comp_apply, decode', decode, Φr', T', C', Sum.elim_inl, Yφ]
        congr 1; funext j; exact propext (indBool_eq_true _ _)
      · dsimp only [Function.comp_apply, decode', Φr', T', C', Sum.elim_inr, Sum.elim_inl, A_r]
        by_cases hx : x ∈ ⋂ p ∈ s, internalSet p.1.val p.2
        · rw [(indBool_eq_true _ _).mpr hx]
          exact (indBool_eq_true _ _).mpr fun p ↦
            (indBool_eq_true _ _).mpr ((hmap_p p.val) ▸ Set.mem_iInter₂.mp hx p.val p.property)
        · rw [(indBool_eq_false _ _).mpr hx]
          exact (indBool_eq_false _ _).mpr fun hall ↦ hx
            (Set.mem_iInter₂.mpr fun p hp ↦ by
              rw [hmap_p p]; exact (indBool_eq_true _ _).mp (hall ⟨p, hp⟩))
      · dsimp only [Function.comp_apply, decode', Φr', T', C', Sum.elim_inr]
        rw [mapCEmb_edgeTuples G φ]
    let ψ_int : (LowerIdx k k → ℝ) × Bool × Bool → ℝ := fun q ↦
      if q.2.1 then max 0 (min 1 (h₀ (fun d : subIdx (r := k) (FullIdx k) ↦ q.1 d.val))) else 0
    have hψ_meas : Measurable ψ_int :=
      Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
        (measurable_const.max (measurable_const.min (hh₀_meas.comp
          (Measurable.of_eval fun d ↦ (measurable_pi_apply d.val).comp measurable_fst))))
        measurable_const
    have hLHS_real : (ν₁ A_r).toReal = ∫ x in A_r, hφ x ∂μr := by
      rw [withDensity_apply _ hA_r_meas,
        ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ (hhφ_Icc x).1)
          ((hhφ_meas_lower.mono (loebLower_le n r e) le_rfl).aestronglyMeasurable.restrict)]
    have hLHS_k : (∫ x in A_r, hφ x ∂μr) =
        ∫ x in A_k, max 0 (min 1 (h₀ (fun d : subIdx (r := k) (FullIdx k) ↦ Y d.val x))) ∂μk := by
      rw [← integral_indicator hA_r_meas, ← integral_indicator hA_k_meas]
      have hr_eq : A_r.indicator hφ = ψ_int ∘ (decode' ∘ Φr') := by
        ext x; rw [hdr]; dsimp only [Function.comp_apply, ψ_int, hφ]
        by_cases hx : x ∈ A_r <;> simp [hx]
      have hk_eq : A_k.indicator (fun x ↦ max 0 (min 1 (h₀ (fun d ↦ Y d.val x)))) =
          ψ_int ∘ (decode' ∘ Φk') := by
        ext x; rw [hdk]; dsimp only [Function.comp_apply, ψ_int]
        by_cases hx : x ∈ A_k <;> simp [hx]
      rw [hr_eq, hk_eq]
      change (∫ x, ψ_int ((decode' ∘ Φr') x) ∂μr) = ∫ x, ψ_int ((decode' ∘ Φk') x) ∂μk
      rw [← integral_map (hdecode'_meas.comp hΦr'_meas).aemeasurable
        hψ_meas.aestronglyMeasurable, ← integral_map (hdecode'_meas.comp hΦk'_meas).aemeasurable
        hψ_meas.aestronglyMeasurable, hjoint'_eq]
    have hRHS_real : (ν₂ A_r).toReal =
        (μk (A_k ∩ internalSet (FullIdx k) (edgeTuples G))).toReal := by
      rw [Measure.restrict_apply hA_r_meas]
      let S_ev : Set ((LowerIdx k k → ℝ) × Bool × Bool) := {q | q.2.1 = true ∧ q.2.2 = true}
      have hS_ev_meas : MeasurableSet S_ev :=
        ((measurable_fst.comp measurable_snd) (measurableSet_singleton _)).inter
          ((measurable_snd.comp measurable_snd) (measurableSet_singleton _))
      have hr_pre : (decode' ∘ Φr') ⁻¹' S_ev =
          A_r ∩ internalSet e (edgeSubTuples G e) := by
        rw [hdr]; ext x; simp [S_ev]
      have hk_pre : (decode' ∘ Φk') ⁻¹' S_ev =
          A_k ∩ internalSet (FullIdx k) (edgeTuples G) := by
        rw [hdk]; ext x; simp [S_ev]
      rw [← hr_pre, ← hk_pre,
        ← Measure.map_apply (hdecode'_meas.comp hΦr'_meas) hS_ev_meas,
        ← Measure.map_apply (hdecode'_meas.comp hΦk'_meas) hS_ev_meas, hjoint'_eq]
    have hmid_eq :
        (∫ x in A_k, max 0 (min 1 (h₀ (fun d : subIdx (r := k) (FullIdx k) ↦ Y d.val x))) ∂μk) =
        (μk (A_k ∩ internalSet (FullIdx k) (edgeTuples G))).toReal := by
      have hae_fk :
          (fun x ↦ max 0 (min 1 (h₀ (fun d : subIdx (r := k) (FullIdx k) ↦ Y d.val x)))) =ᵐ[μk]
          f_edge := by
        filter_upwards [hf0, hf1] with x hx0 hx1
        have hx0' : 0 ≤ f_edge x := hx0
        have hx1' : f_edge x ≤ 1 := hx1
        rw [← congrFun hh₀_eq x, min_eq_right hx1', max_eq_right hx0']
      rw [setIntegral_congr_ae hA_k_meas (hae_fk.mono fun _ h _ ↦ h)]
      dsimp only [f_edge]
      have h1_fun : (internalSet (FullIdx k) (edgeTuples G)).indicator (1 : LoebSpace n k → ℝ) =
          (internalSet (FullIdx k) (edgeTuples G)).indicator (fun _ ↦ (1 : ℝ)) := rfl
      rw [h1_fun, setIntegral_condExp (μ := μk) (loebLower_le n k (FullIdx k))
          ((integrable_const (1 : ℝ)).indicator
            (loebSub_le n k (FullIdx k) _ (measurableSet_loebSub_internalSet _ _))) hA_k_lower,
        setIntegral_indicator
          (loebSub_le n k (FullIdx k) _ (measurableSet_loebSub_internalSet _ _))]
      simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply,
        Set.univ_inter, smul_eq_mul, mul_one, Measure.real_def]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (hLHS_real.trans (hLHS_k.trans (hmid_eq.trans hRHS_real.symm)))
  have hν_eq : ν₁.trim (loebLower_le n r e) = ν₂.trim (loebLower_le n r e) := by
    refine @ext_of_generate_finite (LoebSpace n r) (loebLower n r e)
      (ν₁.trim (loebLower_le n r e)) (ν₂.trim (loebLower_le n r e))
      PiGen hgen_lower hpi_lower inferInstance ?_ ?_
    · intro A hA
      have hA_low : MeasurableSet[loebLower n r e] A :=
        hgen_lower ▸ MeasurableSpace.measurableSet_generateFrom hA
      rw [trim_measurableSet_eq (loebLower_le n r e) hA_low,
        trim_measurableSet_eq (loebLower_le n r e) hA_low]
      exact hagree_PiGen A hA
    · rw [trim_measurableSet_eq (loebLower_le n r e) MeasurableSet.univ,
        trim_measurableSet_eq (loebLower_le n r e) MeasurableSet.univ]
      have huniv_mem : Set.univ ∈ PiGen := ⟨∅, by simp⟩
      exact hagree_PiGen Set.univ huniv_mem
  intro A hA _
  have hA_amb : MeasurableSet A := loebLower_le n r e A hA
  have hA_ν : ν₁ A = ν₂ A := by
    have h1 := congrArg (fun m : @Measure (LoebSpace n r) (loebLower n r e) ↦ m A) hν_eq
    rwa [trim_measurableSet_eq (loebLower_le n r e) hA,
      trim_measurableSet_eq (loebLower_le n r e) hA] at h1
  have h1 : (ν₁ A).toReal = ∫ x in A, hφ x ∂μr := by
    rw [withDensity_apply _ hA_amb,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ (hhφ_Icc x).1)
        ((hhφ_meas_lower.mono (loebLower_le n r e) le_rfl).aestronglyMeasurable.restrict)]
  have h2 : (ν₂ A).toReal =
      ∫ x in A, (internalSet e (edgeSubTuples G e)).indicator (1 : LoebSpace n r → ℝ) x ∂μr := by
    rw [Measure.restrict_apply hA_amb,
      setIntegral_indicator (loebSub_le n r e _ (measurableSet_loebSub_internalSet _ _))]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  rw [← h1, hA_ν, h2]

lemma telescope_edge_condExp_prod {n : ℕ → ℕ} (hn : ∀ m, 0 < n m) {k r : ℕ}
    (G : ∀ m, UniformHypergraph k (Fin (n m))) (F : UniformHypergraph k (Fin r)) :
    (∫ x : LoebSpace n r,
        ∏ e ∈ F.edges.attach,
          (loebMeasure n hn r)[(internalSet e.val (edgeSubTuples G e.val)).indicator
            (1 : LoebSpace n r → ℝ) | loebLower n r e.val] x
        ∂loebMeasure n hn r) =
      ultraLim (fun m ↦ ((F.homDensity (G m) : ℝ))) := by
  classical
  let μr := loebMeasure n hn r
  let EdgeIdx := {e : Finset (Fin r) // e ∈ F.edges}
  let f : EdgeIdx → LoebSpace n r → ℝ := fun e ↦
    μr[(internalSet e.val (edgeSubTuples G e.val)).indicator (1 : LoebSpace n r → ℝ) |
      loebLower n r e.val]
  let ind : EdgeIdx → LoebSpace n r → ℝ := fun e ↦
    (internalSet e.val (edgeSubTuples G e.val)).indicator (1 : LoebSpace n r → ℝ)
  have hf_meas : ∀ e : EdgeIdx, Measurable[loebSub n r e.val] (f e) := fun e ↦
    stronglyMeasurable_condExp.measurable.mono (loebLower_le_loebSub n r e.val) le_rfl
  have hind_meas : ∀ e : EdgeIdx, Measurable[loebSub n r e.val] (ind e) := fun e ↦
    measurable_const.indicator (measurableSet_loebSub_internalSet _ _)
  have hf_bdd : ∀ e : EdgeIdx, ∀ᵐ x ∂μr, |f e x| ≤ 1 := fun e ↦ by
    have h0 : (0 : LoebSpace n r → ℝ) ≤ᵐ[μr] f e :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have h1 : f e ≤ᵐ[μr] fun _ ↦ (1 : ℝ) := by
      have hle : ind e ≤ fun _ ↦ (1 : ℝ) := fun x ↦ by
        dsimp only [ind]
        by_cases hx : x ∈ internalSet e.val (edgeSubTuples G e.val) <;> simp [hx]
      have hm : μr[ind e | loebLower n r e.val] ≤ᵐ[μr] μr[fun _ ↦ (1 : ℝ) | loebLower n r e.val] :=
        condExp_mono ((integrable_const (1 : ℝ)).indicator
          (loebSub_le n r e.val _ (measurableSet_loebSub_internalSet _ _)))
          (integrable_const (1 : ℝ)) (Eventually.of_forall hle)
      rwa [condExp_const (loebLower_le n r e.val)] at hm
    filter_upwards [h0, h1] with x hx0 hx1; rw [abs_of_nonneg hx0]; exact hx1
  have hind_bdd : ∀ e : EdgeIdx, ∀ x, |ind e x| ≤ 1 := fun e x ↦ by
    dsimp only [ind]; by_cases hx : x ∈ internalSet e.val (edgeSubTuples G e.val) <;> simp [hx]
  have hprod_le1 : ∀ (T : Finset EdgeIdx) (φ : EdgeIdx → ℝ),
      (∀ e ∈ T, 0 ≤ φ e ∧ φ e ≤ 1) → (∏ e ∈ T, φ e) ≤ 1 := by
    intro T φ hφ
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := (hφ a (Finset.mem_insert_self a T)).1
      have ha1 := (hφ a (Finset.mem_insert_self a T)).2
      have hT0 : 0 ≤ ∏ e ∈ T, φ e :=
        Finset.prod_nonneg fun e he ↦ (hφ e (Finset.mem_insert_of_mem he)).1
      have hT1 := ih fun e he ↦ hφ e (Finset.mem_insert_of_mem he)
      nlinarith
  have htel : ∀ S : Finset EdgeIdx,
      (∫ x, (∏ e ∈ S, ind e x) * (∏ e ∈ F.edges.attach \ S, f e x) ∂μr) =
        ∫ x, ∏ e ∈ F.edges.attach, f e x ∂μr := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert e₀ S he₀ ih =>
      let R := F.edges.attach \ insert e₀ S
      let g : LoebSpace n r → ℝ := fun x ↦ (∏ e ∈ S, ind e x) * (∏ e ∈ R, f e x)
      let 𝒢 : Finset (Finset (Fin r)) := (F.edges.attach.erase e₀).image Subtype.val
      have h𝒢 : ∀ T ∈ 𝒢, ¬ e₀.val ⊆ T := by
        intro T hT hsub; rcases Finset.mem_image.mp hT with ⟨e, he, rfl⟩
        have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
        have hcard : #e.val ≤ #e₀.val := by
          rw [F.edge_card e.val e.property, F.edge_card e₀.val e₀.property]
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub hcard).symm)
      let ℳ : MeasurableSpace (LoebSpace n r) :=
        (⨆ T ∈ 𝒢, loebSub n r T) ⊔ loebLower n r e₀.val
      have hℳ_le : ℳ ≤ (instMeasurableSpaceLoebSpace n r) :=
        sup_le (iSup₂_le fun T _ ↦ loebSub_le n r T) (loebLower_le n r e₀.val)
      have hg_meas : Measurable[ℳ] g := by
        refine Measurable.mul ?_ ?_
        · refine Finset.measurable_prod S fun e heS ↦ ?_
          have hne : e ≠ e₀ := fun h ↦ he₀ (h ▸ heS)
          have he𝒢 : e.val ∈ 𝒢 :=
            Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_attach _ _⟩)
          exact (hind_meas e).mono
            ((le_iSup₂_of_le (f := fun T _ ↦ loebSub n r T) e.val he𝒢 le_rfl).trans le_sup_left)
            le_rfl
        · refine Finset.measurable_prod R fun e heR ↦ ?_
          have hne : e ≠ e₀ := fun h ↦
            (Finset.mem_sdiff.mp heR).2 (h ▸ Finset.mem_insert_self e₀ S)
          have he𝒢 : e.val ∈ 𝒢 :=
            Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_attach _ _⟩)
          exact (hf_meas e).mono
            ((le_iSup₂_of_le (f := fun T _ ↦ loebSub n r T) e.val he𝒢 le_rfl).trans le_sup_left)
            le_rfl
      have hg_bdd : ∀ᵐ x ∂μr, |g x| ≤ 1 := by
        filter_upwards [ae_all_iff.mpr hf_bdd] with x hall
        dsimp only [g]; rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
        have h1 : ∏ e ∈ S, |ind e x| ≤ 1 :=
          hprod_le1 S (fun e ↦ |ind e x|) fun e _ ↦ ⟨abs_nonneg _, hind_bdd e x⟩
        have h2 : ∏ e ∈ R, |f e x| ≤ 1 :=
          hprod_le1 R (fun e ↦ |f e x|) fun e _ ↦ ⟨abs_nonneg _, hall e⟩
        have h1nn : 0 ≤ ∏ e ∈ S, |ind e x| := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
        have h2nn : 0 ≤ ∏ e ∈ R, |f e x| := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith
      have hind_int : Integrable (ind e₀) μr :=
        (integrable_const (1 : ℝ)).indicator
          (loebSub_le n r e₀.val _ (measurableSet_loebSub_internalSet _ _))
      have hgi_int : Integrable (fun x ↦ g x * ind e₀ x) μr := by
        have hgm : @Measurable (LoebSpace n r) ℝ (instMeasurableSpaceLoebSpace n r) _ g :=
          hg_meas.mono hℳ_le le_rfl
        have him : @Measurable (LoebSpace n r) ℝ (instMeasurableSpaceLoebSpace n r) _ (ind e₀) :=
          (hind_meas e₀).mono (loebSub_le n r e₀.val) le_rfl
        refine (integrable_const (1 : ℝ)).mono'
          (hgm.aestronglyMeasurable.mul him.aestronglyMeasurable) ?_
        filter_upwards [hg_bdd] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        have h0g : 0 ≤ |g x| := abs_nonneg _
        have h0i : 0 ≤ |ind e₀ x| := abs_nonneg _
        have hbi : |ind e₀ x| ≤ 1 := hind_bdd e₀ x
        nlinarith
      have hce_eq : g * μr[ind e₀ | ℳ] =ᵐ[μr] g * f e₀ :=
        EventuallyEq.rfl.mul (condExp_loeb_eq_lower hn e₀.val 𝒢 h𝒢
          (measurableSet_loebSub_internalSet _ _))
      have h1 : (∫ x, (∏ e ∈ insert e₀ S, ind e x) * (∏ e ∈ R, f e x) ∂loebMeasure n hn r) =
          ∫ x, (loebMeasure n hn r)[fun y ↦ g y * ind e₀ y | ℳ] x ∂loebMeasure n hn r := by
        rw [integral_condExp (μ := loebMeasure n hn r) hℳ_le]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [g, Finset.prod_insert he₀]; ring
      have h2 : (∫ x, (loebMeasure n hn r)[fun y ↦ g y * ind e₀ y | ℳ] x ∂loebMeasure n hn r) =
          ∫ x, (∏ e ∈ S, ind e x) * (∏ e ∈ F.edges.attach \ S, f e x) ∂loebMeasure n hn r := by
        have hmul := condExp_mul_of_stronglyMeasurable_left (μ := loebMeasure n hn r)
          hg_meas.stronglyMeasurable hgi_int hind_int
        refine integral_congr_ae ?_
        filter_upwards [hmul, hce_eq] with x hmx hcx
        have hgx : g x * (loebMeasure n hn r)[ind e₀ | ℳ] x = g x * f e₀ x := hcx
        have hmx' : (loebMeasure n hn r)[fun y ↦ g y * ind e₀ y | ℳ] x =
            g x * (loebMeasure n hn r)[ind e₀ | ℳ] x := hmx
        rw [hmx', hgx]
        have hsdiff : F.edges.attach \ S = insert e₀ R := by
          ext e; by_cases h : e = e₀ <;> simp [R, h, he₀]
        have he₀R : e₀ ∉ R := by simp [R]
        rw [hsdiff, Finset.prod_insert he₀R]; dsimp only [g]; ring
      exact (h1.trans h2).trans ih
  have hfull := htel F.edges.attach
  simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at hfull
  rw [← hfull]
  let E_hom : ∀ m, Finset (FullTuple (n m) r) := fun m ↦
    Finset.univ.filter fun u : FullTuple (n m) r ↦
      ∀ e ∈ F.edges.attach, (fun v : e.val ↦ u ⟨v.val, Finset.mem_univ _⟩) ∈ edgeSubTuples G e.val m
  obtain ⟨D_hom, hD_hom_eq, hD_hom_mem⟩ :=
    biInter_internalSet_eq_sub F.edges.attach (FullIdx r) (fun e ↦ e.val)
      (fun _ _ ↦ Finset.subset_univ _) (fun e ↦ edgeSubTuples G e.val)
  have hD_hom_filter : D_hom = E_hom := by
    ext m u; simp [E_hom, hD_hom_mem m u]
  have hinter_eq : (⋂ e ∈ F.edges.attach, internalSet e.val (edgeSubTuples G e.val)) =
      internalSet (FullIdx r) E_hom := by
    rw [hD_hom_eq, hD_hom_filter]
  have hprod_ind : (fun x ↦ ∏ e ∈ F.edges.attach, ind e x) =
      (internalSet (FullIdx r) E_hom).indicator (1 : LoebSpace n r → ℝ) := by
    rw [← hinter_eq]; ext x
    by_cases hx : x ∈ ⋂ e ∈ F.edges.attach, internalSet e.val (edgeSubTuples G e.val)
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      exact Finset.prod_eq_one fun e _ ↦
        Set.indicator_of_mem (Set.mem_iInter₂.mp hx e (Finset.mem_attach F.edges e)) _
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_iInter] at hx; push Not at hx
      rcases hx with ⟨e, he, hxe⟩
      exact Finset.prod_eq_zero he (Set.indicator_of_notMem hxe _)
  dsimp only [μr]
  rw [hprod_ind, integral_indicator
    (loebSub_le n r (FullIdx r) _ (measurableSet_loebSub_internalSet _ _))]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
    loebMeasure_real_internalSet, card_fullIdx]
  congr 1; funext m
  have hcard : #(E_hom m) = F.homCount (G m) := by
    simp only [homCount_def]
    refine Finset.card_bij (fun (u : FullTuple (n m) r) _ (i : Fin r) ↦ u ⟨i, Finset.mem_univ i⟩)
      (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ funext fun i ↦ congrFun h i.val)
      (fun g hg ↦ ⟨fun i ↦ g i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
    · simp only [E_hom, edgeSubTuples, Finset.mem_filter, Finset.mem_univ, true_and,
        isHom_iff] at hu ⊢
      intro e he
      have h1 := hu ⟨e, he⟩ (Finset.mem_attach _ _)
      have himg : (Finset.univ.image fun v : e ↦ u ⟨v.val, Finset.mem_univ _⟩) =
          e.image fun i : Fin r ↦ u ⟨i, Finset.mem_univ i⟩ := by
        ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, h⟩ ↦ ⟨v.val, v.property, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
      rwa [himg] at h1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHom_iff] at hg ⊢
      intro e _
      simp only [edgeSubTuples, Finset.mem_filter, Finset.mem_univ, true_and]
      have himg : (Finset.univ.image fun v : e.val ↦ g v.val) = e.val.image g := by
        ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨v, h⟩ ↦ ⟨v.val, v.property, h⟩, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩⟩
      rw [himg]; exact hg e.val e.property
  simp [hcard, homDensity_def]

end CylinderTransport

end UniformHypergraphon

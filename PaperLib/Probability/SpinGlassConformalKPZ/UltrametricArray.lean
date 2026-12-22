module

public import PaperLib.Probability.SpinGlassConformalKPZ.MixedPSpin
public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCRP

import PaperLib.Probability.SpinGlassConformalKPZ.OverlapCloning
import TauCeti.Algebra.GroupAction.FiniteSupportPerm

/-!
# Quantized Overlap Arrays and Ghirlanda–Guerra–CRP Equivalence

Quantizes an infinite exchangeable unit-diagonal PSD Ghirlanda–Guerra overlap law `μ` on the
uniform grid `r / k` (`Fin (k + 1)`), proves almost-sure ultrametricity of the quantized depth
array, and establishes the exact bijection between its finite-dimensional laws and the recursive
Chinese Restaurant Process `crpProb k (arrayCrpWeights k μ) Finset.univ d`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace ProbabilityTheory

/-! ### Uniform quantization and ultrametric depth preservation -/

section QuantizedDepth

/-- Uniform quantization of `[0, 1]` onto `Fin (k + 1)`: maps `1` to `Fin.last k` and `x ∈ [0, 1)`
to `⌊x * k⌋` (for `k ≥ 1`). -/
noncomputable def quantDepth (k : ℕ) (x : ℝ) : Fin (k + 1) :=
  if _hk : k = 0 then 0
  else ⟨min k (Nat.floor (max 0 (x * k))), Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma quantDepth_zero (x : ℝ) : quantDepth 0 x = 0 := by
  simp [quantDepth]

lemma quantDepth_mono (k : ℕ) : Monotone (quantDepth k) := by
  intro x y hxy
  by_cases hk : k = 0
  · subst hk; simp [quantDepth_zero]
  · simp only [quantDepth, hk, ↓reduceDIte]
    change min k (Nat.floor (max 0 (x * k))) ≤ min k (Nat.floor (max 0 (y * k)))
    refine min_le_min le_rfl (Nat.floor_mono ?_)
    exact max_le_max le_rfl (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg k))

@[simp]
lemma quantDepth_one {k : ℕ} (hk : 1 ≤ k) : quantDepth k 1 = Fin.last k := by
  have hk0 : k ≠ 0 := by omega
  apply Fin.ext
  simp only [quantDepth, hk0, ↓reduceDIte, Fin.val_mk, Fin.val_last]
  rw [one_mul, max_eq_right (Nat.cast_nonneg k), Nat.floor_natCast, min_self]

lemma quantDepth_le_iff {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) (r : Fin k) :
    (quantDepth k x : ℕ) ≤ r ↔ x < ((r : ℕ) + 1 : ℝ) / k := by
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp only [quantDepth, hk0, ↓reduceDIte, Fin.val_mk]
  rw [max_eq_right (mul_nonneg hx hkpos.le), min_le_iff]
  have hrlt : ¬ k ≤ (r : ℕ) := not_le.mpr r.isLt
  simp only [hrlt, false_or]
  rw [← Nat.lt_succ_iff, Nat.floor_lt (mul_nonneg hx hkpos.le), Nat.cast_succ, lt_div_iff₀ hkpos]

/-- Uniform `[0, 1]` grid `r ↦ r / k` on `Fin (k + 1)`. -/
noncomputable def unifGrid (k : ℕ) (r : Fin (k + 1)) : ℝ :=
  if k = 0 then 0 else (r : ℝ) / k

lemma unifGrid_def (k : ℕ) (r : Fin (k + 1)) :
    unifGrid k r = if k = 0 then 0 else (r : ℝ) / k := rfl

lemma unifGrid_zero (k : ℕ) : unifGrid k 0 = 0 := by
  simp [unifGrid]

lemma unifGrid_last {k : ℕ} (hk : 1 ≤ k) : unifGrid k (Fin.last k) = 1 := by
  have hk0 : k ≠ 0 := by omega
  simp [unifGrid, hk0]

lemma monotone_unifGrid (k : ℕ) : Monotone (unifGrid k) := by
  intro i j hij
  by_cases hk : k = 0
  · simp [unifGrid, hk]
  · simp only [unifGrid, hk, ↓reduceIte]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg k)

lemma unifGrid_quantDepth_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    unifGrid k (quantDepth k x) ≤ x ∧ x ≤ unifGrid k (quantDepth k x) + 1 / k := by
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases h1 : x = 1
  · subst h1
    rw [quantDepth_one hk, unifGrid_last hk]
    exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  · have hxlt : x < 1 := lt_of_le_of_ne hx1 h1
    have hxk_lt : x * k < k := (lt_div_iff₀ hkpos).mp (by simpa [div_self hkpos.ne'] using hxlt)
    have hxk_nn : 0 ≤ x * k := mul_nonneg hx0 hkpos.le
    have hfl_lt : Nat.floor (x * k) < k := (Nat.floor_lt hxk_nn).mpr hxk_lt
    have hval : (quantDepth k x : ℕ) = Nat.floor (x * k) := by
      simp only [quantDepth, hk0, ↓reduceDIte, Fin.val_mk]
      rw [max_eq_right hxk_nn, min_eq_right hfl_lt.le]
    have hgrid : unifGrid k (quantDepth k x) = (Nat.floor (x * k) : ℝ) / k := by
      simp [unifGrid, hk0, hval]
    rw [hgrid]
    constructor
    · exact (div_le_iff₀ hkpos).mpr (Nat.floor_le hxk_nn)
    · have hlt := Nat.lt_floor_add_one (x * k)
      rw [← add_div, le_div_iff₀ hkpos]
      linarith

lemma abs_sub_unifGrid_quantDepth_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x - unifGrid k (quantDepth k x)| ≤ 1 / k := by
  obtain ⟨hlo, hhi⟩ := unifGrid_quantDepth_le hk hx0 hx1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Quantized ultrametric depth array associated to `Q : OverlapArray`. -/
noncomputable def arrayDepth (k : ℕ) (Q : OverlapArray) (u v : ℕ) : Fin (k + 1) :=
  quantDepth k (overlapCoord u v Q)

@[fun_prop]
lemma measurable_arrayDepth (k u v : ℕ) : Measurable (fun Q : OverlapArray ↦ arrayDepth k Q u v) :=
  (quantDepth_mono k).measurable.comp (measurable_overlapCoord u v)

/-- Induced CRP cumulative weights `m r = P_μ(arrayDepth k Q 0 1 ≤ r)` for `r : Fin k`. -/
noncomputable def arrayCrpWeights (k : ℕ) (μ : ProbabilityMeasure OverlapArray) (r : Fin k) : ℝ :=
  (μ : Measure OverlapArray).real {Q | (arrayDepth k Q 0 1 : ℕ) ≤ r}

lemma arrayCrpWeights_def (k : ℕ) (μ : ProbabilityMeasure OverlapArray) (r : Fin k) :
    arrayCrpWeights k μ r = (μ : Measure OverlapArray).real {Q | (arrayDepth k Q 0 1 : ℕ) ≤ r} :=
  rfl

lemma arrayCrpWeights_mem_Icc (k : ℕ) (μ : ProbabilityMeasure OverlapArray) (r : Fin k) :
    arrayCrpWeights k μ r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

lemma monotone_arrayCrpWeights (k : ℕ) (μ : ProbabilityMeasure OverlapArray) :
    Monotone (arrayCrpWeights k μ) := by
  intro i j hij
  exact measureReal_mono fun _ (hQ : (arrayDepth k _ 0 1 : ℕ) ≤ (i : ℕ)) ↦
    le_trans hQ hij

/-- Infinite-array ultrametric cone support `(μ : Measure OverlapArray) ultrametricCone = 1`
from `OverlapCloning.hasUltrametricSupport_of_replica_gg`. -/
theorem ultrametricCone_eq_one_of_replica_gg
    {μ : ProbabilityMeasure OverlapArray} (hrep : IsReplicaOverlapLaw μ)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    (μ : Measure OverlapArray) ultrametricCone = 1 :=
  (ultrametricSet012_measure_eq_one_iff_ultrametricCone
    (isReplicaOverlapLaw_iff.mp hrep).1 (isReplicaOverlapLaw_iff.mp hrep).2).mp
    (hasUltrametricSupport_iff.mp (hasUltrametricSupport_of_replica_gg μ hrep hgg))

private lemma ae_isUltrametricOn_arrayDepth (k : ℕ) {μ : ProbabilityMeasure OverlapArray}
    (hrep : IsReplicaOverlapLaw μ) (hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    ∀ᵐ Q ∂(μ : Measure OverlapArray),
      (∀ u v, arrayDepth k Q u v = arrayDepth k Q v u) ∧
      (∀ u, arrayDepth k Q u u = Fin.last k) ∧
      (∀ u w v, min (arrayDepth k Q u w) (arrayDepth k Q w v) ≤ arrayDepth k Q u v) := by
  have hae_unit : ∀ᵐ Q ∂(μ : Measure OverlapArray), Q ∈ unitPsdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_unitPsdOverlapCone.measurableSet).mpr hunit
  have hae_ultra : ∀ᵐ Q ∂(μ : Measure OverlapArray), Q ∈ ultrametricCone :=
    (mem_ae_iff_prob_eq_one isClosed_ultrametricCone.measurableSet).mpr
      (ultrametricCone_eq_one_of_replica_gg hrep hgg)
  filter_upwards [hae_unit, hae_ultra] with Q hQu hQU
  obtain ⟨hpsd, hdiag⟩ := mem_unitPsdOverlapCone_iff.mp hQu
  have hsymm : ∀ u v, Q (u, v) = Q (v, u) := (mem_psdOverlapCone_iff.mp hpsd).1
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun u w v ↦ ?_⟩
  · simp [arrayDepth, overlapCoord_apply, hsymm u v]
  · by_cases hk : k = 0
    · subst hk; simp [arrayDepth, quantDepth_zero]
    · simp only [arrayDepth, hdiag u, quantDepth_one (Nat.pos_of_ne_zero hk)]
  · have hq : min (overlapCoord u w Q) (overlapCoord w v Q) ≤ overlapCoord u v Q := by
      by_cases huw : u = w
      · subst huw; rw [hdiag u]
        exact min_le_right _ _
      · by_cases hwv : w = v
        · subst hwv; rw [hdiag w]
          exact min_le_left _ _
        · by_cases huv : u = v
          · subst huv; rw [hdiag u, overlapCoord_apply]
            exact (min_le_left _ _).trans (Q (u, w)).property.2
          · have hm := (mem_ultrametricCone_iff.mp hQU).2 u v w huv huw (Ne.symm hwv)
            rw [hsymm v w] at hm
            simp only [overlapCoord_apply]
            exact (min_le_iff.mp hm).elim
              (fun h ↦ min_le_of_left_le (Subtype.coe_le_coe.mpr h))
              (fun h ↦ min_le_of_right_le (Subtype.coe_le_coe.mpr h))
    calc min (arrayDepth k Q u w) (arrayDepth k Q w v)
        = quantDepth k (min (overlapCoord u w Q) (overlapCoord w v Q)) :=
          ((quantDepth_mono k).map_min).symm
      _ ≤ quantDepth k (overlapCoord u v Q) := quantDepth_mono k hq

end QuantizedDepth

/-! ### Exact Ghirlanda–Guerra to CRP bijection -/

section GGToCRP

private lemma finite_support_swap_nat (a b : ℕ) : {x | Equiv.swap a b x ≠ x}.Finite :=
  ({a, b} : Finset ℕ).finite_toSet.subset fun x hx ↦ by
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

private lemma gg_coord_indicator {μ : ProbabilityMeasure OverlapArray}
    (hrep : IsReplicaOverlapLaw μ) (hgg : SatisfiesGhirlandaGuerra μ)
    {n : ℕ} (hn : 2 ≤ n) {u : ℕ} (hu : u ∈ Finset.range n)
    {ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ} (hψ : Measurable ψ)
    (hψ_bdd : ∃ M, ∀ x, |ψ x| ≤ M)
    {f : Set.Icc (-1 : ℝ) 1 → ℝ} (hf : Measurable f) (hf_bdd : ∃ M, ∀ x, |f x| ≤ M) :
    ∫ Q, ψ (overlapPrincipal n Q) * f (Q (u, n)) ∂(μ : Measure OverlapArray) =
      (1 / (n : ℝ)) * (∫ Q, ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
          (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) +
        (1 / (n : ℝ)) * ∑ w ∈ (Finset.range n).erase u,
          ∫ Q, ψ (overlapPrincipal n Q) * f (Q (u, w)) ∂(μ : Measure OverlapArray) := by
  have hexch := (isReplicaOverlapLaw_iff.mp hrep).1
  have hun : u < n := Finset.mem_range.mp hu
  let τ : Equiv.Perm ℕ := Equiv.swap 0 u
  have hτ_fin : {x | τ x ≠ x}.Finite := finite_support_swap_nat 0 u
  have hτ_lt (i : Fin n) : (τ i : ℕ) < n := by
    by_cases h0 : (i : ℕ) = 0
    · simpa [τ, h0] using hun
    · by_cases hu' : (i : ℕ) = u
      · simpa [τ, hu'] using Nat.lt_of_le_of_lt (Nat.zero_le u) hun
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h0 hu']
  let τFin (i : Fin n) : Fin n := ⟨τ i, hτ_lt i⟩
  let ψ' : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ :=
    fun A ↦ ψ (fun p ↦ A (τFin p.1, τFin p.2))
  have hψ' : Measurable ψ' :=
    hψ.comp (measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (τFin p.1, τFin p.2))
  obtain ⟨Mψ, hMψ⟩ := hψ_bdd
  have hzero := (satisfiesGhirlandaGuerra_iff.mp hgg) n hn ψ' f hψ'
    ⟨Mψ, fun A ↦ hMψ _⟩ hf hf_bdd
  have hψ'_eq (Q : OverlapArray) : ψ' (overlapPrincipal n (permOverlap τ Q)) =
      ψ (overlapPrincipal n Q) := by
    dsimp only [ψ']
    congr 1
    ext ⟨i, j⟩
    simp only [overlapPrincipal_apply, permOverlap_apply, τFin, τ, Equiv.swap_apply_self]
  have h0n : τ 0 = u := Equiv.swap_apply_left 0 u
  have hτn : τ n = n := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h_lhs : ∫ Q, ψ' (overlapPrincipal n Q) * f (Q (0, n)) ∂(μ : Measure OverlapArray) =
      ∫ Q, ψ (overlapPrincipal n Q) * f (Q (u, n)) ∂(μ : Measure OverlapArray) := by
    have hmeas : Measurable (fun Q : OverlapArray ↦ ψ' (overlapPrincipal n Q) * f (Q (0, n))) :=
      (hψ'.comp (measurable_overlapPrincipal n)).mul (hf.comp (measurable_pi_apply (0, n)))
    rw [← integral_permOverlap_eq hexch hτ_fin hmeas]
    refine integral_congr_ae (ae_of_all _ fun Q ↦ ?_)
    dsimp only
    rw [hψ'_eq Q, permOverlap_apply, h0n, hτn]
  have h_psi : ∫ Q, ψ' (overlapPrincipal n Q) ∂(μ : Measure OverlapArray) =
      ∫ Q, ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray) := by
    have hmeas : Measurable (fun Q : OverlapArray ↦ ψ' (overlapPrincipal n Q)) :=
      hψ'.comp (measurable_overlapPrincipal n)
    rw [← integral_permOverlap_eq hexch hτ_fin hmeas]
    refine integral_congr_ae (ae_of_all _ fun Q ↦ hψ'_eq Q)
  have h_term (ℓ : ℕ) :
      ∫ Q, ψ' (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(μ : Measure OverlapArray) =
        ∫ Q, ψ (overlapPrincipal n Q) * f (Q (u, τ ℓ)) ∂(μ : Measure OverlapArray) := by
    have hmeas : Measurable (fun Q : OverlapArray ↦ ψ' (overlapPrincipal n Q) * f (Q (0, ℓ))) :=
      (hψ'.comp (measurable_overlapPrincipal n)).mul (hf.comp (measurable_pi_apply (0, ℓ)))
    rw [← integral_permOverlap_eq hexch hτ_fin hmeas]
    refine integral_congr_ae (ae_of_all _ fun Q ↦ ?_)
    dsimp only
    rw [hψ'_eq Q, permOverlap_apply, h0n]
  have h_sum : ∑ ℓ ∈ Finset.Ico 1 n,
        ∫ Q, ψ' (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(μ : Measure OverlapArray) =
      ∑ w ∈ (Finset.range n).erase u,
        ∫ Q, ψ (overlapPrincipal n Q) * f (Q (u, w)) ∂(μ : Measure OverlapArray) := by
    simp_rw [h_term]
    refine Finset.sum_bij (fun ℓ _ ↦ τ ℓ) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro ℓ hℓ
      have hℓ1 := (Finset.mem_Ico.mp hℓ).1
      have hℓn := (Finset.mem_Ico.mp hℓ).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
      · intro heq
        have h0 : ℓ = τ u := by rw [← heq]; simp [τ]
        have : τ u = 0 := Equiv.swap_apply_right 0 u
        omega
      · by_cases hlu : ℓ = u
        · rw [hlu, show τ u = 0 by exact Equiv.swap_apply_right 0 u]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne (by omega) hlu]; exact hℓn
    · intro ℓ₁ _ ℓ₂ _ heq; exact τ.injective heq
    · intro w hw
      have hwu := (Finset.mem_erase.mp hw).1
      have hwn := Finset.mem_range.mp (Finset.mem_erase.mp hw).2
      refine ⟨τ w, Finset.mem_Ico.mpr ⟨?_, ?_⟩, by simp [τ]⟩
      · by_contra hlt
        have hw0 : τ w = 0 := by omega
        have : w = u := by
          have := congrArg τ hw0
          simpa [τ] using this
        exact hwu this
      · by_cases hw0 : w = 0
        · rw [hw0, show τ 0 = u by exact Equiv.swap_apply_left 0 u]; exact hun
        · rw [Equiv.swap_apply_of_ne_of_ne hw0 hwu]; exact hwn
  rw [ghirlandaGuerraDefect_def] at hzero
  change (∫ Q, ψ' (overlapPrincipal n Q) * f (Q (0, n)) ∂(μ : Measure OverlapArray)) -
      (1 / (n : ℝ)) * (∫ Q, ψ' (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
        (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) -
      (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
        ∫ Q, ψ' (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(μ : Measure OverlapArray) = 0 at hzero
  rw [h_lhs, h_psi, h_sum] at hzero
  linarith

private lemma ultrametric_eq_of_lt {k : ℕ} {V : Type*} {S : Finset V}
    {d : V → V → Fin (k + 1)} (hd : IsUltrametricOn S d)
    {u w v : V} (hu : u ∈ S) (hw : w ∈ S) (hv : v ∈ S) (hlt : d u w < d u v) :
    d w v = d u w := by
  have h1 : min (d u w) (d u v) ≤ d w v := by
    rw [hd.1 u hu w hw]; exact hd.2.2 w hw u hu v hv
  have h2 : min (d w v) (d u v) ≤ d u w := by
    rw [hd.1 u hu w hw, hd.1 u hu v hv]; exact hd.2.2 w hw v hv u hu
  rw [min_eq_left hlt.le] at h1
  by_contra hne
  have hlt' : d u w < d w v := lt_of_le_of_ne h1 (Ne.symm hne)
  have hmin : d u w < min (d w v) (d u v) := lt_min hlt' hlt
  exact not_lt.mpr h2 hmin

private noncomputable def mExt {k : ℕ} (m : Fin k → ℝ) (r : ℕ) : ℝ :=
  if h : r < k then m ⟨r, h⟩ else 1

private lemma mExt_lt {k : ℕ} (m : Fin k → ℝ) {r : ℕ} (h : r < k) :
    mExt m r = m ⟨r, h⟩ := by simp only [mExt, h, ↓reduceDIte]

private lemma mExt_last {k : ℕ} (m : Fin k → ℝ) : mExt m k = 1 := by
  simp only [mExt, lt_irrefl, ↓reduceDIte]

private lemma mExt_topWeight {k : ℕ} (m : Fin (k + 1) → ℝ) :
    mExt (fun r ↦ m r.succ) k = 1 := by
  simp only [mExt, lt_irrefl, ↓reduceDIte]

private lemma crpInsertCoeff_eq_of_isUltrametricOn {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (m : Fin (k + 1) → ℝ) {S : Finset V} {v₀ : V}, v₀ ∉ S → S.Nonempty →
      ∀ {d : V → V → Fin (k + 2)}, IsUltrametricOn (insert v₀ S) d →
      ∀ {r_max : Fin (k + 2)} {u₀ : V}, u₀ ∈ S → d u₀ v₀ = r_max →
      (∀ u ∈ S, d u v₀ ≤ r_max) →
      if (r_max : ℕ) = 0 then
        crpInsertCoeff (k + 1) m S v₀ d = ((level0Blocks S d).card : ℝ) * m 0
      else
        let C := S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)
        let p := if (r_max : ℕ) = k + 1 then C.card
          else (C.image fun u ↦ C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ)).card
        crpInsertCoeff (k + 1) m S v₀ d =
          (p : ℝ) * mExt m r_max - m ⟨(r_max : ℕ) - 1, by
            have := r_max.isLt; omega⟩
  | 0, m, S, v₀, hv₀, hS, d, hd', r_max, u₀, hu₀, hdu₀, hmax => by
    have hr2 : (r_max : ℕ) < 2 := r_max.isLt
    by_cases hr0 : (r_max : ℕ) = 0
    · simp only [hr0, ↓reduceIte]
      have hempty : (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu h1
        have hle := hmax u hu
        change (d u v₀ : ℕ) ≤ (r_max : ℕ) at hle
        omega
      change (if _ = (∅ : Finset V) then _ else _) = _
      simp only [hempty, ↓reduceIte]
    · simp only [hr0, ↓reduceIte]
      have hr1 : (r_max : ℕ) = 1 := by omega
      simp only [hr1, Nat.zero_add, ↓reduceIte]
      have hT₀ : (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = S.filter fun w ↦ 1 ≤ (d u₀ w : ℕ) := by
        ext w; simp only [Finset.mem_filter]
        refine and_congr_right fun hw ↦ ⟨fun hwv ↦ ?_, fun huw ↦ ?_⟩
        · have hmin := hd'.2.2 u₀ (Finset.mem_insert_of_mem hu₀) v₀ (Finset.mem_insert_self _ _)
            w (Finset.mem_insert_of_mem hw)
          have hvw : d v₀ w = d w v₀ := hd'.1 v₀ (Finset.mem_insert_self _ _) w
            (Finset.mem_insert_of_mem hw)
          rw [hdu₀, hvw] at hmin
          change min (r_max : ℕ) (d w v₀ : ℕ) ≤ (d u₀ w : ℕ) at hmin
          omega
        · have hmin := hd'.2.2 w (Finset.mem_insert_of_mem hw) u₀
            (Finset.mem_insert_of_mem hu₀) v₀ (Finset.mem_insert_self _ _)
          have hwu : d w u₀ = d u₀ w := hd'.1 w (Finset.mem_insert_of_mem hw) u₀
            (Finset.mem_insert_of_mem hu₀)
          rw [hwu, hdu₀] at hmin
          change min (d u₀ w : ℕ) (r_max : ℕ) ≤ (d w v₀ : ℕ) at hmin
          omega
      have hne : (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) ≠ ∅ := by
        apply Finset.Nonempty.ne_empty
        exact ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, by omega⟩⟩
      have hall : ∀ u ∈ S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ), depthDrop d u v₀ = 0 := fun u hu ↦ by
        apply Fin.ext
        have h1 := (Finset.mem_filter.mp hu).2
        have hle := hmax u (Finset.mem_filter.mp hu).1
        change (d u v₀ : ℕ) ≤ (r_max : ℕ) at hle
        simp only [depthDrop_val, Fin.val_zero]; omega
      change (if (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = ∅ then _
        else if ∀ u ∈ S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ), depthDrop d u v₀ = 0 then _ else _) = _
      simp only [hne, eq_true hall, ↓reduceIte, topBlockCount_zero, topWeight_zero, mul_one,
        mExt_last, Nat.sub_self, Fin.mk_zero]
      rw [hT₀]
  | k + 1, m, S, v₀, hv₀, hS, d, hd', r_max, u₀, hu₀, hdu₀, hmax => by
    let T₀ := S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)
    by_cases hr0 : (r_max : ℕ) = 0
    · simp only [hr0, ↓reduceIte]
      have hempty : T₀ = ∅ := by
        ext u; simp only [T₀, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hu h1
        have hle := hmax u hu
        change (d u v₀ : ℕ) ≤ (r_max : ℕ) at hle
        omega
      change (if T₀ = ∅ then _ else _) = _
      simp only [hempty, ↓reduceIte]
    · simp only [hr0, ↓reduceIte]
      have hne : T₀ ≠ ∅ := Finset.Nonempty.ne_empty
        ⟨u₀, Finset.mem_filter.mpr ⟨hu₀, by omega⟩⟩
      have hu₀_T₀ : u₀ ∈ T₀ := Finset.mem_filter.mpr ⟨hu₀, by omega⟩
      have hv₀_not_T₀ : v₀ ∉ T₀ := fun h ↦ hv₀ (Finset.mem_filter.mp h).1
      have hT₀_ne : T₀.Nonempty := ⟨u₀, hu₀_T₀⟩
      have hT₀_ultra : IsUltrametricOn (insert v₀ T₀) (depthDrop d) := by
        refine ⟨fun u hu v hv ↦ Fin.ext ?_, fun u hu ↦ Fin.ext ?_, fun u hu w hw v hv ↦ ?_⟩
        · have hu' : u ∈ insert v₀ S := by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hu).1
          have hv' : v ∈ insert v₀ S := by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hv).1
          simp [depthDrop_val, hd'.1 u hu' v hv']
        · have hu' : u ∈ insert v₀ S := by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hu).1
          simp [depthDrop_val, hd'.2.1 u hu']
        · have hu' : u ∈ insert v₀ S := by
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hu).1
          have hw' : w ∈ insert v₀ S := by
            rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hw).1
          have hv' : v ∈ insert v₀ S := by
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp hv).1
          change min ((d u w : ℕ) - 1) ((d w v : ℕ) - 1) ≤ (d u v : ℕ) - 1
          have hm := hd'.2.2 u hu' w hw' v hv'
          change min (d u w : ℕ) (d w v : ℕ) ≤ (d u v : ℕ) at hm
          omega
      by_cases hr1 : (r_max : ℕ) = 1
      · have hall : ∀ u ∈ T₀, depthDrop d u v₀ = 0 := fun u hu ↦ by
          apply Fin.ext
          have h1 := (Finset.mem_filter.mp hu).2
          have hle := hmax u (Finset.mem_filter.mp hu).1
          change (d u v₀ : ℕ) ≤ (r_max : ℕ) at hle
          simp only [depthDrop_val, Fin.val_zero]; omega
        change (if T₀ = ∅ then _ else if ∀ u ∈ T₀, depthDrop d u v₀ = 0 then _ else _) = _
        simp only [hne, eq_true hall, ↓reduceIte]
        have hC_eq : T₀ = S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ) := by
          ext w; simp only [T₀, Finset.mem_filter]; refine and_congr_right fun hw ↦ ?_
          rw [hr1]; constructor <;> intro h
          · have hmin := hd'.2.2 u₀ (Finset.mem_insert_of_mem hu₀) v₀ (Finset.mem_insert_self _ _)
              w (Finset.mem_insert_of_mem hw)
            have hvw := hd'.1 v₀ (Finset.mem_insert_self _ _) w (Finset.mem_insert_of_mem hw)
            rw [hdu₀, hvw] at hmin
            change min (r_max : ℕ) (d w v₀ : ℕ) ≤ (d u₀ w : ℕ) at hmin; omega
          · have hmin := hd'.2.2 w (Finset.mem_insert_of_mem hw) u₀
              (Finset.mem_insert_of_mem hu₀) v₀ (Finset.mem_insert_self _ _)
            have hwu := hd'.1 w (Finset.mem_insert_of_mem hw) u₀ (Finset.mem_insert_of_mem hu₀)
            rw [hwu, hdu₀] at hmin
            change min (d u₀ w : ℕ) (r_max : ℕ) ≤ (d w v₀ : ℕ) at hmin; omega
        have hne_last : (r_max : ℕ) ≠ k + 2 := by omega
        simp only [hne_last, ↓reduceIte]
        have hbl' : topBlockCount (k + 1) T₀ (depthDrop d) =
            ((S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)).image
              fun u ↦ (S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)).filter
                fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ)).card := by
          rw [← hC_eq]
          simp only [topBlockCount_succ, level0Blocks_def]
          congr 1; ext B
          simp only [Finset.mem_image, level0Class_def]
          refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
          have hflt : (T₀.filter fun v ↦ 1 ≤ (depthDrop d u v : ℕ)) =
              T₀.filter fun w ↦ 1 + 1 ≤ (d u w : ℕ) := by
            ext w; simp only [Finset.mem_filter]
            refine and_congr_right fun _ ↦ ?_
            rw [depthDrop_val]; omega
          rw [hr1, hflt]
        have hm1 : mExt m (r_max : ℕ) = m 1 := by
          rw [mExt_lt m (by omega : (r_max : ℕ) < k + 2)]
          congr 1; exact Fin.ext hr1
        have hm0 : m ⟨(r_max : ℕ) - 1, by have := r_max.isLt; omega⟩ = m 0 := by
          congr 1; exact Fin.ext (by simp [hr1])
        rw [hbl', topWeight_succ, hm1, hm0]; rfl
      · have hnot_all : ¬ ∀ u ∈ T₀, depthDrop d u v₀ = 0 := by
          intro h
          have hz := congrArg Fin.val (h u₀ hu₀_T₀)
          simp only [depthDrop_val, hdu₀, Fin.val_zero] at hz; omega
        change (if T₀ = ∅ then _ else if ∀ u ∈ T₀, depthDrop d u v₀ = 0 then _ else _) = _
        simp only [hne, hnot_all, ↓reduceIte]
        let r' : Fin (k + 2) := depthDrop d u₀ v₀
        have hr' : (r' : ℕ) = (r_max : ℕ) - 1 := by simp [r', depthDrop_val, hdu₀]
        have hdu₀_val : (d u₀ v₀ : ℕ) = (r_max : ℕ) := congrArg Fin.val hdu₀
        have hmax' : ∀ u ∈ T₀, depthDrop d u v₀ ≤ r' := fun u hu ↦ by
          change (d u v₀ : ℕ) - 1 ≤ (d u₀ v₀ : ℕ) - 1
          have hle := hmax u (Finset.mem_filter.mp hu).1
          change (d u v₀ : ℕ) ≤ (r_max : ℕ) at hle
          omega
        have ih := crpInsertCoeff_eq_of_isUltrametricOn (k := k) (fun r : Fin (k + 1) ↦ m r.succ)
          hv₀_not_T₀ hT₀_ne hT₀_ultra hu₀_T₀ rfl hmax'
        have hr'_ne : (depthDrop d u₀ v₀ : ℕ) ≠ 0 := by
          change (r' : ℕ) ≠ 0; omega
        simp only [hr'_ne, ↓reduceIte] at ih
        rw [ih]
        have hC_sub : (T₀.filter fun w ↦ (r' : ℕ) ≤ (depthDrop d u₀ w : ℕ)) =
            S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ) := by
          ext w; simp only [T₀, Finset.mem_filter]
          constructor
          · intro ⟨⟨hwS, _⟩, h⟩
            rw [hr', depthDrop_val] at h
            exact ⟨hwS, by omega⟩
          · intro ⟨hwS, h⟩
            have hwn : 1 ≤ (d w v₀ : ℕ) := by
              have hmin := hd'.2.2 w (Finset.mem_insert_of_mem hwS) u₀
                (Finset.mem_insert_of_mem hu₀) v₀ (Finset.mem_insert_self _ _)
              have hwu := hd'.1 w (Finset.mem_insert_of_mem hwS) u₀ (Finset.mem_insert_of_mem hu₀)
              rw [hwu, hdu₀] at hmin
              change min (d u₀ w : ℕ) (r_max : ℕ) ≤ (d w v₀ : ℕ) at hmin; omega
            rw [hr', depthDrop_val]
            exact ⟨⟨hwS, hwn⟩, by omega⟩
        have hmext_eq : mExt (fun r : Fin (k + 1) ↦ m r.succ) r' = mExt m r_max := by
          by_cases htop : (r_max : ℕ) = k + 2
          · have htop' : ¬ (r' : ℕ) < k + 1 := by omega
            have htop'' : ¬ (r_max : ℕ) < k + 2 := by omega
            simp [mExt, htop', htop'']
          · have hlt' : (r' : ℕ) < k + 1 := by omega
            have hlt : (r_max : ℕ) < k + 2 := by omega
            rw [mExt_lt _ hlt', mExt_lt _ hlt]
            congr 1; exact Fin.ext (by simp [hr']; omega)
        have hm_sub_eq :
            m (⟨(r' : ℕ) - 1, by omega⟩ : Fin (k + 1)).succ =
              m ⟨(r_max : ℕ) - 1, by have := r_max.isLt; omega⟩ := by
          congr 1; exact Fin.ext (by simp [hr']; omega)
        have hp_eq : (if (r' : ℕ) = k + 1 then
              (T₀.filter fun w ↦ (r' : ℕ) ≤ (depthDrop d u₀ w : ℕ)).card
            else ((T₀.filter fun w ↦ (r' : ℕ) ≤ (depthDrop d u₀ w : ℕ)).image
              fun u ↦ (T₀.filter fun w ↦ (r' : ℕ) ≤ (depthDrop d u₀ w : ℕ)).filter
                fun w ↦ (r' : ℕ) + 1 ≤ (depthDrop d u w : ℕ)).card) =
            (if (r_max : ℕ) = k + 2 then
              (S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)).card
            else ((S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)).image
              fun u ↦ (S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)).filter
                fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ)).card) := by
          rw [hC_sub]
          by_cases htop : (r_max : ℕ) = k + 2
          · have htop' : (r' : ℕ) = k + 1 := by omega
            simp only [htop, htop', ↓reduceIte]
          · have hne' : (r' : ℕ) ≠ k + 1 := by omega
            simp only [hne', htop, ↓reduceIte]
            congr 1; ext B; simp only [Finset.mem_image]
            refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
            have hset : ((S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)).filter
                  fun w ↦ (r' : ℕ) + 1 ≤ (depthDrop d u w : ℕ)) =
                ((S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)).filter
                  fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ)) := by
              ext w; simp only [Finset.mem_filter]
              refine and_congr_right fun _ ↦ ?_
              rw [hr', depthDrop_val]; omega
            rw [hset]
        dsimp only [r'] at hmext_eq hm_sub_eq hp_eq
        rw [hmext_eq, hm_sub_eq, hp_eq]

private lemma measureReal_biUnion_ae_disjoint {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Set α}
    (hf : ∀ i ∈ s, MeasurableSet (f i))
    (hd : (s : Set ι).Pairwise fun i j ↦ μ (f i ∩ f j) = 0) :
    μ.real (⋃ i ∈ s, f i) = ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : MeasurableSet (⋃ i ∈ s, f i) :=
      s.measurableSet_biUnion fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hdisj : AEDisjoint μ (f a) (⋃ i ∈ s, f i) := by
      change μ (f a ∩ ⋃ i ∈ s, f i) = 0
      rw [Set.inter_iUnion₂]
      refine measure_biUnion_null_iff s.countable_toSet |>.mpr fun i hi ↦ ?_
      exact hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    have hiu : (⋃ i ∈ insert a s, f i) = f a ∪ (⋃ i ∈ s, f i) := by
      ext x; simp [Finset.mem_insert]
    rw [hiu, Finset.sum_insert ha,
      measureReal_union₀ (h₁ := measure_ne_top _ _) (h₂ := measure_ne_top _ _)
        hfs.nullMeasurableSet hdisj,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (hd.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))]

private lemma measureReal_arrayDepth_range_eq_crpProb (k : ℕ)
    {μ : ProbabilityMeasure OverlapArray} (hrep : IsReplicaOverlapLaw μ)
    (hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (d : ℕ → ℕ → Fin (k + 1)),
      (μ : Measure OverlapArray).real
          {Q | ∀ u ∈ Finset.range n, ∀ v ∈ Finset.range n, arrayDepth k Q u v = d u v} =
        crpProb k (arrayCrpWeights k μ) (Finset.range n) d := by
  classical
  let μ0 : Measure OverlapArray := (μ : Measure OverlapArray)
  let m : Fin k → ℝ := arrayCrpWeights k μ
  have hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1 := arrayCrpWeights_mem_Icc k μ
  have hm_mono : Monotone m := monotone_arrayCrpWeights k μ
  have hae_ultra := ae_isUltrametricOn_arrayDepth k hrep hunit hgg
  intro n hn d
  induction n, hn using Nat.le_induction with
  | base =>
    have hset_eq (Q : OverlapArray) :
        (∀ u ∈ Finset.range 1, ∀ v ∈ Finset.range 1, arrayDepth k Q u v = d u v) ↔
          arrayDepth k Q 0 0 = d 0 0 := by simp
    simp_rw [hset_eq]
    by_cases h00 : d 0 0 = Fin.last k
    · have hu : IsUltrametricOn ({0} : Finset ℕ) d :=
        ⟨fun u hu v hv ↦ by simp_all, fun u hu ↦ by simp_all, fun u hu w hw v hv ↦ by simp_all⟩
      have hae1 : ∀ᵐ Q ∂μ0, arrayDepth k Q 0 0 = d 0 0 := by
        filter_upwards [hae_ultra] with Q hQ
        rw [hQ.2.1 0, h00]
      rw [show Finset.range 1 = ({0} : Finset ℕ) by decide]
      have hcrp : crpProb k m {0} d = 1 := by
        rw [crpProb_def]
        simp only [hu, ↓reduceIte, Finset.card_singleton, Nat.sub_self,
          Nat.factorial_zero, Nat.cast_one, div_one]
        exact crpRaw_singleton m hu
      rw [hcrp]
      have hm1 : μ0 {Q | arrayDepth k Q 0 0 = d 0 0} = 1 :=
        (mem_ae_iff_prob_eq_one
          ((MeasurableSet.of_discrete (s := {d 0 0})).preimage
            (measurable_arrayDepth k 0 0))).mp hae1
      change μ0.real {Q | arrayDepth k Q 0 0 = d 0 0} = 1
      rw [Measure.real_def, hm1, ENNReal.toReal_one]
    · have hnu : ¬ IsUltrametricOn (Finset.range 1) d := fun hu ↦
        h00 (hu.2.1 0 (Finset.mem_range.mpr zero_lt_one))
      rw [crpProb_of_not_ultrametric m hnu]
      have hae0 : ∀ᵐ Q ∂μ0, arrayDepth k Q 0 0 ≠ d 0 0 := by
        filter_upwards [hae_ultra] with Q hQ
        rw [hQ.2.1 0]; exact Ne.symm h00
      have hnull : μ0 {Q | arrayDepth k Q 0 0 = d 0 0} = 0 := by
        simpa only [not_not] using ae_iff.mp hae0
      change μ0.real {Q | arrayDepth k Q 0 0 = d 0 0} = 0
      rw [Measure.real_def, hnull, ENNReal.toReal_zero]
  | succ n hn ih =>
    let S : Finset ℕ := Finset.range n
    have hv₀ : n ∉ S := Finset.notMem_range_self
    have hS : S.Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
    have hrange : Finset.range (n + 1) = insert n S := Finset.range_add_one
    rw [hrange]
    by_cases hd' : IsUltrametricOn (insert n S) d
    · have hd : IsUltrametricOn S d := isUltrametricOn_mono (Finset.subset_insert _ _) hd'
      have hES'_eq : ∀ᵐ Q ∂μ0,
          (Q ∈ {Q | ∀ u ∈ insert n S, ∀ v ∈ insert n S, arrayDepth k Q u v = d u v}) ↔
            (Q ∈ {Q | ∀ u ∈ S, ∀ v ∈ S, arrayDepth k Q u v = d u v} ∩
              {Q | ∀ u ∈ S, arrayDepth k Q u n = d u n}) := by
        filter_upwards [hae_ultra] with Q hQ
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · intro h
          exact ⟨fun u hu v hv ↦ h u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv),
            fun u hu ↦ h u (Finset.mem_insert_of_mem hu) n (Finset.mem_insert_self _ _)⟩
        · rintro ⟨hS_eq, hun⟩ u hu v hv
          rcases Finset.mem_insert.mp hu with rfl | huS <;>
            rcases Finset.mem_insert.mp hv with rfl | hvS
          · rw [hQ.2.1 _, hd'.2.1 _ (Finset.mem_insert_self _ _)]
          · rw [hQ.1 _ v, hd'.1 _ (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hvS)]
            exact hun v hvS
          · exact hun u huS
          · exact hS_eq u huS v hvS
      have hmeas_ES : MeasurableSet
          {Q : OverlapArray | ∀ u ∈ S, ∀ v ∈ S, arrayDepth k Q u v = d u v} := by
        refine MeasurableSet.of_compl ?_
        have hEq : {Q : OverlapArray | ∀ u ∈ S, ∀ v ∈ S, arrayDepth k Q u v = d u v}ᶜ =
            ⋃ u ∈ S, ⋃ v ∈ S, {Q | arrayDepth k Q u v ≠ d u v} := by ext Q; simp
        rw [hEq]
        exact S.measurableSet_biUnion fun u _ ↦ S.measurableSet_biUnion fun v _ ↦
          (MeasurableSet.of_discrete (s := {d u v}ᶜ)).preimage (measurable_arrayDepth k u v)
      have hmeas_col : MeasurableSet {Q : OverlapArray | ∀ u ∈ S, arrayDepth k Q u n = d u n} := by
        refine MeasurableSet.of_compl ?_
        have hEq : {Q : OverlapArray | ∀ u ∈ S, arrayDepth k Q u n = d u n}ᶜ =
            ⋃ u ∈ S, {Q | arrayDepth k Q u n ≠ d u n} := by ext Q; simp
        rw [hEq]
        exact S.measurableSet_biUnion fun u _ ↦
          (MeasurableSet.of_discrete (s := {d u n}ᶜ)).preimage (measurable_arrayDepth k u n)
      have hreal_eq : μ0.real {Q | ∀ u ∈ insert n S, ∀ v ∈ insert n S, arrayDepth k Q u v = d u v} =
          μ0.real ({Q | ∀ u ∈ S, ∀ v ∈ S, arrayDepth k Q u v = d u v} ∩
            {Q | ∀ u ∈ S, arrayDepth k Q u n = d u n}) := by
        have h1 : μ0 {Q | ∀ u ∈ insert n S, ∀ v ∈ insert n S, arrayDepth k Q u v = d u v} =
            μ0 ({Q | ∀ u ∈ S, ∀ v ∈ S, arrayDepth k Q u v = d u v} ∩
              {Q | ∀ u ∈ S, arrayDepth k Q u n = d u n}) :=
          measure_congr hES'_eq
        simp only [Measure.real_def, h1]
      rw [hreal_eq, crpProb_insert hm hm_mono hv₀ hS hd', ← ih, Finset.card_range]
      cases k with
      | zero =>
        have hcol_univ : {Q : OverlapArray | ∀ u ∈ S, arrayDepth 0 Q u n = d u n} = Set.univ := by
          ext Q; simp [arrayDepth, Fin.eq_zero]
        rw [hcol_univ, Set.inter_univ, crpInsertCoeff_zero, Finset.card_range,
          div_self (Nat.cast_ne_zero.mpr (by omega)), one_mul]
      | succ k' =>
        by_cases hn1 : n = 1
        · subst hn1
          have hS1 : S = {0} := rfl
          have hES_univ : ∀ᵐ Q ∂μ0,
              Q ∈ {Q : OverlapArray | ∀ u ∈ S, ∀ v ∈ S, arrayDepth (k' + 1) Q u v = d u v} := by
            filter_upwards [hae_ultra] with Q hQ
            intro u hu v hv
            have hu0 : u = 0 := Finset.mem_singleton.mp (hS1 ▸ hu)
            have hv0 : v = 0 := Finset.mem_singleton.mp (hS1 ▸ hv)
            subst hu0 hv0
            rw [hQ.2.1 0, hd'.2.1 0 (Finset.mem_insert_of_mem hu)]
          have hmES1 : μ0.real {Q : OverlapArray | ∀ u ∈ S, ∀ v ∈ S,
                arrayDepth (k' + 1) Q u v = d u v} = 1 := by
            rw [Measure.real_def, (mem_ae_iff_prob_eq_one hmeas_ES).mp hES_univ, ENNReal.toReal_one]
          have hinter_eq : μ0.real ({Q | ∀ u ∈ S, ∀ v ∈ S, arrayDepth (k' + 1) Q u v = d u v} ∩
                {Q | ∀ u ∈ S, arrayDepth (k' + 1) Q u 1 = d u 1}) =
              μ0.real {Q | arrayDepth (k' + 1) Q 0 1 = d 0 1} := by
            have heq : ({Q : OverlapArray | ∀ u ∈ S, ∀ v ∈ S, arrayDepth (k' + 1) Q u v = d u v} ∩
                  {Q | ∀ u ∈ S, arrayDepth (k' + 1) Q u 1 = d u 1}) =ᵐ[μ0]
                {Q | arrayDepth (k' + 1) Q 0 1 = d 0 1} := by
              filter_upwards [hES_univ] with Q hQ
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hS1, Finset.mem_singleton,
                forall_eq]
              exact ⟨fun h ↦ h.2,
                fun h ↦ ⟨hQ 0 (hS1 ▸ Finset.mem_singleton_self 0)
                  0 (hS1 ▸ Finset.mem_singleton_self 0), h⟩⟩
            simp only [Measure.real_def, measure_congr heq]
          rw [hinter_eq, hmES1, mul_one, Nat.cast_one, div_one]
          have hcoeff := crpInsertCoeff_eq_of_isUltrametricOn m hv₀ hS hd'
            (u₀ := 0) (Finset.mem_range.mpr zero_lt_one) rfl (fun u hu ↦ by
              have hu0 : u = 0 := Finset.mem_singleton.mp (hS1 ▸ hu); subst hu0; exact le_rfl)
          by_cases hd0 : (d 0 1 : ℕ) = 0
          · simp only [hd0, ↓reduceIte] at hcoeff
            have hbl1 : (level0Blocks S d).card = 1 := by
              rw [hS1, level0Blocks_def, Finset.image_singleton, Finset.card_singleton]
            rw [hcoeff, hbl1, Nat.cast_one, one_mul]
            have hset0 : {Q : OverlapArray | arrayDepth (k' + 1) Q 0 1 = d 0 1} =
                {Q | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ 0} := by
              ext Q; simp only [Set.mem_ofPred_eq, Fin.ext_iff, hd0]; omega
            rw [hset0]; rfl
          · simp only [hd0, ↓reduceIte] at hcoeff
            have hC1 : (S.filter fun w ↦ (d 0 1 : ℕ) ≤ (d 0 w : ℕ)) = {0} := by
              ext w; simp only [hS1, Finset.mem_filter, Finset.mem_singleton]
              refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
              subst h
              rw [hd'.2.1 0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 0))]
              exact Fin.is_le _
            have hp1 : (if (d 0 1 : ℕ) = k' + 1 then
                  (S.filter fun w ↦ (d 0 1 : ℕ) ≤ (d 0 w : ℕ)).card
                else ((S.filter fun w ↦ (d 0 1 : ℕ) ≤ (d 0 w : ℕ)).image
                  fun u ↦ (S.filter fun w ↦ (d 0 1 : ℕ) ≤ (d 0 w : ℕ)).filter
                    fun w ↦ (d 0 1 : ℕ) + 1 ≤ (d u w : ℕ)).card) = 1 := by
              rw [hC1]; split_ifs with htop
              · simp
              · have him : ({0} : Finset ℕ).image (fun u ↦ ({0} : Finset ℕ).filter
                    fun w ↦ (d 0 1 : ℕ) + 1 ≤ (d u w : ℕ)) = {{0}} := by
                  rw [Finset.image_singleton]; congr 1; ext w
                  simp only [Finset.mem_filter, Finset.mem_singleton]
                  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
                  subst h
                  rw [hd'.2.1 0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 0))]
                  change (d 0 1 : ℕ) + 1 ≤ k' + 1
                  have := (d 0 1).isLt; omega
                rw [him, Finset.card_singleton]
            rw [hp1, Nat.cast_one, one_mul] at hcoeff
            rw [hcoeff]
            let rprev : Fin (k' + 1) := ⟨(d 0 1 : ℕ) - 1, by have := (d 0 1).isLt; omega⟩
            have hsub : {Q : OverlapArray | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ (rprev : ℕ)} ⊆
                {Q | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ (d 0 1 : ℕ)} :=
              fun _ hQ ↦ le_trans hQ (Nat.sub_le _ _)
            have hdiff : {Q : OverlapArray | arrayDepth (k' + 1) Q 0 1 = d 0 1} =
                {Q | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ (d 0 1 : ℕ)} \
                  {Q | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ (rprev : ℕ)} := by
              ext Q; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Fin.ext_iff, rprev]
              omega
            have hmeas_le (a : ℕ) : MeasurableSet
                {Q : OverlapArray | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ a} :=
              (MeasurableSet.of_discrete (s := {x : Fin (k' + 2) | (x : ℕ) ≤ a})).preimage
                (measurable_arrayDepth _ 0 1)
            rw [hdiff, measureReal_sdiff (μ := μ0) hsub
              (hmeas_le (rprev : ℕ)) (measure_ne_top μ0 _)]
            congr 1
            by_cases htop : (d 0 1 : ℕ) = k' + 1
            · rw [show mExt m (d 0 1) = 1 by simp [mExt, htop]]
              have huniv : {Q : OverlapArray | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ (d 0 1 : ℕ)} =
                  Set.univ := by
                ext Q; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, htop]
                exact Nat.le_of_lt_succ (arrayDepth (k' + 1) Q 0 1).isLt
              rw [huniv, probReal_univ]
            · have hlt : (d 0 1 : ℕ) < k' + 1 := by have := (d 0 1).isLt; omega
              rw [mExt_lt m hlt]; rfl
        · have hn2 : 2 ≤ n := by omega
          let E_S := {Q : OverlapArray | ∀ u ∈ S, ∀ v ∈ S, arrayDepth (k' + 1) Q u v = d u v}
          let ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ :=
            fun A ↦ if ∀ i j : Fin n, quantDepth (k' + 1) (A (i, j) : ℝ) = d i j then 1 else 0
          have hψ_meas : Measurable ψ := by
            refine Measurable.ite ?_ measurable_const measurable_const
            refine MeasurableSet.of_compl ?_
            have hEq : {A : Fin n × Fin n → Set.Icc (-1 : ℝ) 1 |
                  ∀ i j : Fin n, quantDepth (k' + 1) (A (i, j) : ℝ) = d i j}ᶜ =
                ⋃ i : Fin n, ⋃ j : Fin n,
                  {A | quantDepth (k' + 1) (A (i, j) : ℝ) ≠ d i j} := by ext A; simp
            rw [hEq]
            exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
              (MeasurableSet.of_discrete (s := {d i j}ᶜ)).preimage
                ((quantDepth_mono _).measurable.comp
                  (measurable_subtypeVal.comp (measurable_pi_apply (i, j))))
          have hψ_eq (Q : OverlapArray) :
              ψ (overlapPrincipal n Q) = Set.indicator E_S (fun _ ↦ (1 : ℝ)) Q := by
            by_cases hQ : Q ∈ E_S
            · have h1 : ∀ i j : Fin n, quantDepth (k' + 1) (overlapPrincipal n Q (i, j) : ℝ) =
                  d i j := fun i j ↦ by
                rw [overlapPrincipal_apply, ← overlapCoord_apply]
                exact hQ i (Finset.mem_range.mpr i.isLt) j (Finset.mem_range.mpr j.isLt)
              simp only [ψ, Set.indicator_of_mem hQ, eq_true h1, ↓reduceIte]
            · have h1 : ¬ ∀ i j : Fin n, quantDepth (k' + 1) (overlapPrincipal n Q (i, j) : ℝ) =
                  d i j := fun h ↦ hQ fun u hu v hv ↦ by
                have hij := h ⟨u, Finset.mem_range.mp hu⟩ ⟨v, Finset.mem_range.mp hv⟩
                rw [overlapPrincipal_apply, ← overlapCoord_apply] at hij
                exact hij
              simp only [ψ, Set.indicator_of_notMem hQ, h1, ↓reduceIte]
          have hgg_tail (u : ℕ) (hu : u ∈ S) (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k' + 1) :
              μ0.real (E_S ∩ {Q | r ≤ (arrayDepth (k' + 1) Q u n : ℕ)}) =
                (1 / (n : ℝ)) * ((1 - m ⟨r - 1, by omega⟩) +
                    ((S.filter fun w ↦ w ≠ u ∧ r ≤ (d u w : ℕ)).card : ℝ)) *
                  μ0.real E_S := by
            let f : Set.Icc (-1 : ℝ) 1 → ℝ :=
              fun x ↦ if r ≤ (quantDepth (k' + 1) (x : ℝ) : ℕ) then 1 else 0
            have hf_meas : Measurable f :=
              Measurable.ite
                ((MeasurableSet.of_discrete (s := {x : Fin (k' + 2) | r ≤ (x : ℕ)})).preimage
                  ((quantDepth_mono _).measurable.comp measurable_subtypeVal))
                measurable_const measurable_const
            have hf_eq (Q : OverlapArray) (a b : ℕ) :
                f (Q (a, b)) = if r ≤ (arrayDepth (k' + 1) Q a b : ℕ) then 1 else 0 := by
              simp [f, arrayDepth, overlapCoord_apply]
            have h0 := gg_coord_indicator hrep hgg hn2 hu hψ_meas
              ⟨1, fun A ↦ by dsimp [ψ]; split_ifs <;> norm_num⟩
              hf_meas ⟨1, fun x ↦ by dsimp [f]; split_ifs <;> norm_num⟩
            have hmeas_ge (a b : ℕ) :
                MeasurableSet {Q : OverlapArray | r ≤ (arrayDepth (k' + 1) Q a b : ℕ)} :=
              (MeasurableSet.of_discrete (s := {x : Fin (k' + 2) | r ≤ (x : ℕ)})).preimage
                (measurable_arrayDepth _ a b)
            have hint_lhs : ∫ Q, ψ (overlapPrincipal n Q) * f (Q (u, n)) ∂μ0 =
                μ0.real (E_S ∩ {Q | r ≤ (arrayDepth (k' + 1) Q u n : ℕ)}) := by
              have hfun : (fun Q ↦ ψ (overlapPrincipal n Q) * f (Q (u, n))) =
                  (E_S ∩ {Q | r ≤ (arrayDepth (k' + 1) Q u n : ℕ)}).indicator
                    (fun _ ↦ (1 : ℝ)) := by
                ext Q; rw [hψ_eq Q, hf_eq Q u n]
                by_cases h1 : Q ∈ E_S <;> by_cases h2 : r ≤ (arrayDepth (k' + 1) Q u n : ℕ) <;>
                  simp [h1, h2]
              rw [hfun, integral_indicator (hmeas_ES.inter (hmeas_ge u n)), setIntegral_const,
                smul_eq_mul, mul_one]
            have hint_psi : ∫ Q, ψ (overlapPrincipal n Q) ∂μ0 = μ0.real E_S := by
              rw [show (fun Q ↦ ψ (overlapPrincipal n Q)) =
                  E_S.indicator (fun _ ↦ (1 : ℝ)) from funext hψ_eq,
                integral_indicator hmeas_ES, setIntegral_const, smul_eq_mul, mul_one]
            have hint_01 : ∫ Q, f (Q (0, 1)) ∂μ0 = 1 - m ⟨r - 1, by omega⟩ := by
              have hfun : (fun Q : OverlapArray ↦ f (Q (0, 1))) =
                  {Q : OverlapArray | r ≤ (arrayDepth (k' + 1) Q 0 1 : ℕ)}.indicator
                    (fun _ ↦ (1 : ℝ)) := by
                ext Q; rw [hf_eq Q 0 1]
                by_cases h : r ≤ (arrayDepth (k' + 1) Q 0 1 : ℕ) <;> simp [h]
              have hcompl : {Q : OverlapArray | r ≤ (arrayDepth (k' + 1) Q 0 1 : ℕ)} =
                  ({Q : OverlapArray | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ r - 1})ᶜ := by
                ext Q; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega
              have hml : MeasurableSet
                  {Q : OverlapArray | (arrayDepth (k' + 1) Q 0 1 : ℕ) ≤ r - 1} :=
                (MeasurableSet.of_discrete (s := {x : Fin (k' + 2) | (x : ℕ) ≤ r - 1})).preimage
                  (measurable_arrayDepth _ 0 1)
              rw [hfun, integral_indicator (hmeas_ge 0 1), setIntegral_const, smul_eq_mul, mul_one,
                hcompl, measureReal_compl hml, probReal_univ]
              rfl
            have hint_uw (w : ℕ) (hw : w ∈ S.erase u) :
                ∫ Q, ψ (overlapPrincipal n Q) * f (Q (u, w)) ∂μ0 =
                  if r ≤ (d u w : ℕ) then μ0.real E_S else 0 := by
              have hwS := (Finset.mem_erase.mp hw).2
              by_cases hur : r ≤ (d u w : ℕ)
              · simp only [hur, ↓reduceIte]
                have hfun : (fun Q ↦ ψ (overlapPrincipal n Q) * f (Q (u, w))) =
                    E_S.indicator (fun _ ↦ (1 : ℝ)) := by
                  ext Q; rw [hψ_eq Q, hf_eq Q u w]
                  by_cases hQ : Q ∈ E_S
                  · have huw := hQ u hu w hwS
                    have hge : r ≤ (arrayDepth (k' + 1) Q u w : ℕ) := by rw [huw]; exact hur
                    simp [hQ, hge]
                  · simp [hQ]
                rw [hfun, integral_indicator hmeas_ES, setIntegral_const, smul_eq_mul, mul_one]
              · simp only [hur, ↓reduceIte]
                have hfun : (fun Q ↦ ψ (overlapPrincipal n Q) * f (Q (u, w))) = 0 := by
                  ext Q; rw [hψ_eq Q, hf_eq Q u w]
                  by_cases hQ : Q ∈ E_S
                  · have huw := hQ u hu w hwS
                    have hlt : ¬ r ≤ (arrayDepth (k' + 1) Q u w : ℕ) := by rw [huw]; exact hur
                    simp [hQ, hlt]
                  · simp [hQ]
                simp [hfun]
            rw [hint_lhs, hint_psi, hint_01] at h0
            rw [Finset.sum_congr rfl hint_uw] at h0
            have hsum_card : (∑ w ∈ S.erase u, if r ≤ (d u w : ℕ) then μ0.real E_S else 0) =
                ((S.filter fun w ↦ w ≠ u ∧ r ≤ (d u w : ℕ)).card : ℝ) * μ0.real E_S := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              rw [show (S.erase u).filter (fun w ↦ r ≤ (d u w : ℕ)) =
                  S.filter fun w ↦ w ≠ u ∧ r ≤ (d u w : ℕ) by
                ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto]
            rw [hsum_card] at h0
            linarith
          let r_max : Fin (k' + 2) := S.sup' hS (fun u ↦ d u n)
          obtain ⟨u₀, hu₀_mem, hdu₀⟩ := Finset.exists_mem_eq_sup' hS (fun u ↦ d u n)
          have hmax : ∀ u ∈ S, d u n ≤ r_max := fun u hu ↦ Finset.le_sup' (fun u ↦ d u n) hu
          have hcoeff := crpInsertCoeff_eq_of_isUltrametricOn m hv₀ hS hd' hu₀_mem hdu₀.symm hmax
          by_cases hr0 : (r_max : ℕ) = 0
          · have hr0' : ((S.sup' hS fun u ↦ d u n : Fin (k' + 2)) : ℕ) = 0 := hr0
            simp only [hr0', ↓reduceIte] at hcoeff
            rw [hcoeff]
            have h_all_zero : ∀ u ∈ S, d u n = 0 := fun u hu ↦ by
              apply Fin.ext
              have hle := hmax u hu
              change (d u n : ℕ) ≤ (r_max : ℕ) at hle
              change (d u n : ℕ) = 0
              omega
            let blocks := level0Blocks S d
            let rep (T : Finset ℕ) : ℕ := if hT : T.Nonempty then T.min' hT else 0
            have hrep_mem {T : Finset ℕ} (hT : T ∈ blocks) : rep T ∈ T := by
              have hne := mem_level0Blocks_nonempty hd hT
              simp only [rep, hne, ↓reduceDIte]
              exact Finset.min'_mem T hne
            have hrep_S {T : Finset ℕ} (hT : T ∈ blocks) : rep T ∈ S :=
              mem_level0Blocks_subset hT (hrep_mem hT)
            let E_T (T : Finset ℕ) : Set OverlapArray :=
              E_S ∩ {Q | 1 ≤ (arrayDepth (k' + 1) Q (rep T) n : ℕ)}
            have hE_T_meas (T : Finset ℕ) : MeasurableSet (E_T T) :=
              hmeas_ES.inter
                ((MeasurableSet.of_discrete (s := {x : Fin (k' + 2) | 1 ≤ (x : ℕ)})).preimage
                  (measurable_arrayDepth _ (rep T) n))
            have hdisj : (blocks : Set (Finset ℕ)).Pairwise
                (fun T₁ T₂ ↦ μ0 (E_T T₁ ∩ E_T T₂) = 0) := by
              intro T₁ hT₁ T₂ hT₂ hne
              refine measure_mono_null ?_ (mem_ae_iff.mp hae_ultra)
              intro Q hQ hQu
              have hQ1 := hQ.1
              have hQ2 := hQ.2
              have hd12 : d (rep T₁) (rep T₂) = 0 :=
                d_eq_zero_of_ne_block hd hT₁ hT₂ hne (hrep_mem hT₁) (hrep_mem hT₂)
              have hQ12 : arrayDepth (k' + 1) Q (rep T₁) (rep T₂) = 0 := by
                rw [hQ1.1 (rep T₁) (hrep_S hT₁) (rep T₂) (hrep_S hT₂), hd12]
              have hmin := hQu.2.2 (rep T₁) n (rep T₂)
              rw [hQu.1 n (rep T₂), hQ12] at hmin
              change (min (arrayDepth (k' + 1) Q (rep T₁) n)
                  (arrayDepth (k' + 1) Q (rep T₂) n) : ℕ) ≤ 0 at hmin
              have h1 : 1 ≤ (arrayDepth (k' + 1) Q (rep T₁) n : ℕ) := hQ1.2
              have h2 : 1 ≤ (arrayDepth (k' + 1) Q (rep T₂) n : ℕ) := hQ2.2
              omega
            have hsub_union : (⋃ T ∈ blocks, E_T T) ⊆ E_S :=
              Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
            have hdiff_eq : (E_S ∩ {Q | ∀ u ∈ S, arrayDepth (k' + 1) Q u n = d u n}) =ᵐ[μ0]
                E_S \ ⋃ T ∈ blocks, E_T T := by
              filter_upwards [hae_ultra] with Q hQ
              simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
                exists_prop, not_exists, E_T]
              refine ⟨?_, ?_⟩
              · rintro ⟨hES, hcol⟩
                refine ⟨hES, fun T hpair ↦ ?_⟩
                have hzero := hcol (rep T) (hrep_S hpair.1)
                rw [hzero, h_all_zero (rep T) (hrep_S hpair.1)] at hpair
                exact absurd hpair.2.2 (by simp)
              · rintro ⟨hES, hnot⟩
                refine ⟨hES, fun u hu ↦ ?_⟩
                rw [h_all_zero u hu]
                let T := level0Class S d u
                have hT_mem : T ∈ blocks := Finset.mem_image_of_mem _ hu
                have huv : 1 ≤ (d u (rep T) : ℕ) :=
                  (Finset.mem_filter.mp (hrep_mem hT_mem)).2
                have hrep_zero : (arrayDepth (k' + 1) Q (rep T) n : ℕ) = 0 := by
                  by_contra hnz
                  exact hnot T ⟨hT_mem, hES, by omega⟩
                have hQu_rep : 1 ≤ (arrayDepth (k' + 1) Q u (rep T) : ℕ) := by
                  rw [hES u hu (rep T) (hrep_S hT_mem)]; exact huv
                have hmin2 := hQ.2.2 (rep T) u n
                rw [hQ.1 (rep T) u] at hmin2
                change (min (arrayDepth (k' + 1) Q u (rep T) : ℕ)
                  (arrayDepth (k' + 1) Q u n : ℕ)) ≤
                  (arrayDepth (k' + 1) Q (rep T) n : ℕ) at hmin2
                apply Fin.ext
                change (arrayDepth (k' + 1) Q u n : ℕ) = 0
                omega
            have hmeas_union : MeasurableSet (⋃ T ∈ blocks, E_T T) :=
              blocks.measurableSet_biUnion fun T _ ↦ hE_T_meas T
            rw [show μ0.real (E_S ∩ {Q | ∀ u ∈ S, arrayDepth (k' + 1) Q u n = d u n}) =
                μ0.real (E_S \ ⋃ T ∈ blocks, E_T T) by
              simp only [Measure.real_def, measure_congr hdiff_eq],
              measureReal_sdiff (μ := μ0) hsub_union hmeas_union (measure_ne_top μ0 E_S),
              measureReal_biUnion_ae_disjoint blocks (fun T _ ↦ hE_T_meas T) hdisj]
            have hsum_T : ∑ T ∈ blocks, μ0.real (E_T T) =
                ((1 / (n : ℝ)) * ((blocks.card : ℝ) * (1 - m 0) +
                  ((n : ℝ) - (blocks.card : ℝ)))) * μ0.real E_S := by
              have hterm (T : Finset ℕ) (hT : T ∈ blocks) :
                  μ0.real (E_T T) =
                    (1 / (n : ℝ)) * ((1 - m 0) + ((T.card : ℝ) - 1)) * μ0.real E_S := by
                have hgg1 := hgg_tail (rep T) (hrep_S hT) 1 le_rfl (by omega)
                have hfilter_eq : (S.filter fun w ↦ w ≠ rep T ∧ 1 ≤ (d (rep T) w : ℕ)) =
                    T.erase (rep T) := by
                  have heqT : level0Class S d (rep T) = T := by
                    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hT
                    have hrepT := Finset.mem_filter.mp (hrep_mem hT)
                    exact ((level0Class_eq_iff hd ha (hrep_S hT)).mpr hrepT.2).symm
                  ext w
                  simp only [Finset.mem_filter, Finset.mem_erase]
                  have hmemT : w ∈ T ↔ w ∈ S ∧ 1 ≤ (d (rep T) w : ℕ) := by
                    nth_rw 1 [← heqT]
                    simp only [level0Class_def, Finset.mem_filter]
                  rw [hmemT]; tauto
                rw [hfilter_eq, Finset.card_erase_of_mem (hrep_mem hT),
                  Nat.cast_sub (mem_level0Blocks_nonempty hd hT).card_pos, Nat.cast_one] at hgg1
                simpa using hgg1
              rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
              congr 1
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              have hsum_card : ∑ T ∈ blocks, ((T.card : ℝ) - 1) = (n : ℝ) - (blocks.card : ℝ) := by
                rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_card_level0Blocks hd,
                  Finset.card_range, Finset.sum_const, nsmul_eq_mul, mul_one]
              rw [hsum_card]
            rw [hsum_T]
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn_ne]
            ring
          · have hr0' : ((S.sup' hS fun u ↦ d u n : Fin (k' + 2)) : ℕ) ≠ 0 := hr0
            simp only [hr0', ↓reduceIte] at hcoeff
            let C := S.filter fun w ↦ (r_max : ℕ) ≤ (d u₀ w : ℕ)
            have hC_card_eq : (S.filter fun w ↦ w ≠ u₀ ∧ (r_max : ℕ) ≤ (d u₀ w : ℕ)).card =
                C.card - 1 := by
              have hflt : (S.filter fun w ↦ w ≠ u₀ ∧ (r_max : ℕ) ≤ (d u₀ w : ℕ)) = C.erase u₀ := by
                ext w; simp only [C, Finset.mem_filter, Finset.mem_erase]; tauto
              have hu₀_C : u₀ ∈ C := Finset.mem_filter.mpr
                ⟨hu₀_mem, by rw [hd.2.1 u₀ hu₀_mem]; exact Fin.is_le _⟩
              rw [hflt, Finset.card_erase_of_mem hu₀_C]
            have hC_pos : 1 ≤ C.card :=
              Finset.card_pos.mpr ⟨u₀, Finset.mem_filter.mpr
                ⟨hu₀_mem, by rw [hd.2.1 u₀ hu₀_mem]; exact Fin.is_le _⟩⟩
            have hgg_u₀ := hgg_tail u₀ hu₀_mem (r_max : ℕ) (by omega) (by have := r_max.isLt; omega)
            rw [hC_card_eq, Nat.cast_sub hC_pos, Nat.cast_one] at hgg_u₀
            by_cases htop : (r_max : ℕ) = k' + 1
            · have htop' : ((S.sup' hS fun u ↦ d u n : Fin (k' + 2)) : ℕ) = k' + 1 := htop
              simp only [htop', ↓reduceIte] at hcoeff
              rw [hcoeff]
              have heq_top : (E_S ∩ {Q | ∀ u ∈ S, arrayDepth (k' + 1) Q u n = d u n}) =ᵐ[μ0]
                  (E_S ∩ {Q | (r_max : ℕ) ≤ (arrayDepth (k' + 1) Q u₀ n : ℕ)}) := by
                filter_upwards [hae_ultra] with Q hQ
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
                refine ⟨?_, ?_⟩
                · rintro ⟨hES, hcol⟩
                  refine ⟨hES, ?_⟩
                  change ((S.sup' hS fun u ↦ d u n : Fin (k' + 2)) : ℕ) ≤ _
                  rw [hdu₀, hcol u₀ hu₀_mem]
                · rintro ⟨hES, hge⟩
                  refine ⟨hES, fun w hw ↦ ?_⟩
                  have hu₀n : arrayDepth (k' + 1) Q u₀ n = Fin.last (k' + 1) := by
                    apply Fin.ext
                    have := (arrayDepth (k' + 1) Q u₀ n).isLt
                    simp only [Fin.val_last]; omega
                  by_cases hwC : w ∈ C
                  · have hu₀w : arrayDepth (k' + 1) Q u₀ w = Fin.last (k' + 1) := by
                      rw [hES u₀ hu₀_mem w hw]
                      apply Fin.ext
                      have hwle := (Finset.mem_filter.mp hwC).2
                      have := (d u₀ w).isLt
                      simp only [Fin.val_last]; omega
                    have hmin' : min (arrayDepth (k' + 1) Q u₀ n) (arrayDepth (k' + 1) Q u₀ w) ≤
                        arrayDepth (k' + 1) Q w n := by
                      have := hQ.2.2 w u₀ n
                      rw [hQ.1 w u₀, min_comm] at this
                      exact this
                    rw [hu₀n, hu₀w, min_self] at hmin'
                    have hQwn : arrayDepth (k' + 1) Q w n = Fin.last (k' + 1) :=
                      le_antisymm (Fin.le_last _) hmin'
                    have hdwn : d w n = Fin.last (k' + 1) := by
                      have h1 : min (d w u₀) (d u₀ n) ≤ d w n :=
                        hd'.2.2 w (Finset.mem_insert_of_mem hw) u₀
                          (Finset.mem_insert_of_mem hu₀_mem) n (Finset.mem_insert_self _ _)
                      have hdwu : d w u₀ = Fin.last (k' + 1) := by
                        rw [hd.1 w hw u₀ hu₀_mem]
                        apply Fin.ext
                        have hwle := (Finset.mem_filter.mp hwC).2
                        have := (d u₀ w).isLt
                        simp only [Fin.val_last]; omega
                      rw [hdwu, ← hdu₀,
                        show (S.sup' hS fun u ↦ d u n) = Fin.last (k' + 1) from Fin.ext htop,
                        min_self] at h1
                      exact le_antisymm (Fin.le_last _) h1
                    rw [hQwn, hdwn]
                  · have hlt : d u₀ w < Fin.last (k' + 1) := by
                      apply Fin.lt_def.mpr
                      have hnot : ¬ (r_max : ℕ) ≤ (d u₀ w : ℕ) := fun h ↦
                        hwC (Finset.mem_filter.mpr ⟨hw, h⟩)
                      simp only [Fin.val_last]; omega
                    have hQlt : arrayDepth (k' + 1) Q u₀ w < arrayDepth (k' + 1) Q u₀ n := by
                      rw [hES u₀ hu₀_mem w hw, hu₀n]; exact hlt
                    have hQ_ultra_ins : IsUltrametricOn (insert n S) (arrayDepth (k' + 1) Q) :=
                      ⟨fun a _ b _ ↦ hQ.1 a b, fun a _ ↦ hQ.2.1 a, fun a _ b _ c _ ↦ hQ.2.2 a b c⟩
                    have hdlt : d u₀ w < d u₀ n := by
                      rw [← hdu₀]; exact hlt.trans_eq (Fin.ext htop).symm
                    rw [ultrametric_eq_of_lt hQ_ultra_ins (Finset.mem_insert_of_mem hu₀_mem)
                        (Finset.mem_insert_of_mem hw) (Finset.mem_insert_self _ _) hQlt,
                      ultrametric_eq_of_lt hd' (Finset.mem_insert_of_mem hu₀_mem)
                        (Finset.mem_insert_of_mem hw) (Finset.mem_insert_self _ _) hdlt,
                      hES u₀ hu₀_mem w hw]
              rw [show μ0.real (E_S ∩ {Q | ∀ u ∈ S, arrayDepth (k' + 1) Q u n = d u n}) =
                  μ0.real (E_S ∩ {Q | (r_max : ℕ) ≤ (arrayDepth (k' + 1) Q u₀ n : ℕ)}) by
                simp only [Measure.real_def, measure_congr heq_top], hgg_u₀]
              have hC_top : ({x ∈ S | k' + 1 ≤ (d u₀ x : ℕ)} : Finset ℕ) = C := by
                ext x; simp only [C, Finset.mem_filter, htop]
              have hm_idx : (⟨k' + 1 - 1, by omega⟩ : Fin (k' + 1)) =
                  ⟨(r_max : ℕ) - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [mExt_last m, hC_top, hm_idx]
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hn_ne]
              ring
            · have htop' : ((S.sup' hS fun u ↦ d u n : Fin (k' + 2)) : ℕ) ≠ k' + 1 := htop
              simp only [htop', ↓reduceIte] at hcoeff
              rw [hcoeff]
              let subBlocks := C.image fun u ↦ C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ)
              let rep (B : Finset ℕ) : ℕ := if hB : B.Nonempty then B.min' hB else 0
              have hB_nonempty {B : Finset ℕ} (hB : B ∈ subBlocks) : B.Nonempty := by
                obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
                refine ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
                rw [hd.2.1 u (Finset.mem_filter.mp hu).1]
                have := r_max.isLt; simp only [Fin.val_last]; omega
              have hrep_mem {B : Finset ℕ} (hB : B ∈ subBlocks) : rep B ∈ B := by
                have hne := hB_nonempty hB
                simp only [rep, hne, ↓reduceDIte]
                exact Finset.min'_mem B hne
              have hrep_C {B : Finset ℕ} (hB : B ∈ subBlocks) : rep B ∈ C := by
                obtain ⟨u, _, hBeq⟩ := Finset.mem_image.mp hB
                have hr : rep B ∈ C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ) := by
                  rw [hBeq]; exact hrep_mem hB
                exact (Finset.mem_filter.mp hr).1
              have hrep_S {B : Finset ℕ} (hB : B ∈ subBlocks) : rep B ∈ S :=
                (Finset.mem_filter.mp (hrep_C hB)).1
              have hB_class_eq {u v : ℕ} (hu : u ∈ C) (hv : v ∈ C) :
                  (C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ)) =
                    (C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d v w : ℕ)) ↔
                      (r_max : ℕ) + 1 ≤ (d u v : ℕ) := by
                have huS := (Finset.mem_filter.mp hu).1
                have hvS := (Finset.mem_filter.mp hv).1
                constructor
                · intro heq
                  have hmem : v ∈ C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ) := by
                    rw [heq]; refine Finset.mem_filter.mpr ⟨hv, ?_⟩
                    rw [hd.2.1 v hvS]; have := r_max.isLt; simp only [Fin.val_last]; omega
                  exact (Finset.mem_filter.mp hmem).2
                · intro huv
                  ext w; simp only [Finset.mem_filter]
                  refine and_congr_right fun hw ↦ ?_
                  have hwS := (Finset.mem_filter.mp hw).1
                  constructor <;> intro h
                  · have hmin := hd.2.2 v hvS u huS w hwS
                    rw [hd.1 v hvS u huS] at hmin
                    change min (d u v : ℕ) (d u w : ℕ) ≤ (d v w : ℕ) at hmin; omega
                  · have hmin := hd.2.2 u huS v hvS w hwS
                    change min (d u v : ℕ) (d v w : ℕ) ≤ (d u w : ℕ) at hmin; omega
              have hsum_card_B : ∑ B ∈ subBlocks, B.card = C.card := by
                have hpw : (subBlocks : Set (Finset ℕ)).PairwiseDisjoint id := by
                  intro B₁ hB₁ B₂ hB₂ hne
                  rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
                  intro w hw₁ hw₂
                  obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hB₁
                  obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hB₂
                  have hwC := (Finset.mem_filter.mp hw₁).1
                  exact hne (((hB_class_eq hu₁ hwC).mpr (Finset.mem_filter.mp hw₁).2).trans
                    ((hB_class_eq hu₂ hwC).mpr (Finset.mem_filter.mp hw₂).2).symm)
                have hbiU : subBlocks.biUnion id = C := by
                  ext w; simp only [Finset.mem_biUnion, id_eq, subBlocks, Finset.mem_image]
                  constructor
                  · rintro ⟨B, ⟨u, hu, rfl⟩, hw⟩; exact (Finset.mem_filter.mp hw).1
                  · intro hw
                    refine ⟨_, ⟨w, hw, rfl⟩, Finset.mem_filter.mpr ⟨hw, ?_⟩⟩
                    rw [hd.2.1 w (Finset.mem_filter.mp hw).1]
                    have := r_max.isLt; simp only [Fin.val_last]; omega
                change ∑ B ∈ subBlocks, (id B).card = C.card
                rw [← Finset.card_biUnion hpw, hbiU]
              let E_u₀ := E_S ∩ {Q | (r_max : ℕ) ≤ (arrayDepth (k' + 1) Q u₀ n : ℕ)}
              let E_B (B : Finset ℕ) :=
                E_S ∩ {Q | (r_max : ℕ) + 1 ≤ (arrayDepth (k' + 1) Q (rep B) n : ℕ)}
              have hE_B_meas (B : Finset ℕ) : MeasurableSet (E_B B) :=
                hmeas_ES.inter
                  ((MeasurableSet.of_discrete
                    (s := {x : Fin (k' + 2) | (r_max : ℕ) + 1 ≤ (x : ℕ)})).preimage
                    (measurable_arrayDepth _ (rep B) n))
              have hdisj : (subBlocks : Set (Finset ℕ)).Pairwise
                  (fun B₁ B₂ ↦ μ0 (E_B B₁ ∩ E_B B₂) = 0) := by
                intro B₁ hB₁ B₂ hB₂ hne
                refine measure_mono_null ?_ (mem_ae_iff.mp hae_ultra)
                intro Q hQ hQu
                obtain ⟨u₁, hu₁, hB₁eq⟩ := Finset.mem_image.mp hB₁
                obtain ⟨u₂, hu₂, hB₂eq⟩ := Finset.mem_image.mp hB₂
                have hr₁ : rep B₁ ∈ C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d u₁ w : ℕ) := by
                  rw [hB₁eq]; exact hrep_mem hB₁
                have hr₂ : rep B₂ ∈ C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d u₂ w : ℕ) := by
                  rw [hB₂eq]; exact hrep_mem hB₂
                have hd₁ : (r_max : ℕ) + 1 ≤ (d u₁ (rep B₁) : ℕ) :=
                  (Finset.mem_filter.mp hr₁).2
                have hd₂ : (r_max : ℕ) + 1 ≤ (d u₂ (rep B₂) : ℕ) :=
                  (Finset.mem_filter.mp hr₂).2
                have hnot12 : ¬ (r_max : ℕ) + 1 ≤ (d (rep B₁) (rep B₂) : ℕ) := by
                  intro hge
                  have heq₁ := hB₁eq.symm.trans ((hB_class_eq hu₁ (hrep_C hB₁)).mpr hd₁)
                  have heq₂ := hB₂eq.symm.trans ((hB_class_eq hu₂ (hrep_C hB₂)).mpr hd₂)
                  exact hne (heq₁.trans (((hB_class_eq (hrep_C hB₁) (hrep_C hB₂)).mpr hge).trans
                    heq₂.symm))
                have hQ12 : (arrayDepth (k' + 1) Q (rep B₁) (rep B₂) : ℕ) ≤ (r_max : ℕ) := by
                  rw [hQ.1.1 (rep B₁) (hrep_S hB₁) (rep B₂) (hrep_S hB₂)]; omega
                have hmin := hQu.2.2 (rep B₁) n (rep B₂)
                rw [hQu.1 n (rep B₂)] at hmin
                change min (arrayDepth (k' + 1) Q (rep B₁) n : ℕ)
                    (arrayDepth (k' + 1) Q (rep B₂) n : ℕ) ≤
                  (arrayDepth (k' + 1) Q (rep B₁) (rep B₂) : ℕ) at hmin
                have h1 : (r_max : ℕ) + 1 ≤ (arrayDepth (k' + 1) Q (rep B₁) n : ℕ) := hQ.1.2
                have h2 : (r_max : ℕ) + 1 ≤ (arrayDepth (k' + 1) Q (rep B₂) n : ℕ) := hQ.2.2
                omega
              let E_B' (B : Finset ℕ) := E_u₀ ∩ E_B B
              have hE_B'_meas (B : Finset ℕ) : MeasurableSet (E_B' B) :=
                (hmeas_ES.inter
                  ((MeasurableSet.of_discrete
                    (s := {x : Fin (k' + 2) | (r_max : ℕ) ≤ (x : ℕ)})).preimage
                    (measurable_arrayDepth _ u₀ n))).inter (hE_B_meas B)
              have hdisj' : (subBlocks : Set (Finset ℕ)).Pairwise
                  (fun B₁ B₂ ↦ μ0 (E_B' B₁ ∩ E_B' B₂) = 0) :=
                fun B₁ hB₁ B₂ hB₂ hne ↦ measure_mono_null
                  (Set.inter_subset_inter Set.inter_subset_right Set.inter_subset_right)
                  (hdisj hB₁ hB₂ hne)
              have hEB'_ae (B : Finset ℕ) (hB : B ∈ subBlocks) : E_B' B =ᵐ[μ0] E_B B := by
                filter_upwards [hae_ultra] with Q hQ
                simp only [E_B', Set.mem_inter_iff]
                refine ⟨fun h ↦ h.2, fun hQB ↦ ?_⟩
                refine ⟨⟨hQB.1, ?_⟩, hQB⟩
                have hdu_rep : (r_max : ℕ) ≤ (d u₀ (rep B) : ℕ) :=
                  (Finset.mem_filter.mp (hrep_C hB)).2
                have hQu_rep : (r_max : ℕ) ≤ (arrayDepth (k' + 1) Q u₀ (rep B) : ℕ) := by
                  rw [hQB.1 u₀ hu₀_mem (rep B) (hrep_S hB)]; exact hdu_rep
                have hQrep_n : (r_max : ℕ) + 1 ≤ (arrayDepth (k' + 1) Q (rep B) n : ℕ) :=
                  hQB.2
                have hmin := hQ.2.2 u₀ (rep B) n
                change min (arrayDepth (k' + 1) Q u₀ (rep B) : ℕ)
                  (arrayDepth (k' + 1) Q (rep B) n : ℕ) ≤
                  (arrayDepth (k' + 1) Q u₀ n : ℕ) at hmin
                exact le_trans (le_min hQu_rep (le_trans (Nat.le_succ _) hQrep_n)) hmin
              have hsub_u₀ : (⋃ B ∈ subBlocks, E_B' B) ⊆ E_u₀ :=
                Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
              have hdiff_eq : (E_S ∩ {Q | ∀ u ∈ S, arrayDepth (k' + 1) Q u n = d u n}) =ᵐ[μ0]
                  E_u₀ \ ⋃ B ∈ subBlocks, E_B' B := by
                filter_upwards [hae_ultra] with Q hQ
                simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion,
                  exists_prop, not_exists, E_u₀, E_B', E_B]
                refine ⟨?_, ?_⟩
                · rintro ⟨hES, hcol⟩
                  refine ⟨⟨hES, ?_⟩, fun B ⟨hB, hQB⟩ ↦ ?_⟩
                  · rw [hcol u₀ hu₀_mem]; exact le_of_eq (congrArg Fin.val hdu₀)
                  · have hle := hmax (rep B) (hrep_S hB)
                    have hQB' : (r_max : ℕ) + 1 ≤ (arrayDepth (k' + 1) Q (rep B) n : ℕ) := hQB.2.2
                    rw [hcol (rep B) (hrep_S hB)] at hQB'
                    change (r_max : ℕ) + 1 ≤ (d (rep B) n : ℕ) at hQB'
                    change (d (rep B) n : ℕ) ≤ (r_max : ℕ) at hle
                    omega
                · rintro ⟨⟨hES, hQu₀n⟩, hnot⟩
                  refine ⟨hES, fun w hw ↦ ?_⟩
                  by_cases hwC : w ∈ C
                  · have hrep_le (B : Finset ℕ) (hB : B ∈ subBlocks) :
                        (arrayDepth (k' + 1) Q (rep B) n : ℕ) ≤ (r_max : ℕ) := by
                      by_contra hgt
                      exact hnot B ⟨hB, ⟨hES, hQu₀n⟩, ⟨hES, by omega⟩⟩
                    let B := C.filter fun v ↦ (r_max : ℕ) + 1 ≤ (d w v : ℕ)
                    have hB_mem : B ∈ subBlocks := Finset.mem_image_of_mem _ hwC
                    have hw_rep : (r_max : ℕ) + 1 ≤ (arrayDepth (k' + 1) Q (rep B) w : ℕ) := by
                      rw [hES (rep B) (hrep_S hB_mem) w hw, hd.1 (rep B) (hrep_S hB_mem) w hw]
                      exact (Finset.mem_filter.mp (hrep_mem hB_mem)).2
                    have hQw_n_ge : (r_max : ℕ) ≤ (arrayDepth (k' + 1) Q w n : ℕ) := by
                      have hmin := hQ.2.2 w u₀ n
                      have hQwu : arrayDepth (k' + 1) Q w u₀ = d u₀ w := by
                        rw [hQ.1 w u₀, hES u₀ hu₀_mem w hw]
                      have hduw := (Finset.mem_filter.mp hwC).2
                      rw [hQwu] at hmin
                      change min (d u₀ w : ℕ) (arrayDepth (k' + 1) Q u₀ n : ℕ) ≤
                        (arrayDepth (k' + 1) Q w n : ℕ) at hmin
                      omega
                    have hQw_n_le : (arrayDepth (k' + 1) Q w n : ℕ) ≤ (r_max : ℕ) := by
                      have hmin := hQ.2.2 (rep B) w n
                      have hle := hrep_le B hB_mem
                      change min (arrayDepth (k' + 1) Q (rep B) w : ℕ)
                        (arrayDepth (k' + 1) Q w n : ℕ) ≤
                        (arrayDepth (k' + 1) Q (rep B) n : ℕ) at hmin
                      omega
                    have hdwn_eq : d w n = r_max := by
                      apply Fin.ext
                      have hle := hmax w hw
                      have hmin := hd'.2.2 w (Finset.mem_insert_of_mem hw) u₀
                        (Finset.mem_insert_of_mem hu₀_mem) n (Finset.mem_insert_self _ _)
                      have hwu : d w u₀ = d u₀ w := hd.1 w hw u₀ hu₀_mem
                      have hduw := (Finset.mem_filter.mp hwC).2
                      rw [hwu, ← hdu₀] at hmin
                      change min (d u₀ w : ℕ) (r_max : ℕ) ≤ (d w n : ℕ) at hmin
                      change (d w n : ℕ) ≤ (r_max : ℕ) at hle
                      omega
                    rw [hdwn_eq]; exact Fin.ext (by omega)
                  · have hlt : d u₀ w < r_max := by
                      apply Fin.lt_def.mpr
                      have hnotC : ¬ (r_max : ℕ) ≤ (d u₀ w : ℕ) := fun h ↦
                        hwC (Finset.mem_filter.mpr ⟨hw, h⟩)
                      omega
                    have hQlt : arrayDepth (k' + 1) Q u₀ w < arrayDepth (k' + 1) Q u₀ n := by
                      rw [hES u₀ hu₀_mem w hw]
                      exact lt_of_lt_of_le hlt (Fin.mk_le_mk.mpr hQu₀n)
                    have hQ_ultra_ins : IsUltrametricOn (insert n S) (arrayDepth (k' + 1) Q) :=
                      ⟨fun a _ b _ ↦ hQ.1 a b, fun a _ ↦ hQ.2.1 a, fun a _ b _ c _ ↦ hQ.2.2 a b c⟩
                    have hdlt : d u₀ w < d u₀ n := by rw [← hdu₀]; exact hlt
                    rw [ultrametric_eq_of_lt hQ_ultra_ins (Finset.mem_insert_of_mem hu₀_mem)
                        (Finset.mem_insert_of_mem hw) (Finset.mem_insert_self _ _) hQlt,
                      ultrametric_eq_of_lt hd' (Finset.mem_insert_of_mem hu₀_mem)
                        (Finset.mem_insert_of_mem hw) (Finset.mem_insert_self _ _) hdlt,
                      hES u₀ hu₀_mem w hw]
              have hmeas_union : MeasurableSet (⋃ B ∈ subBlocks, E_B' B) :=
                subBlocks.measurableSet_biUnion fun B _ ↦ hE_B'_meas B
              rw [show μ0.real (E_S ∩ {Q | ∀ u ∈ S, arrayDepth (k' + 1) Q u n = d u n}) =
                  μ0.real (E_u₀ \ ⋃ B ∈ subBlocks, E_B' B) by
                simp only [Measure.real_def, measure_congr hdiff_eq],
                measureReal_sdiff (μ := μ0) hsub_u₀ hmeas_union (measure_ne_top μ0 E_u₀),
                measureReal_biUnion_ae_disjoint subBlocks (fun B _ ↦ hE_B'_meas B) hdisj']
              have hterm (B : Finset ℕ) (hB : B ∈ subBlocks) :
                  μ0.real (E_B' B) =
                    (1 / (n : ℝ)) * ((1 - mExt m r_max) + ((B.card : ℝ) - 1)) * μ0.real E_S := by
                have hrealB : μ0.real (E_B' B) = μ0.real (E_B B) := by
                  simp only [Measure.real_def, measure_congr (hEB'_ae B hB)]
                have hggB := hgg_tail (rep B) (hrep_S hB) ((r_max : ℕ) + 1) (by omega) (by omega)
                have hfiltB : (S.filter fun w ↦ w ≠ rep B ∧ (r_max : ℕ) + 1 ≤ (d (rep B) w : ℕ)) =
                    B.erase (rep B) := by
                  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hB
                  let B₀ : Finset ℕ := C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d u w : ℕ)
                  have heqB : (C.filter fun w ↦ (r_max : ℕ) + 1 ≤ (d (rep B₀) w : ℕ)) = B₀ :=
                    ((hB_class_eq hu (hrep_C hB)).mpr
                      (Finset.mem_filter.mp (hrep_mem hB)).2).symm
                  ext w; simp only [Finset.mem_filter, Finset.mem_erase]
                  constructor
                  · rintro ⟨hwS, hne, hge⟩
                    have hwC : w ∈ C := by
                      refine Finset.mem_filter.mpr ⟨hwS, ?_⟩
                      have hmin := hd.2.2 u₀ hu₀_mem (rep B₀) (hrep_S hB) w hwS
                      have hdu_rep := (Finset.mem_filter.mp (hrep_C hB)).2
                      dsimp only [B₀] at hmin
                      change min (d u₀ (rep _) : ℕ) (d (rep _) w : ℕ) ≤ (d u₀ w : ℕ) at hmin
                      omega
                    have hwB' : w ∈ C.filter fun v ↦ (r_max : ℕ) + 1 ≤ (d (rep B₀) v : ℕ) :=
                      Finset.mem_filter.mpr ⟨hwC, hge⟩
                    rw [heqB] at hwB'
                    exact ⟨hne, Finset.mem_filter.mp hwB'⟩
                  · rintro ⟨hne, hwC, hge⟩
                    have hwB' : w ∈ C.filter fun v ↦ (r_max : ℕ) + 1 ≤ (d (rep B₀) v : ℕ) := by
                      rw [heqB]; exact Finset.mem_filter.mpr ⟨hwC, hge⟩
                    exact ⟨(Finset.mem_filter.mp hwC).1, hne, (Finset.mem_filter.mp hwB').2⟩
                have hr_lt : (r_max : ℕ) < k' + 1 := by have := r_max.isLt; omega
                rw [hfiltB, Finset.card_erase_of_mem (hrep_mem hB),
                  Nat.cast_sub (hB_nonempty hB).card_pos, Nat.cast_one] at hggB
                rw [hrealB, hggB, mExt_lt m hr_lt]
                have hfin : (⟨(r_max : ℕ) + 1 - 1, by omega⟩ : Fin (k' + 1)) =
                    ⟨(r_max : ℕ), hr_lt⟩ := Fin.ext (Nat.add_sub_cancel _ 1)
                simp only [hfin]
              have hsum_B : ∑ B ∈ subBlocks, μ0.real (E_B' B) =
                  ((1 / (n : ℝ)) * ((subBlocks.card : ℝ) * (1 - mExt m r_max) +
                    ((C.card : ℝ) - (subBlocks.card : ℝ)))) * μ0.real E_S := by
                rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
                congr 1
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                have hsum_card : ∑ B ∈ subBlocks, ((B.card : ℝ) - 1) =
                    (C.card : ℝ) - (subBlocks.card : ℝ) := by
                  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hsum_card_B, Finset.sum_const,
                    nsmul_eq_mul, mul_one]
                rw [hsum_card]
              rw [hgg_u₀, hsum_B]
              have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              field_simp [hn_ne]
              ring
    · rw [crpProb_of_not_ultrametric m hd']
      have hae0 : ∀ᵐ Q ∂μ0,
          ¬ ∀ u ∈ insert n S, ∀ v ∈ insert n S, arrayDepth k Q u v = d u v := by
        filter_upwards [hae_ultra] with Q hQ hEq
        refine hd' ⟨fun u hu v hv ↦ ?_, fun u hu ↦ ?_, fun u hu w hw v hv ↦ ?_⟩
        · rw [← hEq u hu v hv, ← hEq v hv u hu, hQ.1 u v]
        · rw [← hEq u hu u hu, hQ.2.1 u]
        · rw [← hEq u hu w hw, ← hEq w hw v hv, ← hEq u hu v hv]; exact hQ.2.2 u w v
      have hnull : μ0 {Q | ∀ u ∈ insert n S, ∀ v ∈ insert n S, arrayDepth k Q u v = d u v} = 0 := by
        simpa only [not_not] using ae_iff.mp hae0
      change μ0.real {Q | ∀ u ∈ insert n S, ∀ v ∈ insert n S, arrayDepth k Q u v = d u v} = 0
      rw [Measure.real_def, hnull, ENNReal.toReal_zero]

private lemma level0Blocks_map_emb {U V : Type*} [DecidableEq U] [DecidableEq V]
    (e : U ↪ V) {k : ℕ} (S : Finset U) (d : V → V → Fin (k + 2)) :
    level0Blocks (S.map e) d =
      (level0Blocks S (fun u v ↦ d (e u) (e v))).image (fun T ↦ T.map e) := by
  ext B
  simp only [level0Blocks_def, level0Class_def, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨S.filter fun w ↦ 1 ≤ (d (e u) (e w) : ℕ), ⟨u, hu, rfl⟩, ?_⟩
    ext x; simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨w, ⟨hw, h1⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, h1⟩
    · rintro ⟨⟨w, hw, rfl⟩, h1⟩; exact ⟨w, ⟨hw, h1⟩, rfl⟩
  · rintro ⟨T, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨e u, ⟨u, hu, rfl⟩, ?_⟩
    ext x; simp only [Finset.mem_map, Finset.mem_filter]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h1⟩; exact ⟨w, ⟨hw, h1⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h1⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, h1⟩

private lemma topBlockCount_map_emb {U V : Type*} [DecidableEq U] [DecidableEq V]
    (e : U ↪ V) : ∀ {k : ℕ} (T : Finset U) (d : V → V → Fin (k + 1)),
      topBlockCount k (T.map e) d = topBlockCount k T (fun u v ↦ d (e u) (e v))
  | 0, T, _ => by simp [topBlockCount_zero]
  | k + 1, T, d => by
    have hinj : Set.InjOn (fun A : Finset U ↦ A.map e)
        (level0Blocks T (fun u v ↦ d (e u) (e v))) :=
      fun _ _ _ _ h ↦ Finset.map_injective e h
    simp only [topBlockCount_succ, level0Blocks_map_emb e T d, Finset.card_image_of_injOn hinj]

private lemma crpRaw_map_emb {U V : Type*} [DecidableEq U] [DecidableEq V]
    (e : U ↪ V) : ∀ {k : ℕ} (m : Fin k → ℝ) (S : Finset U) (d : V → V → Fin (k + 1)),
      crpRaw k m (S.map e) d = crpRaw k m S (fun u v ↦ d (e u) (e v))
  | 0, _, _, _ => by simp [crpRaw]
  | k + 1, m, S, d => by
    dsimp only [crpRaw]
    have hinj : Set.InjOn (fun T : Finset U ↦ T.map e)
        (level0Blocks S (fun u v ↦ d (e u) (e v))) :=
      fun _ _ _ _ h ↦ Finset.map_injective e h
    rw [level0Blocks_map_emb e S d, Finset.card_image_of_injOn hinj,
      Finset.prod_image (fun _ h₁ _ h₂ h ↦ hinj h₁ h₂ h)]
    congr 1
    refine Finset.prod_congr rfl fun T _ ↦ ?_
    have hdrop : (fun u v : U ↦ depthDrop d (e u) (e v)) =
        depthDrop (fun u v ↦ d (e u) (e v)) := rfl
    rw [topBlockCount_map_emb e T (depthDrop d),
      crpRaw_map_emb e (fun r ↦ m r.succ) T (depthDrop d), hdrop]

lemma crpProb_map_emb {U V : Type*} [DecidableEq U] [DecidableEq V]
    (e : U ↪ V) {k : ℕ} (m : Fin k → ℝ) (S : Finset U) (d : V → V → Fin (k + 1)) :
    crpProb k m (S.map e) d = crpProb k m S (fun u v ↦ d (e u) (e v)) := by
  have hultra : IsUltrametricOn (S.map e) d ↔
      IsUltrametricOn S (fun u v ↦ d (e u) (e v)) := by
    simp only [isUltrametricOn_iff, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun u hu v hv ↦ h1 (e u) ⟨u, hu, rfl⟩ (e v) ⟨v, hv, rfl⟩,
        fun u hu ↦ h2 (e u) ⟨u, hu, rfl⟩,
        fun u hu w hw v hv ↦ h3 (e u) ⟨u, hu, rfl⟩ (e w) ⟨w, hw, rfl⟩ (e v) ⟨v, hv, rfl⟩⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact h1 u hu v hv
      · rintro _ ⟨u, hu, rfl⟩; exact h2 u hu
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ _ ⟨v, hv, rfl⟩; exact h3 u hu w hw v hv
  rw [crpProb_def, crpProb_def]
  by_cases h : IsUltrametricOn S (fun u v ↦ d (e u) (e v))
  · have he : IsUltrametricOn (S.map e) d := hultra.mpr h
    simp only [he, h, ↓reduceIte, crpRaw_map_emb e m S d, Finset.card_map]
  · have hne : ¬ IsUltrametricOn (S.map e) d := fun he ↦ h (hultra.mp he)
    simp only [hne, h, ↓reduceIte]

/-- For every `k : ℕ`, `n ≥ 1`, and finite-array depth matrix `d : Fin n → Fin n → Fin (k + 1)`,
the finite-dimensional quantized depth law under `μ` equals `crpProb k (arrayCrpWeights k μ)
Finset.univ d`. -/
theorem measureReal_arrayDepth_fin_eq_crpProb (k : ℕ)
    {μ : ProbabilityMeasure OverlapArray} (hrep : IsReplicaOverlapLaw μ)
    (hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg : SatisfiesGhirlandaGuerra μ) {n : ℕ} (hn : 1 ≤ n)
    (d : Fin n → Fin n → Fin (k + 1)) :
    (μ : Measure OverlapArray).real
        {Q | ∀ i j : Fin n, arrayDepth k Q (i : ℕ) (j : ℕ) = d i j} =
      crpProb k (arrayCrpWeights k μ) Finset.univ d := by
  let d' : ℕ → ℕ → Fin (k + 1) := fun u v ↦
    if hu : u < n then if hv : v < n then d ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
  have hset : {Q : OverlapArray | ∀ i j : Fin n, arrayDepth k Q (i : ℕ) (j : ℕ) = d i j} =
      {Q | ∀ u ∈ Finset.range n, ∀ v ∈ Finset.range n, arrayDepth k Q u v = d' u v} := by
    ext Q; simp only [Set.mem_ofPred_eq, Finset.mem_range]
    constructor
    · intro h u hu v hv; simp [d', hu, hv, h ⟨u, hu⟩ ⟨v, hv⟩]
    · intro h i j
      have hij := h i.val i.isLt j.val j.isLt
      simpa [d', i.isLt, j.isLt] using hij
  have hrange_eq : Finset.range n = (Finset.univ : Finset (Fin n)).map Fin.valEmbedding := by
    ext u; simp [Finset.mem_range]
  have hd'_eq : (fun i j : Fin n ↦ d' (Fin.valEmbedding i) (Fin.valEmbedding j)) = d := by
    ext i j; simp [d', i.isLt, j.isLt]
  rw [hset, measureReal_arrayDepth_range_eq_crpProb k hrep hunit hgg n hn d',
    hrange_eq, crpProb_map_emb Fin.valEmbedding, hd'_eq]

end GGToCRP

end ProbabilityTheory

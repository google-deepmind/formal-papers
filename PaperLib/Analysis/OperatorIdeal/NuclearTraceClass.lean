module

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.Normed.Operator.Nuclear
public import TauCeti.Analysis.OperatorIdeal.Family.DixmierTrace.Basic
public import TauCeti.Topology.Order.DecreasingRearrangement

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Nuclear.Comparison

/-!
# Isometric Nuclear–Trace-Class Equivalence and the Lidskii–Schmidt Canonical Trace

This module proves discrete equimeasurability of `TauCeti.decreasingRearrangement` for nonnegative
cofinitely null families, establishes the isometric identification between Grothendieck's
projective nuclear operators (`TauCeti.nuclearGauge`, `TauCeti.nuclearOperators`,
`TauCeti.NuclearOperator`) and the trace-class singular-value ideal
(`ContinuousLinearMap.nuclearENorm`, `TauCeti.OperatorIdealFamily.traceClass`) on Hilbert spaces
together with exact Hilbert–Schmidt factorization, and develops the basis-independent canonical
trace functional (`ContinuousLinearMap.operatorTrace`, `TauCeti.traceClassTraceCLM`), its exact
dual norm, rectangular bimodule traciality, and nontrivial separation from Dixmier singular traces
(`TauCeti.dixmierTrace`) on `ℓ²(ℕ, ℂ)`.

## Main declarations

- `TauCeti.tsum_comp_ofReal_decreasingRearrangement`,
  `TauCeti.tsum_ofReal_decreasingRearrangement_rpow`,
  `TauCeti.tsum_ofReal_decreasingRearrangement`,
  `TauCeti.summable_decreasingRearrangement_iff`,
  `TauCeti.tsum_decreasingRearrangement`: discrete equimeasurability of
  `TauCeti.decreasingRearrangement` for nonnegative families tending to `0` along
  `Filter.cofinite`.
- `TauCeti.nuclearGauge_eq_nuclearENorm`,
  `TauCeti.mem_nuclearOperators_iff_mem_traceClass`,
  `TauCeti.nuclearOperators_eq_finiteSubmodule_traceClass`,
  `TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top`,
  `TauCeti.mem_nuclearOperators_iff_summable_singularValue`,
  `TauCeti.NuclearOperator.traceClassEquiv`: equality `ν(T) = ‖T‖₁` of projective nuclear and
  singular-value gauges on Hilbert spaces and the resulting `𝕜`-linear isometric equivalence
  `NuclearOperator 𝕜 E F ≃ₗᵢ[𝕜] ((OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).Carrier`.
- `ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass`,
  `ContinuousLinearMap.IsHilbertSchmidt.nuclearENorm_comp_le_ofReal`,
  `ContinuousLinearMap.IsHilbertSchmidt.comp_mem_traceClass`: exact Hilbert–Schmidt factorization
  `T = S₂† ∘L S₁` of trace-class operators with `‖S₁‖_HS² = ‖S₂‖_HS² = ‖T‖₁` and converse
  composition bound `‖A ∘L B‖₁ ≤ ‖A‖_HS ‖B‖_HS`.
- `ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass`,
  `ContinuousLinearMap.tsum_norm_inner_apply_le_nuclearENorm`,
  `ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass`,
  `ContinuousLinearMap.operatorTrace_adjoint`,
  `ContinuousLinearMap.rankOne_mem_traceClass`,
  `ContinuousLinearMap.operatorTrace_rankOne`,
  `ContinuousLinearMap.operatorTrace_comp_comm`: absolute diagonal summability, basis independence,
  adjoint conjugation, rank-one evaluation, and rectangular bimodule traciality
  `(A ∘L T).operatorTrace = (T ∘L A).operatorTrace`.
- `TauCeti.traceClassTraceCLM`,
  `TauCeti.norm_traceClassTraceCLM`,
  `TauCeti.exists_mem_traceClass_operatorTrace_eq_one_dixmierTrace_eq_zero`,
  `TauCeti.exists_mem_logarithmic_notMem_traceClass_dixmierTrace_eq_one`: continuous linear trace
  functional on the trace-class Banach carrier, exact dual norm `1` on nontrivial Hilbert spaces,
  and domain-authentic separation from Dixmier traces on `ℓ²(ℕ, ℂ)`.
-/

public section

open Filter Finset Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace TauCeti

/-! ### Discrete equimeasurability of decreasing rearrangements -/

section DecreasingRearrangement

variable {ι : Type*} {r : ι → ℝ}

private theorem decreasingRearrangement_eq_of_antitone_embedding {g : ℕ → ℝ}
    (hg_anti : Antitone g) (hg0 : ∀ n, 0 ≤ g n) (σ : ℕ ↪ ι)
    (hσ : ∀ n, r (σ n) = g n) (hpos : ∀ i, 0 < r i → i ∈ Set.range σ) :
    decreasingRearrangement r = g := by
  classical
  have hbdd : BddAbove (Set.range r) := by
    refine ⟨g 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    rcases le_or_gt (r i) 0 with hi | hi
    · exact hi.trans (hg0 0)
    · obtain ⟨k, rfl⟩ := hpos i hi
      exact (hσ k).trans_le (hg_anti (Nat.zero_le k))
  ext n
  refine le_antisymm
    (decreasingRearrangement_le_of_card_le (hg0 n) (s := (Finset.range n).map σ) (by simp)
      fun i hi ↦ ?_)
    (le_decreasingRearrangement hbdd (s := (Finset.range (n + 1)).map σ) (by simp) fun i hi ↦ ?_)
  · rcases le_or_gt (r i) 0 with hi0 | hi0
    · exact hi0.trans (hg0 n)
    · obtain ⟨k, rfl⟩ := hpos i hi0
      have hkn : n ≤ k := not_lt.1 fun hlt ↦
        hi (Finset.mem_map.2 ⟨k, Finset.mem_range.2 hlt, rfl⟩)
      exact (hσ k).trans_le (hg_anti hkn)
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi
    exact (hg_anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans_eq (hσ k).symm

private theorem exists_isMax_of_pos_of_tendsto_cofinite [Nonempty ι]
    (hpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ m : ι, ∀ i : ι, r i ≤ r m := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hfin : {i : ι | r i₀ ≤ r i}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos i₀)
  have hi₀_mem : i₀ ∈ hfin.toFinset := hfin.mem_toFinset.2 (le_refl (r i₀))
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image hfin.toFinset r ⟨i₀, hi₀_mem⟩
  refine ⟨m, fun i ↦ ?_⟩
  by_cases hi : i ∈ hfin.toFinset
  · exact hm_max i hi
  · exact (not_le.1 fun hle ↦ hi (hfin.mem_toFinset.2 hle)).le.trans (hm_max i₀ hi₀_mem)

private theorem exists_equiv_nat_antitone_of_pos_of_tendsto_cofinite [Infinite ι]
    (hpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, Antitone (r ∘ e) := by
  classical
  have hmax_compl (s : Finset ι) : ∃ m : {i : ι // i ∉ s}, ∀ j : {i : ι // i ∉ s}, r j ≤ r m := by
    obtain ⟨x, hx⟩ := s.finite_toSet.infinite_compl.nonempty
    have : Nonempty {i : ι // i ∉ s} := ⟨⟨x, hx⟩⟩
    exact exists_isMax_of_pos_of_tendsto_cofinite (fun j ↦ hpos j.val)
      (hr.comp Subtype.val_injective.tendsto_cofinite)
  choose pick hpick using hmax_compl
  let step : ∀ n : ℕ, Fin n → ι :=
    Nat.rec Fin.elim0 fun _ prev ↦ Fin.snoc prev (pick (Finset.univ.image prev)).val
  let f : ℕ → ι := fun n ↦ (pick (Finset.univ.image (step n))).val
  have hstep_val (n : ℕ) : ∀ k : Fin n, step n k = f k.val := by
    induction n with
    | zero => intro k; exact Fin.elim0 k
    | succ n ih =>
      intro k
      change Fin.snoc (α := fun _ ↦ ι) (step n) (f n) k = f k.val
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) k
      rw [Fin.snoc_castSucc, ih j]; rfl
  have hf_notMem (n : ℕ) : f n ∉ Finset.univ.image (step n) :=
    (pick (Finset.univ.image (step n))).property
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hlt
    · exact (hf_notMem b (hab ▸ Finset.mem_image.2 ⟨⟨a, hlt⟩, Finset.mem_univ _,
        hstep_val b ⟨a, hlt⟩⟩)).elim
    · rfl
    · exact (hf_notMem a (hab.symm ▸ Finset.mem_image.2 ⟨⟨b, hlt⟩, Finset.mem_univ _,
        hstep_val a ⟨b, hlt⟩⟩)).elim
  have hf_max (n : ℕ) (i : ι) (hi : ∀ k < n, i ≠ f k) : r i ≤ r (f n) := by
    refine hpick (Finset.univ.image (step n)) ⟨i, fun hmem ↦ ?_⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hmem
    exact hi k.val k.isLt (hstep_val n k)
  have hf_anti : Antitone (r ∘ f) :=
    antitone_nat_of_succ_le fun n ↦ hf_max n (f (n + 1)) fun k hk h_eq ↦
      (Nat.ne_of_gt (Nat.lt_succ_of_lt hk)) (hf_inj h_eq)
  have hf_surj : Function.Surjective f := fun i ↦ by
    by_contra hnot
    have hfin : {j : ι | r i ≤ r j}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const (hpos i)
    exact Set.infinite_range_of_injective hf_inj <|
      hfin.subset (by rintro _ ⟨n, rfl⟩; exact hf_max n i fun k _ hk ↦ hnot ⟨k, hk.symm⟩)
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_anti⟩

/-- **Discrete equimeasurability of decreasing rearrangements.** For any nonnegative family
`r : ι → ℝ` tending to `0` along `Filter.cofinite` and any monotone function `Φ : ℝ≥0∞ → ℝ≥0∞`
satisfying `Φ 0 = 0`, the extended-real series of `Φ ∘ ENNReal.ofReal` along
`TauCeti.decreasingRearrangement r` equals the unconditional sum over `ι`. -/
theorem tsum_comp_ofReal_decreasingRearrangement
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0))
    {Φ : ℝ≥0∞ → ℝ≥0∞} (hΦ_mono : Monotone Φ) (hΦ₀ : Φ 0 = 0) :
    ∑' n : ℕ, Φ (ENNReal.ofReal (decreasingRearrangement r n)) =
      ∑' i : ι, Φ (ENNReal.ofReal (r i)) := by
  classical
  have hΦ_zero {x : ℝ≥0∞} (hx : x ≤ 0) : Φ x = 0 := le_antisymm (hΦ₀ ▸ hΦ_mono hx) bot_le
  set S : Set ι := {i : ι | 0 < r i}
  have hrearr_S (n : ℕ) :
      decreasingRearrangement (fun j : S ↦ r j.val) n = decreasingRearrangement r n :=
    decreasingRearrangement_comp_subtypeVal (fun _ hi ↦ hi) n
  have htsum_S :
      ∑' j : S, Φ (ENNReal.ofReal (r j.val)) = ∑' i : ι, Φ (ENNReal.ofReal (r i)) := by
    refine tsum_subtype_eq_of_support_subset (f := fun i : ι ↦ Φ (ENNReal.ofReal (r i)))
      fun i hi ↦ ?_
    by_contra hnot
    exact hi (hΦ_zero (by simp [le_antisymm (not_lt.1 hnot) (hr₀ i)]))
  rw [← htsum_S]; simp_rw [← hrearr_S]
  have hrS_pos : ∀ j : S, 0 < r j.val := fun j ↦ j.property
  have hrS_null : Tendsto (fun j : S ↦ r j.val) cofinite (𝓝 0) :=
    hr.comp Subtype.val_injective.tendsto_cofinite
  by_cases hfin : Finite S
  · cases nonempty_fintype S
    let k := Fintype.card S
    let e0 : Fin k ≃ S := (Fintype.equivFin S).symm
    let e : Fin k ≃ S := (Tuple.sortDesc fun m : Fin k ↦ r (e0 m).val).trans e0
    have he_anti : Antitone (fun m : Fin k ↦ r (e m).val) :=
      Tuple.antitone_sortDesc fun m : Fin k ↦ r (e0 m).val
    let g : ℕ → ℝ := fun n ↦ if hn : n < k then r (e ⟨n, hn⟩).val else 0
    have hg_eq (n : ℕ) : decreasingRearrangement (fun j : S ↦ r j.val) n = g n := by
      have hbddS : BddAbove (Set.range fun j : S ↦ r j.val) := hrS_null.bddAbove_range_of_cofinite
      by_cases hn : n < k
      · simp only [g, dite_eq_left hn]
        refine le_antisymm ?_ ?_
        · refine decreasingRearrangement_le_of_card_le (hrS_pos (e ⟨n, hn⟩)).le
            (s := (Finset.univ.filter fun m : Fin k ↦ m.val < n).map e.toEmbedding)
            (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hn.le])
            fun j hj ↦ ?_
          obtain ⟨m, rfl⟩ := e.surjective j
          exact he_anti (not_lt.1 fun hlt ↦
            hj (Finset.mem_map.2 ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩))
        · refine le_decreasingRearrangement hbddS
            (s := (Finset.univ.filter fun m : Fin k ↦ m.val < n + 1).map e.toEmbedding)
            (by rw [Finset.card_map, Fin.card_filter_val_lt, min_eq_right hn])
            fun j hj ↦ ?_
          obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hj
          exact he_anti (Nat.lt_succ_iff.1 (Finset.mem_filter.1 hm).2)
      · simp only [g, dite_eq_right hn]
        exact le_antisymm
          (decreasingRearrangement_le_of_card_le le_rfl
            (by simpa [k] using Nat.le_of_not_lt hn) fun j hj ↦ (hj (Finset.mem_univ j)).elim)
          (decreasingRearrangement_nonneg n)
    simp_rw [hg_eq]
    rw [tsum_eq_sum (s := Finset.range k) (fun n hn ↦ by
        have hnk : ¬ n < k := by simpa using hn
        exact hΦ_zero (by simp [g, hnk])),
      tsum_fintype, ← e.sum_comp (fun j : S ↦ Φ (ENNReal.ofReal (r j.val))),
      ← Fin.sum_univ_eq_sum_range (fun n ↦ Φ (ENNReal.ofReal (g n)))]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [g, m.isLt]
  · have : Infinite S := not_finite_iff_infinite.1 hfin
    obtain ⟨e, he_anti⟩ := exists_equiv_nat_antitone_of_pos_of_tendsto_cofinite hrS_pos hrS_null
    rw [decreasingRearrangement_eq_of_antitone_embedding he_anti (fun n ↦ (hrS_pos (e n)).le)
      e.toEmbedding (fun _ ↦ rfl) (fun j _ ↦ ⟨e.symm j, e.apply_symm_apply j⟩)]
    exact e.tsum_eq (fun j : S ↦ Φ (ENNReal.ofReal (r j.val)))

/-- Specialization of discrete equimeasurability to `p`-th powers (`0 < p`). -/
theorem tsum_ofReal_decreasingRearrangement_rpow
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) {p : ℝ} (hp : 0 < p) :
    ∑' n : ℕ, ENNReal.ofReal (decreasingRearrangement r n) ^ p =
      ∑' i : ι, ENNReal.ofReal (r i) ^ p :=
  tsum_comp_ofReal_decreasingRearrangement hr₀ hr
    (fun _ _ hab ↦ ENNReal.rpow_le_rpow hab hp.le) (ENNReal.zero_rpow_of_pos hp)

/-- Specialization of discrete equimeasurability to `p = 1`: the extended-real sum of
`TauCeti.decreasingRearrangement r` equals the extended-real sum of `r`. -/
theorem tsum_ofReal_decreasingRearrangement
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∑' n : ℕ, ENNReal.ofReal (decreasingRearrangement r n) =
      ∑' i : ι, ENNReal.ofReal (r i) := by
  simpa using tsum_ofReal_decreasingRearrangement_rpow hr₀ hr one_pos

private theorem tsum_ofReal_ne_top_iff_summable_of_nonneg {α : Type*} {f : α → ℝ}
    (hf₀ : ∀ a, 0 ≤ f a) :
    (∑' a, ENNReal.ofReal (f a)) ≠ ∞ ↔ Summable f := by
  refine ⟨fun h ↦ ?_, Summable.tsum_ofReal_ne_top⟩
  simpa only [ENNReal.toReal_ofReal (hf₀ _)] using ENNReal.summable_toReal h

/-- For a nonnegative cofinitely null family `r`, its decreasing rearrangement is summable in `ℝ`
if and only if `r` is summable. -/
theorem summable_decreasingRearrangement_iff
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) :
    Summable (decreasingRearrangement r) ↔ Summable r := by
  have hrearr₀ (n : ℕ) : 0 ≤ decreasingRearrangement r n :=
    decreasingRearrangement_nonneg n
  rw [← tsum_ofReal_ne_top_iff_summable_of_nonneg hrearr₀,
    ← tsum_ofReal_ne_top_iff_summable_of_nonneg hr₀,
    tsum_ofReal_decreasingRearrangement hr₀ hr]

/-- For a nonnegative cofinitely null family `r`, the real `tsum` of its decreasing rearrangement
equals `∑' i, r i` (including when both diverge and evaluate to `0`). -/
theorem tsum_decreasingRearrangement
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∑' n : ℕ, decreasingRearrangement r n = ∑' i : ι, r i := by
  by_cases hs : Summable r
  · have hs' : Summable (decreasingRearrangement r) :=
      (summable_decreasingRearrangement_iff hr₀ hr).2 hs
    have hrearr₀ (n : ℕ) : 0 ≤ decreasingRearrangement r n :=
      decreasingRearrangement_nonneg n
    have h_eq := tsum_ofReal_decreasingRearrangement hr₀ hr
    rw [← ENNReal.ofReal_tsum_of_nonneg hrearr₀ hs',
      ← ENNReal.ofReal_tsum_of_nonneg hr₀ hs] at h_eq
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hrearr₀) (tsum_nonneg hr₀)).1 h_eq
  · rw [tsum_eq_zero_of_not_summable (mt (summable_decreasingRearrangement_iff hr₀ hr).1 hs),
      tsum_eq_zero_of_not_summable hs]

end DecreasingRearrangement

/-! ### Isometric equivalence of projective nuclear and trace-class operators -/
section NuclearEqTraceClass
universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **Isometric equality of projective nuclear and singular-value gauges on Hilbert spaces.**
For any bounded linear operator `T : E →L[𝕜] F` between complete Hilbert spaces, Grothendieck's
projective nuclear gauge `TauCeti.nuclearGauge 𝕜 E F T` equals the extended sum of approximation
numbers `T.nuclearENorm` in `ℝ≥0∞`. -/
theorem nuclearGauge_eq_nuclearENorm (T : E →L[𝕜] F) :
    nuclearGauge 𝕜 E F T = T.nuclearENorm := by
  refine le_antisymm ?_ T.nuclearENorm_le_nuclearGauge
  rcases eq_or_ne T.nuclearENorm ∞ with htop | hfin
  · simp [htop]
  obtain ⟨ι, e, u, σ, _, he, hu, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (T.isCompactOperator_of_nuclearENorm_ne_top hfin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  let f : ι → StrongDual 𝕜 E := fun i ↦ (σ i : 𝕜) • innerSL 𝕜 (e i)
  have hpoint (x : E) : HasSum (fun i ↦ f i x • u i) (T x) :=
    (hsum.mapL (ContinuousLinearMap.apply 𝕜 F x)).congr_fun fun i ↦ by
      change ((σ i : 𝕜) * ⟪e i, x⟫_𝕜) • u i = (σ i : 𝕜) • (⟪e i, x⟫_𝕜 • u i)
      exact (smul_smul (σ i : 𝕜) ⟪e i, x⟫_𝕜 (u i)).symm
  have hcost (i : ι) : ‖f i‖ₑ * ‖u i‖ₑ = ENNReal.ofReal (σ i) := by
    rw [← ofReal_norm, ← ofReal_norm, hu.1 i, ENNReal.ofReal_one, mul_one]
    simp [f, norm_smul, abs_of_nonneg (hσ₀ i), innerSL_apply_norm, he.1 i]
  have hsing_ofReal (n : ℕ) :
      (T.singularValue n : ℝ≥0∞) = ENNReal.ofReal (decreasingRearrangement σ n) := by
    rw [← ENNReal.ofReal_coe_nnreal, hsing n]
  calc
    nuclearGauge 𝕜 E F T ≤ ∑' i, ‖f i‖ₑ * ‖u i‖ₑ := nuclearGauge_le_tsum_of_hasSum hpoint
    _ = ∑' i, ENNReal.ofReal (σ i) := by simp_rw [hcost]
    _ = ∑' n, ENNReal.ofReal (decreasingRearrangement σ n) :=
      (tsum_ofReal_decreasingRearrangement hσ₀ hσ_null).symm
    _ = T.nuclearENorm := by rw [ContinuousLinearMap.nuclearENorm_def]; simp_rw [hsing_ofReal]

/-- On Hilbert spaces, Grothendieck's projective `OperatorGauge` coincides with the operator gauge
of the trace-class ideal family. -/
theorem nuclearGauge_eq_operatorGauge_traceClass :
    nuclearGauge 𝕜 E F = (OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F := by
  ext T; rw [OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.gauge_traceClass,
    nuclearGauge_eq_nuclearENorm]

/-- An operator between Hilbert spaces is projectively nuclear if and only if its singular-value
nuclear gauge is finite. -/
theorem mem_nuclearOperators_iff_nuclearENorm_lt_top {T : E →L[𝕜] F} :
    T ∈ nuclearOperators 𝕜 E F ↔ T.nuclearENorm < ∞ := by
  rw [← nuclearGauge_lt_top_iff, nuclearGauge_eq_nuclearENorm]

/-- An operator between Hilbert spaces is projectively nuclear if and only if its approximation
numbers are summable. -/
theorem mem_nuclearOperators_iff_summable_singularValue {T : E →L[𝕜] F} :
    T ∈ nuclearOperators 𝕜 E F ↔ Summable T.singularValue := by
  rw [mem_nuclearOperators_iff_nuclearENorm_lt_top, lt_top_iff_ne_top,
    T.nuclearENorm_ne_top_iff_summable]

/-- **Coincidence of projective nuclear and trace-class operator submodules.** An operator between
Hilbert spaces is projectively nuclear if and only if it belongs to the trace-class ideal. -/
theorem mem_nuclearOperators_iff_mem_traceClass {T : E →L[𝕜] F} :
    T ∈ nuclearOperators 𝕜 E F ↔
      T ∈ ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule := by
  rw [mem_nuclearOperators_iff_summable_singularValue,
    OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]

/-- The submodule of projectively nuclear operators between Hilbert spaces equals the trace-class
submodule. -/
theorem nuclearOperators_eq_finiteSubmodule_traceClass :
    nuclearOperators 𝕜 E F =
      ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).finiteSubmodule :=
  Submodule.ext fun _ ↦ mem_nuclearOperators_iff_mem_traceClass

namespace NuclearOperator

variable (𝕜 E F) in
/-- **Isometric equivalence between projective nuclear and trace-class Banach spaces.**
The identity map on underlying bounded operators lifts to a `𝕜`-linear isometric isomorphism from
`NuclearOperator 𝕜 E F` onto `((OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).Carrier`. -/
noncomputable def traceClassEquiv :
    NuclearOperator 𝕜 E F ≃ₗᵢ[𝕜]
      ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier where
  toFun T := ⟨T.toContinuousLinearMap,
    mem_nuclearOperators_iff_mem_traceClass.1 T.toContinuousLinearMap_mem⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun T := ⟨T.toContinuousLinearMap, by
    rw [finiteSubmodule_nuclearGauge, mem_nuclearOperators_iff_mem_traceClass]
    exact T.mem_finiteSubmodule⟩
  left_inv _ := OperatorGauge.Carrier.ext rfl; right_inv _ := OperatorGauge.Carrier.ext rfl
  norm_map' T := by
    rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def]
    change (((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F)
        T.toContinuousLinearMap).toReal =
      (nuclearGauge 𝕜 E F T.toContinuousLinearMap).toReal
    rw [OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.gauge_traceClass,
      nuclearGauge_eq_nuclearENorm]

/-- Definitional characterization of `TauCeti.NuclearOperator.traceClassEquiv`. -/
theorem traceClassEquiv_def (T : NuclearOperator 𝕜 E F) :
    traceClassEquiv 𝕜 E F T = ⟨T.toContinuousLinearMap,
      mem_nuclearOperators_iff_mem_traceClass.1 T.toContinuousLinearMap_mem⟩ := (rfl)

/-- `TauCeti.NuclearOperator.traceClassEquiv` preserves the underlying continuous linear map. -/
@[simp, grind =]
theorem toContinuousLinearMap_traceClassEquiv (T : NuclearOperator 𝕜 E F) :
    (traceClassEquiv 𝕜 E F T).toContinuousLinearMap = T.toContinuousLinearMap := (rfl)

/-- The inverse of `TauCeti.NuclearOperator.traceClassEquiv` preserves the underlying
continuous linear map. -/
@[simp, grind =]
theorem toContinuousLinearMap_traceClassEquiv_symm
    (T : ((OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier) :
    ((traceClassEquiv 𝕜 E F).symm T).toContinuousLinearMap = T.toContinuousLinearMap := (rfl)

end NuclearOperator

end NuclearEqTraceClass

end TauCeti

/-! ### Hilbert–Schmidt factorization of trace-class operators -/

namespace ContinuousLinearMap
section HilbertSchmidtFactorization
universe u v w z

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {G : Type z} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

private theorem exists_hilbertSchmidt_of_orthonormal_sqrt {ι : Type*}
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {w : ι → K} (hw : Orthonormal 𝕜 w) {v : ι → E} (hv : Orthonormal 𝕜 v)
    {σ : ι → ℝ} (hσ₀ : ∀ i, 0 ≤ σ i) (hσ_sum : Summable σ) :
    ∃ S : K →L[𝕜] E, S.IsHilbertSchmidt ∧
      S.hilbertSchmidtNorm ^ 2 = ∑' i, σ i ∧
      ∀ x : K, HasSum (fun i ↦ ((√(σ i) : 𝕜) * ⟪w i, x⟫_𝕜) • v i) (S x) := by
  classical
  have hw_inj : Function.Injective w := hw.linearIndependent.injective
  have hrange : Orthonormal 𝕜 ((↑) : Set.range w → K) :=
    ⟨by rintro ⟨_, i, rfl⟩; exact hw.1 i,
      by
        rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
        exact hw.2 fun hij ↦ hne (Subtype.ext (congrArg w hij))⟩
  obtain ⟨B, b, hB_sub, hb_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : ι → B := fun i ↦ ⟨w i, hB_sub ⟨i, rfl⟩⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ hw_inj (congrArg Subtype.val h)
  have hb_emb (i : ι) : b (emb i) = w i := by rw [hb_coe]
  let col : B → E := fun β ↦
    if hβ : ∃ i, emb i = β then (√(σ hβ.choose) : 𝕜) • v hβ.choose else 0
  have hcol_emb (i : ι) : col (emb i) = (√(σ i) : 𝕜) • v i := by
    have hex : ∃ j, emb j = emb i := ⟨i, rfl⟩
    simp only [col, dite_eq_left hex, hemb_inj hex.choose_spec]
  have hcol_norm_sq (β : B) :
      ‖col β‖ ^ 2 = if hβ : ∃ i, emb i = β then σ hβ.choose else 0 := by
    by_cases hβ : ∃ i, emb i = β
    · simp only [col, dite_eq_left hβ, norm_smul, RCLike.norm_ofReal,
        abs_of_nonneg (Real.sqrt_nonneg _), hv.1 hβ.choose, mul_one, Real.sq_sqrt (hσ₀ hβ.choose)]
    · simp [col, dite_eq_right hβ]
  have hsupp : Function.support (fun β : B ↦ ‖col β‖ ^ 2) ⊆ Set.range emb := fun β hβ ↦ by
    rw [Function.mem_support, hcol_norm_sq] at hβ
    by_contra hnot; exact hβ (dite_eq_right hnot)
  let e_range : ι ≃ Set.range emb := Equiv.ofInjective emb hemb_inj
  have hhasSum_sq : HasSum (fun β : B ↦ ‖col β‖ ^ 2) (∑' i, σ i) := by
    rw [← hasSum_subtype_iff_of_support_subset hsupp, ← e_range.hasSum_iff]
    refine hσ_sum.hasSum.congr_fun fun i ↦ ?_
    change ‖col (emb i)‖ ^ 2 = σ i
    rw [hcol_emb, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      hv.1 i, mul_one, Real.sq_sqrt (hσ₀ i)]
  let fcol : ℓ²(B, E) := ⟨col, (memℓp_gen_iff (by norm_num)).2 (by simpa using hhasSum_sq.summable)⟩
  let S : K →L[𝕜] E := b.columnOperator fcol
  have hS_hs : S.IsHilbertSchmidt := by
    rw [S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b]; simp [S]
  have hS_sq : S.hilbertSchmidtNorm ^ 2 = ∑' i, σ i := by
    rw [← hS_hs.tsum_norm_sq_apply b]; simpa [S, fcol] using hhasSum_sq.tsum_eq
  refine ⟨S, hS_hs, hS_sq, fun x ↦ ?_⟩
  have hcol_sum : HasSum (fun β : B ↦ ⟪b β, x⟫_𝕜 • col β) (S x) :=
    b.hasSum_columnOperator_apply fcol x
  have hsupp_x : Function.support (fun β : B ↦ ⟪b β, x⟫_𝕜 • col β) ⊆ Set.range emb := fun β hβ ↦ by
    rw [Function.mem_support] at hβ
    by_contra hnot
    have hcol0 : col β = 0 := dite_eq_right hnot
    exact hβ (by simp [hcol0])
  rw [← hasSum_subtype_iff_of_support_subset hsupp_x, ← e_range.hasSum_iff] at hcol_sum
  refine hcol_sum.congr_fun fun i ↦ ?_
  change ((√(σ i) : 𝕜) * ⟪w i, x⟫_𝕜) • v i = ⟪b (emb i), x⟫_𝕜 • col (emb i)
  rw [hb_emb, hcol_emb, smul_smul, mul_comm]

/-- **Hilbert–Schmidt factorization of trace-class operators.** Every trace-class operator
`T : E →L[𝕜] F` between complete Hilbert spaces factors as `T = S₂† ∘L S₁` for Hilbert–Schmidt
operators `S₁ : E →L[𝕜] E` and `S₂ : F →L[𝕜] E` satisfying
`S₁.hilbertSchmidtNorm ^ 2 = T.nuclearENorm.toReal`,
`S₂.hilbertSchmidtNorm ^ 2 = T.nuclearENorm.toReal`, and
`S₁.hilbertSchmidtNorm * S₂.hilbertSchmidtNorm = T.nuclearENorm.toReal`. -/
theorem exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass {T : E →L[𝕜] F}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule) :
    ∃ (S₁ : E →L[𝕜] E) (S₂ : F →L[𝕜] E),
      S₁.IsHilbertSchmidt ∧ S₂.IsHilbertSchmidt ∧
      T = adjoint S₂ ∘L S₁ ∧
      S₁.hilbertSchmidtNorm ^ 2 = T.nuclearENorm.toReal ∧
      S₂.hilbertSchmidtNorm ^ 2 = T.nuclearENorm.toReal ∧
      S₁.hilbertSchmidtNorm * S₂.hilbertSchmidtNorm = T.nuclearENorm.toReal := by
  have hfin : T.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hT
  obtain ⟨ι, e, u, σ, _, he, hu, hσ_pos, hσ_null, hsum, hsing⟩ :=
    (T.isCompactOperator_of_nuclearENorm_ne_top hfin).exists_orthonormal_hasSum_rankOne
  have hσ₀ (i : ι) : 0 ≤ σ i := (hσ_pos i).le
  have hσ_sum : Summable σ :=
    (TauCeti.summable_decreasingRearrangement_iff hσ₀ hσ_null).1 <| by
      simpa only [hsing] using NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hfin)
  have htsum_σ : (∑' i, σ i) = T.nuclearENorm.toReal := by
    rw [← TauCeti.tsum_decreasingRearrangement hσ₀ hσ_null]
    simp_rw [← hsing]
    rw [ContinuousLinearMap.nuclearENorm_def, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
    rfl
  obtain ⟨S₁, hS₁_hs, hS₁_sq, hS₁_sum⟩ :=
    exists_hilbertSchmidt_of_orthonormal_sqrt he he hσ₀ hσ_sum
  obtain ⟨S₂, hS₂_hs, hS₂_sq, hS₂_sum⟩ :=
    exists_hilbertSchmidt_of_orthonormal_sqrt hu he hσ₀ hσ_sum
  rw [htsum_σ] at hS₁_sq hS₂_sq
  have hmul : S₁.hilbertSchmidtNorm * S₂.hilbertSchmidtNorm = T.nuclearENorm.toReal := by
    rw [← Real.sqrt_sq S₁.hilbertSchmidtNorm_nonneg, ← Real.sqrt_sq S₂.hilbertSchmidtNorm_nonneg,
      hS₁_sq, hS₂_sq, Real.mul_self_sqrt ENNReal.toReal_nonneg]
  refine ⟨S₁, S₂, hS₁_hs, hS₂_hs, ?_, hS₁_sq, hS₂_sq, hmul⟩
  ext x; refine ext_inner_left 𝕜 fun y ↦ ?_
  rw [comp_apply, adjoint_inner_right]
  have h_ei_S1 (i : ι) : ⟪e i, S₁ x⟫_𝕜 = (√(σ i) : 𝕜) * ⟪e i, x⟫_𝕜 := by
    refine ((hS₁_sum x).mapL (innerSL 𝕜 (e i))).unique ?_
    classical
    convert hasSum_ite_eq i ((√(σ i) : 𝕜) * ⟪e i, x⟫_𝕜) with j
    by_cases hij : j = i
    · subst hij; simp [inner_self_eq_norm_sq_to_K, he.1 j]
    · simp [hij, he.2 (Ne.symm hij)]
  have hS_inner : HasSum (fun i ↦ ⟪((√(σ i) : 𝕜) * ⟪u i, y⟫_𝕜) • e i, S₁ x⟫_𝕜) ⟪S₂ y, S₁ x⟫_𝕜 := by
    simpa only [innerSL_apply_apply, RCLike.star_def, inner_conj_symm] using
      ((hS₂_sum y).mapL (innerSL 𝕜 (S₁ x))).star
  have hT_inner : HasSum (fun i ↦ ⟪y, ((σ i : 𝕜) • rankOne 𝕜 (u i) (e i)) x⟫_𝕜) ⟪y, T x⟫_𝕜 :=
    (hsum.mapL (ContinuousLinearMap.apply 𝕜 F x)).mapL (innerSL 𝕜 y)
  refine (hT_inner.congr_fun fun i ↦ ?_).unique hS_inner
  rw [inner_smul_left, h_ei_S1 i, map_mul, RCLike.conj_ofReal, inner_conj_symm y (u i),
    smul_apply, rankOne_apply, inner_smul_right, inner_smul_right]
  have hsq : (√(σ i) : 𝕜) * (√(σ i) : 𝕜) = (σ i : 𝕜) := by
    norm_cast; exact Real.mul_self_sqrt (hσ₀ i)
  calc
    (√(σ i) : 𝕜) * ⟪y, u i⟫_𝕜 * ((√(σ i) : 𝕜) * ⟪e i, x⟫_𝕜)
        = ((√(σ i) : 𝕜) * (√(σ i) : 𝕜)) * (⟪e i, x⟫_𝕜 * ⟪y, u i⟫_𝕜) := by ring
    _ = (σ i : 𝕜) * (⟪e i, x⟫_𝕜 * ⟪y, u i⟫_𝕜) := by rw [hsq]

/-- **Converse Hilbert–Schmidt product nuclearity.** For any intermediate complete Hilbert space
`G` and Hilbert–Schmidt operators `A : G →L[𝕜] F` and `B : E →L[𝕜] G`, the composition `A ∘L B`
satisfies `(A ∘L B).nuclearENorm ≤ ENNReal.ofReal (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm)`.
-/
theorem IsHilbertSchmidt.nuclearENorm_comp_le_ofReal {A : G →L[𝕜] F} {B : E →L[𝕜] G}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A ∘L B).nuclearENorm ≤ ENNReal.ofReal (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm) := by
  let c := (exists_hilbertBasis 𝕜 G).choose_spec.choose
  have hBc : (adjoint B).hilbertSchmidtEnergy c ≠ ∞ := by
    rwa [hilbertSchmidtEnergy_adjoint B (exists_hilbertBasis 𝕜 E).choose_spec.choose c]
  let fA : ℓ²((exists_hilbertBasis 𝕜 G).choose, F) := ⟨fun j ↦ A (c j), hA.memℓp_apply c⟩
  let fB : ℓ²((exists_hilbertBasis 𝕜 G).choose, E) :=
    ⟨fun j ↦ adjoint B (c j), ((adjoint B).hilbertSchmidtEnergy_ne_top_iff_memℓp c).1 hBc⟩
  have hfA_norm : ‖fA‖ = A.hilbertSchmidtNorm := by
    rw [← c.hilbertSchmidtNorm_columnOperator fA, c.columnOperator_mk _ _]
  have hfB_norm : ‖fB‖ = B.hilbertSchmidtNorm := by
    rw [← c.hilbertSchmidtNorm_columnOperator fB, c.columnOperator_mk _ _,
      hilbertSchmidtNorm_adjoint]
  let R : (exists_hilbertBasis 𝕜 G).choose → E →L[𝕜] F :=
    fun j ↦ (innerSL 𝕜 (fB j)).smulRight (fA j)
  have hmul_sum : Summable fun j ↦ ‖fB j‖ * ‖fA j‖ := by
    simpa using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fB) (lp.toNorm fA)
  have hR_norm (j : (exists_hilbertBasis 𝕜 G).choose) : ‖R j‖ = ‖fB j‖ * ‖fA j‖ := by
    simp [R, norm_smulRight_apply, innerSL_apply_norm]
  have hR_summable : Summable R := .of_norm (by simpa only [hR_norm] using hmul_sum)
  have hR_hasSum : HasSum R (A ∘L B) := by
    suffices h_eq : (∑' j, R j) = A ∘L B from h_eq ▸ hR_summable.hasSum
    ext v
    exact (hR_summable.hasSum.mapL (ContinuousLinearMap.apply 𝕜 F v)).unique <|
      ((c.hasSum_repr (B v)).mapL A).congr_fun fun j ↦ by
        simp [R, fA, fB, c.repr_apply_apply, adjoint_inner_left]
  have hR_nuclear (j : (exists_hilbertBasis 𝕜 G).choose) :
      (R j).nuclearENorm = ENNReal.ofReal (‖fB j‖ * ‖fA j‖) := by
    rw [nuclearENorm_smulRight, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
    simp [← ofReal_norm, innerSL_apply_norm]
  have hmul_le : (∑' j, ‖fB j‖ * ‖fA j‖) ≤ ‖fB‖ * ‖fA‖ := by
    simpa [lp.norm_toNorm] using lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fB) (lp.toNorm fA)
  calc
    (A ∘L B).nuclearENorm ≤ ∑' j, (R j).nuclearENorm := nuclearENorm_le_tsum_of_hasSum hR_hasSum
    _ = ∑' j, ENNReal.ofReal (‖fB j‖ * ‖fA j‖) := by simp_rw [hR_nuclear]
    _ = ENNReal.ofReal (∑' j, ‖fB j‖ * ‖fA j‖) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hmul_sum).symm
    _ ≤ ENNReal.ofReal (‖fB‖ * ‖fA‖) := ENNReal.ofReal_le_ofReal hmul_le
    _ = ENNReal.ofReal (A.hilbertSchmidtNorm * B.hilbertSchmidtNorm) := by
      rw [hfB_norm, hfA_norm, mul_comm]

/-- The composition `A ∘L B` of Hilbert–Schmidt operators `A : G →L[𝕜] F` and `B : E →L[𝕜] G`
has finite nuclear gauge. -/
theorem IsHilbertSchmidt.nuclearENorm_comp_lt_top {A : G →L[𝕜] F} {B : E →L[𝕜] G}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    (A ∘L B).nuclearENorm < ∞ :=
  (hA.nuclearENorm_comp_le_ofReal hB).trans_lt ENNReal.ofReal_lt_top

/-- The composition `A ∘L B` of Hilbert–Schmidt operators `A : G →L[𝕜] F` and `B : E →L[𝕜] G`
belongs to the trace-class ideal. -/
theorem IsHilbertSchmidt.comp_mem_traceClass {A : G →L[𝕜] F} {B : E →L[𝕜] G}
    (hA : A.IsHilbertSchmidt) (hB : B.IsHilbertSchmidt) :
    A ∘L B ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule := by
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA.nuclearENorm_comp_lt_top hB

end HilbertSchmidtFactorization

/-! ### Lidskii–Schmidt canonical trace, norm, and rectangular bimodule traciality -/
section CanonicalTraceEndo
universe u v

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Absolute diagonal summability of trace-class endomorphisms.** For every trace-class
endomorphism `T : H →L[𝕜] H` and every Hilbert basis `b` of `H`, the diagonal family
`i ↦ ‖⟪b i, T (b i)⟫_𝕜‖` is summable in `ℝ`. -/
theorem summable_norm_inner_apply_of_mem_traceClass {ι : Type*} {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 H) : Summable fun i ↦ ‖⟪b i, T (b i)⟫_𝕜‖ := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  simp_rw [comp_apply, adjoint_inner_right]
  exact hS₂.summable_norm_inner_apply hS₁ b

/-- Every trace-class endomorphism `T : H →L[𝕜] H` has summable diagonal trace in every Hilbert
basis `b` of `H`. -/
theorem hasSummableDiagonalTrace_of_mem_traceClass {ι : Type*} {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 H) : T.HasSummableDiagonalTrace b :=
  .of_norm (summable_norm_inner_apply_of_mem_traceClass hT b)

/-- **Sharp diagonal `ℓ¹` bound by the trace-class norm.** For every trace-class endomorphism
`T : H →L[𝕜] H` and every Hilbert basis `b` of `H`,
`∑' i, ‖⟪b i, T (b i)⟫_𝕜‖ ≤ T.nuclearENorm.toReal`. -/
theorem tsum_norm_inner_apply_le_nuclearENorm {ι : Type*} {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 H) : (∑' i, ‖⟪b i, T (b i)⟫_𝕜‖) ≤ T.nuclearENorm.toReal := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, hmul⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  have hrew : (fun i ↦ ‖⟪b i, T (b i)⟫_𝕜‖) = fun i ↦ ‖⟪S₂ (b i), S₁ (b i)⟫_𝕜‖ := by
    ext i; rw [hfac, comp_apply, adjoint_inner_right]
  rw [hrew]
  exact (hS₂.tsum_norm_inner_apply_le hS₁ b).trans_eq ((mul_comm _ _).trans hmul)

/-- **Basis independence of the canonical trace on trace-class operators.** For every trace-class
endomorphism `T : H →L[𝕜] H` and every Hilbert basis `b` of `H`, the diagonal series
`∑' i, ⟪b i, T (b i)⟫_𝕜` equals `T.operatorTrace`. -/
theorem tsum_inner_apply_eq_operatorTrace_of_mem_traceClass {ι : Type*} {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis ι 𝕜 H) : (∑' i, ⟪b i, T (b i)⟫_𝕜) = T.operatorTrace := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  rw [tsum_inner_adjoint_comp_eq_hilbertSchmidtInner hS₂ hS₁ b, operatorTrace_adjoint_comp]

/-- The canonical operator trace of a trace-class endomorphism is bounded in norm by
`T.nuclearENorm.toReal`. -/
theorem norm_operatorTrace_le_nuclearENorm {T : H →L[𝕜] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    ‖T.operatorTrace‖ ≤ T.nuclearENorm.toReal := by
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  rw [operatorTrace_def]
  exact (norm_tsum_le_tsum_norm (summable_norm_inner_apply_of_mem_traceClass hT b₀)).trans
    (tsum_norm_inner_apply_le_nuclearENorm hT b₀)

/-- Additivity of `ContinuousLinearMap.operatorTrace` on trace-class endomorphisms. -/
theorem operatorTrace_add_of_mem_traceClass {S T : H →L[𝕜] H}
    (hS : S ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (S + T).operatorTrace = S.operatorTrace + T.operatorTrace :=
  operatorTrace_add
    (hasSummableDiagonalTrace_of_mem_traceClass hS (exists_hilbertBasis 𝕜 H).choose_spec.choose)
    (hasSummableDiagonalTrace_of_mem_traceClass hT (exists_hilbertBasis 𝕜 H).choose_spec.choose)

/-- **Adjoint law for the canonical operator trace.** For every endomorphism `T : H →L[𝕜] H`,
`(adjoint T).operatorTrace = star T.operatorTrace`. -/
@[simp]
theorem operatorTrace_adjoint (T : H →L[𝕜] H) :
    (adjoint T).operatorTrace = star T.operatorTrace := by
  rw [operatorTrace_def, operatorTrace_def, tsum_star]
  exact tsum_congr fun i ↦ by rw [adjoint_inner_right, RCLike.star_def, inner_conj_symm]

/-- **Rank-one trace formula.** For all `v, u : H`,
`(InnerProductSpace.rankOne 𝕜 v u).operatorTrace = ⟪u, v⟫_𝕜`. -/
@[simp]
theorem operatorTrace_rankOne (v u : H) : (rankOne 𝕜 v u).operatorTrace = ⟪u, v⟫_𝕜 := by
  let b₀ := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  rw [operatorTrace_def, show (fun i ↦ ⟪b₀ i, rankOne 𝕜 v u (b₀ i)⟫_𝕜) =
    fun i ↦ ⟪u, b₀ i⟫_𝕜 * ⟪b₀ i, v⟫_𝕜 by ext i; simp [rankOne_apply, inner_smul_right]]
  exact b₀.tsum_inner_mul_inner u v

end CanonicalTraceEndo

section RectangularRankOne

universe u w z

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {F : Type z} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **Rectangular bimodule traciality: ideal membership (left).** If `T : E →L[𝕜] F` has finite
nuclear gauge and `A : F →L[𝕜] E` is bounded, then `A ∘L T` is trace-class on a complete `E`. -/
theorem comp_left_mem_traceClass_of_nuclearENorm_lt_top [CompleteSpace E] {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) (A : F →L[𝕜] E) :
    A ∘L T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  simpa using (nuclearENorm_comp_comp_le A T (ContinuousLinearMap.id 𝕜 E)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)

/-- **Rectangular bimodule traciality: ideal membership (right).** If `T : E →L[𝕜] F` has finite
nuclear gauge and `A : F →L[𝕜] E` is bounded, then `T ∘L A` is trace-class on a complete `F`. -/
theorem comp_right_mem_traceClass_of_nuclearENorm_lt_top [CompleteSpace F] {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ∞) (A : F →L[𝕜] E) :
    T ∘L A ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge F F).finiteSubmodule := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  simpa using (nuclearENorm_comp_comp_le (ContinuousLinearMap.id 𝕜 F) T A).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hT) eNorm_lt_top)
end RectangularRankOne

section CanonicalTraceBimodule
universe u w z

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type z} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Rank-one operators between complete Hilbert spaces belong to the trace-class ideal. -/
theorem rankOne_mem_traceClass (v : F) (u : E) :
    rankOne 𝕜 v u ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule := by
  simp [TauCeti.OperatorGauge.mem_finiteSubmodule, ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top]

/-- **Hilbert–Schmidt bimodule traciality.** For any complete Hilbert spaces `E, F` and
Hilbert–Schmidt operators `X : F →L[𝕜] E` and `Y : E →L[𝕜] F`,
`(X ∘L Y).operatorTrace = (Y ∘L X).operatorTrace`. -/
theorem IsHilbertSchmidt.operatorTrace_comp_comm {X : F →L[𝕜] E} {Y : E →L[𝕜] F}
    (hX : X.IsHilbertSchmidt) (hY : Y.IsHilbertSchmidt) :
    (X ∘L Y).operatorTrace = (Y ∘L X).operatorTrace := by
  let bE := (exists_hilbertBasis 𝕜 E).choose_spec.choose
  let bF := (exists_hilbertBasis 𝕜 F).choose_spec.choose
  rw [operatorTrace_def, operatorTrace_def]
  let G : (exists_hilbertBasis 𝕜 E).choose → (exists_hilbertBasis 𝕜 F).choose → 𝕜 :=
    fun i j ↦ ⟪adjoint X (bE i), bF j⟫_𝕜 * ⟪bF j, Y (bE i)⟫_𝕜
  have hG_row_abs (i : (exists_hilbertBasis 𝕜 E).choose) : Summable fun j ↦ ‖G i j‖ := by
    simpa [G, norm_mul, bF.repr_apply_apply, norm_inner_symm (adjoint X (bE i))] using
      bF.summable_norm_inner_mul_norm (bF.repr (Y (bE i))) (adjoint X (bE i))
  have hG_row_bound (i : (exists_hilbertBasis 𝕜 E).choose) :
      (∑' j, ‖G i j‖) ≤ ‖adjoint X (bE i)‖ * ‖Y (bE i)‖ := by
    simpa [G, norm_mul, bF.repr_apply_apply, norm_inner_symm (adjoint X (bE i))] using
      bF.tsum_norm_inner_mul_norm_le (bF.repr (Y (bE i))) (adjoint X (bE i))
  have hmul_sum : Summable fun i ↦ ‖adjoint X (bE i)‖ * ‖Y (bE i)‖ := by
    let fX : ℓ²((exists_hilbertBasis 𝕜 E).choose, F) :=
      ⟨fun i ↦ adjoint X (bE i), hX.adjoint.memℓp_apply bE⟩
    let fY : ℓ²((exists_hilbertBasis 𝕜 E).choose, F) := ⟨fun i ↦ Y (bE i), hY.memℓp_apply bE⟩
    simpa [fX, fY] using lp.summable_mul (p := 2) (q := 2)
      (by simpa using Real.HolderConjugate.two_two) (lp.toNorm fX) (lp.toNorm fY)
  have hG_prod : Summable (Function.uncurry G) := .of_norm <|
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2
      ⟨hG_row_abs,
        .of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hG_row_bound hmul_sum⟩
  have h_lhs : (∑' i, ⟪bE i, (X ∘L Y) (bE i)⟫_𝕜) = ∑' i, ∑' j, G i j := by
    refine tsum_congr fun i ↦ ?_
    rw [comp_apply, ← adjoint_inner_left X (Y (bE i)) (bE i)]
    exact (bF.tsum_inner_mul_inner (adjoint X (bE i)) (Y (bE i))).symm
  have h_rhs : (∑' j, ⟪bF j, (Y ∘L X) (bF j)⟫_𝕜) = ∑' j, ∑' i, G i j := by
    refine tsum_congr fun j ↦ ?_
    rw [comp_apply, ← adjoint_inner_left Y (X (bF j)) (bF j),
      ← bE.tsum_inner_mul_inner (adjoint Y (bF j)) (X (bF j))]
    refine tsum_congr fun i ↦ ?_
    dsimp only [G]; rw [adjoint_inner_left, adjoint_inner_left, mul_comm]
  rw [h_lhs, h_rhs, hG_prod.tsum_comm]

/-- **Rectangular bimodule traciality of the canonical trace.** For any complete Hilbert spaces
`E, F`, any operator `T : E →L[𝕜] F` with `T.nuclearENorm < ∞`, and any bounded operator
`A : F →L[𝕜] E`, `(A ∘L T).operatorTrace = (T ∘L A).operatorTrace`. -/
theorem operatorTrace_comp_comm {T : E →L[𝕜] F} (hT : T.nuclearENorm < ∞) (A : F →L[𝕜] E) :
    (A ∘L T).operatorTrace = (T ∘L A).operatorTrace := by
  have hT_mem :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT_mem
  calc
    (A ∘L (adjoint S₂ ∘L S₁)).operatorTrace
        = ((A ∘L adjoint S₂) ∘L S₁).operatorTrace := by rw [comp_assoc]
    _ = (S₁ ∘L (A ∘L adjoint S₂)).operatorTrace :=
      (hS₂.adjoint.comp_left A).operatorTrace_comp_comm hS₁
    _ = ((S₁ ∘L A) ∘L adjoint S₂).operatorTrace := by rw [comp_assoc]
    _ = (adjoint S₂ ∘L (S₁ ∘L A)).operatorTrace :=
      (hS₁.comp_right A).operatorTrace_comp_comm hS₂.adjoint
    _ = ((adjoint S₂ ∘L S₁) ∘L A).operatorTrace := by rw [comp_assoc]

/-- Submodule-membership form of rectangular bimodule traciality. -/
theorem operatorTrace_comp_comm_of_mem_traceClass {T : E →L[𝕜] F}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E F).finiteSubmodule)
    (A : F →L[𝕜] E) : (A ∘L T).operatorTrace = (T ∘L A).operatorTrace := by
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hT
  exact operatorTrace_comp_comm hT A

end CanonicalTraceBimodule

end ContinuousLinearMap

namespace TauCeti

/-! ### Continuous linear trace functional and Dixmier trace separation -/
section TraceFunctional
universe u v

variable (𝕜 : Type u) [RCLike 𝕜]
  (H : Type v) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **The canonical trace as a continuous linear functional on the trace-class Banach space.**
On `((OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).Carrier`, `traceClassTraceCLM 𝕜 H`
evaluates `ContinuousLinearMap.operatorTrace` on the underlying bounded endomorphism and has
operator norm at most `1` (equal to `1` whenever `[Nontrivial H]`). -/
noncomputable def traceClassTraceCLM :
    ((OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun T := T.toContinuousLinearMap.operatorTrace
      map_add' S T := ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
        S.mem_finiteSubmodule T.mem_finiteSubmodule
      map_smul' c T := by simp }
    1 fun T ↦ by
      rw [one_mul, OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
        OperatorIdealFamily.gauge_traceClass]
      exact ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm T.mem_finiteSubmodule

variable {𝕜 H}

/-- Evaluation of `TauCeti.traceClassTraceCLM` on an element of the trace-class carrier. -/
@[simp, grind =]
theorem traceClassTraceCLM_apply
    (T : ((OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) :
    traceClassTraceCLM 𝕜 H T = T.toContinuousLinearMap.operatorTrace := (rfl)

/-- Pointwise norm bound `‖traceClassTraceCLM 𝕜 H T‖ ≤ ‖T‖` on the trace-class carrier. -/
theorem norm_traceClassTraceCLM_apply_le
    (T : ((OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier) :
    ‖traceClassTraceCLM 𝕜 H T‖ ≤ ‖T‖ := by
  rw [traceClassTraceCLM_apply, OperatorGauge.Carrier.norm_def,
    OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.gauge_traceClass]
  exact ContinuousLinearMap.norm_operatorTrace_le_nuclearENorm T.mem_finiteSubmodule

/-- The continuous linear trace functional has operator norm at most `1`. -/
theorem norm_traceClassTraceCLM_le : ‖traceClassTraceCLM 𝕜 H‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Exact dual norm of the canonical trace.** On any nontrivial Hilbert space `H`,
`‖traceClassTraceCLM 𝕜 H‖ = 1`. -/
@[simp]
theorem norm_traceClassTraceCLM [Nontrivial H] : ‖traceClassTraceCLM 𝕜 H‖ = 1 := by
  refine le_antisymm norm_traceClassTraceCLM_le ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  let u : H := ((‖x‖⁻¹ : ℝ) : 𝕜) • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.2 hx]
  let P : ((OperatorIdealFamily.traceClass.{u, v, v} 𝕜).operatorGauge H H).Carrier :=
    ⟨rankOne 𝕜 u u, ContinuousLinearMap.rankOne_mem_traceClass u u⟩
  have hP_norm : ‖P‖ = 1 := by
    rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.gauge_traceClass]
    change (rankOne 𝕜 u u).nuclearENorm.toReal = 1
    rw [ContinuousLinearMap.nuclearENorm_rankOne, ← ofReal_norm, hu, ENNReal.ofReal_one,
      mul_one, ENNReal.toReal_one]
  have hP_tr : ‖traceClassTraceCLM 𝕜 H P‖ = 1 := by
    rw [traceClassTraceCLM_apply]
    change ‖(rankOne 𝕜 u u).operatorTrace‖ = 1
    rw [ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, hu]; simp
  have hle := (traceClassTraceCLM 𝕜 H).le_opNorm P
  rwa [hP_tr, hP_norm, mul_one] at hle

end TraceFunctional
section DixmierSeparation
private theorem harmonicInvNNSeq_antitone : Antitone (fun j : ℕ ↦ ((j : ℝ≥0) + 1)⁻¹) := fun i j h ↦
  inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 h) 1)

/-- **Separation of normal and singular traces on `ℓ²(ℕ, ℂ)` (trace-class side).**
There exists a rank-one projection `P` on `ℓ²(ℕ, ℂ)` belonging to the trace-class ideal (hence
also to `L^(1,∞)`) such that `P.operatorTrace = 1` and `traceClassTraceCLM ℂ ℓ²(ℕ, ℂ)` maps `P`
to `1`, whereas `TauCeti.dixmierTrace ω P = 0` for every generalized limit `ω`. -/
theorem exists_mem_traceClass_operatorTrace_eq_one_dixmierTrace_eq_zero :
    ∃ P : ((OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).Carrier,
      P.toContinuousLinearMap ∈
        ((OperatorIdealFamily.logarithmic ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      P.toContinuousLinearMap.operatorTrace = 1 ∧
      traceClassTraceCLM ℂ ℓ^2(ℕ, ℂ) P = 1 ∧
      ∀ ω : GeneralizedLimit, dixmierTrace ω P.toContinuousLinearMap = 0 := by
  let e₀ : ℓ^2(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  let P : ((OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).Carrier :=
    ⟨rankOne ℂ e₀ e₀, ContinuousLinearMap.rankOne_mem_traceClass e₀ e₀⟩
  have htr : P.toContinuousLinearMap.operatorTrace = 1 := by
    simp [P, inner_self_eq_norm_sq_to_K, he₀]
  exact ⟨P,
    OperatorIdealFamily.finiteSubmodule_traceClass_le_logarithmic _ _ P.mem_finiteSubmodule,
    htr, htr, fun ω ↦ dixmierTrace_eq_zero_of_mem_traceClass ω P.mem_finiteSubmodule⟩

/-- **Separation of normal and singular traces on `ℓ²(ℕ, ℂ)` (logarithmic ideal side).**
There exists a bounded diagonal operator `D` on `ℓ²(ℕ, ℂ)` belonging to the logarithmic ideal
`L^(1,∞)` but not to the trace-class ideal such that `TauCeti.dixmierTrace ω D = 1` for every
generalized limit `ω`. -/
theorem exists_mem_logarithmic_notMem_traceClass_dixmierTrace_eq_one :
    ∃ D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ),
      D ∈ ((OperatorIdealFamily.logarithmic ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      D ∉ ((OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      ∀ ω : GeneralizedLimit, dixmierTrace ω D = 1 := by
  let D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
    lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ harmonicInvNNSeq_antitone)
  have hsing (j : ℕ) : D.singularValue j = ((j : ℝ≥0) + 1)⁻¹ :=
    lp.singularValue_diagonalCLM_ofAntitone harmonicInvNNSeq_antitone j
  have hlim : Tendsto D.kyFanLogMean atTop (𝓝 1) :=
    tendsto_kyFanLogMean_of_singularValue_eq hsing
  have hlog : D ∈
      ((OperatorIdealFamily.logarithmic ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule :=
    (OperatorIdealFamily.mem_finiteSubmodule_logarithmic_iff_bddAbove D).2 hlim.bddAbove_range
  have hnot_tc : D ∉
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule := by
    rw [OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff, ← NNReal.summable_coe]
    intro hs
    have hs' : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := hs.congr fun n ↦ by
      rw [hsing n]; push_cast; rw [one_div]
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1 hs')
  exact ⟨D, hlog, hnot_tc, fun ω ↦ dixmierTrace_eq_one_of_singularValue_eq ω hsing⟩

end DixmierSeparation

end TauCeti

module

public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.TemplateRepair
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Positivity

/-!
# Induced Hypergraph Removal via Ultraproduct Loeb Spaces and Template Repair

This module proves the canonical finite-vertex (`Fin n`) form of the Alon–Fischer–Krivelevich–
Szegedy (2000) / Rödl–Schacht (2009) / Austin–Tao (2010) induced `r`-uniform hypergraph removal
lemma (`induced_hypergraph_removal_fin`):

1. **Subset non-membership counting and monotonicity**: `nonMemberSubsetsFin` counts `M`-element
   subsets of `Fin n` whose `induceEmb` fails `P M`, and `nonMemberSubsetsFin_ratio_mono` proves
   by double counting that the non-member fraction is monotone non-decreasing in `M`.
2. **Forbidden-pattern vanishing on the Loeb factor (`loeb_factor_forb`)**: given a fast-growing
   sequence `Hseq n` of `r`-uniform hypergraphs with vanishing non-member subset density, the
   symmetric Loeb factor kernel `W` from `exists_hypergraph_factor` satisfies the forbidden
   subhypergraph condition `hW_forb` via `loeb_counting_lemma`.
3. **Finite template pullback and edit-distance contradiction (`induced_hypergraph_removal_fin`)**:
   applying `exists_pSafe_template` to `W`, lifting its grid cells back to finite lower-face
   colorings `c_n` via `exists_internal_ae_eq`, and repairing `Hseq n` to `P`-members `H'_n`
   yields a Loeb-measure contradiction against any uniform `ε`-far counterexample sequence.
-/

open Filter MeasureTheory Topology Finset

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

public section RemovalProof

/-! ### Non-member subset counting on `Fin n` and double-counting monotonicity -/

/-- Number of `M`-element subsets `U ⊆ Fin n` whose induced subhypergraph along
`U.orderEmbOfFin` fails `P M`. -/
noncomputable def nonMemberSubsetsFin {r n : ℕ} (H : UniformHypergraph r (Fin n))
    (P : ∀ m : ℕ, UniformHypergraph r (Fin m) → Prop) (M : ℕ) : ℕ := by
  classical
  exact #(((Finset.univ : Finset (Fin n)).powersetCard M).filter fun U ↦
    ∃ hU : #U = M, ¬ P M (induceEmb H (U.orderEmbOfFin hU).toEmbedding))

/-- Definitional unfolding of `TauCeti.UniformHypergraph.nonMemberSubsetsFin`. -/
lemma nonMemberSubsetsFin_def {r n : ℕ} (H : UniformHypergraph r (Fin n))
    (P : ∀ m : ℕ, UniformHypergraph r (Fin m) → Prop) (M : ℕ)
    [DecidablePred fun U : Finset (Fin n) ↦
      ∃ hU : #U = M, ¬ P M (induceEmb H (U.orderEmbOfFin hU).toEmbedding)] :
    nonMemberSubsetsFin H P M =
      #(((Finset.univ : Finset (Fin n)).powersetCard M).filter fun U ↦
        ∃ hU : #U = M, ¬ P M (induceEmb H (U.orderEmbOfFin hU).toEmbedding)) := by
  dsimp only [nonMemberSubsetsFin]; congr 1; ext U; simp

/-- `nonMemberSubsetsFin H P M = 0` iff every `M`-subset of `Fin n` induces a member of `P M`. -/
@[simp] lemma nonMemberSubsetsFin_eq_zero {r n : ℕ} {H : UniformHypergraph r (Fin n)}
    {P : ∀ m : ℕ, UniformHypergraph r (Fin m) → Prop} {M : ℕ} :
    nonMemberSubsetsFin H P M = 0 ↔
      ∀ (U : Finset (Fin n)) (hU : #U = M),
        P M (induceEmb H (U.orderEmbOfFin hU).toEmbedding) := by
  classical
  rw [nonMemberSubsetsFin_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [Finset.mem_powersetCard]

private lemma induceEmb_comp {r k m n : ℕ} (H : UniformHypergraph r (Fin n))
    (g : Fin m ↪ Fin n) (f : Fin k ↪ Fin m) :
    induceEmb (induceEmb H g) f = induceEmb H (f.trans g) := by
  ext e
  simp only [mem_induceEmb_edges, Finset.map_map]

private lemma exists_emb_orderEmbOfFin_of_subset {n m M : ℕ}
    {U W : Finset (Fin n)} (hUW : U ⊆ W) (hU : #U = m) (hW : #W = M) :
    ∃ f : Fin m ↪ Fin M,
      f.trans (W.orderEmbOfFin hW).toEmbedding = (U.orderEmbOfFin hU).toEmbedding := by
  have hex : ∀ i : Fin m, ∃ j : Fin M, W.orderEmbOfFin hW j = U.orderEmbOfFin hU i := fun i ↦ by
    have hmem : U.orderEmbOfFin hU i ∈ Set.range (W.orderEmbOfFin hW) := by
      rw [Finset.range_orderEmbOfFin]
      exact hUW (U.orderEmbOfFin_mem hU i)
    exact hmem
  choose f hf using hex
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    (U.orderEmbOfFin hU).injective (by rw [← hf i₁, ← hf i₂, h])
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  ext i
  exact congrArg Fin.val (hf i)

private lemma exists_perm_orderEmbOfFin_of_card {m n : ℕ} {t : Fin m → Fin n}
    (hcard : #(Finset.univ.image t) = m) :
    ∃ π : Equiv.Perm (Fin m),
      ∀ i : Fin m, t (π i) = (Finset.univ.image t).orderEmbOfFin hcard i := by
  have hex : ∀ i : Fin m,
      ∃ a : Fin m, t a = (Finset.univ.image t).orderEmbOfFin hcard i := fun i ↦ by
    have hmem := (Finset.univ.image t).orderEmbOfFin_mem hcard i
    rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
    exact ⟨a, ha⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    ((Finset.univ.image t).orderEmbOfFin hcard).injective (by rw [← hf i₁, ← hf i₂, h])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun i ↦ hf i⟩

private lemma orderEmbOfFin_cast {α : Type*} [LinearOrder α] (s : Finset α)
    {k₁ k₂ : ℕ} (h₁ : #s = k₁) (h₂ : #s = k₂) (i : Fin k₁) :
    s.orderEmbOfFin h₁ i = s.orderEmbOfFin h₂ (Fin.cast (h₁.symm.trans h₂) i) := by
  subst h₁; subst h₂; rfl

/-- Monotonicity of the non-member subset fraction in the subset size `m ≤ M ≤ n` for any
hereditary class `P`. -/
lemma nonMemberSubsetsFin_ratio_mono {r n m M : ℕ} {H : UniformHypergraph r (Fin n)}
    {P : ∀ k : ℕ, UniformHypergraph r (Fin k) → Prop}
    (hP_hered : ∀ ⦃a b : ℕ⦄ (f : Fin a ↪ Fin b) (G : UniformHypergraph r (Fin b)),
      P b G → P a (induceEmb G f))
    (hmM : m ≤ M) (hMn : M ≤ n) :
    (nonMemberSubsetsFin H P m : ℝ) / (n.choose m : ℝ) ≤
      (nonMemberSubsetsFin H P M : ℝ) / (n.choose M : ℝ) := by
  classical
  let Bad (k : ℕ) : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun U ↦
      ∃ hU : #U = k, ¬ P k (induceEmb H (U.orderEmbOfFin hU).toEmbedding)
  have hBad_card : ∀ k, nonMemberSubsetsFin H P k = #(Bad k) := fun k ↦
    nonMemberSubsetsFin_def H P k
  let Pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Bad m ×ˢ Bad M).filter fun p ↦ p.1 ⊆ p.2
  -- Lower bound: #(Bad m) * (n - m).choose (M - m) ≤ #Pairs.
  have hPairs_lo : #(Bad m) * (n - m).choose (M - m) ≤ #Pairs := by
    have hsum_eq : #Pairs = ∑ U ∈ Bad m, #((Bad M).filter fun W ↦ U ⊆ W) := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum_eq, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun U hU_mem ↦ ?_
    rcases Finset.mem_filter.mp hU_mem with ⟨hU_pow, hU_card, hnotPm⟩
    have hcard_compl : #(Finset.univ \ U) = n - m := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hU_card]
    have hpow_card : #((Finset.univ \ U).powersetCard (M - m)) = (n - m).choose (M - m) := by
      rw [Finset.card_powersetCard, hcard_compl]
    rw [← hpow_card]
    refine Finset.card_le_card_of_injOn (fun V ↦ U ∪ V) ?_ ?_
    · intro V hV
      rcases Finset.mem_powersetCard.mp hV with ⟨hV_sub, hV_card⟩
      have hdisj : Disjoint U V := Finset.disjoint_left.mpr fun v hvU hvV ↦
        (Finset.mem_sdiff.mp (hV_sub hvV)).2 hvU
      have hUW_card : #(U ∪ V) = M := by
        rw [Finset.card_union_of_disjoint hdisj, hU_card, hV_card]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hUW_card⟩, hUW_card, fun hPM ↦ ?_⟩,
        Finset.subset_union_left⟩
      obtain ⟨f, hf⟩ := exists_emb_orderEmbOfFin_of_subset Finset.subset_union_left hU_card hUW_card
      have hPm := hP_hered f _ hPM
      rw [induceEmb_comp, hf] at hPm
      exact hnotPm hPm
    · intro V₁ hV₁ V₂ hV₂ hEq
      have hdisj₁ : Disjoint U V₁ := Finset.disjoint_left.mpr fun v hvU hvV ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hV₁).1 hvV)).2 hvU
      have hdisj₂ : Disjoint U V₂ := Finset.disjoint_left.mpr fun v hvU hvV ↦
        (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hV₂).1 hvV)).2 hvU
      have h1 := Finset.union_sdiff_cancel_left hdisj₁
      have h2 := Finset.union_sdiff_cancel_left hdisj₂
      dsimp only at hEq
      rw [← h1, ← h2, hEq]
  -- Upper bound: #Pairs ≤ #(Bad M) * M.choose m.
  have hPairs_hi : #Pairs ≤ #(Bad M) * M.choose m := by
    have hsum_eq : #Pairs = ∑ W ∈ Bad M, #((Bad m).filter fun U ↦ U ⊆ W) := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [Finset.card_filter]
    rw [hsum_eq, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun W hW_mem ↦ ?_
    have hW_card : #W = M := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW_mem).1).2
    have hsub : (Bad m).filter (fun U ↦ U ⊆ W) ⊆ W.powersetCard m := fun U hU ↦ by
      rcases Finset.mem_filter.mp hU with ⟨hU_bad, hUW⟩
      have hU_card : #U = m := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU_bad).1).2
      exact Finset.mem_powersetCard.mpr ⟨hUW, hU_card⟩
    calc #((Bad m).filter fun U ↦ U ⊆ W)
        ≤ #(W.powersetCard m) := Finset.card_le_card hsub
      _ = M.choose m := by rw [Finset.card_powersetCard, hW_card]
  have hcomb : #(Bad m) * (n - m).choose (M - m) ≤ #(Bad M) * M.choose m :=
    hPairs_lo.trans hPairs_hi
  have hmul : #(Bad m) * n.choose M * (n - m).choose (M - m) ≤
      #(Bad M) * n.choose m * (n - m).choose (M - m) := by
    calc #(Bad m) * n.choose M * (n - m).choose (M - m)
        = n.choose M * (#(Bad m) * (n - m).choose (M - m)) := by ring
      _ ≤ n.choose M * (#(Bad M) * M.choose m) := Nat.mul_le_mul_left _ hcomb
      _ = #(Bad M) * (n.choose M * M.choose m) := by ring
      _ = #(Bad M) * (n.choose m * (n - m).choose (M - m)) := by rw [Nat.choose_mul hmM]
      _ = #(Bad M) * n.choose m * (n - m).choose (M - m) := by ring
  have hpos_diff : 0 < (n - m).choose (M - m) := Nat.choose_pos (by omega)
  have hnat : #(Bad m) * n.choose M ≤ #(Bad M) * n.choose m :=
    Nat.le_of_mul_le_mul_right hmul hpos_diff
  have hpos_m : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (hmM.trans hMn)
  have hpos_M : (0 : ℝ) < (n.choose M : ℝ) := by exact_mod_cast Nat.choose_pos hMn
  rw [hBad_card m, hBad_card M, div_le_div_iff₀ hpos_m hpos_M]
  exact_mod_cast hnat

/-! ### Asymptotic ratio and Loeb factor forbidden-pattern lemma -/

private lemma tendsto_descFactorial_div_pow {N : ℕ → ℕ} (hN_inf : Tendsto N atTop atTop) (r : ℕ) :
    Tendsto (fun n ↦ ((N n).descFactorial r : ℝ) / (N n : ℝ) ^ r) atTop (𝓝 1) := by
  have hfac : ∀ i : ℕ, Tendsto (fun n ↦ (1 : ℝ) - (i : ℝ) / (N n : ℝ)) atTop (𝓝 1) := fun i ↦ by
    have h0 : Tendsto (fun n ↦ (i : ℝ) / (N n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN_inf)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hprod : Tendsto (fun n ↦ ∏ i ∈ Finset.range r, ((1 : ℝ) - (i : ℝ) / (N n : ℝ)))
      atTop (𝓝 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp_rw [Finset.prod_range_succ]
      simpa only [mul_one] using ih.mul (hfac r)
  refine hprod.congr' ?_
  filter_upwards [hN_inf.eventually_ge_atTop (max 1 r)] with n hn
  have hNr : r ≤ N n := (le_max_right 1 r).trans hn
  have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast (le_max_left 1 r).trans hn
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (N n : ℝ) ^ r = ∏ _i ∈ Finset.range r, (N n : ℝ) by simp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hir : i ≤ N n := (Finset.mem_range.mp hi).le.trans hNr
  rw [Nat.cast_sub hir, sub_div, div_self hNpos.ne']

private noncomputable def orderedEdgeTuples {r n : ℕ}
    (H : UniformHypergraph r (Fin n)) : Finset (Fin r → Fin n) := by
  classical
  exact Finset.univ.filter fun t ↦ Function.Injective t ∧ Finset.univ.image t ∈ H.edges

private lemma mem_orderedEdgeTuples {r n : ℕ} {H : UniformHypergraph r (Fin n)}
    {t : Fin r → Fin n} :
    t ∈ orderedEdgeTuples H ↔ Function.Injective t ∧ Finset.univ.image t ∈ H.edges := by
  classical
  simp [orderedEdgeTuples]

private lemma loeb_factor_forb {r : ℕ} (hr : 2 ≤ r)
    {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    (hP_hered : ∀ ⦃a b : ℕ⦄ (f : Fin a ↪ Fin b) (G : UniformHypergraph r (Fin b)),
      P b G → P a (induceEmb G f))
    {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) (hN_inf : Tendsto N atTop atTop)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (Hseq : ∀ n : ℕ, UniformHypergraph r (Fin (N n)))
    (hMleN : ∀ n : ℕ, max r (8 ^ n) ≤ N n)
    (hsmall : ∀ n : ℕ,
      (nonMemberSubsetsFin (Hseq n) P (max r (8 ^ n)) : ℝ) ≤
        (1 / ((n : ℝ) + 1)) * ((N n).choose (max r (8 ^ n)) : ℝ))
    {ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ}
    (hξm : ∀ j (h1 : 1 ≤ j) (h2 : j < r), Measurable[loebMeasurableSpace hN U j] (ξ j h1 h2))
    (hξs : ∀ j (h1 : 1 ≤ j) (h2 : j < r) (π : Equiv.Perm (Fin j)) x,
      ξ j h1 h2 (x.reindex π) = ξ j h1 h2 x)
    {W : (LowerFaces r r → ℝ) → ℝ} (hW_meas : Measurable W)
    (hW_bounds : ∀ u, 0 ≤ W u ∧ W u ≤ 1)
    (hW_ce :
      let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
      W ∘ coordMap ξ r =ᵐ[loebMeasure hN hU r]
        (loebMeasure hN hU r)[(internalSet U fun n ↦ orderedEdgeTuples (Hseq n)).indicator
          (fun _ ↦ (1 : ℝ)) | lowerSigma hN U r])
    (hW_map : ∀ m : ℕ,
      let _ : MeasurableSpace (UltraTuple N U m) := loebMeasurableSpace hN U m
      Measure.map (coordMap ξ m) (loebMeasure hN hU m) = lowerMeasure m r) :
    ∀ (m : ℕ) (F : UniformHypergraph r (Fin m)), ¬ P m F →
      ∀ᵐ z ∂(lowerMeasure m r),
        ∃ (e : Finset (Fin m)) (he : #e = r),
          (e ∈ F.edges ∧ W (restrictLower e he z) = 0) ∨
          (e ∉ F.edges ∧ W (restrictLower e he z) = 1) := by
  classical
  intro m F hnotP
  by_cases hmr : m < r
  · -- Case m < r: every m-subset induces the empty hypergraph F, contradicting hsmall 1.
    exfalso
    have hF_empty : F.edges = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have hc := F.edge_card e he
      have hle : #e ≤ m := by simpa using Finset.card_le_univ e
      omega
    have hall_bad : nonMemberSubsetsFin (Hseq 1) P m = (N 1).choose m := by
      rw [nonMemberSubsetsFin_def]
      have hfilt : ((Finset.univ : Finset (Fin (N 1))).powersetCard m).filter (fun U ↦
          ∃ hU : #U = m, ¬ P m (induceEmb (Hseq 1) (U.orderEmbOfFin hU).toEmbedding)) =
          (Finset.univ : Finset (Fin (N 1))).powersetCard m := by
        refine Finset.filter_true_of_mem fun U hU ↦ ?_
        have hUc : #U = m := (Finset.mem_powersetCard.mp hU).2
        refine ⟨hUc, ?_⟩
        have hEq : induceEmb (Hseq 1) (U.orderEmbOfFin hUc).toEmbedding = F := by
          ext e; rw [hF_empty]
          refine ⟨fun he ↦ ?_, fun h ↦ absurd h (Finset.notMem_empty _)⟩
          have hc := (induceEmb (Hseq 1) (U.orderEmbOfFin hUc).toEmbedding).edge_card e he
          have hle : #e ≤ m := by simpa using Finset.card_le_univ e
          omega
        rwa [hEq]
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hmono := nonMemberSubsetsFin_ratio_mono (H := Hseq 1) hP_hered
      (by omega : m ≤ max r (8 ^ 1)) (hMleN 1)
    have hpos_m : (0 : ℝ) < ((N 1).choose m : ℝ) := by
      have hmN : m ≤ N 1 := le_trans (by omega) (hMleN 1)
      exact_mod_cast Nat.choose_pos hmN
    have hpos_M : (0 : ℝ) < ((N 1).choose (max r (8 ^ 1)) : ℝ) := by
      exact_mod_cast Nat.choose_pos (hMleN 1)
    rw [hall_bad, div_self hpos_m.ne'] at hmono
    have hle_half : (nonMemberSubsetsFin (Hseq 1) P (max r (8 ^ 1)) : ℝ) /
        ((N 1).choose (max r (8 ^ 1)) : ℝ) ≤ 1 / ((1 : ℝ) + 1) :=
      (div_le_iff₀ hpos_M).mpr (by simpa using hsmall 1)
    linarith
  · push Not at hmr
    let H_fin : ∀ n : ℕ, Finset (Fin r → Fin (N n)) := fun n ↦ orderedEdgeTuples (Hseq n)
    let H_set : Set (UltraTuple N U r) := internalSet U H_fin
    have hH_meas : MeasurableSet[loebMeasurableSpace hN U r] H_set :=
      measurableSet_internalSet hN H_fin
    let indH : UltraTuple N U r → ℝ := H_set.indicator (fun _ ↦ (1 : ℝ))
    let E_r : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard r
    have hEr : ∀ e ∈ E_r, #e = r := fun e he ↦ (Finset.mem_powersetCard.mp he).2
    let f : Finset (Fin m) → UltraTuple N U r → ℝ := fun e y ↦
      if e ∈ F.edges then indH y else 1 - indH y
    let f' : Finset (Fin m) → UltraTuple N U r → ℝ := fun e y ↦
      if e ∈ F.edges then W (coordMap ξ r y) else 1 - W (coordMap ξ r y)
    have hf : ∀ e ∈ E_r, Measurable[loebMeasurableSpace hN U r] (f e) := fun e _ ↦ by
      dsimp only [f]
      split_ifs
      · exact measurable_const.indicator hH_meas
      · exact measurable_const.sub (measurable_const.indicator hH_meas)
    have hbf : ∀ e ∈ E_r, ∀ y, |f e y| ≤ 1 := fun e _ y ↦ by
      dsimp only [f, indH]
      by_cases hy : y ∈ H_set <;> split_ifs <;> simp [hy]
    have hf' : ∀ e ∈ E_r, Measurable[lowerSigma hN U r] (f' e) := fun e _ ↦ by
      dsimp only [f']
      have hWc : Measurable[lowerSigma hN U r] (fun y ↦ W (coordMap ξ r y)) :=
        hW_meas.comp (measurable_coordMap_lowerSigma hN hξm)
      split_ifs
      · exact hWc
      · exact measurable_const.sub hWc
    have hbf' : ∀ e ∈ E_r, ∀ y, |f' e y| ≤ 1 := fun e _ y ↦ by
      dsimp only [f']
      have hb := hW_bounds (coordMap ξ r y)
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith
    have hindH_int :
        let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
        Integrable indH (loebMeasure hN hU r) := by
      let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
      let _ : IsProbabilityMeasure (loebMeasure hN hU r) :=
        isProbabilityMeasure_loebMeasure hN hU
      refine Integrable.of_bound (measurable_const.indicator hH_meas).aestronglyMeasurable 1
        (Eventually.of_forall fun y ↦ ?_)
      dsimp only [indH]
      by_cases hy : y ∈ H_set <;> simp [hy]
    have hae_ce : ∀ e ∈ E_r,
        let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
        f' e =ᵐ[loebMeasure hN hU r] (loebMeasure hN hU r)[f e | lowerSigma hN U r] := by
      intro e _
      let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
      let _ : IsProbabilityMeasure (loebMeasure hN hU r) :=
        isProbabilityMeasure_loebMeasure hN hU
      dsimp only [f, f']
      split_ifs with heF
      · exact hW_ce
      · have hsub := condExp_sub (m := lowerSigma hN U r) (μ := loebMeasure hN hU r)
          (integrable_const (1 : ℝ)) hindH_int
        have hconst : (loebMeasure hN hU r)[fun _ : UltraTuple N U r ↦ (1 : ℝ) |
            lowerSigma hN U r] = fun _ ↦ (1 : ℝ) :=
          condExp_const (lowerSigma_le_loeb hN hU r) (1 : ℝ)
        filter_upwards [hsub, hW_ce] with y hy1 hy2
        change 1 - W (coordMap ξ r y) =
          (loebMeasure hN hU r)[(fun _ : UltraTuple N U r ↦ (1 : ℝ)) - indH |
            lowerSigma hN U r] y
        rw [hy1, Pi.sub_apply, hconst]
        exact congrArg (1 - ·) hy2
    have hcount := loeb_counting_lemma hN hU E_r hEr f f' (fun _ ↦ 1) (fun _ ↦ 1)
      hf hbf hf' hbf' hae_ce (κ := Empty) (q := Empty.elim) (fun k ↦ Empty.elim k)
      (fun k ↦ Empty.elim k) (fun k ↦ Empty.elim k) (fun k ↦ Empty.elim k)
      (fun k ↦ Empty.elim k) (fun k ↦ Empty.elim k) (fun k _ ↦ Empty.elim k)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hcount
    -- Show LHS = 0 using GoodF_inj and vanishing non-member subset density.
    let GoodF_inj : ∀ n : ℕ, Finset (Fin m → Fin (N n)) := fun n ↦
      Finset.univ.filter fun t ↦
        Function.Injective t ∧
          ∀ e : {e // e ∈ E_r},
            (t ∘ e.val.orderEmbOfFin (hEr e.val e.property) ∈ H_fin n ↔ e.val ∈ F.edges)
    have hGoodF_null : loebMeasure hN hU m (internalSet U GoodF_inj) = 0 := by
      rw [loebMeasure_internalSet hN hU]
      have hcard_bd : ∀ n : ℕ, #(GoodF_inj n) ≤ nonMemberSubsetsFin (Hseq n) P m * m.factorial := by
        intro n
        let Bad_m : Finset (Finset (Fin (N n))) :=
          ((Finset.univ : Finset (Fin (N n))).powersetCard m).filter fun W ↦
            ∃ hW : #W = m, ¬ P m (induceEmb (Hseq n) (W.orderEmbOfFin hW).toEmbedding)
        rw [nonMemberSubsetsFin_def]
        have hfac : #(Bad_m) * m.factorial =
            #(Bad_m ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin m)))) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        change #(GoodF_inj n) ≤ #(Bad_m) * m.factorial
        rw [hfac]
        have hperm_of : ∀ t ∈ GoodF_inj n,
            ∃ π : Equiv.Perm (Fin m), ∃ hcard : #(Finset.univ.image t) = m,
              ∀ i : Fin m, t (π i) = (Finset.univ.image t).orderEmbOfFin hcard i := fun t ht ↦ by
          have hinj : Function.Injective t := (Finset.mem_filter.mp ht).2.1
          have hcard : #(Finset.univ.image t) = m := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          obtain ⟨π, hπ⟩ := exists_perm_orderEmbOfFin_of_card hcard
          exact ⟨π, hcard, hπ⟩
        refine Finset.card_le_card_of_injOn
          (fun t ↦ if ht : t ∈ GoodF_inj n then
              (Finset.univ.image t, (hperm_of t ht).choose)
            else (∅, Equiv.refl (Fin m))) ?_ ?_
        · intro t ht
          dsimp only
          rw [dite_eq_left (Finset.mem_coe.mp ht)]
          refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
          rcases Finset.mem_filter.mp ht with ⟨_, hinj, hmatch⟩
          have hcard : #(Finset.univ.image t) = m := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hcard, fun hPm ↦ ?_⟩
          obtain ⟨π, hπ⟩ := exists_perm_orderEmbOfFin_of_card hcard
          have hcomp_eq : (π.symm.toEmbedding).trans
              ((Finset.univ.image t).orderEmbOfFin hcard).toEmbedding = ⟨t, hinj⟩ := by
            ext i
            have h := hπ (π.symm i)
            rw [Equiv.apply_symm_apply] at h
            exact congrArg Fin.val h.symm
          have hind_eq : induceEmb (Hseq n) ⟨t, hinj⟩ = F := by
            ext e
            rw [mem_induceEmb_edges]
            by_cases he : #e = r
            · have heE : e ∈ E_r := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he⟩
              have hm := hmatch ⟨e, heE⟩
              have himg : Finset.univ.image (t ∘ e.orderEmbOfFin he) = e.map ⟨t, hinj⟩ := by
                ext v
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
                  Finset.mem_map, Function.Embedding.coeFn_mk]
                constructor
                · rintro ⟨i, rfl⟩; exact ⟨e.orderEmbOfFin he i, e.orderEmbOfFin_mem he i, rfl⟩
                · rintro ⟨a, ha, rfl⟩
                  have hmem : a ∈ Set.range (e.orderEmbOfFin he) := by
                    rw [Finset.range_orderEmbOfFin]; exact ha
                  rcases hmem with ⟨i, rfl⟩
                  exact ⟨i, rfl⟩
              have hcomp_inj : Function.Injective (t ∘ e.orderEmbOfFin he) :=
                hinj.comp (e.orderEmbOfFin he).injective
              have hmem_Hfin :
                  t ∘ e.orderEmbOfFin he ∈ H_fin n ↔ e.map ⟨t, hinj⟩ ∈ (Hseq n).edges := by
                simp only [H_fin, mem_orderedEdgeTuples, hcomp_inj, himg, true_and]
              exact hmem_Hfin.symm.trans hm
            · exact ⟨fun h ↦ absurd ((Finset.card_map _).symm.trans ((Hseq n).edge_card _ h)) he,
                fun h ↦ absurd (F.edge_card _ h) he⟩
          have hP_ind := hP_hered π.symm.toEmbedding _ hPm
          rw [induceEmb_comp, hcomp_eq, hind_eq] at hP_ind
          exact hnotP hP_ind
        · intro t₁ ht₁ t₂ ht₂ hEq
          dsimp only at hEq
          rw [dite_eq_left (Finset.mem_coe.mp ht₁), dite_eq_left (Finset.mem_coe.mp ht₂)] at hEq
          have himg_eq : Finset.univ.image t₁ = Finset.univ.image t₂ := congrArg Prod.fst hEq
          have hπ_eq : (hperm_of t₁ ht₁).choose = (hperm_of t₂ ht₂).choose :=
            congrArg Prod.snd hEq
          obtain ⟨hc₁, hspec₁⟩ := (hperm_of t₁ ht₁).choose_spec
          obtain ⟨hc₂, hspec₂⟩ := (hperm_of t₂ ht₂).choose_spec
          have hord_eq : ∀ {s₁ s₂ : Finset (Fin (N n))} (h₁ : #s₁ = m) (h₂ : #s₂ = m),
              s₁ = s₂ → ∀ i : Fin m, s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ i := by
            rintro s _ h₁ h₂ rfl i; rfl
          funext a
          let π := (hperm_of t₁ ht₁).choose
          have h1 := hspec₁ (π.symm a)
          have h2 := hspec₂ (π.symm a)
          simp only [π, Equiv.apply_symm_apply] at h1
          rw [← hπ_eq] at h2
          simp only [π, Equiv.apply_symm_apply] at h2
          rw [h1, h2]
          exact hord_eq hc₁ hc₂ himg_eq _
      have hdens_le : internalDensity N U GoodF_inj ≤ 0 := by
        rw [internalDensity_def]
        have htend0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        rw [← ultraLim_eq_of_tendsto hU htend0]
        refine ultraLim_le_ultraLim
          (Eventually.of_forall fun n ↦ by positivity)
          (Eventually.of_forall (internalDensity_stage_le_one hN GoodF_inj))
          (Eventually.of_forall fun n ↦ by positivity)
          (Eventually.of_forall fun n ↦ div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
            (by positivity)) ?_
        filter_upwards [hU (Filter.eventually_ge_atTop m)] with n hn
        have hmM : m ≤ max r (8 ^ n) := by
          have h1 : m ≤ n := hn
          have h2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
          have h3 : 2 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by omega) n
          exact (h1.trans (h2.trans h3)).trans (le_max_right r (8 ^ n))
        have hmono := nonMemberSubsetsFin_ratio_mono (H := Hseq n) hP_hered hmM (hMleN n)
        have hpos_M : (0 : ℝ) < ((N n).choose (max r (8 ^ n)) : ℝ) := by
          exact_mod_cast Nat.choose_pos (hMleN n)
        have hle_inv : (nonMemberSubsetsFin (Hseq n) P m : ℝ) / ((N n).choose m : ℝ) ≤
            1 / ((n : ℝ) + 1) :=
          hmono.trans ((div_le_iff₀ hpos_M).mpr (hsmall n))
        have hNpow_pos : (0 : ℝ) < (N n : ℝ) ^ m := pow_pos (by exact_mod_cast hN n) m
        have hchoose_pos : (0 : ℝ) < ((N n).choose m : ℝ) := by
          exact_mod_cast Nat.choose_pos (hmM.trans (hMleN n))
        have hdesc_le : ((N n).descFactorial m : ℝ) / (N n : ℝ) ^ m ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (N n).descFactorial_le_pow m) hNpow_pos.le
        have hcard_real : (#(GoodF_inj n) : ℝ) ≤
            (nonMemberSubsetsFin (Hseq n) P m : ℝ) * (m.factorial : ℝ) := by
          exact_mod_cast hcard_bd n
        have hdesc_eq : (m.factorial : ℝ) * ((N n).choose m : ℝ) = ((N n).descFactorial m : ℝ) := by
          exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (N n) m).symm
        calc (#(GoodF_inj n) : ℝ) / (N n : ℝ) ^ m
            ≤ ((nonMemberSubsetsFin (Hseq n) P m : ℝ) * (m.factorial : ℝ)) / (N n : ℝ) ^ m :=
              div_le_div_of_nonneg_right hcard_real hNpow_pos.le
          _ = ((nonMemberSubsetsFin (Hseq n) P m : ℝ) / ((N n).choose m : ℝ)) *
                (((N n).descFactorial m : ℝ) / (N n : ℝ) ^ m) := by
              rw [← hdesc_eq]; field_simp [hchoose_pos.ne', hNpow_pos.ne']
          _ ≤ (1 / ((n : ℝ) + 1)) * 1 :=
              mul_le_mul hle_inv hdesc_le (by positivity) (by positivity)
          _ = 1 / ((n : ℝ) + 1) := mul_one _
      have hdens_eq0 : internalDensity N U GoodF_inj = 0 :=
        le_antisymm hdens_le (internalDensity_nonneg hN GoodF_inj)
      rw [hdens_eq0, ENNReal.ofReal_zero]
    have hLHS_eq0 :
        ∫ x, (∏ e ∈ E_r.attach, f e.val (x.reindex (e.val.orderEmbOfFin (hEr e.val e.property))))
          ∂(loebMeasure hN hU m) = 0 := by
      let _ : MeasurableSpace (UltraTuple N U m) := loebMeasurableSpace hN U m
      have hae_inj : ∀ᵐ x ∂(loebMeasure hN hU m), Function.Injective x.coords := by
        rw [ae_iff]; exact loebMeasure_not_injective_eq_zero hN hU hN_inf m
      have hae_eq : (fun x : UltraTuple N U m ↦
          ∏ e ∈ E_r.attach, f e.val (x.reindex (e.val.orderEmbOfFin (hEr e.val e.property)))) =ᵐ[
            loebMeasure hN hU m]
          (internalSet U GoodF_inj).indicator 1 := by
        filter_upwards [hae_inj] with x hx_inj
        have hrep_inj : ∀ᶠ n in (U : Filter ℕ), Function.Injective (repTuple x n) := by
          have hpair : ∀ p : Fin m × Fin m, p.1 ≠ p.2 →
              ∀ᶠ n in (U : Filter ℕ), repTuple x n p.1 ≠ repTuple x n p.2 := fun p hp ↦ by
            have hne : x.coords p.1 ≠ x.coords p.2 := fun h ↦ hp (hx_inj h)
            have hnot : ¬ ∀ᶠ n in (U : Filter ℕ), repTuple x n p.1 = repTuple x n p.2 := by
              intro hev
              apply hne
              rw [← mkUltraVertex_repVertex (x.coords p.1),
                ← mkUltraVertex_repVertex (x.coords p.2), mkUltraVertex_eq_iff]
              exact hev
            exact Ultrafilter.eventually_not.mpr hnot
          have hall : ∀ᶠ n in (U : Filter ℕ),
              ∀ p : Fin m × Fin m, p.1 ≠ p.2 → repTuple x n p.1 ≠ repTuple x n p.2 :=
            Filter.eventually_all.mpr fun p ↦ by
              by_cases hp : p.1 ≠ p.2
              · exact (hpair p hp).mono fun n hn _ ↦ hn
              · exact Eventually.of_forall fun _ h ↦ absurd h hp
          exact hall.mono fun n hn i j hij ↦ by
            by_contra hne; exact hn (i, j) hne hij
        have hiff_mem : x ∈ internalSet U GoodF_inj ↔
            ∀ e ∈ E_r.attach,
              (x.reindex (e.val.orderEmbOfFin (hEr e.val e.property)) ∈ H_set ↔
                  e.val ∈ F.edges) := by
          rw [mem_internalSet_iff]
          have hstep : ∀ e : {e // e ∈ E_r},
              ((x.reindex (e.val.orderEmbOfFin (hEr e.val e.property)) ∈ H_set ↔ e.val ∈ F.edges) ↔
                ∀ᶠ n in (U : Filter ℕ),
                  (repTuple x n ∘ e.val.orderEmbOfFin (hEr e.val e.property) ∈ H_fin n ↔
                    e.val ∈ F.edges)) := fun e ↦ by
            have hmem : x.reindex (e.val.orderEmbOfFin (hEr e.val e.property)) ∈ H_set ↔
                ∀ᶠ n in (U : Filter ℕ),
                  repTuple x n ∘ e.val.orderEmbOfFin (hEr e.val e.property) ∈ H_fin n := Iff.rfl
            by_cases heF : e.val ∈ F.edges
            · simp only [heF, iff_true, hmem]
            · simp only [heF, iff_false, hmem, Ultrafilter.eventually_not]
          constructor
          · intro h e _
            refine (hstep e).mpr (h.mono fun n hn ↦ ?_)
            exact (Finset.mem_filter.mp hn).2.2 e
          · intro hall
            have hall_ev : ∀ᶠ n in (U : Filter ℕ), ∀ e : {e // e ∈ E_r},
                (repTuple x n ∘ e.val.orderEmbOfFin (hEr e.val e.property) ∈ H_fin n ↔
                    e.val ∈ F.edges) :=
              Filter.eventually_all.mpr fun e ↦ (hstep e).mp (hall e (Finset.mem_attach E_r e))
            exact (hrep_inj.and hall_ev).mono fun n ⟨hi, hm⟩ ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hm⟩
        by_cases hx : x ∈ internalSet U GoodF_inj
        · rw [Set.indicator_of_mem hx, Pi.one_apply]
          refine Finset.prod_eq_one fun e he ↦ ?_
          have hm := (hiff_mem.mp hx) e he
          dsimp only [f, indH]
          by_cases heF : e.val ∈ F.edges
          · simp only [heF, ↓reduceIte, Set.indicator_of_mem (hm.mpr heF)]
          · simp only [heF, ↓reduceIte, Set.indicator_of_notMem (mt hm.mp heF), sub_zero]
        · rw [Set.indicator_of_notMem hx]
          have hnot := mt hiff_mem.mpr hx
          push Not at hnot
          rcases hnot with ⟨e, he, hne⟩
          refine Finset.prod_eq_zero he ?_
          dsimp only [f, indH]
          by_cases heF : e.val ∈ F.edges
          · have hnotH : x.reindex (e.val.orderEmbOfFin (hEr e.val e.property)) ∉ H_set := by
              rcases hne with ⟨_, h⟩ | ⟨h, _⟩
              · exact absurd heF h
              · exact h
            simp only [heF, ↓reduceIte, Set.indicator_of_notMem hnotH]
          · have hH : x.reindex (e.val.orderEmbOfFin (hEr e.val e.property)) ∈ H_set := by
              rcases hne with ⟨h, _⟩ | ⟨_, h⟩
              · exact h
              · exact absurd h heF
            simp only [heF, ↓reduceIte, Set.indicator_of_mem hH, sub_self]
      rw [integral_congr_ae hae_eq, integral_indicator_one (measurableSet_internalSet hN GoodF_inj)]
      simp [Measure.real, hGoodF_null]
    -- Rewrite RHS via pushforward to lowerMeasure m r and deduce G = 0 a.e.
    let G : (LowerFaces m r → ℝ) → ℝ := fun z ↦
      ∏ e ∈ E_r.attach,
        if e.val ∈ F.edges then W (restrictLower e.val (hEr e.val e.property) z)
        else 1 - W (restrictLower e.val (hEr e.val e.property) z)
    have hG_meas : Measurable G := by
      refine Finset.measurable_prod E_r.attach fun e _ ↦ ?_
      have hres : Measurable (restrictLower (α := ℝ) e.val (hEr e.val e.property)) :=
        measurable_pi_iff.mpr fun S ↦ by
          simpa only [restrictLower_apply] using
            measurable_pi_apply
              (⟨S.val.map (e.val.orderEmbOfFin (hEr e.val e.property)).toEmbedding,
                by rw [Finset.card_map]; exact S.property⟩ : LowerFaces m r)
      split_ifs
      · exact hW_meas.comp hres
      · exact measurable_const.sub (hW_meas.comp hres)
    have hG_bounds : ∀ z, 0 ≤ G z ∧ G z ≤ 1 := fun z ↦
      Finset.prod_induction _ (fun a : ℝ ↦ 0 ≤ a ∧ a ≤ 1)
        (fun _ _ ha hb ↦
          ⟨mul_nonneg ha.1 hb.1, (mul_le_mul_of_nonneg_left hb.2 ha.1).trans (by linarith)⟩)
        ⟨zero_le_one, le_rfl⟩
        (fun e _ ↦ by
          have hb := hW_bounds (restrictLower e.val (hEr e.val e.property) z)
          split_ifs <;> exact ⟨by linarith, by linarith⟩)
    have hG_int0 : ∫ z, G z ∂(lowerMeasure m r) = 0 := by
      let _ : MeasurableSpace (UltraTuple N U m) := loebMeasurableSpace hN U m
      rw [← hW_map m, integral_map (measurable_coordMap_loeb hN hU hξm m).aemeasurable
        hG_meas.aestronglyMeasurable]
      have hfun : (fun x : UltraTuple N U m ↦ G (coordMap ξ m x)) =
          fun x ↦ ∏ e ∈ E_r.attach, f' e.val (x.reindex (e.val.orderEmbOfFin
              (hEr e.val e.property))) := by
        funext x
        dsimp only [G, f']
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [coordMap_reindex_orderEmb hξs e.val (hEr e.val e.property) x]
      rw [hfun, ← hcount, hLHS_eq0]
    have hG_int : Integrable G (lowerMeasure m r) := by
      let _ : IsProbabilityMeasure (lowerMeasure m r) := isProbabilityMeasure_lowerMeasure m r
      exact Integrable.of_bound hG_meas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_bounds z).1]; exact (hG_bounds z).2)
    have hG_ae0 : G =ᵐ[lowerMeasure m r] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z ↦ (hG_bounds z).1) hG_int).mp
        hG_int0
    filter_upwards [hG_ae0] with z hz
    rcases Finset.prod_eq_zero_iff.mp hz with ⟨e, _, he0⟩
    refine ⟨e.val, hEr e.val e.property, ?_⟩
    by_cases heF : e.val ∈ F.edges
    · simp only [heF, ↓reduceIte] at he0
      exact Or.inl ⟨heF, he0⟩
    · simp only [heF, ↓reduceIte] at he0
      exact Or.inr ⟨heF, by linarith⟩

/-! ### Zero-one conditional expectation support and finite pullback -/

private lemma loeb_condExp_zero_one_null {N : ℕ → ℕ} {U : Ultrafilter ℕ} {r : ℕ}
    (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {H_set : Set (UltraTuple N U r)}
    (hH_meas : MeasurableSet[loebMeasurableSpace hN U r] H_set)
    {ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ}
    (hξm : ∀ j (h1 : 1 ≤ j) (h2 : j < r), Measurable[loebMeasurableSpace hN U j] (ξ j h1 h2))
    {W : (LowerFaces r r → ℝ) → ℝ} (hW_meas : Measurable W)
    (hW_ce :
      let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
      W ∘ coordMap ξ r =ᵐ[loebMeasure hN hU r]
        (loebMeasure hN hU r)[H_set.indicator (fun _ ↦ (1 : ℝ)) | lowerSigma hN U r]) :
    loebMeasure hN hU r (H_set ∩ {x | W (coordMap ξ r x) = 0}) = 0 ∧
    loebMeasure hN hU r (H_setᶜ ∩ {x | W (coordMap ξ r x) = 1}) = 0 := by
  let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
  let μ := loebMeasure hN hU r
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_loebMeasure hN hU
  let indH : UltraTuple N U r → ℝ := H_set.indicator (fun _ ↦ (1 : ℝ))
  have hindH_int : Integrable indH μ :=
    Integrable.of_bound (measurable_const.indicator hH_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        dsimp only [indH]; by_cases hx : x ∈ H_set <;> simp [hx])
  have hWc_low : Measurable[lowerSigma hN U r] (fun x ↦ W (coordMap ξ r x)) :=
    hW_meas.comp (measurable_coordMap_lowerSigma hN hξm)
  constructor
  · let B₀ : Set (UltraTuple N U r) := {x | W (coordMap ξ r x) = 0}
    have hB₀_low : MeasurableSet[lowerSigma hN U r] B₀ := hWc_low (measurableSet_singleton 0)
    have hB₀_loeb : MeasurableSet B₀ := lowerSigma_le_loeb hN hU r _ hB₀_low
    have hI : ∫ x in B₀, indH x ∂μ = 0 := by
      rw [← setIntegral_condExp (lowerSigma_le_loeb hN hU r) hindH_int hB₀_low]
      have hcongr : ∫ x in B₀, μ[indH | lowerSigma hN U r] x ∂μ =
          ∫ x in B₀, (0 : ℝ) ∂μ := by
        refine setIntegral_congr_ae hB₀_loeb ?_
        filter_upwards [hW_ce] with x hx hxB
        exact hx.symm.trans hxB
      rw [hcongr, integral_zero]
    have hI_meas : ∫ x in B₀, indH x ∂μ = (μ (H_set ∩ B₀)).toReal := by
      rw [← integral_indicator hB₀_loeb]
      have hind_eq : B₀.indicator indH = (H_set ∩ B₀).indicator 1 := by
        funext x
        dsimp only [indH]
        by_cases hxH : x ∈ H_set <;> by_cases hxB : x ∈ B₀ <;> simp [hxH, hxB]
      rw [hind_eq, integral_indicator_one (hH_meas.inter hB₀_loeb)]
      simp [Measure.real]
    have htoReal0 : (μ (H_set ∩ B₀)).toReal = 0 := hI_meas.symm.trans hI
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (loebMeasure_ne_top hN hU _)
  · let B₁ : Set (UltraTuple N U r) := {x | W (coordMap ξ r x) = 1}
    have hB₁_low : MeasurableSet[lowerSigma hN U r] B₁ := hWc_low (measurableSet_singleton 1)
    have hB₁_loeb : MeasurableSet B₁ := lowerSigma_le_loeb hN hU r _ hB₁_low
    have hI : ∫ x in B₁, (1 - indH x) ∂μ = 0 := by
      rw [integral_sub (integrable_const (1 : ℝ)).integrableOn hindH_int.integrableOn,
        ← setIntegral_condExp (lowerSigma_le_loeb hN hU r) hindH_int hB₁_low]
      have hcongr : ∫ x in B₁, μ[indH | lowerSigma hN U r] x ∂μ =
          ∫ x in B₁, (1 : ℝ) ∂μ := by
        refine setIntegral_congr_ae hB₁_loeb ?_
        filter_upwards [hW_ce] with x hx hxB
        exact hx.symm.trans hxB
      rw [hcongr, sub_self]
    have hI_meas : ∫ x in B₁, (1 - indH x) ∂μ = (μ (H_setᶜ ∩ B₁)).toReal := by
      rw [← integral_indicator hB₁_loeb]
      have hind_eq : B₁.indicator (fun x ↦ 1 - indH x) = (H_setᶜ ∩ B₁).indicator 1 := by
        funext x
        dsimp only [indH]
        by_cases hxH : x ∈ H_set <;> by_cases hxB : x ∈ B₁ <;> simp [hxH, hxB]
      rw [hind_eq, integral_indicator_one (hH_meas.compl.inter hB₁_loeb)]
      simp [Measure.real]
    have htoReal0 : (μ (H_setᶜ ∩ B₁)).toReal = 0 := hI_meas.symm.trans hI
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal0 |>.resolve_right (loebMeasure_ne_top hN hU _)

private lemma card_diffTuples_eq_factorial_mul_editDist {r n : ℕ}
    (H H' : UniformHypergraph r (Fin n)) :
    #(Finset.univ.filter fun t : Fin r → Fin n ↦
        Function.Injective t ∧ Finset.univ.image t ∈ symmDiff H.edges H'.edges) =
      r.factorial * H.editDist H' := by
  classical
  let Diff := symmDiff H.edges H'.edges
  have hcard_e : ∀ e ∈ Diff, #e = r := fun e he ↦ by
    rcases Finset.mem_symmDiff.mp he with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact H.edge_card e h1
    · exact H'.edge_card e h2
  rw [editDist_def, mul_comm]
  have hprod : #Diff * r.factorial = #(Diff ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin r)))) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hprod]
  symm
  refine Finset.card_bij
    (fun (p : Finset (Fin n) × Equiv.Perm (Fin r)) hp ↦
      fun i : Fin r ↦ p.1.orderEmbOfFin (hcard_e p.1 (Finset.mem_product.mp hp).1) (p.2 i))
    ?_ ?_ ?_
  · intro ⟨e, π⟩ hp
    have he : e ∈ Diff := (Finset.mem_product.mp hp).1
    have hce : #e = r := hcard_e e he
    have hinj : Function.Injective (fun i : Fin r ↦ e.orderEmbOfFin hce (π i)) :=
      (e.orderEmbOfFin hce).injective.comp π.injective
    have himg : Finset.univ.image (fun i : Fin r ↦ e.orderEmbOfFin hce (π i)) = e := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact e.orderEmbOfFin_mem hce (π i)
      · intro hv
        have hmem : v ∈ Set.range (e.orderEmbOfFin hce) := by
          rw [Finset.range_orderEmbOfFin]; exact hv
        rcases hmem with ⟨j, rfl⟩
        exact ⟨π.symm j, by simp⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, himg.symm ▸ he⟩
  · intro ⟨e₁, π₁⟩ hp₁ ⟨e₂, π₂⟩ hp₂ hEq
    have he₁ : e₁ ∈ Diff := (Finset.mem_product.mp hp₁).1
    have he₂ : e₂ ∈ Diff := (Finset.mem_product.mp hp₂).1
    have hc₁ : #e₁ = r := hcard_e e₁ he₁
    have hc₂ : #e₂ = r := hcard_e e₂ he₂
    have himg_of : ∀ (e : Finset (Fin n)) (hc : #e = r) (π : Equiv.Perm (Fin r)),
        Finset.univ.image (fun i : Fin r ↦ e.orderEmbOfFin hc (π i)) = e := fun e hc π ↦ by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact e.orderEmbOfFin_mem hc (π i)
      · intro hv
        have hmem : v ∈ Set.range (e.orderEmbOfFin hc) := by
          rw [Finset.range_orderEmbOfFin]; exact hv
        rcases hmem with ⟨j, rfl⟩
        exact ⟨π.symm j, by simp⟩
    have he_eq : e₁ = e₂ := by
      rw [← himg_of e₁ hc₁ π₁, ← himg_of e₂ hc₂ π₂, hEq]
    subst he_eq
    refine Prod.ext rfl (Equiv.ext fun i ↦ ?_)
    exact (e₁.orderEmbOfFin hc₁).injective (congrFun hEq i)
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨_, hinj, himg_mem⟩
    have hce : #(Finset.univ.image t) = r := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨π, hπ⟩ := exists_perm_orderEmbOfFin_of_card hce
    refine ⟨(Finset.univ.image t, π.symm),
      Finset.mem_product.mpr ⟨himg_mem, Finset.mem_univ _⟩, ?_⟩
    funext i
    have h1 := hπ (π.symm i)
    simpa only [Equiv.apply_symm_apply] using h1.symm

private lemma loeb_template_contradiction {r : ℕ}
    {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    {ε : ℝ} (hε : 0 < ε)
    {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) (hN_inf : Tendsto N atTop atTop)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (Hseq : ∀ n : ℕ, UniformHypergraph r (Fin (N n)))
    (hfar : ∀ n : ℕ, ∀ H' : UniformHypergraph r (Fin (N n)),
      P (N n) H' → ε * ((N n).choose r : ℝ) < ((Hseq n).editDist H' : ℝ))
    {ξ : ∀ j : ℕ, 1 ≤ j → j < r → UltraTuple N U j → ℝ}
    (hξm : ∀ j (h1 : 1 ≤ j) (h2 : j < r), Measurable[loebMeasurableSpace hN U j] (ξ j h1 h2))
    (hξs : ∀ j (h1 : 1 ≤ j) (h2 : j < r) (π : Equiv.Perm (Fin j)) x,
      ξ j h1 h2 (x.reindex π) = ξ j h1 h2 x)
    {W : (LowerFaces r r → ℝ) → ℝ} (hW_meas : Measurable W)
    (hW_ce :
      let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
      W ∘ coordMap ξ r =ᵐ[loebMeasure hN hU r]
        (loebMeasure hN hU r)[(internalSet U fun n ↦ orderedEdgeTuples (Hseq n)).indicator
          (fun _ ↦ (1 : ℝ)) | lowerSigma hN U r])
    (hW_map_r :
      let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
      Measure.map (coordMap ξ r) (loebMeasure hN hU r) = lowerMeasure r r)
    {k : ℕ} (hk : 0 < k) {T : Template r k}
    (hT_safe : IsPSafe P T)
    (hT_sym : ∀ (π : Equiv.Perm (Fin r)) (p : LowerFaces r r → Fin k),
      IsFaceInj p → T (reindexLower π p) = T p)
    (hT_bad : lowerMeasure r r
      {u | ¬ IsFaceInj (gridMap hk u) ∨ T (gridMap hk u) ≠ kernelClass W u} <
        ENNReal.ofReal (ε / 2)) : False := by
  classical
  let H_fin : ∀ n : ℕ, Finset (Fin r → Fin (N n)) := fun n ↦ orderedEdgeTuples (Hseq n)
  let H_set : Set (UltraTuple N U r) := internalSet U H_fin
  have hH_meas : MeasurableSet[loebMeasurableSpace hN U r] H_set :=
    measurableSet_internalSet hN H_fin
  -- Pull back grid cells of ξ j to internal sets A j a.
  have hA_exists : ∀ (j : ℕ) (a : Fin k), ∃ A_ja : ∀ n : ℕ, Finset (Fin j → Fin (N n)),
      ∀ (h1 : 1 ≤ j) (h2 : j < r),
        loebMeasure hN hU j
          (symmDiff {y : UltraTuple N U j | gridCell k hk (ξ j h1 h2 y) = a}
            (internalSet U A_ja)) = 0 := fun j a ↦ by
    by_cases hj : 1 ≤ j ∧ j < r
    · have hset : {y : UltraTuple N U j | gridCell k hk (ξ j hj.1 hj.2 y) = a} =
          ξ j hj.1 hj.2 ⁻¹' (gridCell k hk ⁻¹' {a}) := by ext y; simp
      have hmeas_S : MeasurableSet[loebMeasurableSpace hN U j]
          {y : UltraTuple N U j | gridCell k hk (ξ j hj.1 hj.2 y) = a} := by
        rw [hset]
        exact (hξm j hj.1 hj.2) (measurable_gridCell k hk (measurableSet_singleton a))
      obtain ⟨A_ja, hnull⟩ := exists_internal_ae_eq hN hU hmeas_S
      exact ⟨A_ja, fun _ _ ↦ hnull⟩
    · exact ⟨fun _ ↦ ∅, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hj⟩
  choose A hA_null using hA_exists
  -- Define finite lower-face colorings c_n and repaired hypergraphs H'_n.
  let c_n (n : ℕ) (F : LowerFaces (N n) r) : Fin k :=
    if h : ∃ a : Fin k, (fun i : Fin #F.val ↦ F.val.orderEmbOfFin rfl i) ∈ A #F.val a n then
        h.choose
    else ⟨0, hk⟩
  have hc_n_eq : ∀ (n : ℕ) (F : LowerFaces (N n) r) (a₀ : Fin k),
      (∀ a : Fin k, ((fun i : Fin #F.val ↦ F.val.orderEmbOfFin rfl i) ∈ A #F.val a n ↔ a = a₀)) →
      c_n n F = a₀ := fun n F a₀ huniq ↦ by
    have hex : ∃ a : Fin k, (fun i : Fin #F.val ↦ F.val.orderEmbOfFin rfl i) ∈ A #F.val a n :=
      ⟨a₀, (huniq a₀).mpr rfl⟩
    dsimp only [c_n]
    rw [dite_eq_left hex]
    exact (huniq _).mp hex.choose_spec
  have hmem_A_cast : ∀ {n j₁ j₂ : ℕ} (hj : j₁ = j₂) (a : Fin k)
      (f₁ : Fin j₁ → Fin (N n)) (f₂ : Fin j₂ → Fin (N n)),
      (∀ i : Fin j₁, f₁ i = f₂ (Fin.cast hj i)) →
      (f₁ ∈ A j₁ a n ↔ f₂ ∈ A j₂ a n) := by
    intro n j₁ j₂ hj a f₁ f₂ hEq
    subst hj
    have hfun : f₁ = f₂ := funext hEq
    rw [hfun]
  let H'_n (n : ℕ) : UniformHypergraph r (Fin (N n)) :=
    { edges := ((Finset.univ : Finset (Fin (N n))).powersetCard r).filter fun e ↦
        ∃ he : #e = r,
          T (restrictLower e he (c_n n)) = 1 ∨
          (T (restrictLower e he (c_n n)) = 2 ∧ e ∈ (Hseq n).edges)
      edge_card := fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2 }
  have hmem_H' : ∀ (n : ℕ) (e : Finset (Fin (N n))) (he : #e = r),
      e ∈ (H'_n n).edges ↔
        T (restrictLower e he (c_n n)) = 1 ∨
        (T (restrictLower e he (c_n n)) = 2 ∧ e ∈ (Hseq n).edges) := fun n e he ↦ by
    change e ∈ (((Finset.univ : Finset (Fin (N n))).powersetCard r).filter _) ↔ _
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨⟨Finset.subset_univ _, he⟩, he, h⟩⟩
  have hConf : ∀ n : ℕ, ConformsTo T (c_n n) (H'_n n) := fun n ↦
    conformsTo_iff.mpr fun e he ↦ by
      rw [hmem_H' n e he]
      refine ⟨fun h0 h ↦ ?_, fun h1 ↦ Or.inl h1⟩
      rcases h with h1 | ⟨h2, _⟩
      · rw [h0] at h1; exact absurd h1 (by decide)
      · rw [h0] at h2; exact absurd h2 (by decide)
  have hP_H' : ∀ n : ℕ, P (N n) (H'_n n) := fun n ↦
    (isPSafe_iff.mp hT_safe) (N n) (c_n n) (H'_n n) (hConf n)
  -- Lower bound on the Loeb measure of edit-distance tuples Diff_fin.
  let Diff_fin : ∀ n : ℕ, Finset (Fin r → Fin (N n)) := fun n ↦
    Finset.univ.filter fun t ↦
      Function.Injective t ∧ Finset.univ.image t ∈ symmDiff (Hseq n).edges (H'_n n).edges
  have hDiff_ge : ENNReal.ofReal ε ≤ loebMeasure hN hU r (internalSet U Diff_fin) := by
    rw [loebMeasure_internalSet hN hU]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [internalDensity_def]
    have htend_eps : Tendsto
        (fun n ↦ ε * (((N n).descFactorial r : ℝ) / (N n : ℝ) ^ r)) atTop (𝓝 ε) := by
      simpa only [mul_one] using
        tendsto_const_nhds.mul (tendsto_descFactorial_div_pow hN_inf r)
    rw [← ultraLim_eq_of_tendsto hU htend_eps]
    refine ultraLim_le_ultraLim (M := max 1 ε)
      (Eventually.of_forall fun n ↦ by positivity)
      (Eventually.of_forall fun n ↦ by
        have h1 : ((N n).descFactorial r : ℝ) / (N n : ℝ) ^ r ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (N n).descFactorial_le_pow r) (by positivity)
        calc ε * (((N n).descFactorial r : ℝ) / (N n : ℝ) ^ r)
            ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε.le
          _ ≤ max 1 ε := by rw [mul_one]; exact le_max_right 1 ε)
      (Eventually.of_forall fun n ↦ by positivity)
      (Eventually.of_forall fun n ↦
        (internalDensity_stage_le_one hN Diff_fin n).trans (le_max_left 1 ε))
      (Eventually.of_forall fun n ↦ ?_)
    have hfar_n := hfar n (H'_n n) (hP_H' n)
    have hcard_eq : (#(Diff_fin n) : ℝ) = (r.factorial : ℝ) * ((Hseq n).editDist (H'_n n) : ℝ) := by
      exact_mod_cast card_diffTuples_eq_factorial_mul_editDist (Hseq n) (H'_n n)
    have hdesc_eq : (r.factorial : ℝ) * ((N n).choose r : ℝ) = ((N n).descFactorial r : ℝ) := by
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (N n) r).symm
    have hNpow_pos : (0 : ℝ) < (N n : ℝ) ^ r := pow_pos (by exact_mod_cast hN n) r
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    rw [hcard_eq]
    have hmul_le : ε * ((N n).descFactorial r : ℝ) ≤
        (r.factorial : ℝ) * ((Hseq n).editDist (H'_n n) : ℝ) := by
      rw [← hdesc_eq]
      nlinarith
    calc ε * (((N n).descFactorial r : ℝ) / (N n : ℝ) ^ r)
        = (ε * ((N n).descFactorial r : ℝ)) / (N n : ℝ) ^ r := by ring
      _ ≤ ((r.factorial : ℝ) * ((Hseq n).editDist (H'_n n) : ℝ)) / (N n : ℝ) ^ r :=
          div_le_div_of_nonneg_right hmul_le hNpow_pos.le
  -- Upper bound on loebMeasure (internalSet U Diff_fin) < ENNReal.ofReal (ε / 2).
  let BadT : Set (LowerFaces r r → ℝ) :=
    {u | ¬ IsFaceInj (gridMap hk u) ∨ T (gridMap hk u) ≠ kernelClass W u}
  let Null1 : Set (UltraTuple N U r) := {x | ¬ Function.Injective x.coords}
  let Null2 : Set (UltraTuple N U r) :=
    ⋃ (π : Equiv.Perm (Fin r)) (S : LowerFaces r r) (a : Fin k),
      UltraTuple.reindex (π ∘ S.val.orderEmbOfFin rfl) ⁻¹'
        symmDiff {y : UltraTuple N U #S.val | gridCell k hk
            (ξ #S.val S.property.1 S.property.2 y) = a}
          (internalSet U (A #S.val a))
  let Null3 : Set (UltraTuple N U r) :=
    (H_set ∩ {x | W (coordMap ξ r x) = 0}) ∪ (H_setᶜ ∩ {x | W (coordMap ξ r x) = 1})
  have hNull1 : loebMeasure hN hU r Null1 = 0 :=
    loebMeasure_not_injective_eq_zero hN hU hN_inf r
  have hNull2 : loebMeasure hN hU r Null2 = 0 := by
    let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
    refine measure_iUnion_null fun π ↦ measure_iUnion_null fun S ↦ measure_iUnion_null fun a ↦ ?_
    have hφ_inj : Function.Injective (π ∘ S.val.orderEmbOfFin rfl) :=
      π.injective.comp (S.val.orderEmbOfFin rfl).injective
    have hle := loebMeasure_preimage_reindex_le hN hU hφ_inj
      (symmDiff {y : UltraTuple N U #S.val | gridCell k hk
          (ξ #S.val S.property.1 S.property.2 y) = a}
        (internalSet U (A #S.val a)))
    exact le_antisymm (hle.trans_eq (hA_null #S.val a S.property.1 S.property.2)) zero_le
  have hNull3 : loebMeasure hN hU r Null3 = 0 := by
    let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
    have ⟨h0, h1⟩ := loeb_condExp_zero_one_null hN hU hH_meas hξm hW_meas hW_ce
    exact measure_union_null h0 h1
  have hDiff_sub : internalSet U Diff_fin ⊆
      (coordMap ξ r ⁻¹' BadT) ∪ (Null1 ∪ (Null2 ∪ Null3)) := by
    intro x hx_diff
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, not_or] at hnot
    rcases hnot with ⟨hx_goodT, _hx_not1, hx_not2, hx_not3⟩
    have hx_fi : IsFaceInj (gridMap hk (coordMap ξ r x)) := by
      by_contra h; exact hx_goodT (Or.inl h)
    have hx_Teq : T (gridMap hk (coordMap ξ r x)) = kernelClass W (coordMap ξ r x) := by
      by_contra h; exact hx_goodT (Or.inr h)
    have hx_grid : ∀ (π : Equiv.Perm (Fin r)) (S : LowerFaces r r) (a : Fin k),
        gridCell k hk (ξ #S.val S.property.1 S.property.2 (x.reindex
            (π ∘ S.val.orderEmbOfFin rfl))) = a ↔
          x.reindex (π ∘ S.val.orderEmbOfFin rfl) ∈ internalSet U (A #S.val a) := by
      intro π S a
      have hnsd : x.reindex (π ∘ S.val.orderEmbOfFin rfl) ∉
          symmDiff {y : UltraTuple N U #S.val | gridCell k hk
              (ξ #S.val S.property.1 S.property.2 y) = a}
            (internalSet U (A #S.val a)) := fun hmem ↦
        hx_not2 (Set.mem_iUnion.mpr ⟨π, Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨a, hmem⟩⟩⟩)
      simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, not_or, not_and, not_not] at hnsd
      exact ⟨hnsd.1, hnsd.2⟩
    have hx_0 : ¬ (x ∈ H_set ∧ W (coordMap ξ r x) = 0) := fun h ↦ hx_not3 (Or.inl h)
    have hx_1 : ¬ (x ∉ H_set ∧ W (coordMap ξ r x) = 1) := fun h ↦ hx_not3 (Or.inr h)
    -- Extract a single sorting permutation π₀ occurring along the ultrafilter U.
    have hex_perm : ∀ᶠ n in (U : Filter ℕ), ∃ π : Equiv.Perm (Fin r),
        ∃ he : #(Finset.univ.image (repTuple x n)) = r,
          ∀ i : Fin r, repTuple x n (π i) = (Finset.univ.image (repTuple x n)).orderEmbOfFin he i :=
      (mem_internalSet_iff.mp hx_diff).mono fun n hn ↦ by
        have hinj : Function.Injective (repTuple x n) := (Finset.mem_filter.mp hn).2.1
        have hce : #(Finset.univ.image (repTuple x n)) = r := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        obtain ⟨π, hπ⟩ := exists_perm_orderEmbOfFin_of_card hce
        exact ⟨π, hce, hπ⟩
    obtain ⟨π₀, hπ₀⟩ := Ultrafilter.eventually_exists_iff.mp hex_perm
    -- Pull back all lower-face grid cells along π₀ simultaneously along U.
    have hgrid_ev : ∀ᶠ n in (U : Filter ℕ), ∀ (S : LowerFaces r r) (a : Fin k),
        ((fun i : Fin #S.val ↦ repTuple x n (π₀ (S.val.orderEmbOfFin rfl i))) ∈ A #S.val a n ↔
          a = gridMap hk (coordMap ξ r (x.reindex π₀)) S) := by
      refine Filter.eventually_all.mpr fun S ↦ Filter.eventually_all.mpr fun a ↦ ?_
      have hg := hx_grid π₀ S a
      have hLHS_eq : gridCell k hk (ξ #S.val S.property.1 S.property.2 (x.reindex
          (π₀ ∘ S.val.orderEmbOfFin rfl))) =
          gridMap hk (coordMap ξ r (x.reindex π₀)) S := by
        rw [gridMap_apply, coordMap_apply]; rfl
      rw [hLHS_eq, mem_internalSet_iff] at hg
      have hrep_eq : ∀ n, repTuple (x.reindex (π₀ ∘ S.val.orderEmbOfFin rfl)) n =
          fun i : Fin #S.val ↦ repTuple x n (π₀ (S.val.orderEmbOfFin rfl i)) := fun _ ↦ rfl
      simp only [hrep_eq] at hg
      by_cases ha : a = gridMap hk (coordMap ξ r (x.reindex π₀)) S
      · subst ha; simp only [iff_true]; exact hg.mp rfl
      · simp only [ha, iff_false]
        exact Ultrafilter.eventually_not.mpr fun hev ↦ ha (hg.mpr hev).symm
    -- Helper: at any witness stage n satisfying hx_diff, hπ₀, and hgrid_ev, compute T.
    have hstage_T : ∀ n, repTuple x n ∈ Diff_fin n →
        (∃ he : #(Finset.univ.image (repTuple x n)) = r,
          ∀ i : Fin r, repTuple x n (π₀ i) =
            (Finset.univ.image (repTuple x n)).orderEmbOfFin he i) →
        (∀ (S : LowerFaces r r) (a : Fin k),
          ((fun i : Fin #S.val ↦ repTuple x n (π₀ (S.val.orderEmbOfFin rfl i))) ∈ A #S.val a n ↔
            a = gridMap hk (coordMap ξ r (x.reindex π₀)) S)) →
        ∃ he : #(Finset.univ.image (repTuple x n)) = r,
          T (restrictLower (Finset.univ.image (repTuple x n)) he (c_n n)) =
            kernelClass W (coordMap ξ r x) := by
      intro n _ ⟨he, hord⟩ hgr
      refine ⟨he, ?_⟩
      let e := Finset.univ.image (repTuple x n)
      have hres_eq : restrictLower e he (c_n n) =
          reindexLower π₀ (gridMap hk (coordMap ξ r x)) := by
        have hgm_re : gridMap hk (coordMap ξ r (x.reindex π₀)) =
            reindexLower π₀ (gridMap hk (coordMap ξ r x)) := by
          rw [coordMap_reindex_perm hξs π₀ x]
          funext S
          rw [gridMap_apply, reindexLower_apply, reindexLower_apply, gridMap_apply]
        rw [← hgm_re]
        funext S
        rw [restrictLower_apply]
        let Fface : LowerFaces (N n) r :=
          ⟨S.val.map (e.orderEmbOfFin he).toEmbedding, by rw [Finset.card_map]; exact S.property⟩
        refine hc_n_eq n Fface _ fun a ↦ ?_
        have hcard : #Fface.val = #S.val := Finset.card_map _
        have hcomp := orderEmbOfFin_map_orderEmb (rfl : #S.val = #S.val) (e.orderEmbOfFin he)
        have hcast_eq : ∀ i : Fin #Fface.val,
            Fface.val.orderEmbOfFin rfl i =
              repTuple x n (π₀ (S.val.orderEmbOfFin rfl (Fin.cast hcard i))) := fun i ↦ by
          rw [orderEmbOfFin_cast Fface.val rfl hcard i]
          change (S.val.map (e.orderEmbOfFin he).toEmbedding).orderEmbOfFin hcard
            (Fin.cast hcard i) = _
          rw [hcomp]
          exact (hord _).symm
        exact (hmem_A_cast hcard a _ _ hcast_eq).trans (hgr S a)
      rw [hres_eq, hT_sym π₀ _ hx_fi, hx_Teq]
    -- Split on the 3 values of kernelClass W (coordMap ξ r x) : Fin 3.
    have hval_lt := (kernelClass W (coordMap ξ r x)).isLt
    by_cases hc0 : kernelClass W (coordMap ξ r x) = 0
    · have hW0 : W (coordMap ξ r x) = 0 := kernelClass_eq_zero_iff.mp hc0
      have hx_notH : x ∉ H_set := fun hH ↦ hx_0 ⟨hH, hW0⟩
      have hnotH_ev : ∀ᶠ n in (U : Filter ℕ), repTuple x n ∉ H_fin n :=
        Ultrafilter.eventually_not.mpr hx_notH
      obtain ⟨n, ⟨hnd, hnp⟩, ⟨hng, hnH⟩⟩ :=
        (((mem_internalSet_iff.mp hx_diff).and hπ₀).and (hgrid_ev.and hnotH_ev)).exists
      obtain ⟨he, hT0⟩ := hstage_T n hnd hnp hng
      rw [hc0] at hT0
      rcases Finset.mem_filter.mp hnd with ⟨_, hinj, hsd⟩
      have hnot_Hseq : Finset.univ.image (repTuple x n) ∉ (Hseq n).edges := fun hmem ↦
        hnH (mem_orderedEdgeTuples.mpr ⟨hinj, hmem⟩)
      have hnot_H' : Finset.univ.image (repTuple x n) ∉ (H'_n n).edges :=
        ((conformsTo_iff.mp (hConf n)) _ he).1 hT0
      rcases Finset.mem_symmDiff.mp hsd with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact hnot_Hseq h1
      · exact hnot_H' h2
    · by_cases hc1 : kernelClass W (coordMap ξ r x) = 1
      · have hW1 : W (coordMap ξ r x) = 1 := kernelClass_eq_one_iff.mp hc1
        have hx_H : x ∈ H_set := by by_contra hnotH; exact hx_1 ⟨hnotH, hW1⟩
        have hH_ev : ∀ᶠ n in (U : Filter ℕ), repTuple x n ∈ H_fin n :=
          mem_internalSet_iff.mp hx_H
        obtain ⟨n, ⟨hnd, hnp⟩, ⟨hng, hnH⟩⟩ :=
          (((mem_internalSet_iff.mp hx_diff).and hπ₀).and (hgrid_ev.and hH_ev)).exists
        obtain ⟨he, hT1⟩ := hstage_T n hnd hnp hng
        rw [hc1] at hT1
        rcases Finset.mem_filter.mp hnd with ⟨_, _, hsd⟩
        have h_Hseq : Finset.univ.image (repTuple x n) ∈ (Hseq n).edges :=
          (mem_orderedEdgeTuples.mp hnH).2
        have h_H' : Finset.univ.image (repTuple x n) ∈ (H'_n n).edges :=
          ((conformsTo_iff.mp (hConf n)) _ he).2 hT1
        rcases Finset.mem_symmDiff.mp hsd with ⟨_, h1⟩ | ⟨_, h2⟩
        · exact h1 h_H'
        · exact h2 h_Hseq
      · have hc2 : kernelClass W (coordMap ξ r x) = 2 :=
          Fin.ext (by
            have hne0 : (kernelClass W (coordMap ξ r x)).val ≠ 0 := fun h ↦ hc0 (Fin.ext h)
            have hne1 : (kernelClass W (coordMap ξ r x)).val ≠ 1 := fun h ↦ hc1 (Fin.ext h)
            omega)
        obtain ⟨n, hnd, hnp, hng⟩ :=
          ((mem_internalSet_iff.mp hx_diff).and (hπ₀.and hgrid_ev)).exists
        obtain ⟨he, hT2⟩ := hstage_T n hnd hnp hng
        rw [hc2] at hT2
        rcases Finset.mem_filter.mp hnd with ⟨_, _, hsd⟩
        have hiff_H' : Finset.univ.image (repTuple x n) ∈ (H'_n n).edges ↔
            Finset.univ.image (repTuple x n) ∈ (Hseq n).edges := by
          rw [hmem_H' n _ he, hT2]
          simp only [show (2 : Fin 3) ≠ 1 by decide, false_or, true_and]
        rcases Finset.mem_symmDiff.mp hsd with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (hiff_H'.mpr h1)
        · exact h2 (hiff_H'.mp h1)
  have hBadT_meas : MeasurableSet BadT := by
    have h1 : MeasurableSet {u : LowerFaces r r → ℝ | ¬ IsFaceInj (gridMap hk u)} := by
      have hEq : {u : LowerFaces r r → ℝ | ¬ IsFaceInj (gridMap hk u)} =
          gridMap hk ⁻¹' {p : LowerFaces r r → Fin k | ¬ IsFaceInj p} := rfl
      rw [hEq]
      exact (measurable_gridMap hk) (Set.to_countable _).measurableSet
    have h2 : MeasurableSet {u : LowerFaces r r → ℝ | T (gridMap hk u) ≠ kernelClass W u} :=
      (measurableSet_eq_fun (Measurable.of_discrete.comp (measurable_gridMap hk))
        (measurable_kernelClass hW_meas)).compl
    exact h1.union h2
  have hpre_lt : loebMeasure hN hU r (coordMap ξ r ⁻¹' BadT) < ENNReal.ofReal (ε / 2) := by
    let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
    rw [← Measure.map_apply (measurable_coordMap_loeb hN hU hξm r) hBadT_meas, hW_map_r]
    exact hT_bad
  have hDiff_lt : loebMeasure hN hU r (internalSet U Diff_fin) < ENNReal.ofReal ε := by
    let _ : MeasurableSpace (UltraTuple N U r) := loebMeasurableSpace hN U r
    have hNull_all : loebMeasure hN hU r (Null1 ∪ (Null2 ∪ Null3)) = 0 :=
      measure_union_null hNull1 (measure_union_null hNull2 hNull3)
    calc loebMeasure hN hU r (internalSet U Diff_fin)
        ≤ loebMeasure hN hU r (coordMap ξ r ⁻¹' BadT) +
            loebMeasure hN hU r (Null1 ∪ (Null2 ∪ Null3)) :=
          (measure_mono hDiff_sub).trans (measure_union_le _ _)
      _ = loebMeasure hN hU r (coordMap ξ r ⁻¹' BadT) := by rw [hNull_all, add_zero]
      _ < ENNReal.ofReal (ε / 2) := hpre_lt
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith)
  exact not_lt_of_ge hDiff_ge hDiff_lt

/-! ### Canonical induced hypergraph removal on `Fin n` -/

/-- **Induced `r`-Uniform Hypergraph Removal Lemma (canonical `Fin n` form)**: for every `2 ≤ r`,
every hereditary class `P` (closed under `induceEmb`), and every `ε > 0`, there exist `δ > 0` and
`M ≥ r` such that every `r`-uniform hypergraph `H` on `Fin n` (`M ≤ n`) with at most
`δ * (n.choose M)` non-member `M`-subsets is within edit distance `ε * (n.choose r)` of some
`H' : UniformHypergraph r (Fin n)` satisfying `P n H'`. -/
theorem induced_hypergraph_removal_fin {r : ℕ} (hr : 2 ≤ r)
    {P : ∀ n : ℕ, UniformHypergraph r (Fin n) → Prop}
    (hP_hered : ∀ ⦃a b : ℕ⦄ (f : Fin a ↪ Fin b) (G : UniformHypergraph r (Fin b)),
      P b G → P a (induceEmb G f))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, r ≤ M ∧
      ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
        M ≤ n →
        (nonMemberSubsetsFin H P M : ℝ) ≤ δ * (n.choose M : ℝ) →
        ∃ H' : UniformHypergraph r (Fin n),
          P n H' ∧ (H.editDist H' : ℝ) ≤ ε * (n.choose r : ℝ) := by
  classical
  by_contra hcontra
  push Not at hcontra
  -- Extract a fast-growing counterexample sequence (N n, Hseq n) with M n = max r (8 ^ n).
  have hseq : ∀ n : ℕ, ∃ (m : ℕ) (H : UniformHypergraph r (Fin m)),
      max r (8 ^ n) ≤ m ∧
      (nonMemberSubsetsFin H P (max r (8 ^ n)) : ℝ) ≤
        (1 / ((n : ℝ) + 1)) * (m.choose (max r (8 ^ n)) : ℝ) ∧
      ∀ H' : UniformHypergraph r (Fin m), P m H' → ε * (m.choose r : ℝ) < (H.editDist H' : ℝ) := by
    intro n
    exact hcontra (1 / ((n : ℝ) + 1)) (by positivity) (max r (8 ^ n)) (le_max_left r _)
  choose N Hseq hMleN hsmall hfar using hseq
  have hN_fast : ∀ n : ℕ, 8 ^ n ≤ N n := fun n ↦ (le_max_right r (8 ^ n)).trans (hMleN n)
  have hN : ∀ n : ℕ, 0 < N n := fun n ↦ lt_of_lt_of_le (pow_pos (by omega) n) (hN_fast n)
  have hN_inf : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN_fast (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < 8))
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let H_fin : ∀ n : ℕ, Finset (Fin r → Fin (N n)) := fun n ↦ orderedEdgeTuples (Hseq n)
  let H_set : Set (UltraTuple N U r) := internalSet U H_fin
  have hH_meas : MeasurableSet[loebMeasurableSpace hN U r] H_set :=
    measurableSet_internalSet hN H_fin
  have hH_sym : ∀ (π : Equiv.Perm (Fin r)) (x : UltraTuple N U r),
      x.reindex π ∈ H_set ↔ x ∈ H_set := by
    intro π x
    simp only [H_set, mem_internalSet_iff, H_fin, mem_orderedEdgeTuples]
    refine Filter.eventually_congr (Eventually.of_forall fun n ↦ ?_)
    have hre : repTuple (x.reindex π) n = repTuple x n ∘ π := rfl
    rw [hre]
    have hinj_iff : Function.Injective (repTuple x n ∘ π) ↔ Function.Injective (repTuple x n) :=
      ⟨fun h a b hab ↦ by
        have := h (show repTuple x n (π (π.symm a)) = repTuple x n (π (π.symm b)) by simpa)
        simpa using this,
       fun h ↦ h.comp π.injective⟩
    have himg_eq : Finset.univ.image (repTuple x n ∘ π) = Finset.univ.image (repTuple x n) := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨π a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨π.symm b, by simpa⟩⟩
    rw [hinj_iff, himg_eq]
  -- Extract the symmetric Loeb factor (ξ, W) and verify forbidden-pattern vanishing.
  obtain ⟨ξ, W, hξm, _hξb, hξs, hW_meas, hW_bounds, hW_sym, hW_ce, hW_map⟩ :=
    exists_hypergraph_factor hN hN_fast hU hr hH_meas hH_sym
  have hW_forb := loeb_factor_forb hr hP_hered hN hN_inf hU Hseq hMleN hsmall hξm hξs
    hW_meas hW_bounds hW_ce hW_map
  -- Extract a P-safe symmetric discretized template T with disagreement < ε / 2.
  obtain ⟨k, hk, T, hT_safe, hT_sym, hT_bad⟩ :=
    exists_pSafe_template hP_hered hW_meas hW_sym hW_forb (half_pos hε)
  exact loeb_template_contradiction hε hN hN_inf hU Hseq hfar hξm hξs hW_meas hW_ce
    (hW_map r) hk hT_safe hT_sym hT_bad

end RemovalProof

end TauCeti.UniformHypergraph.InducedRemoval

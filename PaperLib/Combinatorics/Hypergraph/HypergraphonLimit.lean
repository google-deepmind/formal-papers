/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonSample

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.MetricSpace.Sequences
import PaperLib.Combinatorics.Hypergraph.HypergraphonRawExtraction
import PaperLib.Combinatorics.Hypergraph.HypergraphonSampleConvergence

/-!
# Hypergraphon Convergence and Ultraproduct Limit Existence

This module formalizes convergence of sequences of finite `k`-uniform hypergraphs to
`k`-hypergraphons and establishes existence of hypergraphon limits and sequential compactness in
homomorphism density (Elek–Szegedy, Theorem 7 and Theorem 12 corollaries):

1. **Hypergraphon convergence (`TendstoGraphs`, `TendstoGraphs.tendsto_homDensity`)**:
   a sequence `G m` of `k`-uniform hypergraphs on `Fin (n m)` converges to a `k`-hypergraphon `W`
   when `t(F, G m) → t(F, W)` for every `r : ℕ` and every `F : UniformHypergraph k (Fin r)`,
   extending immediately to all finite vertex types `V`.
2. **Deterministic and subsequence-avoiding sample existence
   (`exists_tendstoGraphs_sampleHypergraph`, `exists_subseq_sampleHypergraph_tendstoGraphs`)**:
   consequences of almost-sure sample convergence (`ae_tendsto_homDensity_sample`).
3. **Existence of hypergraphon limits (`exists_limit_of_tendsto_homDensity`)**:
   for `1 ≤ k`, `0 < n m`, and `n m → ∞`, if `t(F, G m)` converges as `m → ∞` for every finite
   `k`-uniform hypergraph `F`, then there exists `W : Hypergraphon k` with `TendstoGraphs G W`.
   For `k = 1`, `W` is the constant hypergraphon of limiting edge density; for `2 ≤ k`, `W` is
   constructed via Loeb ultraproduct measure coding, symmetric independent Loeb uniform noise,
   conditional distributional coding, and symmetrization.
4. **Sequential compactness (`exists_subseq_tendstoGraphs`)**:
   for `1 ≤ k`, every sequence `G m` on `Fin (n m)` with `0 < n m` and `n m → ∞` admits a
   strictly increasing subsequence converging to some `k`-hypergraphon `W`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `UniformHypergraphon.TendstoGraphs`

## Main results

* `UniformHypergraphon.TendstoGraphs.tendsto_homDensity`
* `UniformHypergraphon.exists_tendstoGraphs_sampleHypergraph`
* `UniformHypergraphon.exists_subseq_sampleHypergraph_tendstoGraphs`
* `UniformHypergraphon.exists_limit_of_tendsto_homDensity`
* `UniformHypergraphon.exists_subseq_tendstoGraphs`

## References

* G. Elek and B. Szegedy, *A measure-theoretic approach to the theory of dense hypergraphs*,
  Adv. Math. 231 (2012), no. 3–4, 1731–1772.
* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).

## Tags

hypergraphon, homomorphism density, Loeb space, ultraproduct, Elek-Szegedy
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

open PaperLib.UniformHypergraphon

/-! ### Convergence of hypergraph sequences to hypergraphons -/

section ConvergenceDef

/-- Convergence of a sequence of finite `k`-uniform hypergraphs `G m` on `Fin (n m)` to a
`k`-hypergraphon `W`: for every `r : ℕ` and every `F : UniformHypergraph k (Fin r)`,
`t(F, G m) → t(F, W)` as `m → ∞`. -/
@[expose]
def TendstoGraphs {k : ℕ} {n : ℕ → ℕ} (G : ∀ m, UniformHypergraph k (Fin (n m)))
    (W : Hypergraphon k) : Prop :=
  ∀ (r : ℕ) (F : UniformHypergraph k (Fin r)),
    Tendsto (fun m ↦ ((F.homDensity (G m) : ℝ))) atTop (𝓝 (W.homDensity F))

private lemma image_comp_equiv {α β γ : Type*} [DecidableEq γ]
    (e : Finset α) (φ : α ≃ β) (f : β → γ) :
    e.image (f ∘ φ) = (e.map φ.toEmbedding).image f := by
  ext c
  simp only [Finset.mem_image, Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, ha, hEq⟩ ↦ ⟨φ a, ⟨a, ha, rfl⟩, hEq⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ ⟨a, ha, hEq⟩⟩

private lemma homDensity_eq_of_iso {k : ℕ} {U V W : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {F₁ : UniformHypergraph k U} {F₂ : UniformHypergraph k V} (h : F₁.IsIso F₂)
    (H : UniformHypergraph k W) :
    F₁.homDensity H = F₂.homDensity H := by
  rcases isIso_iff.mp h with ⟨ψ⟩
  have hcnt : F₁.homCount H = F₂.homCount H := by
    simp only [homCount_def]
    refine Finset.card_bij (fun (f : U → W) _ ↦ f ∘ ψ.toEquiv.symm)
      (fun f hf ↦ ?_)
      (fun f₁ _ f₂ _ hEq ↦ funext fun u ↦ by
        have h1 := congrFun hEq (ψ.toEquiv u)
        dsimp only [Function.comp_apply] at h1
        rwa [ψ.toEquiv.symm_apply_apply] at h1)
      (fun g hg ↦ ⟨g ∘ ψ.toEquiv, ?_, funext fun v ↦ by
        dsimp only [Function.comp_apply]
        exact congrArg g (ψ.toEquiv.apply_symm_apply v)⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHom_iff] at hf ⊢
      intro e he
      let e₀ : Finset U := e.map ψ.toEquiv.symm.toEmbedding
      have hback : e₀.map ψ.toEquiv.toEmbedding = e := by
        ext w; simp only [e₀, Finset.mem_map, Equiv.coe_toEmbedding]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hEq⟩ ↦ by rw [← hEq, Equiv.apply_symm_apply]; exact ha,
          fun hw ↦ ⟨ψ.toEquiv.symm w, ⟨w, hw, rfl⟩, Equiv.apply_symm_apply _ w⟩⟩
      have he' : e₀ ∈ F₁.edges :=
        (ψ.mem_edges_iff (by rw [Finset.card_map]; exact F₂.edge_card e he)).mpr (hback.symm ▸ he)
      rw [image_comp_equiv]
      exact hf _ he'
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isHom_iff] at hg ⊢
      intro e he
      rw [image_comp_equiv]
      exact hg _ ((ψ.mem_edges_iff (F₁.edge_card e he)).mp he)
  simp only [homDensity_def, hcnt, Fintype.card_congr ψ.toEquiv]

/-- If `G` converges to `W` on `Fin`-indexed test hypergraphs, then `t(F, G m) → t(F, W)` for
every finite `k`-uniform hypergraph `F` on any finite vertex type `V`. -/
theorem TendstoGraphs.tendsto_homDensity {k : ℕ} {n : ℕ → ℕ}
    {G : ∀ m, UniformHypergraph k (Fin (n m))} {W : Hypergraphon k}
    (hG : TendstoGraphs G W) {V : Type*} [Fintype V] [DecidableEq V]
    (F : UniformHypergraph k V) :
    Tendsto (fun m ↦ ((F.homDensity (G m) : ℝ))) atTop (𝓝 (W.homDensity F)) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hiso : F.IsIso (F.mapEquiv e) := isIso_iff.mpr ⟨F.isoMapEquiv e⟩
  rw [W.homDensity_congr hiso]
  exact (hG _ (F.mapEquiv e)).congr fun m ↦ by
    exact_mod_cast (homDensity_eq_of_iso hiso (G m)).symm

end ConvergenceDef

/-! ### Deterministic and subsequence-avoiding random sample existence -/

section SampleExistence

/-- For `1 ≤ k` and any `k`-hypergraphon `W`, there exists a sequence of sample configurations
`ω : (n : ℕ) → SampleSpace k n` whose sampled hypergraphs `𝔾(n, W)(ω n)` converge to `W`. -/
theorem exists_tendstoGraphs_sampleHypergraph {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) :
    ∃ ω : (n : ℕ) → SampleSpace k n,
      TendstoGraphs (fun n ↦ sampleHypergraph W hk n (ω n)) W :=
  (ae_tendsto_homDensity_sample W hk).exists

/-- For `1 ≤ k`, a `k`-hypergraphon `W`, a strictly increasing sequence `N : ℕ → ℕ`, and measurable
bad events `Bad m ⊆ SampleSpace k (N m)` with total measure `< 1`, there exists a sample sequence
`ω : (n : ℕ) → SampleSpace k n` avoiding every `Bad m` along the subsequence `N` whose sampled
hypergraphs `𝔾(N m, W)(ω (N m))` converge to `W`. -/
theorem exists_subseq_sampleHypergraph_tendstoGraphs {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k)
    {N : ℕ → ℕ} (hN : StrictMono N)
    (Bad : ∀ m : ℕ, Set (SampleSpace k (N m)))
    (hBad_meas : ∀ m, MeasurableSet (Bad m))
    (hBad_sum : (∑' m, (sampleMeasure k (N m)) (Bad m)) < 1) :
    ∃ ω : (n : ℕ) → SampleSpace k n,
      TendstoGraphs (fun m ↦ sampleHypergraph W hk (N m) (ω (N m))) W ∧
      ∀ m, ω (N m) ∉ Bad m := by
  let μ := Measure.infinitePi (sampleMeasure k)
  let Good : Set ((n : ℕ) → SampleSpace k n) :=
    {ω | TendstoGraphs (fun m ↦ sampleHypergraph W hk (N m) (ω (N m))) W}
  let Ebad : Set ((n : ℕ) → SampleSpace k n) := ⋃ m : ℕ, Function.eval (N m) ⁻¹' Bad m
  have hGood_ae : ∀ᵐ ω ∂μ, ω ∈ Good := by
    filter_upwards [ae_tendsto_homDensity_sample W hk] with ω hω r F
    exact (hω r F).comp hN.tendsto_atTop
  have hEbad_lt : μ Ebad < 1 := by
    have hterm : ∀ m : ℕ, μ (Function.eval (N m) ⁻¹' Bad m) = (sampleMeasure k (N m)) (Bad m) :=
      fun m ↦ by
        have hmp := measurePreserving_eval_infinitePi (μ := sampleMeasure k) (N m)
        dsimp only [μ]; rw [← Measure.map_apply hmp.measurable (hBad_meas m), hmp.map_eq]
    exact (measure_iUnion_le _).trans_lt ((tsum_congr hterm).symm ▸ hBad_sum)
  by_contra hnot; push Not at hnot
  have hsub : Good ⊆ Ebad := fun ω hω ↦ Set.mem_iUnion.mpr (hnot ω hω)
  have huniv_le : (1 : ℝ≥0∞) ≤ μ Ebad := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (Good ∪ Goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ Good + μ Goodᶜ := measure_union_le _ _
      _ = μ Good := by
        have hGc : μ Goodᶜ = 0 := ae_iff.mp hGood_ae
        rw [hGc, add_zero]
      _ ≤ μ Ebad := measure_mono hsub
  exact not_lt.mpr huniv_le hEbad_lt

end SampleExistence

/-! ### Existence of hypergraphon limits (Elek–Szegedy Theorem 7) -/

section LimitExistence

private lemma exists_limit_of_tendsto_homDensity_one {n : ℕ → ℕ} (hn : ∀ m, 0 < n m)
    (G : ∀ m, UniformHypergraph 1 (Fin (n m)))
    (hlim : ∀ (r : ℕ) (F : UniformHypergraph 1 (Fin r)),
      ∃ c : ℝ, Tendsto (fun m ↦ ((F.homDensity (G m) : ℝ))) atTop (𝓝 c)) :
    ∃ W : Hypergraphon 1, TendstoGraphs G W := by
  classical
  let F₁ : UniformHypergraph 1 (Fin 1) := UniformHypergraph.complete 1 (Fin 1)
  obtain ⟨c, hc⟩ := hlim 1 F₁
  have hc_dens : ∀ m, ((F₁.homDensity (G m) : ℝ)) = (#(G m).edges : ℝ) / (n m : ℝ) := fun m ↦ by
    have h1 : F₁.homDensity (G m) =
        ((1 : ℕ).factorial * #(G m).edges : ℚ) / (Fintype.card (Fin (n m)) ^ 1 : ℚ) :=
      homDensity_complete_left_of_card_eq (Fintype.card_fin 1)
    rw [h1]; simp [Rat.cast_div, Rat.cast_natCast]
  have hc0 : 0 ≤ c := ge_of_tendsto' hc fun m ↦ Rat.cast_nonneg.mpr F₁.homDensity_nonneg
  have hc1 : c ≤ 1 := le_of_tendsto' hc fun m ↦ by
    have h1 : (F₁.homDensity (G m) : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr F₁.homDensity_le_one
    simpa using h1
  refine ⟨Hypergraphon.const 1 c hc0 hc1, fun r F ↦ ?_⟩
  have hW_val : (Hypergraphon.const 1 c hc0 hc1).homDensity F = c ^ #F.edges := by
    rw [Hypergraphon.homDensity_def]
    simp_rw [Hypergraphon.const_edgeEval, Finset.prod_const, Finset.card_attach,
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hGm_val : ∀ m, ((F.homDensity (G m) : ℝ)) = ((F₁.homDensity (G m) : ℝ)) ^ #F.edges :=
    fun m ↦ by
      rw [← homDensity_toHypergraphon (hn m) (G m) F, hc_dens m]
      have hc1_m : (#(G m).edges : ℝ) / (n m : ℝ) ≤ 1 := by
        have h1 := (G m).card_edges_le
        rw [Fintype.card_fin, Nat.choose_one_right] at h1
        rw [div_le_one (Nat.cast_pos.mpr (hn m))]; exact_mod_cast h1
      rw [toHypergraphon_eq_const_one (hn m) (G m) hc1_m, Hypergraphon.homDensity_def]
      simp_rw [Hypergraphon.const_edgeEval, Finset.prod_const, Finset.card_attach,
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  rw [hW_val]; simp_rw [hGm_val]; exact hc.pow #F.edges

private lemma measure_map_restrictEdge {k r : ℕ} (e : Finset (Fin r)) (φe : Fin k ≃ e) :
    (Measure.pi fun _ : BoundedSubIdx (Fin r) (k - 1) ↦ unitIntervalMeasure).map
        (restrictEdge e φe) =
      Measure.pi fun _ : ProperSubIdx k ↦ unitIntervalMeasure := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_restrictEdge e φe) (MeasurableSet.univ_pi hs)]
  let emb : ProperSubIdx k ↪ BoundedSubIdx (Fin r) (k - 1) :=
    ⟨fun T ↦ ⟨T.val.map (φe.toEmbedding.trans (Function.Embedding.subtype _)),
        by simpa using T.property⟩,
     fun _ _ h ↦ Subtype.ext (Finset.map_injective _ (Subtype.ext_iff.mp h))⟩
  let t : BoundedSubIdx (Fin r) (k - 1) → Set ℝ := fun S ↦
    if h : ∃ T : ProperSubIdx k, emb T = S then s h.choose else Set.univ
  have hpre : restrictEdge e φe ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, restrictEdge_apply, t]
    refine ⟨fun h S ↦ ?_, fun h T ↦ ?_⟩
    · split_ifs with hex
      · have hT : ω (emb hex.choose) ∈ s hex.choose := h hex.choose
        rwa [hex.choose_spec] at hT
      · trivial
    · have hex : ∃ T' : ProperSubIdx k, emb T' = emb T := ⟨T, rfl⟩
      have h1 := h (emb T)
      simp only [hex, ↓reduceDIte] at h1
      rwa [emb.injective hex.choose_spec] at h1
  rw [hpre, Measure.pi_pi]
  refine (Finset.prod_subset (Finset.subset_univ (Finset.univ.image emb)) ?_).symm.trans ?_
  · intro S _ hnot
    dsimp only [t]
    split_ifs with hex
    · exact absurd hex fun ⟨T, hT⟩ ↦ hnot (Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hT⟩)
    · simp
  · rw [Finset.prod_image (fun T₁ _ T₂ _ h ↦ emb.injective h)]
    refine Finset.prod_congr rfl fun T _ ↦ ?_
    dsimp only [t]
    split_ifs with hex
    · rw [emb.injective hex.choose_spec]
    · exact absurd ⟨T, rfl⟩ hex

private lemma exists_limit_of_tendsto_homDensity_two_le {k : ℕ} (hk : 2 ≤ k) {n : ℕ → ℕ}
    (hn : ∀ m, 0 < n m) (hgrow : Tendsto n atTop atTop)
    (G : ∀ m, UniformHypergraph k (Fin (n m)))
    (hlim : ∀ (r : ℕ) (F : UniformHypergraph k (Fin r)),
      ∃ c : ℝ, Tendsto (fun m ↦ ((F.homDensity (G m) : ℝ))) atTop (𝓝 c)) :
    ∃ W : Hypergraphon k, TendstoGraphs G W := by
  obtain ⟨βOf, Ψ, hβOf, hΨ_meas, hΨ_Icc, hΨ_perm, hΨ_edge⟩ :=
    exists_raw_hypergraphon_of_tendsto_homDensity hn hgrow hk G
  let W : Hypergraphon k := Hypergraphon.symmetrize Ψ hΨ_meas hΨ_Icc
  refine ⟨W, fun r F ↦ ?_⟩
  rcases hlim r F with ⟨c, hc⟩
  suffices hW_eq : W.homDensity F = c from hW_eq ▸ hc
  have hlim_ultra : ultraLim (fun m ↦ ((F.homDensity (G m) : ℝ))) = c :=
    ultraLim_eq_of_tendsto_atTop hc
  by_cases hF_emp : F.edges = ∅
  · have hF0 : F = UniformHypergraph.empty k (Fin r) := by ext; simp [hF_emp]
    subst hF0
    rw [W.homDensity_empty, ← hlim_ultra]
    have h1 :
        (fun m ↦ (((UniformHypergraph.empty k (Fin r)).homDensity (G m) : ℝ))) =
          fun _ ↦ 1 := by
      funext m
      have : Nonempty (Fin (n m)) := Fin.pos_iff_nonempty.mp (hn m)
      rw [homDensity_empty_left]; simp
    rw [h1]
    exact (ultraLim_eq_of_tendsto_atTop tendsto_const_nhds).symm
  · -- Step 1: Show the symmetrized hypergraphon `W` agrees a.e. with the raw kernel `Ψ`.
    let EdgeIdx := {e : Finset (Fin r) // e ∈ F.edges}
    have hW_ae : W =ᵐ[Measure.pi fun _ : ProperSubIdx k ↦ unitIntervalMeasure] Ψ := by
      filter_upwards [ae_all_iff.mpr hΨ_perm] with ω hω
      dsimp only [W]
      rw [Hypergraphon.symmetrize_apply]
      simp_rw [hω, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin k))).ne'
      exact mul_div_cancel_left₀ _ hpos
    -- Step 2: Transfer `W.homDensity F` to the Loeb space via the joint product coding `Φr`.
    let πr := Measure.pi fun _ : BoundedSubIdx (Fin r) (k - 1) ↦ unitIntervalMeasure
    have hprod_ae :
        (fun ω : BoundedSubIdx (Fin r) (k - 1) → ℝ ↦
            ∏ e ∈ F.edges.attach, W.edgeEval e.val (F.edge_card e.val e.property) ω) =ᵐ[πr]
          fun ω ↦ ∏ e ∈ F.edges.attach,
            Ψ (restrictEdge e.val
              (e.val.orderIsoOfFin (F.edge_card e.val e.property)).toEquiv ω) := by
      have heach : ∀ e : EdgeIdx,
          (fun ω ↦ W.edgeEval e.val (F.edge_card e.val e.property) ω) =ᵐ[πr]
            fun ω ↦ Ψ (restrictEdge e.val
              (e.val.orderIsoOfFin (F.edge_card e.val e.property)).toEquiv ω) := by
        intro e
        let φe := (e.val.orderIsoOfFin (F.edge_card e.val e.property)).toEquiv
        have heval : (fun ω ↦ W.edgeEval e.val (F.edge_card e.val e.property) ω) =
            fun ω ↦ W (restrictEdge e.val φe ω) :=
          funext fun ω ↦ W.edgeEval_eq_of_equiv e.val (F.edge_card e.val e.property) φe ω
        rw [heval]
        refine (ae_map_iff (measurable_restrictEdge e.val φe).aemeasurable
          (measurableSet_eq_fun W.measurable_toFun hΨ_meas)).mp ?_
        rw [measure_map_restrictEdge]
        exact hW_ae
      filter_upwards [ae_all_iff.mpr heach] with ω hall
      exact Finset.prod_congr rfl fun e _ ↦ hall e
    let μr := loebMeasure n hn r
    let Φr : LoebSpace n r → (BoundedSubIdx (Fin r) (k - 1) → ℝ) := fun x S ↦ symmUniformRV βOf S x
    have hΦr_meas : Measurable Φr := Measurable.of_eval fun S ↦
      ((βOf #S.val S.property.1).measurable_toRV rfl).mono (loebSub_le n r S.val) le_rfl
    have hΦr_map : μr.map Φr = πr := symmUniformRV_joint_pi hn hk βOf hβOf r
    have hW_int : W.homDensity F =
        ∫ x : LoebSpace n r,
          ∏ e ∈ F.edges.attach,
            Ψ (restrictEdge e.val
              (e.val.orderIsoOfFin (F.edge_card e.val e.property)).toEquiv (Φr x))
          ∂μr := by
      rw [W.homDensity_def, integral_congr_ae hprod_ae, ← hΦr_map]
      refine integral_map hΦr_meas.aemeasurable ?_
      exact (Finset.measurable_prod F.edges.attach fun e _ ↦
        hΨ_meas.comp (measurable_restrictEdge e.val _)).aestronglyMeasurable
    -- Step 3: Replace `Ψ ∘ restrictEdge` by conditional expectations and telescope to `ultraLim`.
    have hloeb_ae :
        (fun x : LoebSpace n r ↦
            ∏ e ∈ F.edges.attach,
              Ψ (restrictEdge e.val
                (e.val.orderIsoOfFin (F.edge_card e.val e.property)).toEquiv (Φr x))) =ᵐ[μr]
          fun x ↦ ∏ e ∈ F.edges.attach,
            μr[(internalSet e.val (edgeSubTuples G e.val)).indicator (1 : LoebSpace n r → ℝ) |
              loebLower n r e.val] x := by
      filter_upwards [ae_all_iff.mpr fun e : EdgeIdx ↦
        hΨ_edge r e.val (F.edge_card e.val e.property)] with x hall
      exact Finset.prod_congr rfl fun e _ ↦ hall e
    rw [hW_int, integral_congr_ae hloeb_ae, telescope_edge_condExp_prod hn G F, hlim_ultra]

end LimitExistence

/-! ### Main limit existence and sequential compactness theorems -/

section MainTheorems

/-- **Hypergraphon limit existence (Elek–Szegedy, Theorem 7)**: for `1 ≤ k`, `0 < n m`, and
`n m → ∞`, if every finite `k`-uniform hypergraph `F` has a convergent homomorphism density
sequence `t(F, G m)`, then there exists a `k`-hypergraphon `W` with `TendstoGraphs G W`. -/
theorem exists_limit_of_tendsto_homDensity {k : ℕ} (hk : 1 ≤ k) {n : ℕ → ℕ}
    (hn : ∀ m, 0 < n m) (hgrow : Tendsto n atTop atTop)
    (G : ∀ m, UniformHypergraph k (Fin (n m)))
    (hlim : ∀ (r : ℕ) (F : UniformHypergraph k (Fin r)),
      ∃ c : ℝ, Tendsto (fun m ↦ ((F.homDensity (G m) : ℝ))) atTop (𝓝 c)) :
    ∃ W : Hypergraphon k, TendstoGraphs G W := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact exists_limit_of_tendsto_homDensity_one hn G hlim
  · exact exists_limit_of_tendsto_homDensity_two_le hk2 hn hgrow G hlim

/-- **Sequential compactness of `k`-uniform hypergraphs**: for `1 ≤ k`, every sequence `G m` of
`k`-uniform hypergraphs on `Fin (n m)` with `0 < n m` and `n m → ∞` has a strictly increasing
subsequence converging in homomorphism density to some `k`-hypergraphon `W`. -/
theorem exists_subseq_tendstoGraphs {k : ℕ} (hk : 1 ≤ k) {n : ℕ → ℕ}
    (hn : ∀ m, 0 < n m) (hgrow : Tendsto n atTop atTop)
    (G : ∀ m, UniformHypergraph k (Fin (n m))) :
    ∃ (φ : ℕ → ℕ) (W : Hypergraphon k),
      StrictMono φ ∧ TendstoGraphs (fun m ↦ G (φ m)) W := by
  let Idx := Σ r : ℕ, {E : Finset (Finset (Fin r)) // ∀ e ∈ E, #e = k}
  let FOf : (p : Idx) → UniformHypergraph k (Fin p.fst) := fun p ↦ ⟨p.snd.val, p.snd.property⟩
  let seq : ℕ → Idx → Set.Icc (0 : ℝ) 1 := fun m p ↦
    ⟨((FOf p).homDensity (G m) : ℝ),
      Rat.cast_nonneg.mpr (FOf p).homDensity_nonneg,
      by simpa using Rat.cast_le.mpr (homDensity_le_one (F := FOf p) (H := G m))⟩
  obtain ⟨lim, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := seq) fun _ ↦ Set.mem_univ _
  have hlim_sub : ∀ (r : ℕ) (F : UniformHypergraph k (Fin r)),
      ∃ c : ℝ, Tendsto (fun m ↦ ((F.homDensity (G (φ m)) : ℝ))) atTop (𝓝 c) := by
    intro r F
    let p : Idx := ⟨r, ⟨F.edges, F.edge_card⟩⟩
    refine ⟨(lim p).val, ?_⟩
    have hcoord : Tendsto (fun m ↦ seq (φ m) p) atTop (𝓝 (lim p)) :=
      (continuous_apply p).tendsto lim |>.comp hφ_tend
    exact continuous_subtypeVal.tendsto (lim p) |>.comp hcoord
  obtain ⟨W, hW⟩ := exists_limit_of_tendsto_homDensity hk
    (fun m ↦ hn (φ m)) (hgrow.comp hφ_mono.tendsto_atTop) (fun m ↦ G (φ m)) hlim_sub
  exact ⟨φ, W, hφ_mono, hW⟩

end MainTheorems

end UniformHypergraphon

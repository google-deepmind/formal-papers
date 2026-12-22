module

public import PaperLib.Combinatorics.Hypergraph.HypergraphonSample
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.McDiarmid.Basic

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration and Almost-Sure Convergence of Random Hypergraphon Samples

This module establishes bounded-difference exponential concentration and almost-sure convergence
of homomorphism densities `t(F, 𝔾(n, W))` for random `n`-vertex samples from a `k`-hypergraphon
`W` (Elek–Szegedy, Theorem 12):

1. **Asymptotic unbiasedness (`tendsto_integral_homDensity_sample`)**:
   `𝔼[t(F, 𝔾(n, W))] → t(F, W)` as `n → ∞`.
2. **Bounded-difference concentration (`prob_abs_homDensity_sample_sub_ge_le`)**:
   McDiarmid / Azuma–Hoeffding exponential tail bound for `|t(F, 𝔾(n, W)) - t(F, W)|`.
3. **Almost-sure convergence (`ae_tendsto_homDensity_sample`)**:
   for `infinitePi (sampleMeasure k)`-almost every sample sequence `ω`,
   `t(F, sampleHypergraph W hk n (ω n)) → t(F, W)` for every finite `k`-uniform hypergraph `F`.

## Main declarations

* `UniformHypergraphon.tendsto_integral_homDensity_sample`
* `UniformHypergraphon.prob_abs_homDensity_sample_sub_ge_le`
* `UniformHypergraphon.ae_tendsto_homDensity_sample`

## References

* Oleg Pikhurko, *On the Limit of the Positive $\ell$-Degree Turán Problem*, arXiv:2302.08123
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Set TauCeti TauCeti.UniformHypergraph
open scoped Topology ENNReal NNReal

namespace UniformHypergraphon

/-! ### Concentration and almost-sure convergence of `𝔾(n, W)` (Elek–Szegedy Theorem 12) -/

section ConcentrationAndConvergence

private def embedHypergraph {k r n : ℕ} (F : UniformHypergraph k (Fin r)) (φ : Fin r ↪ Fin n) :
    UniformHypergraph k (Fin n) where
  edges := F.edges.map (Finset.mapEmbedding φ).toEmbedding
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    simp [F.edge_card e₀ he₀]

private noncomputable def embedRangeHypergraph {k r n : ℕ} (F : UniformHypergraph k (Fin r))
    (φ : Fin r ↪ Fin n) : UniformHypergraph k (Set.range φ) where
  edges := F.edges.map (Finset.mapEmbedding
    (Equiv.ofInjective φ φ.injective).toEmbedding).toEmbedding
  edge_card e he := by
    rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    simp [F.edge_card e₀ he₀]

private noncomputable def isoEmbedRangeHypergraph {k r n : ℕ} (F : UniformHypergraph k (Fin r))
    (φ : Fin r ↪ Fin n) :
    F.Iso (embedRangeHypergraph F φ) where
  toEquiv := Equiv.ofInjective φ φ.injective
  mem_edges_iff {e} _ := by
    simp only [embedRangeHypergraph, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Finset.mapEmbedding_apply]
    exact ⟨fun he ↦ ⟨e, he, rfl⟩,
      fun ⟨e₀, he₀, hEq⟩ ↦ (Finset.map_injective
        (Equiv.ofInjective φ φ.injective).toEmbedding hEq) ▸ he₀⟩

private lemma homDensity_embedHypergraph {k r n : ℕ} (W : Hypergraphon k)
    (F : UniformHypergraph k (Fin r)) (φ : Fin r ↪ Fin n) :
    W.homDensity (embedHypergraph F φ) = W.homDensity F := by
  have h1 : W.homDensity F = W.homDensity (embedRangeHypergraph F φ) :=
    W.homDensity_congr (isIso_iff.mpr ⟨isoEmbedRangeHypergraph F φ⟩)
  rw [h1, Hypergraphon.homDensity_def, Hypergraphon.homDensity_def]
  let inc : Set.range φ → Fin n := Subtype.val
  have hinc_inj : Function.Injective inc := Subtype.val_injective
  let μN := Measure.pi fun _ : BoundedSubIdx (Fin n) (k - 1) ↦ unitIntervalMeasure
  let μR := Measure.pi fun _ : BoundedSubIdx (Set.range φ) (k - 1) ↦ unitIntervalMeasure
  let proj : (BoundedSubIdx (Fin n) (k - 1) → ℝ) → (BoundedSubIdx (Set.range φ) (k - 1) → ℝ) :=
    fun x S ↦ x ⟨S.val.map ⟨inc, hinc_inj⟩, by simp [S.property.1], by simp [S.property.2]⟩
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hproj_mp : MeasurePreserving proj μN μR := by
    refine ⟨hproj_meas, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    dsimp only [μN]
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    let liftIdx (S : BoundedSubIdx (Set.range φ) (k - 1)) : BoundedSubIdx (Fin n) (k - 1) :=
      ⟨S.val.map ⟨inc, hinc_inj⟩, by simp [S.property.1], by simp [S.property.2]⟩
    have hlift_inj : Function.Injective liftIdx := fun S₁ S₂ h ↦
      Subtype.ext (Finset.map_injective ⟨inc, hinc_inj⟩ (congrArg Subtype.val h))
    let sN : BoundedSubIdx (Fin n) (k - 1) → Set ℝ := fun T ↦
      if h : ∃ S, liftIdx S = T then s (Classical.choose h) else Set.univ
    have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi sN := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, proj, sN]
      constructor
      · intro hx T
        split_ifs with h
        · obtain ⟨S, rfl⟩ := h
          have hch : Classical.choose (⟨S, rfl⟩ : ∃ S', liftIdx S' = liftIdx S) = S :=
            hlift_inj (Classical.choose_spec (⟨S, rfl⟩ : ∃ S', liftIdx S' = liftIdx S))
          rw [hch]
          exact hx S
        · trivial
      · intro hx S
        have hS := hx (liftIdx S)
        have hex : ∃ S', liftIdx S' = liftIdx S := ⟨S, rfl⟩
        simp only [hex, ↓reduceDIte] at hS
        have hch : Classical.choose hex = S := hlift_inj (Classical.choose_spec hex)
        rwa [hch] at hS
    rw [hpre, Measure.pi_pi _ sN]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image liftIdx))]
    · rw [Finset.prod_image fun a _ b _ h ↦ hlift_inj h]
      refine Finset.prod_congr rfl fun S _ ↦ ?_
      have hex : ∃ S', liftIdx S' = liftIdx S := ⟨S, rfl⟩
      dsimp only [sN]
      split_ifs
      rw [hlift_inj (Classical.choose_spec ‹∃ S', liftIdx S' = liftIdx S›)]
    · intro T _ hnot
      have hnot' : ¬ ∃ S, liftIdx S = T := fun ⟨S, hS⟩ ↦
        hnot (Finset.mem_image.mpr ⟨S, Finset.mem_univ S, hS⟩)
      dsimp only [sN]
      rw [dite_eq_right fun h ↦ absurd h hnot']
      simp
  let gR : (BoundedSubIdx (Set.range φ) (k - 1) → ℝ) → ℝ := fun y ↦
    ∏ e ∈ (embedRangeHypergraph F φ).edges.attach,
      W.edgeEval e.val ((embedRangeHypergraph F φ).edge_card e.val e.property) y
  have hmeas_prod : Measurable gR :=
    Finset.measurable_fun_prod Finset.univ fun e _ ↦
      W.measurable_edgeEval e.val ((embedRangeHypergraph F φ).edge_card e.val e.property)
  change (∫ x, ∏ e ∈ (embedHypergraph F φ).edges.attach,
      W.edgeEval e.val ((embedHypergraph F φ).edge_card e.val e.property) x ∂μN) = ∫ y, gR y ∂μR
  rw [← hproj_mp.map_eq, integral_map hproj_mp.measurable.aemeasurable
    (hproj_mp.map_eq.symm ▸ hmeas_prod.aestronglyMeasurable)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [gR, proj]
  have hcomp_emb : (Equiv.ofInjective φ φ.injective).toEmbedding.trans ⟨inc, hinc_inj⟩ = φ := by
    ext a
    rfl
  let mapEdge (e : (embedRangeHypergraph F φ).edges) : (embedHypergraph F φ).edges :=
    ⟨e.val.map ⟨inc, hinc_inj⟩, by
      rcases Finset.mem_map.mp e.property with ⟨e₀, he₀, heq⟩
      refine Finset.mem_map.mpr ⟨e₀, he₀, ?_⟩
      change (e₀.map φ) = e.val.map ⟨inc, hinc_inj⟩
      rw [← heq]
      change (e₀.map φ) = (e₀.map (Equiv.ofInjective φ φ.injective).toEmbedding).map ⟨inc, hinc_inj⟩
      rw [Finset.map_map, hcomp_emb]⟩
  symm
  refine Finset.prod_bij
    (s := (embedRangeHypergraph F φ).edges.attach)
    (t := (embedHypergraph F φ).edges.attach)
    (fun e _ ↦ mapEdge e)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Subtype.ext (Finset.map_injective ⟨inc, hinc_inj⟩ (congrArg Subtype.val h)))
    (fun e₂ _ ↦ by
      rcases Finset.mem_map.mp e₂.property with ⟨e₀, he₀, heq⟩
      let e₁ : (embedRangeHypergraph F φ).edges :=
        ⟨e₀.map (Equiv.ofInjective φ φ.injective).toEmbedding,
          Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
      refine ⟨e₁, Finset.mem_attach _ _, Subtype.ext ?_⟩
      dsimp only [mapEdge, e₁]
      rw [← heq]
      change (e₀.map (Equiv.ofInjective φ φ.injective).toEmbedding).map ⟨inc, hinc_inj⟩ = e₀.map φ
      rw [Finset.map_map, hcomp_emb])
    (fun e _ ↦ ?_)
  let φ₁ : Fin k ≃ e.val :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe e.val).trans
      ((embedRangeHypergraph F φ).edge_card e.val e.property))).symm
  let φ₂ : Fin k ≃ (mapEdge e).val := φ₁.trans
    { toFun := fun u ↦ ⟨inc u.val, Finset.mem_map_of_mem _ u.property⟩
      invFun := fun v ↦
        ⟨(Finset.mem_map.mp v.property).choose, (Finset.mem_map.mp v.property).choose_spec.1⟩
      left_inv := fun u ↦ Subtype.ext (hinc_inj (Finset.mem_map.mp
        (Finset.mem_map_of_mem ⟨inc, hinc_inj⟩ u.property)).choose_spec.2)
      right_inv := fun v ↦ Subtype.ext (Finset.mem_map.mp v.property).choose_spec.2 }
  rw [W.edgeEval_eq_of_equiv (mapEdge e).val
    ((embedHypergraph F φ).edge_card (mapEdge e).val (mapEdge e).property) φ₂ x]
  rw [Hypergraphon.edgeEval_def]
  congr 1
  ext S
  dsimp only [restrictEdge_apply, mapEdge]
  congr 1
  apply Subtype.ext
  dsimp only
  rw [Finset.map_map]
  congr 1

private lemma tendsto_descFactorial_div_pow (r : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) atTop (𝓝 1) := by
  induction r with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one]
    exact tendsto_const_nhds
  | succ r ih =>
    have hmul : Tendsto (fun n : ℕ ↦ ((n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) *
        (1 - (r : ℝ) / (n : ℝ))) atTop (𝓝 (1 * (1 - 0))) := by
      refine ih.mul (tendsto_const_nhds.sub ?_)
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simp only [mul_one, sub_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (r + 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : r ≤ n), pow_succ]
    field_simp [hn_pos.ne']

/-- Asymptotic unbiasedness of `t(F, 𝔾(n, W))`: as `n → ∞`, `𝔼[t(F, 𝔾(n, W))] → t(F, W)`. -/
lemma tendsto_integral_homDensity_sample {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) (r : ℕ)
    (F : UniformHypergraph k (Fin r)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, ((F.homDensity (sampleHypergraph W hk n ω) : ℝ)) ∂sampleMeasure k n)
      atTop (𝓝 (W.homDensity F)) := by
  classical
  have heq : ∀ n : ℕ, 1 ≤ n →
      (∫ ω, ((F.homDensity (sampleHypergraph W hk n ω) : ℝ)) ∂sampleMeasure k n) =
        (∑ f : Fin r → Fin n,
          (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) f}) /
          ((n : ℝ) ^ r) := fun n _ ↦ by
    have hpt : (fun ω : SampleSpace k n ↦
        ((F.homDensity (sampleHypergraph W hk n ω) : ℝ))) =
        fun ω ↦ (∑ f : Fin r → Fin n,
          ({ω' : SampleSpace k n | F.IsHom (sampleHypergraph W hk n ω') f}.indicator
            (fun _ ↦ (1 : ℝ)) ω)) / ((n : ℝ) ^ r) := by
      ext ω
      simp only [homDensity_def, homCount_def, Fintype.card_fin, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_pow, Finset.card_filter]
      rw [Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [hpt, integral_div]
    congr 1
    have hint_sum : ∀ t : Finset (Fin r → Fin n),
        Integrable (fun ω : SampleSpace k n ↦ ∑ g ∈ t,
          ({ω' : SampleSpace k n | F.IsHom (sampleHypergraph W hk n ω') g}.indicator
            (fun _ ↦ (1 : ℝ)) ω)) (sampleMeasure k n) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert g s hg ih =>
        have heq_s : (fun ω : SampleSpace k n ↦ ∑ h ∈ insert g s,
            ({ω' : SampleSpace k n | F.IsHom (sampleHypergraph W hk n ω') h}.indicator
              (fun _ ↦ (1 : ℝ)) ω)) =
            (fun ω : SampleSpace k n ↦
              ({ω' : SampleSpace k n | F.IsHom (sampleHypergraph W hk n ω') g}.indicator
                (fun _ ↦ (1 : ℝ)) ω) +
              ∑ h ∈ s, ({ω' : SampleSpace k n | F.IsHom (sampleHypergraph W hk n ω') h}.indicator
                (fun _ ↦ (1 : ℝ)) ω)) := by
          ext ω; simp [Finset.sum_insert hg]
        rw [heq_s]
        exact ((integrable_const (1 : ℝ)).indicator
          (measurableSet_sampleHypergraph W hk n (fun H ↦ F.IsHom H g))).add ih
    induction (Finset.univ : Finset (Fin r → Fin n)) using Finset.induction_on with
    | empty => simp
    | insert f s hf ih =>
      simp only [Finset.sum_insert hf]
      rw [integral_add
        ((integrable_const (1 : ℝ)).indicator
          (measurableSet_sampleHypergraph W hk n (fun H ↦ F.IsHom H f)))
        (hint_sum s), ih, integral_indicator_const (1 : ℝ)
          (measurableSet_sampleHypergraph W hk n (fun H ↦ F.IsHom H f)),
        smul_eq_mul, mul_one]
  have hinj_sum : ∀ n : ℕ,
      ∑ f ∈ Finset.univ.filter (Function.Injective (α := Fin r) (β := Fin n)),
          (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) f} =
        (n.descFactorial r : ℝ) * W.homDensity F := fun n ↦ by
    have hbij : ∑ f ∈ Finset.univ.filter (Function.Injective (α := Fin r) (β := Fin n)),
        (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) f} =
        ∑ φ : Fin r ↪ Fin n,
          (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) φ} := by
      refine Finset.sum_bij (fun f hf ↦ (⟨f, (Finset.mem_filter.mp hf).2⟩ : Fin r ↪ Fin n))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
        (fun φ _ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hterm : ∀ φ : Fin r ↪ Fin n,
        (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) φ} =
          W.homDensity F := fun φ ↦ by
      have hset : {ω : SampleSpace k n | F.IsHom (sampleHypergraph W hk n ω) φ} =
          {ω | (embedHypergraph F φ).edges ⊆ (sampleHypergraph W hk n ω).edges} := by
        ext ω
        simp only [Set.mem_ofPred_eq, embedHypergraph, Finset.subset_iff, isHom_iff]
        constructor
        · intro h e he
          rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
          have hmap : (Finset.mapEmbedding φ).toEmbedding e₀ = e₀.image φ := by
            ext v
            simp
          rw [hmap]
          exact h e₀ he₀
        · intro h e₀ he₀
          have hmap : (Finset.mapEmbedding φ).toEmbedding e₀ = e₀.image φ := by
            ext v
            simp
          rw [← hmap]
          exact h (Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩)
      rw [hset, prob_edges_subset_sampleHypergraph W hk n (embedHypergraph F φ),
        homDensity_embedHypergraph]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq,
      Fintype.card_fin, nsmul_eq_mul]
  have hlo : ∀ n : ℕ, 1 ≤ n →
      ((n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) * W.homDensity F ≤
        ∫ ω, ((F.homDensity (sampleHypergraph W hk n ω) : ℝ)) ∂sampleMeasure k n := fun n hn ↦ by
    rw [heq n hn]
    have hsub_sum : ∑ f ∈ Finset.univ.filter (Function.Injective (α := Fin r) (β := Fin n)),
        (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) f} ≤
        ∑ f : Fin r → Fin n,
          (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) f} :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
    rw [hinj_sum n] at hsub_sum
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsub_sum hpow_pos.le
  have hhi : ∀ n : ℕ, 1 ≤ n →
      (∫ ω, ((F.homDensity (sampleHypergraph W hk n ω) : ℝ)) ∂sampleMeasure k n) ≤
        ((n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) * W.homDensity F +
          (1 - (n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) := fun n hn ↦ by
    rw [heq n hn]
    let injSet : Finset (Fin r → Fin n) := Finset.univ.filter Function.Injective
    rw [← Finset.sum_add_sum_compl injSet]
    have hcard_inj : #injSet = n.descFactorial r := by
      conv_rhs => rw [← Fintype.card_fin n, ← Fintype.card_fin r, ← Fintype.card_embedding_eq]
      refine Finset.card_bij (fun f hf ↦ (⟨f, (Finset.mem_filter.mp hf).2⟩ : Fin r ↪ Fin n))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
        (fun φ _ ↦ ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective⟩, rfl⟩)
    have hcompl_le : ∑ f ∈ injSetᶜ,
        (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) f} ≤
        ((n : ℝ) ^ r) - (n.descFactorial r : ℝ) := by
      calc ∑ f ∈ injSetᶜ,
            (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) f}
          ≤ ∑ _f ∈ injSetᶜ, (1 : ℝ) := Finset.sum_le_sum fun f _ ↦ by
              rw [Measure.real_def]
              exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
        _ = (#(injSetᶜ) : ℝ) := by simp
        _ = ((n : ℝ) ^ r) - (n.descFactorial r : ℝ) := by
            have hsub : #injSet ≤ n ^ r := by
              rw [hcard_inj]
              exact Nat.descFactorial_le_pow n r
            have hcard_c : #(injSetᶜ) = n ^ r - n.descFactorial r := by
              simp [Finset.card_compl, hcard_inj]
            rw [hcard_c, Nat.cast_sub (hcard_inj ▸ hsub), Nat.cast_pow]
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    rw [hinj_sum n, add_div, div_mul_eq_mul_div]
    gcongr
    calc (∑ f ∈ injSetᶜ,
            (sampleMeasure k n).real {ω | F.IsHom (sampleHypergraph W hk n ω) f}) / ((n : ℝ) ^ r)
        ≤ (((n : ℝ) ^ r) - (n.descFactorial r : ℝ)) / ((n : ℝ) ^ r) :=
          div_le_div_of_nonneg_right hcompl_le hpow_pos.le
      _ = 1 - (n.descFactorial r : ℝ) / ((n : ℝ) ^ r) := by
          rw [sub_div, div_self hpow_pos.ne']
  have hlim_lo : Tendsto (fun n : ℕ ↦
      ((n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) * W.homDensity F) atTop (𝓝 (W.homDensity F)) := by
    simpa using (tendsto_descFactorial_div_pow r).mul_const (W.homDensity F)
  have hlim_hi : Tendsto (fun n : ℕ ↦
      ((n.descFactorial r : ℝ) / ((n : ℝ) ^ r)) * W.homDensity F +
        (1 - (n.descFactorial r : ℝ) / ((n : ℝ) ^ r))) atTop (𝓝 (W.homDensity F)) := by
    have hsub1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n.descFactorial r : ℝ) / ((n : ℝ) ^ r))
        atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub (tendsto_descFactorial_div_pow r)
    rw [sub_self] at hsub1
    simpa using hlim_lo.add hsub1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi
    (by filter_upwards [eventually_ge_atTop 1] with n hn using hlo n hn)
    (by filter_upwards [eventually_ge_atTop 1] with n hn using hhi n hn)

private lemma measurable_homDensity_sample {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k)
    (r n : ℕ) (F : UniformHypergraph k (Fin r)) :
    Measurable (fun ω : SampleSpace k n ↦
      ((F.homDensity (sampleHypergraph W hk n ω) : ℝ))) := by
  classical
  have hpt : (fun ω : SampleSpace k n ↦ ((F.homDensity (sampleHypergraph W hk n ω) : ℝ))) =
      fun ω ↦ (∑ f : Fin r → Fin n,
        if F.IsHom (sampleHypergraph W hk n ω) f then (1 : ℝ) else 0) /
        ((Fintype.card (Fin n) : ℝ) ^ Fintype.card (Fin r)) := by
    ext ω
    simp only [homDensity_def, homCount_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Finset.card_filter]
    rw [Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs <;> simp
  rw [hpt]
  refine Measurable.div_const (Finset.measurable_fun_sum Finset.univ fun f _ ↦ ?_) _
  exact Measurable.ite (measurableSet_sampleHypergraph W hk n (fun H ↦ F.IsHom H f))
    measurable_const measurable_const

private lemma homDensity_sample_bounded_diff {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k)
    (r n : ℕ) (hn : 1 ≤ n) (F : UniformHypergraph k (Fin r))
    (S : BoundedSubIdx (Fin n) k) (ω ω' : SampleSpace k n)
    (hagree : ∀ T, T ≠ S → ω T = ω' T) :
    |((F.homDensity (sampleHypergraph W hk n ω) : ℝ)) -
        ((F.homDensity (sampleHypergraph W hk n ω') : ℝ))| ≤
      if #S.val ≤ r then ((r : ℝ) ^ (#S.val)) / ((n : ℝ) ^ (#S.val)) else 0 := by
  classical
  let H := sampleHypergraph W hk n ω
  let H' := sampleHypergraph W hk n ω'
  have hedge_eq : ∀ e : Finset (Fin n), #e = k → ¬ (S.val ⊆ e) →
      (e ∈ H.edges ↔ e ∈ H'.edges) := fun e he hnotSub ↦ by
    rw [mem_edges_sampleHypergraph_iff W hk n ω e he,
      mem_edges_sampleHypergraph_iff W hk n ω' e he]
    have htop_ne : (⟨e, by omega, by omega⟩ : BoundedSubIdx (Fin n) k) ≠ S := by
      intro hEq
      exact hnotSub (by rw [← congrArg Subtype.val hEq])
    let φe : Fin k ↪ Fin n :=
      ((Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans he)).symm.toEmbedding).trans
        ⟨Subtype.val, Subtype.val_injective⟩
    have hB_le : ∀ B : ProperSubIdx k, #(B.val.map φe) ≤ k := fun B ↦ by
      rw [Finset.card_map]
      have hle : #B.val ≤ k := by
        simpa using Finset.card_le_univ B.val
      exact hle
    have hlow_eq : (fun B : ProperSubIdx k ↦ ω ⟨B.val.map φe, by simp [B.property.1], hB_le B⟩) =
        fun B : ProperSubIdx k ↦ ω' ⟨B.val.map φe, by simp [B.property.1], hB_le B⟩ := by
      funext B
      refine hagree ⟨B.val.map φe, by simp [B.property.1], hB_le B⟩ fun hEq ↦ ?_
      apply hnotSub
      rw [← congrArg Subtype.val hEq]
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨i, _, rfl⟩
      exact ((Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans he)).symm i).property
    rw [Hypergraphon.edgeEval_def, Hypergraphon.edgeEval_def, hagree _ htop_ne]
    have hrest_eq :
        restrictEdge e (Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans he)).symm
          (fun B ↦ ω ⟨B.val, B.property.1, by omega⟩) =
        restrictEdge e (Fintype.equivFinOfCardEq ((Fintype.card_coe e).trans he)).symm
          (fun B ↦ ω' ⟨B.val, B.property.1, by omega⟩) := by
      ext B
      exact congrFun hlow_eq B
    rw [hrest_eq]
  have hhom_eq : ∀ g : Fin r → Fin n, ¬ (S.val ⊆ Finset.univ.image g) →
      (F.IsHom H g ↔ F.IsHom H' g) := fun g hnotImg ↦ by
    simp only [isHom_iff]
    refine ⟨fun h e₀ he₀ ↦ ?_, fun h e₀ he₀ ↦ ?_⟩
    · have heH := h e₀ he₀
      have hcard : #(e₀.image g) = k := H.edge_card _ heH
      have hnot : ¬ (S.val ⊆ e₀.image g) := fun hsub ↦
        hnotImg (hsub.trans (Finset.image_subset_image (Finset.subset_univ e₀)))
      exact (hedge_eq _ hcard hnot).mp heH
    · have heH' := h e₀ he₀
      have hcard : #(e₀.image g) = k := H'.edge_card _ heH'
      have hnot : ¬ (S.val ⊆ e₀.image g) := fun hsub ↦
        hnotImg (hsub.trans (Finset.image_subset_image (Finset.subset_univ e₀)))
      exact (hedge_eq _ hcard hnot).mpr heH'
  let badMaps : Finset (Fin r → Fin n) :=
    Finset.univ.filter fun g : Fin r → Fin n ↦ S.val ⊆ Finset.univ.image g
  have hcount_le : ∀ (A B : UniformHypergraph k (Fin n)),
      (∀ g : Fin r → Fin n, ¬ (S.val ⊆ Finset.univ.image g) → (F.IsHom A g ↔ F.IsHom B g)) →
      F.homCount A ≤ F.homCount B + #badMaps := fun A B hAB ↦ by
    simp only [homCount_def]
    refine le_trans (Finset.card_le_card (t :=
        (Finset.univ.filter (F.IsHom B)) ∪ badMaps) fun g hg ↦ ?_)
      (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    by_cases hbad : S.val ⊆ Finset.univ.image g
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hAB g hbad).mp hg⟩)
  have hcount_diff : |(F.homCount H : ℝ) - (F.homCount H' : ℝ)| ≤ (#badMaps : ℝ) := by
    have h1 : (F.homCount H : ℝ) ≤ (F.homCount H' : ℝ) + (#badMaps : ℝ) := by
      exact_mod_cast hcount_le H H' hhom_eq
    have h2 : (F.homCount H' : ℝ) ≤ (F.homCount H : ℝ) + (#badMaps : ℝ) := by
      exact_mod_cast hcount_le H' H fun g hg ↦ (hhom_eq g hg).symm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  have hdiv_le : |((F.homDensity H : ℝ)) - ((F.homDensity H' : ℝ))| ≤
      (#badMaps : ℝ) / ((n : ℝ) ^ r) := by
    simp only [homDensity_def, Fintype.card_fin, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      ← sub_div, abs_div, abs_of_pos hpow_pos]
    exact div_le_div_of_nonneg_right hcount_diff hpow_pos.le
  by_cases hjr : #S.val ≤ r
  · simp only [hjr, ↓reduceIte]
    set j := #S.val
    have hj_pos : 1 ≤ j := S.property.1
    let eS : Fin j ≃ S.val := (Fintype.equivFinOfCardEq (Fintype.card_coe S.val)).symm
    let choosePre : (Fin r → Fin n) → (Fin j → Fin r) := fun g ↦
      if hg : g ∈ badMaps then
        fun m ↦ (Finset.mem_image.mp ((Finset.mem_filter.mp hg).2 (eS m).property)).choose
      else fun _ ↦ ⟨0, by omega⟩
    have hbad_card : #badMaps ≤ r ^ j * n ^ (r - j) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := choosePre) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      have hfib_le : ∀ τ ∈ (Finset.univ : Finset (Fin j → Fin r)),
          #{g ∈ badMaps | choosePre g = τ} ≤ n ^ (r - j) := fun τ _ ↦ by
        let fib := badMaps.filter fun g ↦ choosePre g = τ
        by_cases hfib_emp : fib = ∅
        · simp [fib, hfib_emp]
        · obtain ⟨g₀, hg₀⟩ := Finset.ne_empty_iff_nonempty.mp hfib_emp
          have hg₀_bad : g₀ ∈ badMaps := (Finset.mem_filter.mp hg₀).1
          have hτ_eq : choosePre g₀ = τ := (Finset.mem_filter.mp hg₀).2
          have hg₀_spec : ∀ m : Fin j, g₀ (τ m) = (eS m).val := fun m ↦ by
            rw [← hτ_eq]
            simp only [choosePre, hg₀_bad, ↓reduceDIte]
            exact (Finset.mem_image.mp
              ((Finset.mem_filter.mp hg₀_bad).2 (eS m).property)).choose_spec.2
          have hτ_inj : Function.Injective τ := fun m₁ m₂ hEq ↦ by
            have h1 : (eS m₁).val = (eS m₂).val := by
              rw [← hg₀_spec m₁, ← hg₀_spec m₂, hEq]
            exact eS.injective (Subtype.ext h1)
          let restIdx : Finset (Fin r) := Finset.univ \ Finset.univ.image τ
          have hrest_card : #restIdx = r - j := by
            simp [restIdx, Finset.card_sdiff, Finset.card_image_of_injective _ hτ_inj]
          let restMap : (Fin r → Fin n) → (restIdx → Fin n) := fun g u ↦ g u.val
          have hinjOn : Set.InjOn restMap (fib : Set (Fin r → Fin n)) := by
            intro g₁ hg₁ g₂ hg₂ hEq
            have hg₁_bad : g₁ ∈ badMaps := (Finset.mem_filter.mp hg₁).1
            have hg₁_tau : choosePre g₁ = τ := (Finset.mem_filter.mp hg₁).2
            have hg₂_bad : g₂ ∈ badMaps := (Finset.mem_filter.mp hg₂).1
            have hg₂_tau : choosePre g₂ = τ := (Finset.mem_filter.mp hg₂).2
            funext i
            by_cases hi : i ∈ Finset.univ.image τ
            · rcases Finset.mem_image.mp hi with ⟨m, _, rfl⟩
              have h1 : g₁ (τ m) = (eS m).val := by
                rw [← hg₁_tau]
                simp only [choosePre, hg₁_bad, ↓reduceDIte]
                exact (Finset.mem_image.mp
                  ((Finset.mem_filter.mp hg₁_bad).2 (eS m).property)).choose_spec.2
              have h2 : g₂ (τ m) = (eS m).val := by
                rw [← hg₂_tau]
                simp only [choosePre, hg₂_bad, ↓reduceDIte]
                exact (Finset.mem_image.mp
                  ((Finset.mem_filter.mp hg₂_bad).2 (eS m).property)).choose_spec.2
              rw [h1, h2]
            · have hui : i ∈ restIdx := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
              exact congrFun hEq ⟨i, hui⟩
          have hle_univ : #fib ≤ #(Finset.univ : Finset (restIdx → Fin n)) :=
            Finset.card_le_card_of_injOn restMap (fun _ _ ↦ Finset.mem_univ _) hinjOn
          simpa [fib, Fintype.card_coe, hrest_card] using hle_univ
      calc ∑ τ : Fin j → Fin r, #{g ∈ badMaps | choosePre g = τ}
          ≤ ∑ _τ : Fin j → Fin r, n ^ (r - j) := Finset.sum_le_sum hfib_le
        _ = r ^ j * n ^ (r - j) := by
            simp [Finset.card_univ, Fintype.card_fin]
    have hbad_real : (#badMaps : ℝ) ≤ (r : ℝ) ^ j * (n : ℝ) ^ (r - j) := by
      exact_mod_cast hbad_card
    have hpow_split : (n : ℝ) ^ r = (n : ℝ) ^ j * (n : ℝ) ^ (r - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjr]
    have hnj_pos : (0 : ℝ) < (n : ℝ) ^ j := by positivity
    have hnrj_pos : (0 : ℝ) < (n : ℝ) ^ (r - j) := by positivity
    calc |((F.homDensity H : ℝ)) - ((F.homDensity H' : ℝ))|
        ≤ (#badMaps : ℝ) / ((n : ℝ) ^ r) := hdiv_le
      _ ≤ ((r : ℝ) ^ j * (n : ℝ) ^ (r - j)) / ((n : ℝ) ^ j * (n : ℝ) ^ (r - j)) := by
          rw [hpow_split]
          exact div_le_div_of_nonneg_right hbad_real (mul_pos hnj_pos hnrj_pos).le
      _ = (r : ℝ) ^ j / (n : ℝ) ^ j := by
          field_simp [hnj_pos.ne', hnrj_pos.ne']
  · simp only [hjr, ↓reduceIte]
    have hemp : badMaps = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun g hg ↦ ?_
      have hsub : S.val ⊆ Finset.univ.image g := (Finset.mem_filter.mp hg).2
      have hcard : #S.val ≤ r := by
        calc #S.val ≤ #(Finset.univ.image g) := Finset.card_le_card hsub
          _ ≤ #(Finset.univ : Finset (Fin r)) := Finset.card_image_le
          _ = r := by simp
      exact hjr hcard
    have hzero : (#badMaps : ℝ) / ((n : ℝ) ^ r) = 0 := by simp [hemp]
    linarith [hdiv_le]

private lemma sum_sq_bounded_diff_le {k r n : ℕ} (_hk : 1 ≤ k) (hn : 1 ≤ n) :
    (∑ S : BoundedSubIdx (Fin n) k,
        (if #S.val ≤ r then ((r : ℝ) ^ (#S.val)) / ((n : ℝ) ^ (#S.val)) else 0) ^ 2) ≤
      (k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ) := by
  let c : BoundedSubIdx (Fin n) k → ℝ := fun S ↦
    if #S.val ≤ r then ((r : ℝ) ^ (#S.val)) / ((n : ℝ) ^ (#S.val)) else 0
  have hgroup : (∑ S : BoundedSubIdx (Fin n) k, c S ^ 2) =
      ∑ j ∈ Finset.Icc 1 k, ∑ S ∈ Finset.univ.filter (fun S : BoundedSubIdx (Fin n) k ↦ #S.val = j),
        c S ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : BoundedSubIdx (Fin n) k ↦ #S.val)
      (t := Finset.Icc 1 k) (fun S _ ↦ Finset.mem_Icc.mpr ⟨S.property.1, S.property.2⟩)]
  rw [hgroup]
  have hlayer_le : ∀ j ∈ Finset.Icc 1 k,
      (∑ S ∈ Finset.univ.filter (fun S : BoundedSubIdx (Fin n) k ↦ #S.val = j), c S ^ 2) ≤
        ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ) := fun j hj ↦ by
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
    let fibJ := Finset.univ.filter (fun S : BoundedSubIdx (Fin n) k ↦ #S.val = j)
    have hfib_card : #fibJ ≤ n ^ j := by
      have hle_choose : #fibJ ≤ n.choose j := by
        conv_rhs =>
          rw [← Fintype.card_fin n, ← Finset.card_univ, ← Finset.card_powersetCard]
        refine Finset.card_le_card_of_injOn (fun S ↦ S.val)
          (fun S hS ↦ Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      have hchoose_pow : n.choose j ≤ n ^ j := by
        calc n.choose j ≤ n.choose j * j.factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
          _ = j.factorial * n.choose j := Nat.mul_comm _ _
          _ = n.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose n j).symm
          _ ≤ n ^ j := Nat.descFactorial_le_pow n j
      exact hle_choose.trans hchoose_pow
    have hterm_le : ∀ S ∈ fibJ, c S ^ 2 ≤ ((r + 1 : ℝ) ^ (2 * j)) / ((n : ℝ) ^ (2 * j)) :=
      fun S hS ↦ by
        have hSj : #S.val = j := (Finset.mem_filter.mp hS).2
        have hc_nn : 0 ≤ c S := by
          dsimp only [c]; split_ifs <;> positivity
        have hc_le : c S ≤ ((r + 1 : ℝ) ^ j) / ((n : ℝ) ^ j) := by
          dsimp only [c]
          rw [hSj]
          split_ifs
          · refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by linarith) j
          · positivity
        calc c S ^ 2 ≤ (((r + 1 : ℝ) ^ j) / ((n : ℝ) ^ j)) ^ 2 :=
              pow_le_pow_left₀ hc_nn hc_le 2
          _ = ((r + 1 : ℝ) ^ (2 * j)) / ((n : ℝ) ^ (2 * j)) := by
              rw [div_pow, ← pow_mul, ← pow_mul]
              congr 1 <;> ring_nf
    have hfib_real : (#fibJ : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast hfib_card
    have hnj_pos : (0 : ℝ) < (n : ℝ) ^ j := by positivity
    have hpow2j : (n : ℝ) ^ (2 * j) = (n : ℝ) ^ j * (n : ℝ) ^ j := by
      rw [two_mul, pow_add]
    calc ∑ S ∈ fibJ, c S ^ 2
        ≤ ∑ _S ∈ fibJ, ((r + 1 : ℝ) ^ (2 * j)) / ((n : ℝ) ^ (2 * j)) :=
          Finset.sum_le_sum hterm_le
      _ = (#fibJ : ℝ) * (((r + 1 : ℝ) ^ (2 * j)) / ((n : ℝ) ^ (2 * j))) := by simp
      _ ≤ ((n : ℝ) ^ j) * (((r + 1 : ℝ) ^ (2 * j)) / ((n : ℝ) ^ (2 * j))) :=
          mul_le_mul_of_nonneg_right hfib_real (by positivity)
      _ = ((r + 1 : ℝ) ^ (2 * j)) / ((n : ℝ) ^ j) := by
          rw [hpow2j]
          field_simp [hnj_pos.ne']
      _ ≤ ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ) := by
          have hnum : (r + 1 : ℝ) ^ (2 * j) ≤ (r + 1 : ℝ) ^ (2 * k) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hden : (n : ℝ) ≤ (n : ℝ) ^ j := by
            simpa using pow_le_pow_right₀ (by exact_mod_cast hn : (1 : ℝ) ≤ (n : ℝ)) hj1
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
  calc ∑ j ∈ Finset.Icc 1 k,
        ∑ S ∈ Finset.univ.filter (fun S : BoundedSubIdx (Fin n) k ↦ #S.val = j), c S ^ 2
      ≤ ∑ _j ∈ Finset.Icc 1 k, ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ) :=
        Finset.sum_le_sum hlayer_le
    _ = (k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ) := by
        simp [Nat.card_Icc, mul_div_assoc]

/-- **Bounded-difference exponential concentration of `t(F, 𝔾(n, W))`**: for `1 ≤ k`, every
`k`-hypergraphon `W`, every `F : UniformHypergraph k (Fin r)`, and every `δ > 0`, for all
sufficiently large `n`,
`ℙ[|t(F, 𝔾(n, W)) - t(F, W)| ≥ δ] ≤ 2 * exp(-2 * (δ/2)² * n / (k * (r + 1)^{2k}))`. -/
theorem prob_abs_homDensity_sample_sub_ge_le {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) (r : ℕ)
    (F : UniformHypergraph k (Fin r)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (sampleMeasure k n).real
          {ω | δ ≤ |((F.homDensity (sampleHypergraph W hk n ω) : ℝ)) - W.homDensity F|} ≤
        2 * Real.exp (-2 * (δ / 2) ^ 2 * (n : ℝ) / ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)))) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, fun n hn ↦ ?_⟩
    have hemp_F : F.edges = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun e he ↦ ?_
      have hc := F.edge_card e he
      have hle : #e ≤ 0 := by simpa using Finset.card_le_univ e
      omega
    have hF_eq : F = UniformHypergraph.empty k (Fin 0) := by
      ext e
      simp [hemp_F]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hset_emp : {ω : SampleSpace k n |
        δ ≤ |((F.homDensity (sampleHypergraph W hk n ω) : ℝ)) - W.homDensity F|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hF_eq, homDensity_empty_left, Rat.cast_one, W.homDensity_empty, sub_self, abs_zero]
      exact hδ
    rw [hset_emp, measureReal_empty]
    positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_integral_homDensity_sample W hk r F)
    (δ / 2) (half_pos hδ)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
  have hmean : |∫ ω, ((F.homDensity (sampleHypergraph W hk n ω) : ℝ)) ∂sampleMeasure k n -
      W.homDensity F| < δ / 2 := by
    simpa [Real.dist_eq] using hN₁ n (le_trans (le_max_left N₁ 1) hn)
  let f : SampleSpace k n → ℝ := fun ω ↦ ((F.homDensity (sampleHypergraph W hk n ω) : ℝ))
  let I : ℝ := ∫ ω, f ω ∂sampleMeasure k n
  let c : BoundedSubIdx (Fin n) k → ℝ := fun S ↦
    if #S.val ≤ r then ((r : ℝ) ^ (#S.val)) / ((n : ℝ) ^ (#S.val)) else 0
  let v : ℝ≥0 := ∑ S, (c S).toNNReal ^ 2 / 4
  have hc_nn : ∀ S, 0 ≤ c S := fun S ↦ by dsimp only [c]; split_ifs <;> positivity
  have hsubg : HasSubgaussianMGF (fun ω ↦ f ω - I) v (sampleMeasure k n) :=
    TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences (fun _ ↦ unitIntervalMeasure) f
      (measurable_homDensity_sample W hk r n F) c
      (homDensity_sample_bounded_diff W hk r n hn1 F)
  have hsub : {ω : SampleSpace k n | δ ≤ |f ω - W.homDensity F|} ⊆
      {ω : SampleSpace k n | δ / 2 ≤ f ω - I} ∪
        {ω : SampleSpace k n | δ / 2 ≤ -(f ω - I)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    have htri : |f ω - W.homDensity F| ≤ |f ω - I| + |I - W.homDensity F| :=
      abs_sub_le (f ω) I (W.homDensity F)
    have habs : δ / 2 ≤ |f ω - I| := by linarith
    rcases le_abs.mp habs with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr hneg
  have hv_le : 2 * (v : ℝ) ≤ ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ)) / 2 := by
    have hv_eq : (v : ℝ) = (∑ S, c S ^ 2) / 4 := by
      dsimp only [v]
      rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc_nn, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    rw [hv_eq]
    have hsum := sum_sq_bounded_diff_le (k := k) (r := r) (n := n) hk hn1
    linarith
  have hexp_le : Real.exp (-(δ / 2) ^ 2 / (2 * (v : ℝ))) ≤
      Real.exp (-2 * (δ / 2) ^ 2 * (n : ℝ) / ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hv_pos : 0 < 2 * (v : ℝ) := by
      have hv_eq : (v : ℝ) = (∑ S, c S ^ 2) / 4 := by
        dsimp only [v]
        rw [TauCeti.Probability.coe_sum_toNNReal_sq_div_four hc_nn, Finset.sum_div]
        exact Finset.sum_congr rfl fun S _ ↦ by ring
      rw [hv_eq]
      let S0 : BoundedSubIdx (Fin n) k :=
        ⟨{⟨0, hn1⟩}, by simp, by simp [hk]⟩
      have hc0_pos : 0 < c S0 ^ 2 := by
        simp only [c, S0, Finset.card_singleton]
        split_ifs with h1r
        · positivity
        · omega
      have hsum_pos : 0 < ∑ S : BoundedSubIdx (Fin n) k, c S ^ 2 :=
        Finset.sum_pos' (fun S _ ↦ sq_nonneg (c S)) ⟨S0, Finset.mem_univ S0, hc0_pos⟩
      linarith
    have hC_pos : 0 < (k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)) := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hv_pos hC_pos]
    have hmul : (δ / 2) ^ 2 * (2 * (v : ℝ)) ≤
        (δ / 2) ^ 2 * (((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ)) / 2) :=
      mul_le_mul_of_nonneg_left hv_le (sq_nonneg (δ / 2))
    have hmul2 : 4 * (n : ℝ) * ((δ / 2) ^ 2 * (2 * (v : ℝ))) ≤
        4 * (n : ℝ) * ((δ / 2) ^ 2 * (((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ)) / 2)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
    have hcancel :
        4 * (n : ℝ) * ((δ / 2) ^ 2 * (((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)) / (n : ℝ)) / 2)) =
        2 * ((δ / 2) ^ 2 * ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)))) := by
      field_simp [hn_pos.ne']
      ring
    nlinarith
  have h1 : (sampleMeasure k n).real {ω | δ / 2 ≤ f ω - I} ≤
      Real.exp (-2 * (δ / 2) ^ 2 * (n : ℝ) / ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)))) :=
    (hsubg.measure_ge_le (half_pos hδ).le).trans hexp_le
  have h2 : (sampleMeasure k n).real {ω | δ / 2 ≤ -(f ω - I)} ≤
      Real.exp (-2 * (δ / 2) ^ 2 * (n : ℝ) / ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)))) :=
    (hsubg.neg.measure_ge_le (half_pos hδ).le).trans hexp_le
  calc (sampleMeasure k n).real {ω | δ ≤ |f ω - W.homDensity F|}
      ≤ (sampleMeasure k n).real ({ω | δ / 2 ≤ f ω - I} ∪ {ω | δ / 2 ≤ -(f ω - I)}) :=
        measureReal_mono hsub
    _ ≤ (sampleMeasure k n).real {ω | δ / 2 ≤ f ω - I} +
          (sampleMeasure k n).real {ω | δ / 2 ≤ -(f ω - I)} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * (δ / 2) ^ 2 * (n : ℝ) / ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)))) := by
        linarith

/-- **Elek–Szegedy Theorem 12 (Almost-sure convergence of random samples)**: for `1 ≤ k` and
every `k`-hypergraphon `W`, almost every sample sequence `ω : (n : ℕ) → SampleSpace k n` under
`Measure.infinitePi (sampleMeasure k)` satisfies `t(F, sampleHypergraph W hk n (ω n)) → t(F, W)` as
`n → ∞` for every finite `k`-uniform hypergraph `F`. -/
theorem ae_tendsto_homDensity_sample {k : ℕ} (W : Hypergraphon k) (hk : 1 ≤ k) :
    ∀ᵐ ω : (n : ℕ) → SampleSpace k n ∂Measure.infinitePi (sampleMeasure k),
      ∀ (r : ℕ) (F : UniformHypergraph k (Fin r)),
        Tendsto (fun n : ℕ ↦ ((F.homDensity (sampleHypergraph W hk n (ω n)) : ℝ)))
          atTop (𝓝 (W.homDensity F)) := by
  classical
  let μ := Measure.infinitePi (sampleMeasure k)
  have hsingle : ∀ (r : ℕ) (F : UniformHypergraph k (Fin r)) (m : ℕ),
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
        |((F.homDensity (sampleHypergraph W hk n (ω n)) : ℝ)) - W.homDensity F| <
          1 / ((m + 1 : ℕ) : ℝ) := fun r F m ↦ by
    let δ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hδ : 0 < δ := by positivity
    obtain ⟨N₀, hN₀⟩ := prob_abs_homDensity_sample_sub_ge_le W hk r F hδ
    let E : ∀ n : ℕ, Set (SampleSpace k n) := fun n ↦
      {x : SampleSpace k n |
        δ ≤ |((F.homDensity (sampleHypergraph W hk n x) : ℝ)) - W.homDensity F|}
    let S : ℕ → Set ((n : ℕ) → SampleSpace k n) := fun n ↦
      {ω | δ ≤ |((F.homDensity (sampleHypergraph W hk n (ω n)) : ℝ)) - W.homDensity F|}
    let α : ℝ := 2 * (δ / 2) ^ 2 / ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k)))
    have hα : 0 < α := by positivity
    have hsum_real : Summable (fun n : ℕ ↦ (μ (S n)).toReal) := by
      let g : ℕ → ℝ := fun n ↦ if N₀ ≤ n then 2 * (Real.exp (-α)) ^ n else (μ (S n)).toReal
      have hg_geom : Summable (fun n : ℕ ↦ 2 * (Real.exp (-α)) ^ n) :=
        (summable_geometric_of_lt_one (Real.exp_nonneg (-α))
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).mul_left 2
      have hg_summ : Summable g := by
        rw [← summable_nat_add_iff N₀] at hg_geom ⊢
        refine hg_geom.congr fun n ↦ ?_
        have hge : N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
        simp [g, hge]
      refine Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_) hg_summ
      dsimp only [g]
      split_ifs with hn
      · have hmp := measurePreserving_eval_infinitePi (μ := sampleMeasure k) n
        have hEn_meas : MeasurableSet (E n) :=
          measurableSet_sampleHypergraph W hk n
            (fun H ↦ δ ≤ |((F.homDensity H : ℝ)) - W.homDensity F|)
        have hSn_eq : S n = Function.eval n ⁻¹' E n := rfl
        have hμSn : (μ (S n)).toReal = (sampleMeasure k n).real (E n) := by
          dsimp only [μ]
          rw [hSn_eq, ← Measure.map_apply hmp.measurable hEn_meas, hmp.map_eq, Measure.real_def]
        rw [hμSn]
        refine (hN₀ n hn).trans ?_
        have hexp_eq : -2 * (δ / 2) ^ 2 * (n : ℝ) / ((k : ℝ) * ((r + 1 : ℝ) ^ (2 * k))) =
            (n : ℝ) * (-α) := by
          dsimp only [α]
          ring
        rw [hexp_eq, ← Real.exp_natCast_mul]
      · exact le_rfl
    have hsum_ne_top : (∑' n, μ (S n)) ≠ ∞ := by
      have hfin : ∀ n, μ (S n) ≠ ∞ := fun n ↦ measure_ne_top μ (S n)
      have hnn : Summable (fun n : ℕ ↦ (μ (S n)).toNNReal) :=
        NNReal.summable_coe.mp hsum_real
      have htsum_eq : (∑' n, μ (S n)) =
          ((∑' n, (μ (S n)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_tsum hnn]
        refine tsum_congr fun n ↦ ?_
        exact (ENNReal.coe_toNNReal (hfin n)).symm
      rw [htsum_eq]
      exact ENNReal.coe_ne_top
    filter_upwards [MeasureTheory.ae_eventually_notMem hsum_ne_top] with ω hω
    filter_upwards [hω] with n hn
    simpa [S, δ] using hn
  have hsingle_lim : ∀ (r : ℕ) (F : UniformHypergraph k (Fin r)),
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((F.homDensity (sampleHypergraph W hk n (ω n)) : ℝ)))
        atTop (𝓝 (W.homDensity F)) := fun r F ↦ by
    filter_upwards [ae_all_iff.mpr (hsingle r F)] with ω hω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm1 : 1 / ((m + 1 : ℕ) : ℝ) < ε := by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hm_pos]
      have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      push_cast
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω m)
    exact ⟨N, fun n hn ↦ lt_trans (by simpa [Real.dist_eq] using hN n hn) hm1⟩
  have hcountable : ∀ r : ℕ, Countable (UniformHypergraph k (Fin r)) := fun r ↦
    Function.Injective.countable (f := fun F : UniformHypergraph k (Fin r) ↦ F.edges)
      fun F₁ F₂ h ↦ by cases F₁; cases F₂; simp only [UniformHypergraph.mk.injEq] at h ⊢; exact h
  have hall_F : ∀ r : ℕ, ∀ᵐ ω ∂μ, ∀ F : UniformHypergraph k (Fin r),
      Tendsto (fun n : ℕ ↦ ((F.homDensity (sampleHypergraph W hk n (ω n)) : ℝ)))
        atTop (𝓝 (W.homDensity F)) := fun r ↦ by
    have := hcountable r
    exact ae_all_iff.mpr (hsingle_lim r)
  filter_upwards [ae_all_iff.mpr hall_F] with ω hω r F
  exact hω r F

end ConcentrationAndConvergence

end UniformHypergraphon

module

public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.PointProcess.SpecificEntropy
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Standard Borel Configuration Space, Spatial Splicing, and Multivariate Slivnyak–Mecke Calculus

Standard Borel structure and joint operation measurability of `PointConfig S` on proper metric Borel
spaces, canonical Poisson and window configuration laws (`poissonConfigMeasure`,
`windowPoissonConfigMeasure`), spatial independence and concatenation splicing, and univariate and
`m`-variate reduced and unreduced Slivnyak–Mecke identities.

## Main declarations

- `ProbabilityTheory.instStandardBorelSpacePointConfig`, `ProbabilityTheory.measurableSet_mem_pts`,
  `ProbabilityTheory.measurable_erasePt_pair`, `ProbabilityTheory.measurable_insertPt_pair`,
  `ProbabilityTheory.measurable_eraseSet_range`, `ProbabilityTheory.measurable_tsum_window_prod`.
- `ProbabilityTheory.poissonConfigMeasure`, `ProbabilityTheory.windowPoissonConfigMeasure`,
  `ProbabilityTheory.ae_isSimpleLocallyFiniteIntegerValued_poissonLaw`,
  `ProbabilityTheory.isPoissonRandomMeasure_toMeasure_poissonConfigMeasure`,
  `ProbabilityTheory.lintegral_poissonConfigMeasure_eq_concat`,
  `ProbabilityTheory.lintegral_tsum_distinctTuples_poissonConfigMeasure`.

## References

* Yuri Kondratiev, *Random zeros entire functions*, arXiv:2208.00515 (2022) (source licensed
  under CC BY 4.0).
-/
public section

noncomputable section

open Bornology Function MeasureTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Standard Borel structure and joint operation measurability on `PointConfig S` -/

section StandardBorelAndMeasurability

private lemma isClosed_pts {S : Type*} [MetricSpace S] (ω : PointConfig S) : IsClosed ω.pts := by
  rw [← isSeqClosed_iff_isClosed]; intro u y hu hlim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim 1 zero_lt_one)
  have hsub : range u ⊆ (u '' ↑(Finset.range N)) ∪ Metric.ball y 1 := fun _ ⟨n, hn⟩ ↦
    hn ▸ if h : n < N then Or.inl ⟨n, Finset.mem_range.mpr h, rfl⟩ else Or.inr (hN n (not_lt.mp h))
  exact ((ω.finite_inter ((((Finset.finite_toSet _).image u).isBounded.union
    Metric.isBounded_ball).subset hsub)).isClosed.mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ ⟨hu n, n, rfl⟩)).1

private lemma countablySeparated_pointConfig (S : Type*) [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] : MeasurableSpace.CountablySeparated (PointConfig S) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; let U := countableBasis S
    have : Countable U := (countable_countableBasis S).to_subtype
    let C : Set (Set S) := range fun p : U × ℕ ↦ p.1.val ∩ Metric.closedBall x₀ p.2
    refine ⟨⟨(fun V : Set S ↦ {ω : PointConfig S | (ω.pts ∩ V).Nonempty}) '' C,
      (countable_range _).image _, ?_, fun ω₁ _ ω₂ _ hsep ↦ ?_⟩⟩
    · rintro _ ⟨_, ⟨⟨⟨O, hO⟩, k⟩, rfl⟩, rfl⟩; dsimp only
      have hVb : IsBounded (O ∩ Metric.closedBall x₀ k) :=
        Metric.isBounded_closedBall.subset inter_subset_right
      convert measurable_ncard_inter_of_isBounded hVb ((isOpen_of_mem_countableBasis
        hO).measurableSet.inter measurableSet_closedBall)
        (Set.to_countable (Ici 1)).measurableSet using 1
      ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_Ici, Nat.one_le_iff_ne_zero]
      exact ⟨fun h h0 ↦ h.ne_empty ((ncard_eq_zero (ω.finite_inter hVb)).mp h0),
        fun h0 ↦ ne_empty_iff_nonempty.mp fun he ↦ h0 (by simp [he])⟩
    · have hsub (η₁ η₂ : PointConfig S) (hη : ∀ s ∈ (fun V ↦ {ω : PointConfig S |
          (ω.pts ∩ V).Nonempty}) '' C, η₁ ∈ s → η₂ ∈ s) : η₁.pts ⊆ η₂.pts := fun x hx₁ ↦ by
        by_contra hx₂; obtain ⟨k, hk⟩ := exists_nat_ge (dist x x₀)
        obtain ⟨O, hOU, hxO, hOsub⟩ :=
          (isBasis_countableBasis S).mem_nhds_iff.mp ((isClosed_pts η₂).isOpen_compl.mem_nhds hx₂)
        rcases hη _ ⟨O ∩ Metric.closedBall x₀ k, ⟨(⟨O, hOU⟩, k), rfl⟩, rfl⟩
            ⟨x, hx₁, hxO, Metric.mem_closedBall.mpr hk⟩ with ⟨z, hz₂, hzO, _⟩
        exact hOsub hzO hz₂
      exact PointConfig.ext (Subset.antisymm
        (hsub ω₁ ω₂ fun s hs ↦ (hsep s hs).mp) (hsub ω₂ ω₁ fun s hs ↦ (hsep s hs).mpr))
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have : Subsingleton (PointConfig S) := ⟨fun _ _ ↦ by ext x; exact IsEmpty.elim ‹_› x⟩
    infer_instance

private lemma standardBorelSpace_of_measurable_bijective {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β] {U : Set α}
    (hUm : MeasurableSet U) {decode : U → β} (hdec_meas : Measurable decode)
    (hdec_bij : Function.Bijective decode) : StandardBorelSpace β := by
  have : StandardBorelSpace U := hUm.standardBorel
  have hemb := hdec_meas.measurableEmbedding hdec_bij.injective
  let e : U ≃ β := Equiv.ofBijective decode hdec_bij; have he (c : U) : e c = decode c := rfl
  have hemb_symm : MeasurableEmbedding e.symm := ⟨e.symm.injective, fun V hV ↦ by
      convert hemb.measurableSet_image.mpr hV using 1; ext b; simp only [mem_preimage, mem_image]
      exact ⟨fun h ↦ ⟨_, h, e.apply_symm_apply b⟩, fun ⟨c, hc, hcb⟩ ↦ by
        rwa [← hcb, ← he, e.symm_apply_apply]⟩, fun W hW ↦ by
      convert hemb.measurable hW using 1; ext c; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨b, hb, hbc⟩ ↦ by rwa [← hbc, ← he, e.apply_symm_apply],
        fun hc ↦ ⟨_, hc, e.symm_apply_apply c⟩⟩⟩
  obtain ⟨τ, hB_U, hP_U⟩ := (inferInstance : StandardBorelSpace U).polish
  let τβ : TopologicalSpace β := TopologicalSpace.induced e.symm τ
  exact ⟨⟨τβ, @MeasurableEmbedding.borelSpace _ _ _ τβ _ τ hB_U e.symm hemb_symm ⟨rfl⟩,
    @Equiv.polishSpace_induced _ _ τ hP_U e.symm⟩⟩

/-- On a proper metric Borel space `S`, `PointConfig S` is a standard Borel space. -/
instance instStandardBorelSpacePointConfig (S : Type*) [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] : StandardBorelSpace (PointConfig S) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; have := countablySeparated_pointConfig S
    let f : S → ℝ := embeddingReal S; have hf_emb := measurableEmbedding_embeddingReal S
    let B : ℕ → Set S := fun k ↦ Metric.closedBall x₀ k
    have hB_mono : Monotone B := fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
    let A : ℕ → Set S := disjointed B; have hAdisj := disjoint_disjointed B
    have hAm (k : ℕ) : MeasurableSet (A k) :=
      MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k
    have hAb (k : ℕ) : IsBounded (A k) := Metric.isBounded_closedBall.subset (disjointed_subset B k)
    have hAcov : ⋃ k, A k = univ := by rw [iUnion_disjointed]; ext x; simp [B]
    let U : Set (ℕ → ℕ × (ℕ → S)) := {c | ∀ k, (∀ i, i < (c k).1 → (c k).2 i ∈ A k) ∧
      (∀ i j, i < j → j < (c k).1 → f ((c k).2 i) < f ((c k).2 j)) ∧
      ∀ i, (c k).1 ≤ i → (c k).2 i = x₀}
    have hUm : MeasurableSet U := by
      have heq : U = ⋂ k : ℕ, (⋂ i : ℕ, {c : ℕ → ℕ × (ℕ → S) | i < (c k).1 → (c k).2 i ∈ A k}) ∩
          ((⋂ (i : ℕ) (j : ℕ), {c | i < j → j < (c k).1 → f ((c k).2 i) < f ((c k).2 j)}) ∩
            ⋂ i : ℕ, {c | (c k).1 ≤ i → (c k).2 i = x₀}) := by ext c; simp [U]
      rw [heq]; refine MeasurableSet.iInter fun k ↦ ?_
      have hm1 : Measurable fun c : ℕ → ℕ × (ℕ → S) ↦ (c k).1 :=
        measurable_fst.comp (measurable_pi_apply k)
      have hm2 (i : ℕ) : Measurable fun c : ℕ → ℕ × (ℕ → S) ↦ (c k).2 i :=
        (measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply k))
      exact (MeasurableSet.iInter fun i ↦ MeasurableSet.imp
          (measurableSet_lt measurable_const hm1) (hm2 i (hAm k))).inter
        ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.imp
          (MeasurableSet.const (i < j)) (MeasurableSet.imp (measurableSet_lt measurable_const
            hm1) (measurableSet_lt (hf_emb.measurable.comp (hm2 i))
            (hf_emb.measurable.comp (hm2 j))))).inter (MeasurableSet.iInter fun i ↦
          MeasurableSet.imp (measurableSet_le hm1 measurable_const)
            (measurableSet_eq_fun (hm2 i) measurable_const)))
    have hinj_c (c : U) (k : ℕ) : InjOn (c.val k).2 (Iio (c.val k).1) := fun i hi j hj hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd (congrArg f hij) ((c.property k).2.1 i j hlt hj).ne
      · rfl
      · exact absurd (congrArg f hij) ((c.property k).2.1 j i hgt hi).ne'
    let decodeSet (c : U) : Set S := ⋃ k : ℕ, (c.val k).2 '' Iio (c.val k).1
    have hshell_set (c : U) (k : ℕ) : decodeSet c ∩ A k = (c.val k).2 '' Iio (c.val k).1 := by
      ext y; simp only [decodeSet, mem_inter_iff, mem_iUnion]
      refine ⟨fun ⟨⟨k', i, hi, hiy⟩, hyAk⟩ ↦ ?_,
        fun ⟨i, hi, hiy⟩ ↦ ⟨⟨k, i, hi, hiy⟩, hiy ▸ (c.property k).1 i hi⟩⟩
      have hkk' : k' = k := by
        by_contra hne'; exact (hAdisj hne').le_bot ⟨hiy ▸ (c.property k').1 i hi, hyAk⟩
      exact hkk' ▸ ⟨i, hi, hiy⟩
    have hcov_bdd {Λ : Set S} (hΛb : IsBounded Λ) :
        ∃ N : ℕ, Λ ⊆ ⋃ k ∈ Finset.range (N + 1), A k := by
      obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀; obtain ⟨N, hN⟩ := exists_nat_ge r; refine ⟨N, ?_⟩
      rw [biUnion_range_succ_disjointed B N, hB_mono.partialSups_eq]
      exact fun y hy ↦ Metric.closedBall_subset_closedBall hN (hr hy)
    have hdec_lf (c : U) : IsLocallyFiniteSet (decodeSet c) := by
      rw [isLocallyFiniteSet_iff]; intro Λ hΛb; obtain ⟨N, hsub⟩ := hcov_bdd hΛb
      refine (Set.Finite.biUnion (Finset.finite_toSet (Finset.range (N + 1))) fun k _ ↦
        (finite_lt_nat (c.val k).1).image (c.val k).2).subset fun y ⟨hy_dec, hyΛ⟩ ↦ ?_
      rcases mem_iUnion₂.mp (hsub hyΛ) with ⟨k, hk, hyAk⟩
      exact mem_biUnion hk ((hshell_set c k).subset ⟨hy_dec, hyAk⟩)
    let decode : U → PointConfig S := fun c ↦ ⟨decodeSet c, hdec_lf c⟩
    have hdec_meas : Measurable decode := by
      rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm; obtain ⟨N, hsub⟩ := hcov_bdd hΛb
      have heq_cnt (c : U) : ((decode c).pts ∩ Λ).ncard = ∑ k ∈ Finset.range (N + 1),
          ∑' i : ℕ, (Iio (c.val k).1).indicator
            (fun i ↦ Λ.indicator (1 : S → ℕ) ((c.val k).2 i)) i := by
        have hpart : (decode c).pts ∩ Λ =
            ⋃ k ∈ Finset.range (N + 1), (decode c).pts ∩ (A k ∩ Λ) := by
          ext y; simp only [mem_inter_iff, mem_iUnion]; constructor
          · rintro ⟨hy, hyΛ⟩
            rcases mem_iUnion₂.mp (hsub hyΛ) with ⟨k, hk, hyAk⟩; exact ⟨k, hk, hy, hyAk, hyΛ⟩
          · rintro ⟨_, _, hy, _, hyΛ⟩; exact ⟨hy, hyΛ⟩
        rw [hpart, (decode c).ncard_biUnion_inter (fun k₁ _ k₂ _ hne' ↦ (hAdisj hne').mono
          (inter_subset_right.trans inter_subset_left) (inter_subset_right.trans inter_subset_left))
          fun k _ ↦ (hAb k).subset inter_subset_left]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have himg_eq : (decode c).pts ∩ (A k ∩ Λ) =
            (c.val k).2 '' {i ∈ Iio (c.val k).1 | (c.val k).2 i ∈ Λ} := by
          rw [← inter_assoc, show (decode c).pts ∩ A k = (c.val k).2 '' Iio (c.val k).1 from
            hshell_set c k]; ext y; simp only [mem_inter_iff, mem_image, mem_sep_iff]
          exact ⟨fun ⟨⟨i, hi, hiy⟩, hy⟩ ↦ ⟨i, ⟨hi, hiy.symm ▸ hy⟩, hiy⟩,
            fun ⟨i, ⟨hi, hy⟩, hiy⟩ ↦ ⟨⟨i, hi, hiy⟩, hiy ▸ hy⟩⟩
        rw [himg_eq, ((hinj_c c k).mono (sep_subset _ _)).ncard_image]; classical
        rw [show {i ∈ Iio (c.val k).1 | (c.val k).2 i ∈ Λ} =
            ↑((Finset.range (c.val k).1).filter fun i ↦ (c.val k).2 i ∈ Λ) by ext i; simp,
          Set.ncard_coe_finset, Finset.card_filter,
          tsum_eq_sum (s :=
              Finset.range (c.val k).1) fun i hi ↦ by simp [Finset.mem_range.not.mp hi]]
        exact Finset.sum_congr rfl fun i hi ↦ by
          by_cases hmem : (c.val k).2 i ∈ Λ <;> simp [Finset.mem_range.mp hi, hmem]
      rw [funext heq_cnt]; refine Finset.measurable_sum _ fun k _ ↦ ?_
      have hm1 : Measurable fun c : U ↦ (c.val k).1 :=
        measurable_fst.comp ((measurable_pi_apply k).comp measurable_subtypeVal)
      have hm2 (i : ℕ) : Measurable fun c : U ↦ (c.val k).2 i := (measurable_pi_apply i).comp
        (measurable_snd.comp ((measurable_pi_apply k).comp measurable_subtypeVal))
      refine Measurable.tsum (L := SummationFilter.unconditional ℕ) fun i ↦ ?_
      have heq_i : (fun c : U ↦ (Iio (c.val k).1).indicator
          (fun j ↦ Λ.indicator (1 : S → ℕ) ((c.val k).2 j)) i) =
          {c : U | i < (c.val k).1}.indicator (fun c ↦ Λ.indicator (1 : S →
              ℕ) ((c.val k).2 i)) := by
        ext c; by_cases hi : i < (c.val k).1 <;> simp [hi]
      rw [heq_i]; exact ((measurable_const.indicator hΛm).comp (hm2 i)).indicator
        (measurableSet_lt measurable_const hm1)
    have hdec_bij : Function.Bijective decode := ⟨fun c₁ c₂ heq ↦ by
        apply Subtype.ext; ext k : 1
        have himg : (c₁.val k).2 '' Iio (c₁.val k).1 = (c₂.val k).2 '' Iio (c₂.val k).1 := by
          rw [← hshell_set c₁ k, ← hshell_set c₂ k]
          exact congrArg (fun η : PointConfig S ↦ η.pts ∩ A k) heq
        have hn_eq : (c₁.val k).1 = (c₂.val k).1 := by
          have hc₁ := (hinj_c c₁ k).ncard_image; rw [himg, (hinj_c c₂ k).ncard_image] at hc₁
          simpa [← Finset.coe_range] using hc₁.symm
        refine Prod.ext hn_eq (funext fun i ↦ ?_); by_cases hi : i < (c₁.val k).1
        · let n := (c₁.val k).1
          let g₁ : Fin n → ℝ := fun j ↦ f ((c₁.val k).2 j.val)
          let g₂ : Fin n → ℝ := fun j ↦ f ((c₂.val k).2 j.val)
          have hg₁ : StrictMono g₁ := fun a b hab ↦ (c₁.property k).2.1 a.val b.val hab b.isLt
          have hg₂ : StrictMono g₂ :=
              fun a b hab ↦ (c₂.property k).2.1 a.val b.val hab (hn_eq ▸ b.isLt)
          have hrange : range g₁ = range g₂ := by
            rw [show range g₁ = f '' ((c₁.val k).2 '' Iio n) by ext r; simp [g₁, Fin.exists_iff, n],
              himg, show range g₂ = f '' ((c₂.val k).2 '' Iio (c₂.val k).1) by
                ext r; simp [g₂, Fin.exists_iff, n, hn_eq]]
          exact hf_emb.injective
            (congrFun ((StrictMono.range_inj_of_wellFoundedLT hg₁ hg₂).mp hrange) ⟨i, hi⟩)
        · rw [(c₁.property k).2.2 i (not_lt.mp hi), (c₂.property k).2.2 i (hn_eq ▸ not_lt.mp hi)],
      fun ω ↦ by
        classical
        let F (k : ℕ) : Finset S := (ω.finite_inter (hAb k)).toFinset
        let R (k : ℕ) : Finset ℝ := (F k).image f
        let r_ord (k : ℕ) : Fin (R k).card ≃o R k := (R k).orderIsoOfFin rfl
        let c_fn (k : ℕ) : ℕ × (ℕ → S) := ((R k).card, fun i ↦ if hi : i < (R k).card then
          (Finset.mem_image.mp (r_ord k ⟨i, hi⟩).property).choose else x₀)
        have hchoose (k i : ℕ) (hi : i < (R k).card) :
            (c_fn k).2 i ∈ F k ∧ f ((c_fn k).2 i) = (r_ord k ⟨i, hi⟩).val := by
          dsimp only [c_fn]; rw [dite_eq_left_of_eq_true (eq_true hi)]
          exact (Finset.mem_image.mp (r_ord k ⟨i, hi⟩).property).choose_spec
        have hcU : c_fn ∈ U := fun k ↦
          ⟨fun i hi ↦ ((ω.finite_inter (hAb k)).mem_toFinset.mp (hchoose k i hi).1).2,
           fun i j hij hj ↦ by
             rw [(hchoose k i (hij.trans hj)).2, (hchoose k j hj).2]
             exact (r_ord k).strictMono hij,
           fun i hi ↦ dite_eq_right_of_eq_false (eq_false hi.not_gt)⟩
        refine ⟨⟨c_fn, hcU⟩, PointConfig.ext (Set.ext fun y ↦ ?_)⟩
        simp only [decode, decodeSet, mem_iUnion, mem_image, mem_Iio]; refine ⟨fun ⟨k, i, hi, hy⟩ ↦
          hy ▸ ((ω.finite_inter (hAb k)).mem_toFinset.mp (hchoose k i hi).1).1, fun hy ↦ ?_⟩
        obtain ⟨k, hyAk⟩ := mem_iUnion.mp (hAcov ▸ mem_univ y)
        let idx : Fin (R k).card := (r_ord k).symm
          ⟨f y, Finset.mem_image_of_mem f ((ω.finite_inter (hAb k)).mem_toFinset.mpr ⟨hy, hyAk⟩)⟩
        exact ⟨k, idx.val, idx.isLt, hf_emb.injective ((hchoose k idx.val idx.isLt).2.trans
          (congrArg Subtype.val ((r_ord k).apply_symm_apply _)))⟩⟩
    exact standardBorelSpace_of_measurable_bijective hUm hdec_meas hdec_bij
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have : Subsingleton (PointConfig S) := ⟨fun _ _ ↦ by ext x; exact IsEmpty.elim ‹_› x⟩
    have : DiscreteMeasurableSpace (PointConfig S) := ⟨Subsingleton.set_cases .empty .univ⟩
    infer_instance

/-- Parameterized bounded-window sums `(a, ω) ↦ ∑' y : ↑(ω.pts ∩ D), g (a, y)` are jointly
measurable on `X × PointConfig S` for bounded Borel `D ⊆ S` and measurable `g : X × S → ℝ≥0∞`. -/
theorem measurable_tsum_window_prod {X S : Type*} [MeasurableSpace X]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S] {D : Set S}
    (hDb : IsBounded D) (hDm : MeasurableSet D) {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : ↑(p.2.pts ∩ D), g (p.1, y.val) := by
  have hg' : Measurable fun q : X × S × Measure S ↦ g (q.1, q.2.1) :=
    hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  convert (Measure.measurable_indicator_lt_top_setLIntegral_param hDm hg').comp
    (measurable_fst.prodMk (PointConfig.measurable_toMeasure.comp measurable_snd)) using 1
  ext ⟨a, ω⟩; have hlt : ω.toMeasure D < ∞ := by
    rw [ω.toMeasure_apply hDm]
    exact ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr (ω.finite_inter hDb))
  have hga : Measurable fun y : S ↦ g (a, y) := hg.comp (measurable_const.prodMk measurable_id)
  simp only [Function.comp_apply, mem_ofPred_eq, hlt, indicator_of_mem, ← ω.toMeasure_window hDm,
    PointConfig.lintegral_toMeasure _ hga]
  exact (Equiv.subtypeEquivRight (α := S) (p := (· ∈ ω.pts ∩ D)) (q := (· ∈ (ω.window D).pts))
    fun y ↦ by simp).tsum_eq fun y : ↑(ω.window D).pts ↦ g (a, y.val)

/-- The incidence set `{(x, ω) : S × PointConfig S | x ∈ ω.pts}` is jointly measurable. -/
theorem measurableSet_mem_pts {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S]
    [BorelSpace S] : MeasurableSet {p : S × PointConfig S | p.1 ∈ p.2.pts} := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    have hg : Measurable fun p : S × S ↦ ({q : S × S | q.1 = q.2}).indicator (1 : S × S → ℝ≥0∞) p :=
      measurable_one.indicator (measurableSet_eq_fun measurable_fst measurable_snd)
    convert MeasurableSet.iUnion fun k : ℕ ↦ measurableSet_eq_fun
      (measurable_tsum_window_prod (X := S) (D := Metric.closedBall x₀ k)
        Metric.isBounded_closedBall measurableSet_closedBall hg)
      (measurable_const (a := (1 : ℝ≥0∞))) using 1
    ext ⟨x, ω⟩; simp only [mem_ofPred_eq, mem_iUnion]; refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · obtain ⟨k, hxk⟩ := exists_nat_ge (dist x x₀); refine ⟨k, ?_⟩
      rw [tsum_eq_single ⟨x, hx, Metric.mem_closedBall.mpr hxk⟩
        (fun y hy ↦ indicator_of_notMem (fun h : x = y.val ↦ hy (Subtype.ext h.symm)) _)]; simp
    · by_contra hx; exact one_ne_zero (hk.symm.trans (tsum_eq_zero_iff.mpr fun y ↦
        indicator_of_notMem (fun h : x = y.val ↦ hx (h ▸ y.property.1)) _))
  · have : IsEmpty S := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty {p : S × PointConfig S | p.1 ∈ p.2.pts}]; exact MeasurableSet.empty

/-- Single-point deletion `(x, ω) ↦ ω.erasePt x` is jointly measurable on `S × PointConfig S`. -/
@[fun_prop] theorem measurable_erasePt_pair {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    Measurable fun p : S × PointConfig S ↦ p.2.erasePt p.1 := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  convert ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp measurable_snd).sub
    (((measurable_const (a := (1 : ℕ))).indicator measurableSet_mem_pts).mul
      (((measurable_const (a := (1 : ℕ))).indicator hΛm).comp measurable_fst)) using 1
  ext ⟨x, ω⟩; rw [show (ω.erasePt x).pts ∩ Λ = (ω.pts ∩ Λ) \ {x} by ext y; simp; tauto]
  by_cases hx : x ∈ ω.pts ∧ x ∈ Λ
  · have hmem : (x, ω) ∈ {q : S × PointConfig S | q.1 ∈ q.2.pts} := hx.1
    rw [Set.ncard_sdiff_singleton_of_mem hx]; simp [hmem, hx.2]
  · rw [sdiff_singleton_eq_self hx]; by_cases hxω : x ∈ ω.pts
    · simp [hxω, show x ∉ Λ from fun h ↦ hx ⟨hxω, h⟩]
    · simp [show (x, ω) ∉ {q : S × PointConfig S | q.1 ∈ q.2.pts} from hxω]

/-- Single-point insertion `(x, ω) ↦ ω.insertPt x` is jointly measurable on `S × PointConfig S`. -/
@[fun_prop] theorem measurable_insertPt_pair {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] :
    Measurable fun p : S × PointConfig S ↦ p.2.insertPt p.1 := by
  rw [measurable_pointConfig_iff]; intro Λ hΛb hΛm
  have heq : (fun p : S × PointConfig S ↦ ((p.2.insertPt p.1).pts ∩ Λ).ncard) =
      fun p ↦ ((p.2.erasePt p.1).pts ∩ Λ).ncard + Λ.indicator (1 : S → ℕ) p.1 := by
    ext ⟨x, ω⟩; classical
    by_cases hxΛ : x ∈ Λ
    · rw [show (ω.insertPt x).pts ∩ Λ = insert x ((ω.erasePt x).pts ∩ Λ) by
          ext y; simp; by_cases hyx : y = x <;> simp [hyx, hxΛ],
        ncard_insert_of_notMem (by simp) ((ω.erasePt x).finite_inter hΛb),
        indicator_of_mem hxΛ, Pi.one_apply]
    · rw [show (ω.insertPt x).pts ∩ Λ = (ω.erasePt x).pts ∩ Λ by
          ext y; simp; by_cases hyx : y = x <;> simp [hyx, hxΛ], indicator_of_notMem hxΛ, add_zero]
  rw [heq]; exact ((measurable_ncard_inter_of_isBounded hΛb hΛm).comp measurable_erasePt_pair).add
    ((measurable_one.indicator hΛm).comp measurable_fst)

private lemma range_fin_succ_eq_insert {S : Type*} {m : ℕ} (u : Fin (m + 1) → S) :
    range u = insert (u (Fin.last m)) (range (Fin.init u)) := by
  conv_lhs => rw [← Fin.snoc_init_self u]
  exact Fin.range_snoc _ _

private lemma measurable_init_fst {S α : Type*} [MeasurableSpace S] [MeasurableSpace α] (m : ℕ) :
    Measurable fun p : (Fin (m + 1) → S) × α ↦ Fin.init p.1 :=
  Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst

/-- Tuple deletion `(x, ω) ↦ ω.eraseSet (range x)` is jointly measurable on `(Fin m → S) × _`. -/
@[fun_prop] theorem measurable_eraseSet_range {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    Measurable fun p : (Fin m → S) × PointConfig S ↦ p.2.eraseSet (range p.1) := by
  induction m with
  | zero =>
    convert (measurable_snd : Measurable (Prod.snd : (Fin 0 → S) × PointConfig S → _)) using 1
    ext ⟨u, ω⟩ y; simp [range_eq_empty]
  | succ m ih =>
    convert measurable_erasePt_pair.comp (((measurable_pi_apply (Fin.last m)).comp
      measurable_fst).prodMk (ih.comp ((measurable_init_fst m).prodMk measurable_snd))) using 1
    ext ⟨u, ω⟩ y; simp [range_fin_succ_eq_insert u, sdiff_sdiff_left, union_comm]

private lemma measurable_tsum_pts_prod (X : Type*) [MeasurableSpace X] {S : Type*}
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
    {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.val) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; let A : ℕ → Set S := disjointed fun k ↦ Metric.closedBall x₀ k
    have hAm (k : ℕ) : MeasurableSet (A k) :=
      MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k
    have hg' : Measurable fun q : X × S × Measure S ↦ g (q.1, q.2.1) :=
      hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have heq : (fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.val)) =
        fun p ↦ ∑' k : ℕ, ∫⁻ y in A k, g (p.1, y) ∂p.2.toMeasure := funext fun ⟨a, ω⟩ ↦ by
      have hga : Measurable fun y : S ↦ g (a, y) := hg.comp (measurable_const.prodMk measurable_id)
      rw [← ω.lintegral_toMeasure hga, ← lintegral_iUnion hAm (disjoint_disjointed _),
        iUnion_disjointed, show (⋃ k : ℕ, Metric.closedBall x₀ k) = univ by ext x; simp,
        Measure.restrict_univ]
    rw [heq]; refine Measurable.tsum fun k ↦ ?_
    convert (Measure.measurable_indicator_lt_top_setLIntegral_param (hAm k) hg').comp
      (measurable_fst.prodMk (PointConfig.measurable_toMeasure.comp measurable_snd)) using 1
    ext ⟨a, ω⟩; have hlt : ω.toMeasure (A k) < ∞ :=
      (measure_mono (disjointed_subset _ k)).trans_lt (isCompact_closedBall x₀ k).measure_lt_top
    simp [hlt]
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨a, ω⟩; exact tsum_empty

private lemma measurable_snoc_pair {α S : Type*} [MeasurableSpace α] [MeasurableSpace S]
    {m : ℕ} {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) := by
  refine Measurable.of_eval fun j ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · convert (measurable_pi_apply i).comp hu using 1; ext a; simp
  · convert hv using 1; ext a; simp

private lemma measurable_tsum_distinctTuples_fin {S : Type*}
    [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    ∀ {k : ℕ} {F : (Fin k → S) × (Fin m → S) × PointConfig S → ℝ≥0∞}, Measurable F →
      Measurable fun p : (Fin k → S) × PointConfig S ↦
        ∑' x : distinctTuples m p.2.pts, F (p.1, x.val, p.2.eraseSet (range x.val)) := by
  induction m with
  | zero =>
    intro k F hF; convert hF.comp (measurable_fst.prodMk
      ((measurable_const (a := Fin.elim0)).prodMk measurable_snd)) using 1
    ext ⟨a, ω⟩; let u₀ : distinctTuples 0 ω.pts := ⟨Fin.elim0, by simp [distinctTuples_zero]⟩
    rw [tsum_eq_single u₀ (fun u hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i))))]
    simp [u₀, range_eq_empty]
  | succ m ih =>
    intro k F hF
    let F' : (Fin (k + 1) → S) × (Fin m → S) × PointConfig S → ℝ≥0∞ :=
      fun q ↦ F (Fin.init q.1, Fin.snoc (α := fun _ ↦ S) q.2.1 (q.1 (Fin.last k)), q.2.2)
    have hF' : Measurable F' := hF.comp ((measurable_init_fst k).prodMk
      ((measurable_snoc_pair (measurable_fst.comp measurable_snd)
        ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))
    let mapG : ((Fin k → S) × PointConfig S) × S → (Fin (k + 1) → S) × PointConfig S :=
      fun q ↦ (Fin.snoc (α := fun _ ↦ S) q.1.1 q.2, q.1.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      (measurable_snoc_pair (u := fun q : ((Fin k → S) × PointConfig S) × S ↦ q.1.1)
        (v := fun q ↦ q.2) (measurable_fst.comp measurable_fst) measurable_snd).prodMk
        (measurable_erasePt_pair.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    let G : ((Fin k → S) × PointConfig S) × S → ℝ≥0∞ :=
      fun q ↦ ∑' x : distinctTuples m (q.1.2.erasePt q.2).pts,
        F (q.1.1, Fin.snoc (α := fun _ ↦ S) x.val q.2, (q.1.2.erasePt q.2).eraseSet (range x.val))
    have hG_eq : G = (fun r : (Fin (k + 1) → S) × PointConfig S ↦
        ∑' x : distinctTuples m r.2.pts, F' (r.1, x.val, r.2.eraseSet (range x.val))) ∘ mapG := by
      ext ⟨⟨a, ω⟩, y⟩; refine tsum_congr fun x ↦ ?_
      have h1 : Fin.init (Fin.snoc (α := fun _ ↦ S) a y) = a := by ext i; simp [Fin.init]
      dsimp only [G, F', mapG, Function.comp_apply]; rw [h1, Fin.snoc_last]
    convert (measurable_tsum_pts_prod ((Fin k → S) × PointConfig S)
      (hG_eq ▸ (ih hF').comp hmapG)).comp (measurable_id.prodMk measurable_snd) using 1
    ext ⟨a, ω⟩; exact tsum_distinctTuples_succ_eq ω (fun z η ↦ F (a, z, η))

end StandardBorelAndMeasurability

/-! ### Poisson configuration laws and window restrictions -/

section PoissonConfigDefs

variable {S : Type*} [TopologicalSpace S] [Bornology S] [MeasurableSpace S]

/-- Canonical Poisson configuration measure `(z • ν).poissonLaw.map PointConfig.ofMeasure`. -/
def poissonConfigMeasure (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν] : Measure (PointConfig S) :=
  ((z • ν).poissonLaw).map PointConfig.ofMeasure

/-- Defining equation for `poissonConfigMeasure`. -/
theorem poissonConfigMeasure_def (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν] :
    poissonConfigMeasure z ν = ((z • ν).poissonLaw).map PointConfig.ofMeasure := (rfl)

/-- Window Poisson configuration measure `(poissonConfigMeasure z ν).map (window Λ)` on Borel `Λ`
(and `dirac empty` otherwise). -/
def windowPoissonConfigMeasure (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν] (Λ : Set S) :
    Measure (PointConfig S) := by
  classical
  exact if MeasurableSet Λ then (poissonConfigMeasure z ν).map (PointConfig.window Λ)
    else Measure.dirac PointConfig.empty

/-- Defining equation for `windowPoissonConfigMeasure`. -/
theorem windowPoissonConfigMeasure_def (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν] (Λ : Set S) :
    windowPoissonConfigMeasure z ν Λ = by
      classical
      exact if MeasurableSet Λ then (poissonConfigMeasure z ν).map (PointConfig.window Λ)
        else Measure.dirac PointConfig.empty := (rfl)

/-- On Borel `Λ`, `windowPoissonConfigMeasure z ν Λ` is the `window Λ` pushforward of `π^z_ν`. -/
theorem windowPoissonConfigMeasure_of_measurableSet (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν]
    {Λ : Set S} (hΛ : MeasurableSet Λ) :
    windowPoissonConfigMeasure z ν Λ = (poissonConfigMeasure z ν).map (PointConfig.window Λ) := by
  rw [windowPoissonConfigMeasure_def]; simp [hΛ]

/-- Outside measurable windows, `windowPoissonConfigMeasure z ν Λ` equals `dirac empty`. -/
theorem windowPoissonConfigMeasure_of_not_measurableSet (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν]
    {Λ : Set S} (hΛ : ¬ MeasurableSet Λ) :
    windowPoissonConfigMeasure z ν Λ = Measure.dirac PointConfig.empty := by
  rw [windowPoissonConfigMeasure_def]; simp [hΛ]

/-- On the whole space `univ`, `windowPoissonConfigMeasure z ν univ` equals
`poissonConfigMeasure z ν`. -/
@[simp, grind =]
theorem windowPoissonConfigMeasure_univ (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν] :
    windowPoissonConfigMeasure z ν univ = poissonConfigMeasure z ν := by
  rw [windowPoissonConfigMeasure_of_measurableSet z ν MeasurableSet.univ,
    show (PointConfig.window (univ : Set S)) = id by ext ω; simp, Measure.map_id]

end PoissonConfigDefs

section PoissonConfigProperBasic

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

/-- On a proper metric Borel space, `poissonConfigMeasure z ν` is a probability measure on
`PointConfig S` for every sigma-finite reference measure `ν`. -/
instance instIsProbabilityMeasurePoissonConfigMeasure (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν] :
    IsProbabilityMeasure (poissonConfigMeasure z ν) :=
  (Measure.isProbabilityMeasure_map_iff PointConfig.measurable_ofMeasure.aemeasurable).mpr
    inferInstance

/-- On a proper metric Borel space, `poissonConfigMeasure 0 ν` concentrates at
`PointConfig.empty`. -/
@[simp, grind =] theorem poissonConfigMeasure_zero_left (ν : Measure S) [SigmaFinite ν] :
    poissonConfigMeasure 0 ν = Measure.dirac PointConfig.empty := by
  rw [poissonConfigMeasure_def, Measure.poissonLaw_congr (zero_smul ℝ≥0 ν),
    Measure.poissonLaw_zero, Measure.map_dirac' PointConfig.measurable_ofMeasure,
    PointConfig.ofMeasure_zero]

/-- On a proper metric Borel space, `poissonConfigMeasure z 0` concentrates at
`PointConfig.empty`. -/
@[simp, grind =] theorem poissonConfigMeasure_zero_right (z : ℝ≥0) :
    poissonConfigMeasure z (0 : Measure S) = Measure.dirac PointConfig.empty := by
  rw [poissonConfigMeasure_def, Measure.poissonLaw_congr (smul_zero z), Measure.poissonLaw_zero,
    Measure.map_dirac' PointConfig.measurable_ofMeasure, PointConfig.ofMeasure_zero]

/-- On a proper metric Borel space, `windowPoissonConfigMeasure z ν Λ` is a probability measure on
`PointConfig S` for every sigma-finite reference measure `ν` and window `Λ`. -/
instance instIsProbabilityMeasureWindowPoissonConfigMeasure (z : ℝ≥0) (ν : Measure S)
    [SigmaFinite ν] (Λ : Set S) : IsProbabilityMeasure (windowPoissonConfigMeasure z ν Λ) := by
  by_cases hΛ : MeasurableSet Λ
  · rw [windowPoissonConfigMeasure_of_measurableSet z ν hΛ]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_window_of_measurableSet hΛ).aemeasurable).mpr inferInstance
  · rw [windowPoissonConfigMeasure_of_not_measurableSet z ν hΛ]; infer_instance

/-- On a proper metric Borel space, `windowPoissonConfigMeasure 0 ν Λ` concentrates at
`PointConfig.empty`. -/
@[simp, grind =] theorem windowPoissonConfigMeasure_zero_left (ν : Measure S) [SigmaFinite ν]
    (Λ : Set S) : windowPoissonConfigMeasure 0 ν Λ = Measure.dirac PointConfig.empty := by
  by_cases hΛ : MeasurableSet Λ
  · rw [windowPoissonConfigMeasure_of_measurableSet 0 ν hΛ, poissonConfigMeasure_zero_left,
      Measure.map_dirac' (measurable_window_of_measurableSet hΛ), PointConfig.empty_window]
  · exact windowPoissonConfigMeasure_of_not_measurableSet 0 ν hΛ

/-- On a proper metric Borel space, `windowPoissonConfigMeasure z 0 Λ` concentrates at
`PointConfig.empty`. -/
@[simp, grind =] theorem windowPoissonConfigMeasure_zero_right (z : ℝ≥0) (Λ : Set S) :
    windowPoissonConfigMeasure z (0 : Measure S) Λ = Measure.dirac PointConfig.empty := by
  by_cases hΛ : MeasurableSet Λ
  · rw [windowPoissonConfigMeasure_of_measurableSet z 0 hΛ, poissonConfigMeasure_zero_right,
      Measure.map_dirac' (measurable_window_of_measurableSet hΛ), PointConfig.empty_window]
  · exact windowPoissonConfigMeasure_of_not_measurableSet z 0 hΛ

/-- On a proper metric Borel space, `windowPoissonConfigMeasure z ν ∅` concentrates at
`PointConfig.empty`. -/
@[simp, grind =]
theorem windowPoissonConfigMeasure_empty (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν] :
    windowPoissonConfigMeasure z ν ∅ = Measure.dirac PointConfig.empty := by
  rw [windowPoissonConfigMeasure_of_measurableSet z ν MeasurableSet.empty,
    show (PointConfig.window (∅ : Set S)) = fun _ : PointConfig S ↦ PointConfig.empty by ext; simp,
    Measure.map_const, measure_univ, one_smul]

/-- Under `windowPoissonConfigMeasure z ν W` (`MeasurableSet W`), `ω.window W = ω` a.s. -/
theorem windowPoissonConfigMeasure_window_eq_self (z : ℝ≥0) (ν : Measure S) [SigmaFinite ν]
    {W : Set S} (hW : MeasurableSet W) :
    windowPoissonConfigMeasure z ν W {ω : PointConfig S | ω.window W = ω} = 1 := by
  have hset : MeasurableSet {ω : PointConfig S | ω.window W = ω} :=
    measurableSet_eq_fun (measurable_window_of_measurableSet hW) measurable_id
  rw [windowPoissonConfigMeasure_of_measurableSet z ν hW, Measure.map_apply
    (measurable_window_of_measurableSet hW) hset, show PointConfig.window W ⁻¹'
      {ω : PointConfig S | ω.window W = ω} = univ by ext ω; simp [PointConfig.window_window],
    measure_univ]

end PoissonConfigProperBasic

/-! ### Simplicity, spatial splicing, and multivariate Slivnyak–Mecke calculus -/

section AtomlessLocallyFinite

/-- On a proper metric Borel space, the canonical Poisson random-measure law `Λ.poissonLaw` of any
locally finite atomless (`[NullSingletonClass Λ]`) intensity `Λ` concentrates on locally finite,
integer-valued, simple (`∀ x, μ {x} ≤ 1`) measures. -/
theorem ae_isSimpleLocallyFiniteIntegerValued_poissonLaw {S : Type*} [MetricSpace S]
    [ProperSpace S] [MeasurableSpace S] [BorelSpace S] (Λ : Measure S)
    [IsLocallyFiniteMeasure Λ] [NullSingletonClass Λ] :
    ∀ᵐ μ ∂Λ.poissonLaw, IsLocallyFiniteMeasure μ ∧ μ.IsIntegerValued ∧ ∀ x, μ {x} ≤ 1 := by
  have hprm := isPoissonRandomMeasure_poissonLaw Λ
  have hlf := hprm.ae_isLocallyFiniteMeasure; have hint := hprm.ae_isIntegerValued
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    have hball (k : ℕ) : ∀ᵐ μ ∂Λ.poissonLaw, ∀ x ∈ Metric.closedBall x₀ k, μ {x} ≤ 1 := by
      let B : Set S := Metric.closedBall x₀ k
      have hBm : MeasurableSet B := measurableSet_closedBall
      have hBlt : Λ B < ∞ := (isCompact_closedBall x₀ k).measure_lt_top
      have hdiag : MeasurableSet {q : S × S | q.1 = q.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      let g : S × Measure S → ℝ≥0∞ := fun p ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        ({q : S × Measure S | q.2 B < ∞}.indicator
          (fun q ↦ ∫⁻ y in B, {r : S × S | r.1 = r.2}.indicator 1 (q.1, y) ∂q.2) p - 1)
      have hg : Measurable g := ((measurable_const.indicator hBm).comp measurable_fst).mul
        ((Measure.measurable_indicator_lt_top_setLIntegral_param hBm
          ((measurable_one.indicator hdiag).comp
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).sub measurable_const)
      have hdiag_int (x : S) (hxB : x ∈ B) (ν : Measure S) :
          ∫⁻ y in B, {r : S × S | r.1 = r.2}.indicator 1 (x, y) ∂ν = ν {x} := by
        have hpt (y : S) : {r : S × S | r.1 = r.2}.indicator (1 : S × S → ℝ≥0∞) (x, y) =
            ({x} : Set S).indicator 1 y := by by_cases h : x = y <;> simp [h, eq_comm]
        simp_rw [hpt]; rw [lintegral_indicator_one (measurableSet_singleton x),
          Measure.restrict_apply (measurableSet_singleton x),
          inter_eq_left.mpr (singleton_subset_iff.mpr hxB)]
      have hmecke := hprm.lintegral_mecke hg
      have hrhs : ∫⁻ x, ∫⁻ μ, g (x, id μ + Measure.dirac x) ∂Λ.poissonLaw ∂Λ = 0 := by
        refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
        have hx0 : ∀ᵐ μ ∂Λ.poissonLaw, μ {x} = 0 := by
          have hv := hprm.voidProb_eq (measurableSet_singleton x)
          rw [Measure.voidProb_def, measure_singleton, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
          rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_eq_fun
            (Measure.measurable_coe (measurableSet_singleton x)) measurable_const)).mpr hv
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [hprm.ae_lt_top hBm hBlt, hx0] with μ hμB hμx
        have hμB' : μ B < ∞ := hμB; rw [Pi.zero_apply]; by_cases hxB : x ∈ B
        · have haddB : (x, μ + Measure.dirac x) ∈ {q : S × Measure S | q.2 B < ∞} := by
            simp only [mem_ofPred_eq, add_apply, Measure.dirac_apply' x hBm,
              indicator_of_mem hxB, Pi.one_apply]
            exact ENNReal.add_lt_top.mpr ⟨hμB', ENNReal.one_lt_top⟩
          dsimp only [g, id_eq]; rw [indicator_of_mem hxB, one_mul, indicator_of_mem haddB,
            hdiag_int x hxB, add_apply, Measure.dirac_apply' x (measurableSet_singleton x),
            hμx, zero_add, indicator_of_mem (mem_singleton x), Pi.one_apply, tsub_self]
        · dsimp only [g]; rw [indicator_of_notMem hxB, zero_mul]
      rw [hrhs] at hmecke
      let Ψ : Measure S → ℝ≥0∞ := fun μ ↦
        {ν : Measure S | ν B < ∞}.indicator (fun ν ↦ ∫⁻ x in B, g (x, ν) ∂ν) μ
      have hΨ_ae := (lintegral_eq_zero_iff
        (Measure.measurable_indicator_lt_top_setLIntegral hBm hg)).mp (le_antisymm (by
          rw [← hmecke]; refine lintegral_mono_ae ((hprm.ae_lt_top hBm hBlt).mono fun μ hμB ↦ ?_)
          have hμB' : μ B < ∞ := hμB; dsimp only [Ψ, id_eq]; rw [indicator_of_mem hμB']
          exact setLIntegral_le_lintegral B _) bot_le)
      filter_upwards [hprm.ae_lt_top hBm hBlt, hint, hΨ_ae] with μ hμB hμint hΨ0
      have hμB' : μ B < ∞ := hμB; have hμint' : μ.IsIntegerValued := hμint
      intro x hxB; by_contra hxgt
      have hx2 : 2 ≤ μ {x} := by
        have hlt : 1 < μ {x} := not_le.mp hxgt
        obtain ⟨n, hn⟩ := hμint'.exists_eq_natCast (measurableSet_singleton x)
          ((measure_mono (singleton_subset_iff.mpr hxB)).trans_lt hμB')
        rw [hn] at hlt ⊢; have hn1 : 1 < n := by exact_mod_cast hlt
        exact_mod_cast (show 2 ≤ n by omega)
      have hgx : 1 ≤ g (x, μ) := by
        have hmem : (x, μ) ∈ {q : S × Measure S | q.2 B < ∞} := hμB'
        dsimp only [g]; rw [indicator_of_mem hxB, one_mul, indicator_of_mem hmem, hdiag_int x hxB]
        exact ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top (by rwa [one_add_one_eq_two])
      have hpos : 0 < Ψ μ := by
        dsimp only [Ψ]; rw [indicator_of_mem hμB']
        calc (0 : ℝ≥0∞) < μ {x} := zero_lt_two.trans_le hx2
          _ = ∫⁻ y in B, ({x} : Set S).indicator 1 y ∂μ := (hdiag_int x hxB μ).symm.trans
              (setLIntegral_congr_fun hBm fun y _ ↦ by by_cases h : x = y <;> simp [h, eq_comm])
          _ ≤ ∫⁻ y in B, g (y, μ) ∂μ := setLIntegral_mono
              (hg.comp (measurable_id.prodMk measurable_const)) fun y _ ↦ by
                by_cases hyx : y = x
                · subst hyx; simpa using hgx
                · rw [indicator_of_notMem (fun h ↦ hyx (mem_singleton_iff.mp h))]; exact bot_le
      exact hpos.ne' hΨ0
    filter_upwards [hlf, hint, ae_all_iff.mpr hball] with μ hμlf hμint hμb
    exact ⟨hμlf, hμint, fun x ↦
      let ⟨k, hk⟩ := exists_nat_ge (dist x x₀); hμb k x (Metric.mem_closedBall.mpr hk)⟩
  · have : IsEmpty S := not_nonempty_iff.mp hne
    filter_upwards [hlf, hint] with μ hμlf hμint
    exact ⟨hμlf, hμint, fun x ↦ IsEmpty.elim ‹_› x⟩

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
variable (z : ℝ≥0) (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]

/-- Under `poissonConfigMeasure z ν`, `toMeasure` is a Poisson random measure (`z • ν`). -/
theorem isPoissonRandomMeasure_toMeasure_poissonConfigMeasure :
    IsPoissonRandomMeasure (poissonConfigMeasure z ν) PointConfig.toMeasure (z • ν) := by
  have : NullSingletonClass (z • ν) := ⟨fun x ↦ by simp⟩
  have hae : (id : Measure S → Measure S) =ᵐ[(z • ν).poissonLaw]
      PointConfig.toMeasure ∘ PointConfig.ofMeasure := by
    filter_upwards [ae_isSimpleLocallyFiniteIntegerValued_poissonLaw (z • ν)] with μ
      ⟨hlf, hint, hsimp⟩
    have : IsLocallyFiniteMeasure μ := hlf; exact (PointConfig.toMeasure_ofMeasure hint hsimp).symm
  exact ((isPoissonRandomMeasure_poissonLaw (z • ν)).congr
      (PointConfig.measurable_toMeasure.comp PointConfig.measurable_ofMeasure)
      hae).of_identDistrib PointConfig.measurable_toMeasure
    ⟨(PointConfig.measurable_toMeasure.comp PointConfig.measurable_ofMeasure).aemeasurable,
      PointConfig.measurable_toMeasure.aemeasurable, by
        rw [poissonConfigMeasure_def,
          Measure.map_map PointConfig.measurable_toMeasure PointConfig.measurable_ofMeasure]⟩

/-- Pushforward of `poissonConfigMeasure z ν` along `toMeasure` equals `(z • ν).poissonLaw`. -/
@[simp, grind =] theorem map_toMeasure_poissonConfigMeasure :
    (poissonConfigMeasure z ν).map PointConfig.toMeasure = (z • ν).poissonLaw :=
  (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν).map_eq_poissonLaw

/-- Under `windowPoissonConfigMeasure z ν W` (`MeasurableSet W`), `toMeasure` has intensity
`(z • ν).restrict W`. -/
theorem isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure {W : Set S}
    (hW : MeasurableSet W) :
    IsPoissonRandomMeasure (windowPoissonConfigMeasure z ν W) PointConfig.toMeasure
      ((z • ν).restrict W) := by
  rw [windowPoissonConfigMeasure_of_measurableSet z ν hW]
  have hres := (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν).restrict hW
  rw [show (fun ω : PointConfig S ↦ ω.toMeasure.restrict W) =
      PointConfig.toMeasure ∘ PointConfig.window W from
    funext fun ω ↦ (ω.toMeasure_window hW).symm] at hres
  exact hres.of_identDistrib PointConfig.measurable_toMeasure
    ⟨(PointConfig.measurable_toMeasure.comp (measurable_window_of_measurableSet hW)).aemeasurable,
      PointConfig.measurable_toMeasure.aemeasurable,
      (Measure.map_map PointConfig.measurable_toMeasure
        (measurable_window_of_measurableSet hW)).symm⟩

/-- For measurable `W`, `windowPoissonConfigMeasure z ν W` equals restricted `π^z_{ν|_W}`. -/
theorem windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict {W : Set S}
    (hW : MeasurableSet W) :
    windowPoissonConfigMeasure z ν W = poissonConfigMeasure z (ν.restrict W) := by
  have h1 := isPoissonRandomMeasure_toMeasure_windowPoissonConfigMeasure z ν hW
  have h2 : IsPoissonRandomMeasure (poissonConfigMeasure z (ν.restrict W))
      PointConfig.toMeasure ((z • ν).restrict W) := by
    rw [Measure.restrict_smul]; exact isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z _
  simpa only [Measure.map_map PointConfig.measurable_ofMeasure PointConfig.measurable_toMeasure,
    show PointConfig.ofMeasure ∘ (PointConfig.toMeasure : PointConfig S → Measure S) = id from
      funext PointConfig.ofMeasure_toMeasure, Measure.map_id] using
    congrArg (fun M : Measure (Measure S) ↦ M.map PointConfig.ofMeasure) (h1.map_eq h2)

/-- Void probability of a measurable window `W` under `poissonConfigMeasure z ν`. -/
theorem poissonConfigMeasure_inter_eq_empty {W : Set S} (hW : MeasurableSet W) :
    poissonConfigMeasure z ν {ω : PointConfig S | ω.pts ∩ W = ∅} =
      ENNReal.expNeg ((z : ℝ≥0∞) * ν W) := by
  have hv := (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν).voidProb_eq hW
  rw [Measure.voidProb_def] at hv; rw [show {ω : PointConfig S | ω.pts ∩ W = ∅} =
    {ω | ω.toMeasure W = 0} by ext ω; rw [mem_ofPred_eq, mem_ofPred_eq, ω.toMeasure_apply hW,
      ENat.toENNReal_eq_zero, encard_eq_zero], hv, smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- Void probability `{PointConfig.empty}` under `windowPoissonConfigMeasure z ν W`. -/
theorem windowPoissonConfigMeasure_singleton_empty {W : Set S} (hW : MeasurableSet W) :
    windowPoissonConfigMeasure z ν W {PointConfig.empty} =
      ENNReal.expNeg ((z : ℝ≥0∞) * ν W) := by
  rw [windowPoissonConfigMeasure_of_measurableSet z ν hW,
    Measure.map_apply (measurable_window_of_measurableSet hW)
      (measurableSet_singleton PointConfig.empty),
    show PointConfig.window W ⁻¹' {PointConfig.empty} = {ω : PointConfig S | ω.pts ∩ W = ∅} by
      ext ω; simp [PointConfig.ext_iff], poissonConfigMeasure_inter_eq_empty z ν hW]

/-- Spatial independence of `window W` and `window Wᶜ` under `poissonConfigMeasure z ν`. -/
theorem indepFun_window_compl_poissonConfigMeasure {W : Set S} (hW : MeasurableSet W) :
    IndepFun (PointConfig.window W) (PointConfig.window Wᶜ) (poissonConfigMeasure z ν) := by
  have hcomp := ((isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν).indepFun_restrict
    hW hW.compl disjoint_compl_right).comp
    PointConfig.measurable_ofMeasure PointConfig.measurable_ofMeasure
  have hw {V : Set S} (hV : MeasurableSet V) :
      PointConfig.ofMeasure ∘ (fun ω : PointConfig S ↦ ω.toMeasure.restrict V) =
        PointConfig.window V := funext fun ω ↦ by
    rw [Function.comp_apply, ← ω.toMeasure_window hV, PointConfig.ofMeasure_toMeasure]
  rwa [hw hW, hw hW.compl] at hcomp

/-- **Spatial concatenation splicing identity** across `PointConfig.concat W`. -/
theorem lintegral_poissonConfigMeasure_eq_concat {W : Set S} (hW : MeasurableSet W)
    {f : PointConfig S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂poissonConfigMeasure z ν =
      ∫⁻ γ, ∫⁻ ω, f (PointConfig.concat W ω γ)
        ∂windowPoissonConfigMeasure z ν W ∂poissonConfigMeasure z ν := by
  let P := poissonConfigMeasure z ν
  have hmW := measurable_window_of_measurableSet (S := S) hW
  have hmWc := measurable_window_of_measurableSet (S := S) hW.compl
  let g : PointConfig S × PointConfig S → ℝ≥0∞ := fun p ↦ f (PointConfig.concat W p.1 p.2)
  have hg : Measurable g := hf.comp (measurable_concat_of_measurableSet hW)
  have hlhs : ∫⁻ ω, f ω ∂P = ∫⁻ ω, g (ω.window W, ω.window Wᶜ) ∂P := lintegral_congr fun ω ↦ by
    dsimp only [g]; rw [PointConfig.concat_window_left, PointConfig.concat_window_compl_right,
      PointConfig.concat_self]
  rw [hlhs, ← lintegral_map hg (hmW.prodMk hmWc),
    (indepFun_window_compl_poissonConfigMeasure z ν hW).map_prod_eq_prod_map_map
      hmW.aemeasurable hmWc.aemeasurable,
    lintegral_prod_symm _ hg.aemeasurable, ← windowPoissonConfigMeasure_of_measurableSet z ν hW,
    lintegral_map hg.lintegral_prod_left' hmWc]
  exact lintegral_congr fun γ ↦ lintegral_congr fun ω ↦ by
    dsimp only [g]; rw [PointConfig.concat_window_compl_right]

/-- Any fixed `x : S` belongs to `ω.pts` with probability `0` under `poissonConfigMeasure z ν`. -/
theorem poissonConfigMeasure_mem_pts (x : S) :
    poissonConfigMeasure z ν {ω : PointConfig S | x ∈ ω.pts} = 0 := by
  have hv := poissonConfigMeasure_inter_eq_empty z ν (measurableSet_singleton x)
  rw [measure_singleton, mul_zero, ENNReal.expNeg_zero, ENNReal.coe_one] at hv
  have hc := (prob_compl_eq_zero_iff
    (measurableSet_pts_inter_eq_empty (measurableSet_singleton x))).mpr hv
  rwa [show ({ω : PointConfig S | ω.pts ∩ {x} = ∅})ᶜ = {ω : PointConfig S | x ∈ ω.pts} by
    ext ω; simp [inter_singleton_eq_empty]] at hc

/-- **Univariate unreduced Slivnyak–Mecke identity** on `PointConfig S`. -/
theorem lintegral_tsum_poissonConfigMeasure {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω)) ∂poissonConfigMeasure z ν =
      (z : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, F (x, ω.insertPt x) ∂poissonConfigMeasure z ν ∂ν := by
  let g : S × Measure S → ℝ≥0∞ := fun p ↦ F (p.1, PointConfig.ofMeasure p.2)
  have hg : Measurable g :=
    hF.comp (measurable_fst.prodMk (PointConfig.measurable_ofMeasure.comp measurable_snd))
  have hlhs : ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω)) ∂poissonConfigMeasure z ν =
      ∫⁻ ω, ∫⁻ x, g (x, ω.toMeasure) ∂ω.toMeasure ∂poissonConfigMeasure z ν :=
    lintegral_congr fun ω ↦ by
      have hgx : Measurable fun x : S ↦ g (x, ω.toMeasure) :=
        hg.comp (measurable_id.prodMk measurable_const)
      rw [ω.lintegral_toMeasure hgx]
      exact tsum_congr fun x ↦ by dsimp only [g]; rw [PointConfig.ofMeasure_toMeasure]
  rw [hlhs, (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure z ν).lintegral_mecke hg,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  congr 1; refine lintegral_congr fun x ↦ ?_
  have hae : ∀ᵐ ω ∂poissonConfigMeasure z ν, x ∉ ω.pts := by
    rw [ae_iff]; simpa using poissonConfigMeasure_mem_pts z ν x
  refine lintegral_congr_ae (hae.mono fun ω hxnot ↦ ?_)
  have hto_ins : (ω.insertPt x).toMeasure = ω.toMeasure + Measure.dirac x := by
    ext A hA; rw [PointConfig.toMeasure_apply _ hA, add_apply, PointConfig.toMeasure_apply _ hA,
      Measure.dirac_apply' x hA]; by_cases hxA : x ∈ A
    · rw [show (ω.insertPt x).pts ∩ A = insert x (ω.pts ∩ A) by
          ext y; simp; by_cases h : y = x <;> simp [h, hxA],
        encard_insert_of_notMem (fun h : x ∈ ω.pts ∩ A ↦ hxnot h.1), ENat.toENNReal_add,
        ENat.toENNReal_one, indicator_of_mem hxA, Pi.one_apply]
    · rw [show (ω.insertPt x).pts ∩ A = ω.pts ∩ A by
          ext y; simp; by_cases h : y = x <;> simp [h, hxA], indicator_of_notMem hxA, add_zero]
  dsimp only [g]; rw [← hto_ins, PointConfig.ofMeasure_toMeasure]

/-- **Univariate reduced Slivnyak–Mecke identity** on `PointConfig S`. -/
theorem lintegral_tsum_erasePt_poissonConfigMeasure {F : S × PointConfig S → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂poissonConfigMeasure z ν =
      (z : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, F (x, ω) ∂poissonConfigMeasure z ν ∂ν := by
  have hm := lintegral_tsum_poissonConfigMeasure z ν
    (hF.comp (measurable_fst.prodMk measurable_erasePt_pair))
  dsimp only [Function.comp_apply] at hm; rw [hm]; congr 1; refine lintegral_congr fun x ↦ ?_
  have hae : ∀ᵐ ω ∂poissonConfigMeasure z ν, x ∉ ω.pts := by
    rw [ae_iff]; simpa using poissonConfigMeasure_mem_pts z ν x
  exact lintegral_congr_ae (hae.mono fun ω hxnot ↦ by
    dsimp only; rw [PointConfig.erasePt_insertPt_of_notMem hxnot])

private lemma lintegral_pi_fin_snoc {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (m : ℕ) {h : (Fin (m + 1) → X) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w : Fin (m + 1) → X, h w ∂Measure.pi (fun _ ↦ μ) =
      ∫⁻ y : X, ∫⁻ x : Fin m → X, h (Fin.snoc x y) ∂Measure.pi (fun _ ↦ μ) ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm
  rw [← hmp.lintegral_comp hh, lintegral_prod (fun p ↦ h (e p)) (hh.comp e.measurable).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_; congr 1; ext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

/-- **Multivariate reduced Slivnyak–Mecke identity** on `PointConfig S` for all `m : ℕ`. -/
theorem lintegral_tsum_distinctTuples_poissonConfigMeasure (m : ℕ) :
    ∀ {F : (Fin m → S) × PointConfig S → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, (∑' x : distinctTuples m ω.pts, F (x.val, ω.eraseSet (range x.val)))
          ∂poissonConfigMeasure z ν =
        (z : ℝ≥0∞) ^ m * ∫⁻ x : Fin m → S, ∫⁻ ω, F (x, ω)
          ∂poissonConfigMeasure z ν ∂Measure.pi (fun _ ↦ ν) := by
  induction m with
  | zero =>
    intro F hF
    have hlhs : (fun ω : PointConfig S ↦
        ∑' x : distinctTuples 0 ω.pts, F (x.val, ω.eraseSet (range x.val))) =
        fun ω ↦ F (Fin.elim0, ω) := funext fun ω ↦ by
      rw [tsum_eq_single ⟨Fin.elim0, by simp [distinctTuples_zero]⟩
        (fun u hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i))))]
      simp [range_eq_empty]
    have hpi0 : Measure.pi (fun _ : Fin 0 ↦ ν) = Measure.dirac Fin.elim0 := by
      simpa [MeasurableEquiv.map_map_symm,
        Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → S) Unit).symm.measurable,
        Subsingleton.elim ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → S) Unit).symm ()) Fin.elim0]
        using congrArg (fun M ↦ M.map (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → S) Unit).symm)
          (measurePreserving_pi_empty (fun _ : Fin 0 ↦ ν)).map_eq
    rw [hlhs, pow_zero, one_mul, hpi0, lintegral_dirac' Fin.elim0 hF.lintegral_prod_right']
  | succ m ih =>
    intro F hF
    have hlhs : (fun ω : PointConfig S ↦
        ∑' w : distinctTuples (m + 1) ω.pts, F (w.val, ω.eraseSet (range w.val))) =
        fun ω ↦ ∑' y : ω.pts, ∑' x : distinctTuples m (ω.erasePt y.val).pts,
          F (Fin.snoc x.val y.val, (ω.erasePt y.val).eraseSet (range x.val)) :=
      funext fun ω ↦ tsum_distinctTuples_succ_eq ω (fun w η ↦ F (w, η))
    let F_fin : (Fin 1 → S) × (Fin m → S) × PointConfig S → ℝ≥0∞ :=
      fun q ↦ F (Fin.snoc q.2.1 (q.1 0), q.2.2)
    have hG : Measurable fun p : S × PointConfig S ↦ ∑' x : distinctTuples m p.2.pts,
        F_fin (fun _ ↦ p.1, x.val, p.2.eraseSet (range x.val)) :=
      (measurable_tsum_distinctTuples_fin m (hF.comp ((measurable_snoc_pair
        (measurable_fst.comp measurable_snd) ((measurable_pi_apply 0).comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))).comp
        ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk measurable_snd)
    rw [hlhs, show (fun ω : PointConfig S ↦ ∑' y : ω.pts, ∑' x : distinctTuples m
          (ω.erasePt y.val).pts, F (Fin.snoc x.val y.val, (ω.erasePt y.val).eraseSet
              (range x.val))) =
        fun ω ↦ ∑' y : ω.pts, (fun p : S × PointConfig S ↦ ∑' x : distinctTuples m p.2.pts,
          F_fin (fun _ ↦ p.1, x.val, p.2.eraseSet (range x.val))) (y.val, ω.erasePt y.val) from rfl,
      lintegral_tsum_erasePt_poissonConfigMeasure z ν hG]
    simp_rw [show ∀ y : S, ∫⁻ η, (∑' x : distinctTuples m η.pts,
        F_fin (fun _ ↦ y, x.val, η.eraseSet (range x.val))) ∂poissonConfigMeasure z ν =
        (z : ℝ≥0∞) ^ m * ∫⁻ x : Fin m → S, ∫⁻ ω, F (Fin.snoc x y, ω)
          ∂poissonConfigMeasure z ν ∂Measure.pi (fun _ ↦ ν) from fun y ↦
      ih (hF.comp ((measurable_snoc_pair measurable_fst measurable_const).prodMk measurable_snd))]
    have hinter_m : Measurable fun x : Fin (m + 1) → S ↦
        ∫⁻ ω, F (x, ω) ∂poissonConfigMeasure z ν := hF.lintegral_prod_right'
    have hy_m : Measurable fun y : S ↦ ∫⁻ x : Fin m → S, ∫⁻ ω, F (Fin.snoc x y, ω)
        ∂poissonConfigMeasure z ν ∂Measure.pi (fun _ ↦ ν) :=
      (hinter_m.comp (measurable_snoc_pair measurable_snd measurable_fst)).lintegral_prod_right'
    rw [lintegral_const_mul _ hy_m, ← mul_assoc, ← pow_succ', lintegral_pi_fin_snoc ν m hinter_m]

private lemma measurable_union_range_pair (m : ℕ) :
    Measurable fun p : (Fin m → S) × PointConfig S ↦
      p.2.union ⟨range p.1, IsLocallyFiniteSet.of_finite (Set.finite_range p.1)⟩ := by
  induction m with
  | zero =>
    convert (measurable_snd : Measurable (Prod.snd : (Fin 0 → S) × PointConfig S → _)) using 1
    ext ⟨u, ω⟩ y; simp [range_eq_empty]
  | succ m ih =>
    convert measurable_insertPt_pair.comp (((measurable_pi_apply (Fin.last m)).comp
      measurable_fst).prodMk (ih.comp ((measurable_init_fst m).prodMk measurable_snd))) using 1
    ext ⟨u, ω⟩ y; simp [range_fin_succ_eq_insert u, union_insert]

/-- **Multivariate unreduced Slivnyak–Mecke identity** on `PointConfig S` for all `m : ℕ`. -/
theorem lintegral_tsum_distinctTuples_unreduced_poissonConfigMeasure (m : ℕ)
    {F : (Fin m → S) × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : distinctTuples m ω.pts, F (x.val, ω)) ∂poissonConfigMeasure z ν =
      (z : ℝ≥0∞) ^ m * ∫⁻ x : Fin m → S, ∫⁻ ω,
        F (x, ω.union ⟨range x, IsLocallyFiniteSet.of_finite (Set.finite_range x)⟩)
        ∂poissonConfigMeasure z ν ∂Measure.pi (fun _ ↦ ν) := by
  let G : (Fin m → S) × PointConfig S → ℝ≥0∞ := fun p ↦
    F (p.1, p.2.union ⟨range p.1, IsLocallyFiniteSet.of_finite (Set.finite_range p.1)⟩)
  have hlhs : ∫⁻ ω, (∑' x : distinctTuples m ω.pts, F (x.val, ω)) ∂poissonConfigMeasure z ν =
      ∫⁻ ω, (∑' x : distinctTuples m ω.pts, G (x.val, ω.eraseSet (range x.val)))
        ∂poissonConfigMeasure z ν := lintegral_congr fun ω ↦ tsum_congr fun x ↦ by
    have hrec : (ω.eraseSet (range x.val)).union
        ⟨range x.val, IsLocallyFiniteSet.of_finite (Set.finite_range x.val)⟩ = ω := by
      ext y; simp only [PointConfig.pts_union, PointConfig.pts_eraseSet, mem_union, mem_sdiff]
      exact ⟨fun h ↦ h.elim And.left fun hx ↦ (mem_distinctTuples_iff.mp x.property).2 hx,
        fun hy ↦ (Classical.em (y ∈ range x.val)).elim Or.inr fun hx ↦ Or.inl ⟨hy, hx⟩⟩
    dsimp only [G]; rw [hrec]
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (measurable_union_range_pair m))
  rw [hlhs, lintegral_tsum_distinctTuples_poissonConfigMeasure z ν m hG]

end AtomlessLocallyFinite

/-! ### Domain-authentic specialization and non-vacuity witness on `ℝ` -/

section RealWitness

/-- On `ℝ`, `windowPoissonConfigMeasure z volume (Icc 0 1)` gives `{empty}` mass `exp(-z)`. -/
theorem windowPoissonConfigMeasure_Icc_zero_one_singleton_empty_real (z : ℝ≥0) :
    windowPoissonConfigMeasure z (volume : Measure ℝ) (Icc 0 1) {PointConfig.empty} =
      ENNReal.expNeg z := by
  simp [windowPoissonConfigMeasure_singleton_empty z (volume : Measure ℝ) measurableSet_Icc]

/-- Non-vacuity and non-degeneracy witness on `[Nontrivial ℝ]`: at `z = 1` on `[0, 1] ⊆ ℝ`,
`windowPoissonConfigMeasure` assigns void probability strictly between `0` and `1`. -/
theorem exists_windowPoissonConfigMeasure_singleton_empty_pos_lt_one_real :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MetricSpace S) (_ : ProperSpace S)
      (_ : MeasurableSpace S) (_ : BorelSpace S) (ν : Measure S)
      (_ : IsLocallyFiniteMeasure ν) (_ : NullSingletonClass ν) (W : Set S),
      MeasurableSet W ∧
        0 < windowPoissonConfigMeasure 1 ν W {PointConfig.empty} ∧
        windowPoissonConfigMeasure 1 ν W {PointConfig.empty} < 1 := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    volume, inferInstance, inferInstance, Icc 0 1, measurableSet_Icc, ?_, ?_⟩
  · rw [windowPoissonConfigMeasure_Icc_zero_one_singleton_empty_real 1]; simp [pos_iff_ne_zero]
  · rw [windowPoissonConfigMeasure_Icc_zero_one_singleton_empty_real 1]
    simpa using ENNReal.expNeg_lt_one (x := (1 : ℝ≥0∞)) one_ne_zero

end RealWitness

end ProbabilityTheory

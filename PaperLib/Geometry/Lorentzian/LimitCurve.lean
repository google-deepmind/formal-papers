/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LipschitzCausal

import PaperLib.Geometry.Lorentzian.WickMetric
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.EMetricSpace.Ascoli
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Lorentzian Limit Curve Theorems

Arzelà--Ascoli curve extraction on `WithMetric g_R` and the Lorentzian limit curve theorem for
locally Lipschitz future-pointing causal curves.

## Main declarations

* `PaperLib.Geometry.Lorentzian.exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith_withMetric`
* `PaperLib.Geometry.Lorentzian.exists_subseq_tendstoUniformlyOn_Ici_of_lipschitzOnWith_withMetric`
* `PaperLib.Geometry.Lorentzian.isLipFutureCausalCurveOn_of_tendstoUniformlyOn_Icc`
* `PaperLib.Geometry.Lorentzian.isLipFutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn`

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter MeasureTheory Metric Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace PaperLib.Geometry.Lorentzian

section LimitCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

private theorem exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
    {Y : Type*} [MetricSpace Y] {s : Set ℝ} (hs : IsCompact s) {f : ℕ → ℝ → Y} {C : ℝ≥0}
    (hf : ∀ n, LipschitzOnWith C (f n) s)
    (hcomp : ∀ t ∈ s, ∃ K : Set Y, IsCompact K ∧ ∀ n, f n t ∈ K) :
    ∃ (u : ℝ → Y) (φ : ℕ → ℕ),
      StrictMono φ ∧ LipschitzOnWith C u s ∧
      TendstoUniformlyOn (fun k ↦ f (φ k)) u atTop s := by
  classical
  rcases eq_empty_or_nonempty s with rfl | hs_ne
  · exact ⟨fun _ ↦ f 0 0, id, strictMono_id, by simp, by simp [tendstoUniformlyOn_empty]⟩
  let _ : Nonempty ↥s := hs_ne.to_subtype
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (↥s)
  obtain ⟨e, he⟩ := hDc.exists_eq_range hD.nonempty
  have hdiag : ∀ j (ψ : ℕ → ℕ), StrictMono ψ → ∃ y : Y, ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      Tendsto (fun n ↦ f (ψ (ψ' n)) (e j).val) atTop (𝓝 y) := fun j ψ _ ↦ by
    obtain ⟨K, hK, hmem⟩ := hcomp (e j).val (e j).property
    obtain ⟨y, _, ψ', hψ', hy⟩ := hK.isSeqCompact (fun n ↦ hmem (ψ n))
    exact ⟨y, ψ', hψ', hy⟩
  obtain ⟨φ, hφ_mono, hφ_conv⟩ :=
    TauCeti.extraction_forall_exists_tendsto (x := fun j n ↦ f n (e j).val) hdiag
  choose y hy using hφ_conv
  have hlip_dist : ∀ n {t₁ t₂}, t₁ ∈ s → t₂ ∈ s → dist (f n t₁) (f n t₂) ≤ C * dist t₁ t₂ :=
    fun n {t₁ t₂} ht₁ ht₂ ↦ by
      simpa only [edist_dist, ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)] using hf n ht₁ ht₂
  have hcauchy_pt : ∀ t ∈ s, CauchySeq (fun k ↦ f (φ k) t) := fun t ht ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨⟨z, hz⟩, hzD, hzt⟩ := Metric.mem_closure_iff.mp
      (hD.closure_eq ▸ mem_univ (⟨t, ht⟩ : ↥s)) (ε / (3 * (C + 1 : ℝ))) (by positivity)
    obtain ⟨j, hj_eq⟩ := he ▸ hzD
    have hj_dist : dist (e j).val t < ε / (3 * (C + 1 : ℝ)) := by
      rw [show (e j).val = z from congrArg Subtype.val hj_eq]
      simpa [Subtype.dist_eq, dist_comm] using hzt
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hy j).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hC_bound : (C : ℝ) * dist (e j).val t < ε / 3 := calc
      (C : ℝ) * dist (e j).val t ≤ (C : ℝ) * (ε / (3 * (C + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hj_dist.le C.coe_nonneg
      _ < (C + 1 : ℝ) * (ε / (3 * (C + 1 : ℝ))) := by gcongr; linarith
      _ = ε / 3 := by field_simp
    calc dist (f (φ m) t) (f (φ n) t)
        ≤ dist (f (φ m) t) (f (φ m) (e j).val) + dist (f (φ m) (e j).val) (f (φ n) (e j).val) +
            dist (f (φ n) (e j).val) (f (φ n) t) := dist_triangle4 _ _ _ _
      _ < ε := by
          have hm1 := hlip_dist (φ m) ht (e j).property
          have hn1 := hlip_dist (φ n) (e j).property ht
          rw [dist_comm t (e j).val] at hm1
          linarith [hN m hm n hn]
  have hlim_ex : ∀ t ∈ s, ∃ z : Y, Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 z) := fun t ht ↦ by
    obtain ⟨K, hK, hmem⟩ := hcomp t ht
    obtain ⟨z, _, ψ', hψ', hz⟩ := hK.isSeqCompact (fun k ↦ hmem (φ k))
    exact ⟨z, tendsto_nhds_of_cauchySeq_of_subseq (hcauchy_pt t ht) hψ'.tendsto_atTop hz⟩
  choose u_s hu_s using fun t : ↥s ↦ hlim_ex t.val t.property
  let u : ℝ → Y := fun t ↦ if ht : t ∈ s then u_s ⟨t, ht⟩ else f 0 0
  have hu_tend : ∀ t ∈ s, Tendsto (fun k ↦ f (φ k) t) atTop (𝓝 (u t)) := fun t ht ↦ by
    have heq : u t = u_s ⟨t, ht⟩ := by dsimp only [u]; split_ifs; rfl
    rw [heq]; exact hu_s ⟨t, ht⟩
  have hu_lip : LipschitzOnWith C u s := fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)]
    exact le_of_tendsto (Filter.Tendsto.dist (hu_tend t₁ ht₁) (hu_tend t₂ ht₂))
      (Eventually.of_forall fun k ↦ hlip_dist (φ k) ht₁ ht₂)
  have hequi : EquicontinuousOn (fun k ↦ f (φ k)) s := fun t ht U hU ↦ by
    obtain ⟨ε, hε, hUε⟩ := Metric.mem_uniformity_dist.mp hU
    refine inter_mem_nhdsWithin s (Metric.ball_mem_nhds t (by positivity : 0 < ε / (C + 1)))
      |> Filter.mem_of_superset <| fun s' ⟨hs'_s, hs'_ball⟩ k ↦ hUε ?_
    rw [Metric.mem_ball, dist_comm s' t] at hs'_ball
    calc dist (f (φ k) t) (f (φ k) s') ≤ C * dist t s' := hlip_dist (φ k) ht hs'_s
      _ ≤ (C : ℝ) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hs'_ball.le C.coe_nonneg
      _ < (C + 1 : ℝ) * (ε / (C + 1)) := by gcongr; linarith
      _ = ε := by field_simp
  exact ⟨u, φ, hφ_mono, hu_lip, hequi.tendstoUniformlyOn_of_tendsto hs hu_tend⟩

/-- **Arzelà--Ascoli extraction on `[a, b]` into a compact set.** Every sequence of curves
`β_n : ℝ → X` mapping `[a, b]` into a compact set `K` and `C`-Lipschitz into `WithMetric g_R`
admits a strictly increasing subsequence converging uniformly on `[a, b]` to a `C`-Lipschitz curve
`β : ℝ → X` mapping `[a, b]` into `K`. -/
theorem exists_subseq_tendstoUniformlyOn_Icc_of_lipschitzOnWith_withMetric [T2Space X]
    [PreconnectedSpace X]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {K : Set X} (hK : IsCompact K) {a b : ℝ} {C : ℝ≥0} {β_seq : ℕ → ℝ → X}
    (hmaps : ∀ n, MapsTo (β_seq n) (Icc a b) K)
    (hlip : ∀ n,
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ β_seq n) (Icc a b)) :
    ∃ (β : ℝ → X) (φ : ℕ → ℕ),
      StrictMono φ ∧ MapsTo β (Icc a b) K ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ β) (Icc a b) ∧
        TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc a b)) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  let K_w : Set (WithMetric g_R) := WithMetric.toWithMetric g_R '' K
  have hK_w : IsCompact K_w := hK.image WithMetric.continuous_toWithMetric
  obtain ⟨u, φ, hφ, hu_lip, hu_unif⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
    isCompact_Icc (f := fun n ↦ WithMetric.toWithMetric g_R ∘ β_seq n) hlip
    fun t ht ↦ ⟨K_w, hK_w, fun n ↦ mem_image_of_mem _ (hmaps n ht)⟩
  refine ⟨WithMetric.ofWithMetric ∘ u, φ, hφ, fun t ht ↦ ?_, hu_lip, hu_unif⟩
  obtain ⟨x, hxK, hxu⟩ := hK_w.isClosed.mem_of_tendsto (hu_unif.tendsto_at ht)
    (Eventually.of_forall fun k ↦ mem_image_of_mem _ (hmaps (φ k) ht))
  change WithMetric.ofWithMetric (u t) ∈ K
  rwa [← hxu]

/-- **Arzelà--Ascoli extraction on `[0, ∞)` in a complete manifold.** Every sequence of curves
`β_n : ℝ → X` with `β_n 0 = p` that are `C`-Lipschitz on `[0, ∞)` into a complete Riemannian
manifold `WithMetric g_R` admits a strictly increasing subsequence converging uniformly on every
compact interval `[0, T]` (`T > 0`) to a `C`-Lipschitz curve `β : ℝ → X` with `β 0 = p`. -/
theorem exists_subseq_tendstoUniformlyOn_Ici_of_lipschitzOnWith_withMetric [T2Space X]
    [PreconnectedSpace X] [I.Boundaryless]
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (hcomp :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      CompleteSpace (WithMetric g_R))
    (p : X) {C : ℝ≥0} {β_seq : ℕ → ℝ → X} (h0 : ∀ n, β_seq n 0 = p)
    (hlip : ∀ n,
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ β_seq n) (Ici 0)) :
    ∃ (β : ℝ → X) (φ : ℕ → ℕ),
      StrictMono φ ∧ β 0 = p ∧
      (let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
        LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ β) (Ici 0) ∧
        ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have _ : ProperSpace (WithMetric g_R) := properSpace_of_completeSpace I
  let p_w : WithMetric g_R := WithMetric.toWithMetric g_R p
  have hcomp_pt : ∀ t ∈ Ici (0 : ℝ), ∃ K : Set (WithMetric g_R),
      IsCompact K ∧ ∀ n, (WithMetric.toWithMetric g_R ∘ β_seq n) t ∈ K := fun t ht ↦
    ⟨closedBall p_w (C * t), isCompact_closedBall p_w (C * t), fun n ↦ by
      have h0n := hlip n (self_mem_Ici : (0 : ℝ) ∈ Ici 0) ht
      rwa [Function.comp_apply, Function.comp_apply, h0 n, edist_dist, edist_dist,
        ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul C.coe_nonneg, Real.dist_eq, zero_sub,
        abs_neg, abs_of_nonneg ht,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg ht), dist_comm] at h0n⟩
  have hextract_m : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (u : ℝ → WithMetric g_R) (ψ' : ℕ → ℕ), StrictMono ψ' ∧
        TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (ψ (ψ' k)))
          u atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ψ _ ↦
    let ⟨u, ψ', hψ', _, hunif⟩ := exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith
      isCompact_Icc (f := fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (ψ k))
      (fun k ↦ (hlip (ψ k)).mono Icc_subset_Ici_self)
      fun t ht ↦ let ⟨K, hK, hm⟩ := hcomp_pt t ht.1; ⟨K, hK, fun k ↦ hm (ψ k)⟩
    ⟨u, ψ', hψ', hunif⟩
  choose u_step ψ_step hψ_step hu_step using hextract_m
  let θ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun m ↦ Nat.rec
    ⟨ψ_step 0 id strictMono_id, hψ_step 0 id strictMono_id⟩
    (fun m θm ↦ ⟨θm.val ∘ ψ_step (m + 1) θm.val θm.property, θm.property.comp (hψ_step (m +
        1) θm.val θm.property)⟩) m
  have hθ_unif : ∀ m, ∃ u : ℝ → WithMetric g_R,
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq ((θ m).val k))
        u atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ match m with
    | 0 => ⟨u_step 0 id strictMono_id, hu_step 0 id strictMono_id⟩
    | m + 1 => ⟨u_step (m + 1) (θ m).val (θ m).property, hu_step (m + 1) (θ m).val (θ m).property⟩
  have hsub : ∀ m n, m ≤ n → ∀ a, ∃ b, a ≤ b ∧ (θ n).val a = (θ m).val b := fun m n hmn a ↦ by
    induction n, hmn using Nat.le_induction generalizing a with
    | base => exact ⟨a, le_rfl, rfl⟩
    | succ n _ ih =>
      obtain ⟨b, hab, hb⟩ := ih (ψ_step (n + 1) (θ n).val (θ n).property a)
      exact ⟨b, ((hψ_step _ _ _).id_le a).trans hab, hb⟩
  let φ : ℕ → ℕ := fun k ↦ (θ k).val k
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (θ k).property (((hψ_step (k + 1) (θ k).val (θ k).property).id_le (k +
        1)).trans_lt' k.lt_succ_self)
  have hconv_Icc : ∀ m : ℕ, ∃ u : ℝ → WithMetric g_R,
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq (φ k))
        u atTop (Icc 0 ((m + 1 : ℕ) : ℝ)) := fun m ↦ by
    obtain ⟨u, hu⟩ := hθ_unif m
    refine ⟨u, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N', hN'⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
    refine eventually_atTop.mpr ⟨max m N', fun k hk t ht ↦ ?_⟩
    obtain ⟨b, hkb, hbk⟩ := hsub m k (le_trans (le_max_left m N') hk) k
    simpa only [φ, hbk] using hN' b ((le_max_right m N').trans (hk.trans hkb)) t ht
  choose u_m hu_m using hconv_Icc
  have hpt : ∀ t ∈ Ici (0 : ℝ), ∃ z : WithMetric g_R,
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop (𝓝 z) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    exact ⟨u_m m t, (hu_m m).tendsto_at ⟨ht, hm.le.trans (by exact_mod_cast Nat.le_succ m)⟩⟩
  choose u_w hu_w using fun t : ↥(Ici (0 : ℝ)) ↦ hpt t.val t.property
  let β : ℝ → X := fun t ↦ if ht : 0 ≤ t then WithMetric.ofWithMetric (u_w ⟨t, ht⟩) else p
  have hβ_tend : ∀ t ∈ Ici (0 : ℝ),
      Tendsto (fun k ↦ WithMetric.toWithMetric g_R (β_seq (φ k) t)) atTop
        (𝓝 (WithMetric.toWithMetric g_R (β t))) := fun t ht ↦ by
    have hite : β t = WithMetric.ofWithMetric (u_w ⟨t, ht⟩) := by
      dsimp only [β]; split_ifs with h; exacts [rfl, (h ht).elim]
    rw [congrArg (WithMetric.toWithMetric g_R) hite]; exact hu_w ⟨t, ht⟩
  have hβ0 : β 0 = p := congrArg WithMetric.ofWithMetric (tendsto_nhds_unique
    (hβ_tend 0 self_mem_Ici) (by simpa only [h0] using tendsto_const_nhds))
  have hβ_lip : LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ β) (Ici 0) :=
    fun t₁ ht₁ t₂ ht₂ ↦ by
      rw [edist_dist, edist_dist, ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)]
      refine le_of_tendsto (Filter.Tendsto.dist (hβ_tend t₁ ht₁) (hβ_tend t₂ ht₂))
        (Eventually.of_forall fun k ↦ ?_)
      have hk := hlip (φ k) ht₁ ht₂
      rwa [edist_dist, edist_dist, ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul C.coe_nonneg,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg dist_nonneg)] at hk
  refine ⟨β, φ, hφ_mono, hβ0, hβ_lip, fun T _ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt T
  have hT_sub : Icc (0 : ℝ) T ⊆ Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) :=
    Icc_subset_Icc_right (hm.le.trans (by exact_mod_cast Nat.le_succ m))
  exact ((hu_m m).mono hT_sub).congr_right fun t ht ↦
    tendsto_nhds_unique ((hu_m m).tendsto_at (hT_sub ht)) (hβ_tend t ht.1)

/-! ### Lorentzian Limit Curve Theorem -/

private theorem ortho_seminorm_integral_le {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g) (x₀ : X) {a b : ℝ} (hab : a ≤ b)
    {z : ℝ → E} (hz_int : IntegrableOn z (Ioc a b))
    (hz_perp : ∀ r ∈ Ioc a b, g x₀ (τ_or x₀) (z r) = 0) :
    Real.sqrt (g x₀ (∫ r in a..b, z r : E) (∫ r in a..b, z r : E)) ≤
      ∫ r in a..b, Real.sqrt (g x₀ (z r) (z r)) := by
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let T₀ : E := τ_or x₀
  have hT : gE T₀ T₀ < 0 := τ_or.timelike x₀
  have hcs : ∀ u w : E, gE T₀ u = 0 → gE T₀ w = 0 → gE u w ^ 2 ≤ gE u u * gE w w :=
    fun u w hu hw ↦ by
      by_cases hu0 : u = 0; · subst hu0; simp
      have huu : 0 < gE u u := hg.pos_of_ortho_timelike hT hu hu0
      set t : ℝ := -gE u w / gE u u
      have hperp : gE T₀ (t • u + w) = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, hu, hw, mul_zero, add_zero]
      have hnn : 0 ≤ gE (t • u + w) (t • u + w) := hg.nonneg_of_ortho_timelike hT hperp
      have hcomm : gE w u = gE u w := g.apply_comm x₀ w u
      have hexpand : gE (t • u + w) (t • u + w) = t ^ 2 * gE u u + 2 * t * gE u w + gE w w := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hcomm]; ring
      have hcalc : (t ^ 2 * gE u u + 2 * t * gE u w + gE w w) * gE u u =
          gE u u * gE w w - gE u w ^ 2 := by dsimp only [t]; field_simp [huu.ne']; ring
      rw [hexpand] at hnn; nlinarith
  set Z : E := ∫ r in a..b, z r
  have hZ_perp : gE T₀ Z = 0 := by
    let L : E →L[ℝ] ℝ := gE T₀
    change L (∫ r in a..b, z r) = 0
    rw [← L.intervalIntegral_comp_comm
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hz_int),
      intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_zero_of_forall_eq_zero hz_perp
  have hZ_nn : 0 ≤ gE Z Z := hg.nonneg_of_ortho_timelike hT hZ_perp
  rcases eq_or_lt_of_le hZ_nn with hZ0 | hZ_pos
  · change Real.sqrt (gE Z Z) ≤ _
    rw [← hZ0, Real.sqrt_zero, intervalIntegral.integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _
  · set ℓ : E →L[ℝ] ℝ := gE Z
    have hℓ_bound : ∀ r ∈ Ioc a b,
        ℓ (z r) ≤ Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r)) := fun r hr ↦ by
      have hzr_nn : 0 ≤ gE (z r) (z r) := hg.nonneg_of_ortho_timelike hT (hz_perp r hr)
      have hmul : ℓ (z r) ^ 2 ≤ (Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hZ_nn, Real.sq_sqrt hzr_nn]
        exact hcs Z (z r) hZ_perp (hz_perp r hr)
      exact (abs_le_of_sq_le_sq' hmul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
    have hint_norm : IntegrableOn (fun r ↦ Real.sqrt (gE (z r) (z r))) (Ioc a b) := by
      refine (hz_int.norm.const_mul (Real.sqrt ‖gE‖)).mono'
        ((gE.continuous₂.comp (continuous_id.prodMk continuous_id)).sqrt.comp_aestronglyMeasurable
          hz_int.aestronglyMeasurable) (Eventually.of_forall fun r ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h3 : ‖(gE (z r)) (z r)‖ ≤ ‖gE‖ * ‖z r‖ ^ 2 := by
        nlinarith only [(gE (z r)).le_opNorm (z r), gE.le_opNorm (z r), norm_nonneg (z r)]
      refine (Real.sqrt_le_sqrt ((le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using h3))).trans_eq ?_
      rw [Real.sqrt_mul (ContinuousLinearMap.opNorm_nonneg gE), Real.sqrt_sq (norm_nonneg _)]
    have hmono : gE Z Z ≤ ∫ r in a..b, Real.sqrt (gE Z Z) * Real.sqrt (gE (z r) (z r)) := by
      have hℓ_int : ∫ r in a..b, ℓ (z r) = gE Z Z := by
        change ∫ r in a..b, ℓ (z r) = ℓ Z
        rw [← ℓ.intervalIntegral_comp_comm
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hz_int)]
      nth_rw 1 [← hℓ_int]
      rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_on (ℓ.integrable_comp hz_int)
        (hint_norm.const_mul (Real.sqrt (gE Z Z))) measurableSet_Ioc hℓ_bound
    rw [intervalIntegral.integral_const_mul] at hmono
    exact le_of_mul_le_mul_left (hmono.trans_eq' (Real.mul_self_sqrt hZ_nn).symm)
      (Real.sqrt_pos.mpr hZ_pos)

omit [FiniteDimensional ℝ E] in
private theorem hom_trivializationAt_bilin_continuousAt_and_eq
    (B : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : X ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : X ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    (x₀ : X) :
    ContinuousAt (fun y : X ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : X ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, B y⟩).2) x₀ ∧
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : X ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨x₀, B x₀⟩).2 = B x₀ ∧
    ∀ y ∈ (chartAt H x₀).source, ∀ u v : E,
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : X ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, B y⟩).2 u v =
        B y ((trivializationAt E (fun z : X ↦ TangentSpace I z) x₀).symmL ℝ y u)
          ((trivializationAt E (fun z : X ↦ TangentSpace I z) x₀).symmL ℝ y v) := by
  let e := trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
  have hcont := ((contMDiffAt_section_iff x₀).mp (hB x₀)).continuousAt
  have heval : ∀ y ∈ (chartAt H x₀).source, ∀ u v : E,
      (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun z : X ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, B y⟩).2 u v =
        B y (e.symmL ℝ y u) (e.symmL ℝ y v) := fun y hy u v ↦ by
    have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hy_base hy_base (mem_univ y)]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_apply]
    rw [← Trivialization.symmL_apply (R := ℝ) _ hy_base,
      ← Trivialization.symmL_apply (R := ℝ) _ hy_base]
  have hG0 : (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun z : X ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨x₀, B x₀⟩).2 = B x₀ := by
    ext u v
    rw [heval x₀ (mem_chart_source H x₀) u v]
    have hx₀_base : x₀ ∈ e.baseSet :=
      TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀
    have hsymm : ∀ w : E, e.symmL ℝ x₀ w = w := fun w ↦ by
      have h2 := Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hx₀_base
        (w : TangentSpace I x₀)
      rwa [continuousLinearMapAt_trivializationAt_self x₀ w] at h2
    rw [hsymm u, hsymm v]; rfl
  exact ⟨hcont, hG0, heval⟩

private theorem exists_nhds_chart_cone_bounds {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set X) (c₁ : ℝ),
      U ∈ 𝓝 x₀ ∧ U ⊆ (chartAt H x₀).source ∧ 0 < c₁ ∧
      ∀ y ∈ U, ∀ v : TangentSpace I y, IsFutureCausalVector τ_or y v →
        let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
        let T₀ : E := τ_or x₀
        let a₀ : ℝ := -g x₀ T₀ T₀
        let α : ℝ := (-g x₀ T₀ w) / a₀
        let P : E := w - α • T₀
        c₁ * Real.sqrt (g_R.inner y v v) ≤ -g x₀ T₀ w ∧
        Real.sqrt (g x₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * α := by
  let _ : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let gRE : E →L[ℝ] E →L[ℝ] ℝ := g_R.inner x₀
  let T₀ : E := τ_or x₀
  let a₀ : ℝ := -gE T₀ T₀
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  let e := trivializationAt E (fun z : X ↦ TangentSpace I z) x₀
  let G : X → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : X ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g y⟩).2
  let G_R : X → (E →L[ℝ] E →L[ℝ] ℝ) := fun y ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun z : X ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) x₀ ⟨y, g_R.inner y⟩).2
  obtain ⟨hG_cont, hG0, hG_eval⟩ :=
    hom_trivializationAt_bilin_continuousAt_and_eq (fun y ↦ g y) g.contMDiff x₀
  obtain ⟨hGR_cont, hGR0, hGR_eval⟩ :=
    hom_trivializationAt_bilin_continuousAt_and_eq (fun y ↦ g_R.inner y) g_R.contMDiff x₀
  let T_e : X → E := fun y ↦ (e ⟨y, τ_or.timeField y⟩).2
  have hTe_cont : ContinuousAt T_e x₀ :=
    (continuousAt_snd.comp (e.continuousAt (by
      rw [e.mem_source, TangentBundle.trivializationAt_baseSet (I := I) x₀]
      exact mem_chart_source H x₀))).comp τ_or.contMDiff.continuous.continuousAt
  have hTe0 : T_e x₀ = T₀ := by
    change (e (TotalSpace.mk' E x₀ (τ_or.timeField x₀))).2 = T₀
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e
        (TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ mem_chart_source H x₀),
      continuousLinearMapAt_trivializationAt_self]
  have hGT_cont : ContinuousAt (fun y ↦ G y (T_e y)) x₀ :=
    (hG_cont.clm_apply hTe_cont).congr (Eventually.of_forall fun _ ↦ rfl)
  obtain ⟨m_perp, hm_perp_pos, hm_perp⟩ :
      ∃ m_perp > 0, ∀ z : E, gE T₀ z = 0 → m_perp * ‖z‖ ^ 2 ≤ gE z z := by
    let K : Set E := Metric.sphere (0 : E) 1 ∩ {z : E | gE T₀ z = 0}
    have hz_unit : ∀ {z : E}, z ≠ 0 → gE T₀ z = 0 → (‖z‖⁻¹ • z) ∈ K := fun {z} hz0 hz ↦ ⟨by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)], by simp [hz]⟩
    by_cases hK : K.Nonempty
    · obtain ⟨z₀, hz₀, hz₀_min⟩ := ((isCompact_sphere (0 : E) 1).inter_right
        (isClosed_eq (gE T₀).continuous continuous_const)).exists_isMinOn hK
        (gE.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
      have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
        have hdist : dist z₀ 0 = 1 := Metric.mem_sphere.mp hz₀.1
        simp only [h0, dist_zero_left, norm_zero] at hdist; norm_num at hdist
      refine ⟨gE z₀ z₀, hg.pos_of_ortho_timelike (τ_or.timelike x₀) hz₀.2 hz₀_ne, fun z hz ↦ ?_⟩
      by_cases hz0 : z = 0
      · subst hz0; simp
      · have hlin : gE (‖z‖⁻¹ • z) (‖z‖⁻¹ • z) = ‖z‖⁻¹ ^ 2 * gE z z := by
          simp only [map_smul, smul_apply, smul_eq_mul]; ring
        have h1 := (hz₀_min (hz_unit hz0 hz)).trans_eq hlin
        rwa [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz0))] at h1
    · refine ⟨1, one_pos, fun z hz ↦ ?_⟩
      by_cases hz0 : z = 0; · subst hz0; simp
      · exact absurd ⟨‖z‖⁻¹ • z, hz_unit hz0 hz⟩ hK
  set δ₀ : ℝ := min (1 / (2 * (‖T₀‖ + 1))) (Real.sqrt (m_perp / (8 * a₀)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hδ₀_T : δ₀ * ‖T₀‖ ≤ 1 / 2 := calc
    δ₀ * ‖T₀‖ ≤ (1 / (2 * (‖T₀‖ + 1))) * (‖T₀‖ + 1) := by
      gcongr; exacts [min_le_left _ _, by linarith]
    _ = 1 / 2 := by field_simp
  have hδ₀_sq : a₀ * δ₀ ^ 2 ≤ m_perp / 8 := calc
    a₀ * δ₀ ^ 2 ≤ a₀ * (Real.sqrt (m_perp / (8 * a₀))) ^ 2 := by gcongr; exact min_le_right _ _
    _ = m_perp / 8 := by rw [Real.sq_sqrt (by positivity)]; field_simp
  set η₁ : ℝ := min (m_perp / 8) (a₀ * δ₀ / 2)
  set η₂ : ℝ := a₀ * δ₀ ^ 2 * (2 * ε + ε ^ 2)
  set η : ℝ := min η₁ η₂
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hev_G : ∀ᶠ y in 𝓝 x₀, ‖G y - gE‖ < η :=
    (Metric.tendsto_nhds.mp (show Tendsto G (𝓝 x₀) (𝓝 gE) by
      convert hG_cont.tendsto; exact hG0.symm) η hη_pos).mono fun y hy ↦ by
        simpa only [dist_eq_norm] using hy
  have hev_GT : ∀ᶠ y in 𝓝 x₀, ‖G y (T_e y) - gE T₀‖ < η := by
    have h0 : G x₀ (T_e x₀) = gE T₀ := by rw [show G x₀ = gE from hG0, hTe0]
    exact (Metric.tendsto_nhds.mp (h0 ▸ hGT_cont.tendsto) η hη_pos).mono fun y hy ↦ by
      simpa only [dist_eq_norm] using hy
  have hev_GR : ∀ᶠ y in 𝓝 x₀, ‖G_R y‖ < ‖gRE‖ + 1 :=
    hGR_cont.norm.eventually (Iio_mem_nhds (by dsimp only; rw [hGR0]; linarith))
  let U : Set X := (chartAt H x₀).source ∩
    ({y | ‖G y - gE‖ < η} ∩ ({y | ‖G y (T_e y) - gE T₀‖ < η} ∩ {y | ‖G_R y‖ < ‖gRE‖ + 1}))
  have hMR_pos : 0 < ‖gRE‖ + 1 := by positivity
  refine ⟨U, (a₀ * δ₀) / Real.sqrt (‖gRE‖ + 1),
    inter_mem (chart_source_mem_nhds H x₀) (inter_mem hev_G (inter_mem hev_GT hev_GR)),
    inter_subset_left, by positivity, ?_⟩
  rintro y ⟨hy_src, hyG, hyGT, hyGR⟩ v hv
  have hy_base : y ∈ e.baseSet := TangentBundle.trivializationAt_baseSet (I := I) x₀ ▸ hy_src
  set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
  have hv_eq : e.symmL ℝ y w = v := by
    have hw : e.continuousLinearMapAt ℝ y v = w :=
      TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hy_src ▸ rfl
    rw [← hw]; exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base v
  have hTe_eq : e.symmL ℝ y (T_e y) = τ_or.timeField y := by
    have h1 : e.continuousLinearMapAt ℝ y (τ_or.timeField y) = T_e y :=
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hy_base (τ_or.timeField y)
    rw [← h1]
    exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) e hy_base (τ_or.timeField y)
  have hG_err : |G y w w - gE w w| ≤ η * ‖w‖ ^ 2 := by
    have h3 : ‖((G y - gE) w) w‖ ≤ ‖G y - gE‖ * ‖w‖ ^ 2 := by
      nlinarith only [((G y - gE) w).le_opNorm w, (G y - gE).le_opNorm w, norm_nonneg w]
    simpa [Real.norm_eq_abs] using h3.trans (mul_le_mul_of_nonneg_right hyG.le (sq_nonneg _))
  have hGT_err : |G y (T_e y) w - gE T₀ w| ≤ η * ‖w‖ := by
    simpa [Real.norm_eq_abs] using
      ((G y (T_e y) - gE T₀).le_opNorm w).trans (mul_le_mul_of_nonneg_right hyGT.le (norm_nonneg w))
  have hgww : gE w w ≤ η * ‖w‖ ^ 2 := by
    have hle : G y w w ≤ 0 := by
      rw [hG_eval y hy_src w w, hv_eq]; exact ((isFutureCausalVector_iff τ_or y v).mp hv).1
    linarith only [hle, abs_le.mp hG_err]
  have hgTw : -η * ‖w‖ ≤ -gE T₀ w := by
    have hlt : G y (T_e y) w < 0 := by
      rw [hG_eval y hy_src (T_e y) w, hTe_eq, hv_eq]
      exact ((isFutureCausalVector_iff τ_or y v).mp hv).2
    linarith only [hlt, abs_le.mp hGT_err]
  set α : ℝ := (-gE T₀ w) / a₀
  set P : E := w - α • T₀
  have hP_perp : gE T₀ P = 0 := by
    simp only [P, map_sub, map_smul, smul_eq_mul, α, a₀]
    field_simp [show (gE T₀) T₀ ≠ 0 from (τ_or.timelike x₀).ne]; ring
  have hsplit : gE w w = -a₀ * α ^ 2 + gE P P := by
    have hcomm : gE T₀ P = gE P T₀ := g.apply_comm x₀ T₀ P
    conv_lhs => rw [show w = α • T₀ + P by simp [P]]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP_perp, ← hcomm, a₀]; ring
  have hα_bound : δ₀ * ‖w‖ ≤ α := by
    by_cases hw0 : w = 0; · simp [hw0, α]
    have hnorm_P : ‖w‖ ≤ ‖P‖ + |α| * ‖T₀‖ := by
      rw [add_comm]
      simpa [P, norm_smul, Real.norm_eq_abs] using norm_le_norm_add_norm_sub' w (α • T₀)
    by_contra! hlt
    have hlow : -η * ‖w‖ ≤ a₀ * α := by simpa only [α, mul_div_cancel₀ _ ha₀.ne'] using hgTw
    have hη_a₀ : η ≤ a₀ * δ₀ / 2 := (min_le_left η₁ η₂).trans (min_le_right _ _)
    have hlow' : -(δ₀ / 2 * ‖w‖) ≤ α := le_of_mul_le_mul_left
      (by linarith only [hlow, mul_le_mul_of_nonneg_right hη_a₀ (norm_nonneg w)]) ha₀
    have h_abs_α : |α| < δ₀ * ‖w‖ :=
      abs_lt.mpr ⟨by nlinarith only [hlow', hδ₀_pos, norm_pos_iff.mpr hw0], hlt⟩
    have hnorm_P' : (1 / 2) * ‖w‖ ≤ ‖P‖ := by
      nlinarith only [hnorm_P, h_abs_α, hδ₀_T, norm_nonneg w, norm_nonneg T₀]
    have hgPP : m_perp / 4 * ‖w‖ ^ 2 ≤ gE P P := by
      have h2 : (1 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ‖P‖ ^ 2 := by
        nlinarith only [hnorm_P', norm_nonneg w, norm_nonneg P]
      nlinarith only [hm_perp P hP_perp, h2, hm_perp_pos]
    have haα : a₀ * α ^ 2 < m_perp / 8 * ‖w‖ ^ 2 := by
      have h1 : α ^ 2 < δ₀ ^ 2 * ‖w‖ ^ 2 := by
        simpa [sq_abs, mul_pow] using pow_lt_pow_left₀ h_abs_α (abs_nonneg α) two_ne_zero
      nlinarith only [h1, hδ₀_sq, ha₀]
    have hη_m : η ≤ m_perp / 8 := (min_le_left η₁ η₂).trans (min_le_left _ _)
    nlinarith only [hgww, hsplit, hgPP, haα, hη_m, sq_pos_of_pos (norm_pos_iff.mpr hw0)]
  have hc₂_bound : (a₀ * δ₀) * ‖w‖ ≤ -gE T₀ w := by
    simpa only [α, mul_div_cancel₀ _ ha₀.ne', mul_assoc] using
      mul_le_mul_of_nonneg_left hα_bound ha₀.le
  have hc₁_bound : (a₀ * δ₀ / Real.sqrt (‖gRE‖ + 1)) * Real.sqrt (g_R.inner y v v) ≤ -gE T₀ w := by
    have hgr_le : g_R.inner y v v ≤ (‖gRE‖ + 1) * ‖w‖ ^ 2 := by
      rw [← hv_eq, ← hGR_eval y hy_src w w]
      have h3' : ‖(G_R y w) w‖ ≤ ‖G_R y‖ * ‖w‖ ^ 2 := by
        nlinarith only [(G_R y w).le_opNorm w, (G_R y).le_opNorm w, norm_nonneg w]
      exact ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using h3')).trans
        (mul_le_mul_of_nonneg_right hyGR.le (sq_nonneg _))
    have hsqrt_gr : Real.sqrt (g_R.inner y v v) ≤ Real.sqrt (‖gRE‖ + 1) * ‖w‖ :=
      (Real.sqrt_le_sqrt hgr_le).trans_eq
        (by rw [Real.sqrt_mul hMR_pos.le, Real.sqrt_sq (norm_nonneg w)])
    have hden : Real.sqrt (‖gRE‖ + 1) ≠ 0 := (Real.sqrt_pos.mpr hMR_pos).ne'
    exact ((mul_le_mul_of_nonneg_left hsqrt_gr (by positivity)).trans_eq (by field_simp)).trans
      hc₂_bound
  have hP_bound : Real.sqrt (gE P P) ≤ (1 + ε) * Real.sqrt a₀ * α := by
    have h4 : δ₀ ^ 2 * ‖w‖ ^ 2 ≤ α ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg hδ₀_pos.le (norm_nonneg w)) hα_bound 2
    have h3 : η * ‖w‖ ^ 2 ≤ (2 * ε + ε ^ 2) * (a₀ * α ^ 2) := by
      have hη₂ : η ≤ a₀ * δ₀ ^ 2 * (2 * ε + ε ^ 2) := min_le_right η₁ η₂
      calc η * ‖w‖ ^ 2 ≤ a₀ * δ₀ ^ 2 * (2 * ε + ε ^ 2) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hη₂ (sq_nonneg _)
        _ = (2 * ε + ε ^ 2) * a₀ * (δ₀ ^ 2 * ‖w‖ ^ 2) := by ring
        _ ≤ (2 * ε + ε ^ 2) * a₀ * α ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (2 * ε + ε ^ 2) * (a₀ * α ^ 2) := by ring
    have hP_sq : gE P P ≤ ((1 + ε) * Real.sqrt a₀ * α) ^ 2 := by
      have h5 : gE P P ≤ (1 + ε) ^ 2 * (a₀ * α ^ 2) := by nlinarith only [hsplit, hgww, h3]
      exact h5.trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt ha₀.le]; ring)
    exact (Real.sqrt_le_sqrt hP_sq).trans_eq (Real.sqrt_sq (mul_nonneg
      (mul_nonneg (by linarith only [hε]) (Real.sqrt_nonneg _))
      (le_trans (mul_nonneg hδ₀_pos.le (norm_nonneg w)) hα_bound)))
  exact ⟨hc₁_bound, hP_bound⟩

omit [FiniteDimensional ℝ E] in
private theorem isLocalLipschitzCurveOn_absCont_extChartAt [I.Boundaryless]
    {γ : ℝ → X} {a b s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hsub : Icc s₁ s₂ ⊆ Icc a b)
    (hγ : IsLocalLipschitzCurveOn I γ (Icc a b)) {x₀ : X}
    (hsrc : MapsTo γ (Icc s₁ s₂) (chartAt H x₀).source) :
    AbsolutelyContinuousOnInterval (extChartAt I x₀ ∘ γ) s₁ s₂ := by
  have hγ' := (isLocalLipschitzCurveOn_iff _ _ _).mp (hγ.mono hsub)
  have hloc : ∀ t₀ ∈ Icc s₁ s₂, ∃ K : ℝ≥0, ∃ u ∈ 𝓝[Icc s₁ s₂] t₀,
      LipschitzOnWith K (extChartAt I x₀ ∘ γ) u := fun t₀ ht₀ ↦ by
    obtain ⟨u, C₀, hu, hmaps, hlip₀⟩ := hγ'.2 t₀ ht₀
    have hcomp_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
        (extChartAt I x₀ ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ t₀)) :=
      (contMDiffAt_extChartAt' (I := I) (by simpa using hsrc ht₀)).comp _
        ((contMDiffWithinAt_extChartAt_symm_target_self (γ t₀)).contMDiffAt
          (extChartAt_target_mem_nhds (γ t₀)))
    obtain ⟨K₁, V, hV, hlip₁⟩ := hcomp_cd.contDiffAt.exists_lipschitzOnWith
    refine ⟨K₁ * C₀, _, nhdsWithin_le_of_mem hu (inter_mem self_mem_nhdsWithin
      ((hlip₀.continuousOn t₀ (mem_of_mem_nhdsWithin ht₀ hu)).preimage_mem_nhdsWithin hV)),
      fun s hsm t htm ↦ ?_⟩
    have hinv {q} (hq : q ∈ u) :
        (extChartAt I x₀ ∘ (extChartAt I (γ t₀)).symm) (extChartAt I (γ t₀) (γ q)) =
          (extChartAt I x₀ ∘ γ) q := by
      simp only [Function.comp_apply, (extChartAt I (γ t₀)).left_inv (hmaps hq)]
    rw [← hinv hsm.1, ← hinv htm.1]
    exact (hlip₁ hsm.2 htm.2).trans <|
      (mul_le_mul_of_nonneg_left (hlip₀ hsm.1 htm.1) zero_le).trans_eq
        (by rw [ENNReal.coe_mul, mul_assoc])
  obtain ⟨K, hlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hloc
  rw [← uIcc_of_le hs] at hlip
  exact hlip.absolutelyContinuousOnInterval

private theorem chart_cone_integral_bound [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {x₀ : X} {U : Set X} {c₁ ε c s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (hc₁ : 0 < c₁)
    (hU_src : U ⊆ (chartAt H x₀).source)
    (hcone : ∀ y ∈ U, ∀ v : TangentSpace I y, IsFutureCausalVector τ_or y v →
      let w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y v
      let T₀ : E := τ_or x₀
      let a₀ : ℝ := -g x₀ T₀ T₀
      let α : ℝ := (-g x₀ T₀ w) / a₀
      let P : E := w - α • T₀
      c₁ * Real.sqrt (g_R.inner y v v) ≤ -g x₀ T₀ w ∧
      Real.sqrt (g x₀ P P) ≤ (1 + ε) * Real.sqrt a₀ * α)
    {γ : ℝ → X} (hγ : IsLipFutureCausalCurveOn τ_or γ s₁ s₂)
    (hmaps : MapsTo γ (Icc s₁ s₂) U)
    (hspeed : ∀ᵐ t ∂(volume.restrict (Icc s₁ s₂)),
      c ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) t‖) :
    let φ : ℝ → E := extChartAt I x₀ ∘ γ
    let T₀ : E := τ_or x₀
    let a₀ : ℝ := -g x₀ T₀ T₀
    let Δ : E := φ s₂ - φ s₁
    let αΔ : ℝ := (-g x₀ T₀ Δ) / a₀
    let PΔ : E := Δ - αΔ • T₀
    c₁ * c * (s₂ - s₁) ≤ -g x₀ T₀ Δ ∧
      Real.sqrt (g x₀ PΔ PΔ) ≤ (1 + ε) * Real.sqrt a₀ * αΔ := by
  intro φ T₀ a₀ Δ αΔ PΔ
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  have hAC := isLocalLipschitzCurveOn_absCont_extChartAt hs Subset.rfl hγ.isLocalLipschitzCurveOn
    (hmaps.mono_right hU_src)
  have hint_deriv := hAC.intervalIntegrable_deriv_of_finiteDimensional
  have hftc : ∫ r in s₁..s₂, deriv φ r = Δ := hAC.integral_deriv_eq_sub_of_finiteDimensional
  have hae_diff : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)),
      HasDerivAt φ (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r) (curveVelocity I γ r)) r ∧
      IsFutureCausalVector τ_or (γ r) (curveVelocity I γ r) ∧
      c ≤ Real.sqrt (g_R.inner (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) := by
    have hsub : Ioc s₁ s₂ ⊆ Icc s₁ s₂ := Ioc_subset_Icc_self
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
        ((isLipFutureCausalCurveOn_iff _ _ _ _).mp hγ).2.2,
      ae_mono (Measure.restrict_mono hsub le_rfl) hspeed,
      ae_restrict_mem measurableSet_Ioc] with r ⟨hmd, hfc⟩ hsp hr
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve
      (mdifferentiableAt_extChartAt (hU_src (hmaps (hsub hr)))) (hasMFDerivAt_curveVelocity hmd)
    have hvel_w : curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r = curveVelocity I γ r := by
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (((WithMetric.hasMFDerivAt_toWithMetric (γ r) (g := g_R)).comp r
          (hasMFDerivAt_curveVelocity hmd)).hasMFDerivWithinAt.congr_mfderiv <|
            ContinuousLinearMap.ext fun _ ↦ rfl) uniqueDiffWithinAt_univ
    have hsq : ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r‖ ^ 2 =
        g_R.inner (γ r) (curveVelocity I γ r) (curveVelocity I γ r) := by
      rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
      change g_R.inner (γ r) (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r)
        (curveVelocity I (WithMetric.toWithMetric g_R ∘ γ) r) = _; rw [hvel_w]
    exact ⟨hd, hfc, by rwa [← hsq, Real.sqrt_sq (norm_nonneg _)]⟩
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let L_T : E →L[ℝ] ℝ := -(gE T₀)
  let α_op : E →L[ℝ] ℝ := a₀⁻¹ • L_T
  let P_op : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - α_op.smulRight T₀
  have hα_Δ : α_op Δ = αΔ := by change a₀⁻¹ * -(gE T₀ Δ) = -gE T₀ Δ / a₀; ring
  have hP_Δ : P_op Δ = PΔ := by simp [P_op, hα_Δ, PΔ]
  have hae_cone : ∀ᵐ r ∂(volume.restrict (Ioc s₁ s₂)),
      c₁ * c ≤ L_T (deriv φ r) ∧
      Real.sqrt (gE (P_op (deriv φ r)) (P_op (deriv φ r))) ≤
        (1 + ε) * Real.sqrt a₀ * α_op (deriv φ r) := by
    filter_upwards [hae_diff, ae_restrict_mem measurableSet_Ioc] with r ⟨hd, hfc, hsp⟩ hr
    rw [hd.deriv]
    set w : E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ r) (curveVelocity I γ r)
    have hcr := hcone (γ r) (hmaps (Ioc_subset_Icc_self hr)) (curveVelocity I γ r) hfc
    have hαw : α_op w = -g x₀ T₀ w / a₀ := by change a₀⁻¹ * -(gE T₀ w) = -gE T₀ w / a₀; ring
    have hPw : P_op w = w - (-g x₀ T₀ w / a₀) • T₀ := by
      simp only [P_op, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        hαw]
    exact ⟨by change c₁ * c ≤ -g x₀ T₀ w; exact (mul_le_mul_of_nonneg_left hsp hc₁.le).trans hcr.1,
      by rw [hPw, hαw]; exact hcr.2⟩
  have hint_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mp hint_deriv
  have hint_P : IntegrableOn (fun r ↦ P_op (deriv φ r)) (Ioc s₁ s₂) := P_op.integrable_comp hint_Ioc
  have h_time : c₁ * c * (s₂ - s₁) ≤ -g x₀ T₀ Δ := by
    have hconst : ∫ _ in Ioc s₁ s₂, c₁ * c = c₁ * c * (s₂ - s₁) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hs, smul_eq_mul]; ring
    have hmono := setIntegral_mono_ae_restrict (integrableOn_const (hs := by simp))
      (L_T.integrable_comp hint_Ioc) (hae_cone.mono fun _ h ↦ h.1)
    have hL_int : ∫ r in Ioc s₁ s₂, L_T (deriv φ r) = L_T Δ := by
      rw [← intervalIntegral.integral_of_le hs, L_T.intervalIntegral_comp_comm hint_deriv, hftc]
    rwa [hconst, hL_int] at hmono
  have h_perp : ∀ r ∈ Ioc s₁ s₂, g x₀ (τ_or x₀) (P_op (deriv φ r)) = 0 := fun r _ ↦ by
    change gE T₀ (deriv φ r - (a₀⁻¹ * -(gE T₀ (deriv φ r))) • T₀) = 0
    rw [map_sub, map_smul, smul_eq_mul, show (gE T₀) T₀ = -a₀ from (neg_neg _).symm]
    field_simp [ha₀.ne']; ring
  have h_ortho := ortho_seminorm_integral_le hg τ_or x₀ hs hint_P h_perp
  rw [P_op.intervalIntegral_comp_comm hint_deriv, hftc, hP_Δ] at h_ortho
  have h_rhs_int := (α_op.integrable_comp hint_Ioc).const_mul ((1 + ε) * Real.sqrt a₀)
  have h_q_int : IntegrableOn
      (fun r ↦ Real.sqrt (g x₀ (P_op (deriv φ r)) (P_op (deriv φ r)))) (Ioc s₁ s₂) := by
    refine h_rhs_int.mono' ((gE.continuous₂.comp (continuous_id.prodMk
      continuous_id)).sqrt.comp_aestronglyMeasurable hint_P.aestronglyMeasurable) ?_
    filter_upwards [hae_cone] with r ⟨_, hq⟩; rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h_cone_int : ∫ r in s₁..s₂, Real.sqrt (g x₀ (P_op (deriv φ r)) (P_op (deriv φ r))) ≤
      (1 + ε) * Real.sqrt a₀ * αΔ := by
    rw [intervalIntegral.integral_of_le hs]
    refine (setIntegral_mono_ae_restrict h_q_int h_rhs_int (hae_cone.mono fun _ h ↦ h.2)).trans_eq
      ?_
    rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_const_mul,
      α_op.intervalIntegral_comp_comm hint_deriv, hftc, hα_Δ]
  exact ⟨h_time, h_ortho.trans h_cone_int⟩

private theorem point_cone_bound_of_tendstoUniformlyOn_Icc [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {β_seq : ℕ → ℝ → X} {β : ℝ → X}
    (hfc : ∀ k, IsLipFutureCausalCurveOn τ_or (β_seq k) a b)
    (hlip : IsLocalLipschitzCurveOn I β (Icc a b))
    {c : ℝ} (hc : 0 < c)
    (hspeed : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc a b)),
      c ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖)
    (hunif :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc a b))
    (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I β t₀) {ε : ℝ} (hε : 0 < ε) :
    let x₀ : X := β t₀
    let T₀ : E := τ_or x₀
    let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
    let a₀ : ℝ := -gE T₀ T₀
    let v₀ : E := curveVelocity I β t₀
    ∃ c₁ > 0, c₁ * c ≤ -gE T₀ v₀ ∧
      Real.sqrt (gE (v₀ - ((-gE T₀ v₀) / a₀) • T₀) (v₀ - ((-gE T₀ v₀) / a₀) • T₀)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-gE T₀ v₀) / a₀) := by
  intro x₀ T₀ gE a₀ v₀
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  have hv₀_deriv : HasDerivAt (extChartAt I x₀ ∘ β) v₀ t₀ :=
    hasDerivAt_extChartAt_comp_curve (hasMFDerivAt_curveVelocity hmd)
  obtain ⟨U, c₁, hU_nhds, hU_src, hc₁_pos, hcone⟩ := exists_nhds_chart_cone_bounds hg τ_or g_R x₀ hε
  have hU_w : WithMetric.ofWithMetric ⁻¹' U ∈ 𝓝 (WithMetric.toWithMetric g_R x₀) :=
    WithMetric.continuous_ofWithMetric.continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_w
  have hβ_cont : ContinuousWithinAt (WithMetric.toWithMetric g_R ∘ β) (Icc a b) t₀ :=
    WithMetric.continuous_toWithMetric.continuousAt.comp_continuousWithinAt
      (hlip.continuousOn t₀ (Ioo_subset_Icc_self ht₀))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (hβ_cont.tendsto (Metric.ball_mem_nhds _ (half_pos hr_pos)))
  let δ : ℝ := min (δ₁ / 2) (b - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (sub_pos.mpr ht₀.2)
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hunif (r / 2) (half_pos hr_pos))
  have hβ_dist : ∀ t ∈ Icc t₀ (t₀ + δ), t ∈ Icc a b ∧
      dist (WithMetric.toWithMetric g_R (β t)) (WithMetric.toWithMetric g_R x₀) < r / 2 :=
    fun t ht ↦ by
      have ht_Icc : t ∈ Icc a b :=
        ⟨ht₀.1.le.trans ht.1, ht.2.trans (by linarith [min_le_right (δ₁ / 2) (b - t₀)])⟩
      have hlt : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, min_le_left (δ₁ / 2) (b - t₀)]
      exact ⟨ht_Icc, Metric.mem_ball.mp (hδ₁ ⟨Metric.mem_ball.mpr hlt, ht_Icc⟩)⟩
  have hβ_maps : MapsTo β (Icc t₀ (t₀ + δ)) U := fun t ht ↦
    hr_ball (Metric.mem_ball.mpr ((hβ_dist t ht).2.trans (half_lt_self hr_pos)))
  have hk_maps : ∀ k ≥ K, MapsTo (β_seq k) (Icc t₀ (t₀ + δ)) U := fun k hk t ht ↦ by
    obtain ⟨ht_Icc, hdist_β⟩ := hβ_dist t ht
    have hdist_k : dist (WithMetric.toWithMetric g_R (β_seq k t))
        (WithMetric.toWithMetric g_R (β t)) < r / 2 := by rw [dist_comm]; exact hK k hk t ht_Icc
    exact hr_ball (Metric.mem_ball.mpr
      ((dist_triangle _ (WithMetric.toWithMetric g_R (β t)) _).trans_lt (by linarith)))
  have hcont_t : Continuous (fun w : E ↦ -gE T₀ w) := (gE T₀).continuous.neg
  have hcont_P : Continuous (fun w : E ↦ Real.sqrt (gE (w - ((-gE T₀ w) / a₀) • T₀)
      (w - ((-gE T₀ w) / a₀) • T₀))) :=
    let p : E → E := fun w ↦ w - ((-gE T₀ w) / a₀) • T₀
    have hp : Continuous p := continuous_id.sub ((hcont_t.div_const a₀).smul continuous_const)
    (gE.continuous₂.comp (hp.prodMk hp)).sqrt
  have hcont_R : Continuous (fun w : E ↦ (1 + ε) * Real.sqrt a₀ * ((-gE T₀ w) / a₀)) :=
    continuous_const.mul (hcont_t.div_const a₀)
  have h_step : ∀ h ∈ Ioo 0 δ,
      let Δ := (extChartAt I x₀ ∘ β) (t₀ + h) - (extChartAt I x₀ ∘ β) t₀
      c₁ * c * h ≤ -gE T₀ Δ ∧
      Real.sqrt (gE (Δ - ((-gE T₀ Δ) / a₀) • T₀) (Δ - ((-gE T₀ Δ) / a₀) • T₀)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-gE T₀ Δ) / a₀) := fun h hh ↦ by
    have hsub_Icc : Icc t₀ (t₀ + h) ⊆ Icc a b :=
      Icc_subset_Icc ht₀.1.le (by linarith [hh.2, min_le_right (δ₁ / 2) (b - t₀)])
    have hk_bound : ∀ k ≥ K,
        let Δk := (extChartAt I x₀ ∘ β_seq k) (t₀ + h) - (extChartAt I x₀ ∘ β_seq k) t₀
        c₁ * c * h ≤ -gE T₀ Δk ∧
        Real.sqrt (gE (Δk - ((-gE T₀ Δk) / a₀) • T₀) (Δk - ((-gE T₀ Δk) / a₀) • T₀)) ≤
          (1 + ε) * Real.sqrt a₀ * ((-gE T₀ Δk) / a₀) := fun k hk ↦ by
      have h1 := chart_cone_integral_bound hg τ_or g_R (by linarith [hh.1] : t₀ ≤ t₀ + h)
        hc₁_pos hU_src hcone
        ((hfc k).mono ht₀.1.le (by linarith [hh.1])
          (by linarith [hh.2, min_le_right (δ₁ / 2) (b - t₀)]))
        ((hk_maps k hk).mono_left (Icc_subset_Icc_right (by linarith [hh.2])))
        (ae_mono (Measure.restrict_mono hsub_Icc le_rfl) (hspeed k))
      rw [add_sub_cancel_left] at h1; exact h1
    have hpt_tend : ∀ t ∈ Icc t₀ (t₀ + δ),
        Tendsto (fun k ↦ (extChartAt I x₀ ∘ β_seq k) t) atTop
          (𝓝 ((extChartAt I x₀ ∘ β) t)) := fun t ht ↦
      ((continuousOn_extChartAt x₀).continuousAt
        ((isOpen_extChartAt_source (I := I) x₀).mem_nhds
          (by rw [extChartAt_source]; exact hU_src (hβ_maps ht)))).tendsto.comp
        ((WithMetric.continuous_ofWithMetric.tendsto _).comp (hunif.tendsto_at (hβ_dist t ht).1))
    have hΔ_tend := (hpt_tend (t₀ + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩).sub
      (hpt_tend t₀ ⟨le_rfl, by linarith only [hδ_pos]⟩)
    exact ⟨ge_of_tendsto (hcont_t.continuousAt.tendsto.comp hΔ_tend)
        (eventually_atTop.mpr ⟨K, fun k hk ↦ (hk_bound k hk).1⟩),
      le_of_tendsto_of_tendsto (hcont_P.continuousAt.tendsto.comp hΔ_tend)
        (hcont_R.continuousAt.tendsto.comp hΔ_tend)
        (eventually_atTop.mpr ⟨K, fun k hk ↦ (hk_bound k hk).2⟩)⟩
  have h_slope_bound : ∀ h ∈ Ioo 0 δ,
      let wh := h⁻¹ • ((extChartAt I x₀ ∘ β) (t₀ + h) - (extChartAt I x₀ ∘ β) t₀)
      c₁ * c ≤ -gE T₀ wh ∧
      Real.sqrt (gE (wh - ((-gE T₀ wh) / a₀) • T₀) (wh - ((-gE T₀ wh) / a₀) • T₀)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-gE T₀ wh) / a₀) := fun h hh ↦ by
    obtain ⟨ht1, hP1⟩ := h_step h hh
    set Δ := (extChartAt I x₀ ∘ β) (t₀ + h) - (extChartAt I x₀ ∘ β) t₀
    have h1 : c₁ * c ≤ -gE T₀ (h⁻¹ • Δ) := by
      rw [map_smul, smul_eq_mul]
      calc c₁ * c = h⁻¹ * (c₁ * c * h) := by field_simp [hh.1.ne']
        _ ≤ h⁻¹ * -(gE T₀ Δ) := mul_le_mul_of_nonneg_left ht1 (inv_nonneg.mpr hh.1.le)
        _ = -(h⁻¹ * gE T₀ Δ) := by ring
    have hlin_P : h⁻¹ • Δ - ((-gE T₀ (h⁻¹ • Δ)) / a₀) • T₀ =
        h⁻¹ • (Δ - ((-gE T₀ Δ) / a₀) • T₀) := by
      simp only [map_smul, smul_eq_mul, smul_sub, smul_smul]; ring_nf
    have hsq : gE (h⁻¹ • (Δ - ((-gE T₀ Δ) / a₀) • T₀)) (h⁻¹ • (Δ - ((-gE T₀ Δ) / a₀) • T₀)) =
        h⁻¹ ^ 2 * gE (Δ - ((-gE T₀ Δ) / a₀) • T₀) (Δ - ((-gE T₀ Δ) / a₀) • T₀) := by
      simp only [map_smul, smul_apply, smul_eq_mul]; ring
    refine ⟨h1, ?_⟩
    rw [hlin_P, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hh.1.le),
      map_smul, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hP1 (inv_nonneg.mpr hh.1.le),
      show h⁻¹ * ((1 + ε) * Real.sqrt a₀ * (-gE T₀ Δ / a₀)) =
        (1 + ε) * Real.sqrt a₀ * (-(h⁻¹ * gE T₀ Δ) / a₀) by ring]
  have h_slope_tend : Tendsto
      (fun h : ℝ ↦ h⁻¹ • ((extChartAt I x₀ ∘ β) (t₀ + h) - (extChartAt I x₀ ∘ β) t₀))
      (𝓝[>] 0) (𝓝 v₀) := by
    simpa only [slope_def_module, zero_add, sub_zero, add_sub_cancel_left] using
      hv₀_deriv.tendsto_slope_zero_right
  refine ⟨c₁, hc₁_pos,
    ge_of_tendsto (hcont_t.continuousAt.tendsto.comp h_slope_tend)
      (mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun h hh ↦ (h_slope_bound h hh).1),
    le_of_tendsto_of_tendsto (hcont_P.continuousAt.tendsto.comp h_slope_tend)
      (hcont_R.continuousAt.tendsto.comp h_slope_tend)
      (mem_of_superset (Ioo_mem_nhdsGT hδ_pos) fun h hh ↦ (h_slope_bound h hh).2)⟩

/-- **Lorentzian limit curve theorem on compact intervals.** A sequence of locally Lipschitz
future-pointing causal curves `β_seq k` on `[a, b]` with uniform positive `g_R`-speed `c > 0`
almost everywhere, converging uniformly on `[a, b]` (in `WithMetric g_R`) to a locally Lipschitz
curve `β`, has a locally Lipschitz future-pointing causal limit `β` on `[a, b]`. -/
theorem isLipFutureCausalCurveOn_of_tendstoUniformlyOn_Icc [T2Space X] [PreconnectedSpace X]
    [I.Boundaryless] {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {a b : ℝ} (hab : a < b) {β_seq : ℕ → ℝ → X} {β : ℝ → X}
    (hfc : ∀ k, IsLipFutureCausalCurveOn τ_or (β_seq k) a b)
    (hlip : IsLocalLipschitzCurveOn I β (Icc a b))
    {c : ℝ} (hc : 0 < c)
    (hspeed : ∀ k, ∀ᵐ t ∂(volume.restrict (Icc a b)),
      c ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖)
    (hunif :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc a b)) :
    IsLipFutureCausalCurveOn τ_or β a b := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  rw [isLipFutureCausalCurveOn_iff]
  refine ⟨hab, hlip, ?_⟩
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    hlip.ae_mdifferentiableAt_Icc, ae_restrict_mem measurableSet_Ioo] with t₀ hmd ht₀
  let x₀ : X := β t₀
  let T₀ : E := τ_or x₀
  let gE : E →L[ℝ] E →L[ℝ] ℝ := g x₀
  let a₀ : ℝ := -gE T₀ T₀
  have ha₀ : 0 < a₀ := neg_pos.mpr (τ_or.timelike x₀)
  let v₀ : E := curveVelocity I β t₀
  have h_eps : ∀ ε > 0, ∃ c₁ > 0, c₁ * c ≤ -gE T₀ v₀ ∧
      Real.sqrt (gE (v₀ - ((-gE T₀ v₀) / a₀) • T₀) (v₀ - ((-gE T₀ v₀) / a₀) • T₀)) ≤
        (1 + ε) * Real.sqrt a₀ * ((-gE T₀ v₀) / a₀) := fun ε hε ↦
    point_cone_bound_of_tendstoUniformlyOn_Icc hg τ_or g_R ht₀ hfc hlip hc hspeed hunif hmd hε
  obtain ⟨c₁, hc₁_pos, h_time, _⟩ := h_eps 1 one_pos
  have hv_time : gE T₀ v₀ < 0 := by nlinarith
  set α₀ : ℝ := (-gE T₀ v₀) / a₀
  set P₀ : E := v₀ - α₀ • T₀
  have hP₀_perp : gE T₀ P₀ = 0 := by
    simp only [P₀, map_sub, map_smul, smul_eq_mul, α₀, a₀]
    field_simp [show (gE T₀) T₀ ≠ 0 from (τ_or.timelike x₀).ne]; ring
  have hP₀_le : Real.sqrt (gE P₀ P₀) ≤ Real.sqrt a₀ * α₀ := by
    refine le_of_forall_pos_le_add fun δ' hδ' ↦ ?_
    have hmul_pos : 0 < Real.sqrt a₀ * α₀ :=
      mul_pos (Real.sqrt_pos.mpr ha₀) (div_pos (neg_pos.mpr hv_time) ha₀)
    have hα₀_ne : α₀ ≠ 0 := (div_pos (neg_pos.mpr hv_time) ha₀).ne'
    obtain ⟨_, _, _, hP_eps⟩ := h_eps (δ' / (Real.sqrt a₀ * α₀)) (div_pos hδ' hmul_pos)
    exact hP_eps.trans_eq (by field_simp [hmul_pos.ne', hα₀_ne])
  have hP₀_sq : gE P₀ P₀ ≤ a₀ * α₀ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hP₀_le 2
    have hP₀_nn : 0 ≤ gE P₀ P₀ := hg.nonneg_of_ortho_timelike (τ_or.timelike x₀) hP₀_perp
    rwa [Real.sq_sqrt hP₀_nn, mul_pow, Real.sq_sqrt ha₀.le] at hsq
  have hv_null : gE v₀ v₀ ≤ 0 := by
    have hcomm : gE T₀ P₀ = gE P₀ T₀ := g.apply_comm x₀ T₀ P₀
    have hsplit : gE v₀ v₀ = -a₀ * α₀ ^ 2 + gE P₀ P₀ := by
      conv_lhs => rw [show v₀ = α₀ • T₀ + P₀ by simp [P₀]]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hP₀_perp, ← hcomm, a₀]; ring
    linarith
  exact ⟨hmd, (isFutureCausalVector_iff τ_or x₀ (curveVelocity I β t₀)).mpr ⟨hv_null, hv_time⟩⟩

/-- **Global Lorentzian limit curve theorem on `[0, ∞)`.** A sequence of locally Lipschitz
future-pointing causal curves `β_seq k` on `[0, T]` (`T > 0`) with uniform positive `g_R`-speed
`c > 0` almost everywhere, converging uniformly on every compact interval `[0, T]` to a locally
Lipschitz curve `β`, yields a limit curve `β` that is locally Lipschitz future-pointing causal on
every `[a, b]` (`0 ≤ a < b`) and does not converge to any point of `X` as `t → +∞`. -/
theorem isLipFutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn [T2Space X]
    [PreconnectedSpace X] [I.Boundaryless] {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (hg : IsLorentzianMetric n g)
    (τ_or : TimeOrientation g)
    (g_R : ContMDiffRiemannianMetric I ∞ E (fun x : X ↦ TangentSpace I x))
    {β_seq : ℕ → ℝ → X} {β : ℝ → X}
    (hfc : ∀ k (T : ℝ), 0 < T → IsLipFutureCausalCurveOn τ_or (β_seq k) 0 T)
    (hlip : ∀ T > 0, IsLocalLipschitzCurveOn I β (Icc 0 T))
    {c : ℝ} (hc : 0 < c)
    (hspeed : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      c ≤ ‖curveVelocity I (WithMetric.toWithMetric g_R ∘ β_seq k) t‖)
    (hunif :
      let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R);
      ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
        (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) :
    (∀ a b : ℝ, 0 ≤ a → a < b → IsLipFutureCausalCurveOn τ_or β a b) ∧
      ¬ ∃ p : X, Tendsto β atTop (𝓝 p) := by
  let _ : MetricSpace (WithMetric g_R) := MetricSpace.ofRiemannianMetric I (WithMetric g_R)
  refine ⟨fun a b ha hab ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · have hb : 0 < b := ha.trans_lt hab
    exact isLipFutureCausalCurveOn_of_tendstoUniformlyOn_Icc hg τ_or g_R hab
      (fun k ↦ (hfc k b hb).mono ha hab le_rfl) ((hlip b hb).mono (Icc_subset_Icc_left ha)) hc
      (fun k ↦ ae_mono (Measure.restrict_mono (Icc_subset_Icc_left ha) le_rfl) (hspeed k b hb))
      ((hunif b hb).mono (Icc_subset_Icc_left ha))
  · obtain ⟨U, c₁, hU_nhds, hU_src, hc₁_pos, hcone⟩ :=
      exists_nhds_chart_cone_bounds hg τ_or g_R p one_pos
    have hU_w : WithMetric.ofWithMetric ⁻¹' U ∈ 𝓝 (WithMetric.toWithMetric g_R p) :=
      WithMetric.continuous_ofWithMetric.continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_w
    have hp_w : Tendsto (fun t ↦ WithMetric.toWithMetric g_R (β t)) atTop
        (𝓝 (WithMetric.toWithMetric g_R p)) :=
      (WithMetric.continuous_toWithMetric.tendsto p).comp hp
    obtain ⟨T₀', hT₀'⟩ := eventually_atTop.mp (hp_w (Metric.ball_mem_nhds _ (half_pos hr_pos)))
    let T₀ : ℝ := max T₀' 0
    have hT₀_nn : 0 ≤ T₀ := le_max_right _ _
    have hβ_ball : ∀ t ≥ T₀,
        dist (WithMetric.toWithMetric g_R (β t)) (WithMetric.toWithMetric g_R p) < r / 2 :=
      fun t ht ↦ Metric.mem_ball.mp (hT₀' t ((le_max_left T₀' 0).trans ht))
    let gEp : E →L[ℝ] ℝ := g p (τ_or p)
    let u : ℝ → ℝ := fun t ↦ -gEp (extChartAt I p (β t))
    have hN_bound : ∀ N : ℕ, 1 ≤ N → c₁ * c * (N : ℝ) ≤ u (T₀ + N) - u T₀ := fun N hN ↦ by
      have hT_pos : 0 < T₀ + N := by positivity
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hunif (T₀ + N) hT_pos) (r / 2) (half_pos hr_pos))
      have hk_maps : ∀ k ≥ K, MapsTo (β_seq k) (Icc T₀ (T₀ + N)) U := fun k hk t ht ↦ by
        have hdist_β := hβ_ball t ht.1
        have hdist_k : dist (WithMetric.toWithMetric g_R (β_seq k t))
            (WithMetric.toWithMetric g_R (β t)) < r / 2 := by
          rw [dist_comm]; exact hK k hk t ⟨hT₀_nn.trans ht.1, ht.2⟩
        exact hr_ball (Metric.mem_ball.mpr
          ((dist_triangle _ (WithMetric.toWithMetric g_R (β t)) _).trans_lt (by linarith)))
      have hk_step : ∀ k ≥ K, c₁ * c * (N : ℝ) ≤
          -gEp (extChartAt I p (β_seq k (T₀ + N)) - extChartAt I p (β_seq k T₀)) := fun k hk ↦ by
        have hT_lt : T₀ < T₀ + N :=
          lt_add_of_pos_right T₀ (by exact_mod_cast Nat.pos_of_ne_zero (by omega))
        have h1 := chart_cone_integral_bound hg τ_or g_R hT_lt.le
          hc₁_pos hU_src hcone ((hfc k (T₀ + N) hT_pos).mono hT₀_nn hT_lt le_rfl)
          (hk_maps k hk)
          (ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hT₀_nn) le_rfl)
            (hspeed k (T₀ + N) hT_pos))
        rw [add_sub_cancel_left] at h1; exact h1.1
      have hpt_tend : ∀ t ∈ Icc T₀ (T₀ + N),
          Tendsto (fun k ↦ extChartAt I p (β_seq k t)) atTop (𝓝 (extChartAt I p (β t))) :=
        fun t ht ↦ ((continuousOn_extChartAt p).continuousAt
          ((isOpen_extChartAt_source (I := I) p).mem_nhds
            (by simpa using hU_src (hr_ball (Metric.mem_ball.mpr
              ((hβ_ball t ht.1).trans (half_lt_self hr_pos))))))).tendsto.comp
          ((WithMetric.continuous_ofWithMetric.tendsto _).comp
            ((hunif (T₀ + N) hT_pos).tendsto_at ⟨hT₀_nn.trans ht.1, ht.2⟩))
      have hΔ_tend : Tendsto
          (fun k ↦ -gEp (extChartAt I p (β_seq k (T₀ + N)) - extChartAt I p (β_seq k T₀)))
          atTop (𝓝 (u (T₀ + N) - u T₀)) := by
        rw [show u (T₀ + N) - u T₀ = -gEp (extChartAt I p (β (T₀ + N)) - extChartAt I p (β T₀)) by
          simp only [u, map_sub]; ring]
        have hT_le : T₀ ≤ T₀ + N := le_add_of_nonneg_right (Nat.cast_nonneg N)
        exact gEp.continuous.neg.continuousAt.tendsto.comp
          ((hpt_tend (T₀ + N) ⟨hT_le, le_rfl⟩).sub (hpt_tend T₀ ⟨le_rfl, hT_le⟩))
      exact ge_of_tendsto hΔ_tend (eventually_atTop.mpr ⟨K, hk_step⟩)
    have hu_tend : Tendsto (fun N : ℕ ↦ u (T₀ + N)) atTop (𝓝 (-gEp (extChartAt I p p))) :=
      (gEp.continuous.neg.continuousAt.tendsto.comp
        ((continuousAt_extChartAt p).tendsto.comp hp)).comp
        (tendsto_atTop_add_const_left atTop T₀ tendsto_natCast_atTop_atTop)
    have hle : (fun N : ℕ ↦ u T₀ + c₁ * c * (N : ℝ)) ≤ᶠ[atTop]
        (fun N : ℕ ↦ u (T₀ + N)) :=
      eventually_atTop.mpr ⟨1, fun N hN ↦ by linarith [hN_bound N hN]⟩
    have htop : Tendsto (fun N : ℕ ↦ u T₀ + c₁ * c * (N : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hc₁_pos hc))
    exact not_tendsto_atTop_of_tendsto_nhds hu_tend (tendsto_atTop_mono' atTop hle htop)

-- Non-vacuity check on `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)`: the timelike
-- curves `β_k(t) = ((1 - 1 / (k + 2)) t, t)` have `g_R`-speed `≥ 1` and converge uniformly on
-- every compact `[0, T]` to the null curve `β(t) = (t, t)`, which is locally Lipschitz
-- future-pointing causal on every `[a, b]` (`0 ≤ a < b`) and has no limit as `t → +∞`.
example :
    ∃ (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ))
      (τ_or : TimeOrientation g)
      (g_R : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
        (fun x : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) x))
      (β_seq : ℕ → ℝ → ℝ × ℝ) (β : ℝ → ℝ × ℝ),
      IsLorentzianMetric 1 g ∧
      (∀ k, IsFutureTimelikeCurve τ_or (β_seq k)) ∧
      (∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        1 ≤ ‖curveVelocity 𝓘(ℝ, ℝ × ℝ) (WithMetric.toWithMetric g_R ∘ β_seq k) t‖) ∧
      (let _ : MetricSpace (WithMetric g_R) :=
        MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ) (WithMetric g_R);
        ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
          (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T)) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → IsLipFutureCausalCurveOn τ_or β a b) ∧
      ¬ ∃ p : ℝ × ℝ, Tendsto β atTop (𝓝 p) := by
  obtain ⟨hτ, -, hwick⟩ := minkowski_snd_steepTemporal_and_wickMetric
  let g_R := wickMetric isLorentzianMetric_minkowskiMetric2 hτ.isTemporalFunction
  let _ : MetricSpace (WithMetric g_R) :=
    MetricSpace.ofRiemannianMetric 𝓘(ℝ, ℝ × ℝ) (WithMetric g_R)
  let β_seq : ℕ → ℝ → ℝ × ℝ := fun k t ↦ ((1 - 1 / ((k : ℝ) + 2)) * t, t)
  let β : ℝ → ℝ × ℝ := fun t ↦ (t, t)
  have hβk_sm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (β_seq k) := fun k ↦
    ((contDiff_const.mul contDiff_id).prodMk contDiff_id).contMDiff
  have hβk_vel : ∀ k t, (curveVelocity 𝓘(ℝ, ℝ × ℝ) (β_seq k) t : ℝ × ℝ) =
      (1 - 1 / ((k : ℝ) + 2), 1) := fun k t ↦ by
    have hd : HasDerivAt (β_seq k) (1 - 1 / ((k : ℝ) + 2), (1 : ℝ)) t :=
      (hasDerivAt_const_mul (1 - 1 / ((k : ℝ) + 2))).prodMk (hasDerivAt_id t)
    rw [curveVelocity_eq_deriv, hd.deriv]
  have hfc_k : ∀ k, IsFutureTimelikeCurve minkowskiTimeOrientation2 (β_seq k) := fun k ↦ by
    rw [isFutureTimelikeCurve_iff]
    refine ⟨hβk_sm k, fun t ↦ ?_⟩
    rw [isFutureTimelikeVector_iff, minkowskiMetric2_apply, minkowskiMetric2_apply,
      minkowskiTimeOrientation2_apply, hβk_vel k t]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hlt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    exact ⟨by nlinarith, by norm_num⟩
  have hvel_withMetric : ∀ {γ : ℝ → ℝ × ℝ} {s : ℝ}, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ γ →
      ‖curveVelocity 𝓘(ℝ, ℝ × ℝ) (WithMetric.toWithMetric g_R ∘ γ) s‖ ^ 2 =
        (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ s : ℝ × ℝ).1 ^ 2 +
          (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ s : ℝ × ℝ).2 ^ 2 := fun {γ s} hγ ↦ by
    have hvel_w : curveVelocity 𝓘(ℝ, ℝ × ℝ) (WithMetric.toWithMetric g_R ∘ γ) s =
        curveVelocity 𝓘(ℝ, ℝ × ℝ) γ s := by
      rw [← curveVelocityWithin_univ]
      have hd := (WithMetric.hasMFDerivAt_toWithMetric (γ s) (g := g_R)).comp s
        (hasMFDerivAt_curveVelocity (hγ.mdifferentiable (by simp) s))
      exact curveVelocityWithin_eq_of_hasMFDerivWithinAt
        (hd.hasMFDerivWithinAt.congr_mfderiv <| ContinuousLinearMap.ext fun _ ↦ rfl)
        uniqueDiffWithinAt_univ
    rw [← real_inner_self_eq_norm_sq, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply]
    change g_R.inner (γ s) (curveVelocity 𝓘(ℝ, ℝ × ℝ) (WithMetric.toWithMetric g_R ∘ γ) s)
      (curveVelocity 𝓘(ℝ, ℝ × ℝ) (WithMetric.toWithMetric g_R ∘ γ) s) = _
    rw [hvel_w, hwick]; ring
  have hspeed_k : ∀ k (T : ℝ), 0 < T → ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      1 ≤ ‖curveVelocity 𝓘(ℝ, ℝ × ℝ) (WithMetric.toWithMetric g_R ∘ β_seq k) t‖ :=
    fun k _ _ ↦ Eventually.of_forall fun t ↦ by
      have hsq := hvel_withMetric (hβk_sm k) (s := t)
      rw [hβk_vel k t] at hsq
      nlinarith [norm_nonneg (curveVelocity 𝓘(ℝ, ℝ × ℝ) (WithMetric.toWithMetric g_R ∘ β_seq k) t),
        sq_nonneg (1 - 1 / ((k : ℝ) + 2))]
  have hunif : ∀ T > 0, TendstoUniformlyOn (fun k ↦ WithMetric.toWithMetric g_R ∘ β_seq k)
      (WithMetric.toWithMetric g_R ∘ β) atTop (Icc 0 T) := fun T hT ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (T / ε)
    refine eventually_atTop.mpr ⟨K, fun k hk t ht ↦ ?_⟩
    let γ : ℝ → ℝ × ℝ := fun s ↦ β t + s • (β_seq k t - β t)
    have hγ_cd : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hγ_vel : ∀ s : ℝ, (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ s : ℝ × ℝ) =
        (-(1 / ((k : ℝ) + 2)) * t, 0) := fun s ↦ by
      have hd : HasDerivAt γ (β_seq k t - β t) s := by
        simpa only [id_eq, one_smul] using
          ((hasDerivAt_id s).smul_const (β_seq k t - β t)).const_add (β t)
      rw [curveVelocity_eq_deriv, hd.deriv]; apply Prod.ext <;> simp [β_seq, β]; ring
    let C : ℝ≥0 := ⟨T / ((k : ℝ) + 2), by positivity⟩
    have hlip_γ : LipschitzOnWith C (WithMetric.toWithMetric g_R ∘ γ) (Icc 0 1) :=
      IsRiemannianManifold.lipschitzOnWith_of_norm_curveVelocity_le ordConnected_Icc
        (fun s _ ↦ ((WithMetric.contMDiff_toWithMetric (k := ∞) (γ s)).comp s
          (hγ_cd.contMDiff.contMDiffAt)).of_le (by simp))
        fun s _ ↦ by
          have hsq := hvel_withMetric hγ_cd.contMDiff (s := s)
          rw [hγ_vel s] at hsq
          have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have h1 : |-(1 / ((k : ℝ) + 2)) * t| ≤ T / ((k : ℝ) + 2) := by
            rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hk_pos), abs_of_nonneg ht.1,
              one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right ht.2 hk_pos.le
          have hsq' : ‖curveVelocity 𝓘(ℝ, ℝ × ℝ) (WithMetric.toWithMetric g_R ∘ γ) s‖ ^ 2 ≤
              (C : ℝ) ^ 2 := by
            rw [hsq]; change (-(1 / ((k : ℝ) + 2)) * t) ^ 2 + 0 ^ 2 ≤ (T / ((k : ℝ) + 2)) ^ 2
            rw [zero_pow two_ne_zero, add_zero, ← sq_abs (-(1 / ((k : ℝ) + 2)) * t)]
            exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          exact (abs_le_of_sq_le_sq' hsq' C.coe_nonneg).2
    have h01 := hlip_γ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [Function.comp_apply, Function.comp_apply, show γ 0 = β t by simp [γ],
      show γ 1 = β_seq k t by simp [γ], edist_dist, edist_dist, Real.dist_eq, zero_sub,
      abs_neg, abs_one, ENNReal.ofReal_one, mul_one, ENNReal.coe_nnreal_eq,
      ENNReal.ofReal_le_ofReal_iff C.coe_nonneg] at h01
    have hk1 : T / ε < (k : ℝ) + 2 :=
      hK.trans_le (by exact_mod_cast (by omega : K ≤ k + 2))
    have hk2 := mul_lt_mul_of_pos_right hk1 hε
    rw [div_mul_cancel₀ _ hε.ne'] at hk2
    exact h01.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hβ_lip : ∀ T > 0, IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ) β (Icc 0 T) := fun T _ ↦
    (contDiff_id.prodMk contDiff_id : ContDiff ℝ 1 β).contMDiff.contMDiffOn.isLocalLipschitzCurveOn
      (convex_Icc 0 T)
  obtain ⟨hlim_fc, hlim_not⟩ := isLipFutureCausalCurveOn_and_not_tendsto_of_tendstoUniformlyOn
    isLorentzianMetric_minkowskiMetric2 minkowskiTimeOrientation2 g_R
    (fun k T hT ↦ ((hfc_k k).isFutureCausalCurveOn hT).isLipFutureCausalCurveOn)
    hβ_lip one_pos hspeed_k hunif
  exact ⟨minkowskiMetric2, minkowskiTimeOrientation2, g_R, β_seq, β,
    isLorentzianMetric_minkowskiMetric2, hfc_k, hspeed_k, hunif, hlim_fc, hlim_not⟩

end LimitCurves

end PaperLib.Geometry.Lorentzian

end

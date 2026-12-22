/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
public import PaperLib.Analysis.OperatorAlgebraClassification.ProjectionPartition

/-!
# Normal Trace Additivity, Central Comparison, and Central Bisection

This module establishes complete trace additivity on projections, central-trace criteria for
Murray–von Neumann comparison, and finite central bisection partitions for concrete von Neumann
algebras `M` equipped with a faithful normal tracial state `τ`:
* `VonNeumannAlgebra.hasSum_trace_projSupFamily_of_isUltraweakNormLimit`: complete additivity of
  any ultraweak norm-limit faithful state `τ` on pairwise orthogonal projections.
* `VonNeumannAlgebra.hasSum_trace_projSupFamily_central_mul`: complete additivity against a
  fixed element `x : M` on pairwise orthogonal central projections.
* `VonNeumannAlgebra.murrayVonNeumannSubequiv_of_central_trace_le`: central-trace criterion for
  Murray–von Neumann subequivalence.
* `VonNeumannAlgebra.exists_central_partition_osc_le`: central bisection partitioning `1` into
  finitely many central projections on which central trace ratios of a finite family vary by
  at most `δ`, plus a small remainder.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace VonNeumannAlgebra

section NormalTraceAdditivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isCentralStarProjection_one_sub' {M : VonNeumannAlgebra H} {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.IsCentralStarProjection (1 - z) :=
  ⟨hz.isStarProjection.one_sub, fun a ↦ by
    rw [sub_mul, mul_sub, one_mul, mul_one, hz.mul_comm a]⟩

lemma isCentralStarProjection_mul' {M : VonNeumannAlgebra H} {z₁ z₂ : M}
    (hz₁ : StarProjection.IsCentralStarProjection z₁)
    (hz₂ : StarProjection.IsCentralStarProjection z₂) :
    StarProjection.IsCentralStarProjection (z₁ * z₂) :=
  ⟨⟨by rw [IsIdempotentElem, mul_assoc z₁, ← mul_assoc z₂ z₁, hz₁.mul_comm z₂,
      mul_assoc z₁ z₂, hz₂.isStarProjection.isIdempotentElem.eq, ← mul_assoc,
      hz₁.isStarProjection.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, star_mul, hz₂.isStarProjection.isSelfAdjoint.star_eq,
      hz₁.isStarProjection.isSelfAdjoint.star_eq, hz₁.mul_comm z₂]⟩,
   fun a ↦ by rw [← mul_assoc, hz₁.mul_comm a, mul_assoc, hz₂.mul_comm a, ← mul_assoc]⟩

lemma isStarProjection_mul_central' {M : VonNeumannAlgebra H} {z p : M}
    (hz : StarProjection.IsCentralStarProjection z) (hp : IsStarProjection p) :
    IsStarProjection (z * p) :=
  ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc p z p, hz.mul_comm p, mul_assoc z p p,
      ← mul_assoc z z, hz.isStarProjection.isIdempotentElem.eq, hp.isIdempotentElem.eq],
   by rw [IsSelfAdjoint, star_mul, hp.isSelfAdjoint.star_eq,
      hz.isStarProjection.isSelfAdjoint.star_eq, hz.mul_comm p]⟩

lemma isCentralStarProjection_sub' {M : VonNeumannAlgebra H} {z w : M}
    (hz : StarProjection.IsCentralStarProjection z)
    (hw : StarProjection.IsCentralStarProjection w)
    (hle : StarProjection.ProjLe w z) :
    StarProjection.IsCentralStarProjection (z - w) :=
  ⟨hle.isStarProjection_sub hw.isStarProjection hz.isStarProjection,
   fun a ↦ by rw [sub_mul, mul_sub, hz.mul_comm a, hw.mul_comm a]⟩

lemma isStarProjection_add' {M : VonNeumannAlgebra H} {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (horth : p * q = 0) :
    IsStarProjection (p + q) :=
  ⟨by rw [IsIdempotentElem, add_mul, mul_add, mul_add, hp.isIdempotentElem.eq,
      hq.isIdempotentElem.eq, horth,
      StarProjection.mul_eq_zero_symm_of_isStarProjection hp hq horth, add_zero, zero_add],
   by rw [IsSelfAdjoint, star_add, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]⟩

lemma isCentralStarProjection_finset_sum' {M : VonNeumannAlgebra H} {ι : Type*}
    (s : Finset ι) (c : ι → M) (hc : ∀ i ∈ s, StarProjection.IsCentralStarProjection (c i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i * c j = 0) :
    StarProjection.IsCentralStarProjection (∑ i ∈ s, c i) :=
  ⟨isStarProjection_finset_sum s c (fun i hi ↦ (hc i hi).isStarProjection) horth,
   fun a ↦ by
     rw [Finset.sum_mul, Finset.mul_sum]
     exact Finset.sum_congr rfl fun i hi ↦ (hc i hi).mul_comm a⟩

lemma isCentralStarProjection_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*}
    (c : ι → M) (hc : ∀ i, StarProjection.IsCentralStarProjection (c i)) :
    StarProjection.IsCentralStarProjection (projSupFamily c) := by
  refine ⟨isStarProjection_projSupFamily c, fun a ↦ ?_⟩
  let q := projSupFamily c
  have hq : IsStarProjection q := isStarProjection_projSupFamily c
  let U : Submodule ℂ H :=
    (⨆ i, (c i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hU_inv : ∀ b : M, ∀ x ∈ U, (b : H →L[ℂ] H) x ∈ U := by
    intro b x hx
    let Kmap : H →L[ℂ] H := (1 - q.val) ∘L b.val
    have hker : U ≤ LinearMap.ker Kmap.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦
        Submodule.topologicalClosure_minimal _ (fun y hy ↦ ?_)
          (isClosed_singleton.preimage Kmap.continuous))
        (isClosed_singleton.preimage Kmap.continuous)
      obtain ⟨w, rfl⟩ := hy
      have hcomm : (b : H →L[ℂ] H) ((c i : H →L[ℂ] H) w) =
          (c i : H →L[ℂ] H) ((b : H →L[ℂ] H) w) := by
        simpa [mul_apply_eq_comp] using
          DFunLike.congr_fun (congrArg Subtype.val ((hc i).mul_comm b)) w
      have hmem : (c i : H →L[ℂ] H) ((b : H →L[ℂ] H) w) ∈ U :=
        Submodule.le_topologicalClosure _ (le_iSup
          (fun j ↦ (c j : H →L[ℂ] H).range.topologicalClosure) i
          (Submodule.le_topologicalClosure _ ⟨b.val w, rfl⟩))
      have hq_mem : q.val ((c i : H →L[ℂ] H) (b.val w)) = (c i : H →L[ℂ] H) (b.val w) := by
        rw [projSupFamily_def]
        exact U.starProjection_eq_self_iff.mpr hmem
      change (1 - q.val) (b.val ((c i : H →L[ℂ] H) w)) = 0
      rw [hcomm, sub_apply, one_apply_eq_self, hq_mem, sub_self]
    have hzero : (1 - q.val) (b.val x) = 0 := hker hx
    have hqbx : q.val (b.val x) = b.val x := (sub_eq_zero.mp (by simpa using hzero)).symm
    rw [projSupFamily_def] at hqbx
    exact U.starProjection_eq_self_iff.mp hqbx
  apply Subtype.ext
  ext x
  have h1 : q.val (a.val x) = q.val (a.val (q.val x)) + q.val (a.val ((1 - q.val) x)) := by
    have hx : x = q.val x + (1 - q.val) x := by simp
    conv_lhs => rw [hx, map_add, map_add]
  have hU_qx : q.val x ∈ U := by rw [projSupFamily_def]; exact U.starProjection_apply_mem x
  have hq_aqx : q.val (a.val (q.val x)) = a.val (q.val x) := by
    rw [projSupFamily_def]; exact U.starProjection_eq_self_iff.mpr (hU_inv a (q.val x) hU_qx)
  have h1qx_orth : (1 - q.val) x ∈ Uᗮ := by
    rw [projSupFamily_def]; exact U.sub_starProjection_mem_orthogonal x
  have hqa1qx_zero : q.val (a.val ((1 - q.val) x)) = 0 := by
    have hmem : q.val (a.val ((1 - q.val) x)) ∈ U := by
      rw [projSupFamily_def]; exact U.starProjection_apply_mem _
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    have hq' := M.isStarProjection_coe hq
    calc ⟪q.val (a.val ((1 - q.val) x)), q.val (a.val ((1 - q.val) x))⟫_ℂ
        = ⟪a.val ((1 - q.val) x), q.val (q.val (a.val ((1 - q.val) x)))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint, hq'.isSelfAdjoint.star_eq]
      _ = ⟪a.val ((1 - q.val) x), q.val (a.val ((1 - q.val) x))⟫_ℂ := by
            have hqq : q.val (q.val (a.val ((1 - q.val) x))) = q.val (a.val ((1 - q.val) x)) :=
              DFunLike.congr_fun hq'.isIdempotentElem.eq _
            rw [hqq]
      _ = ⟪(1 - q.val) x, (star a.val) (q.val (a.val ((1 - q.val) x)))⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint]
      _ = 0 := inner_eq_zero_symm.mp
          ((U.mem_orthogonal _).mp h1qx_orth _ (hU_inv (star a) _ hmem))
  change a.val (q.val x) = q.val (a.val x)
  rw [h1, hq_aqx, hqa1qx_zero, add_zero]

lemma norm_isStarProjection_le_one {M : VonNeumannAlgebra H} {p : M} (hp : IsStarProjection p) :
    ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 = ‖p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

lemma re_eq_of_projLe_trace {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful) {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : StarProjection.ProjLe p q) (hτ : (τ p).re = (τ q).re) : p = q := by
  have hsub : IsStarProjection (q - p) := hpq.isStarProjection_sub hp hq
  have him := (positiveLinearMap_map_proj_nonneg_im_zero τ hsub).2
  have hτ0 : τ (star (q - p) * (q - p)) = 0 := by
    rw [hsub.isSelfAdjoint.star_eq, hsub.isIdempotentElem.eq, map_sub]
    exact Complex.ext (by simp [hτ]) (by simpa [map_sub] using him)
  exact (sub_eq_zero.mp (hfaith (q - p) hτ0)).symm

lemma re_eq_of_murrayVonNeumannEquiv {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {p q : M} (heq : StarProjection.MurrayVonNeumannEquiv p q) :
    (τ p).re = (τ q).re := by
  obtain ⟨v, rfl, rfl⟩ := heq
  exact congrArg Complex.re (hτ.2 (star v) v)

lemma trace_eq_of_murrayVonNeumannEquiv {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {p q : M} (heq : StarProjection.MurrayVonNeumannEquiv p q) :
    τ p = τ q := by
  obtain ⟨v, rfl, rfl⟩ := heq
  exact hτ.2 (star v) v

theorem hasSum_trace_projSupFamily_nat_of_isUltraweakNormLimit {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_ul : IsUltraweakNormLimit τ) (p : ℕ → M)
    (hp : ∀ n, IsStarProjection (p n)) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    HasSum (fun n ↦ (τ (p n)).re) (τ (projSupFamily p)).re := by
  let q := projSupFamily p
  have hq : IsStarProjection q := isStarProjection_projSupFamily p
  have hnn : ∀ n, 0 ≤ (τ (p n)).re := fun n ↦
    (positiveLinearMap_map_proj_nonneg_im_zero τ (hp n)).1
  have hbound : ∀ F : Finset ℕ, ∑ n ∈ F, (τ (p n)).re ≤ (τ q).re := fun F ↦ by
    obtain ⟨hsp, hle⟩ := isStarProjection_finset_sum_of_pairwise_mul_eq_zero p hp horth F
    simpa [map_sum, Complex.re_sum] using positiveLinearMap_re_le_of_projLe τ hsp hq hle
  have hsumm : Summable fun n ↦ (τ (p n)).re := summable_of_sum_le hnn hbound
  have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (τ (p n)).re)
      atTop (𝓝 (τ q).re) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, η, ξ, happrox⟩ := hτ_ul (ε / 2) (by positivity)
    have hhas_i : ∀ i : Fin m,
        HasSum (fun n : ℕ ↦ ⟪η i, (p n : H →L[ℂ] H) (ξ i)⟫_ℂ)
          ⟪η i, (q : H →L[ℂ] H) (ξ i)⟫_ℂ := fun i ↦
      (hasSum_projSupFamily_apply hp horth (ξ i)).1.map
        (innerSL ℂ (η i)) (innerSL ℂ (η i)).continuous
    have hsum_vec : Tendsto
        (fun N : ℕ ↦ ∑ i : Fin m,
          ⟪η i, ((∑ n ∈ Finset.range N, p n : M) : H →L[ℂ] H) (ξ i)⟫_ℂ)
        atTop (𝓝 (∑ i : Fin m, ⟪η i, (q : H →L[ℂ] H) (ξ i)⟫_ℂ)) := by
      have ht := (hasSum_sum (s := Finset.univ) fun i _ ↦ hhas_i i).tendsto_sum_nat
      refine ht.congr fun N ↦ ?_
      have hcoe : ((∑ n ∈ Finset.range N, p n : M) : H →L[ℂ] H) =
          ∑ n ∈ Finset.range N, (p n : H →L[ℂ] H) :=
        map_sum M.toStarSubalgebra.subtype _ _
      simp only [hcoe, FunLike.coe_sum, Finset.sum_apply, inner_sum]
      exact Finset.sum_comm
    rw [Metric.tendsto_atTop] at hsum_vec
    obtain ⟨N₀, hN₀⟩ := hsum_vec (ε / 2) (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hFN, hFN_le⟩ :=
      isStarProjection_finset_sum_of_pairwise_mul_eq_zero p hp horth (Finset.range N)
    let diff : M := q - ∑ n ∈ Finset.range N, p n
    have hdiff_proj : IsStarProjection diff := hFN_le.isStarProjection_sub hFN hq
    have hdiff_norm : ‖diff‖ ≤ 1 := norm_isStarProjection_le_one hdiff_proj
    have hτ_diff : ‖τ diff‖ ≤
        ε / 2 + ‖∑ i : Fin m, ⟪η i, (diff : H →L[ℂ] H) (ξ i)⟫_ℂ‖ := by
      have h1 := happrox diff
      let s := ∑ i : Fin m, ⟪η i, (diff : H →L[ℂ] H) (ξ i)⟫_ℂ
      have htri : ‖τ diff‖ ≤ ‖τ diff - s‖ + ‖s‖ := by
        simpa [s] using norm_add_le (τ diff - s) s
      have h2 : ‖τ diff - s‖ ≤ ε / 2 :=
        h1.trans (mul_le_of_le_one_right (by positivity) hdiff_norm)
      linarith
    have hvec_err :
        ‖∑ i : Fin m, ⟪η i, (diff : H →L[ℂ] H) (ξ i)⟫_ℂ‖ < ε / 2 := by
      have h := hN₀ N hN
      rw [dist_eq_norm, norm_sub_rev] at h
      have heq : ∑ i : Fin m, ⟪η i, (diff : H →L[ℂ] H) (ξ i)⟫_ℂ =
          ∑ i : Fin m, ⟪η i, (q : H →L[ℂ] H) (ξ i)⟫_ℂ -
          ∑ i : Fin m,
            ⟪η i, ((∑ n ∈ Finset.range N, p n : M) : H →L[ℂ] H) (ξ i)⟫_ℂ := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ⟪η i, (q.val - (∑ n ∈ Finset.range N, p n : M).val) (ξ i)⟫_ℂ = _
        rw [sub_apply, inner_sub_right]
      rwa [heq]
    rw [Real.dist_eq, abs_sub_comm]
    have hre_eq : (τ q).re - ∑ n ∈ Finset.range N, (τ (p n)).re = (τ diff).re := by
      simp [diff, map_sub, map_sum, Complex.sub_re, Complex.re_sum]
    rw [hre_eq]
    calc |(τ diff).re| ≤ ‖τ diff‖ := Complex.abs_re_le_norm _
      _ ≤ ε / 2 + ‖∑ i : Fin m, ⟪η i, (diff : H →L[ℂ] H) (ξ i)⟫_ℂ‖ := hτ_diff
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  rw [tendsto_nhds_unique htend hsumm.hasSum.tendsto_sum_nat]
  exact hsumm.hasSum

theorem hasSum_trace_projSupFamily_of_isUltraweakNormLimit {ι : Type*} {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_ul : IsUltraweakNormLimit τ) (hfaith : τ.IsFaithful)
    (p : ι → M) (hp : ∀ i, IsStarProjection (p i))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    HasSum (fun i ↦ (τ (p i)).re) (τ (projSupFamily p)).re := by
  have hnn : ∀ i, 0 ≤ (τ (p i)).re := fun i ↦
    (positiveLinearMap_map_proj_nonneg_im_zero τ (hp i)).1
  have hbound : ∀ F : Finset ι,
      ∑ i ∈ F, (τ (p i)).re ≤ (τ (projSupFamily p)).re := fun F ↦ by
    obtain ⟨hsp, hle⟩ := isStarProjection_finset_sum_of_pairwise_mul_eq_zero p hp horth F
    simpa [map_sum, Complex.re_sum] using
      positiveLinearMap_re_le_of_projLe τ hsp (isStarProjection_projSupFamily p) hle
  have hsumm : Summable fun i ↦ (τ (p i)).re := summable_of_sum_le hnn hbound
  have hsupp_eq : Function.support (fun i ↦ (τ (p i)).re) = {i | p i ≠ 0} := by
    ext i; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
    constructor
    · intro h h0; exact h (by simp [h0])
    · intro h0 hre
      have him := (positiveLinearMap_map_proj_nonneg_im_zero τ (hp i)).2
      exact h0 (hfaith (p i) (by
        rw [(hp i).isSelfAdjoint.star_eq, (hp i).isIdempotentElem.eq]
        exact Complex.ext hre him))
  have hcnt : ({i | p i ≠ 0} : Set ι).Countable := hsupp_eq ▸ hsumm.countable_support
  classical
  let S : Set ι := {i | p i ≠ 0}
  have _ : Countable S := hcnt.to_subtype
  obtain ⟨emb_fn, hemb_inj⟩ := Countable.exists_injective_nat S
  let r : ℕ → M := fun n ↦ if h : ∃ s : S, emb_fn s = n then p h.choose.val else 0
  have hr_proj (n : ℕ) : IsStarProjection (r n) := by
    dsimp [r]; split_ifs with h
    · exact hp h.choose.val
    · exact IsStarProjection.zero M
  have hr_orth (m n : ℕ) (hmn : m ≠ n) : r m * r n = 0 := by
    dsimp [r]; split_ifs with hm hn
    · refine horth hm.choose.val hn.choose.val fun heq ↦ hmn ?_
      rw [← hm.choose_spec, ← hn.choose_spec]; exact congrArg emb_fn (Subtype.ext heq)
    · simp
    · simp
    · simp
  have hr_emb (s : S) : r (emb_fn s) = p s.val := by
    have hex : ∃ s' : S, emb_fn s' = emb_fn s := ⟨s, rfl⟩
    have hchoose : hex.choose = s := hemb_inj hex.choose_spec
    simp only [r, dite_eq_left, hex, hchoose]
  have hr_sup : projSupFamily r = projSupFamily p := by
    apply Subtype.ext
    have hsub : (⨆ n, ((r n : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure =
        (⨆ i, ((p i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
      congr 1; refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun i ↦ ?_)
      · dsimp [r]; split_ifs with h
        · exact le_iSup (fun j ↦ ((p j : M) : H →L[ℂ] H).range.topologicalClosure) h.choose.val
        · simp
      · by_cases hi : p i = 0
        · simp [hi]
        · rw [← hr_emb ⟨i, hi⟩]
          exact le_iSup (fun n ↦ ((r n : M) : H →L[ℂ] H).range.topologicalClosure)
            (emb_fn ⟨i, hi⟩)
    simp only [projSupFamily_def, hsub]
  have hhas_r := hasSum_trace_projSupFamily_nat_of_isUltraweakNormLimit hτ_ul r hr_proj hr_orth
  rw [hr_sup] at hhas_r
  have htsum : ∑' i : ι, (τ (p i)).re = (τ (projSupFamily p)).re := by
    have h1 : ∑' i : ι, (τ (p i)).re = ∑' s : S, (τ (p s.val)).re :=
      (tsum_subtype_eq_of_support_subset (s := S) fun i hi ↦ by
        rw [hsupp_eq] at hi; exact hi).symm
    have h2 : ∑' n : ℕ, (τ (r n)).re = ∑' s : S, (τ (p s.val)).re := by
      have hsupp_r : Function.support (fun n : ℕ ↦ (τ (r n)).re) ⊆ Set.range emb_fn := by
        intro n hn; by_contra hnot
        have hnex : ¬ ∃ s : S, emb_fn s = n := fun ⟨s, hs⟩ ↦ hnot ⟨s, hs⟩
        have hr0 : r n = 0 := dite_eq_right_of_eq_false (eq_false hnex)
        exact hn (by simp [hr0])
      rw [← tsum_subtype_eq_of_support_subset hsupp_r]
      let e : S ≃ Set.range emb_fn := Equiv.ofInjective emb_fn hemb_inj
      rw [← e.tsum_eq (fun y : Set.range emb_fn ↦ (τ (r y.val)).re)]
      exact tsum_congr fun s ↦ by change (τ (r (emb_fn s))).re = _; rw [hr_emb s]
    rw [h1, ← h2, hhas_r.tsum_eq]
  exact htsum ▸ hsumm.hasSum

private lemma norm_eq_re_of_nonneg' {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  have hre : 0 ≤ z.re := (Complex.le_def.mp hz).1
  have him : z.im = 0 := (Complex.le_def.mp hz).2.symm
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  conv_lhs => rw [hz_eq]
  rw [Complex.norm_real, Real.norm_of_nonneg hre]

lemma norm_apply_central_mul_le {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    {w : M} (hw : StarProjection.IsCentralStarProjection w) (x : M) :
    ‖τ (w * x)‖ ≤ ‖x‖ * (τ w).re := by
  have hwx : w * x = star w * (x * w) := by
    conv_rhs =>
      rw [hw.isStarProjection.isSelfAdjoint.star_eq, hw.mul_comm x, ← mul_assoc,
        hw.isStarProjection.isIdempotentElem.eq]
  have hcs := PositiveLinearMap.norm_map_star_mul_le τ w (x * w)
  rw [← hwx, hw.isStarProjection.isSelfAdjoint.star_eq, hw.isStarProjection.isIdempotentElem.eq]
    at hcs
  have hstar : star (x * w) * (x * w) ≤ (‖x‖ ^ 2 : ℝ) • w := by
    have h1 := CStarAlgebra.star_left_conjugate_le_norm_smul (a := w) (b := star x * x)
      (hb := IsSelfAdjoint.star_mul_self x)
    have hnorm : ‖star x * x‖ = ‖x‖ ^ 2 := by
      rw [CStarRing.norm_star_mul_self, sq]
    have hprod : star w * (star x * x) * w = star (x * w) * (x * w) := by
      rw [star_mul, hw.isStarProjection.isSelfAdjoint.star_eq]; simp only [mul_assoc]
    have hrhs : ‖star x * x‖ • (star w * w) = (‖x‖ ^ 2 : ℝ) • w := by
      rw [hnorm, hw.isStarProjection.isSelfAdjoint.star_eq, hw.isStarProjection.isIdempotentElem.eq]
    rwa [hprod, hrhs] at h1
  have hnn_w : 0 ≤ (τ w).re :=
    (positiveLinearMap_map_proj_nonneg_im_zero τ hw.isStarProjection).1
  have hτw_norm : ‖τ w‖ = (τ w).re :=
    norm_eq_re_of_nonneg' (τ.map_nonneg hw.isStarProjection.nonneg)
  have hτ_le : τ (star (x * w) * (x * w)) ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) * τ w := by
    have h2 := OrderHomClass.mono τ hstar
    have hcoe : τ ((‖x‖ ^ 2 : ℝ) • w) = ((‖x‖ ^ 2 : ℝ) : ℂ) * τ w := by
      rw [← Complex.coe_smul, map_smul, smul_eq_mul]
    rwa [← hcoe]
  have hnn_b : 0 ≤ τ (star (x * w) * (x * w)) := τ.map_nonneg (star_mul_self_nonneg _)
  have him_w : (τ w).im = 0 :=
    (positiveLinearMap_map_proj_nonneg_im_zero τ hw.isStarProjection).2
  have hre_b : ‖τ (star (x * w) * (x * w))‖ ≤ ‖x‖ ^ 2 * (τ w).re := by
    rw [norm_eq_re_of_nonneg' hnn_b]
    calc (τ (star (x * w) * (x * w))).re
        ≤ (((‖x‖ ^ 2 : ℝ) : ℂ) * τ w).re := (Complex.le_def.mp hτ_le).1
      _ = ‖x‖ ^ 2 * (τ w).re := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, him_w]; ring
  have hsqrt_b : Real.sqrt ‖τ (star (x * w) * (x * w))‖ ≤ ‖x‖ * Real.sqrt (τ w).re := by
    calc Real.sqrt ‖τ (star (x * w) * (x * w))‖
        ≤ Real.sqrt (‖x‖ ^ 2 * (τ w).re) := Real.sqrt_le_sqrt hre_b
      _ = Real.sqrt (‖x‖ ^ 2) * Real.sqrt (τ w).re := Real.sqrt_mul (sq_nonneg _) _
      _ = ‖x‖ * Real.sqrt (τ w).re := by rw [Real.sqrt_sq (norm_nonneg x)]
  calc ‖τ (w * x)‖
      ≤ Real.sqrt (τ w).re * Real.sqrt ‖τ (star (x * w) * (x * w))‖ := by
          rwa [hτw_norm] at hcs
    _ ≤ Real.sqrt (τ w).re * (‖x‖ * Real.sqrt (τ w).re) :=
        mul_le_mul_of_nonneg_left hsqrt_b (Real.sqrt_nonneg _)
    _ = ‖x‖ * (Real.sqrt (τ w).re * Real.sqrt (τ w).re) := by ring
    _ = ‖x‖ * (τ w).re := by rw [Real.mul_self_sqrt hnn_w]

theorem hasSum_trace_projSupFamily_central_mul {ι : Type*} {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hτ_ul : IsUltraweakNormLimit τ)
    (hfaith : τ.IsFaithful) (c : ι → M)
    (hc : ∀ i, StarProjection.IsCentralStarProjection (c i))
    (horth : ∀ i j, i ≠ j → c i * c j = 0) (x : M) :
    HasSum (fun i ↦ (τ (c i * x)).re) (τ (projSupFamily c * x)).re := by
  have hhas := hasSum_trace_projSupFamily_of_isUltraweakNormLimit hτ_ul hfaith c
    (fun i ↦ (hc i).isStarProjection) horth
  have hsumm_norm : Summable fun i ↦ ‖(τ (c i * x)).re‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (hhas.summable.mul_left ‖x‖)
    calc ‖(τ (c i * x)).re‖ ≤ ‖τ (c i * x)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * (τ (c i)).re := norm_apply_central_mul_le (hc i) x
  have hsumm : Summable fun i ↦ (τ (c i * x)).re := hsumm_norm.of_norm
  let Q := projSupFamily c
  have hQ_cent : StarProjection.IsCentralStarProjection Q :=
    isCentralStarProjection_projSupFamily c hc
  have hsupp_eq : Function.support (fun i ↦ (τ (c i * x)).re) ⊆ {i | c i ≠ 0} := by
    intro i hi h0; exact hi (by simp [h0])
  have hcnt : ({i | c i ≠ 0} : Set ι).Countable := by
    have hsupp_tr : Function.support (fun i ↦ (τ (c i)).re) = {i | c i ≠ 0} := by
      ext i; simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
      constructor
      · intro h h0; exact h (by simp [h0])
      · intro h0 hre
        have him := (positiveLinearMap_map_proj_nonneg_im_zero τ (hc i).isStarProjection).2
        exact h0 (hfaith (c i) (by
          rw [(hc i).isStarProjection.isSelfAdjoint.star_eq,
            (hc i).isStarProjection.isIdempotentElem.eq]
          exact Complex.ext hre him))
    exact hsupp_tr ▸ hhas.summable.countable_support
  classical
  let S : Set ι := {i | c i ≠ 0}
  have _ : Countable S := hcnt.to_subtype
  obtain ⟨emb_fn, hemb_inj⟩ := Countable.exists_injective_nat S
  let r : ℕ → M := fun n ↦ if h : ∃ s : S, emb_fn s = n then c h.choose.val else 0
  have hr_proj (n : ℕ) : IsStarProjection (r n) := by
    dsimp [r]; split_ifs with h
    · exact (hc h.choose.val).isStarProjection
    · exact IsStarProjection.zero M
  have hr_orth (m n : ℕ) (hmn : m ≠ n) : r m * r n = 0 := by
    dsimp [r]; split_ifs with hm hn
    · refine horth hm.choose.val hn.choose.val fun heq ↦ hmn ?_
      rw [← hm.choose_spec, ← hn.choose_spec]; exact congrArg emb_fn (Subtype.ext heq)
    · simp
    · simp
    · simp
  have hr_emb (s : S) : r (emb_fn s) = c s.val := by
    have hex : ∃ s' : S, emb_fn s' = emb_fn s := ⟨s, rfl⟩
    have hchoose : hex.choose = s := hemb_inj hex.choose_spec
    simp only [r, dite_eq_left, hex, hchoose]
  have hr_sup : projSupFamily r = Q := by
    apply Subtype.ext
    have hsub : (⨆ n, ((r n : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure =
        (⨆ i, ((c i : M) : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
      congr 1; refine le_antisymm (iSup_le fun n ↦ ?_) (iSup_le fun i ↦ ?_)
      · dsimp [r]; split_ifs with h
        · exact le_iSup (fun j ↦ ((c j : M) : H →L[ℂ] H).range.topologicalClosure) h.choose.val
        · simp
      · by_cases hi : c i = 0
        · simp [hi]
        · rw [← hr_emb ⟨i, hi⟩]
          exact le_iSup (fun n ↦ ((r n : M) : H →L[ℂ] H).range.topologicalClosure)
            (emb_fn ⟨i, hi⟩)
    dsimp [Q]; simp only [projSupFamily_def, hsub]
  have hhas_r := hasSum_trace_projSupFamily_nat_of_isUltraweakNormLimit hτ_ul r hr_proj hr_orth
  rw [hr_sup] at hhas_r
  have hsumm_r : Summable fun n : ℕ ↦ (τ (r n * x)).re := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hhas_r.summable.mul_left ‖x‖)).of_norm
    have hrc : StarProjection.IsCentralStarProjection (r n) := by
      dsimp [r]; split_ifs with h
      · exact hc h.choose.val
      · exact ⟨IsStarProjection.zero M, fun a ↦ by simp⟩
    calc ‖(τ (r n * x)).re‖ ≤ ‖τ (r n * x)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * (τ (r n)).re := norm_apply_central_mul_le hrc x
  have hlim_r : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (τ (r n * x)).re) atTop
      (𝓝 (τ (Q * x)).re) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htail := hhas_r.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htail
    let δ : ℝ := (ε / (‖x‖ + 1)) ^ 2
    obtain ⟨N₀, hN₀⟩ := htail δ (by positivity)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨hFN, hFN_le⟩ :=
      isStarProjection_finset_sum_of_pairwise_mul_eq_zero r hr_proj hr_orth (Finset.range N)
    rw [hr_sup] at hFN_le
    let diff : M := Q - ∑ n ∈ Finset.range N, r n
    have hdiff_proj : IsStarProjection diff :=
      hFN_le.isStarProjection_sub hFN hQ_cent.isStarProjection
    have hdiff_re : (τ diff).re < δ := by
      have h := hN₀ N hN
      rw [Real.dist_eq, abs_sub_comm] at h
      have heq : (τ Q).re - ∑ n ∈ Finset.range N, (τ (r n)).re = (τ diff).re := by
        simp [diff, map_sub, map_sum, Complex.sub_re, Complex.re_sum]
      rw [heq] at h
      exact lt_of_le_of_lt (le_abs_self _) h
    have hcs := norm_apply_mul_proj_le hτ_tr x diff hdiff_proj
    have hdiff_mul : (τ (Q * x)).re - ∑ n ∈ Finset.range N, (τ (r n * x)).re =
        (τ (x * diff)).re := by
      have hsum_mul : (∑ n ∈ Finset.range N, r n) * x = ∑ n ∈ Finset.range N, r n * x :=
        Finset.sum_mul _ _ _
      have hdiff_comm : diff * x = x * diff := by
        dsimp [diff]; rw [sub_mul, mul_sub, hQ_cent.mul_comm x, Finset.sum_mul, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun n _ ↦ by
          dsimp [r]; split_ifs with h
          · exact ((hc h.choose.val).mul_comm x).symm
          · simp
      rw [← Complex.re_sum, ← map_sum, ← hsum_mul, ← Complex.sub_re, ← map_sub,
        ← sub_mul]
      change (τ (diff * x)).re = _
      rw [hdiff_comm]
    rw [Real.dist_eq, abs_sub_comm, hdiff_mul]
    calc |(τ (x * diff)).re| ≤ ‖τ (x * diff)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x‖ * Real.sqrt (τ diff).re := hcs
      _ ≤ ‖x‖ * Real.sqrt δ := by gcongr
      _ = ‖x‖ * (ε / (‖x‖ + 1)) := by rw [Real.sqrt_sq (by positivity)]
      _ < ε := by
          have hx_nn : 0 ≤ ‖x‖ := norm_nonneg x
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have htsum_r : ∑' n : ℕ, (τ (r n * x)).re = (τ (Q * x)).re :=
    tendsto_nhds_unique hsumm_r.hasSum.tendsto_sum_nat hlim_r
  have h1 : ∑' i : ι, (τ (c i * x)).re = ∑' s : S, (τ (c s.val * x)).re :=
    (tsum_subtype_eq_of_support_subset hsupp_eq).symm
  have h2 : ∑' n : ℕ, (τ (r n * x)).re = ∑' s : S, (τ (c s.val * x)).re := by
    have hsupp_r : Function.support (fun n : ℕ ↦ (τ (r n * x)).re) ⊆ Set.range emb_fn := by
      intro n hn; by_contra hnot
      have hnex : ¬ ∃ s : S, emb_fn s = n := fun ⟨s, hs⟩ ↦ hnot ⟨s, hs⟩
      have hr0 : r n = 0 := dite_eq_right_of_eq_false (eq_false hnex)
      exact hn (by simp [hr0])
    rw [← tsum_subtype_eq_of_support_subset hsupp_r]
    let e : S ≃ Set.range emb_fn := Equiv.ofInjective emb_fn hemb_inj
    rw [← e.tsum_eq (fun y : Set.range emb_fn ↦ (τ (r y.val * x)).re)]
    exact tsum_congr fun s ↦ by change (τ (r (emb_fn s) * x)).re = _; rw [hr_emb s]
  rw [← htsum_r, h2, ← h1]
  exact hsumm.hasSum

end NormalTraceAdditivity

section CentralComparisonAndBisection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Central-trace criterion for Murray–von Neumann subequivalence**: if `τ` is a faithful
tracial state and `(τ (w * e)).re ≤ (τ (w * f)).re` for every central projection `w ≤ z`, then
`z * e ≾ z * f`. -/
theorem murrayVonNeumannSubequiv_of_central_trace_le {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    {z e f : M} (hz : StarProjection.IsCentralStarProjection z)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (hle : ∀ w : M, StarProjection.IsCentralStarProjection w → StarProjection.ProjLe w z →
      (τ (w * e)).re ≤ (τ (w * f)).re) :
    StarProjection.MurrayVonNeumannSubequiv (z * e) (z * f) := by
  have hze : IsStarProjection (z * e) := isStarProjection_mul_central' hz he
  have hzf : IsStarProjection (z * f) := isStarProjection_mul_central' hz hf
  obtain ⟨c, hc, hc1, hc2⟩ := generalized_projection_comparison M hze hzf
  let w : M := (1 - c) * z
  have h1c : StarProjection.IsCentralStarProjection (1 - c) := isCentralStarProjection_one_sub' hc
  have hw : StarProjection.IsCentralStarProjection w := isCentralStarProjection_mul' h1c hz
  have hw_le_z : StarProjection.ProjLe w z := by
    rw [StarProjection.projLe_iff]; dsimp [w]
    rw [mul_assoc, hz.isStarProjection.isIdempotentElem.eq]
  have hwf_eq : (1 - c) * (z * f) = w * f := by dsimp [w]; rw [mul_assoc]
  have hwe_eq : (1 - c) * (z * e) = w * e := by dsimp [w]; rw [mul_assoc]
  rw [hwf_eq, hwe_eq] at hc2
  obtain ⟨r, hr, hr_le, hr_eq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hc2
  have hτ_r : (τ r).re = (τ (w * f)).re :=
    (re_eq_of_murrayVonNeumannEquiv hτ_tr hr_eq).symm
  have hτ_le_r : (τ (w * e)).re ≤ (τ r).re := by rw [hτ_r]; exact hle w hw hw_le_z
  have hτ_r_le : (τ r).re ≤ (τ (w * e)).re :=
    positiveLinearMap_re_le_of_projLe τ hr (isStarProjection_mul_central' hw he) hr_le
  have hr_eq_we : r = w * e :=
    re_eq_of_projLe_trace hfaith hr (isStarProjection_mul_central' hw he) hr_le
      (le_antisymm hτ_r_le hτ_le_r)
  have hwe_eq_wf : StarProjection.MurrayVonNeumannEquiv (w * e) (w * f) := by
    rw [← hr_eq_we]; exact hr_eq.symm
  obtain ⟨r₁, hr₁, hr₁_le, ⟨v₁, hv₁_star, hv₁_mul⟩⟩ :=
    StarProjection.murrayVonNeumannSubequiv_iff.mp hc1
  obtain ⟨v₂, hv₂_star, hv₂_mul⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp hwe_eq_wf
  let cz : M := c * z
  have hcz : StarProjection.IsCentralStarProjection cz := isCentralStarProjection_mul' hc hz
  have hcz_orth : cz * w = 0 := by
    dsimp [cz, w]
    calc (c * z) * ((1 - c) * z)
        = c * ((z * (1 - c)) * z) := by simp only [mul_assoc]
      _ = c * (((1 - c) * z) * z) := by rw [h1c.mul_comm z]
      _ = (c * (1 - c)) * (z * z) := by simp only [mul_assoc]
      _ = 0 := by
          rw [mul_sub, mul_one, hc.isStarProjection.isIdempotentElem.eq, sub_self, zero_mul]
  have hw_cz : w * cz = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hcz.isStarProjection hw.isStarProjection
      hcz_orth
  have hcz_star : star cz = cz := hcz.isStarProjection.isSelfAdjoint.star_eq
  have hw_star : star w = w := hw.isStarProjection.isSelfAdjoint.star_eq
  let u₁ : M := cz * v₁ * cz
  let u₂ : M := w * v₂ * w
  have hstar_u₁ : star u₁ = cz * star v₁ * cz := by
    dsimp [u₁]; rw [star_mul (cz * v₁) cz, star_mul cz v₁, hcz_star, ← mul_assoc]
  have hstar_u₂ : star u₂ = w * star v₂ * w := by
    dsimp [u₂]; rw [star_mul (w * v₂) w, star_mul w v₂, hw_star, ← mul_assoc]
  have hu₁_star : star u₁ * u₁ = cz * e := by
    rw [hstar_u₁]; dsimp [u₁]
    have hcz_e : c * (z * e) = cz * e := (mul_assoc c z e).symm
    calc (cz * star v₁ * cz) * (cz * v₁ * cz)
        = cz * (star v₁ * (cz * cz) * v₁) * cz := by simp only [mul_assoc]
      _ = cz * (star v₁ * cz * v₁) * cz := by rw [hcz.isStarProjection.isIdempotentElem.eq]
      _ = cz * (cz * (star v₁ * v₁)) * cz := by
          rw [hcz.mul_comm (star v₁)]; simp only [mul_assoc]
      _ = cz * (star v₁ * v₁) * cz := by
          rw [← mul_assoc cz cz, hcz.isStarProjection.isIdempotentElem.eq]
      _ = cz * (cz * e) * cz := by rw [hv₁_star, hcz_e]
      _ = cz * e := by
          rw [← mul_assoc cz cz, hcz.isStarProjection.isIdempotentElem.eq, mul_assoc,
            hcz.mul_comm e, ← mul_assoc, hcz.isStarProjection.isIdempotentElem.eq]
  have hu₁_mul : u₁ * star u₁ = cz * r₁ := by
    rw [hstar_u₁]; dsimp [u₁]
    calc (cz * v₁ * cz) * (cz * star v₁ * cz)
        = cz * (v₁ * (cz * cz) * star v₁) * cz := by simp only [mul_assoc]
      _ = cz * (v₁ * cz * star v₁) * cz := by rw [hcz.isStarProjection.isIdempotentElem.eq]
      _ = cz * (cz * (v₁ * star v₁)) * cz := by rw [hcz.mul_comm v₁]; simp only [mul_assoc]
      _ = cz * (v₁ * star v₁) * cz := by
          rw [← mul_assoc cz cz, hcz.isStarProjection.isIdempotentElem.eq]
      _ = cz * r₁ * cz := by rw [hv₁_mul]
      _ = cz * r₁ := by
          rw [mul_assoc, hcz.mul_comm r₁, ← mul_assoc, hcz.isStarProjection.isIdempotentElem.eq]
  have hu₂_star : star u₂ * u₂ = w * e := by
    rw [hstar_u₂]; dsimp [u₂]
    calc (w * star v₂ * w) * (w * v₂ * w)
        = w * (star v₂ * (w * w) * v₂) * w := by simp only [mul_assoc]
      _ = w * (star v₂ * w * v₂) * w := by rw [hw.isStarProjection.isIdempotentElem.eq]
      _ = w * (w * (star v₂ * v₂)) * w := by rw [hw.mul_comm (star v₂)]; simp only [mul_assoc]
      _ = w * (star v₂ * v₂) * w := by
          rw [← mul_assoc w w, hw.isStarProjection.isIdempotentElem.eq]
      _ = w * (w * e) * w := by rw [hv₂_star]
      _ = w * e := by
          rw [← mul_assoc w w, hw.isStarProjection.isIdempotentElem.eq, mul_assoc,
            hw.mul_comm e, ← mul_assoc, hw.isStarProjection.isIdempotentElem.eq]
  have hu₂_mul : u₂ * star u₂ = w * f := by
    rw [hstar_u₂]; dsimp [u₂]
    calc (w * v₂ * w) * (w * star v₂ * w)
        = w * (v₂ * (w * w) * star v₂) * w := by simp only [mul_assoc]
      _ = w * (v₂ * w * star v₂) * w := by rw [hw.isStarProjection.isIdempotentElem.eq]
      _ = w * (w * (v₂ * star v₂)) * w := by rw [hw.mul_comm v₂]; simp only [mul_assoc]
      _ = w * (v₂ * star v₂) * w := by
          rw [← mul_assoc w w, hw.isStarProjection.isIdempotentElem.eq]
      _ = w * (w * f) * w := by rw [hv₂_mul]
      _ = w * f := by
          rw [← mul_assoc w w, hw.isStarProjection.isIdempotentElem.eq, mul_assoc,
            hw.mul_comm f, ← mul_assoc, hw.isStarProjection.isIdempotentElem.eq]
  have hu₁_w : star u₁ * u₂ = 0 := by
    rw [hstar_u₁]; dsimp [u₁, u₂]
    calc (cz * star v₁ * cz) * (w * v₂ * w)
        = (cz * star v₁) * (cz * w) * (v₂ * w) := by simp only [mul_assoc]
      _ = 0 := by rw [hcz_orth, mul_zero, zero_mul]
  have hu₂_cz : star u₂ * u₁ = 0 := by
    rw [hstar_u₂]; dsimp [u₁, u₂]
    calc (w * star v₂ * w) * (cz * v₁ * cz)
        = (w * star v₂) * (w * cz) * (v₁ * cz) := by simp only [mul_assoc]
      _ = 0 := by rw [hw_cz, mul_zero, zero_mul]
  have hu₁₂_rng : u₁ * star u₂ = 0 := by
    rw [hstar_u₂]; dsimp [u₁, u₂]
    calc (cz * v₁ * cz) * (w * star v₂ * w)
        = (cz * v₁) * (cz * w) * (star v₂ * w) := by simp only [mul_assoc]
      _ = 0 := by rw [hcz_orth, mul_zero, zero_mul]
  have hu₂₁_rng : u₂ * star u₁ = 0 := by
    rw [hstar_u₁]; dsimp [u₁, u₂]
    calc (w * v₂ * w) * (cz * star v₁ * cz)
        = (w * v₂) * (w * cz) * (star v₁ * cz) := by simp only [mul_assoc]
      _ = 0 := by rw [hw_cz, mul_zero, zero_mul]
  have hcz_w_sum : cz + w = z := by
    dsimp [cz, w]; rw [← add_mul, add_sub_cancel, one_mul]
  let V : M := u₁ + u₂
  have hV_star : star V * V = z * e := by
    dsimp [V]; rw [star_add, add_mul, mul_add, mul_add, hu₁_star, hu₂_star, hu₁_w, hu₂_cz,
      add_zero, zero_add, ← add_mul, hcz_w_sum]
  have hV_mul : V * star V = cz * r₁ + w * f := by
    dsimp [V]; rw [star_add, mul_add, add_mul, add_mul, hu₁_mul, hu₂_mul, hu₁₂_rng,
      hu₂₁_rng, add_zero, zero_add]
  have hczr₁ : IsStarProjection (cz * r₁) := isStarProjection_mul_central' hcz hr₁
  have hwf : IsStarProjection (w * f) := isStarProjection_mul_central' hw hf
  have horth_rng : (cz * r₁) * (w * f) = 0 := by
    calc (cz * r₁) * (w * f) = (cz * w) * (r₁ * f) := by
          rw [mul_assoc cz r₁, ← mul_assoc r₁ w f, hw.mul_comm r₁, mul_assoc w r₁ f,
            ← mul_assoc cz w]
      _ = 0 := by rw [hcz_orth, zero_mul]
  have hV_rng_proj : IsStarProjection (cz * r₁ + w * f) :=
    isStarProjection_add' hczr₁ hwf horth_rng
  have hV_rng_le : StarProjection.ProjLe (cz * r₁ + w * f) (z * f) := by
    rw [StarProjection.projLe_iff, add_mul]
    have hczr₁_le : (cz * r₁) * (z * f) = cz * r₁ := by
      have hr₁_le' : r₁ * (z * f) = r₁ := by
        calc r₁ * (z * f) = (r₁ * (c * (z * f))) * (z * f) := by
              have h1 := hr₁_le.mul_eq
              change r₁ * (c * (z * f)) = r₁ at h1
              rw [h1]
          _ = r₁ * (c * ((z * f) * (z * f))) := by simp only [mul_assoc]
          _ = r₁ * (c * (z * f)) := by rw [hzf.isIdempotentElem.eq]
          _ = r₁ := hr₁_le.mul_eq
      rw [mul_assoc, hr₁_le']
    have hwf_le : (w * f) * (z * f) = w * f := by
      calc (w * f) * (z * f) = (w * z) * (f * f) := by
            rw [mul_assoc w f, ← mul_assoc f z f, hz.mul_comm f, mul_assoc z f f,
              ← mul_assoc w z]
        _ = w * f := by rw [hw_le_z.mul_eq, hf.isIdempotentElem.eq]
    rw [hczr₁_le, hwf_le]
  refine StarProjection.murrayVonNeumannSubequiv_iff.mpr
    ⟨cz * r₁ + w * f, hV_rng_proj, hV_rng_le,
      StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨V, hV_star, hV_mul⟩⟩

/-- **Central-trace criterion for Murray–von Neumann subequivalence**: if `τ` is a faithful
tracial state and `(τ (w * e)).re = (τ (w * f)).re` for every central projection `w ≤ z`, then
`MurrayVonNeumannEquiv (z * e) (z * f)`. -/
theorem murrayVonNeumannEquiv_of_central_trace_eq {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    {z e f : M} (hz : StarProjection.IsCentralStarProjection z)
    (he : IsStarProjection e) (hf : IsStarProjection f)
    (heq : ∀ w : M, StarProjection.IsCentralStarProjection w → StarProjection.ProjLe w z →
      (τ (w * e)).re = (τ (w * f)).re) :
    StarProjection.MurrayVonNeumannEquiv (z * e) (z * f) := by
  have hsub := murrayVonNeumannSubequiv_of_central_trace_le hτ_tr hfaith hz he hf
    fun w hw hwz ↦ (heq w hw hwz).le
  obtain ⟨r, hr, hr_le, hre⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
  have hτ_r : (τ r).re = (τ (z * f)).re := by
    rw [← re_eq_of_murrayVonNeumannEquiv hτ_tr hre,
      heq z hz (StarProjection.projLe_refl hz.isStarProjection)]
  have hr_eq : r = z * f :=
    re_eq_of_projLe_trace hfaith hr (isStarProjection_mul_central' hz hf) hr_le hτ_r
  rwa [hr_eq] at hre

private lemma central_dichotomy_t {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {r : M} {z : M} (hz : StarProjection.IsCentralStarProjection z) (hz0 : z ≠ 0) (t : ℝ) :
    (∃ v : M, StarProjection.IsCentralStarProjection v ∧ v ≠ 0 ∧
        StarProjection.ProjLe v z ∧
        ∀ w : M, StarProjection.IsCentralStarProjection w → StarProjection.ProjLe w v →
          t * (τ w).re ≤ (τ (w * r)).re) ∨
      (∃ v : M, StarProjection.IsCentralStarProjection v ∧ v ≠ 0 ∧
        StarProjection.ProjLe v z ∧
        ∀ w : M, StarProjection.IsCentralStarProjection w → StarProjection.ProjLe w v →
          (τ (w * r)).re ≤ t * (τ w).re) := by
  by_cases h1 : ∃ v : M, StarProjection.IsCentralStarProjection v ∧ v ≠ 0 ∧
      StarProjection.ProjLe v z ∧
      ∀ w : M, StarProjection.IsCentralStarProjection w → StarProjection.ProjLe w v →
        t * (τ w).re ≤ (τ (w * r)).re
  · exact Or.inl h1
  · refine Or.inr ?_
    have hlt_all : ∀ v : M, StarProjection.IsCentralStarProjection v → v ≠ 0 →
        StarProjection.ProjLe v z → ∃ w : M, StarProjection.IsCentralStarProjection w ∧
          w ≠ 0 ∧ StarProjection.ProjLe w v ∧ (τ (w * r)).re < t * (τ w).re := by
      intro v hv hv0 hvz
      by_contra hcon
      push Not at hcon
      exact h1 ⟨v, hv, hv0, hvz, fun w hw hwv ↦ by
        by_cases hw0 : w = 0
        · simp [hw0]
        · exact hcon w hw hw0 hwv⟩
    let P₁ : Set (Set M) :=
      {S | (∀ u ∈ S, StarProjection.IsCentralStarProjection u ∧ u ≠ 0 ∧
        StarProjection.ProjLe u z ∧ (τ (u * r)).re < t * (τ u).re) ∧
        S.Pairwise fun u₁ u₂ ↦ u₁ * u₂ = 0}
    obtain ⟨S₁, hS₁P, hS₁max⟩ := zorn_subset P₁ fun c hc hch ↦
      ⟨⋃₀ c, ⟨fun u ⟨T, hTc, huT⟩ ↦ (hc hTc).1 u huT,
        fun u ⟨T₁, hT₁, hu⟩ v ⟨T₂, hT₂, hv⟩ hne ↦ (hch.total hT₁ hT₂).elim
          (fun h ↦ (hc hT₂).2 (h hu) hv hne) (fun h ↦ (hc hT₁).2 hu (h hv) hne)⟩,
        fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
    let U₁ : M := projSupFamily (fun u : S₁ ↦ u.val)
    have hU₁_cent : StarProjection.IsCentralStarProjection U₁ :=
      isCentralStarProjection_projSupFamily _ fun u ↦ (hS₁P.1 u.val u.property).1
    have hU₁_le : StarProjection.ProjLe U₁ z :=
      projSupFamily_projLe (fun u : S₁ ↦ (hS₁P.1 u.val u.property).1.isStarProjection)
        hz.isStarProjection fun u ↦ (hS₁P.1 u.val u.property).2.2.1
    have hU₁_eq_z : U₁ = z := by
      let V₁ : M := z - U₁
      have hV₁_cent : StarProjection.IsCentralStarProjection V₁ :=
        isCentralStarProjection_sub' hz hU₁_cent hU₁_le
      have hV₁_le : StarProjection.ProjLe V₁ z := by
        rw [StarProjection.projLe_iff]; dsimp [V₁]
        rw [sub_mul, hz.isStarProjection.isIdempotentElem.eq, hU₁_le.mul_eq]
      by_contra hne
      have hV₁0 : V₁ ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
      obtain ⟨w, hw_cent, hw0, hw_le, hw_lt⟩ := hlt_all V₁ hV₁_cent hV₁0 hV₁_le
      have hw_not_mem : w ∉ S₁ := fun hmem ↦ by
        have hw_U₁ : StarProjection.ProjLe w U₁ :=
          projLe_projSupFamily (fun u : S₁ ↦ u.val)
            (fun u ↦ (hS₁P.1 u.val u.property).1.isStarProjection) ⟨w, hmem⟩
        have hU₁V₁ : U₁ * V₁ = 0 := by
          dsimp [V₁]; rw [mul_sub, hU₁_le.mul_eq,
            hU₁_cent.isStarProjection.isIdempotentElem.eq, sub_self]
        have hzero : w = (w * U₁) * V₁ := by rw [hw_U₁.mul_eq, hw_le.mul_eq]
        rw [mul_assoc, hU₁V₁, mul_zero] at hzero
        exact hw0 hzero
      have hins : insert w S₁ ∈ P₁ := by
        refine ⟨?_, ?_⟩
        · rintro u (rfl | hu)
          · exact ⟨hw_cent, hw0, hw_le.trans hV₁_le, hw_lt⟩
          · exact hS₁P.1 u hu
        · have horth : ∀ u ∈ S₁, w * u = 0 := fun u hu ↦ by
            have hu_U₁ : StarProjection.ProjLe u U₁ :=
              projLe_projSupFamily (fun x : S₁ ↦ x.val)
                (fun x ↦ (hS₁P.1 x.val x.property).1.isStarProjection) ⟨u, hu⟩
            have hV₁U₁ : V₁ * U₁ = 0 := by
              dsimp [V₁]; rw [sub_mul, hU₁_le.mul_eq_right hU₁_cent.isStarProjection
                hz.isStarProjection, hU₁_cent.isStarProjection.isIdempotentElem.eq, sub_self]
            calc w * u = (w * V₁) * (U₁ * u) := by
                  rw [hw_le.mul_eq, hu_U₁.mul_eq_right (hS₁P.1 u hu).1.isStarProjection
                    hU₁_cent.isStarProjection]
              _ = w * ((V₁ * U₁) * u) := by simp only [mul_assoc]
              _ = 0 := by rw [hV₁U₁, zero_mul, mul_zero]
          rintro u (rfl | hu) v (rfl | hv) huv
          · exact (huv rfl).elim
          · exact horth v hv
          · exact StarProjection.mul_eq_zero_symm_of_isStarProjection hw_cent.isStarProjection
              (hS₁P.1 u hu).1.isStarProjection (horth u hu)
          · exact hS₁P.2 hu hv huv
      exact hw_not_mem (hS₁max hins (Set.subset_insert _ _) (Set.mem_insert _ _))
    have hhas₁ := hasSum_trace_projSupFamily_of_isUltraweakNormLimit hτ_ul hfaith
      (fun u : S₁ ↦ u.val) (fun u ↦ (hS₁P.1 u.val u.property).1.isStarProjection)
      (fun u₁ u₂ hne ↦ hS₁P.2 u₁.property u₂.property (fun h ↦ hne (Subtype.ext h)))
    have hS₁_ne : Nonempty S₁ := by
      by_contra h_emp
      rw [not_nonempty_iff] at h_emp
      have hre0 : (τ U₁).re = 0 := by
        simpa [tsum_empty] using hhas₁.tsum_eq.symm
      have him0 := (positiveLinearMap_map_proj_nonneg_im_zero τ hU₁_cent.isStarProjection).2
      have hU₁0 : U₁ = 0 := hfaith U₁ (by
        rw [hU₁_cent.isStarProjection.isSelfAdjoint.star_eq,
          hU₁_cent.isStarProjection.isIdempotentElem.eq]
        exact Complex.ext hre0 him0)
      rw [hU₁0] at hU₁_eq_z
      exact hz0 hU₁_eq_z.symm
    have hhas₁_mul := hasSum_trace_projSupFamily_central_mul hτ_tr hτ_ul hfaith
      (fun u : S₁ ↦ u.val) (fun u ↦ (hS₁P.1 u.val u.property).1)
      (fun u₁ u₂ hne ↦ hS₁P.2 u₁.property u₂.property (fun h ↦ hne (Subtype.ext h))) r
    have hlt_z : (τ (z * r)).re < t * (τ z).re := by
      have hhas_diff : HasSum (fun u : S₁ ↦ t * (τ u.val).re - (τ (u.val * r)).re)
          (t * (τ U₁).re - (τ (U₁ * r)).re) :=
        (hhas₁.mul_left t).sub hhas₁_mul
      have hpos_term : ∀ u : S₁, 0 < t * (τ u.val).re - (τ (u.val * r)).re := fun u ↦
        sub_pos.mpr (hS₁P.1 u.val u.property).2.2.2
      have htsum_pos : 0 < ∑' u : S₁, (t * (τ u.val).re - (τ (u.val * r)).re) := by
        obtain ⟨u₀⟩ := hS₁_ne
        exact lt_of_lt_of_le (hpos_term u₀)
          (hhas_diff.summable.le_tsum u₀ fun u _ ↦ (hpos_term u).le)
      rw [hhas_diff.tsum_eq, hU₁_eq_z] at htsum_pos
      linarith
    let P₂ : Set (Set M) :=
      {S | (∀ u ∈ S, StarProjection.IsCentralStarProjection u ∧ u ≠ 0 ∧
        StarProjection.ProjLe u z ∧ t * (τ u).re < (τ (u * r)).re) ∧
        S.Pairwise fun u₁ u₂ ↦ u₁ * u₂ = 0}
    obtain ⟨S₂, hS₂P, hS₂max⟩ := zorn_subset P₂ fun c hc hch ↦
      ⟨⋃₀ c, ⟨fun u ⟨T, hTc, huT⟩ ↦ (hc hTc).1 u huT,
        fun u ⟨T₁, hT₁, hu⟩ v ⟨T₂, hT₂, hv⟩ hne ↦ (hch.total hT₁ hT₂).elim
          (fun h ↦ (hc hT₂).2 (h hu) hv hne) (fun h ↦ (hc hT₁).2 hu (h hv) hne)⟩,
        fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
    let U₂ : M := projSupFamily (fun u : S₂ ↦ u.val)
    have hU₂_cent : StarProjection.IsCentralStarProjection U₂ :=
      isCentralStarProjection_projSupFamily _ fun u ↦ (hS₂P.1 u.val u.property).1
    have hU₂_le : StarProjection.ProjLe U₂ z :=
      projSupFamily_projLe (fun u : S₂ ↦ (hS₂P.1 u.val u.property).1.isStarProjection)
        hz.isStarProjection fun u ↦ (hS₂P.1 u.val u.property).2.2.1
    let V₂ : M := z - U₂
    have hV₂_cent : StarProjection.IsCentralStarProjection V₂ :=
      isCentralStarProjection_sub' hz hU₂_cent hU₂_le
    have hV₂_le : StarProjection.ProjLe V₂ z := by
      rw [StarProjection.projLe_iff]; dsimp [V₂]
      rw [sub_mul, hz.isStarProjection.isIdempotentElem.eq, hU₂_le.mul_eq]
    have hV₂0 : V₂ ≠ 0 := by
      intro hV₂0
      have hU₂_eq_z : U₂ = z := (sub_eq_zero.mp hV₂0).symm
      have hhas₂ := hasSum_trace_projSupFamily_of_isUltraweakNormLimit hτ_ul hfaith
        (fun u : S₂ ↦ u.val) (fun u ↦ (hS₂P.1 u.val u.property).1.isStarProjection)
        (fun u₁ u₂ hne ↦ hS₂P.2 u₁.property u₂.property (fun h ↦ hne (Subtype.ext h)))
      have hS₂_ne : Nonempty S₂ := by
        by_contra h_emp
        rw [not_nonempty_iff] at h_emp
        have hre0 : (τ U₂).re = 0 := by
          simpa [tsum_empty] using hhas₂.tsum_eq.symm
        have him0 := (positiveLinearMap_map_proj_nonneg_im_zero τ hU₂_cent.isStarProjection).2
        have hU₂0 : U₂ = 0 := hfaith U₂ (by
          rw [hU₂_cent.isStarProjection.isSelfAdjoint.star_eq,
            hU₂_cent.isStarProjection.isIdempotentElem.eq]
          exact Complex.ext hre0 him0)
        rw [hU₂0] at hU₂_eq_z
        exact hz0 hU₂_eq_z.symm
      have hhas₂_mul := hasSum_trace_projSupFamily_central_mul hτ_tr hτ_ul hfaith
        (fun u : S₂ ↦ u.val) (fun u ↦ (hS₂P.1 u.val u.property).1)
        (fun u₁ u₂ hne ↦ hS₂P.2 u₁.property u₂.property (fun h ↦ hne (Subtype.ext h))) r
      have hhas_diff : HasSum (fun u : S₂ ↦ (τ (u.val * r)).re - t * (τ u.val).re)
          ((τ (U₂ * r)).re - t * (τ U₂).re) :=
        hhas₂_mul.sub (hhas₂.mul_left t)
      have hpos_term : ∀ u : S₂, 0 < (τ (u.val * r)).re - t * (τ u.val).re := fun u ↦
        sub_pos.mpr (hS₂P.1 u.val u.property).2.2.2
      have htsum_pos : 0 < ∑' u : S₂, ((τ (u.val * r)).re - t * (τ u.val).re) := by
        obtain ⟨u₀⟩ := hS₂_ne
        exact lt_of_lt_of_le (hpos_term u₀)
          (hhas_diff.summable.le_tsum u₀ fun u _ ↦ (hpos_term u).le)
      rw [hhas_diff.tsum_eq, hU₂_eq_z] at htsum_pos
      linarith
    refine ⟨V₂, hV₂_cent, hV₂0, hV₂_le, fun w hw hw_le ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hgt
    have hw_not_mem : w ∉ S₂ := fun hmem ↦ by
      have hw_U₂ : StarProjection.ProjLe w U₂ :=
        projLe_projSupFamily (fun u : S₂ ↦ u.val)
          (fun u ↦ (hS₂P.1 u.val u.property).1.isStarProjection) ⟨w, hmem⟩
      have hU₂V₂ : U₂ * V₂ = 0 := by
        dsimp [V₂]; rw [mul_sub, hU₂_le.mul_eq,
          hU₂_cent.isStarProjection.isIdempotentElem.eq, sub_self]
      have hzero : w = (w * U₂) * V₂ := by rw [hw_U₂.mul_eq, hw_le.mul_eq]
      rw [mul_assoc, hU₂V₂, mul_zero] at hzero
      exact hw0 hzero
    have hins : insert w S₂ ∈ P₂ := by
      refine ⟨?_, ?_⟩
      · rintro u (rfl | hu)
        · exact ⟨hw, hw0, hw_le.trans hV₂_le, hgt⟩
        · exact hS₂P.1 u hu
      · have horth : ∀ u ∈ S₂, w * u = 0 := fun u hu ↦ by
          have hu_U₂ : StarProjection.ProjLe u U₂ :=
            projLe_projSupFamily (fun x : S₂ ↦ x.val)
              (fun x ↦ (hS₂P.1 x.val x.property).1.isStarProjection) ⟨u, hu⟩
          have hV₂U₂ : V₂ * U₂ = 0 := by
            dsimp [V₂]; rw [sub_mul,
              hU₂_le.mul_eq_right hU₂_cent.isStarProjection hz.isStarProjection,
              hU₂_cent.isStarProjection.isIdempotentElem.eq, sub_self]
          calc w * u = (w * V₂) * (U₂ * u) := by
                rw [hw_le.mul_eq, hu_U₂.mul_eq_right (hS₂P.1 u hu).1.isStarProjection
                  hU₂_cent.isStarProjection]
            _ = w * ((V₂ * U₂) * u) := by simp only [mul_assoc]
            _ = 0 := by rw [hV₂U₂, zero_mul, mul_zero]
        rintro u (rfl | hu) v (rfl | hv) huv
        · exact (huv rfl).elim
        · exact horth v hv
        · exact StarProjection.mul_eq_zero_symm_of_isStarProjection hw.isStarProjection
            (hS₂P.1 u hu).1.isStarProjection (horth u hu)
        · exact hS₂P.2 hu hv huv
    exact hw_not_mem (hS₂max hins (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- Single-element central bisection: for any nonzero central projection `z₀` and `r : M` with
central trace ratio in `[0, 1]`, there exists a nonzero central `w ≤ z₀` on which the central
trace ratio of `r` varies by at most `δ`. -/
theorem exists_nonzero_central_osc_le_one {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) {r : M}
    (hr_bounds : ∀ w : M, StarProjection.IsCentralStarProjection w →
      0 ≤ (τ (w * r)).re ∧ (τ (w * r)).re ≤ (τ w).re)
    {z₀ : M} (hz₀ : StarProjection.IsCentralStarProjection z₀) (hz₀0 : z₀ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : M, StarProjection.IsCentralStarProjection w ∧ w ≠ 0 ∧
      StarProjection.ProjLe w z₀ ∧ ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
        ∀ w' : M, StarProjection.IsCentralStarProjection w' → StarProjection.ProjLe w' w →
          |(τ (w' * r)).re - c * (τ w').re| ≤ δ * (τ w').re := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hK_pos : 0 < K := by
    have : 0 < (K : ℝ) := lt_trans (by positivity) hK
    exact_mod_cast this
  have hinvK : (1 : ℝ) / K ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    have hK' : (1 : ℝ) < K * δ := (div_lt_iff₀ hδ).mp hK
    linarith
  let Good (w : M) : Prop :=
    StarProjection.IsCentralStarProjection w ∧ w ≠ 0 ∧ StarProjection.ProjLe w z₀ ∧
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ w' : M, StarProjection.IsCentralStarProjection w' →
        StarProjection.ProjLe w' w → |(τ (w' * r)).re - c * (τ w').re| ≤ δ * (τ w').re
  let StepProp (k : ℕ) : Prop :=
    (∃ w, Good w) ∨
    (∃ w : M, StarProjection.IsCentralStarProjection w ∧ w ≠ 0 ∧
      StarProjection.ProjLe w z₀ ∧ ∀ w' : M, StarProjection.IsCentralStarProjection w' →
        StarProjection.ProjLe w' w → ((k : ℝ) / K) * (τ w').re ≤ (τ (w' * r)).re)
  have hstep : ∀ k : ℕ, k ≤ K → StepProp k := by
    intro k hk
    induction k with
    | zero =>
      refine Or.inr ⟨z₀, hz₀, hz₀0, StarProjection.projLe_refl hz₀.isStarProjection,
        fun w' hw' _ ↦ ?_⟩
      simpa using (hr_bounds w' hw').1
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with hgood | ⟨w, hw, hw0, hw_le, hw_above⟩
      · exact Or.inl hgood
      · rcases central_dichotomy_t hτ_tr hfaith hτ_ul hw hw0 (((k + 1 : ℕ) : ℝ) / K) with
            ⟨v, hv, hv0, hv_le, hv_above⟩ | ⟨v, hv, hv0, hv_le, hv_below⟩
        · refine Or.inr ⟨v, hv, hv0, hv_le.trans hw_le, fun w' hw' hw'_le ↦ ?_⟩
          simpa [Nat.cast_succ] using hv_above w' hw' hw'_le
        · refine Or.inl ⟨v, hv, hv0, hv_le.trans hw_le, (k : ℝ) / K, by positivity, ?_, ?_⟩
          · rw [div_le_one (by positivity)]
            exact_mod_cast Nat.le_of_succ_le hk
          · intro w' hw' hw'_le
            have hlow : ((k : ℝ) / K) * (τ w').re ≤ (τ (w' * r)).re :=
              hw_above w' hw' (hw'_le.trans hv_le)
            have hup : (τ (w' * r)).re ≤ (((k + 1 : ℕ) : ℝ) / K) * (τ w').re :=
              hv_below w' hw' hw'_le
            have hnn : 0 ≤ (τ w').re :=
              (positiveLinearMap_map_proj_nonneg_im_zero τ hw'.isStarProjection).1
            rw [abs_le]
            constructor
            · linarith [mul_nonneg hδ.le hnn]
            · have hdiff : (((k + 1 : ℕ) : ℝ) / K - (k : ℝ) / K) * (τ w').re =
                  (1 / (K : ℝ)) * (τ w').re := by push_cast; ring
              nlinarith [mul_le_mul_of_nonneg_right hinvK hnn]
  rcases hstep K le_rfl with hgood | ⟨w, hw, hw0, hw_le, hw_above⟩
  · exact hgood
  · refine ⟨w, hw, hw0, hw_le, 1, zero_le_one, le_rfl, fun w' hw' hw'_le ↦ ?_⟩
    have h1 : (τ w').re ≤ (τ (w' * r)).re := by
      have h := hw_above w' hw' hw'_le
      rwa [div_self (by positivity), one_mul] at h
    have h2 : (τ (w' * r)).re ≤ (τ w').re := (hr_bounds w' hw').2
    have hnn : 0 ≤ (τ w').re :=
      (positiveLinearMap_map_proj_nonneg_im_zero τ hw'.isStarProjection).1
    have heq : (τ (w' * r)).re - 1 * (τ w').re = 0 := by linarith
    rw [heq, abs_zero]
    exact mul_nonneg hδ.le hnn

/-- Multi-element central bisection: for any nonzero central projection `z₀` and finite family
`r : Fin m → M` with central trace ratios in `[0, 1]`, there exists a nonzero central `w ≤ z₀`
on which all `r j` have central trace variation at most `δ`. -/
theorem exists_nonzero_central_osc_le {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) {m : ℕ} (r : Fin m → M)
    (hr_bounds : ∀ (j : Fin m) (w : M), StarProjection.IsCentralStarProjection w →
      0 ≤ (τ (w * r j)).re ∧ (τ (w * r j)).re ≤ (τ w).re)
    {z₀ : M} (hz₀ : StarProjection.IsCentralStarProjection z₀) (hz₀0 : z₀ ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : M, StarProjection.IsCentralStarProjection w ∧ w ≠ 0 ∧
      StarProjection.ProjLe w z₀ ∧ ∃ c : Fin m → ℝ, (∀ j, 0 ≤ c j ∧ c j ≤ 1) ∧
        ∀ (j : Fin m) (w' : M), StarProjection.IsCentralStarProjection w' →
          StarProjection.ProjLe w' w →
            |(τ (w' * r j)).re - c j * (τ w').re| ≤ δ * (τ w').re := by
  induction m with
  | zero =>
    exact ⟨z₀, hz₀, hz₀0, StarProjection.projLe_refl hz₀.isStarProjection, Fin.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ m ih =>
    obtain ⟨w₁, hw₁, hw₁0, hw₁_le, c₁, hc₁_b, hc₁_osc⟩ :=
      ih (fun j ↦ r j.castSucc) (fun j ↦ hr_bounds j.castSucc)
    obtain ⟨w₂, hw₂, hw₂0, hw₂_le, clast, hcl_ge, hcl_le, hcl_osc⟩ :=
      exists_nonzero_central_osc_le_one hτ_tr hfaith hτ_ul
        (hr_bounds (Fin.last m)) hw₁ hw₁0 hδ
    refine ⟨w₂, hw₂, hw₂0, hw₂_le.trans hw₁_le, Fin.snoc c₁ clast, ?_, ?_⟩
    · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using ⟨hcl_ge, hcl_le⟩
      · simpa using hc₁_b i
    · intro j w' hw' hw'_le
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using hcl_osc w' hw' hw'_le
      · simpa using hc₁_osc i w' hw' (hw'_le.trans hw₂_le)

/-- **Central bisection partition of unity**: for any finite family `r : Fin m → M` with central
trace ratios in `[0, 1]`, any `η > 0`, and any `δ > 0`, there exist finitely many pairwise
orthogonal nonzero central projections `c : Fin R → M` on which the central trace ratios of all
`r j` vary by at most `δ`, with remaining central projection `1 - ∑ c i` of trace `< η`. -/
theorem exists_central_partition_osc_le {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) {m : ℕ} (r : Fin m → M)
    (hr_bounds : ∀ (j : Fin m) (w : M), StarProjection.IsCentralStarProjection w →
      0 ≤ (τ (w * r j)).re ∧ (τ (w * r j)).re ≤ (τ w).re)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (R : ℕ) (c : Fin R → M) (val : Fin R → Fin m → ℝ),
      (∀ i, StarProjection.IsCentralStarProjection (c i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → c i₁ * c i₂ = 0) ∧
      (∀ i j, 0 ≤ val i j ∧ val i j ≤ 1) ∧
      (∀ (i : Fin R) (j : Fin m) (w' : M), StarProjection.IsCentralStarProjection w' →
        StarProjection.ProjLe w' (c i) →
        |(τ (w' * r j)).re - val i j * (τ w').re| ≤ δ * (τ w').re) ∧
      (τ (1 - ∑ i : Fin R, c i)).re < η := by
  let OscGood (u : M) : Prop :=
    StarProjection.IsCentralStarProjection u ∧ u ≠ 0 ∧
      ∃ val : Fin m → ℝ, (∀ j, 0 ≤ val j ∧ val j ≤ 1) ∧
        ∀ (j : Fin m) (w' : M), StarProjection.IsCentralStarProjection w' →
          StarProjection.ProjLe w' u →
            |(τ (w' * r j)).re - val j * (τ w').re| ≤ δ * (τ w').re
  let P : Set (Set M) :=
    {S | (∀ u ∈ S, OscGood u) ∧ S.Pairwise fun u₁ u₂ ↦ u₁ * u₂ = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun u ⟨T, hTc, huT⟩ ↦ (hc hTc).1 u huT,
      fun u ⟨T₁, hT₁, hu⟩ v ⟨T₂, hT₂, hv⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hu) hv hne) (fun h ↦ (hc hT₁).2 hu (h hv) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let Q : M := projSupFamily (fun u : S ↦ u.val)
  have hQ_cent : StarProjection.IsCentralStarProjection Q :=
    isCentralStarProjection_projSupFamily _ fun u ↦ (hSP.1 u.val u.property).1
  have hQ_one : Q = 1 := by
    let rem : M := 1 - Q
    have hrem_cent : StarProjection.IsCentralStarProjection rem :=
      isCentralStarProjection_one_sub' hQ_cent
    by_contra hne
    have hrem0 : rem ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp h0).symm
    obtain ⟨w, hw, hw0, hw_le, val, hval_b, hval_osc⟩ :=
      exists_nonzero_central_osc_le hτ_tr hfaith hτ_ul r hr_bounds hrem_cent hrem0 hδ
    have hw_not_mem : w ∉ S := fun hmem ↦ by
      have hw_Q : StarProjection.ProjLe w Q :=
        projLe_projSupFamily (fun u : S ↦ u.val) (fun u ↦
            (hSP.1 u.val u.property).1.isStarProjection)
          ⟨w, hmem⟩
      have hQ_rem : Q * rem = 0 := by
        dsimp [rem]; rw [mul_sub, mul_one, hQ_cent.isStarProjection.isIdempotentElem.eq, sub_self]
      have hzero : w = (w * Q) * rem := by rw [hw_Q.mul_eq, hw_le.mul_eq]
      rw [mul_assoc, hQ_rem, mul_zero] at hzero
      exact hw0 hzero
    have hins : insert w S ∈ P := by
      refine ⟨?_, ?_⟩
      · rintro u (rfl | hu)
        · exact ⟨hw, hw0, val, hval_b, hval_osc⟩
        · exact hSP.1 u hu
      · have horth : ∀ u ∈ S, w * u = 0 := fun u hu ↦ by
          have hu_Q : StarProjection.ProjLe u Q :=
            projLe_projSupFamily (fun x : S ↦ x.val)
              (fun x ↦ (hSP.1 x.val x.property).1.isStarProjection) ⟨u, hu⟩
          have hrem_Q : rem * Q = 0 := by
            dsimp [rem]
            rw [sub_mul, one_mul, hQ_cent.isStarProjection.isIdempotentElem.eq, sub_self]
          calc w * u = (w * rem) * (Q * u) := by
                rw [hw_le.mul_eq, hu_Q.mul_eq_right (hSP.1 u hu).1.isStarProjection
                  hQ_cent.isStarProjection]
            _ = w * ((rem * Q) * u) := by simp only [mul_assoc]
            _ = 0 := by rw [hrem_Q, zero_mul, mul_zero]
        rintro u (rfl | hu) v (rfl | hv) huv
        · exact (huv rfl).elim
        · exact horth v hv
        · exact StarProjection.mul_eq_zero_symm_of_isStarProjection hw.isStarProjection
            (hSP.1 u hu).1.isStarProjection (horth u hu)
        · exact hSP.2 hu hv huv
    exact hw_not_mem (hSmax hins (Set.subset_insert _ _) (Set.mem_insert _ _))
  have hhas := hasSum_trace_projSupFamily_of_isUltraweakNormLimit hτ_ul hfaith
    (fun u : S ↦ u.val) (fun u ↦ (hSP.1 u.val u.property).1.isStarProjection)
    (fun u₁ u₂ hne ↦ hSP.2 u₁.property u₂.property (fun h ↦ hne (Subtype.ext h)))
  have hhas_one : HasSum (fun u : S ↦ (τ u.val).re) (τ 1).re := by
    change HasSum _ (τ Q).re at hhas
    rwa [hQ_one] at hhas
  rw [HasSum, SummationFilter.unconditional_filter] at hhas_one
  obtain ⟨F₀, hF₀⟩ := Filter.mem_atTop_sets.mp (hhas_one (Metric.ball_mem_nhds _ hη))
  have hF0_dist : dist (∑ u ∈ F₀, (τ u.val).re) (τ 1).re < η := hF₀ F₀ le_rfl
  rw [Real.dist_eq, abs_sub_comm] at hF0_dist
  have hF0_le : ∑ u ∈ F₀, (τ u.val).re ≤ (τ 1).re := by
    have hsp := isCentralStarProjection_finset_sum' F₀ (fun u : S ↦ u.val)
      (fun u _ ↦ (hSP.1 u.val u.property).1)
      (fun u₁ _ u₂ _ hne ↦ hSP.2 u₁.property u₂.property (fun h ↦ hne (Subtype.ext h)))
    simpa [map_sum, Complex.re_sum] using
      positiveLinearMap_re_le_of_projLe τ hsp.isStarProjection (.one M)
        (StarProjection.projLe_one_right _)
  have hrem_lt : (τ (1 - ∑ u ∈ F₀, u.val)).re < η := by
    rw [map_sub, map_sum, Complex.sub_re, Complex.re_sum]
    rw [abs_of_nonneg (sub_nonneg.mpr hF0_le)] at hF0_dist
    exact hF0_dist
  let eqv := F₀.equivFin
  let R : ℕ := F₀.card
  let c : Fin R → M := fun i ↦ (eqv.symm i).val.val
  let val : Fin R → Fin m → ℝ := fun i ↦
    (hSP.1 (eqv.symm i).val.val (eqv.symm i).val.property).2.2.choose
  refine ⟨R, c, val, fun i ↦ (hSP.1 (c i) (eqv.symm i).val.property).1,
    fun i ↦ (hSP.1 (c i) (eqv.symm i).val.property).2.1, fun i₁ i₂ hne ↦ ?_,
    fun i ↦ (hSP.1 (c i) (eqv.symm i).val.property).2.2.choose_spec.1,
    fun i ↦ (hSP.1 (c i) (eqv.symm i).val.property).2.2.choose_spec.2, ?_⟩
  · refine hSP.2 (eqv.symm i₁).val.property (eqv.symm i₂).val.property fun h ↦ hne ?_
    exact eqv.symm.injective (Subtype.ext (Subtype.ext h))
  · have hsum_c : ∑ i : Fin R, c i = ∑ u ∈ F₀, u.val := by
      have h1 : (∑ i : Fin R, c i) = ∑ u : F₀, u.val.val :=
        Fintype.sum_equiv eqv.symm (fun i ↦ (eqv.symm i).val.val) (fun u ↦ u.val.val) fun _ ↦ rfl
      exact h1.trans (Finset.sum_coe_sort F₀ fun u ↦ u.val)
    rwa [hsum_c]

end CentralComparisonAndBisection

end VonNeumannAlgebra

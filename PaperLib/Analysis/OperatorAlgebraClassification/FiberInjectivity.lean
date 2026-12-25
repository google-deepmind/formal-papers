/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberFactorDisint
public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupBridge
public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupCrossedDisint
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIIAFD
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIISplit

import TauCeti.Analysis.CStarAlgebra.Basic

/-!
# Almost-Everywhere Injectivity and AFD Property of Fiber von Neumann Algebras

This module proves that if `N` is an injective von Neumann algebra on a separable complex Hilbert
space `K : Type` admitting a cyclic separating unit vector `Ω`, then for `skMeasure sk`-almost
every fiber `x : CantorSpace`:
- each Haagerup subalgebra `haagerupSubalg (fiberAlg sk x) U_x ... k` is AFD;
- `fiberAlg sk x` satisfies `HasUltraweakCPAP` and is hence injective;
- `fiberAlg sk x` is AFD (`ae_isAFD_fiberAlg`).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Topology
open Filter MeasureTheory TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section FiberSemidiscrete

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

private lemma fiber_hasUltraweakCPAP_of_haagerupSubalg
    (M : VonNeumannAlgebra E) (U : ℝ → (E →L[ℂ] E))
    (hU_unitary : ∀ t : ℝ, U t * star (U t) = 1 ∧ star (U t) * U t = 1)
    (hU_star : ∀ t : ℝ, star (U t) = U (-t))
    (hU_zero : U 0 = 1)
    (hU_add : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU_cont : ∀ v : E, Continuous (fun t : ℝ ↦ U t v))
    (hU_M : ∀ (t : ℝ) (x : E →L[ℂ] E), x ∈ M → U t * x * U (-t) ∈ M)
    (hNseq_afd : ∀ k : ℕ, (haagerupSubalg M U hU_unitary hU_star k).IsAFD) :
    M.HasUltraweakCPAP := by
  classical
  have _ : SeparableSpace (HaagerupSpace E) := lp.separableSpace (by norm_num)
  let N_tilde := crossedVNA M U hU_unitary hU_star
  let ι := crossedEmb M U hU_unitary hU_star
  let E₀ := crossedCompressCP M U hU_unitary hU_star hU_zero hU_add hU_M
  let N_seq := haagerupSubalg M U hU_unitary hU_star
  let E_seq := haagerupExpCP M U hU_unitary hU_star hU_zero hU_add hU_cont hU_M
  have hNseq_cp : ∀ k : ℕ, (N_seq k).HasStrongCPAP := fun k ↦
    ((isInjective_iff_hasUltraweakCPAP (N_seq k)).mp (hNseq_afd k).isInjective).hasStrongCPAP
  have hNseq_le : ∀ k : ℕ, N_seq k ≤ N_tilde := haagerupSubalg_le_crossedVNA
  have hEseq1 : ∀ k : ℕ, E_seq k 1 = 1 := fun k ↦
    Subtype.ext (by rw [haagerupExpCP_apply]; exact haagerupExp_one (K := E) k)
  have hE₀1 : E₀ 1 = 1 :=
    crossedCompressCP_one M U hU_unitary hU_star hU_zero hU_add hU_M
  have hE₀_inner : ∀ (u v : E) (T : N_tilde),
      ⟪u, (E₀ T).val v⟫_ℂ = ⟪crossedOmega u, T.val (crossedOmega v)⟫_ℂ :=
    crossedCompressCP_inner M U hU_unitary hU_star hU_zero hU_add hU_M
  intro F G ε hε
  set C : ℝ := 1 + ∑ x ∈ F, ‖(x : E →L[ℂ] E)‖
  have hC_pos : 0 < C :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hev_p : ∀ p ∈ G, ∀ᶠ R : ℕ in atTop,
      ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖ < ε / 3 :=
    fun p _ ↦ by
    have hlim : Tendsto (fun R : ℕ ↦ ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖)
        atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using
        tendsto_iff_norm_sub_tendsto_zero.mp (hasSum_lpIncl p.2).tendsto_sum_nat
    have hmul := (hlim.mul_const (2 * C)).mul_const ‖p.1‖
    rw [zero_mul, zero_mul] at hmul
    exact hmul.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))
  obtain ⟨R, hR_tail, hR_ge⟩ :=
    (((Filter.eventually_all_finset G).mpr hev_p).and (eventually_ge_atTop 1)).exists
  let δ : ℝ := ε / (3 * (R : ℝ))
  have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr hR_ge
  have hδ_pos : 0 < δ := by positivity
  let V₀ : Finset (E × E) :=
    (G.product (Finset.range R)).image fun q ↦ (q.1.2 q.2, q.1.1 q.2)
  have hev_k_pair : ∀ x ∈ F, ∀ q ∈ V₀, ∀ᶠ k : ℕ in atTop,
      ‖⟪crossedOmega q.1, ((E_seq k (ι x)).val - (ι x).val) (crossedOmega q.2)⟫_ℂ‖ <
        δ / 2 := fun x _ q _ ↦ by
    have ht := tendsto_haagerupExp_crossedRep_inner (hU_unitary := hU_unitary) (hU_star := hU_star)
      hU_zero hU_add hU_cont x.val (crossedOmega q.1) (crossedOmega q.2)
    have hsub := ht.sub_const ⟪crossedOmega q.1, (ι x).val (crossedOmega q.2)⟫_ℂ
    dsimp only [ι] at hsub
    rw [crossedEmb_apply, sub_self] at hsub
    have ht' : Tendsto (fun k ↦
        ⟪crossedOmega q.1, ((E_seq k (ι x)).val - (ι x).val) (crossedOmega q.2)⟫_ℂ)
        atTop (𝓝 0) :=
      hsub.congr fun k ↦ by
        dsimp only [E_seq, ι]
        rw [sub_apply, inner_sub_right, haagerupExpCP_apply, crossedEmb_apply]
    exact (tendsto_norm_zero.comp ht').eventually (gt_mem_nhds (by positivity : 0 < δ / 2))
  obtain ⟨k, hk_approx⟩ :=
    ((Filter.eventually_all_finset F).mpr fun x hx ↦
      (Filter.eventually_all_finset V₀).mpr (hev_k_pair x hx)).exists
  let Fk : Finset (N_seq k) := F.image fun x ↦ E_seq k (ι x)
  let Vk : Finset (HaagerupSpace E) := V₀.image fun q ↦ crossedOmega q.2
  set M_ω : ℝ := 1 + ∑ q ∈ V₀, ‖crossedOmega q.1‖
  have hMω_pos : 0 < M_ω :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let εk : ℝ := δ / (2 * M_ω)
  have hεk_pos : 0 < εk := by positivity
  obtain ⟨n, φk, ψk, _, _, hφk1, hψk1, hk_cp⟩ := hNseq_cp k Fk Vk hεk_pos
  let ιCP : CompletelyPositiveMap M N_tilde :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom ι.toNonUnitalStarAlgHom
  let incl_k : CompletelyPositiveMap (N_seq k) N_tilde :=
    CompletelyPositiveMap.ofNonUnitalStarAlgHom (inclusion (hNseq_le k)).toNonUnitalStarAlgHom
  let φ : CompletelyPositiveMap M (CStarMatrix (Fin n) (Fin n) ℂ) :=
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp φk
      (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp (E_seq k) ιCP)
  let ψ : CompletelyPositiveMap (CStarMatrix (Fin n) (Fin n) ℂ) M :=
    _root_.PaperLib.Analysis.OperatorAlgebraClassification.comp E₀
      (_root_.PaperLib.Analysis.OperatorAlgebraClassification.comp incl_k ψk)
  have hφ1 : φ 1 = 1 := by change φk (E_seq k (ι 1)) = 1; rw [map_one ι, hEseq1 k, hφk1]
  have hψ1 : ψ 1 = 1 := by change E₀ (incl_k (ψk 1)) = 1; rw [hψk1]; exact hE₀1
  have hφc : φ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hφ1]; exact CStarRing.norm_one_le
  have hψc : ψ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hψ1]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  refine ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, fun x hx p hp ↦ ?_⟩
  have hT_norm : ‖(ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)‖ ≤ 2 * C := by
    have hxC : ‖(x : E →L[ℂ] E)‖ ≤ C := by
      have h1 := Finset.single_le_sum (f := fun z : M ↦ ‖(z : E →L[ℂ] E)‖)
        (fun _ _ ↦ norm_nonneg _) hx
      dsimp only [C]; linarith
    have hψφ_le : ‖(ψ (φ x) : E →L[ℂ] E)‖ ≤ C := ((hψc (φ x)).trans (hφc x)).trans hxC
    calc ‖(ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)‖
        ≤ ‖(ψ (φ x) : E →L[ℂ] E)‖ + ‖(x : E →L[ℂ] E)‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add hψφ_le hxC
      _ = 2 * C := by ring
  have hinner_pair : ∀ q ∈ V₀, ‖⟪q.1,
        ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) q.2⟫_ℂ‖ < δ := fun q hq ↦ by
    have hq_le : ‖crossedOmega q.1‖ < M_ω := by
      have h1 := Finset.single_le_sum (f := fun r : E × E ↦ ‖crossedOmega r.1‖)
        (fun _ _ ↦ norm_nonneg _) hq
      dsimp only [M_ω]; linarith
    have h1_lt : ‖⟪crossedOmega q.1,
        ((incl_k (ψk (φk (E_seq k (ι x))))).val - (E_seq k (ι x)).val)
          (crossedOmega q.2)⟫_ℂ‖ < δ / 2 := by
      have hcp := hk_cp (E_seq k (ι x)) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        (crossedOmega q.2) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      calc ‖⟪crossedOmega q.1,
              ((incl_k (ψk (φk (E_seq k (ι x))))).val - (E_seq k (ι x)).val)
                (crossedOmega q.2)⟫_ℂ‖
          ≤ ‖crossedOmega q.1‖ *
              ‖((ψk (φk (E_seq k (ι x)))).val - (E_seq k (ι x)).val) (crossedOmega q.2)‖ :=
            norm_inner_le_norm _ _
        _ < M_ω * εk := (mul_le_mul_of_nonneg_right hq_le.le (norm_nonneg _)).trans_lt
            (mul_lt_mul_of_pos_left hcp hMω_pos)
        _ = δ / 2 := by dsimp only [εk]; field_simp
    have hsplit_inner : ⟪q.1, ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) q.2⟫_ℂ =
        ⟪crossedOmega q.1, ((incl_k (ψk (φk (E_seq k (ι x))))).val - (E_seq k (ι x)).val)
            (crossedOmega q.2)⟫_ℂ +
          ⟪crossedOmega q.1, ((E_seq k (ι x)).val - (ι x).val) (crossedOmega q.2)⟫_ℂ := by
      have ha1 : ⟪q.1, (ψ (φ x) : E →L[ℂ] E) q.2⟫_ℂ =
          ⟪crossedOmega q.1, (incl_k (ψk (φk (E_seq k (ι x))))).val (crossedOmega q.2)⟫_ℂ :=
        hE₀_inner q.1 q.2 (incl_k (ψk (φk (E_seq k (ι x)))))
      have ha2 : ⟪q.1, (x : E →L[ℂ] E) q.2⟫_ℂ =
          ⟪crossedOmega q.1, (ι x).val (crossedOmega q.2)⟫_ℂ := by
        conv_lhs => rw [show x = E₀ (ι x) from (crossedCompressCP_crossedEmb
          M U hU_unitary hU_star hU_zero hU_add hU_M x).symm]
        exact hE₀_inner q.1 q.2 (ι x)
      rw [sub_apply, inner_sub_right, ha1, ha2, sub_apply, inner_sub_right, sub_apply,
        inner_sub_right]; ring
    rw [hsplit_inner]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add h1_lt (hk_approx x hx q hq)).trans_eq (add_halves δ))
  have htrunc : ⟪p.2,
      lp.ampliation ℕ 2 ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) p.1⟫_ℂ =
      ⟪p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i),
        lp.ampliation ℕ 2 ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) p.1⟫_ℂ +
      ∑ i ∈ Finset.range R,
        ⟪p.2 i, ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) (p.1 i)⟫_ℂ := by
    have hsum : ⟪∑ i ∈ Finset.range R, lpIncl i (p.2 i),
        lp.ampliation ℕ 2 ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) p.1⟫_ℂ =
        ∑ i ∈ Finset.range R,
          ⟪p.2 i, ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) (p.1 i)⟫_ℂ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_lpIncl_left, lp.ampliation_apply_apply]
    rw [← hsum, inner_sub_left, sub_add_cancel]
  rw [htrunc]
  have htail_bd : ‖⟪p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i),
      lp.ampliation ℕ 2
        ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) p.1⟫_ℂ‖ < ε / 3 := by
    refine lt_of_le_of_lt ((norm_inner_le_norm _ _).trans ?_) (hR_tail p hp)
    calc ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ *
          ‖lp.ampliation ℕ 2 ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) p.1‖
        ≤ ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ *
            ((2 * C) * ‖p.1‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((norm_ampliation_nat_le _).trans hT_norm)
              (norm_nonneg _))
      _ = ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖ := by ring
  have hhead_bd : ‖∑ i ∈ Finset.range R,
      ⟪p.2 i, ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) (p.1 i)⟫_ℂ‖ < ε / 3 := by
    calc ‖∑ i ∈ Finset.range R,
            ⟪p.2 i, ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) (p.1 i)⟫_ℂ‖
        ≤ ∑ i ∈ Finset.range R,
            ‖⟪p.2 i, ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) (p.1 i)⟫_ℂ‖ :=
          norm_sum_le _ _
      _ < ∑ _i ∈ Finset.range R, δ := Finset.sum_lt_sum_of_nonempty
          (Finset.nonempty_range_iff.mpr (Nat.pos_iff_ne_zero.mp hR_ge)) fun i hi ↦
            hinner_pair (p.2 i, p.1 i)
              (Finset.mem_image.mpr ⟨(p, i), Finset.mem_product.mpr ⟨hp, hi⟩, rfl⟩)
      _ = ε / 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [δ]; field_simp
  linarith [norm_add_le
    ⟪p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i),
      lp.ampliation ℕ 2 ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) p.1⟫_ℂ
    (∑ i ∈ Finset.range R,
      ⟪p.2 i, ((ψ (φ x) : E →L[ℂ] E) - (x : E →L[ℂ] E)) (p.1 i)⟫_ℂ)]

end FiberSemidiscrete

section FiberTowerHelpers

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [SeparableSpace K] {N : VonNeumannAlgebra K}

private lemma crossedVNA_comm_ampliation (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hy : y ∈ crossedVNA N (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep)
      (fun t ↦ ⟨by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_mul_neg ..,
        by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_neg_mul ..⟩)
      (tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep)) (i : ℕ) :
    y * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * y := by
  let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
  have hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1 :=
    fun t ↦
      ⟨by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_mul_neg ..,
       by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_neg_mul ..⟩
  have hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t) :=
    tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep
  have hU_comm : ∀ t m, U_mod t * sk.z m = sk.z m * U_mod t := fun t m ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem m)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent m a ha).symm)
      (sk.hz_proj m).isSelfAdjoint t).symm
  have hgen_set : ∀ T ∈ crossedGenSet N U_mod hU_unitary hU_star,
      T * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * T := by
    rintro T (⟨a, haN, rfl⟩ | ⟨h, rfl⟩)
    · ext1 ξ; apply lp.ext; funext g
      simp only [mul_apply_eq_comp, lp.ampliation_apply_apply, crossedRep_apply]
      have ha_comm : a * sk.z i = sk.z i * a := (sk.hz_cent i a haN).symm
      have hc : (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) * sk.z i =
          sk.z i * (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) := by
        calc (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) * sk.z i
            = U_mod (-dyadicToReal g) * a * (U_mod (dyadicToReal g) * sk.z i) := by
              simp only [mul_assoc]
          _ = U_mod (-dyadicToReal g) * (a * sk.z i) * U_mod (dyadicToReal g) := by
              rw [hU_comm]; simp only [mul_assoc]
          _ = U_mod (-dyadicToReal g) * (sk.z i * a) * U_mod (dyadicToReal g) := by rw [ha_comm]
          _ = (U_mod (-dyadicToReal g) * sk.z i) * a * U_mod (dyadicToReal g) := by
              simp only [mul_assoc]
          _ = sk.z i * (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) := by
              rw [hU_comm]; simp only [mul_assoc]
      exact congrArg (fun S : K →L[ℂ] K ↦ S (ξ g)) hc
    · exact (lpShift_commute_ampliation h (sk.z i)).eq
  have hgen : lp.ampliation DyadicG 2 (sk.z i) ∈
      (crossedVNA N U_mod hU_unitary hU_star).commutant := by
    rw [crossedVNA_def, ← SetLike.mem_coe, coe_commutant_adjoin]
    rintro T (hT | hT)
    · exact hgen_set T hT
    · have hst := congrArg star (hgen_set (star T) hT)
      have hz_sa : star (lp.ampliation DyadicG 2 (sk.z i)) = lp.ampliation DyadicG 2 (sk.z i) := by
        rw [lp.star_ampliation, (sk.hz_proj i).isSelfAdjoint.star_eq]
      simpa only [star_mul, star_star, hz_sa] using hst.symm
  exact mem_commutant_iff.mp hgen y hy

private lemma haagerupDisint_finset_sum (sk : CountableSkeleton K N)
    {ι : Type*} (s : Finset ι) (f : ι → HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hf : ∀ j ∈ s, ∀ i,
      f j * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * f j) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (∑ j ∈ s, f j) x = ∑ j ∈ s, haagerupDisint sk (f j) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ae_of_all _ fun x ↦ haagerupDisint_zero sk x
  | @insert a t ha ih =>
      have hat : ∀ i, f a * lp.ampliation DyadicG 2 (sk.z i) =
          lp.ampliation DyadicG 2 (sk.z i) * f a := hf a (Finset.mem_insert_self a t)
      have hts : ∀ i, (∑ j ∈ t, f j) * lp.ampliation DyadicG 2 (sk.z i) =
          lp.ampliation DyadicG 2 (sk.z i) * ∑ j ∈ t, f j := fun i ↦ by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ hf j (Finset.mem_insert_of_mem hj) i
      simp_rw [Finset.sum_insert ha]
      filter_upwards [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj),
        haagerupDisint_add sk (f a) (∑ j ∈ t, f j) hat hts] with x hxih hxadd
      rw [hxadd, hxih]

private lemma disintOp_list_prod (sk : CountableSkeleton K N) (w : List ℕ) :
    ∀ᵐ x ∂skMeasure sk, ∃ hgood : GoodFiber sk x,
      disintOp sk (w.map sk.a₀).prod x = (w.map (fiberOp sk x hgood)).prod := by
  induction w with
  | nil =>
      filter_upwards [ae_goodFiber sk, disintOp_one sk] with x hgood hx1
      exact ⟨hgood, by simpa using hx1⟩
  | cons a t ih =>
      have ha_comm : ∀ i, sk.a₀ a * sk.z i = sk.z i * sk.a₀ a := fun i ↦
        (sk.hz_cent i (sk.a₀ a) (sk.ha₀_mem a)).symm
      have ht_mem : (t.map sk.a₀).prod ∈ N :=
        list_prod_mem fun z hz ↦ by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
          exact sk.ha₀_mem b
      have ht_comm : ∀ i, (t.map sk.a₀).prod * sk.z i = sk.z i * (t.map sk.a₀).prod :=
        fun i ↦ (sk.hz_cent i _ ht_mem).symm
      filter_upwards [ih, disintOp_fiberOp sk a,
        disintOp_mul sk (t.map sk.a₀).prod (sk.a₀ a) ht_comm ha_comm]
        with x ⟨hgood, hxt⟩ ⟨_, hxa⟩ hxmul
      refine ⟨hgood, ?_⟩
      simp only [List.map_cons, List.prod_cons]
      rw [hxmul, hxa, hxt]

private lemma starAlg_adjoin_monotone_iUnion {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (F : ℕ → StarSubalgebra ℂ A) (hF_mono : Monotone F) :
    (StarAlgebra.adjoin ℂ (⋃ m, (F m : Set A)) : Set A) = ⋃ m, (F m : Set A) := by
  apply Set.Subset.antisymm
  · intro x hx
    change x ∈ (StarAlgebra.adjoin ℂ (⋃ m, (F m : Set A))) at hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem y hy => exact hy
    | algebraMap c => exact Set.mem_iUnion.mpr ⟨0, (F 0).algebraMap_mem c⟩
    | add _ _ _ _ hx1 hx2 =>
        obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hx1
        obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hx2
        exact Set.mem_iUnion.mpr ⟨max m₁ m₂,
          (F (max m₁ m₂)).add_mem (hF_mono (le_max_left m₁ m₂) hm₁)
            (hF_mono (le_max_right m₁ m₂) hm₂)⟩
    | mul _ _ _ _ hx1 hx2 =>
        obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hx1
        obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hx2
        exact Set.mem_iUnion.mpr ⟨max m₁ m₂,
          (F (max m₁ m₂)).mul_mem (hF_mono (le_max_left m₁ m₂) hm₁)
            (hF_mono (le_max_right m₁ m₂) hm₂)⟩
    | star _ _ hx1 =>
        obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hx1
        exact Set.mem_iUnion.mpr ⟨m₁, star_mem hm₁⟩
  · exact fun x hx ↦ StarAlgebra.subset_adjoin ℂ _ hx

private lemma exists_sot_fin_approx_monotone (sk : CountableSkeleton K N)
    (F : ℕ → StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K))
    (hF_mono : Monotone F)
    (M : VonNeumannAlgebra (HaagerupSpace K))
    (hM_eq : adjoin (⋃ m, (F m : Set (HaagerupSpace K →L[ℂ] HaagerupSpace K))) = M)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K} (hy : y ∈ M)
    (enum : ℕ → DyadicG × ℕ) (j : ℕ) :
    ∃ u : HaagerupSpace K →L[ℂ] HaagerupSpace K,
      (∃ m : ℕ, u ∈ F m) ∧ ‖u‖ ≤ ‖y‖ + 1 ∧ ∀ i ≤ j,
        ‖(u - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2))‖ <
          (1 / 4 : ℝ) ^ j := by
  classical
  let S₀ := StarAlgebra.adjoin ℂ
    (⋃ m, (F m : Set (HaagerupSpace K →L[ℂ] HaagerupSpace K)))
  let M_bd : ℝ := ‖y‖ + 1
  have hM_pos : 0 < M_bd := by positivity
  let y_scaled : HaagerupSpace K →L[ℂ] HaagerupSpace K := M_bd⁻¹ • y
  have hy_sc_mem :
      y_scaled ∈
        (S₀ : Set (HaagerupSpace K →L[ℂ] HaagerupSpace K)).centralizer.centralizer := by
    have hy' : y_scaled ∈ M := M.smul_mem hy _
    rw [← hM_eq, ← adjoin_starAlgebraAdjoin, ← SetLike.mem_coe,
      coe_adjoin_of_star_subset (StarMemClass.star_coe_eq _).subset] at hy'
    exact hy'
  have hy_sc_ball :
      y_scaled ∈ Metric.closedBall (0 : HaagerupSpace K →L[ℂ] HaagerupSpace K) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hM_pos.le]
    rw [inv_mul_le_one₀ hM_pos]; linarith
  let qCLM := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (HaagerupSpace K) (HaagerupSpace K)
  have hy_in_cl : qCLM y_scaled ∈
      closure (qCLM '' ((S₀ : Set _) ∩ Metric.closedBall 0 1)) := by
    rw [S₀.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨y_scaled, ⟨hy_sc_mem, hy_sc_ball⟩, rfl⟩
  let F_fin : Finset (HaagerupSpace K) :=
    (Finset.range (j + 1)).image fun i ↦
      lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2)
  let U_nbhd : Set (HaagerupSpace K →Lₚₜ[ℂ] HaagerupSpace K) :=
    ⋂ ξ : F_fin, {T : HaagerupSpace K →Lₚₜ[ℂ] HaagerupSpace K |
      ‖T ξ.val - y_scaled ξ.val‖ < M_bd⁻¹ * (1 / 4 : ℝ) ^ j}
  have hU_open : IsOpen U_nbhd :=
    isOpen_iInter_of_finite fun ξ ↦
      isOpen_lt ((continuous_eval_const ξ.val).sub continuous_const).norm continuous_const
  have hy_in_U : qCLM y_scaled ∈ U_nbhd := by
    simp only [U_nbhd, Set.mem_iInter, Set.mem_ofPred_eq]
    intro ξ; change ‖y_scaled ξ.val - y_scaled ξ.val‖ < _; rw [sub_self, norm_zero]; positivity
  obtain ⟨_, hw₀U, w₀, ⟨hw₀S, hw₀ball⟩, rfl⟩ :=
    mem_closure_iff.mp hy_in_cl U_nbhd hU_open hy_in_U
  have hw₀_union :
      M_bd • w₀ ∈ ⋃ m, (F m : Set (HaagerupSpace K →L[ℂ] HaagerupSpace K)) := by
    rw [← starAlg_adjoin_monotone_iUnion F hF_mono]
    exact S₀.smul_mem hw₀S _
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hw₀_union
  refine ⟨M_bd • w₀, ⟨m, hm⟩, ?_, fun i hi ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hw₀ball
    rw [norm_smul, Real.norm_of_nonneg hM_pos.le]
    exact (mul_le_mul_of_nonneg_left hw₀ball hM_pos.le).trans_eq (mul_one M_bd)
  · have hξ : lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2) ∈
        F_fin :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
    have hw_lt :
        ‖w₀ (lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2)) -
          y_scaled (lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2))‖ <
        M_bd⁻¹ * (1 / 4 : ℝ) ^ j := by
      simp only [U_nbhd, Set.mem_iInter, Set.mem_ofPred_eq] at hw₀U
      exact hw₀U ⟨_, hξ⟩
    have hsub : M_bd • w₀ - y = M_bd • (w₀ - y_scaled) := by
      dsimp only [y_scaled]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
    rw [hsub, smul_apply, norm_smul, Real.norm_of_nonneg hM_pos.le, sub_apply]
    calc M_bd * ‖w₀ (lp.single 2 (enum i).1 (sk.v₀ (enum i).2)) -
            y_scaled (lp.single 2 (enum i).1 (sk.v₀ (enum i).2))‖
        < M_bd * (M_bd⁻¹ * (1 / 4 : ℝ) ^ j) := mul_lt_mul_of_pos_left hw_lt hM_pos
      _ = (1 / 4 : ℝ) ^ j := by rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]

private lemma exists_sot_seq_monotone (sk : CountableSkeleton K N)
    (F : ℕ → StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K))
    (hF_mono : Monotone F)
    (M : VonNeumannAlgebra (HaagerupSpace K))
    (hM_eq : adjoin (⋃ m, (F m : Set (HaagerupSpace K →L[ℂ] HaagerupSpace K))) = M)
    {y : HaagerupSpace K →L[ℂ] HaagerupSpace K} (hy : y ∈ M) :
    ∃ (u : ℕ → HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (B : ℝ) (C : DyadicG → ℕ → ℝ),
      0 ≤ B ∧ (∀ g m, 0 ≤ C g m) ∧
      (∀ j, ∃ m, u j ∈ F m) ∧ (∀ j, ‖u j‖ ≤ B) ∧
      (∀ (g : DyadicG) (m j : ℕ),
        ‖(u j - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2 ≤
          C g m * (1 / 16 : ℝ) ^ j) := by
  classical
  let M_bd : ℝ := ‖y‖ + 1
  have hM_pos : 0 < M_bd := by positivity
  have _ : Countable (DyadicG × ℕ) := inferInstance
  let enum : ℕ → DyadicG × ℕ := fun i ↦ (exists_surjective_nat (DyadicG × ℕ)).choose i
  have henum : Function.Surjective enum := (exists_surjective_nat (DyadicG × ℕ)).choose_spec
  choose u hu_F hu_bd hu_lt using
    fun j ↦ exists_sot_fin_approx_monotone sk F hF_mono M hM_eq hy enum j
  let C : DyadicG → ℕ → ℝ := fun g m ↦
    let i₀ := (henum (g, m)).choose
    max 1 ((16 : ℝ) ^ i₀ * (2 * M_bd * ‖sk.v₀ m‖) ^ 2)
  refine ⟨u, M_bd, C, hM_pos.le, fun g m ↦ le_trans zero_le_one (le_max_left _ _),
    hu_F, hu_bd, fun g m j ↦ ?_⟩
  let i₀ := (henum (g, m)).choose
  have hi₀ : enum i₀ = (g, m) := (henum (g, m)).choose_spec
  by_cases hle : i₀ ≤ j
  · have h1 := (hu_lt j i₀ hle).le
    rw [hi₀] at h1
    calc ‖(u j - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2
        ≤ ((1 / 4 : ℝ) ^ j) ^ 2 := by gcongr
      _ = 1 * (1 / 16 : ℝ) ^ j := by
          rw [one_mul, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
      _ ≤ C g m * (1 / 16 : ℝ) ^ j := by gcongr; exact le_max_left _ _
  · have hlt : j ≤ i₀ := Nat.le_of_not_ge hle
    have hnorm_y : ‖y‖ ≤ M_bd := by dsimp only [M_bd]; linarith
    have hnorm : ‖u j - y‖ ≤ 2 * M_bd :=
      (norm_sub_le (u j) y).trans (by linarith [hu_bd j, hnorm_y])
    have hv : ‖(lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ = ‖sk.v₀ m‖ :=
      lp.norm_single (E := fun _ : DyadicG ↦ K) (p := 2) (by norm_num) g (sk.v₀ m)
    have hbd1 : ‖(u j - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ≤
        2 * M_bd * ‖sk.v₀ m‖ :=
      ((u j - y).le_opNorm _).trans (by
        rw [hv]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg (sk.v₀ m)))
    have hsq : ‖(u j - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2 ≤
        (2 * M_bd * ‖sk.v₀ m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd1 2
    have hpow : (1 / 16 : ℝ) ^ i₀ ≤ (1 / 16 : ℝ) ^ j :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    have hid : (2 * M_bd * ‖sk.v₀ m‖) ^ 2 =
        ((16 : ℝ) ^ i₀ * (2 * M_bd * ‖sk.v₀ m‖) ^ 2) * (1 / 16 : ℝ) ^ i₀ := by
      rw [mul_comm ((16 : ℝ) ^ i₀) _, mul_assoc,
        mul_assoc _ ((16 : ℝ) ^ i₀) ((1 / 16 : ℝ) ^ i₀), ← mul_pow,
        show (16 : ℝ) * (1 / 16) = 1 by norm_num, one_pow, mul_one]
    have hleC : (16 : ℝ) ^ i₀ * (2 * M_bd * ‖sk.v₀ m‖) ^ 2 ≤ C g m := le_max_right _ _
    exact hsq.trans (hid.symm ▸ (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
      (mul_le_mul_of_nonneg_right hleC (by positivity)))

private lemma mem_of_wot_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : VonNeumannAlgebra E) (T : ℕ → E →L[ℂ] E) (L : E →L[ℂ] E)
    (hT : ∀ j, T j ∈ M)
    (hlim : ∀ ξ η : E,
      Tendsto (fun j ↦ ⟪ξ, T j η⟫_ℂ) atTop (𝓝 ⟪ξ, L η⟫_ℂ)) :
    L ∈ M := by
  rw [← SetLike.mem_coe, ← M.centralizer_centralizer]
  intro z hz
  ext1 η
  apply ext_inner_left ℂ; intro ξ
  have heq : ∀ j, ⟪ξ, (z * T j) η⟫_ℂ = ⟪ξ, (T j * z) η⟫_ℂ := fun j ↦ by
    have hc : z * T j = T j * z := (hz (T j) (hT j)).symm
    rw [hc]
  have hL :
      Tendsto (fun j ↦ ⟪ξ, (z * T j) η⟫_ℂ) atTop (𝓝 ⟪ξ, (z * L) η⟫_ℂ) := by
    simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left z]
    exact hlim (ContinuousLinearMap.adjoint z ξ) η
  have hR :
      Tendsto (fun j ↦ ⟪ξ, (T j * z) η⟫_ℂ) atTop (𝓝 ⟪ξ, (L * z) η⟫_ℂ) := by
    simp only [mul_apply_eq_comp]
    exact hlim ξ (z η)
  exact tendsto_nhds_unique (hL.congr heq) hR

private lemma sot_tendsto_crossedRep {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : ℝ → E →L[ℂ] E)
    (hU_unitary : ∀ t : ℝ, U t * star (U t) = 1 ∧ star (U t) * U t = 1)
    (hU_star : ∀ t : ℝ, star (U t) = U (-t))
    (a_seq : ℕ → E →L[ℂ] E) (a : E →L[ℂ] E) (B : ℝ)
    (ha_bd : ∀ j, ‖a_seq j‖ ≤ B)
    (ha_sot : ∀ v : E, Tendsto (fun j ↦ a_seq j v) atTop (𝓝 (a v)))
    (ξ : HaagerupSpace E) :
    Tendsto (fun j ↦ crossedRep U hU_unitary hU_star (a_seq j) ξ) atTop
      (𝓝 (crossedRep U hU_unitary hU_star a ξ)) := by
  have hB_nn : 0 ≤ B := (norm_nonneg (a_seq 0)).trans (ha_bd 0)
  have hnorm_rep : ∀ (T : E →L[ℂ] E), ‖crossedRep U hU_unitary hU_star T‖ ≤ ‖T‖ :=
    NonUnitalStarAlgHom.norm_apply_le (crossedRep U hU_unitary hU_star)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := B + ‖a‖ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨s, hs⟩ := ((lp.hasSum_single (by norm_num) ξ).eventually
    (Metric.ball_mem_nhds ξ (by positivity : 0 < ε / (3 * M)))).exists
  let ζ : HaagerupSpace E := ∑ g ∈ s, lp.single (E := fun _ : DyadicG ↦ E) 2 g (ξ g)
  have hζ_dist : ‖ξ - ζ‖ < ε / (3 * M) := by
    simpa [ζ, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hs
  have hev_g : ∀ g ∈ s, Tendsto (fun j ↦
      crossedRep U hU_unitary hU_star (a_seq j)
        (lp.single (E := fun _ : DyadicG ↦ E) 2 g (ξ g))) atTop
      (𝓝 (crossedRep U hU_unitary hU_star a
        (lp.single (E := fun _ : DyadicG ↦ E) 2 g (ξ g)))) := fun g _ ↦ by
    have heq (T : E →L[ℂ] E) :
        crossedRep U hU_unitary hU_star T (lp.single (E := fun _ : DyadicG ↦ E) 2 g (ξ g)) =
          lp.single (E := fun _ : DyadicG ↦ E) 2 g
            (U (-dyadicToReal g) (T (U (dyadicToReal g) (ξ g)))) := by
      apply lp.ext; funext h
      rw [crossedRep_apply, lp.single_apply, lp.single_apply]
      by_cases hh : h = g
      · subst hh; simp
      · simp [hh]
    simp_rw [heq]
    have h1 : Tendsto (fun j ↦ U (-dyadicToReal g) (a_seq j (U (dyadicToReal g) (ξ g))))
        atTop (𝓝 (U (-dyadicToReal g) (a (U (dyadicToReal g) (ξ g))))) :=
      (U (-dyadicToReal g)).continuous.continuousAt.tendsto.comp
        (ha_sot (U (dyadicToReal g) (ξ g)))
    exact (lp.isometry_single (E := fun _ : DyadicG ↦ E) (p := 2)
      g).continuous.continuousAt.tendsto.comp h1
  have hζ_tend : Tendsto (fun j ↦ crossedRep U hU_unitary hU_star (a_seq j) ζ) atTop
      (𝓝 (crossedRep U hU_unitary hU_star a ζ)) := by
    let f_g : DyadicG → ℕ → HaagerupSpace E := fun g j ↦
      crossedRep U hU_unitary hU_star (a_seq j) (lp.single (E := fun _ : DyadicG ↦ E) 2 g (ξ g))
    let y_g : DyadicG → HaagerupSpace E := fun g ↦
      crossedRep U hU_unitary hU_star a (lp.single (E := fun _ : DyadicG ↦ E) 2 g (ξ g))
    have hsum : ∀ u : Finset DyadicG, (∀ g ∈ u, Tendsto (f_g g) atTop (𝓝 (y_g g))) →
        Tendsto (fun j ↦ ∑ g ∈ u, f_g g j) atTop (𝓝 (∑ g ∈ u, y_g g)) :=
      fun u hu ↦ by
      induction u using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert g t hg ih =>
          simp only [Finset.sum_insert hg]
          exact (hu g (Finset.mem_insert_self g t)).add
            (ih fun h hh ↦ hu h (Finset.mem_insert_of_mem hh))
    simpa only [ζ, map_sum] using hsum s hev_g
  filter_upwards [(Metric.tendsto_nhds.mp hζ_tend) (ε / 3) (by positivity)] with j hj
  rw [dist_eq_norm] at hj ⊢
  have h1 : ‖crossedRep U hU_unitary hU_star (a_seq j) (ξ - ζ)‖ < ε / 3 :=
    calc ‖crossedRep U hU_unitary hU_star (a_seq j) (ξ - ζ)‖
        ≤ ‖crossedRep U hU_unitary hU_star (a_seq j)‖ * ‖ξ - ζ‖ :=
          (crossedRep U hU_unitary hU_star (a_seq j)).le_opNorm _
      _ ≤ B * ‖ξ - ζ‖ :=
          mul_le_mul_of_nonneg_right ((hnorm_rep _).trans (ha_bd j)) (norm_nonneg _)
      _ ≤ M * ‖ξ - ζ‖ := by gcongr; dsimp only [M]; linarith [norm_nonneg a]
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hζ_dist hM_pos
      _ = ε / 3 := by field_simp
  have h3 : ‖crossedRep U hU_unitary hU_star a (ζ - ξ)‖ < ε / 3 :=
    calc ‖crossedRep U hU_unitary hU_star a (ζ - ξ)‖
        ≤ ‖crossedRep U hU_unitary hU_star a‖ * ‖ζ - ξ‖ :=
          (crossedRep U hU_unitary hU_star a).le_opNorm _
      _ ≤ M * ‖ξ - ζ‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_right
            ((hnorm_rep _).trans (by dsimp only [M]; linarith)) (norm_nonneg _)
      _ < M * (ε / (3 * M)) := mul_lt_mul_of_pos_left hζ_dist hM_pos
      _ = ε / 3 := by field_simp
  have hsplit : crossedRep U hU_unitary hU_star (a_seq j) ξ -
        crossedRep U hU_unitary hU_star a ξ =
      crossedRep U hU_unitary hU_star (a_seq j) (ξ - ζ) +
        (crossedRep U hU_unitary hU_star (a_seq j) ζ - crossedRep U hU_unitary hU_star a ζ) +
        crossedRep U hU_unitary hU_star a (ζ - ξ) := by simp only [map_sub]; abel
  rw [hsplit]
  have htri1 := norm_add_le (crossedRep U hU_unitary hU_star (a_seq j) (ξ - ζ) +
    (crossedRep U hU_unitary hU_star (a_seq j) ζ - crossedRep U hU_unitary hU_star a ζ))
    (crossedRep U hU_unitary hU_star a (ζ - ξ))
  have htri2 := norm_add_le (crossedRep U hU_unitary hU_star (a_seq j) (ξ - ζ))
    (crossedRep U hU_unitary hU_star (a_seq j) ζ - crossedRep U hU_unitary hU_star a ζ)
  linarith

private lemma exists_sot_seq_adjoin {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [SeparableSpace E]
    (S₀ : StarSubalgebra ℂ (E →L[ℂ] E)) (M : VonNeumannAlgebra E)
    (hM_eq : adjoin (S₀ : Set (E →L[ℂ] E)) = M) {y : E →L[ℂ] E} (hy : y ∈ M) :
    ∃ (u : ℕ → E →L[ℂ] E),
      (∀ j, u j ∈ S₀) ∧ (∀ j, ‖u j‖ ≤ ‖y‖ + 1) ∧
      (∀ v : E, Tendsto (fun j ↦ u j v) atTop (𝓝 (y v))) := by
  classical
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  let D' : Set E := insert 0 D
  have hD'_cnt : D'.Countable := hD_cnt.insert 0
  have _ : Countable D' := hD'_cnt.to_subtype
  have _ : Nonempty D' := ⟨⟨0, Set.mem_insert 0 D⟩⟩
  let enum : ℕ → D' := (exists_surjective_nat D').choose
  have henum : Function.Surjective enum := (exists_surjective_nat D').choose_spec
  let M_bd : ℝ := ‖y‖ + 1
  have hM_pos : 0 < M_bd := by positivity
  let y_scaled : E →L[ℂ] E := M_bd⁻¹ • y
  have hy_sc_mem : y_scaled ∈ (S₀ : Set (E →L[ℂ] E)).centralizer.centralizer := by
    have hy' : y_scaled ∈ M := M.smul_mem hy _
    rw [← hM_eq, ← SetLike.mem_coe,
      coe_adjoin_of_star_subset (StarMemClass.star_coe_eq _).subset] at hy'
    exact hy'
  have hy_sc_ball : y_scaled ∈ Metric.closedBall (0 : E →L[ℂ] E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hM_pos.le]
    rw [inv_mul_le_one₀ hM_pos]; linarith
  let qCLM := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E
  have hy_in_cl : qCLM y_scaled ∈
      closure (qCLM '' ((S₀ : Set _) ∩ Metric.closedBall 0 1)) := by
    rw [S₀.closure_image_toPointwiseConvergenceCLM_inter_closedBall]
    exact ⟨y_scaled, ⟨hy_sc_mem, hy_sc_ball⟩, rfl⟩
  have hstep : ∀ j : ℕ, ∃ u : E →L[ℂ] E, u ∈ S₀ ∧ ‖u‖ ≤ M_bd ∧
      ∀ i ≤ j, ‖(u - y) (enum i).val‖ < (1 / 4 : ℝ) ^ j := fun j ↦ by
    let F_fin : Finset E := (Finset.range (j + 1)).image fun i ↦ (enum i).val
    let U_nbhd : Set (E →Lₚₜ[ℂ] E) := ⋂ ξ : F_fin, {T : E →Lₚₜ[ℂ] E |
      ‖T ξ.val - y_scaled ξ.val‖ < M_bd⁻¹ * (1 / 4 : ℝ) ^ j}
    have hU_open : IsOpen U_nbhd := isOpen_iInter_of_finite fun ξ ↦
      isOpen_lt ((continuous_eval_const ξ.val).sub continuous_const).norm continuous_const
    have hy_in_U : qCLM y_scaled ∈ U_nbhd := by
      simp only [U_nbhd, Set.mem_iInter, Set.mem_ofPred_eq]
      intro ξ; change ‖y_scaled ξ.val - y_scaled ξ.val‖ < _; rw [sub_self, norm_zero]; positivity
    obtain ⟨_, hw₀U, w₀, ⟨hw₀S, hw₀ball⟩, rfl⟩ :=
      mem_closure_iff.mp hy_in_cl U_nbhd hU_open hy_in_U
    refine ⟨M_bd • w₀, S₀.smul_mem hw₀S _, ?_, fun i hi ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hw₀ball
      rw [norm_smul, Real.norm_of_nonneg hM_pos.le]
      exact (mul_le_mul_of_nonneg_left hw₀ball hM_pos.le).trans_eq (mul_one M_bd)
    · have hξ : (enum i).val ∈ F_fin :=
        Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
      have hw_lt : ‖w₀ (enum i).val - y_scaled (enum i).val‖ < M_bd⁻¹ * (1 / 4 : ℝ) ^ j := by
        simp only [U_nbhd, Set.mem_iInter, Set.mem_ofPred_eq] at hw₀U
        exact hw₀U ⟨_, hξ⟩
      have hsub : M_bd • w₀ - y = M_bd • (w₀ - y_scaled) := by
        dsimp only [y_scaled]
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
      rw [hsub, smul_apply, norm_smul, Real.norm_of_nonneg hM_pos.le, sub_apply]
      calc M_bd * ‖w₀ (enum i).val - y_scaled (enum i).val‖
          < M_bd * (M_bd⁻¹ * (1 / 4 : ℝ) ^ j) := mul_lt_mul_of_pos_left hw_lt hM_pos
        _ = (1 / 4 : ℝ) ^ j := by rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
  choose u hu_S hu_bd hu_lt using hstep
  refine ⟨u, hu_S, hu_bd, fun v ↦ ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K_bd : ℝ := M_bd + ‖y‖ + 1
  have hK_pos : 0 < K_bd := by positivity
  obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense v (ε / (3 * K_bd)) (by positivity)
  have hvd : ‖v - d‖ < ε / (3 * K_bd) := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hdB
  obtain ⟨i₀, hi₀⟩ := henum ⟨d, Set.mem_insert_of_mem 0 hdD⟩
  have hd_eq : (enum i₀).val = d := congrArg Subtype.val hi₀
  have hev_pow : ∀ᶠ j : ℕ in atTop, (1 / 4 : ℝ) ^ j < ε / 3 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [(eventually_ge_atTop i₀).and hev_pow] with j ⟨hj_ge, hj_pow⟩
  rw [dist_eq_norm]
  have h1 : ‖u j (v - d)‖ < ε / 3 :=
    calc ‖u j (v - d)‖ ≤ ‖u j‖ * ‖v - d‖ := (u j).le_opNorm _
      _ ≤ K_bd * ‖v - d‖ := mul_le_mul_of_nonneg_right
          ((hu_bd j).trans (by dsimp only [K_bd]; linarith [norm_nonneg y])) (norm_nonneg _)
      _ < K_bd * (ε / (3 * K_bd)) := mul_lt_mul_of_pos_left hvd hK_pos
      _ = ε / 3 := by field_simp
  have h2 : ‖(u j - y) d‖ < ε / 3 := by rw [← hd_eq]; exact (hu_lt j i₀ hj_ge).trans hj_pow
  have h3 : ‖y (d - v)‖ < ε / 3 :=
    calc ‖y (d - v)‖ ≤ ‖y‖ * ‖d - v‖ := y.le_opNorm _
      _ ≤ K_bd * ‖v - d‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (by dsimp only [K_bd]; linarith) (norm_nonneg _)
      _ < K_bd * (ε / (3 * K_bd)) := mul_lt_mul_of_pos_left hvd hK_pos
      _ = ε / 3 := by field_simp
  rw [show u j v - y v = u j (v - d) + (u j - y) d + y (d - v) by
    simp only [sub_apply, map_sub]; abel]
  have htri1 := norm_add_le (u j (v - d) + (u j - y) d) (y (d - v))
  have htri2 := norm_add_le (u j (v - d)) ((u j - y) d)
  linarith

private lemma haagerupExp_wot_tendsto_of_sot {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : ℝ → E →L[ℂ] E)
    (hU_unitary : ∀ t : ℝ, U t * star (U t) = 1 ∧ star (U t) * U t = 1)
    (hU_star : ∀ t : ℝ, star (U t) = U (-t)) (hU_zero : U 0 = 1)
    (hU_add : ∀ s t : ℝ, U (s + t) = U s * U t)
    (hU_cont : ∀ v : E, Continuous (fun t : ℝ ↦ U t v)) (k : ℕ)
    (p_seq : ℕ → HaagerupSpace E →L[ℂ] HaagerupSpace E)
    (p : HaagerupSpace E →L[ℂ] HaagerupSpace E)
    (B : ℝ) (hp_bd : ∀ j, ‖p_seq j‖ ≤ B)
    (hp_sot : ∀ ζ : HaagerupSpace E, Tendsto (fun j ↦ p_seq j ζ) atTop (𝓝 (p ζ)))
    (ξ η : HaagerupSpace E) :
    Tendsto (fun j ↦
        ⟪ξ, haagerupExp U hU_unitary hU_star hU_zero hU_add hU_cont k (p_seq j) η⟫_ℂ)
      atTop
      (𝓝 ⟪ξ, haagerupExp U hU_unitary hU_star hU_zero hU_add hU_cont k p η⟫_ℂ) := by
  simp_rw [haagerupExp_inner,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
  refine tendsto_const_nhds.mul ?_
  let f_seq : ℕ → ℝ → ℂ := fun j t ↦
    ⟪ξ, (haagerupV U k t * p_seq j * haagerupV U k (-t)) η⟫_ℂ
  let f : ℝ → ℂ := fun t ↦ ⟪ξ, (haagerupV U k t * p * haagerupV U k (-t)) η⟫_ℂ
  have hfeq (T : HaagerupSpace E →L[ℂ] HaagerupSpace E) (t : ℝ) :
      ⟪ξ, (haagerupV U k t * T * haagerupV U k (-t)) η⟫_ℂ =
        ⟪haagerupV U k (-t) ξ, T (haagerupV U k (-t) η)⟫_ℂ := by
    simp only [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, haagerupV_star hU_star]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B * ‖ξ‖ * ‖η‖) ?_ ?_ ?_ ?_
  · intro j
    have hc : Continuous (f_seq j) := by
      simp_rw [f_seq, hfeq]
      exact ((haagerupV_cont hU_unitary hU_cont k ξ).comp continuous_neg).inner
        ((p_seq j).continuous.comp ((haagerupV_cont hU_unitary hU_cont k η).comp continuous_neg))
    exact hc.aestronglyMeasurable
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · intro j
    refine ae_of_all _ fun t ↦ ?_
    rw [hfeq _ t]
    have hV1 : ‖haagerupV U k (-t) ξ‖ = ‖ξ‖ :=
      norm_eq_of_unitary_apply
        (Unitary.mem_iff.mp (haagerupV_unitary hU_star hU_zero hU_add k (-t))).1 ξ
    have hV2 : ‖haagerupV U k (-t) η‖ = ‖η‖ :=
      norm_eq_of_unitary_apply
        (Unitary.mem_iff.mp (haagerupV_unitary hU_star hU_zero hU_add k (-t))).1 η
    calc ‖⟪haagerupV U k (-t) ξ, p_seq j (haagerupV U k (-t) η)⟫_ℂ‖
        ≤ ‖haagerupV U k (-t) ξ‖ *
            ‖p_seq j (haagerupV U k (-t) η)‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖p_seq j‖ * ‖haagerupV U k (-t) η‖) := by
          rw [hV1]; gcongr; exact (p_seq j).le_opNorm _
      _ ≤ ‖ξ‖ * (B * ‖η‖) := by rw [hV2]; gcongr; exact hp_bd j
      _ = B * ‖ξ‖ * ‖η‖ := by ring
  · refine ae_of_all _ fun t ↦ ?_
    have hlim : Tendsto (fun j ↦ ⟪haagerupV U k (-t) ξ, p_seq j (haagerupV U k (-t) η)⟫_ℂ)
        atTop (𝓝 ⟪haagerupV U k (-t) ξ, p (haagerupV U k (-t) η)⟫_ℂ) :=
      tendsto_const_nhds.inner (hp_sot (haagerupV U k (-t) η))
    simpa only [f_seq, f, hfeq] using hlim

private lemma separableSpace_fiberSubspace (sk : CountableSkeleton K N) (x : CantorSpace) :
    SeparableSpace (fiberSubspace sk x) := by
  have _ : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num)
  exact inferInstance

private lemma fiber_haagerupExp_mem_crossedGen {sk : CountableSkeleton K N} {x : CantorSpace}
    (hgood : GoodFiber sk x)
    (U_x : ℝ → fiberSubspace sk x →L[ℂ] fiberSubspace sk x)
    (hU_unitary : ∀ t : ℝ, U_x t * star (U_x t) = 1 ∧ star (U_x t) * U_x t = 1)
    (hU_star : ∀ t : ℝ, star (U_x t) = U_x (-t)) (hU_zero : U_x 0 = 1)
    (hU_add : ∀ s t : ℝ, U_x (s + t) = U_x s * U_x t)
    (hU_cont : ∀ v : fiberSubspace sk x, Continuous (fun t : ℝ ↦ U_x t v))
    (k : ℕ) (M_lim : VonNeumannAlgebra (HaagerupSpace (fiberSubspace sk x)))
    (hgen : ∀ (w : List ℕ) (h : DyadicG),
      haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k
        (crossedRep U_x hU_unitary hU_star ((w.map (fiberOp sk x hgood)).prod) * lpShift h) ∈
        M_lim) :
    ∀ a ∈ fiberAlg (sk := sk) x, ∀ h : DyadicG,
      haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k
        (crossedRep U_x hU_unitary hU_star a * lpShift h) ∈ M_lim := by
  let S_alg : StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) :=
    StarAlgebra.adjoin ℂ (Set.range (fiberOp sk x hgood))
  let W_span : Submodule ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) :=
    Submodule.span ℂ {q | ∃ w : List ℕ, q = (w.map (fiberOp sk x hgood)).prod}
  let W_star : StarSubalgebra ℂ (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) :=
    { carrier := (W_span : Set (fiberSubspace sk x →L[ℂ] fiberSubspace sk x))
      zero_mem' := W_span.zero_mem
      add_mem' := fun hx hy ↦ W_span.add_mem hx hy
      one_mem' := Submodule.subset_span ⟨[], by simp⟩
      mul_mem' := fun {a b} ha hb ↦ by
        refine Submodule.span_induction ?_ (by simp)
          (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [add_mul]; exact W_span.add_mem hx₁ hx₂)
          (fun c x₁ _ hx₁ ↦ by rw [smul_mul_assoc]; exact W_span.smul_mem c hx₁) ha
        rintro _ ⟨w₁, rfl⟩
        refine Submodule.span_induction ?_ (by simp)
          (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by rw [mul_add]; exact W_span.add_mem hy₁ hy₂)
          (fun c y₁ _ hy₁ ↦ by rw [mul_smul_comm]; exact W_span.smul_mem c hy₁) hb
        rintro _ ⟨w₂, rfl⟩
        exact Submodule.subset_span
          ⟨w₁ ++ w₂, by simp only [List.map_append, List.prod_append]⟩
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact W_span.smul_mem c (Submodule.subset_span ⟨[], by simp⟩)
      star_mem' := fun {a} ha ↦ by
        refine Submodule.span_induction ?_ (by simp)
          (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [star_add]; exact W_span.add_mem hx₁ hx₂)
          (fun c x₁ _ hx₁ ↦ by rw [star_smul]; exact W_span.smul_mem _ hx₁) ha
        rintro _ ⟨w, rfl⟩
        refine Submodule.subset_span ⟨w.reverse.map sk.starIdx, ?_⟩
        induction w with
        | nil => simp
        | cons a t ih =>
            simp only [List.map_cons, List.prod_cons, star_mul, List.reverse_cons,
              List.map_append, List.map_nil, List.prod_append, List.prod_nil, mul_one,
              ← fiberOp_adjoint hgood a, ih] }
  have hS_le_W : S_alg ≤ W_star :=
    StarAlgebra.adjoin_le (S := W_star) fun q ⟨a, ha⟩ ↦
      Submodule.subset_span ⟨[a], by simpa using ha.symm⟩
  have hstep1 : ∀ q ∈ S_alg, ∀ h : DyadicG,
      haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k
        (crossedRep U_x hU_unitary hU_star q * lpShift h) ∈ M_lim := fun q hq h ↦ by
    refine Submodule.span_induction ?_ ?_ (fun x₁ x₂ _ _ hx₁ hx₂ ↦ ?_)
      (fun c x₁ _ hx₁ ↦ ?_) (hS_le_W hq)
    · rintro _ ⟨w, rfl⟩; exact hgen w h
    · have h0 : haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k 0 = 0 := by
        ext1 η; apply ext_inner_left ℂ; intro ξ; rw [haagerupExp_inner]; simp
      simp [map_zero, zero_mul, h0]
    · rw [map_add, add_mul, haagerupExp_add]; exact M_lim.add_mem hx₁ hx₂
    · rw [map_smul, smul_mul_assoc, haagerupExp_smul]; exact M_lim.smul_mem hx₁ c
  have hfib_eq : fiberAlg (sk := sk) x = adjoin (S_alg : Set _) := by
    rw [fiberAlg_def, dite_eq_left hgood, ← adjoin_starAlgebraAdjoin]
  have _ : SeparableSpace (fiberSubspace sk x) := separableSpace_fiberSubspace sk x
  intro a ha h
  obtain ⟨a_seq, ha_S, ha_bd, ha_sot⟩ :=
    exists_sot_seq_adjoin S_alg (fiberAlg (sk := sk) x) hfib_eq.symm ha
  let p_seq : ℕ →
      HaagerupSpace (fiberSubspace sk x) →L[ℂ] HaagerupSpace (fiberSubspace sk x) :=
    fun j ↦ crossedRep U_x hU_unitary hU_star (a_seq j) * lpShift h
  let p : HaagerupSpace (fiberSubspace sk x) →L[ℂ] HaagerupSpace (fiberSubspace sk x) :=
    crossedRep U_x hU_unitary hU_star a * lpShift h
  have hp_bd : ∀ j, ‖p_seq j‖ ≤ ‖a‖ + 1 := fun j ↦ by
    have h1 := NonUnitalStarAlgHom.norm_apply_le (crossedRep U_x hU_unitary hU_star) (a_seq j)
    have h2 : ‖lpShift (K := fiberSubspace sk x) h‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
        rw [one_mul]; exact (norm_eq_of_unitary_apply (Unitary.mem_iff.mp
          (lpShift_mem_unitary (K := fiberSubspace sk x) h)).1 ξ).le
    calc ‖p_seq j‖
        ≤ ‖crossedRep U_x hU_unitary hU_star (a_seq j)‖ *
            ‖lpShift (K := fiberSubspace sk x) h‖ := norm_mul_le _ _
      _ ≤ (‖a‖ + 1) * 1 :=
          mul_le_mul (h1.trans (ha_bd j)) h2 (norm_nonneg _) (by positivity)
      _ = ‖a‖ + 1 := mul_one _
  have hp_sot : ∀ ζ : HaagerupSpace (fiberSubspace sk x),
      Tendsto (fun j ↦ p_seq j ζ) atTop (𝓝 (p ζ)) := fun ζ ↦
    sot_tendsto_crossedRep U_x hU_unitary hU_star a_seq a (‖a‖ + 1) ha_bd ha_sot
      (lpShift h ζ)
  refine mem_of_wot_tendsto M_lim
    (fun j ↦ haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k (p_seq j))
    (haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k p)
    (fun j ↦ hstep1 (a_seq j) (ha_S j) h) ?_
  exact fun ξ η ↦ haagerupExp_wot_tendsto_of_sot U_x hU_unitary hU_star hU_zero hU_add
    hU_cont k p_seq p (‖a‖ + 1) hp_bd hp_sot ξ η

private lemma fiber_haagerupExp_mem_of_generators {sk : CountableSkeleton K N} {x : CantorSpace}
    (hgood : GoodFiber sk x)
    (U_x : ℝ → fiberSubspace sk x →L[ℂ] fiberSubspace sk x)
    (hU_unitary : ∀ t : ℝ, U_x t * star (U_x t) = 1 ∧ star (U_x t) * U_x t = 1)
    (hU_star : ∀ t : ℝ, star (U_x t) = U_x (-t)) (hU_zero : U_x 0 = 1)
    (hU_add : ∀ s t : ℝ, U_x (s + t) = U_x s * U_x t)
    (hU_cont : ∀ v : fiberSubspace sk x, Continuous (fun t : ℝ ↦ U_x t v))
    (hU_M : ∀ (t : ℝ) (b : fiberSubspace sk x →L[ℂ] fiberSubspace sk x),
      b ∈ fiberAlg (sk := sk) x → U_x t * b * U_x (-t) ∈ fiberAlg (sk := sk) x)
    (k : ℕ) (M_lim : VonNeumannAlgebra (HaagerupSpace (fiberSubspace sk x)))
    (hgen : ∀ (w : List ℕ) (h : DyadicG),
      haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k
        (crossedRep U_x hU_unitary hU_star ((w.map (fiberOp sk x hgood)).prod) * lpShift h) ∈
        M_lim) :
    haagerupSubalg (fiberAlg (sk := sk) x) U_x hU_unitary hU_star k ≤ M_lim := by
  have hstep2 := fiber_haagerupExp_mem_crossedGen hgood U_x hU_unitary hU_star hU_zero hU_add
    hU_cont k M_lim hgen
  let S_cr : StarSubalgebra ℂ
      (HaagerupSpace (fiberSubspace sk x) →L[ℂ] HaagerupSpace (fiberSubspace sk x)) :=
    StarAlgebra.adjoin ℂ (crossedGenSet (fiberAlg (sk := sk) x) U_x hU_unitary hU_star)
  have hstep3 : ∀ s ∈ S_cr,
      haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k s ∈ M_lim := fun s hs ↦ by
    have hs_span := mem_starAlgebraAdjoin_crossedGenSet (fiberAlg (sk := sk) x) U_x
      hU_unitary hU_star hU_add hU_M hs
    exact Submodule.span_induction
      (fun _ ⟨a, ha, h, heq⟩ ↦ heq ▸ hstep2 a ha h)
      (by
        have h0 : haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k 0 = 0 := by
          ext1 η; apply ext_inner_left ℂ; intro ξ; rw [haagerupExp_inner]; simp
        rw [h0]; exact M_lim.zero_mem)
      (fun _ _ _ _ hx₁ hx₂ ↦ by rw [haagerupExp_add]; exact M_lim.add_mem hx₁ hx₂)
      (fun c _ _ hx₁ ↦ by rw [haagerupExp_smul]; exact M_lim.smul_mem hx₁ c)
      hs_span
  intro y hy
  have hy_cr : y ∈ crossedVNA (fiberAlg (sk := sk) x) U_x hU_unitary hU_star :=
    haagerupSubalg_le_crossedVNA k hy
  have _ : SeparableSpace (fiberSubspace sk x) := separableSpace_fiberSubspace sk x
  have _ : SeparableSpace (HaagerupSpace (fiberSubspace sk x)) := lp.separableSpace (by norm_num)
  have hcr_eq : adjoin (S_cr : Set _) =
      crossedVNA (fiberAlg (sk := sk) x) U_x hU_unitary hU_star := by
    dsimp only [S_cr]; rw [adjoin_starAlgebraAdjoin, crossedVNA_def]
  obtain ⟨s_seq, hs_S, hs_bd, hs_sot⟩ :=
    exists_sot_seq_adjoin S_cr (crossedVNA (fiberAlg (sk := sk) x) U_x hU_unitary hU_star)
      hcr_eq hy_cr
  have hy_eq : haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k y = y :=
    haagerupExp_id_of_mem k hy
  rw [← hy_eq]
  exact mem_of_wot_tendsto M_lim
    (fun j ↦ haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k (s_seq j))
    (haagerupExp U_x hU_unitary hU_star hU_zero hU_add hU_cont k y)
    (fun j ↦ hstep3 (s_seq j) (hs_S j))
    (fun ξ η ↦ haagerupExp_wot_tendsto_of_sot U_x hU_unitary hU_star hU_zero hU_add hU_cont k
      s_seq y (‖y‖ + 1) hs_bd hs_sot ξ η)

private noncomputable def starSubalgebraOfSpan {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {ι : Type*} (b : ι → E →L[ℂ] E)
    (h1 : (1 : E →L[ℂ] E) ∈ Submodule.span ℂ (Set.range b))
    (hmul : ∀ i j, b i * b j ∈ Submodule.span ℂ (Set.range b))
    (hstar : ∀ i, star (b i) ∈ Submodule.span ℂ (Set.range b)) :
    StarSubalgebra ℂ (E →L[ℂ] E) where
  carrier := (Submodule.span ℂ (Set.range b) : Set (E →L[ℂ] E))
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := h1
  mul_mem' {x y} hx hy := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      rw [add_mul]; exact Submodule.add_mem _ h₁ h₂) (fun c _ _ h₁ ↦ by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁) hx
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      rw [mul_add]; exact Submodule.add_mem _ h₁ h₂) (fun c _ _ h₁ ↦ by
      rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁) hy
    rintro _ ⟨j, rfl⟩; exact hmul i j
  algebraMap_mem' c := by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c h1
  star_mem' {x} hx := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by
      rw [star_add]; exact Submodule.add_mem _ h₁ h₂) (fun c _ _ h₁ ↦ by
      rw [star_smul]; exact Submodule.smul_mem _ _ h₁) hx
    rintro _ ⟨i, rfl⟩; exact hstar i

end FiberTowerHelpers

section FiberAFD

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [SeparableSpace K] {N : VonNeumannAlgebra K}

private lemma disint_eq_basis_sum (sk : CountableSkeleton K N)
    {M : ℕ} (v : Fin M → HaagerupSpace K →L[ℂ] HaagerupSpace K) (c : Fin M → ℂ)
    (T : HaagerupSpace K →L[ℂ] HaagerupSpace K) (hT : T = ∑ i, c i • v i)
    (hv : ∀ i n, v i * lp.ampliation DyadicG 2 (sk.z n) = lp.ampliation DyadicG 2 (sk.z n) * v i) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk T x = ∑ i, c i • haagerupDisint sk (v i) x := by
  have hsm_comm : ∀ i ∈ Finset.univ, ∀ n,
      (c i • v i) * lp.ampliation DyadicG 2 (sk.z n) =
        lp.ampliation DyadicG 2 (sk.z n) * (c i • v i) :=
    fun i _ n ↦ by rw [smul_mul_assoc, mul_smul_comm, hv i n]
  have hsum := haagerupDisint_finset_sum sk Finset.univ (fun i ↦ c i • v i) hsm_comm
  have hsm := ae_all_iff.mpr fun i ↦ haagerupDisint_smul sk (c i) (v i) (hv i)
  filter_upwards [hsum, hsm] with x hxsum hxsm
  exact (congrArg (fun S ↦ haagerupDisint sk S x) hT).trans
    (hxsum.trans (Finset.sum_congr rfl fun i _ ↦ hxsm i))

private lemma haagerup_subalg_basis_ae (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep_comm : N.commutant.IsCyclicVector Ω) (k : ℕ)
    (F : ℕ → StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K))
    (hF_mono : Monotone F)
    (b : ∀ m, Module.Basis (Fin (Module.finrank ℂ (F m))) ℂ (F m))
    (hU_unitary : ∀ t : ℝ, tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t *
        star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) = 1 ∧
      star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) *
        tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t = 1)
    (hU_star : ∀ t : ℝ, star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) =
      tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm (-t))
    (he_mem : ∀ m i, (b m i).val ∈
      haagerupSubalg N (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm) hU_unitary hU_star k) :
    (∀ m : ℕ, ∀ᵐ x ∂skMeasure sk,
      (1 : HaagerupSpace (fiberSubspace sk x) →L[ℂ]
          HaagerupSpace (fiberSubspace sk x)) =
        ∑ i, ((b m).repr 1 i) • haagerupDisint sk (b m i).val x) ∧
    (∀ (p : Σ m : ℕ, Fin (Module.finrank ℂ (F m)) × Fin (Module.finrank ℂ (F m))),
      ∀ᵐ x ∂skMeasure sk,
        haagerupDisint sk (b p.1 p.2.1).val x * haagerupDisint sk (b p.1 p.2.2).val x =
          ∑ l, ((b p.1).repr (b p.1 p.2.1 * b p.1 p.2.2) l) •
            haagerupDisint sk (b p.1 l).val x) ∧
    (∀ (p : Σ m : ℕ, Fin (Module.finrank ℂ (F m))), ∀ᵐ x ∂skMeasure sk,
      star (haagerupDisint sk (b p.1 p.2).val x) =
        ∑ l, ((b p.1).repr (star (b p.1 p.2)) l) • haagerupDisint sk (b p.1 l).val x) ∧
    (∀ (p : Σ m : ℕ, Fin (Module.finrank ℂ (F m))), ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (b p.1 p.2).val x =
        ∑ l, ((b (p.1 + 1)).repr ⟨(b p.1 p.2).val,
            hF_mono (Nat.le_succ p.1) (b p.1 p.2).property⟩ l) •
          haagerupDisint sk (b (p.1 + 1) l).val x) ∧
    (∀ (p : Σ m : ℕ, Fin (Module.finrank ℂ (F m))), ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk (tomitaH N Ω hΩ_cyc hΩ_sep_comm) x),
        haagerupDisint sk (b p.1 p.2).val x ∈
          haagerupSubalg (fiberAlg (sk := sk) x)
            (fiberDelta (disintOp sk (tomitaH N Ω hΩ_cyc hΩ_sep_comm) x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t)
            (fun t ↦ fiberDelta_star hx_sa t) k) := by
  let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm
  let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep_comm
  have hU_zero : U_mod 0 = 1 := tomitaDeltaPow_zero N Ω hΩ_cyc hΩ_sep_comm
  have hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t :=
    tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep_comm
  have hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v) :=
    tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep_comm
  have he_comm : ∀ m i n, (b m i).val * lp.ampliation DyadicG 2 (sk.z n) =
      lp.ampliation DyadicG 2 (sk.z n) * (b m i).val := fun m i n ↦
    crossedVNA_comm_ampliation sk Ω hΩ_cyc hΩ_sep_comm
      (haagerupSubalg_le_crossedVNA k (he_mem m i)) n
  have coe_sum_F : ∀ (m : ℕ) (f : Fin (Module.finrank ℂ (F m)) → F m),
      ((∑ i, f i : F m) : HaagerupSpace K →L[ℂ] HaagerupSpace K) =
        ∑ i, (f i : HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
    fun m f ↦ map_sum (F m).subtype f Finset.univ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m
    have h1_eq : (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) =
        ∑ i, ((b m).repr 1 i) • (b m i).val := by
      have hs := congrArg Subtype.val ((b m).sum_repr (1 : F m))
      rw [OneMemClass.coe_one, coe_sum_F] at hs
      simpa only [SetLike.val_smul] using hs.symm
    filter_upwards [haagerupDisint_one sk,
      disint_eq_basis_sum sk (fun i ↦ (b m i).val) ((b m).repr 1) 1 h1_eq (he_comm m)]
      with x hx1 hdis
    exact hx1.symm.trans hdis
  · rintro ⟨m, i, j⟩
    have hmul_eq : (b m i).val * (b m j).val =
        ∑ l, ((b m).repr (b m i * b m j) l) • (b m l).val := by
      have hs := congrArg Subtype.val ((b m).sum_repr (b m i * b m j))
      rw [MulMemClass.coe_mul, coe_sum_F] at hs
      simpa only [SetLike.val_smul] using hs.symm
    filter_upwards [haagerupDisint_mul sk (b m i).val (b m j).val
        (he_comm m i) (he_comm m j),
      disint_eq_basis_sum sk (fun l ↦ (b m l).val) ((b m).repr (b m i * b m j))
        ((b m i).val * (b m j).val) hmul_eq (he_comm m)] with x hxmul hdis
    exact hxmul.symm.trans hdis
  · rintro ⟨m, i⟩
    have hstar_eq : star (b m i).val =
        ∑ l, ((b m).repr (star (b m i)) l) • (b m l).val := by
      have hs := congrArg Subtype.val ((b m).sum_repr (star (b m i)))
      rw [StarMemClass.coe_star, coe_sum_F] at hs
      simpa only [SetLike.val_smul] using hs.symm
    filter_upwards [haagerupDisint_star sk (b m i).val (he_comm m i),
      disint_eq_basis_sum sk (fun l ↦ (b m l).val) ((b m).repr (star (b m i)))
        (star (b m i).val) hstar_eq (he_comm m)] with x hxstar hdis
    exact hxstar.symm.trans hdis
  · rintro ⟨m, i⟩
    let inc : F (m + 1) := ⟨(b m i).val, hF_mono (Nat.le_succ m) (b m i).property⟩
    have hinc_eq : (b m i).val = ∑ l, ((b (m + 1)).repr inc l) • (b (m + 1) l).val := by
      have hs := congrArg Subtype.val ((b (m + 1)).sum_repr inc)
      rw [coe_sum_F] at hs
      simpa only [SetLike.val_smul, inc] using hs.symm
    exact disint_eq_basis_sum sk (fun l ↦ (b (m + 1) l).val) ((b (m + 1)).repr inc)
      (b m i).val hinc_eq (he_comm (m + 1))
  · rintro ⟨m, i⟩
    have hcr_mem := haagerupDisint_mem_crossedVNA sk Ω hΩ_cyc hΩ_sep_comm (b m i).val
      (haagerupSubalg_le_crossedVNA k (he_mem m i)) (he_comm m i)
    have hexp_dis := haagerupDisint_haagerupExp sk Ω hΩ_cyc hΩ_sep_comm k (b m i).val
      (he_comm m i)
    have hexp_id : haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont k (b m i).val =
        (b m i).val := haagerupExp_id_of_mem k (he_mem m i)
    filter_upwards [ae_fiberDelta_conj_mem_fiberAlg sk Ω hΩ_cyc hΩ_sep_comm,
      hcr_mem, hexp_dis] with x ⟨hx_sa, hUx_alg⟩ ⟨_, hx_cr⟩ ⟨_, hx_exp⟩
    refine ⟨hx_sa, ?_⟩
    rw [hexp_id] at hx_exp
    have hmem_exp := haagerupExp_mem_haagerupSubalg
      (N := fiberAlg (sk := sk) x) (U_mod := fiberDelta (disintOp sk H_mod x) hx_sa)
      (hU_unitary := fun t ↦ fiberDelta_unitary hx_sa t)
      (hU_star := fun t ↦ fiberDelta_star hx_sa t)
      (hU_zero := fiberDelta_zero hx_sa) (hU_add := fun s t ↦ fiberDelta_add hx_sa s t)
      (hU_cont := fun v ↦ fiberDelta_continuous_apply hx_sa v)
      hUx_alg k hx_cr
    rwa [← hx_exp] at hmem_exp

private lemma haagerupDisint_crossedRep_lpShift_ae (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep_comm : N.commutant.IsCyclicVector Ω)
    (hU_unitary : ∀ t : ℝ, tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t *
        star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) = 1 ∧
      star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) *
        tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t = 1)
    (hU_star : ∀ t : ℝ, star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) =
      tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm (-t))
    (w : List ℕ) (h : DyadicG) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep_comm
    ∀ᵐ x ∂skMeasure sk,
      ∃ (hgood : GoodFiber sk x) (hx_sa : IsSelfAdjoint (disintOp sk H_mod x)),
        haagerupDisint sk
            (crossedRep (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm) hU_unitary hU_star
              ((w.map sk.a₀).prod) * lpShift h) x =
          crossedRep (fiberDelta (disintOp sk H_mod x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t) (fun t ↦ fiberDelta_star hx_sa t)
            ((w.map (fiberOp sk x hgood)).prod) * lpShift h := by
  intro H_mod
  let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm
  have hU_comm : ∀ t n, U_mod t * sk.z n = sk.z n * U_mod t := fun t n ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm (sk.hz_mem n)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent n a ha).symm)
      (sk.hz_proj n).isSelfAdjoint t).symm
  have hw_mem : (w.map sk.a₀).prod ∈ N := list_prod_mem fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz; exact sk.ha₀_mem a
  have hw_comm : ∀ i, (w.map sk.a₀).prod * sk.z i = sk.z i * (w.map sk.a₀).prod :=
    fun i ↦ (sk.hz_cent i _ hw_mem).symm
  have hrep_comm : ∀ i,
      crossedRep U_mod hU_unitary hU_star ((w.map sk.a₀).prod) *
          lp.ampliation DyadicG 2 (sk.z i) =
        lp.ampliation DyadicG 2 (sk.z i) *
          crossedRep U_mod hU_unitary hU_star ((w.map sk.a₀).prod) :=
    fun i ↦ crossedVNA_comm_ampliation sk Ω hΩ_cyc hΩ_sep_comm
      (crossedRep_mem_crossedVNA N U_mod hU_unitary hU_star hw_mem) i
  have hsh_comm : ∀ i, lpShift (K := K) h * lp.ampliation DyadicG 2 (sk.z i) =
      lp.ampliation DyadicG 2 (sk.z i) * lpShift (K := K) h :=
    fun i ↦ (lpShift_commute_ampliation h (sk.z i)).eq
  have hae_delta : ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x), ∀ g : DyadicG,
        fiberDelta (disintOp sk H_mod x) hx_sa (dyadicToReal g) =
          disintOp sk (U_mod (dyadicToReal g)) x := by
    filter_upwards [ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep_comm] with x ⟨hx_sa, hq⟩
    exact ⟨hx_sa, fun g ↦ hq (dyadicToRat g)⟩
  let Ux : ∀ x : CantorSpace,
      ℝ → (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) := fun x ↦
    @dite _ (IsSelfAdjoint (disintOp sk H_mod x)) (Classical.propDecidable _)
      (fun hx ↦ fiberDelta (disintOp sk H_mod x) hx) (fun _ _ ↦ 1)
  have hx_u : ∀ x t, Ux x t * star (Ux x t) = 1 ∧ star (Ux x t) * Ux x t = 1 :=
    fun x t ↦ by
      by_cases hx : IsSelfAdjoint (disintOp sk H_mod x)
      · simp only [Ux, hx, ↓reduceDIte]; exact fiberDelta_unitary hx t
      · simp [Ux, hx]
  have hx_s : ∀ x t, star (Ux x t) = Ux x (-t) := fun x t ↦ by
    by_cases hx : IsSelfAdjoint (disintOp sk H_mod x)
    · simp only [Ux, hx, ↓reduceDIte]; exact fiberDelta_star hx t
    · simp [Ux, hx]
  have hae_cr := haagerupDisint_crossedRep sk U_mod hU_unitary hU_star hU_comm Ux hx_u hx_s
    (fun g ↦ by
      filter_upwards [hae_delta] with x ⟨hx_sa, hdg⟩
      simp only [Ux, hx_sa, ↓reduceDIte]; exact (hdg g).symm)
    ((w.map sk.a₀).prod) hw_comm
  filter_upwards [hae_delta, hae_cr, haagerupDisint_mul sk _ _ hrep_comm hsh_comm,
    haagerupDisint_lpShift sk h, disintOp_list_prod sk w]
    with x ⟨hx_sa, _⟩ hxcr hxmul hxsh ⟨hgood, hxprod⟩
  refine ⟨hgood, hx_sa, ?_⟩
  rw [hxmul, hxsh, hxcr, hxprod]
  have hcr_eq :
      crossedRep (Ux x) (hx_u x) (hx_s x) ((w.map (fiberOp sk x hgood)).prod) =
        crossedRep (fiberDelta (disintOp sk H_mod x) hx_sa)
          (fun t ↦ fiberDelta_unitary hx_sa t) (fun t ↦ fiberDelta_star hx_sa t)
          ((w.map (fiberOp sk x hgood)).prod) := by
    ext1 ξ; apply lp.ext; funext g
    simp only [crossedRep_apply, Ux, hx_sa, ↓reduceDIte]
  rw [hcr_eq]

private lemma mem_adjoin_iUnion_of_sot {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (F : ℕ → StarSubalgebra ℂ (H →L[ℂ] H))
    (u : ℕ → H →L[ℂ] H) (E : H →L[ℂ] H)
    (hu : ∀ j, u j ∈ adjoin (⋃ m, (F m : Set _)))
    (hsot : ∀ η, Tendsto (fun j ↦ u j η) atTop (𝓝 (E η))) :
    E ∈ adjoin (⋃ m, (F m : Set _)) :=
  mem_of_wot_tendsto _ u E hu fun _ η ↦ tendsto_const_nhds.inner (hsot η)

private lemma ae_haagerupDisint_mem_adjoin_of_mem (sk : CountableSkeleton K N)
    (F : ℕ → StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K))
    (hF_mono : Monotone F) (N_k : VonNeumannAlgebra (HaagerupSpace K))
    (hF_sup : adjoin (⋃ m, (F m : Set _)) = N_k)
    (b : ∀ m, Module.Basis (Fin (Module.finrank ℂ (F m))) ℂ (F m))
    (hF_comm : ∀ m, ∀ y ∈ F m, ∀ i,
      y * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * y)
    (E : HaagerupSpace K →L[ℂ] HaagerupSpace K) (hE_mem : E ∈ N_k)
    (hE_comm : ∀ i,
      E * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * E) :
    ∀ᵐ x ∂skMeasure sk,
      ∀ (F_x : ℕ → StarSubalgebra ℂ
          (HaagerupSpace (fiberSubspace sk x) →L[ℂ]
            HaagerupSpace (fiberSubspace sk x))),
        (∀ m i, haagerupDisint sk (b m i).val x ∈ F_x m) →
        haagerupDisint sk E x ∈ adjoin (⋃ m, (F_x m : Set _)) := by
  obtain ⟨u_seq, B, C, hB, hC, hu_F, hu_bd, hfast⟩ :=
    exists_sot_seq_monotone sk F hF_mono N_k hF_sup hE_mem
  have hu_comm : ∀ j i, u_seq j * lp.ampliation DyadicG 2 (sk.z i) =
      lp.ampliation DyadicG 2 (sk.z i) * u_seq j :=
    fun j i ↦ let ⟨m, hm⟩ := hu_F j; hF_comm m _ hm i
  have hu_dis_eq : ∀ j : ℕ, ∀ᵐ x ∂skMeasure sk,
      ∃ (m : ℕ) (c : Fin (Module.finrank ℂ (F m)) → ℂ),
        haagerupDisint sk (u_seq j) x = ∑ l, c l • haagerupDisint sk (b m l).val x := fun j ↦ by
    obtain ⟨m, hm⟩ := hu_F j
    let c := (b m).repr ⟨u_seq j, hm⟩
    have hu_eq : u_seq j = ∑ l, c l • (b m l).val := by
      have coe_sum :
          ((∑ i, (c i • (b m i) : F m) : F m) :
            HaagerupSpace K →L[ℂ] HaagerupSpace K) =
          ∑ i, ((c i • (b m i) : F m) : HaagerupSpace K →L[ℂ] HaagerupSpace K) :=
        map_sum (F m).subtype _ Finset.univ
      have hs := congrArg Subtype.val ((b m).sum_repr ⟨u_seq j, hm⟩)
      rw [coe_sum] at hs; simpa only [SetLike.val_smul] using hs.symm
    filter_upwards [disint_eq_basis_sum sk (fun l ↦ (b m l).val) c
      (u_seq j) hu_eq (fun l ↦ hF_comm m _ (b m l).property)] with x hx
    exact ⟨m, c, hx⟩
  have hsot := ae_haagerupDisint_sot_tendsto sk u_seq E hu_comm hE_comm B hB hu_bd C hC hfast
  filter_upwards [ae_all_iff.mpr hu_dis_eq, hsot] with x hxu hxsot F_x hF_x
  let S_x := adjoin (⋃ m, (F_x m : Set (HaagerupSpace (fiberSubspace sk x) →L[ℂ]
    HaagerupSpace (fiberSubspace sk x))))
  refine mem_adjoin_iUnion_of_sot F_x (fun j ↦ haagerupDisint sk (u_seq j) x)
    (haagerupDisint sk E x) (fun j ↦ ?_) hxsot
  obtain ⟨m, c, hux⟩ := hxu j; rw [hux]
  exact Finset.sum_induction _ (· ∈ S_x) (fun _ _ ↦ S_x.add_mem) S_x.zero_mem fun l _ ↦
    S_x.smul_mem (subset_adjoin _ (Set.mem_iUnion.mpr ⟨m, SetLike.mem_coe.mpr (hF_x m l)⟩)) _

private lemma haagerup_subalg_gen_ae (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep_comm : N.commutant.IsCyclicVector Ω) (k : ℕ)
    (F : ℕ → StarSubalgebra ℂ (HaagerupSpace K →L[ℂ] HaagerupSpace K))
    (hF_mono : Monotone F)
    (hU_unitary : ∀ t : ℝ, tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t *
        star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) = 1 ∧
      star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) *
        tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t = 1)
    (hU_star : ∀ t : ℝ, star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm t) =
      tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm (-t))
    (hF_sup : adjoin (⋃ m, (F m : Set _)) =
      haagerupSubalg N (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm) hU_unitary hU_star k)
    (b : ∀ m, Module.Basis (Fin (Module.finrank ℂ (F m))) ℂ (F m))
    (w : List ℕ) (h : DyadicG) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep_comm
    ∀ᵐ x ∂skMeasure sk,
      ∃ (hgood : GoodFiber sk x) (hx_sa : IsSelfAdjoint (disintOp sk H_mod x)),
        ∀ (F_x : ℕ → StarSubalgebra ℂ
            (HaagerupSpace (fiberSubspace sk x) →L[ℂ]
              HaagerupSpace (fiberSubspace sk x))),
          (∀ m i, haagerupDisint sk (b m i).val x ∈ F_x m) →
          haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t) (fun t ↦ fiberDelta_star hx_sa t)
            (fiberDelta_zero hx_sa) (fun s t ↦ fiberDelta_add hx_sa s t)
            (fun v ↦ fiberDelta_continuous_apply hx_sa v) k
            (crossedRep (fiberDelta (disintOp sk H_mod x) hx_sa)
              (fun t ↦ fiberDelta_unitary hx_sa t) (fun t ↦ fiberDelta_star hx_sa t)
              ((w.map (fiberOp sk x hgood)).prod) * lpShift h) ∈
            adjoin (⋃ m, (F_x m : Set _)) := by
  intro H_mod
  let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm
  let N_k := haagerupSubalg N U_mod hU_unitary hU_star k
  have hF_comm : ∀ m, ∀ y ∈ F m, ∀ i,
      y * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * y :=
    fun m y hy i ↦ crossedVNA_comm_ampliation sk Ω hΩ_cyc hΩ_sep_comm
      (haagerupSubalg_le_crossedVNA k
        (hF_sup ▸ subset_adjoin _ (Set.mem_iUnion.mpr ⟨m, hy⟩))) i
  have hw_mem : (w.map sk.a₀).prod ∈ N := list_prod_mem fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz; exact sk.ha₀_mem a
  let X := crossedRep U_mod hU_unitary hU_star ((w.map sk.a₀).prod) * lpShift h
  have hX_mem : X ∈ crossedVNA N U_mod hU_unitary hU_star :=
    (crossedVNA N U_mod hU_unitary hU_star).mul_mem
      (crossedRep_mem_crossedVNA N U_mod hU_unitary hU_star hw_mem)
      (lpShift_mem_crossedVNA N U_mod hU_unitary hU_star h)
  have hX_comm : ∀ i, X * lp.ampliation DyadicG 2 (sk.z i) =
      lp.ampliation DyadicG 2 (sk.z i) * X :=
    fun i ↦ crossedVNA_comm_ampliation sk Ω hΩ_cyc hΩ_sep_comm hX_mem i
  let E := haagerupExp U_mod hU_unitary hU_star (tomitaDeltaPow_zero N Ω hΩ_cyc hΩ_sep_comm)
    (tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep_comm)
    (tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep_comm) k X
  have hE_mem : E ∈ N_k := haagerupExp_mem_haagerupSubalg
    (fun t _ ha ↦ tomita_modular_group_mem N Ω hΩ_cyc hΩ_sep_comm t ha) k hX_mem
  have hE_comm : ∀ i, E * lp.ampliation DyadicG 2 (sk.z i) =
      lp.ampliation DyadicG 2 (sk.z i) * E := fun i ↦
    crossedVNA_comm_ampliation sk Ω hΩ_cyc hΩ_sep_comm (haagerupSubalg_le_crossedVNA k hE_mem) i
  have hE_adjoin := ae_haagerupDisint_mem_adjoin_of_mem sk F hF_mono N_k hF_sup b hF_comm
    E hE_mem hE_comm
  have hX_dis := haagerupDisint_crossedRep_lpShift_ae sk Ω hΩ_cyc hΩ_sep_comm
    hU_unitary hU_star w h
  have hE_dis := haagerupDisint_haagerupExp sk Ω hΩ_cyc hΩ_sep_comm k X hX_comm
  filter_upwards [hE_adjoin, hX_dis, hE_dis]
    with x hx_adj ⟨hgood, hx_sa, hxX⟩ ⟨hx_sa', hxE⟩
  refine ⟨hgood, hx_sa, fun F_x hF_x ↦ ?_⟩
  have hx_sa_eq : hx_sa' = hx_sa := Subsingleton.elim _ _
  subst hx_sa_eq
  rw [← hxX, ← hxE]
  exact hx_adj F_x hF_x

private lemma ae_isAFD_haagerupSubalg_fiber_k (sk : CountableSkeleton K N) (hN : N.IsInjective)
    (Ω : K) (hΩ_norm : ‖Ω‖ = 1) (hΩ_cyc : N.IsCyclicVector Ω)
    (hΩ_sep : N.IsSeparatingVector Ω) (k : ℕ) :
    let hΩ_sep_comm := N.isSeparatingVector_iff_isCyclicVector_commutant.mp hΩ_sep
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep_comm
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        (haagerupSubalg (fiberAlg (sk := sk) x)
          (fiberDelta (disintOp sk H_mod x) hx_sa)
          (fun t ↦ fiberDelta_unitary hx_sa t)
          (fun t ↦ fiberDelta_star hx_sa t) k).IsAFD := by
  intro hΩ_sep_comm H_mod
  let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep_comm
  have hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1 :=
    fun t ↦ ⟨by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_mul_neg ..,
      by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_neg_mul ..⟩
  have hU_star := tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep_comm
  obtain ⟨_, hNseq_prop⟩ := haagerup_subalg_injective_and_isAFD N hN Ω hΩ_norm hΩ_cyc hΩ_sep
  obtain ⟨F, hF_mono, _, hF_sup⟩ := (hNseq_prop k).2
  let b : ∀ m, Module.Basis (Fin (Module.finrank ℂ (F m))) ℂ (F m) :=
    fun m ↦ Module.finBasis ℂ (F m)
  have he_mem : ∀ m i, (b m i).val ∈ haagerupSubalg N U_mod hU_unitary hU_star k := fun m i ↦ by
    rw [← hF_sup]; exact subset_adjoin _ (Set.mem_iUnion.mpr ⟨m, (b m i).property⟩)
  obtain ⟨h1, hmul, hstar, hinc, hmem⟩ :=
    haagerup_subalg_basis_ae sk Ω hΩ_cyc hΩ_sep_comm k F hF_mono b hU_unitary hU_star he_mem
  have hgen := fun p : List ℕ × DyadicG ↦
    haagerup_subalg_gen_ae sk Ω hΩ_cyc hΩ_sep_comm k F hF_mono hU_unitary hU_star hF_sup b
      p.1 p.2
  filter_upwards [ae_fiberDelta_conj_mem_fiberAlg sk Ω hΩ_cyc hΩ_sep_comm,
    ae_all_iff.mpr h1, ae_all_iff.mpr hmul, ae_all_iff.mpr hstar, ae_all_iff.mpr hinc,
    ae_all_iff.mpr hmem, ae_all_iff.mpr hgen]
    with x ⟨hx_sa, hUx_alg⟩ hx1 hxmul hxstar hxinc hxmem hxgen
  refine ⟨hx_sa, ?_⟩
  let Ux := fiberDelta (disintOp sk H_mod x) hx_sa
  let F_x : ℕ → StarSubalgebra ℂ
      (HaagerupSpace (fiberSubspace sk x) →L[ℂ] HaagerupSpace (fiberSubspace sk x)) :=
    fun m ↦ starSubalgebraOfSpan (fun i ↦ haagerupDisint sk (b m i).val x)
      (by rw [hx1 m]; exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      (fun i j ↦ by rw [hxmul ⟨m, i, j⟩]; exact Submodule.sum_mem _ fun l _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
      (fun i ↦ by rw [hxstar ⟨m, i⟩]; exact Submodule.sum_mem _ fun l _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  refine ⟨F_x, ?_, ?_, ?_⟩
  · refine monotone_nat_of_le_succ fun m z hz ↦ ?_
    change z ∈ Submodule.span ℂ (Set.range fun i ↦ haagerupDisint sk (b m i).val x) at hz
    change z ∈ Submodule.span ℂ (Set.range fun l ↦ haagerupDisint sk (b (m + 1) l).val x)
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ↦ Submodule.smul_mem _ c) hz
    rintro _ ⟨i, rfl⟩; dsimp only; rw [hxinc ⟨m, i⟩]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · intro m; exact FiniteDimensional.span_of_finite ℂ
      (Set.finite_range fun i ↦ haagerupDisint sk (b m i).val x)
  · refine le_antisymm ?_ ?_
    · refine adjoin_le_iff.mpr (Set.iUnion_subset fun m z hz ↦ ?_)
      change z ∈ Submodule.span ℂ (Set.range fun i ↦ haagerupDisint sk (b m i).val x) at hz
      refine Submodule.span_induction ?_ (zero_mem _)
        (fun _ _ _ _ ↦ add_mem) (fun c _ _ ↦ SMulMemClass.smul_mem c) hz
      rintro _ ⟨i, rfl⟩; exact (hxmem ⟨m, i⟩).2
    · obtain ⟨hgood, _, _⟩ := hxgen ([], 0)
      refine fiber_haagerupExp_mem_of_generators hgood Ux (fiberDelta_unitary hx_sa)
        (fiberDelta_star hx_sa) (fiberDelta_zero hx_sa) (fiberDelta_add hx_sa)
        (fiberDelta_continuous_apply hx_sa) hUx_alg k (adjoin (⋃ m, (F_x m : Set _)))
        fun w h ↦ (hxgen (w, h)).2.2 F_x fun m i ↦ Submodule.subset_span ⟨i, rfl⟩

private lemma ae_isAFD_haagerupSubalg_fiber (sk : CountableSkeleton K N) (hN : N.IsInjective)
    (Ω : K) (hΩ_norm : ‖Ω‖ = 1) (hΩ_cyc : N.IsCyclicVector Ω)
    (hΩ_sep : N.IsSeparatingVector Ω) :
    let hΩ_sep_comm := N.isSeparatingVector_iff_isCyclicVector_commutant.mp hΩ_sep
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep_comm
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        ∀ k : ℕ,
          (haagerupSubalg (fiberAlg (sk := sk) x)
            (fiberDelta (disintOp sk H_mod x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t)
            (fun t ↦ fiberDelta_star hx_sa t) k).IsAFD := by
  intro hΩ_sep_comm H_mod
  filter_upwards [ae_all_iff.mpr
    (ae_isAFD_haagerupSubalg_fiber_k sk hN Ω hΩ_norm hΩ_cyc hΩ_sep)] with x hx
  exact ⟨(hx 0).choose, fun k ↦ (hx k).choose_spec⟩

private lemma ae_isInjective_fiberAlg (sk : CountableSkeleton K N) (hN : N.IsInjective)
    (Ω : K) (hΩ_norm : ‖Ω‖ = 1) (hΩ_cyc : N.IsCyclicVector Ω)
    (hΩ_sep : N.IsSeparatingVector Ω) :
    ∀ᵐ x ∂skMeasure sk, (fiberAlg (sk := sk) x).IsInjective := by
  have hΩ_sep_comm := N.isSeparatingVector_iff_isCyclicVector_commutant.mp hΩ_sep
  filter_upwards [ae_fiberDelta_conj_mem_fiberAlg sk Ω hΩ_cyc hΩ_sep_comm,
    ae_isAFD_haagerupSubalg_fiber sk hN Ω hΩ_norm hΩ_cyc hΩ_sep]
    with x ⟨hx_sa, hUx_alg⟩ ⟨_, hk_afd⟩
  have _ : SeparableSpace (fiberSubspace sk x) := separableSpace_fiberSubspace sk x
  exact (fiber_hasUltraweakCPAP_of_haagerupSubalg (fiberAlg (sk := sk) x)
    (fiberDelta (disintOp sk (tomitaH N Ω hΩ_cyc hΩ_sep_comm) x) hx_sa)
    (fiberDelta_unitary hx_sa) (fiberDelta_star hx_sa) (fiberDelta_zero hx_sa)
    (fiberDelta_add hx_sa) (fiberDelta_continuous_apply hx_sa) hUx_alg hk_afd).isInjective

private lemma isStarProjection_one_op {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] : IsStarProjection (1 : E →L[ℂ] E) :=
  ⟨IsIdempotentElem.one, IsSelfAdjoint.one (E →L[ℂ] E)⟩

private noncomputable def cornerOneEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (M : VonNeumannAlgebra E) :
    M ≃⋆ₐ[ℂ]
      cornerVonNeumannAlgebra M (1 : M).property
        (isStarProjection_coe (IsStarProjection.one M)) where
  toFun a := ⟨compressOp 1 a.val, by
    change liftCornerOp 1 (compressOp 1 a.val) ∈ M
    rw [liftCornerOp_compressOp isStarProjection_one_op, one_mul, mul_one]; exact a.property⟩
  invFun b := ⟨liftCornerOp 1 b.val, b.property⟩
  left_inv a := Subtype.ext <| by
    change liftCornerOp 1 (compressOp 1 a.val) = a.val
    rw [liftCornerOp_compressOp isStarProjection_one_op, one_mul, mul_one]
  right_inv b := Subtype.ext <| compressOp_liftCornerOp 1 b.val
  map_mul' a b := Subtype.ext <| by
    change compressOp 1 (a.val * b.val) = compressOp 1 a.val * compressOp 1 b.val
    simpa only [compressOp_liftCornerOp] using congrArg (compressOp (1 : E →L[ℂ] E)) (by
      simp only [liftCornerOp_mul, liftCornerOp_compressOp isStarProjection_one_op,
        one_mul, mul_one] :
      liftCornerOp 1 (compressOp 1 (a.val * b.val)) =
        liftCornerOp 1 (compressOp 1 a.val * compressOp 1 b.val))
  map_add' a b := Subtype.ext <| by ext v; simp [compressOp_apply, map_add]
  map_smul' c a := Subtype.ext <| by ext v; simp [compressOp_apply, map_smul]
  map_star' a := Subtype.ext <| by
    change compressOp 1 (star a.val) = star (compressOp 1 a.val)
    simpa only [compressOp_liftCornerOp] using congrArg (compressOp (1 : E →L[ℂ] E)) (by
      simp only [liftCornerOp_star, liftCornerOp_compressOp isStarProjection_one_op,
        one_mul, mul_one] :
      liftCornerOp 1 (compressOp 1 (star a.val)) = liftCornerOp 1 (star (compressOp 1 a.val)))

private lemma isFactor_of_starAlgEquiv {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
    [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    {M₁ : VonNeumannAlgebra E₁} {M₂ : VonNeumannAlgebra E₂} (e : M₁ ≃⋆ₐ[ℂ] M₂)
    (h1
      : M₁.IsFactor) : M₂.IsFactor := by
  rw [isFactor_iff] at h1 ⊢
  ext T; constructor
  · intro hT; rw [mem_center_iff] at hT
    let a : M₁ := e.symm ⟨T, hT.1⟩
    have ha : a.val ∈ M₁.center := mem_center_iff.mpr
      ⟨a.property, mem_commutant_iff.mpr fun b hb ↦ by
        have hc : (⟨T, hT.1⟩ : M₂) * e ⟨b, hb⟩ = e ⟨b, hb⟩ * ⟨T, hT.1⟩ :=
          Subtype.ext (mem_commutant_iff.mp hT.2 (e ⟨b, hb⟩).val (e ⟨b, hb⟩).property).symm
        have hc' := congrArg e.symm hc
        rw [map_mul, map_mul, e.symm_apply_apply] at hc'; exact congrArg Subtype.val hc'.symm⟩
    rw [h1, mem_bot] at ha; obtain ⟨c, hc⟩ := ha
    have h1' : a = c • (1 : M₁) := Subtype.ext <| by
      change a.val = c • (1 : E₁ →L[ℂ] E₁)
      simpa [Algebra.algebraMap_eq_smul_one] using hc.symm
    have hTc : (⟨T, hT.1⟩ : M₂) = c • (1 : M₂) := by
      calc (⟨T, hT.1⟩ : M₂) = e a := (e.apply_symm_apply _).symm
        _ = e (c • (1 : M₁)) := by rw [h1']
        _ = c • (1 : M₂) := by change e.toFun _ = _; rw [e.map_smul']; congr 1; exact map_one e
    rw [mem_bot]; refine ⟨c, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]; exact congrArg Subtype.val hTc.symm
  · intro hT; rw [mem_bot] at hT; obtain ⟨c, rfl⟩ := hT
    exact mem_center_iff.mpr ⟨(algebraMap ℂ M₂ c).property, mem_commutant_iff.mpr fun b _ ↦ by
      change b * (c • (1 : E₂ →L[ℂ] E₂)) = (c • (1 : E₂ →L[ℂ] E₂)) * b
      rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩

private lemma noTracialCorner_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {M : VonNeumannAlgebra E}
    {p q : E →L[ℂ] E} {hpM : p ∈ M} {hp : IsStarProjection p} {hqM : q ∈ M}
    {hq : IsStarProjection q} (hpq : p = q)
    (h : NoTracialCorner (cornerVonNeumannAlgebra M hpM hp)) :
    NoTracialCorner (cornerVonNeumannAlgebra M hqM hq) := by subst hpq; exact h

private lemma isAFD_corner_congr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {M : VonNeumannAlgebra E}
    {p q : E →L[ℂ] E} {hpM : p ∈ M} {hp : IsStarProjection p} {hqM : q ∈ M}
    {hq : IsStarProjection q} (hpq : p = q) (h : (cornerVonNeumannAlgebra M hpM hp).IsAFD) :
    (cornerVonNeumannAlgebra M hqM hq).IsAFD := by subst hpq; exact h

lemma ae_isAFD_fiberAlg (sk : CountableSkeleton K N) (hN : N.IsInjective)
    (Ω : K) (hΩ_norm : ‖Ω‖ = 1) (hΩ_cyc : N.IsCyclicVector Ω)
    (hΩ_sep : N.IsSeparatingVector Ω) :
    ∀ᵐ x ∂skMeasure sk, (fiberAlg (sk := sk) x).IsAFD := by
  filter_upwards [ae_isFactor_fiberAlg sk,
    ae_isInjective_fiberAlg sk hN Ω hΩ_norm hΩ_cyc hΩ_sep] with x hfac hinj
  have _ : SeparableSpace (fiberSubspace sk x) := separableSpace_fiberSubspace sk x
  by_cases hsub : Subsingleton (fiberSubspace sk x)
  · exact IsAFD.of_subsingleton _
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨z, hz_cent, hMz_afd, hM3_noTr⟩ := exists_central_split_afd_noTracialCorner hinj
    have hpc : ∀ z' : fiberAlg (sk := sk) x,
        StarProjection.IsCentralStarProjection z' → z' = 0 ∨ z' = 1 := fun z' hz' ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : fiberSubspace sk x)
      have hz_center : z'.val ∈ (fiberAlg (sk := sk) x).center :=
        mem_center_iff.mpr ⟨z'.property, mem_commutant_iff.mpr fun a ha ↦
          congrArg Subtype.val (hz'.mul_comm ⟨a, ha⟩)⟩
      rw [isFactor_iff.mp hfac, mem_bot] at hz_center; obtain ⟨c, hc⟩ := hz_center
      have hidem : (c * c) • v = c • v := by
        have hsq : z'.val * z'.val = z'.val :=
          congrArg Subtype.val hz'.isStarProjection.isIdempotentElem
        rw [← hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul,
          smul_smul] at hsq
        simpa using congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦ T v) hsq
      rcases mul_eq_zero.mp (by
          linear_combination smul_left_injective ℂ hv hidem : c * (c - 1) = 0) with rfl | hc1
      · left; exact Subtype.ext (by rw [← hc, map_zero]; rfl)
      · right; rw [sub_eq_zero] at hc1; subst hc1; exact Subtype.ext (by rw [← hc, map_one]; rfl)
    let e₁ := cornerOneEquiv (fiberAlg (sk := sk) x)
    have _ : SeparableSpace (cornerSubspace (1 : fiberSubspace sk x →L[ℂ] fiberSubspace sk x)) :=
      separableSpace_cornerSubspace _
    rcases hpc z hz_cent with hz0 | hz1
    · have hnt₁ := noTracialCorner_congr (hqM := (1 : fiberAlg (sk := sk) x).property)
        (hq := isStarProjection_coe (IsStarProjection.one _))
        (congrArg Subtype.val (show 1 - z = 1 by rw [hz0, sub_zero])) hM3_noTr
      exact (isAFD_of_isInjective_isFactor_noTracialCorner
        (PaperLib.VonNeumannAlgebra.IsInjective.of_starAlgEquiv hinj e₁)
        (isFactor_of_starAlgEquiv e₁ hfac) hnt₁).of_starAlgEquiv e₁.symm
    · have hM₁_afd := isAFD_corner_congr (hqM := (1 : fiberAlg (sk := sk) x).property)
        (hq := isStarProjection_coe (IsStarProjection.one _)) (congrArg Subtype.val hz1) hMz_afd
      exact hM₁_afd.of_starAlgEquiv e₁.symm

end FiberAFD

end VonNeumannAlgebra

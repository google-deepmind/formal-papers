/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicExtraction
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicGeometry
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicOrbit

import Mathlib.FieldTheory.Separable
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Multiplicity Estimate on `G_a × G_m^r` for Kunrui Yu's Theorem

This module proves the algebraic multiplicity estimate (`yu_multiplicity_estimate`) for an auxiliary
polynomial `F ∈ yuDegOneSubmodule k Λ₀ L₀ (weightedBox h Λ₀ U)` vanishing to high order along
`r = finrank ℤ Λ₀` commuting derivations `D_0 = ∂_X`, `D_1 = D_{w_1}, …, D_{r-1} = D_{w_{r-1}}` at
translates `0 ≤ s ≤ (r + 1) * S'`.

It combines `YuPadicExtraction` (regular-sequence extraction and graded local length bounds) with
homogeneous prime filtrations (`YuPadicGraded`), orbit distinctness (`YuPadicOrbit`), and graded
quotient dimension lower bounds (`YuPadicGeometry`).
-/

@[expose] public section

namespace NumberField.YuPadic

open Filter Topology

section FiltrationAndLimits

variable {k : Type*} [Field k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

/-- Typeclass instance witnessing that `coordTranslate` preserves primality of ideals. -/
instance instIsPrimeMapCoordTranslate
    (χ : Multiplicative Λ₀ →* kˣ) (t : ℤ) (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime] :
    (P.map (coordTranslate χ t).toRingHom).IsPrime :=
  Ideal.map_isPrime_of_equiv (coordTranslate χ t).toRingEquiv

private theorem factorial_mul_pow_le_prod_succ (j T' : ℕ) :
    j.factorial * T' ^ j ≤ ∏ i : Fin j, ((j - i.val) * T' + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ, pow_succ']
    have hsub : ∀ i : Fin j, j + 1 - i.succ.val = j - i.val := fun i ↦ by
      simp [Nat.succ_sub_succ]
    simp only [Fin.val_zero, Nat.sub_zero, hsub]
    calc (j + 1) * j.factorial * (T' * T' ^ j)
        = ((j + 1) * T') * (j.factorial * T' ^ j) := by ring
      _ ≤ ((j + 1) * T' + 1) * ∏ i : Fin j, ((j - i.val) * T' + 1) :=
          Nat.mul_le_mul (Nat.le_succ _) ih

private theorem tendsto_pow_linear_div (c d : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (c * (m : ℝ) + d) ^ k / (m : ℝ) ^ k) atTop (nhds (c ^ k)) := by
  have h1 : Tendsto (fun m : ℕ ↦ c + d / (m : ℝ)) atTop (nhds c) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine (h1.pow k).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← div_pow, add_div, mul_div_cancel_right₀ c hm0]

private theorem tendsto_linear_mul_pow_div (a b c d : ℝ) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ (a * (m : ℝ) + b) * (c * (m : ℝ) + d) ^ k / (m : ℝ) ^ (k + 1))
      atTop (nhds (a * c ^ k)) := by
  have h1 : Tendsto (fun m : ℕ ↦ a + b / (m : ℝ)) atTop (nhds a) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine (h1.mul (tendsto_pow_linear_div c d k)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hab : a + b / (m : ℝ) = (a * (m : ℝ) + b) / (m : ℝ) := by
    rw [add_div, mul_div_cancel_right₀ a hm0]
  rw [hab, pow_succ', mul_div_mul_comm]

/-- `hcov` + `2 ≤ L₀` automatically imply `⨆ m, V₁^m = ⊤` in `YuCoordRing k Λ₀`. -/
private theorem iSup_yuDegOneSubmodule_pow_eq_top_of_hcov
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hr₀ : 0 < Module.finrank ℤ Λ₀)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U) :
    (⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ (weightedBox h Λ₀ U) ^ m) = ⊤ := by
  classical
  have hhpos : ∀ j, 0 < h j := fun j ↦ lt_of_lt_of_le hδ (hh j)
  set r := Module.finrank ℤ Λ₀
  let _ : DiscreteTopology (latRealize hhpos Λ₀) := discreteTopology_latRealize hhpos Λ₀
  let _ : IsZLattice ℝ (latRealize hhpos Λ₀) := isZLattice_latRealize hhpos Λ₀
  have hmin : ∀ y ∈ latRealize hhpos Λ₀, y ≠ 0 → δ ≤ ‖y‖ := by
    intro y hy hy0
    rw [← range_latRealizeMap hhpos Λ₀] at hy
    rcases hy with ⟨x, rfl⟩
    rw [norm_latRealizeMap]
    exact norm_weightedEmbed_ge_of_ne_zero hδ.le hh fun h0 ↦ hy0 (by
      have : x = 0 := Subtype.ext h0; rw [this, map_zero])
  obtain ⟨e, he⟩ := exists_short_basis_sum_norm_le hr₀ (latRealize hhpos Λ₀) hδ hmin
  rw [covolume_latRealize_eq_latCovolume hhpos Λ₀] at he
  have hsum_le : ∑ i : Fin r, ‖(e i : EuclideanSpace ℝ (Fin r))‖ ≤ ε * U := he.trans hcov
  have hU_nonneg : 0 ≤ U := by
    have hV : 0 < latCovolume h Λ₀ := latCovolume_pos hhpos Λ₀
    have hw : 0 < unitBallVol r := unitBallVol_pos r
    have hpos : 0 < (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * latCovolume h Λ₀ /
        δ ^ (r - 1) := by positivity
    have hεU : 0 < ε * U := lt_of_lt_of_le hpos hcov
    have hεpos : 0 < ε := lt_of_le_of_ne hε0 fun h0 ↦ by
      rw [← h0, zero_mul] at hεU; exact lt_irrefl 0 hεU
    exact (mul_pos_iff_of_pos_left hεpos).mp hεU |>.le
  let e_iso : Λ₀ ≃ₗ[ℤ] latRealize hhpos Λ₀ :=
    (LinearEquiv.ofInjective (latRealizeMap hhpos Λ₀) (latRealizeMap_injective hhpos Λ₀)).trans
      (LinearEquiv.ofEq _ _ (range_latRealizeMap hhpos Λ₀))
  let eΛ : Module.Basis (Fin r) ℤ Λ₀ := e.map e_iso.symm
  have hnorm_eΛ : ∀ i : Fin r, ‖weightedEmbed h (eΛ i).val‖ ≤ U := by
    intro i
    have h1 : ‖weightedEmbed h (eΛ i).val‖ = ‖(e i : EuclideanSpace ℝ (Fin r))‖ := by
      rw [← norm_latRealizeMap hhpos Λ₀]
      have happ : latRealizeMap hhpos Λ₀ (eΛ i) = (e i : EuclideanSpace ℝ (Fin r)) := by
        change (e_iso (e_iso.symm (e i))).val = (e i).val
        rw [e_iso.apply_symm_apply]
      rw [happ]
    rw [h1]
    have hle : ‖(e i : EuclideanSpace ℝ (Fin r))‖ ≤
        ∑ j : Fin r, ‖(e j : EuclideanSpace ℝ (Fin r))‖ :=
      Finset.single_le_sum (f := fun j : Fin r ↦ ‖(e j : EuclideanSpace ℝ (Fin r))‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    nlinarith
  have h0 : (0 : Fin n → ℤ) ∈ weightedBox h Λ₀ U := zero_mem_weightedBox hU_nonneg
  exact iSup_yuDegOneSubmodule_pow_eq_top eΛ hL₀ h0
    (fun i ↦ weightedBall_subset_weightedBox h Λ₀ U
      (mem_weightedBall.mpr ⟨(eΛ i).property, hnorm_eΛ i⟩))
    (fun i ↦ weightedBall_subset_weightedBox h Λ₀ U
      (mem_weightedBall.mpr ⟨Λ₀.neg_mem (eΛ i).property, by
        rw [map_neg, norm_neg]; exact hnorm_eΛ i⟩))

/-- Helper: counting disjoint filtered sublists of a list `L`. -/
private theorem sum_filter_le_sum_list {α : Type*} [DecidableEq α] (L : List (α × ℕ))
    {N : ℕ} (p : Fin N → α) (hp_inj : Function.Injective p) (w : α × ℕ → ℕ) :
    ∑ s : Fin N, ((L.filter fun q ↦ q.1 = p s).map w).sum ≤ (L.map w).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
    by_cases hex : ∃ s₀ : Fin N, a.1 = p s₀
    · rcases hex with ⟨s₀, hs₀⟩
      have hsplit : ∑ s : Fin N,
          ((if a.1 = p s then a :: L.filter (fun q ↦ q.1 = p s)
            else L.filter (fun q ↦ q.1 = p s)).map w).sum =
          w a + ∑ s : Fin N, ((L.filter fun q ↦ q.1 = p s).map w).sum := by
        have hterm : ∀ s : Fin N,
            ((if a.1 = p s then a :: L.filter (fun q ↦ q.1 = p s)
              else L.filter (fun q ↦ q.1 = p s)).map w).sum =
            (if s = s₀ then w a else 0) + ((L.filter fun q ↦ q.1 = p s).map w).sum := by
          intro s
          by_cases hs : s = s₀
          · subst hs; simp [hs₀]
          · have hne : a.1 ≠ p s := fun heq ↦ hs (hp_inj (heq.symm.trans hs₀))
            simp [hs, hne]
        simp [hterm, Finset.sum_add_distrib]
      rw [hsplit]
      exact Nat.add_le_add_left ih _
    · push Not at hex
      have hterm : ∀ s : Fin N,
          ((if a.1 = p s then a :: L.filter (fun q ↦ q.1 = p s)
            else L.filter (fun q ↦ q.1 = p s)).map w).sum =
          ((L.filter fun q ↦ q.1 = p s).map w).sum := fun s ↦ by simp [hex s]
      simp_rw [hterm]
      exact ih.trans (Nat.le_add_left _ _)

/-- A graded `k`-algebra automorphism preserves the `k`-dimension of homogeneous quotient pieces. -/
private theorem finrank_quotientPiece_map_algEquiv
    {R : Type*} [CommRing R] [Algebra k R] (𝒜 : ℕ → Submodule k R)
    (I : Ideal R) (τ : R ≃ₐ[k] R) (m : ℕ)
    (hτ : ∀ x ∈ 𝒜 m, τ x ∈ 𝒜 m) (hτ_inv : ∀ x ∈ 𝒜 m, τ.symm x ∈ 𝒜 m) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I.map τ.toRingHom) m) =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m) := by
  let J := I.map τ.toRingHom
  let fwd : (R ⧸ I) →ₐ[k] (R ⧸ J) :=
    Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ k J).comp τ.toAlgHom) (fun x hx ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ hx)
  let bwd : (R ⧸ J) →ₐ[k] (R ⧸ I) :=
    Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ k I).comp τ.symm.toAlgHom) (fun x hx ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have hsym := Ideal.mem_map_of_mem τ.symm.toRingHom hx
      rw [Ideal.map_map] at hsym
      have hcomp : τ.symm.toRingHom.comp τ.toRingHom = RingHom.id R :=
        RingHom.ext fun y ↦ τ.symm_apply_apply y
      rwa [hcomp, Ideal.map_id] at hsym)
  let q_eqv : (R ⧸ I) ≃ₗ[k] (R ⧸ J) :=
    (AlgEquiv.ofAlgHom fwd bwd
      (AlgHom.ext fun x ↦ by
        induction x using Quotient.inductionOn with | h r =>
        change Ideal.Quotient.mk J (τ (τ.symm r)) = Ideal.Quotient.mk J r
        rw [τ.apply_symm_apply])
      (AlgHom.ext fun x ↦ by
        induction x using Quotient.inductionOn with | h r =>
        change Ideal.Quotient.mk I (τ.symm (τ r)) = Ideal.Quotient.mk I r
        rw [τ.symm_apply_apply])).toLinearEquiv
  have hmap_piece :
      (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m).map q_eqv.toLinearMap =
        TauCeti.GradedAlgebra.quotientPiece 𝒜 J m := by
    ext z
    simp only [Submodule.mem_map, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨τ y, hτ y hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Ideal.Quotient.mk I (τ.symm y), ⟨τ.symm y, hτ_inv y hy, rfl⟩, ?_⟩
      change Ideal.Quotient.mk J (τ (τ.symm y)) = Ideal.Quotient.mk J y
      rw [τ.apply_symm_apply]
  rw [← hmap_piece]
  exact (LinearEquiv.finrank_eq (q_eqv.submoduleMap _)).symm

/-- Extract a lower bound on a prime-filtration sum from `N_orb` distinct primes each occurring
at least `μ` times with equal monotone quotient-piece dimension `f`. -/
private theorem list_filtration_lower_bound
    {R : Type*} [CommRing R] [Algebra k R] (𝒜 : ℕ → Submodule k R)
    (L : List (Ideal R × ℕ)) {N_orb μ D_max : ℕ} (p : Fin N_orb → Ideal R)
    (hp_inj : Function.Injective p) (f : ℕ → ℕ) (hf_mono : Monotone f)
    (hD_le : ∀ q ∈ L, q.2 ≤ D_max)
    (hfilt_len : ∀ s : Fin N_orb, μ ≤ (L.filter fun q ↦ q.1 = p s).length)
    (hpiece : ∀ (s : Fin N_orb) (m : ℕ),
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (p s) m) = f m)
    {m : ℕ} (hm : D_max ≤ m) :
    N_orb * μ * f (m - D_max) ≤
      (L.map fun q ↦
        if q.2 ≤ m then Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 q.1 (m - q.2))
        else 0).sum := by
  classical
  let w : Ideal R × ℕ → ℕ := fun q ↦
    if q.2 ≤ m then Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 q.1 (m - q.2)) else 0
  refine le_trans ?_ (sum_filter_le_sum_list L p hp_inj w)
  calc N_orb * μ * f (m - D_max)
      = ∑ _s : Fin N_orb, μ * f (m - D_max) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    _ ≤ ∑ s : Fin N_orb, ((L.filter fun q ↦ q.1 = p s).map w).sum := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        have hge : ∀ q ∈ L.filter (fun q ↦ q.1 = p s), f (m - D_max) ≤ w q := by
          intro q hq
          rw [List.mem_filter] at hq
          have hq1 : q.1 = p s := of_decide_eq_true hq.2
          have hq2 : q.2 ≤ D_max := hD_le q hq.1
          have hq2m : q.2 ≤ m := hq2.trans hm
          dsimp only [w]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hq2m h, hq1, hpiece s]
          exact hf_mono (Nat.sub_le_sub_left hq2 m)
        calc μ * f (m - D_max)
            ≤ (L.filter fun q ↦ q.1 = p s).length * f (m - D_max) :=
              Nat.mul_le_mul_right _ (hfilt_len s)
          _ ≤ ((L.filter fun q ↦ q.1 = p s).map w).sum := by
              have hconst : ∀ (xs : List (Ideal R × ℕ)) (c : ℕ),
                  (∀ x ∈ xs, c ≤ w x) → xs.length * c ≤ (xs.map w).sum := by
                intro xs c hc
                induction xs with
                | nil => simp
                | cons a xs ih =>
                  simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul,
                    add_comm]
                  exact Nat.add_le_add (hc a (List.mem_cons_self ..))
                    (ih fun x hx ↦ hc x (List.mem_cons_of_mem _ hx))
              exact hconst _ _ hge

/-- Regular-sequence cutting upper bound on the graded quotient pieces of
`homogenizeIdeal (Ideal.ofList (List.ofFn g))`. -/
private theorem regseq_sum_choose_le
    {Ω : Set (Fin n → ℤ)} (hΩ_sub : Ω ⊆ (Λ₀ : Set (Fin n → ℤ))) (hΩ_fin : Ω.Finite)
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀) {j : ℕ} (hj1 : 1 ≤ j)
    (g : Fin j → YuCoordRing k Λ₀)
    (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ Ω)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (YuCoordRing k Λ₀) (List.ofFn g)) (M : ℕ) :
    let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
    let 𝒜 := TauCeti.coeffSubalgebra.grade V
    let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
    ∑ m ∈ Finset.range (M + 1),
        (M - m + j - 1).choose (j - 1) *
          Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 H m) ≤
      (M * (L₀ - 1) + 1) * (sumset M Ω).ncard := by
  classical
  let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
  let 𝒜 := TauCeti.coeffSubalgebra.grade V
  let _ : ∀ m : ℕ, Module.Finite k (𝒜 m) := fun m ↦ by
    have hfg1 : (yuDegOneSubmodule k Λ₀ L₀ Ω).FG :=
      Submodule.fg_span (yuDegOneSet_finite L₀ hΩ_fin)
    let _ : Module.Finite k (V m) := Module.Finite.iff_fg.mpr (hfg1.pow m)
    exact Module.Finite.equiv (TauCeti.coeffSubalgebra.gradeEquiv V m)
  let H : Ideal (YuGradedRing k Λ₀ L₀ Ω) :=
    homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
  let H_step : Fin (j + 1) → Ideal (YuGradedRing k Λ₀ L₀ Ω) := fun s ↦
    homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList ((List.ofFn g).take s.val))
  have hH0 : H_step 0 = ⊥ := by
    ext x
    simp only [H_step, Fin.val_zero, List.take_zero, Ideal.ofList_nil, mem_homogenizeIdeal,
      Ideal.mem_bot]
    constructor
    · intro hx; exact Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext hx))
    · rintro rfl d; simp
  have hHj : H_step (Fin.last j) = H := by
    simp only [H_step, Fin.val_last, H]
    rw [List.take_of_length_le (by simp)]
  have hcut : ∀ i : Fin j, ∀ M' : ℕ,
      ∑ m ∈ Finset.range (M' + 1),
          Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (H_step i.succ) m) ≤
        Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (H_step i.castSucc) M') := by
    intro i M'
    let f_i : YuGradedRing k Λ₀ L₀ Ω :=
      TauCeti.coeffSubalgebra.monomial V 1 (g i) (by dsimp only [V]; rw [pow_one]; exact hgV i)
    have hf_mem : f_i ∈ 𝒜 1 :=
      TauCeti.coeffSubalgebra.monomial_mem_grade 1 (g i)
        (by dsimp only [V]; rw [pow_one]; exact hgV i)
    have hreg_i : IsSMulRegular
        (YuCoordRing k Λ₀ ⧸ Ideal.ofList ((List.ofFn g).take i.val)) (g i) := by
      have h := hreg.regular_mod_prev i.val (by simp)
      rw [List.getElem_ofFn] at h
      have heq : Ideal.ofList ((List.ofFn g).take i.val) •
          (⊤ : Submodule (YuCoordRing k Λ₀) (YuCoordRing k Λ₀)) =
          Ideal.ofList ((List.ofFn g).take i.val) := by
        rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]; rfl
      rwa [heq] at h
    have hreg_hom : ∀ x : YuGradedRing k Λ₀ L₀ Ω,
        f_i * x ∈ H_step i.castSucc → x ∈ H_step i.castSucc :=
      fun x hx ↦ mul_mem_homogenizeIdeal_of_isSMulRegular (hgV i) hreg_i hx
    have hle : H_step i.castSucc ⊔ Ideal.span {f_i} ≤ H_step i.succ := by
      refine sup_le (homogenizeIdeal_mono (Ideal.span_mono ?_)) (Ideal.span_le.mpr ?_)
      · intro x hx
        have htake : ((List.ofFn g).take i.val) ⊆ ((List.ofFn g).take (i.val + 1)) := by
          intro y hy
          rw [List.take_succ_eq_append_getElem (by simp)]
          exact List.mem_append_left _ hy
        exact htake hx
      · rintro _ rfl
        dsimp only [H_step]
        change f_i ∈ homogenizeIdeal (Ideal.ofList ((List.ofFn g).take i.succ.val))
        rw [mem_homogenizeIdeal]
        intro d
        rw [TauCeti.coeffSubalgebra.coe_monomial, Polynomial.coeff_monomial_apply]
        split_ifs
        · refine Ideal.subset_span ?_
          change g i ∈ (List.ofFn g).take (i.val + 1)
          rw [List.take_succ_eq_append_getElem (by simp), List.getElem_ofFn]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact Ideal.zero_mem _
    exact sum_finrank_quotientPiece_le_of_step 𝒜
      (homogenizeIdeal_isHomogeneous _) hf_mem hreg_hom hle M'
  have h1 := sum_choose_le_of_iterated_sum hj1
    (fun s m ↦ Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (H_step s) m)) hcut M
  rw [hHj, hH0, TauCeti.GradedAlgebra.finrank_quotientPiece_bot] at h1
  have hdimV : Module.finrank k (𝒜 M) = Module.finrank k (V M) :=
    (LinearEquiv.finrank_eq (TauCeti.coeffSubalgebra.gradeEquiv V M)).symm
  rwa [hdimV, finrank_yuDegOneSubmodule_pow hL₀ hΩ_sub hΩ_fin M] at h1

/-- Homogeneous prime filtration lower bound from `N_orb` distinct translates of `P` of
multiplicity `≥ μ`. -/
private theorem filtration_orbit_lower_bound
    {Ω : Set (Fin n → ℤ)} (hΩ_fin : Ω.Finite) (h0 : (0 : Fin n → ℤ) ∈ Ω)
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (hex : ⨆ m : ℕ, yuDegOneSubmodule k Λ₀ L₀ Ω ^ m = ⊤)
    (χ : Multiplicative Λ₀ →* kˣ) {I : Ideal (YuCoordRing k Λ₀)}
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    {N_orb μ : ℕ}
    (hPmin_s : ∀ s : Fin N_orb,
      P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom ∈ I.minimalPrimes)
    (hdist : Function.Injective (fun s : Fin N_orb ↦
      P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom))
    (hμ : ∀ s : Fin N_orb,
      let p_s := homogenizeIdeal (L₀ := L₀) (Ω := Ω)
        (P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom)
      let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) I
      (μ : ℕ∞) ≤ localizedQuotLength p_s H) :
    let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
    let 𝒜 := TauCeti.coeffSubalgebra.grade V
    let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) I
    ∃ D_max : ℕ, ∀ m : ℕ, D_max ≤ m →
      N_orb * μ * yuQuotientPieceDim L₀ Ω P (m - D_max) ≤
        Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 H m) := by
  classical
  let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
  let 𝒜 := TauCeti.coeffSubalgebra.grade V
  let _ : IsNoetherianRing (YuGradedRing k Λ₀ L₀ Ω) := isNoetherianRing_yuGradedRing L₀ hΩ_fin
  let _ : ∀ m : ℕ, Module.Finite k (𝒜 m) := fun m ↦ by
    have hfg1 : (yuDegOneSubmodule k Λ₀ L₀ Ω).FG :=
      Submodule.fg_span (yuDegOneSet_finite L₀ hΩ_fin)
    let _ : Module.Finite k (V m) := Module.Finite.iff_fg.mpr (hfg1.pow m)
    exact Module.Finite.equiv (TauCeti.coeffSubalgebra.gradeEquiv V m)
  let H : Ideal (TauCeti.coeffSubalgebra V) := homogenizeIdeal (L₀ := L₀) (Ω := Ω) I
  obtain ⟨L, _, hL_sum, hL_mult⟩ :=
    exists_homogeneous_prime_filtration 𝒜 (homogenizeIdeal_isHomogeneous (L₀ := L₀) (Ω := Ω) I)
  let P_s : Fin N_orb → Ideal (YuCoordRing k Λ₀) := fun s ↦
    P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom
  let p_s : Fin N_orb → Ideal (TauCeti.coeffSubalgebra V) :=
    fun s ↦ homogenizeIdeal (L₀ := L₀) (Ω := Ω) (P_s s)
  have hp_inj : Function.Injective p_s := by
    intro s₁ s₂ heq
    apply hdist
    ext b
    have hmono := yuDegOneSubmodule_monotone (k := k) (Λ₀ := Λ₀) hL₀ h0
    have hb : b ∈ ⨆ m : ℕ, V m := hex.symm ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_of_directed V hmono.directed_le] at hb
    rcases hb with ⟨d, hd⟩
    have hiff : ∀ s : Fin N_orb, b ∈ P_s s ↔
        TauCeti.coeffSubalgebra.monomial V d b hd ∈ p_s s := fun s ↦ by
      dsimp only [p_s]; rw [mem_homogenizeIdeal]
      constructor
      · intro hbP j'; rw [TauCeti.coeffSubalgebra.coe_monomial, Polynomial.coeff_monomial_apply]
        split_ifs
        · exact hbP
        · exact (P_s s).zero_mem
      · intro hm; simpa [TauCeti.coeffSubalgebra.coe_monomial] using hm d
    rw [hiff s₁, heq, ← hiff s₂]
  have hpiece_eq : ∀ (s : Fin N_orb) (m : ℕ),
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (p_s s) m) =
        yuQuotientPieceDim L₀ Ω P m := by
    intro s m
    let τ_g := gradedTranslate (L₀ := L₀) (Ω := Ω) χ (-(s.val : ℤ))
    have hmap_p : (homogenizeIdeal (L₀ := L₀) (Ω := Ω) P).map τ_g.toRingHom = p_s s :=
      gradedTranslate_homogenizeIdeal χ (-(s.val : ℤ)) P
    have hsym_eq : τ_g.symm = gradedTranslate (L₀ := L₀) (Ω := Ω) χ (s.val : ℤ) := by
      refine AlgEquiv.ext fun f ↦ τ_g.injective ?_
      rw [τ_g.apply_symm_apply]
      refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_))
      rw [coe_gradedTranslate_coeff, coe_gradedTranslate_coeff]
      symm
      change ((coordTranslate χ (s.val : ℤ)).trans (coordTranslate χ (-(s.val : ℤ)))) _ = _
      rw [coordTranslate_trans, add_neg_cancel, coordTranslate_zero]; rfl
    rw [← hmap_p]
    exact finrank_quotientPiece_map_algEquiv 𝒜 (homogenizeIdeal (L₀ := L₀) (Ω := Ω) P) τ_g m
      (fun x hx ↦ gradedTranslate_mem_grade χ (-(s.val : ℤ)) hx)
      (fun x hx ↦ by rw [hsym_eq]; exact gradedTranslate_mem_grade χ (s.val : ℤ) hx)
  have hmono_P : Monotone (yuQuotientPieceDim L₀ Ω P) := by
    have h1V : (1 : YuCoordRing k Λ₀) ∈ V 1 := by
      dsimp only [V]; rw [pow_one]; exact one_mem_yuDegOneSubmodule hL₀ h0
    let T_R : YuGradedRing k Λ₀ L₀ Ω := TauCeti.coeffSubalgebra.X V h1V
    have hT1 : T_R ∈ 𝒜 1 := TauCeti.coeffSubalgebra.X_mem_grade_one V h1V
    have hTp : T_R ∉ homogenizeIdeal (L₀ := L₀) (Ω := Ω) P :=
      X_notMem_homogenizeIdeal (k := k) (Λ₀ := Λ₀) hL₀ h0
    have hp_prime : (homogenizeIdeal (L₀ := L₀) (Ω := Ω) P).IsPrime :=
      homogenizeIdeal_isPrime (L₀ := L₀) (Ω := Ω)
    exact finrank_quotientPiece_mono_of_nonZeroDivisor 𝒜 hT1
      (fun x hx ↦ (hp_prime.mem_or_mem hx).resolve_left hTp)
  let D_max : ℕ := (L.map Prod.snd).foldr max 0
  have hD_le : ∀ q ∈ L, q.2 ≤ D_max := by
    intro q hq
    have hmem : q.2 ∈ L.map Prod.snd := List.mem_map.mpr ⟨q, hq, rfl⟩
    suffices ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 from this _ _ hmem
    intro xs x hx
    induction xs with
    | nil => cases hx
    | cons y ys ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hys
      · exact le_max_left _ _
      · exact (ih hys).trans (le_max_right _ _)
  have hfilt_len : ∀ s : Fin N_orb, μ ≤ (L.filter fun q ↦ q.1 = p_s s).length := by
    intro s
    have hp_min : p_s s ∈ H.minimalPrimes :=
      homogenizeIdeal_mem_minimalPrimes hL₀ h0 hex (hPmin_s s)
    exact_mod_cast (hμ s).trans (hL_mult (p_s s) hp_min)
  refine ⟨D_max, fun m hm ↦ ?_⟩
  rw [hL_sum m]
  exact list_filtration_lower_bound 𝒜 L p_s hp_inj (yuQuotientPieceDim L₀ Ω P) hmono_P
    hD_le hfilt_len hpiece_eq hm

/-- **Master Filtration Leading-Coefficient Bound**: combines the regular-sequence degree-1 cutting
bound (`regseq_sum_choose_le`), homogeneous prime filtration (`filtration_orbit_lower_bound`),
and asymptotic beta-sum extraction (`leading_coeff_le_of_sum_choose_le`). -/
private theorem master_filtration_bound
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hr₀ : 0 < Module.finrank ℤ Λ₀)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U)
    (χ : Multiplicative Λ₀ →* kˣ)
    {j : ℕ} (hj1 : 1 ≤ j) (g : Fin j → YuCoordRing k Λ₀)
    (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ (weightedBox h Λ₀ U))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (YuCoordRing k Λ₀) (List.ofFn g))
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    {N_orb μ d₀ : ℕ} (hjd : j + d₀ = Module.finrank ℤ Λ₀ + 1)
    (hPmin_s : ∀ s : Fin N_orb,
      P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom ∈ (Ideal.ofList
          (List.ofFn g)).minimalPrimes)
    (hdist : Function.Injective fun s : Fin N_orb ↦ P.map (coordTranslate χ
        (-(s.val : ℤ))).toRingHom)
    (hμ : ∀ s : Fin N_orb,
      let p_s := homogenizeIdeal (L₀ := L₀) (Ω := weightedBox h Λ₀ U)
        (P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom)
      let H := homogenizeIdeal (L₀ := L₀) (Ω := weightedBox h Λ₀ U) (Ideal.ofList (List.ofFn g))
      (μ : ℕ∞) ≤ localizedQuotLength p_s H)
    {C_P : ℝ} {v : ℕ → ℝ}
    (hv_low : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      v m ≤ (yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m : ℝ))
    (hv_lim : Tendsto (fun m : ℕ ↦ v m / (m : ℝ) ^ d₀) atTop (nhds C_P)) :
    let r := Module.finrank ℤ Λ₀
    (N_orb : ℝ) * (μ : ℝ) * C_P * (d₀.factorial : ℝ) / ((r + 1).factorial : ℝ) ≤
      ((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * U ^ r / latCovolume h Λ₀ := by
  classical
  have hhpos : ∀ i, 0 < h i := fun i ↦ lt_of_lt_of_le hδ (hh i)
  set r := Module.finrank ℤ Λ₀
  set Ω := weightedBox h Λ₀ U
  have hΩ_sub : Ω ⊆ (Λ₀ : Set (Fin n → ℤ)) := fun _ hx ↦ (mem_weightedBox.mp hx).1
  have hΩ_fin : Ω.Finite := finite_weightedBox hhpos Λ₀ U
  have hmb := weightedBox_minkowski_bounds hδ hh Λ₀ hr₀ hε0 hε1 hcov
  have hU_nonneg : 0 ≤ U := by
    have hV := latCovolume_pos hhpos Λ₀; have hw := unitBallVol_pos r
    have hpos : 0 < (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * latCovolume h Λ₀ /
        δ ^ (r - 1) := by positivity
    by_contra hlt; push Not at hlt; nlinarith
  have h0 : (0 : Fin n → ℤ) ∈ Ω := zero_mem_weightedBox hU_nonneg
  have hex := iSup_yuDegOneSubmodule_pow_eq_top_of_hcov (k := k) hδ hh hL₀ hε0 hε1 hr₀ hcov
  let V := fun m : ℕ ↦ yuDegOneSubmodule k Λ₀ L₀ Ω ^ m
  let 𝒜 := TauCeti.coeffSubalgebra.grade V
  let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
  let u : ℕ → ℝ := fun M ↦
    ((L₀ - 1 : ℕ) * (M : ℝ) + 1) *
      (cubeSliceVol h Λ₀ * (U * (M : ℝ) + ε * U / 2) ^ r / latCovolume h Λ₀)
  have hsum_le_u : ∀ M : ℕ,
      ∑ m ∈ Finset.range (M + 1),
          ((M - m + j - 1).choose (j - 1) : ℝ) *
            (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 H m) : ℝ) ≤ u M := by
    intro M
    have h1r : ∑ m ∈ Finset.range (M + 1),
        ((M - m + j - 1).choose (j - 1) : ℝ) *
          (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 H m) : ℝ) ≤
        ((M * (L₀ - 1) + 1 : ℕ) : ℝ) * ((sumset M Ω).ncard : ℝ) := by
      exact_mod_cast regseq_sum_choose_le hΩ_sub hΩ_fin (by omega : 1 ≤ L₀) hj1 g hgV hreg M
    refine h1r.trans ?_
    have hM_eq : ((M * (L₀ - 1) + 1 : ℕ) : ℝ) = ((L₀ - 1 : ℕ) : ℝ) * (M : ℝ) + 1 := by
      push_cast; ring
    have hU_eq : (M : ℝ) * U + ε * U / 2 = U * (M : ℝ) + ε * U / 2 := by ring
    dsimp only [u]
    rw [← hM_eq, ← hU_eq]
    exact mul_le_mul_of_nonneg_left (hmb.2.2.2 M) (by positivity)
  have hu_lim : Tendsto (fun M : ℕ ↦ u M / (M : ℝ) ^ (j + d₀)) atTop
      (nhds (((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * U ^ r / latCovolume h Λ₀)) := by
    rw [hjd]
    have hlim := (tendsto_linear_mul_pow_div ((L₀ - 1 : ℕ) : ℝ) 1 U (ε * U / 2) r).mul_const
      (cubeSliceVol h Λ₀ / latCovolume h Λ₀)
    have htarget : ((L₀ - 1 : ℕ) : ℝ) * U ^ r * (cubeSliceVol h Λ₀ / latCovolume h Λ₀) =
        ((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * U ^ r / latCovolume h Λ₀ := by ring
    rw [htarget] at hlim
    refine hlim.congr fun M ↦ ?_
    dsimp only [u]; ring
  obtain ⟨D_max, hD_low⟩ := filtration_orbit_lower_bound hΩ_fin h0 (by omega : 1 ≤ L₀) hex χ P
    hPmin_s hdist hμ
  obtain ⟨m₀, hm₀⟩ := hv_low
  have hlow_H : ∀ m : ℕ, D_max + m₀ ≤ m →
      (N_orb : ℝ) * (μ : ℝ) * v (m - D_max) ≤
        (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 H m) : ℝ) := by
    intro m hm
    have hnat_r : (N_orb : ℝ) * (μ : ℝ) * (yuQuotientPieceDim L₀ Ω P (m - D_max) : ℝ) ≤
        (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 H m) : ℝ) := by
      exact_mod_cast hD_low m (by omega)
    have hmul := mul_le_mul_of_nonneg_left (hm₀ (m - D_max) (by omega))
      (by positivity : (0 : ℝ) ≤ (N_orb : ℝ) * (μ : ℝ))
    linarith
  have hv_lim_scaled : Tendsto (fun m : ℕ ↦ ((N_orb : ℝ) * (μ : ℝ) * v m) / (m : ℝ) ^ d₀)
      atTop (nhds ((N_orb : ℝ) * (μ : ℝ) * C_P)) := by
    simpa only [mul_div_assoc] using hv_lim.const_mul ((N_orb : ℝ) * (μ : ℝ))
  have hres := leading_coeff_le_of_sum_choose_le (c := j) (d := d₀) (D_max := D_max) hj1
    hsum_le_u hu_lim ⟨D_max + m₀, hlow_H⟩ hv_lim_scaled
  rwa [hjd] at hres

private theorem exists_m0_ge_one_and_linear_le {a C : ℝ} (ha : 0 < a) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ C ≤ a * (m₀ : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C / a)
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  have hN' : C / a < ((max 1 N : ℕ) : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_max_right 1 N)
  have hmul := (div_lt_iff₀ ha).mp hN'
  linarith

/-- Specialization of `master_filtration_bound` when `π coordX` is transcendental over `κT`
(`d₀ = dT + 1`, `coordXFactor = m * (L₀ - 1) + 1`). -/
private theorem filtration_bound_transcX
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hU : 0 < U)
    (hr₀ : 0 < Module.finrank ℤ Λ₀)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U)
    (χ : Multiplicative Λ₀ →* kˣ)
    {j : ℕ} (hj1 : 1 ≤ j) (g : Fin j → YuCoordRing k Λ₀)
    (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ (weightedBox h Λ₀ U))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (YuCoordRing k Λ₀) (List.ofFn g))
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    {N_orb μ dT : ℕ} (hjd : j + (dT + 1) = Module.finrank ℤ Λ₀ + 1)
    (hPmin_s : ∀ s : Fin N_orb,
      P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom ∈ (Ideal.ofList
          (List.ofFn g)).minimalPrimes)
    (hdist : Function.Injective fun s : Fin N_orb ↦ P.map (coordTranslate χ
        (-(s.val : ℤ))).toRingHom)
    (hμ : ∀ s : Fin N_orb,
      let p_s := homogenizeIdeal (L₀ := L₀) (Ω := weightedBox h Λ₀ U)
        (P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom)
      let H := homogenizeIdeal (L₀ := L₀) (Ω := weightedBox h Λ₀ U) (Ideal.ofList (List.ofFn g))
      (μ : ℕ∞) ≤ localizedQuotLength p_s H)
    {C K_const : ℝ}
    (hqlow : ∀ m : ℕ, 1 ≤ m → C ≤ (1 - ε) * (m : ℝ) * U →
      ((m * (L₀ - 1) + 1 : ℕ) : ℝ) * (K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT) ≤
        (yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m : ℝ)) :
    let r := Module.finrank ℤ Λ₀
    (N_orb : ℝ) * (μ : ℝ) * (((L₀ - 1 : ℕ) : ℝ) * K_const * ((1 - ε) * U) ^ dT) *
        ((dT + 1).factorial : ℝ) / ((r + 1).factorial : ℝ) ≤
      ((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * U ^ r / latCovolume h Λ₀ := by
  have ha : 0 < (1 - ε) * U := mul_pos (by linarith) hU
  let v : ℕ → ℝ := fun m ↦
    if C ≤ (1 - ε) * (m : ℝ) * U then
      (((L₀ - 1 : ℕ) : ℝ) * (m : ℝ) + 1) * K_const * (((1 - ε) * U) * (m : ℝ) + (-C)) ^ dT
    else 0
  obtain ⟨m₀, hm₀1, hm₀C⟩ := exists_m0_ge_one_and_linear_le (C := C) ha
  have hv_low : ∀ m : ℕ, m₀ ≤ m →
      v m ≤ (yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m : ℝ) := by
    intro m hm'
    have hCm : C ≤ (1 - ε) * (m : ℝ) * U := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
      nlinarith
    have hq := hqlow m (hm₀1.trans hm') hCm
    have hveq : v m = ((m * (L₀ - 1) + 1 : ℕ) : ℝ) *
        (K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT) := by
      simp only [v, hCm, ↓reduceIte]; push_cast; ring
    linarith
  have hv_lim : Tendsto (fun m : ℕ ↦ v m / (m : ℝ) ^ (dT + 1)) atTop
      (nhds (((L₀ - 1 : ℕ) : ℝ) * K_const * ((1 - ε) * U) ^ dT)) := by
    have hlim :=
      (tendsto_linear_mul_pow_div ((L₀ - 1 : ℕ) : ℝ) 1 ((1 - ε) * U) (-C) dT).mul_const K_const
    have htar : ((L₀ - 1 : ℕ) : ℝ) * ((1 - ε) * U) ^ dT * K_const =
        ((L₀ - 1 : ℕ) : ℝ) * K_const * ((1 - ε) * U) ^ dT := by ring
    rw [htar] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm'
    have hCm : C ≤ (1 - ε) * (m : ℝ) * U := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
      nlinarith
    simp only [v, hCm, ↓reduceIte]; ring
  exact master_filtration_bound hδ hh hL₀ hε0 hε1 hr₀ hcov χ hj1 g hgV hreg P
    (N_orb := N_orb) (μ := μ) (d₀ := dT + 1) hjd hPmin_s hdist hμ ⟨m₀, hv_low⟩ hv_lim

/-- Specialization of `master_filtration_bound` when `π coordX` is algebraic over `κT`
(`d₀ = dT`, `coordXFactor = 1`). -/
private theorem filtration_bound_algX
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hU : 0 < U)
    (hr₀ : 0 < Module.finrank ℤ Λ₀)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U)
    (χ : Multiplicative Λ₀ →* kˣ)
    {j : ℕ} (hj1 : 1 ≤ j) (g : Fin j → YuCoordRing k Λ₀)
    (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ (weightedBox h Λ₀ U))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (YuCoordRing k Λ₀) (List.ofFn g))
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    {N_orb μ dT : ℕ} (hjd : j + dT = Module.finrank ℤ Λ₀ + 1)
    (hPmin_s : ∀ s : Fin N_orb,
      P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom ∈ (Ideal.ofList
          (List.ofFn g)).minimalPrimes)
    (hdist : Function.Injective fun s : Fin N_orb ↦ P.map (coordTranslate χ
        (-(s.val : ℤ))).toRingHom)
    (hμ : ∀ s : Fin N_orb,
      let p_s := homogenizeIdeal (L₀ := L₀) (Ω := weightedBox h Λ₀ U)
        (P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom)
      let H := homogenizeIdeal (L₀ := L₀) (Ω := weightedBox h Λ₀ U) (Ideal.ofList (List.ofFn g))
      (μ : ℕ∞) ≤ localizedQuotLength p_s H)
    {C K_const : ℝ}
    (hqlow : ∀ m : ℕ, 1 ≤ m → C ≤ (1 - ε) * (m : ℝ) * U →
      K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT ≤
        (yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m : ℝ)) :
    let r := Module.finrank ℤ Λ₀
    (N_orb : ℝ) * (μ : ℝ) * (K_const * ((1 - ε) * U) ^ dT) *
        (dT.factorial : ℝ) / ((r + 1).factorial : ℝ) ≤
      ((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * U ^ r / latCovolume h Λ₀ := by
  have ha : 0 < (1 - ε) * U := mul_pos (by linarith) hU
  let v : ℕ → ℝ := fun m ↦
    if C ≤ (1 - ε) * (m : ℝ) * U then K_const * (((1 - ε) * U) * (m : ℝ) + (-C)) ^ dT else 0
  obtain ⟨m₀, hm₀1, hm₀C⟩ := exists_m0_ge_one_and_linear_le (C := C) ha
  have hv_low : ∀ m : ℕ, m₀ ≤ m →
      v m ≤ (yuQuotientPieceDim L₀ (weightedBox h Λ₀ U) P m : ℝ) := by
    intro m hm'
    have hCm : C ≤ (1 - ε) * (m : ℝ) * U := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
      nlinarith
    have hq := hqlow m (hm₀1.trans hm') hCm
    have hveq : v m = K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT := by
      simp only [v, hCm, ↓reduceIte]; ring
    linarith
  have hv_lim : Tendsto (fun m : ℕ ↦ v m / (m : ℝ) ^ dT) atTop
      (nhds (K_const * ((1 - ε) * U) ^ dT)) := by
    have hlim := (tendsto_pow_linear_div ((1 - ε) * U) (-C) dT).const_mul K_const
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm'
    have hCm : C ≤ (1 - ε) * (m : ℝ) * U := by
      have : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
      nlinarith
    simp only [v, hCm, ↓reduceIte]; ring
  exact master_filtration_bound hδ hh hL₀ hε0 hε1 hr₀ hcov χ hj1 g hgV hreg P
    (N_orb := N_orb) (μ := μ) (d₀ := dT) hjd hPmin_s hdist hμ ⟨m₀, hv_low⟩ hv_lim

end FiltrationAndLimits

section MultiplicityEstimate

variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

omit [CharZero k] in
private theorem det_translate_ne_zero (χ : Multiplicative Λ₀ →* kˣ)
    (P : Ideal (YuCoordRing k Λ₀)) {t : ℕ}
    (D : Fin t → Derivation k (YuCoordRing k Λ₀) (YuCoordRing k Λ₀))
    (a : Fin t → YuCoordRing k Λ₀) (s : ℤ)
    (hcomm : ∀ i y, coordTranslate χ s (D i y) = D i (coordTranslate χ s y))
    (hdet0 : Matrix.det (fun u i : Fin t ↦ Ideal.Quotient.mk P (D i (a u))) ≠ 0) :
    Matrix.det (fun u i : Fin t ↦ Ideal.Quotient.mk (P.map (coordTranslate χ s).toRingHom)
      (D i (coordTranslate χ s (a u)))) ≠ 0 := by
  intro hdet_s
  let B := YuCoordRing k Λ₀
  let τ := coordTranslate χ s
  let P_s := P.map τ.toRingHom
  let ψ : (B ⧸ P_s) →+* (B ⧸ P) :=
    Ideal.Quotient.lift P_s ((Ideal.Quotient.mk P).comp τ.symm.toRingHom) (fun x hx ↦ by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      have hmem := Ideal.mem_map_of_mem τ.symm.toRingHom hx
      rw [Ideal.map_map] at hmem
      have hcomp : τ.symm.toRingHom.comp τ.toRingHom = RingHom.id B :=
        RingHom.ext fun y ↦ τ.symm_apply_apply y
      rwa [hcomp, Ideal.map_id] at hmem)
  have hmap := congrArg ψ hdet_s
  rw [map_zero] at hmap
  let M_s : Matrix (Fin t) (Fin t) (B ⧸ P_s) :=
    Matrix.of fun u i ↦ Ideal.Quotient.mk P_s (D i (τ (a u)))
  have hmap_det : ψ M_s.det = (M_s.map ψ).det := ψ.map_det M_s
  have hmat : M_s.map ψ = Matrix.of (fun u i : Fin t ↦ Ideal.Quotient.mk P (D i (a u))) := by
    ext u i
    change Ideal.Quotient.mk P (τ.symm (D i (τ (a u)))) = _
    rw [← hcomm i (a u), τ.symm_apply_apply]; rfl
  exact hdet0 (by
    change (Matrix.of (fun u i : Fin t ↦ Ideal.Quotient.mk P (D i (a u)))).det = 0
    rw [← hmat, ← hmap_det]
    exact hmap)

private theorem yu_multiplicity_dichotomyA
    {m : ℕ} (hm : m + 1 = Module.finrank ℤ Λ₀)
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {U ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hU_pos : 0 < U)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U)
    (c : Λ₀) (χ : Multiplicative Λ₀ →* kˣ) (w : Fin m → (Λ₀ →+ k))
    (hw_c : ∀ i, w i c = 0)
    (hw_det : ∃ x : Fin m → Λ₀, Matrix.det (fun i j : Fin m ↦ w i (x j)) ≠ 0)
    {S' T' j : ℕ} (hj1 : 1 ≤ j) (g : Fin j → YuCoordRing k Λ₀)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ (weightedBox h Λ₀ U))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (YuCoordRing k Λ₀) (List.ofFn g))
    (hjd : j + (Algebra.trdeg k P.ResidueField).toNat = Module.finrank ℤ Λ₀ + 1)
    (hPmin_s : ∀ s : ℕ, s ≤ S' →
      P.map (coordTranslate χ (-(s : ℤ))).toRingHom ∈ (Ideal.ofList (List.ofFn g)).minimalPrimes)
    (hvan_Ps : ∀ s : ℕ, s ≤ S' → ∀ (i : Fin j) (α : Fin (m + 1) → ℕ),
      (∑ u, α u) ≤ (j - i.val) * T' →
      iterDeriv (yuDerivs w) α (g i) ∈ P.map (coordTranslate χ (-(s : ℤ))).toRingHom)
    (hctrans : Transcendental k (((IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P)
      P.ResidueField).comp (Ideal.Quotient.mkₐ k P)) (coordExp c))) :
    let r := Module.finrank ℤ Λ₀
    (∃ dT : ℕ, 1 ≤ dT ∧ dT ≤ r - 1 ∧
      ((r - dT).factorial : ℝ) * (T' : ℝ) ^ (r - dT) * (1 - ε) ^ dT * (δ / 2) ^ (r - dT) ≤
        ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) * U ^ (r - dT)) ∨
    (∃ dT : ℕ, 1 ≤ dT ∧ dT ≤ r ∧
      ((S' + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) * (T' : ℝ) ^ (r + 1 - dT) *
          (1 - ε) ^ dT * (δ / 2) ^ (r - dT) ≤
        ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
          ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT)) := by
  classical
  have hhpos : ∀ i, 0 < h i := fun i ↦ lt_of_lt_of_le hδ (hh i)
  set r := Module.finrank ℤ Λ₀
  have hr₀ : 0 < r := by omega
  set Ω := weightedBox h Λ₀ U
  have h0 : (0 : Fin n → ℤ) ∈ Ω := zero_mem_weightedBox hU_pos.le
  have hex := iSup_yuDegOneSubmodule_pow_eq_top_of_hcov (k := k) hδ hh hL₀ hε0 hε1 hr₀ hcov
  let B := YuCoordRing k Λ₀
  let κ := P.ResidueField
  let π : B →ₐ[k] κ := (IsScalarTower.toAlgHom k (B ⧸ P) κ).comp (Ideal.Quotient.mkₐ k P)
  let κT : IntermediateField k κ :=
    IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦ π (coordExp x))
  have hπ_eq : ∀ f : B, π f = algebraMap B κ f := fun f ↦ by
    dsimp only [π, B, κ]; exact Ideal.algebraMap_quotient_residueField_mk P f
  have hκT_eq : κT = IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
      algebraMap B κ (coordExp x)) := by simp only [κT, hπ_eq]
  set d₀ := (Algebra.trdeg k κ).toNat
  set dT := (Algebra.trdeg k κT).toNat
  have hD_indep := linearIndependent_yuDerivs_resField w hw_det P
  have hD_c0 : ∀ i : Fin (m + 1), yuDerivs w i (coordExp c) = 0 := fun i ↦
    Fin.cases (coordDerivX_coordExp c)
      (fun i' ↦ by simp [yuDerivs_succ, coordDerivWeight_coordExp, hw_c i']) i
  have hsplit := trdeg_split_coordX P
  have hV_pos : 0 < latCovolume h Λ₀ := latCovolume_pos hhpos Λ₀
  have hC_pos : 0 < cubeSliceVol h Λ₀ := cubeSliceVol_pos hhpos Λ₀
  have hL₀_pos : (0 : ℝ) < ((L₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L₀ - 1)
  have hfact_r1 : (0 : ℝ) < ((r + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd0_pos : 1 ≤ d₀ := by
    have h1 : (1 : Cardinal) ≤ Algebra.trdeg k κ := by
      have hli : AlgebraicIndependent k (fun _ : Unit ↦ π (coordExp c)) :=
        algebraicIndependent_unique_type_iff.mpr hctrans
      simpa using hli.lift_cardinalMk_le_trdeg
    have hfin : Algebra.trdeg k κ < Cardinal.aleph0 := hsplit.1
    have hne : (Algebra.trdeg k κ).toNat ≠ 0 := fun h0 ↦ by
      have htr0 : Algebra.trdeg k κ = 0 :=
        (Cardinal.toNat_eq_zero.mp h0).resolve_right (not_le_of_gt hfin)
      rw [htr0] at h1; exact not_lt_of_ge h1 zero_lt_one
    omega
  have hdT_pos : 1 ≤ dT := by
    have htrT_fin : Algebra.trdeg k κT < Cardinal.aleph0 := by
      have hadd := trdeg_add_eq k κT (A := κ)
      exact lt_of_le_of_lt (hadd ▸ le_self_add) hsplit.1
    have h1 : (1 : Cardinal) ≤ Algebra.trdeg k κT := by
      have hct : Transcendental k (⟨π (coordExp c),
          IntermediateField.subset_adjoin k _ ⟨c, rfl⟩⟩ : κT) := by
        rintro ⟨p, hp0, hp⟩
        exact hctrans ⟨p, hp0, by
          have h1 := congrArg (IntermediateField.val κT) hp
          rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
          exact h1⟩
      have hli : AlgebraicIndependent k (fun _ : Unit ↦
          (⟨π (coordExp c), IntermediateField.subset_adjoin k _ ⟨c, rfl⟩⟩ : κT)) :=
        algebraicIndependent_unique_type_iff.mpr hct
      simpa using hli.lift_cardinalMk_le_trdeg
    have hne : dT ≠ 0 := fun h0 ↦ by
      have htr0 : Algebra.trdeg k κT = 0 :=
        (Cardinal.toNat_eq_zero.mp h0).resolve_right (not_le_of_gt htrT_fin)
      rw [htr0] at h1; exact not_lt_of_ge h1 zero_lt_one
    omega
  have hrank := jacobian_rank_ge_of_derivs (P := P) (yuDerivs w) hD_indep (δ := 1) le_rfl
    (fun _ ↦ ⟨coordExp c, hD_c0, hctrans⟩)
  have hj_le_rank : j ≤ Module.finrank κ (Submodule.span κ (Set.range fun f : P ↦
      fun i : Fin (m + 1) ↦ π (yuDerivs w i f.val))) := by
    have : m + 1 - (d₀ - 1) = j := by omega
    exact this ▸ hrank
  obtain ⟨a, σ, haP, hdetP⟩ := exists_jacobian_submatrix P (yuDerivs w) hj_le_rank
  let m_ord : Fin j → ℕ := fun i ↦ (j - i.val) * T' + 1
  have hμ_s : ∀ s : ℕ, s ≤ S' →
      let p_s := homogenizeIdeal (L₀ := L₀) (Ω := Ω)
        (P.map (coordTranslate χ (-(s : ℤ))).toRingHom)
      let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
      ((j.factorial * T' ^ j : ℕ) : ℕ∞) ≤ localizedQuotLength p_s H := by
    intro s hs
    set τ := coordTranslate χ (-(s : ℤ))
    set P_s := P.map τ.toRingHom
    have hvan_sub : ∀ i : Fin j, ∀ α : Fin j → ℕ, (∑ u, α u) < m_ord i →
        iterDeriv (fun u ↦ yuDerivs w (σ u)) α (g i) ∈ P_s := by
      intro i α hα
      obtain ⟨β, hβsum, hβeq⟩ :=
        iterDeriv_comp_embedding (yuDerivs w) (yuDerivs_comm w) σ α (g i)
      rw [hβeq]
      exact hvan_Ps s hs i β (by dsimp only [m_ord] at hα; omega)
    have hdet_s := det_translate_ne_zero χ P (fun u ↦ yuDerivs w (σ u)) a (-(s : ℤ))
      (fun u y ↦ coordTranslate_comm_yuDerivs w χ (-(s : ℤ)) (σ u) y) hdetP
    have hlen := length_homogenizeIdeal_ge_prod (by omega : 1 ≤ L₀) h0 hex g hgV m_ord
      (fun _ ↦ Nat.succ_pos _) P_s (fun u ↦ yuDerivs w (σ u))
      (fun u ↦ yuDerivs_mapsTo_degOne w L₀ Ω (σ u)) hvan_sub
      (fun u ↦ τ (a u)) (fun u ↦ Ideal.mem_map_of_mem _ (haP u)) hdet_s
    exact le_trans (Nat.cast_le.mpr (factorial_mul_pow_le_prod_succ j T')) hlen
  obtain ⟨hdT_le, C, hC0, hqlow⟩ :=
    exists_quotientPiece_lower_bound_transc hδ hh (by omega : 1 ≤ L₀) hε0 hε1 hr₀ hcov P
  change dT ≤ r at hdT_le
  let K_const : ℝ := (cubeSliceVol h Λ₀ / latCovolume h Λ₀) * (δ / 2) ^ (r - dT)
  rcases hsplit.2 with ⟨htransX, hd0_eq⟩ | ⟨halgX, hd0_eq, hpolX⟩
  · left
    change d₀ = dT + 1 at hd0_eq
    have hj_eq : j = r - dT := by omega
    have hdT_lt : dT ≤ r - 1 := by omega
    have htransX' : Transcendental
        (IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
          algebraMap (YuCoordRing k Λ₀) P.ResidueField (coordExp x)))
        (algebraMap (YuCoordRing k Λ₀) P.ResidueField coordX) := by
      rw [← hκT_eq, ← hπ_eq]; exact htransX
    have hqlow' : ∀ m : ℕ, 1 ≤ m → C ≤ (1 - ε) * (m : ℝ) * U →
        ((m * (L₀ - 1) + 1 : ℕ) : ℝ) * (K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT) ≤
          (yuQuotientPieceDim L₀ Ω P m : ℝ) := by
      intro m hm1 hCm
      have hq := hqlow m hm1 hCm
      rw [coordXFactor_of_transc htransX' m] at hq
      have hrew : ((m * (L₀ - 1) + 1 : ℕ) : ℝ) *
          (K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT) =
          ((m * (L₀ - 1) + 1 : ℕ) : ℝ) *
            ((cubeSliceVol h Λ₀ / latCovolume h Λ₀) * ((1 - ε) * (m : ℝ) * U - C) ^ dT *
              (δ / 2) ^ (r - dT)) := by
        dsimp only [K_const]; ring
      linarith
    have hbound := filtration_bound_transcX hδ hh hL₀ hε0 hε1 hU_pos hr₀ hcov χ hj1 g hgV
      hreg P (N_orb := 1) (μ := j.factorial * T' ^ j) (dT := dT) (hd0_eq ▸ hjd)
      (fun s ↦ hPmin_s s.val (by omega)) (fun s₁ s₂ _ ↦ Subsingleton.elim s₁ s₂)
      (fun s ↦ hμ_s s.val (by omega)) hqlow'
    refine ⟨dT, hdT_pos, hdT_lt, ?_⟩
    rw [hj_eq] at hbound
    push_cast at hbound
    have hfac_dT : (0 : ℝ) < ((dT + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hU_split : U ^ r = U ^ dT * U ^ (r - dT) := by
      rw [← pow_add, Nat.add_sub_of_le hdT_le]
    rw [hU_split, mul_pow] at hbound
    dsimp only [K_const] at hbound
    have hU_dT : (0 : ℝ) < U ^ dT := pow_pos hU_pos dT
    have hbound' : (((r - dT).factorial : ℝ) * (T' : ℝ) ^ (r - dT) * (1 - ε) ^ dT *
          (δ / 2) ^ (r - dT)) *
        (((L₀ - 1 : ℕ) : ℝ) * U ^ dT * ((dT + 1).factorial : ℝ) * cubeSliceVol h Λ₀ /
          (((r + 1).factorial : ℝ) * latCovolume h Λ₀)) ≤
        (((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) * U ^ (r - dT)) *
        (((L₀ - 1 : ℕ) : ℝ) * U ^ dT * ((dT + 1).factorial : ℝ) * cubeSliceVol h Λ₀ /
          (((r + 1).factorial : ℝ) * latCovolume h Λ₀)) := by
      have hL : (((r - dT).factorial : ℝ) * (T' : ℝ) ^ (r - dT) * (1 - ε) ^ dT *
            (δ / 2) ^ (r - dT)) *
          (((L₀ - 1 : ℕ) : ℝ) * U ^ dT * ((dT + 1).factorial : ℝ) * cubeSliceVol h Λ₀ /
            (((r + 1).factorial : ℝ) * latCovolume h Λ₀)) =
          1 * (((r - dT).factorial : ℝ) * (T' : ℝ) ^ (r - dT)) *
            (((L₀ - 1 : ℕ) : ℝ) * ((cubeSliceVol h Λ₀ / latCovolume h Λ₀) * (δ / 2) ^ (r - dT)) *
              ((1 - ε) ^ dT * U ^ dT)) * ((dT + 1).factorial : ℝ) /
            ((r + 1).factorial : ℝ) := by
        field_simp
      have hR : (((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) * U ^ (r - dT)) *
          (((L₀ - 1 : ℕ) : ℝ) * U ^ dT * ((dT + 1).factorial : ℝ) * cubeSliceVol h Λ₀ /
            (((r + 1).factorial : ℝ) * latCovolume h Λ₀)) =
          ((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * (U ^ dT * U ^ (r - dT)) /
            latCovolume h Λ₀ := by
        field_simp
      rw [hL, hR]; exact hbound
    exact le_of_mul_le_mul_right hbound' (by positivity)
  · right
    change d₀ = dT at hd0_eq
    have hj_eq : j = r + 1 - dT := by omega
    have hdist : Function.Injective fun s : Fin (S' + 1) ↦
        P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom := by
      intro s₁ s₂ heq
      by_contra hne
      exact translates_pairwise_ne_of_isAlgebraic_coordX χ hpolX (-(s₁.val : ℤ)) (-(s₂.val : ℤ))
        (by intro h; exact hne (Fin.ext (by omega))) heq
    have halgX' : IsAlgebraic
        (IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
          algebraMap (YuCoordRing k Λ₀) P.ResidueField (coordExp x)))
        (algebraMap (YuCoordRing k Λ₀) P.ResidueField coordX) := by
      rw [← hκT_eq, ← hπ_eq]; exact halgX
    have hqlow' : ∀ m : ℕ, 1 ≤ m → C ≤ (1 - ε) * (m : ℝ) * U →
        K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT ≤ (yuQuotientPieceDim L₀ Ω P m : ℝ) := by
      intro m hm1 hCm
      have hq := hqlow m hm1 hCm
      rw [coordXFactor_of_alg halgX' m] at hq
      have hrew : K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT =
          ((1 : ℕ) : ℝ) * ((cubeSliceVol h Λ₀ / latCovolume h Λ₀) *
            ((1 - ε) * (m : ℝ) * U - C) ^ dT * (δ / 2) ^ (r - dT)) := by
        dsimp only [K_const]; push_cast; ring
      linarith
    have hbound := filtration_bound_algX hδ hh hL₀ hε0 hε1 hU_pos hr₀ hcov χ hj1 g hgV
      hreg P (N_orb := S' + 1) (μ := j.factorial * T' ^ j) (dT := dT) (hd0_eq ▸ hjd)
      (fun s ↦ hPmin_s s.val (Nat.lt_succ_iff.mp s.isLt)) hdist
      (fun s ↦ hμ_s s.val (Nat.lt_succ_iff.mp s.isLt)) hqlow'
    refine ⟨dT, hdT_pos, hdT_le, ?_⟩
    rw [hj_eq] at hbound
    push_cast at hbound
    have hfac_dT : (0 : ℝ) < (dT.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hU_split : U ^ r = U ^ dT * U ^ (r - dT) := by
      rw [← pow_add, Nat.add_sub_of_le hdT_le]
    rw [hU_split, mul_pow] at hbound
    dsimp only [K_const] at hbound
    have hU_dT : (0 : ℝ) < U ^ dT := pow_pos hU_pos dT
    have hbound' : (((S' + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) *
          (T' : ℝ) ^ (r + 1 - dT) * (1 - ε) ^ dT * (δ / 2) ^ (r - dT)) *
        (U ^ dT * (dT.factorial : ℝ) * cubeSliceVol h Λ₀ /
          (((r + 1).factorial : ℝ) * latCovolume h Λ₀)) ≤
        (((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
          ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT)) *
        (U ^ dT * (dT.factorial : ℝ) * cubeSliceVol h Λ₀ /
          (((r + 1).factorial : ℝ) * latCovolume h Λ₀)) := by
      have hL : (((S' + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) *
            (T' : ℝ) ^ (r + 1 - dT) * (1 - ε) ^ dT * (δ / 2) ^ (r - dT)) *
          (U ^ dT * (dT.factorial : ℝ) * cubeSliceVol h Λ₀ /
            (((r + 1).factorial : ℝ) * latCovolume h Λ₀)) =
          ((S' : ℝ) + 1) * (((r + 1 - dT).factorial : ℝ) * (T' : ℝ) ^ (r + 1 - dT)) *
            ((cubeSliceVol h Λ₀ / latCovolume h Λ₀) * (δ / 2) ^ (r - dT) *
              ((1 - ε) ^ dT * U ^ dT)) *
            (dT.factorial : ℝ) / ((r + 1).factorial : ℝ) := by
        push_cast; field_simp
      have hR : (((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
            ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT)) *
          (U ^ dT * (dT.factorial : ℝ) * cubeSliceVol h Λ₀ /
            (((r + 1).factorial : ℝ) * latCovolume h Λ₀)) =
          ((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * (U ^ dT * U ^ (r - dT)) /
            latCovolume h Λ₀ := by
        field_simp
      rw [hL, hR]; exact hbound
    exact le_of_mul_le_mul_right hbound' (by positivity)

private theorem yu_multiplicity_dichotomyB
    {m : ℕ} (hm : m + 1 = Module.finrank ℤ Λ₀)
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {U ε A : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hA : 0 < A)
    (hU_pos : 0 < U)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U)
    (c : Λ₀) (hc0 : c ≠ 0)
    (hopt : ∀ K : Submodule ℤ (Fin n → ℤ), K ≤ Λ₀ → c.val ∈ K →
      A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K) * latCovolume h Λ₀ ≤ latCovolume h K)
    (χ : Multiplicative Λ₀ →* kˣ)
    (hχ_inf : ∀ s : ℤ, s ≠ 0 → χ (Multiplicative.ofAdd c) ^ s ≠ 1)
    (w : Fin m → (Λ₀ →+ k)) (hw_c : ∀ i, w i c = 0)
    (hw_det : ∃ x : Fin m → Λ₀, Matrix.det (fun i j : Fin m ↦ w i (x j)) ≠ 0)
    {S' T' j : ℕ} (hj1 : 1 ≤ j) (g : Fin j → YuCoordRing k Λ₀)
    (P : Ideal (YuCoordRing k Λ₀)) [P.IsPrime]
    (hgV : ∀ i, g i ∈ yuDegOneSubmodule k Λ₀ L₀ (weightedBox h Λ₀ U))
    (hreg : RingTheory.Sequence.IsWeaklyRegular (YuCoordRing k Λ₀) (List.ofFn g))
    (hjd : j + (Algebra.trdeg k P.ResidueField).toNat = Module.finrank ℤ Λ₀ + 1)
    (hPmin_s : ∀ s : ℕ, s ≤ S' →
      P.map (coordTranslate χ (-(s : ℤ))).toRingHom ∈ (Ideal.ofList (List.ofFn g)).minimalPrimes)
    (hvan_Ps : ∀ s : ℕ, s ≤ S' → ∀ (i : Fin j) (α : Fin (m + 1) → ℕ),
      (∑ u, α u) ≤ (j - i.val) * T' →
      iterDeriv (yuDerivs w) α (g i) ∈ P.map (coordTranslate χ (-(s : ℤ))).toRingHom)
    (hcalg : IsAlgebraic k (((IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P)
      P.ResidueField).comp (Ideal.Quotient.mkₐ k P)) (coordExp c))) :
    let r := Module.finrank ℤ Λ₀
    (∃ r' dT : ℕ, r' ≤ r - 1 ∧ dT ≤ r' ∧
      ((r - dT - 1).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) * (T' : ℝ) ^ (r - dT - 1) *
          (1 - ε) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT ≤
        ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) *
          cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) ∨
    (∃ r' dT : ℕ, r' ≤ r - 1 ∧ dT ≤ r' ∧
      ((r - dT).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) * (T' : ℝ) ^ (r - dT) *
          (1 - ε) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT ≤
        ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) * ((L₀ - 1 : ℕ) : ℝ) *
          cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) := by
  classical
  have hhpos : ∀ i, 0 < h i := fun i ↦ lt_of_lt_of_le hδ (hh i)
  set r := Module.finrank ℤ Λ₀
  have hr₀ : 0 < r := by omega
  set Ω := weightedBox h Λ₀ U
  have h0 : (0 : Fin n → ℤ) ∈ Ω := zero_mem_weightedBox hU_pos.le
  have hex := iSup_yuDegOneSubmodule_pow_eq_top_of_hcov (k := k) hδ hh hL₀ hε0 hε1 hr₀ hcov
  let B := YuCoordRing k Λ₀
  let κ := P.ResidueField
  let π : B →ₐ[k] κ := (IsScalarTower.toAlgHom k (B ⧸ P) κ).comp (Ideal.Quotient.mkₐ k P)
  let κT : IntermediateField k κ :=
    IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦ π (coordExp x))
  have hπ_eq : ∀ f : B, π f = algebraMap B κ f := fun f ↦ by
    dsimp only [π, B, κ]; exact Ideal.algebraMap_quotient_residueField_mk P f
  have hκT_eq : κT = IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
      algebraMap B κ (coordExp x)) := by simp only [κT, hπ_eq]
  set d₀ := (Algebra.trdeg k κ).toNat
  set dT := (Algebra.trdeg k κT).toNat
  have hD_indep := linearIndependent_yuDerivs_resField w hw_det P
  have hD_c0 : ∀ i : Fin (m + 1), yuDerivs w i (coordExp c) = 0 := fun i ↦
    Fin.cases (coordDerivX_coordExp c)
      (fun i' ↦ by simp [yuDerivs_succ, coordDerivWeight_coordExp, hw_c i']) i
  have hsplit := trdeg_split_coordX P
  have hV_pos : 0 < latCovolume h Λ₀ := latCovolume_pos hhpos Λ₀
  have hL₀_pos : (0 : ℝ) < ((L₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L₀ - 1)
  have hfact_r1 : (0 : ℝ) < ((r + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  let f_min : Polynomial k := minpoly k (π (coordExp c))
  have hf_irred : Irreducible f_min := minpoly.irreducible (isAlgebraic_iff_isIntegral.mp hcalg)
  have hf_sep : f_min.Separable := hf_irred.separable
  let a_last : B := Polynomial.aeval (coordExp c) f_min
  have ha_last_P : a_last ∈ P := by
    have h0 : π a_last = 0 := by
      dsimp only [a_last]; rw [← Polynomial.aeval_algHom_apply]
      exact minpoly.aeval k (π (coordExp c))
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ P) κ)).mp h0)
  have hDa_last : ∀ i : Fin (m + 1), yuDerivs w i a_last = 0 := fun i ↦ by
    dsimp only [a_last]; rw [deriv_aeval, hD_c0 i, mul_zero]
  have hci0 : ∃ i₀ : Fin n, c.val i₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hc0 (Subtype.ext (funext hall))
  obtain ⟨i₀, hi₀⟩ := hci0
  let w_c : Λ₀ →+ k :=
    { toFun := fun x ↦ (x.val i₀ : k)
      map_zero' := by simp
      map_add' := fun x y ↦ by simp }
  let D_extra : Derivation k B B := coordDerivWeight w_c
  have hDextra_last : D_extra a_last ∉ P := by
    intro hmem
    have h0 : π (D_extra a_last) = 0 := by
      change algebraMap (B ⧸ P) κ (Ideal.Quotient.mk P (D_extra a_last)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    have hcalc : π (D_extra a_last) =
        Polynomial.aeval (π (coordExp c)) f_min.derivative *
          (algebraMap k κ (w_c c) * π (coordExp c)) := by
      dsimp only [a_last, D_extra]
      rw [deriv_aeval, coordDerivWeight_coordExp, map_mul, map_smul, Algebra.smul_def,
        ← Polynomial.aeval_algHom_apply]
    rw [hcalc] at h0
    have hderiv_ne : Polynomial.aeval (π (coordExp c)) f_min.derivative ≠ 0 := by
      rcases hf_sep with ⟨u, v, huv⟩
      have hev := congrArg (Polynomial.aeval (π (coordExp c))) huv
      dsimp only [f_min] at hev
      simp only [map_add, map_mul, map_one, minpoly.aeval, mul_zero, zero_add] at hev
      intro hd0; rw [hd0, mul_zero] at hev; exact zero_ne_one hev
    have hwc_ne : algebraMap k κ (w_c c) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap k κ).injective).mpr (by
        change (c.val i₀ : k) ≠ 0; exact_mod_cast hi₀)
    have hexp_ne : π (coordExp c) ≠ 0 :=
      ((isUnit_coordExp (k := k) c).map π.toRingHom).ne_zero
    exact mul_ne_zero hderiv_ne (mul_ne_zero hwc_ne hexp_ne) h0
  set t := j - 1
  have hj_succ : j = t + 1 := by omega
  have hrank := jacobian_rank_ge_of_derivs (P := P) (yuDerivs w) hD_indep (δ := 0) (by omega)
    (fun h ↦ by omega)
  have ht_le_rank : t ≤ Module.finrank κ (Submodule.span κ (Set.range fun f : P ↦
      fun i : Fin (m + 1) ↦ π (yuDerivs w i f.val))) := by
    have : m + 1 - (d₀ - 0) = t := by omega
    exact this ▸ hrank
  obtain ⟨a_sub, σ, ha_subP, hdetP⟩ := exists_jacobian_submatrix P (yuDerivs w) ht_le_rank
  let a_full : Fin (t + 1) → B := Fin.snoc a_sub a_last
  have ha_fullP : ∀ u, a_full u ∈ P := fun u ↦
    Fin.lastCases (by simpa [a_full] using ha_last_P)
      (fun i ↦ by simpa [a_full] using ha_subP i) u
  have hdist : Function.Injective fun s : Fin (S' + 1) ↦
      P.map (coordTranslate χ (-(s.val : ℤ))).toRingHom := by
    intro s₁ s₂ heq
    by_contra hne
    exact translates_pairwise_ne_of_isAlgebraic_coordExp χ hχ_inf hcalg (-(s₁.val : ℤ))
      (-(s₂.val : ℤ)) (by intro h; exact hne (Fin.ext (by omega))) heq
  have hμ_s : ∀ s : ℕ, s ≤ S' →
      let p_s := homogenizeIdeal (L₀ := L₀) (Ω := Ω)
        (P.map (coordTranslate χ (-(s : ℤ))).toRingHom)
      let H := homogenizeIdeal (L₀ := L₀) (Ω := Ω) (Ideal.ofList (List.ofFn g))
      ((t.factorial * T' ^ t : ℕ) : ℕ∞) ≤ localizedQuotLength p_s H := by
    intro s hs
    set τ := coordTranslate χ (-(s : ℤ))
    set P_s := P.map τ.toRingHom
    let g_t : Fin (t + 1) → B := fun i ↦ g (Fin.cast hj_succ.symm i)
    let m_ord : Fin (t + 1) → ℕ := fun i ↦ (t + 1 - i.val) * T' + 1
    have hm0 : ∀ i : Fin (t + 1), m_ord i ≤ m_ord 0 := fun i ↦ by
      dsimp only [m_ord]; simp only [Fin.val_zero, Nat.sub_zero]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right T' (Nat.sub_le _ _)) 1
    have hvan_sub : ∀ i : Fin (t + 1), ∀ α : Fin t → ℕ, (∑ u, α u) < m_ord i →
        iterDeriv (fun u ↦ yuDerivs w (σ u)) α (g_t i) ∈ P_s := by
      intro i α hα
      obtain ⟨β, hβsum, hβeq⟩ :=
        iterDeriv_comp_embedding (yuDerivs w) (yuDerivs_comm w) σ α (g_t i)
      rw [hβeq]
      have hsub : t + 1 - i.val = j - i.val := by rw [hj_succ]
      exact hvan_Ps s hs (Fin.cast hj_succ.symm i) β (by
        dsimp only [m_ord] at hα; rw [hsub] at hα; simp only [Fin.val_cast]; omega)
    have hdet_s := det_translate_ne_zero χ P (fun u ↦ yuDerivs w (σ u)) a_sub (-(s : ℤ))
      (fun u y ↦ coordTranslate_comm_yuDerivs w χ (-(s : ℤ)) (σ u) y) hdetP
    have hDa_last_s : ∀ i : Fin t, yuDerivs w (σ i) (τ (a_full (Fin.last t))) = 0 := fun i ↦ by
      simp only [a_full, Fin.snoc_last]
      rw [← coordTranslate_comm_yuDerivs w χ (-(s : ℤ)) (σ i), hDa_last, map_zero]
    have hDextra_s : D_extra (τ (a_full (Fin.last t))) ∉ P_s := by
      simp only [a_full, Fin.snoc_last]
      rw [← coordTranslate_comm_coordDerivWeight χ (-(s : ℤ)) w_c]
      intro hmem
      have hback := Ideal.mem_map_of_mem τ.symm.toRingHom hmem
      rw [Ideal.map_map] at hback
      have hcomp : τ.symm.toRingHom.comp τ.toRingHom = RingHom.id B :=
        RingHom.ext fun y ↦ τ.symm_apply_apply y
      rw [hcomp, Ideal.map_id] at hback
      have hinv : τ.symm (τ (D_extra a_last)) = D_extra a_last := τ.symm_apply_apply _
      exact hDextra_last (hinv ▸ hback)
    have hofFn_eq : List.ofFn g_t = List.ofFn g := by
      apply List.ext_getElem
      · simp [hj_succ]
      · intro i h1 h2; rw [List.getElem_ofFn, List.getElem_ofFn]; rfl
    have hlen := length_homogenizeIdeal_ge_prod_weighted (by omega : 1 ≤ L₀) h0 hex g_t
      (fun i ↦ hgV _) m_ord (fun _ ↦ Nat.succ_pos _) hm0 P_s
      (fun u ↦ yuDerivs w (σ u)) (fun u ↦ yuDerivs_mapsTo_degOne w L₀ Ω (σ u))
      D_extra (coordDerivWeight_mapsTo_degOne w_c L₀ Ω) hvan_sub
      (fun u ↦ τ (a_full u)) (fun u ↦ Ideal.mem_map_of_mem _ (ha_fullP u))
      hDa_last_s hDextra_s
      (by dsimp only [P_s, τ, a_full]; simpa only [Fin.snoc_castSucc] using hdet_s)
    rw [hofFn_eq] at hlen
    have hprod : t.factorial * T' ^ t ≤ ∏ i : Fin t, m_ord i.succ := by
      have hsub : ∀ i : Fin t, m_ord i.succ = (t - i.val) * T' + 1 := fun i ↦ by
        dsimp only [m_ord]; simp [Nat.succ_sub_succ]
      simp_rw [hsub]
      exact factorial_mul_pow_le_prod_succ t T'
    exact le_trans (Nat.cast_le.mpr hprod) hlen
  obtain ⟨r', hr'_le, hdT_le_r', C, hC0, hqlow⟩ :=
    exists_quotientPiece_lower_bound_alg hδ hh (by omega : 1 ≤ L₀) hε0 hε1 hA hr₀ hcov c hc0
      hopt P hcalg
  change dT ≤ r' at hdT_le_r'
  have hdT_le_r : dT ≤ r := le_trans hdT_le_r' (by omega)
  let K_const : ℝ := (2 : ℝ) ^ dT * (A / (max 1 r' : ℝ)) ^ dT
  rcases hsplit.2 with ⟨htransX, hd0_eq⟩ | ⟨halgX, hd0_eq, _⟩
  · left
    change d₀ = dT + 1 at hd0_eq
    have ht_eq : t = r - dT - 1 := by omega
    have htransX' : Transcendental
        (IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
          algebraMap (YuCoordRing k Λ₀) P.ResidueField (coordExp x)))
        (algebraMap (YuCoordRing k Λ₀) P.ResidueField coordX) := by
      rw [← hκT_eq, ← hπ_eq]; exact htransX
    have hqlow' : ∀ m : ℕ, 1 ≤ m → C ≤ (1 - ε) * (m : ℝ) * U →
        ((m * (L₀ - 1) + 1 : ℕ) : ℝ) * (K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT) ≤
          (yuQuotientPieceDim L₀ Ω P m : ℝ) := by
      intro m hm1 hCm
      have hq := hqlow m hm1 hCm
      rw [coordXFactor_of_transc htransX' m] at hq
      have hrew : ((m * (L₀ - 1) + 1 : ℕ) : ℝ) *
          (K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT) =
          ((m * (L₀ - 1) + 1 : ℕ) : ℝ) *
            ((2 : ℝ) ^ dT * ((1 - ε) * (m : ℝ) * U - C) ^ dT *
              (A / (max 1 r' : ℝ)) ^ dT) := by
        dsimp only [K_const]; ring
      linarith
    have hbound := filtration_bound_transcX hδ hh hL₀ hε0 hε1 hU_pos hr₀ hcov χ hj1 g hgV
      hreg P (N_orb := S' + 1) (μ := t.factorial * T' ^ t) (dT := dT) (hd0_eq ▸ hjd)
      (fun s ↦ hPmin_s s.val (Nat.lt_succ_iff.mp s.isLt)) hdist
      (fun s ↦ hμ_s s.val (Nat.lt_succ_iff.mp s.isLt)) hqlow'
    refine ⟨r', dT, hr'_le, hdT_le_r', ?_⟩
    rw [ht_eq] at hbound
    push_cast at hbound
    have hfac_dT : (0 : ℝ) < ((dT + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hU_split : U ^ r = U ^ dT * U ^ (r - dT) := by
      rw [← pow_add, Nat.add_sub_of_le hdT_le_r]
    rw [hU_split, mul_pow] at hbound
    dsimp only [K_const] at hbound
    have hU_dT : (0 : ℝ) < U ^ dT := pow_pos hU_pos dT
    have hbound' : (((r - dT - 1).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) *
          (T' : ℝ) ^ (r - dT - 1) * (1 - ε) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT) *
        (((L₀ - 1 : ℕ) : ℝ) * U ^ dT * ((dT + 1).factorial : ℝ) / ((r + 1).factorial : ℝ)) ≤
        (((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) *
          cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) *
        (((L₀ - 1 : ℕ) : ℝ) * U ^ dT * ((dT + 1).factorial : ℝ) / ((r + 1).factorial : ℝ)) := by
      have hL : (((r - dT - 1).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) *
            (T' : ℝ) ^ (r - dT - 1) * (1 - ε) ^ dT * (A / (max 1 r' : ℝ)) ^ dT *
            (2 : ℝ) ^ dT) *
          (((L₀ - 1 : ℕ) : ℝ) * U ^ dT * ((dT + 1).factorial : ℝ) / ((r + 1).factorial : ℝ)) =
          ((S' : ℝ) + 1) * (((r - dT - 1).factorial : ℝ) * (T' : ℝ) ^ (r - dT - 1)) *
            (((L₀ - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ dT * (A / (max 1 r' : ℝ)) ^ dT) *
              ((1 - ε) ^ dT * U ^ dT)) * ((dT + 1).factorial : ℝ) / ((r + 1).factorial : ℝ) := by
        push_cast; ring
      have hR : (((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) *
            cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) *
          (((L₀ - 1 : ℕ) : ℝ) * U ^ dT * ((dT + 1).factorial : ℝ) / ((r + 1).factorial : ℝ)) =
          ((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * (U ^ dT * U ^ (r - dT)) /
            latCovolume h Λ₀ := by
        field_simp
      rw [hL, hR]; exact hbound
    exact le_of_mul_le_mul_right hbound' (by positivity)
  · right
    change d₀ = dT at hd0_eq
    have ht_eq : t = r - dT := by omega
    have halgX' : IsAlgebraic
        (IntermediateField.adjoin k (Set.range fun x : Λ₀ ↦
          algebraMap (YuCoordRing k Λ₀) P.ResidueField (coordExp x)))
        (algebraMap (YuCoordRing k Λ₀) P.ResidueField coordX) := by
      rw [← hκT_eq, ← hπ_eq]; exact halgX
    have hqlow' : ∀ m : ℕ, 1 ≤ m → C ≤ (1 - ε) * (m : ℝ) * U →
        K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT ≤ (yuQuotientPieceDim L₀ Ω P m : ℝ) := by
      intro m hm1 hCm
      have hq := hqlow m hm1 hCm
      rw [coordXFactor_of_alg halgX' m] at hq
      have hrew : K_const * ((1 - ε) * (m : ℝ) * U - C) ^ dT =
          ((1 : ℕ) : ℝ) * ((2 : ℝ) ^ dT * ((1 - ε) * (m : ℝ) * U - C) ^ dT *
            (A / (max 1 r' : ℝ)) ^ dT) := by
        dsimp only [K_const]; push_cast; ring
      linarith
    have hbound := filtration_bound_algX hδ hh hL₀ hε0 hε1 hU_pos hr₀ hcov χ hj1 g hgV
      hreg P (N_orb := S' + 1) (μ := t.factorial * T' ^ t) (dT := dT) (hd0_eq ▸ hjd)
      (fun s ↦ hPmin_s s.val (Nat.lt_succ_iff.mp s.isLt)) hdist
      (fun s ↦ hμ_s s.val (Nat.lt_succ_iff.mp s.isLt)) hqlow'
    refine ⟨r', dT, hr'_le, hdT_le_r', ?_⟩
    rw [ht_eq] at hbound
    push_cast at hbound
    have hfac_dT : (0 : ℝ) < (dT.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hU_split : U ^ r = U ^ dT * U ^ (r - dT) := by
      rw [← pow_add, Nat.add_sub_of_le hdT_le_r]
    rw [hU_split, mul_pow] at hbound
    dsimp only [K_const] at hbound
    have hU_dT : (0 : ℝ) < U ^ dT := pow_pos hU_pos dT
    have hbound' : (((r - dT).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) *
          (T' : ℝ) ^ (r - dT) * (1 - ε) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT) *
        (U ^ dT * (dT.factorial : ℝ) / ((r + 1).factorial : ℝ)) ≤
        (((r + 1).factorial : ℝ) / (dT.factorial : ℝ) * ((L₀ - 1 : ℕ) : ℝ) *
          cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) *
        (U ^ dT * (dT.factorial : ℝ) / ((r + 1).factorial : ℝ)) := by
      have hL : (((r - dT).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) *
            (T' : ℝ) ^ (r - dT) * (1 - ε) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT) *
          (U ^ dT * (dT.factorial : ℝ) / ((r + 1).factorial : ℝ)) =
          ((S' : ℝ) + 1) * (((r - dT).factorial : ℝ) * (T' : ℝ) ^ (r - dT)) *
            ((2 : ℝ) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * ((1 - ε) ^ dT * U ^ dT)) *
            (dT.factorial : ℝ) / ((r + 1).factorial : ℝ) := by
        push_cast; ring
      have hR : (((r + 1).factorial : ℝ) / (dT.factorial : ℝ) * ((L₀ - 1 : ℕ) : ℝ) *
            cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) *
          (U ^ dT * (dT.factorial : ℝ) / ((r + 1).factorial : ℝ)) =
          ((L₀ - 1 : ℕ) : ℝ) * cubeSliceVol h Λ₀ * (U ^ dT * U ^ (r - dT)) /
            latCovolume h Λ₀ := by
        field_simp
      rw [hL, hR]; exact hbound
    exact le_of_mul_le_mul_right hbound' (by positivity)

/-- **Multiplicity Estimate on `G_a × G_m^r`**: if a nonzero `F ∈ V₁ = yuDegOneSubmodule k Λ₀ L₀
(weightedBox h Λ₀ U)` vanishes to order `≤ (r + 1) * T'` along `yuDerivs w` at all translates
`0 ≤ t ≤ (r + 1) * S'`, where `w : Fin (r - 1) → (Λ₀ →+ k)` vanish on `c ≠ 0` and are linearly
independent, `χ(c)` has infinite order, `Λ₀` satisfies the covering bound `hcov` and `A`-optimality
`hopt`, then one of the four geometric obstruction inequalities holds. -/
theorem yu_multiplicity_estimate
    {m : ℕ} (hm : m + 1 = Module.finrank ℤ Λ₀)
    {h : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) (hh : ∀ j, δ ≤ h j)
    {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {U ε A : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hA : 0 < A)
    (hcov : (Module.finrank ℤ Λ₀ : ℝ) ^ 2 *
        ((2 : ℝ) ^ Module.finrank ℤ Λ₀ / unitBallVol (Module.finrank ℤ Λ₀)) *
        latCovolume h Λ₀ / δ ^ (Module.finrank ℤ Λ₀ - 1) ≤ ε * U)
    (c : Λ₀) (hc0 : c ≠ 0)
    (hopt : ∀ K : Submodule ℤ (Fin n → ℤ), K ≤ Λ₀ → c.val ∈ K →
      A ^ (Module.finrank ℤ Λ₀ - Module.finrank ℤ K) * latCovolume h Λ₀ ≤ latCovolume h K)
    (χ : Multiplicative Λ₀ →* kˣ)
    (hχ_inf : ∀ s : ℤ, s ≠ 0 → χ (Multiplicative.ofAdd c) ^ s ≠ 1)
    (w : Fin m → (Λ₀ →+ k))
    (hw_c : ∀ i, w i c = 0)
    (hw_det : ∃ x : Fin m → Λ₀, Matrix.det (fun i j : Fin m ↦ w i (x j)) ≠ 0)
    {S' T' : ℕ} {F : YuCoordRing k Λ₀} (hF0 : F ≠ 0)
    (hFV : F ∈ yuDegOneSubmodule k Λ₀ L₀ (weightedBox h Λ₀ U))
    (hvan : ∀ (t : ℕ) (α : Fin (m + 1) → ℕ), t ≤ (m + 2) * S' → (∑ i, α i) ≤ (m + 2) * T' →
      yuEvalOrigin (coordTranslate χ (t : ℤ) (iterDeriv (yuDerivs w) α F)) = 0) :
    let r := Module.finrank ℤ Λ₀
    (∃ dT : ℕ, 1 ≤ dT ∧ dT ≤ r - 1 ∧
      ((r - dT).factorial : ℝ) * (T' : ℝ) ^ (r - dT) * (1 - ε) ^ dT * (δ / 2) ^ (r - dT) ≤
        ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) * U ^ (r - dT)) ∨
    (∃ dT : ℕ, 1 ≤ dT ∧ dT ≤ r ∧
      ((S' + 1 : ℕ) : ℝ) * ((r + 1 - dT).factorial : ℝ) * (T' : ℝ) ^ (r + 1 - dT) *
          (1 - ε) ^ dT * (δ / 2) ^ (r - dT) ≤
        ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) *
          ((L₀ - 1 : ℕ) : ℝ) * U ^ (r - dT)) ∨
    (∃ r' dT : ℕ, r' ≤ r - 1 ∧ dT ≤ r' ∧
      ((r - dT - 1).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) * (T' : ℝ) ^ (r - dT - 1) *
          (1 - ε) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT ≤
        ((r + 1).factorial : ℝ) / ((dT + 1).factorial : ℝ) *
          cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) ∨
    (∃ r' dT : ℕ, r' ≤ r - 1 ∧ dT ≤ r' ∧
      ((r - dT).factorial : ℝ) * ((S' + 1 : ℕ) : ℝ) * (T' : ℝ) ^ (r - dT) *
          (1 - ε) ^ dT * (A / (max 1 r' : ℝ)) ^ dT * (2 : ℝ) ^ dT ≤
        ((r + 1).factorial : ℝ) / (dT.factorial : ℝ) * ((L₀ - 1 : ℕ) : ℝ) *
          cubeSliceVol h Λ₀ * U ^ (r - dT) / latCovolume h Λ₀) := by
  classical
  have hhpos : ∀ i, 0 < h i := fun i ↦ lt_of_lt_of_le hδ (hh i)
  set r := Module.finrank ℤ Λ₀
  have hU_pos : 0 < U := by
    have hr_pos : 0 < r := by omega
    have hV := latCovolume_pos hhpos Λ₀; have hw := unitBallVol_pos r
    have hpos : 0 < (r : ℝ) ^ 2 * ((2 : ℝ) ^ r / unitBallVol r) * latCovolume h Λ₀ /
        δ ^ (r - 1) := by positivity
    by_contra hle; push Not at hle; nlinarith
  obtain ⟨j, hj1, hj2, g, P, hP_prime, hgV, hreg, hPmin, hPht, hvan_Ps⟩ :=
    exists_regular_seq_and_prime hm χ w hF0 hFV hvan
  let B := YuCoordRing k Λ₀
  let _ : Algebra.FiniteType k B := finiteType_yuCoordRing
  let κ := P.ResidueField
  let π : B →ₐ[k] κ := (IsScalarTower.toAlgHom k (B ⧸ P) κ).comp (Ideal.Quotient.mkₐ k P)
  have hjd : j + (Algebra.trdeg k κ).toNat = r + 1 := by
    have hdim := height_add_ringKrullDim_quotient_yuCoordRing P
    rw [hPht, Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k] at hdim
    have h1 : (((j + (Algebra.trdeg k κ).toNat : ℕ) : ℕ∞) : WithBot ℕ∞) =
        (((r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by dsimp only [r]; push_cast; exact hdim
    exact Nat.cast_injective (WithBot.coe_injective h1)
  have hPmin_s : ∀ s : ℕ, s ≤ S' →
      P.map (coordTranslate χ (-(s : ℤ))).toRingHom ∈
        (Ideal.ofList (List.ofFn g)).minimalPrimes := by
    intro s hs
    set τ := coordTranslate χ (-(s : ℤ))
    set P_s := P.map τ.toRingHom
    have hJle : Ideal.ofList (List.ofFn g) ≤ P_s := by
      dsimp only [Ideal.ofList]
      rw [Ideal.span_le]
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      change g i ∈ P_s; dsimp only [P_s, τ]
      simpa only [iterDeriv_zero] using hvan_Ps s hs i 0 (by simp)
    obtain ⟨Q, hQmin, hQle⟩ := Ideal.exists_minimalPrimes_le hJle
    have hQht : Q.height = (j : ℕ∞) := by
      have h := (associatedPrimes_quotient_ofList_and_height (List.ofFn g) hreg).2 Q hQmin
      simpa only [List.length_ofFn] using h
    have hPsht : P_s.height = (j : ℕ∞) := by
      dsimp only [P_s]
      rw [RingEquiv.toRingHom_eq_coe, RingEquiv.height_map, hPht]
    have hQeq : Q = P_s := by
      let _ : Q.IsPrime := hQmin.1.1
      let _ : Q.FiniteHeight := ⟨Or.inr (hQht ▸ WithTop.coe_ne_top)⟩
      let _ : P_s.FiniteHeight := ⟨Or.inr (hPsht ▸ WithTop.coe_ne_top)⟩
      by_contra hne
      have hlt : Q.height < P_s.height :=
        Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hQle hne)
      rw [hQht, hPsht] at hlt
      exact lt_irrefl _ hlt
    exact hQeq ▸ hQmin
  by_cases hctrans : Transcendental k (π (coordExp c))
  · rcases yu_multiplicity_dichotomyA hm hδ hh hL₀ hε0 hε1 hU_pos hcov c χ w hw_c hw_det
        hj1 g P hgV hreg hjd hPmin_s hvan_Ps hctrans with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases yu_multiplicity_dichotomyB hm hδ hh hL₀ hε0 hε1 hA hU_pos hcov c hc0 hopt χ hχ_inf
        w hw_c hw_det hj1 g P hgV hreg hjd hPmin_s hvan_Ps (not_not.mp hctrans) with h3 | h4
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

end MultiplicityEstimate

end NumberField.YuPadic

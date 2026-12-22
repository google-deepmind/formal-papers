/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproximationDomain
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Span
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SuccessiveMinima

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.ExteriorPower.WedgeForms
import TauCeti.Data.Set.PowersetCard
import TauCeti.LinearAlgebra.ExteriorPower.LinearForms
import TauCeti.LinearAlgebra.Matrix.AbsoluteValue
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Properness
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Rank
import TauCeti.NumberTheory.NumberField.Global.Approximation.Evertse
import TauCeti.Order.Hom.PowersetCard
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtGap
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtMinima

/-!
# Exterior-power descent for Schmidt's Subspace Theorem

This module proves the **Parametric Subspace Theorem**
(`NumberField.SchmidtDescent.parametric_subspace_theorem`) from **Theorem (P2)**
(`SchmidtGap.exists_finset_hyperplanes_of_gap`) via exterior-power / Plücker descent
(Bombieri–Gubler §7.5): for negative-weight exponents `approxWeight S₀ c < 0`, there exist `Q₁` and
a finite set `T` of proper subspaces such that `approxSpan S₀ L c Q ≤ W` for some `W ∈ T` whenever
`Q ≥ Q₁`.
-/

public section

open Finset Module NumberField NumberField.mixedEmbedding Set Set.powersetCard
open TauCeti TauCeti.NumberField NumberField.SchmidtMinima NumberField.SchmidtGap
open scoped Matrix Pointwise

namespace NumberField.SchmidtDescent

variable {K : Type*} [Field K] [NumberField K]

/-! ### Section 2: (P2) ⟹ Parametric Subspace Theorem via exterior powers -/

section Parametric

/-- **Exterior-power descent for a fixed gap index `k`** (`1 ≤ k < n`): whenever `Q ≥ Q_k` and
`μ_{k-1}(Q) / μ_k(Q) ≤ Q ^ (-δ₁)`, the `k`-plane `span {x 0, …, x (k - 1)}` of every realizing
basis `x` lies in a fixed finite set `T_k` of proper subspaces. -/
private theorem exists_finset_subspaces_of_gap_at {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k < n)
    (S₀ : Finset (FinitePlace K))
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ)
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ (Q_k : ℝ) (T_k : Finset (Submodule K (Fin n → K))),
      1 ≤ Q_k ∧
      (∀ W ∈ T_k, W ≠ ⊤) ∧
      ∀ {Q : ℝ}, Q_k ≤ Q →
        (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (k - 1) /
          (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) k ≤ Q ^ (-δ₁) →
        ∀ {x : Fin n → Fin n → K},
          LinearIndependent K x →
          (∀ l, x l ∈ approxModule S₀ L c Q) →
          (∀ l : Fin n, (fun j ↦ mixedEmbedding K (x l j)) ∈
            (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q) →
          Submodule.span K (x '' {l : Fin n | l.val < k}) ∈ T_k := by
  classical
  let D : ℕ := finrank ℚ K
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  let p : ℕ := n - k
  have hp1 : 1 ≤ p := by omega
  have hpn : p ≤ n := by omega
  have hkp : k + p = n := by omega
  have hkp_card : k + p = Fintype.card (Fin n) := by simpa using hkp
  let N : ℕ := n.choose p
  have hN2 : 2 ≤ N := by
    have hgen : ∀ m q : ℕ, 1 ≤ q → q + 1 ≤ m → m ≤ m.choose q := by
      intro m
      induction m with
      | zero => intro q _ h; omega
      | succ m ih =>
        intro q hq1 hqm
        rcases eq_or_lt_of_le hq1 with rfl | hq_gt
        · simp
        · rcases eq_or_lt_of_le hqm with hqm_eq | hq_lt
          · have hqm' : q = m := by omega
            subst hqm'
            rw [Nat.choose_succ_self_right]
          · have hA : m ≤ m.choose (q - 1) := ih (q - 1) (by omega) (by omega)
            have hB : 1 ≤ m.choose q := Nat.choose_pos (by omega)
            have hqeq : q = (q - 1) + 1 := by omega
            have hrec : (m + 1).choose q = m.choose (q - 1) + m.choose q := by
              conv_lhs => rw [hqeq]
              rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hqeq]
            omega
    have h3 : n ≤ n.choose p := hgen n p hp1 (by omega)
    omega
  have hN_pos : (0 : ℝ) < N := by positivity
  -- Identify `powersetCard (Fin n) p ≃ Fin N` and define the wedge linear forms `Lw`.
  have hcardP : Fintype.card (powersetCard (Fin n) p) = N := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_fin]
  let eP : powersetCard (Fin n) p ≃ Fin N := Fintype.equivFinOfCardEq hcardP
  let eLin : (powersetCard (Fin n) p → K) ≃ₗ[K] (Fin N → K) :=
    LinearEquiv.funCongrLeft K K eP.symm
  let Lw : AbsoluteValue K ℝ → Fin N → Dual K (Fin N → K) := fun abv I ↦
    (TauCeti.wedgeForms (L abv) p (eP.symm I)).comp eLin.symm.toLinearMap
  have hLw_li (abv : AbsoluteValue K ℝ) (hli : LinearIndependent K (L abv)) :
      LinearIndependent K (Lw abv) := by
    have hw := TauCeti.linearIndependent_wedgeForms hli p
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro a ha I
    have ha' : ∑ T : powersetCard (Fin n) p, a (eP T) • TauCeti.wedgeForms (L abv) p T = 0 := by
      refine LinearMap.ext fun z ↦ ?_
      have h := LinearMap.congr_fun ha (eLin z)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
        Lw, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h ⊢
      have hsum := (Equiv.sum_comp eP (fun J : Fin N ↦
        a J * TauCeti.wedgeForms (L abv) p (eP.symm J) z)).trans h
      simpa only [Equiv.symm_apply_apply] using hsum
    simpa only [Equiv.apply_symm_apply] using hw (fun T ↦ a (eP T)) ha' (eP.symm I)
  have hLw_inf (v : InfinitePlace K) : LinearIndependent K (Lw v.val) := hLw_li v.val (hLinf v)
  have hLw_fin (v : FinitePlace K) (hv : v ∈ S₀) : LinearIndependent K (Lw v.val) :=
    hLw_li v.val (hLfin v hv)
  -- Constants from Evertse, Minkowski, and polynomial bounds.
  obtain ⟨C_ev, hEv⟩ := NumberField.exists_evertse (K := K) n
  let C : ℝ := max 1 C_ev
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  let C_w : ℝ := (n.factorial : ℝ) * C ^ n
  have hCw1 : 1 ≤ C_w := by
    have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    have hp : (1 : ℝ) ≤ C ^ n := one_le_pow₀ hC1
    exact (one_mul (1 : ℝ)).symm.trans_le (mul_le_mul hf hp zero_le_one (by positivity))
  have hCw_pos : 0 < C_w := zero_lt_one.trans_le hCw1
  obtain ⟨c_lo, c_hi, hc_lo_pos, hc_hi_pos, hpoly⟩ :=
    successiveMinimum_poly_bounds (by omega : 1 ≤ n) S₀ hLinf hLfin
  obtain ⟨A₁, A₂, hA₁_pos, hA₂_pos, hMink⟩ :=
    minkowski_prod_successiveMinimum_bounds S₀ hLinf hLfin
  obtain ⟨A₁w, _, hA₁w_pos, _, hMink_w⟩ :=
    minkowski_prod_successiveMinimum_bounds S₀ hLw_inf hLw_fin
  let M_sum : ℝ := max |Real.log A₁| |Real.log A₂| / D
  have hM_sum_nn : 0 ≤ M_sum := div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hD_pos.le
  let M₀ : ℝ := max |Real.log c_lo| |Real.log c_hi| + (n : ℝ) * approxAbsWeight S₀ c / D + 1
  have habs_nn : 0 ≤ approxAbsWeight S₀ c := by
    rw [approxAbsWeight_def]
    exact add_nonneg
      (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _))
      (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM₀_nn : 0 ≤ M₀ := by
    have : 0 ≤ max |Real.log c_lo| |Real.log c_hi| := le_trans (abs_nonneg _) (le_max_left _ _)
    positivity
  let M_ch : ℕ := (n - 1).choose (p - 1)
  have hMch_le_N : M_ch ≤ N := by
    have h4 : n = n - 1 + 1 := by omega
    have h5 : p = p - 1 + 1 := by omega
    dsimp only [M_ch, N]
    conv_rhs => rw [h4, h5, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _
  -- Finite grid with mesh `ε := δ₁ / (16 * N * n)` and wedge exponents `cw`.
  let ε : ℝ := δ₁ / (16 * (N : ℝ) * n)
  have hε_pos : 0 < ε := by positivity
  let N_g : ℕ := ⌈M₀ / ε⌉₊ + 1
  let Idx := (InfinitePlace K → Equiv.Perm (Fin n)) ×
    (Fin n → {z : ℤ // z ∈ Finset.Icc (-(N_g : ℤ)) (N_g : ℤ)})
  let cw : Idx → AbsoluteValue K ℝ → Fin N → ℝ := fun q abv I ↦
    let T := eP.symm I
    if h : ∃ v : InfinitePlace K, v.val = abv then
      (∑ i ∈ (T : Finset (Fin n)), (c abv i + (q.2 ((q.1 h.choose).symm i) : ℝ) * ε)) -
        if ∀ t ∈ (T : Finset (Fin n)), k ≤ ((q.1 h.choose).symm t : ℕ) then δ₁ / 2 else 0
    else ∑ i ∈ (T : Finset (Fin n)), c abv i
  have hcw_inf (q : Idx) (v : InfinitePlace K) (I : Fin N) :
      cw q v.val I =
        (∑ i ∈ (eP.symm I : Finset (Fin n)), (c v.val i + (q.2 ((q.1 v).symm i) : ℝ) * ε)) -
          if ∀ t ∈ (eP.symm I : Finset (Fin n)), k ≤ ((q.1 v).symm t : ℕ) then δ₁ / 2 else 0 := by
    have h : ∃ w : InfinitePlace K, w.val = v.val := ⟨v, rfl⟩
    have hch : h.choose = v := Subtype.ext h.choose_spec
    simp only [cw, h, ↓reduceDIte, hch]
  have hcw_fin (q : Idx) (v : FinitePlace K) (I : Fin N) :
      cw q v.val I = ∑ i ∈ (eP.symm I : Finset (Fin n)), c v.val i := by
    have h : ¬∃ w : InfinitePlace K, w.val = v.val := by
      rintro ⟨w, hw⟩
      exact infinitePlace_not_isNonarchimedean w (hw ▸ finitePlace_isNonarchimedean v)
    simp only [cw, h, ↓reduceDIte]
  have hcw_weight (q : Idx) :
      approxWeight S₀ (cw q) =
        (M_ch : ℝ) * (approxWeight S₀ c + (D : ℝ) * ∑ j : Fin n, (q.2 j : ℝ) * ε) -
          (D : ℝ) * (δ₁ / 2) := by
    rw [approxWeight_def]
    have hinf_v (v : InfinitePlace K) :
        ∑ I : Fin N, cw q v.val I =
          (M_ch : ℝ) * ((∑ i : Fin n, c v.val i) + ∑ j : Fin n, (q.2 j : ℝ) * ε) - δ₁ / 2 := by
      simp_rw [hcw_inf q v]
      rw [Equiv.sum_comp eP.symm (fun T : powersetCard (Fin n) p ↦
        (∑ i ∈ (T : Finset (Fin n)), (c v.val i + (q.2 ((q.1 v).symm i) : ℝ) * ε)) -
          if ∀ t ∈ (T : Finset (Fin n)), k ≤ ((q.1 v).symm t : ℕ) then δ₁ / 2 else 0)]
      rw [sum_sub_distrib, Set.powersetCard.sum_sum hp1, Fintype.card_fin, nsmul_eq_mul,
        sum_add_distrib, Equiv.sum_comp (q.1 v).symm (fun j : Fin n ↦ (q.2 j : ℝ) * ε)]
      simp_rw [forall_le_symm_iff_eq_map_topBlock (q.1 v) hkp]
      simp [M_ch]
    have hfin_v (v : FinitePlace K) :
        ∑ I : Fin N, cw q v.val I = (M_ch : ℝ) * ∑ i : Fin n, c v.val i := by
      simp_rw [hcw_fin q v]
      rw [Equiv.sum_comp eP.symm (fun T : powersetCard (Fin n) p ↦
        ∑ i ∈ (T : Finset (Fin n)), c v.val i), Set.powersetCard.sum_sum hp1, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hinf_v, hfin_v, mul_sub, sum_sub_distrib, mul_add, sum_add_distrib, ← sum_mul,
      ← mul_sum]
    have hDsum : (∑ v : InfinitePlace K, (v.mult : ℝ)) = (D : ℝ) := by
      rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    have hpull : ∑ v : InfinitePlace K, (v.mult : ℝ) * ((M_ch : ℝ) * ∑ i : Fin n, c v.val i) =
        (M_ch : ℝ) * ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i : Fin n, c v.val i := by
      rw [mul_sum]; refine sum_congr rfl fun v _ ↦ by ring
    rw [hpull, hDsum, approxWeight_def]
    ring
  -- Apply Theorem (P2) in dimension `N` to every `q : Idx` with gap `δ₁ / 4`.
  have hP2 (q : Idx) := exists_finset_hyperplanes_of_gap hN2 S₀ hLw_inf hLw_fin (cw q)
    (by positivity : 0 < δ₁ / 4)
  choose Q_q T_q hQq1 hTq_prop hTq_cov using hP2
  let T_w : Finset (Submodule K (powersetCard (Fin n) p → K)) :=
    (Finset.univ.biUnion T_q).image (Submodule.comap eLin.toLinearMap)
  -- Recover the unique `k`-subspace from each `U ∈ T_w` via `wedgeSpan_eq_wedgeSpan_iff`.
  let recover (U : Submodule K (powersetCard (Fin n) p → K)) : Submodule K (Fin n → K) :=
    if h : ∃ y : Fin (Fintype.card (Fin n)) → Fin n → K,
        LinearIndependent K y ∧ wedgeSpan k p y = U then
      Submodule.span K (h.choose '' {l : Fin (Fintype.card (Fin n)) | l.val < k})
    else ⊥
  let T_k : Finset (Submodule K (Fin n → K)) := T_w.image recover
  have hTk_prop : ∀ W ∈ T_k, W ≠ ⊤ := by
    intro W hW
    obtain ⟨U, -, rfl⟩ := mem_image.mp hW
    dsimp only [recover]
    split_ifs with h
    · intro htop
      have hdim : finrank K (Submodule.span K
          (h.choose '' {l : Fin (Fintype.card (Fin n)) | l.val < k})) = k := by
        rw [Set.image_eq_range]
        refine (finrank_span_eq_card (h.choose_spec.1.comp _ Subtype.val_injective)).trans ?_
        simpa [Fintype.card_fin] using
          Fintype.card_fin_lt_of_le (n := Fintype.card (Fin n)) (by simpa using hkn.le)
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
      omega
    · intro hbot
      have hdim : finrank K (⊥ : Submodule K (Fin n → K)) = 0 := finrank_bot K _
      rw [hbot, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
      omega
  -- Threshold `Q_k`.
  let M_big : ℝ := max 1 (max (16 * (N : ℝ) * M_sum / δ₁)
    (16 * (|Real.log A₁w| / D + (N : ℝ) * Real.log C_w) / δ₁))
  have hMbig1 : 1 ≤ M_big := le_max_left _ _
  let Q_k : ℝ := max (Real.exp M_big) (∑ q : Idx, Q_q q)
  have hQk_exp : Real.exp M_big ≤ Q_k := le_max_left _ _
  have hQk1 : 1 ≤ Q_k := (Real.one_le_exp (zero_le_one.trans hMbig1)).trans hQk_exp
  refine ⟨Q_k, T_k, hQk1, hTk_prop, ?_⟩
  intro Q hQ_ge hgap x hx_li hx_mod hx_body
  have hQ_exp : Real.exp M_big ≤ Q := hQk_exp.trans hQ_ge
  have hQ_gt1 : 1 < Q := (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le hMbig1)).trans_le hQ_exp
  have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt1
  have hlogQ_ge : M_big ≤ Real.log Q := (Real.le_log_iff_exp_le hQ_pos).mpr hQ_exp
  have hlogQ_ge1 : 1 ≤ Real.log Q := hMbig1.trans hlogQ_ge
  have hlogQ_pos : 0 < Real.log Q := zero_lt_one.trans_le hlogQ_ge1
  set μ : Fin n → ℝ := fun l ↦
    (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l
  have hμ_pos (l : Fin n) : 0 < μ l := successiveMinimum_approx_pos hLinf hLfin c hQ_pos l.isLt
  have hμ_mono : Monotone μ := fun i j hij ↦
    successiveMinimum_approx_mono hLinf hLfin c hQ_pos hij j.isLt
  -- Step 1: Apply Evertse's lemma to `(L, x)` to obtain unitriangular `y` and `π_all`.
  let B_x : Basis (Fin n) K (Fin n → K) :=
    basisOfLinearIndependentOfCardEqFinrank' x hx_li (by simp)
  have hBx : ∀ j, B_x j = x j := fun j ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' x hx_li _) j
  let ν : AbsoluteValue K ℝ → Fin n → ℝ := fun v i ↦ Q ^ c v i
  let μ_ev : AbsoluteValue K ℝ → Fin n → ℝ := fun v j ↦ if IsNonarchimedean v then 1 else μ j
  obtain ⟨ξ, π_all, hξ_out, hEv_inf, hEv_fin⟩ := hEv (Fin n → K) S₀ L B_x ν μ_ev hLinf hLfin
    (fun _ _ ↦ Real.rpow_pos_of_pos hQ_pos _) (fun _ _ _ ↦ Real.rpow_pos_of_pos hQ_pos _)
    (fun v i j hij ↦ by
      simp only [μ_ev, infinitePlace_not_isNonarchimedean v, ↓reduceIte]; exact hμ_mono hij)
    (fun v _ i j _ ↦ by
      simp only [μ_ev, finitePlace_isNonarchimedean v, ↓reduceIte]; exact le_rfl)
    (fun v i j ↦ by
      rw [hBx j]
      simp only [ν, μ_ev, infinitePlace_not_isNonarchimedean v, ↓reduceIte]
      rw [mul_comm]
      exact (SchmidtMinima.mixedEmbedding_mem_smul_approxBody_iff (hμ_pos j)).mp (hx_body j) v i)
    (fun v hv i j ↦ by
      rw [hBx j]
      simp only [ν, μ_ev, finitePlace_isNonarchimedean v, ↓reduceIte, mul_one]
      have h := (mem_approxModule.mp (hx_mod j)).1 v hv i
      rwa [abs_of_pos hQ_pos] at h)
  let y : Fin n → Fin n → K := fun j ↦ x j + ∑ l ∈ univ.filter (· < j), ξ j l • x l
  have hy_li : LinearIndependent K y := linearIndependent_unitriangular hx_li ξ
  have hy_span : Submodule.span K (y '' {l : Fin n | l.val < k}) =
      Submodule.span K (x '' {l : Fin n | l.val < k}) :=
    span_init_unitriangular_eq hx_li ξ hkn.le
  -- Step 2: Approximate `t j = log (μ j) / log Q` on the grid and form `q : Idx`.
  let t : Fin n → ℝ := fun j ↦ Real.log (μ j) / Real.log Q
  have ht_abs (j : Fin n) : |t j| ≤ M₀ := by
    have ⟨hlo, hhi⟩ := hpoly c hQ_gt1.le j
    have hres := abs_log_div_log_le (by omega : 1 ≤ n) hc_lo_pos hc_hi_pos (hμ_pos j) hQ_pos
      hlogQ_ge1 (div_nonneg habs_nn hD_pos.le)
      (by rwa [neg_div] at hlo) (by rwa [mul_div_assoc] at hhi)
    simpa only [t, M₀, mul_div_assoc] using hres
  choose g hg_mem hg_lo hg_hi using fun j : Fin n ↦
    exists_grid_approx hM₀_nn hε_pos (t j) (ht_abs j)
  let q : Idx := (fun v ↦ π_all v.val, fun j ↦ ⟨g j, hg_mem j⟩)
  -- Step 3: Place the `N - 1` Plücker vectors `w_J` (`J ≠ topBlock`) in `Λ* ∩ (t* • B*)`.
  let wVec : powersetCard (Fin n) p → Fin N → K := fun J ↦
    eLin (plucker (y ∘ ofFinEmbEquiv.symm J))
  have hw_mod (J : powersetCard (Fin n) p) : wVec J ∈ approxModule S₀ Lw (cw q) Q := by
    rw [mem_approxModule]
    refine ⟨fun v hv I ↦ ?_, fun v hv I ↦ ?_⟩
    · rw [hcw_fin q v I, abs_of_pos hQ_pos]
      simp only [wVec, Lw, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.symm_apply_apply]
      have hrow (i : Fin n) (a : Fin p) :
          v (L v.val i ((y ∘ ofFinEmbEquiv.symm J) a)) ≤ Q ^ c v.val i := by
        let j := ofFinEmbEquiv.symm J a
        let r := (π_all v.val).symm i
        have h1 := hEv_fin v hv r j
        have heq_y : B_x j + ∑ l ∈ univ.filter (· < j), ξ j l • B_x l = y j := by simp only [y, hBx]
        rw [heq_y, Equiv.apply_symm_apply] at h1
        change v (L v.val i (y j)) ≤ Q ^ c v.val i
        simpa only [ν, μ_ev, finitePlace_isNonarchimedean v, ↓reduceIte, min_self, mul_one] using h1
      have hdet := AbsoluteValue.apply_wedgeForms_plucker_le_prod v.val v.add_le (L v.val)
        (y ∘ ofFinEmbEquiv.symm J) hrow (eP.symm I)
      refine hdet.trans_eq ?_
      exact (Real.rpow_sum_of_pos hQ_pos _ _).symm
    · simp only [wVec, eLin, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, plucker_apply]
      have hy_out (j : Fin n) (a : Fin n) : v (y j a) ≤ 1 := by
        have hya : y j a = x j a + ∑ l ∈ univ.filter (· < j), ξ j l * x l a := by
          simp [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hya]
        refine (v.add_le _ _).trans (max_le ((mem_approxModule.mp (hx_mod j)).2 v hv a) ?_)
        by_cases hne : (univ.filter (· < j)).Nonempty
        · obtain ⟨l, _, hl⟩ := IsNonarchimedean.finset_image_add_of_nonempty
            (fun l : Fin n ↦ ξ j l * x l a) v.add_le hne
          refine hl.trans ?_
          rw [map_mul]
          exact (mul_le_mul (hξ_out j l v hv) ((mem_approxModule.mp (hx_mod l)).2 v hv a)
            (apply_nonneg _ _) zero_le_one).trans_eq (one_mul 1)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty, map_zero]; exact zero_le_one
      exact (Matrix.abv_det_le_prod_of_le _ v.add_le (b := fun _ ↦ (1 : ℝ))
        fun a b ↦ hy_out _ _).trans_eq prod_const_one
  let tw : ℝ := C_w * Q ^ ((p : ℝ) * ε)
  have htw_pos : 0 < tw := mul_pos hCw_pos (Real.rpow_pos_of_pos hQ_pos _)
  have hw_body (J : powersetCard (Fin n) p) (hJ : ∃ j ∈ J, (j : ℕ) < k) :
      (fun I ↦ mixedEmbedding K (wVec J I)) ∈ tw • approxBody Lw (cw q) Q := by
    rw [SchmidtMinima.mixedEmbedding_mem_smul_approxBody_iff htw_pos]
    intro v I
    simp only [wVec, Lw, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
    let μNat : ℕ → ℝ := fun m ↦ if hm : m < n then μ ⟨m, hm⟩ else 1
    have hμNat_mono : MonotoneOn μNat (Set.Iio (Fintype.card (Fin n))) := by
      intro a ha b hb hab
      rw [Set.mem_Iio, Fintype.card_fin] at ha hb
      simp only [μNat, ha, hb, ↓reduceDIte]
      exact hμ_mono hab
    have hμNat_pos : ∀ j < Fintype.card (Fin n), 0 < μNat j := fun j hj ↦ by
      rw [Fintype.card_fin] at hj
      simp only [μNat, hj, ↓reduceDIte]
      exact hμ_pos _
    let σv : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      (Fin.castOrderIso (Fintype.card_fin n)).toEquiv.trans (q.1 v)
    let y' : Fin (Fintype.card (Fin n)) → Fin n → K := y ∘ Fin.cast (Fintype.card_fin n)
    have hy'_bd (i j : Fin (Fintype.card (Fin n))) :
        v (L v.val (σv i) (y' j)) ≤ C * (Q ^ c v.val (σv i)) * min (μNat i) (μNat j) := by
      let i0 : Fin n := Fin.cast (Fintype.card_fin n) i
      let j0 : Fin n := Fin.cast (Fintype.card_fin n) j
      have h1 := hEv_inf v i0 j0
      have heq_y : B_x j0 + ∑ l ∈ univ.filter (· < j0), ξ j0 l • B_x l = y j0 := by
        simp only [y, hBx]
      rw [heq_y] at h1
      simp only [ν, μ_ev, infinitePlace_not_isNonarchimedean v, ↓reduceIte] at h1
      have hi : (i : ℕ) < n := by simpa [Fintype.card_fin] using i.isLt
      have hj : (j : ℕ) < n := by simpa [Fintype.card_fin] using j.isLt
      have hμi : μNat i = μ i0 := by simp only [μNat, hi, ↓reduceDIte]; rfl
      have hμj : μNat j = μ j0 := by simp only [μNat, hj, ↓reduceDIte]; rfl
      have hσi : σv i = π_all v.val i0 := rfl
      rw [hμi, hμj, hσi]
      refine h1.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_nonneg (Real.rpow_pos_of_pos hQ_pos _).le (le_min (hμ_pos _).le (hμ_pos _).le))
    let eCard : Fin (Fintype.card (Fin n)) ≃o Fin n := Fin.castOrderIso (Fintype.card_fin n)
    let J' : powersetCard (Fin (Fintype.card (Fin n))) p :=
      Set.powersetCard.map p eCard.symm.toEmbedding J
    have hJ'_eq : y' ∘ ofFinEmbEquiv.symm J' = y ∘ ofFinEmbEquiv.symm J := by
      ext a l
      have hord : ofFinEmbEquiv.symm J' =
          (ofFinEmbEquiv.symm J).trans eCard.symm.toOrderEmbedding :=
        Set.powersetCard.ofFinEmbEquiv_symm_map_orderIso eCard.symm J
      simp [y', hord, eCard]
    have hJ' : ∃ j ∈ J', (j : ℕ) < k := by
      obtain ⟨j, hjJ, hjk⟩ := hJ
      exact ⟨eCard.symm j, mem_map.mpr ⟨j, hjJ, rfl⟩, by simpa [eCard] using hjk⟩
    have hbd := AbsoluteValue.apply_wedgeForms_plucker_le v.val (L v.val) σv hμNat_mono hμNat_pos
      (fun i ↦ (Real.rpow_pos_of_pos hQ_pos (c v.val i)).le) hC_pos.le hy'_bd J' hJ' (eP.symm I)
    have hCw_eq :
        ((Fintype.card (Fin n)).factorial : ℝ) * max 1 C ^ Fintype.card (Fin n) = C_w := by
      rw [Fintype.card_fin, max_eq_right hC1]
    rw [hJ'_eq, hCw_eq] at hbd
    refine hbd.trans ?_
    have hμ_rpow (l : Fin n) : μ l = Q ^ t l := by
      rw [Real.rpow_def_of_pos hQ_pos, mul_div_cancel₀ _ hlogQ_pos.ne', Real.exp_log (hμ_pos l)]
    have hprod_bound : (∏ i ∈ (eP.symm I : Finset (Fin n)), Q ^ c v.val i) *
        (∏ i ∈ (eP.symm I : Finset (Fin n)), μNat (σv.symm i)) ≤
        Q ^ ((p : ℝ) * ε) *
          Q ^ (∑ i ∈ (eP.symm I : Finset (Fin n)), (c v.val i +
              (q.2 ((q.1 v).symm i) : ℝ) * ε)) := by
      have h1 : ∏ i ∈ (eP.symm I : Finset (Fin n)), μNat (σv.symm i) ≤
          ∏ i ∈ (eP.symm I : Finset (Fin n)), Q ^ ((q.2 ((q.1 v).symm i) : ℝ) * ε + ε) := by
        refine prod_le_prod₀ (fun i _ ↦ (hμNat_pos _ (Fin.isLt _)).le) fun i _ ↦ ?_
        have hμ_eq : μNat (σv.symm i) = μ ((q.1 v).symm i) := by
          have hlt : (σv.symm i : ℕ) < n := by
            simpa [Fintype.card_fin] using (σv.symm i).isLt
          simp only [μNat, hlt, ↓reduceDIte]
          congr 1
        rw [hμ_eq, hμ_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hQ_gt1.le (hg_hi _)
      calc (∏ i ∈ (eP.symm I : Finset (Fin n)), Q ^ c v.val i) *
              (∏ i ∈ (eP.symm I : Finset (Fin n)), μNat (σv.symm i))
          ≤ (∏ i ∈ (eP.symm I : Finset (Fin n)), Q ^ c v.val i) *
              (∏ i ∈ (eP.symm I : Finset (Fin n)), Q ^ ((q.2 ((q.1 v).symm i) : ℝ) * ε + ε)) :=
            mul_le_mul_of_nonneg_left h1 (prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hQ_pos _).le)
        _ = ∏ i ∈ (eP.symm I : Finset (Fin n)),
              Q ^ (c v.val i + (q.2 ((q.1 v).symm i) : ℝ) * ε + ε) := by
            rw [← prod_mul_distrib]
            refine prod_congr rfl fun i _ ↦ by rw [← Real.rpow_add hQ_pos, add_assoc]
        _ = Q ^ ((p : ℝ) * ε) *
              Q ^ (∑ i ∈ (eP.symm I : Finset (Fin n)),
                (c v.val i + (q.2 ((q.1 v).symm i) : ℝ) * ε)) := by
            rw [← Real.rpow_sum_of_pos hQ_pos, ← Real.rpow_add hQ_pos]
            congr 1
            rw [sum_add_distrib, sum_const, powersetCard.card_eq, nsmul_eq_mul, add_comm]
    have hgap_nat : μNat (k - 1) / μNat k ≤ Q ^ (-δ₁) := by
      have hk1' : k - 1 < n := by omega
      simp only [μNat, hk1', hkn, ↓reduceDIte]
      exact hgap
    have hcond_iff : (∀ t ∈ (eP.symm I : Finset (Fin n)), k ≤ (σv.symm t : ℕ)) ↔
        (∀ t ∈ (eP.symm I : Finset (Fin n)), k ≤ ((q.1 v).symm t : ℕ)) := by
      refine forall₂_congr fun t _ ↦ ?_; simp [σv]
    rw [hcw_inf q v I]
    by_cases htop : ∀ t ∈ (eP.symm I : Finset (Fin n)), k ≤ ((q.1 v).symm t : ℕ)
    · have htop' := hcond_iff.mpr htop
      rw [wedgeGain_of_forall_le htop', ite_eq_left htop]
      have hle_half : μNat (k - 1) / μNat k ≤ Q ^ (-(δ₁ / 2)) :=
        hgap_nat.trans (Real.rpow_le_rpow_of_exponent_le hQ_gt1.le (by linarith))
      calc C_w * ((∏ t ∈ (eP.symm I : Finset (Fin n)), Q ^ c v.val t) *
              (μNat (k - 1) / μNat k * ∏ t ∈ (eP.symm I : Finset (Fin n)), μNat (σv.symm t)))
          = C_w * (μNat (k - 1) / μNat k) *
              ((∏ t ∈ (eP.symm I : Finset (Fin n)), Q ^ c v.val t) *
                ∏ t ∈ (eP.symm I : Finset (Fin n)), μNat (σv.symm t)) := by ring
        _ ≤ C_w * Q ^ (-(δ₁ / 2)) *
              (Q ^ ((p : ℝ) * ε) *
                Q ^ (∑ i ∈ (eP.symm I : Finset (Fin n)),
                  (c v.val i + (q.2 ((q.1 v).symm i) : ℝ) * ε))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hle_half hCw_pos.le) hprod_bound
              (mul_nonneg (prod_nonneg fun _ _ ↦ (Real.rpow_pos_of_pos hQ_pos _).le)
                (prod_nonneg fun _ _ ↦ (hμNat_pos _ (Fin.isLt _)).le)) (by positivity)
        _ = tw * Q ^ ((∑ i ∈ (eP.symm I : Finset (Fin n)),
              (c v.val i + (q.2 ((q.1 v).symm i) : ℝ) * ε)) - δ₁ / 2) := by
            dsimp only [tw]
            rw [sub_eq_add_neg, Real.rpow_add hQ_pos]
            ring
    · have hntop' : ¬∀ t ∈ (eP.symm I : Finset (Fin n)), k ≤ (σv.symm t : ℕ) :=
        mt hcond_iff.mp htop
      rw [wedgeGain_of_not_forall_le hntop', ite_eq_right htop, sub_zero]
      calc C_w * ((∏ t ∈ (eP.symm I : Finset (Fin n)), Q ^ c v.val t) *
              ∏ t ∈ (eP.symm I : Finset (Fin n)), μNat (σv.symm t))
          ≤ C_w * (Q ^ ((p : ℝ) * ε) *
              Q ^ (∑ i ∈ (eP.symm I : Finset (Fin n)),
                (c v.val i + (q.2 ((q.1 v).symm i) : ℝ) * ε))) :=
            mul_le_mul_of_nonneg_left hprod_bound hCw_pos.le
        _ = tw * Q ^ (∑ i ∈ (eP.symm I : Finset (Fin n)),
              (c v.val i + (q.2 ((q.1 v).symm i) : ℝ) * ε)) := by dsimp only [tw]; ring
  -- Step 4: Bound `approxWeight S₀ (cw q) ≤ -D * (3/8) * δ₁`, deduce gap `≤ Q^(-δ₁/4)`,
  -- and apply (P2).
  have hwt_le : approxWeight S₀ (cw q) ≤ -(D : ℝ) * (3 / 8 : ℝ) * δ₁ := by
    have ⟨_, hM2⟩ := hMink c hQ_pos
    have hprod_pos : 0 < ∏ l : Fin n, μ l := prod_pos fun l _ ↦ hμ_pos l
    have hlog_prod : Real.log ((∏ l : Fin n, μ l) ^ D) =
        (D : ℝ) * ∑ l : Fin n, Real.log (μ l) := by
      rw [Real.log_pow, Real.log_prod fun l _ ↦ (hμ_pos l).ne']
    have h2 : (D : ℝ) * ∑ l : Fin n, Real.log (μ l) ≤
        Real.log A₂ - approxWeight S₀ c * Real.log Q := by
      have h := Real.log_le_log (pow_pos hprod_pos D) hM2
      rw [Real.log_mul hA₂_pos.ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
        Real.log_rpow hQ_pos, hlog_prod] at h
      linarith
    have hsum_upper : approxWeight S₀ c + (D : ℝ) * ∑ l : Fin n, (q.2 l : ℝ) * ε ≤
        (D : ℝ) * M_sum / Real.log Q := by
      have hgl : ∑ l : Fin n, (q.2 l : ℝ) * ε ≤ ∑ l : Fin n, t l :=
        sum_le_sum fun l _ ↦ hg_lo l
      have hDt : (D : ℝ) * ∑ l : Fin n, t l =
          ((D : ℝ) * ∑ l : Fin n, Real.log (μ l)) / Real.log Q := by
        simp only [t, ← sum_div, mul_div_assoc]
      have hA2 : Real.log A₂ ≤ (D : ℝ) * M_sum := by
        have : (D : ℝ) * M_sum = max |Real.log A₁| |Real.log A₂| := by
          dsimp only [M_sum]; field_simp [hD_pos.ne']
        rw [this]; exact (le_abs_self _).trans (le_max_right _ _)
      have h3 : approxWeight S₀ c * Real.log Q + (D : ℝ) * ∑ l : Fin n, Real.log (μ l) ≤
          (D : ℝ) * M_sum := by linarith
      have h4 := div_le_div_of_nonneg_right h3 hlogQ_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hlogQ_pos.ne'] at h4
      have : (D : ℝ) * ∑ l : Fin n, (q.2 l : ℝ) * ε ≤ (D : ℝ) * ∑ l : Fin n, t l :=
        mul_le_mul_of_nonneg_left hgl hD_pos.le
      linarith
    rw [hcw_weight q]
    have hMsum_bd : (M_ch : ℝ) * (M_sum / Real.log Q) ≤ δ₁ / 16 := by
      have h1 : 16 * (N : ℝ) * M_sum / δ₁ ≤ Real.log Q :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogQ_ge
      have h2 : 16 * (N : ℝ) * M_sum ≤ Real.log Q * δ₁ := (div_le_iff₀ hδ₁).mp h1
      have hMN : (M_ch : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMch_le_N
      have hMsum_nn : 0 ≤ M_sum :=
        div_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) hD_pos.le
      have h3 : 16 * (M_ch : ℝ) * M_sum ≤ 16 * (N : ℝ) * M_sum :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN (by norm_num)) hMsum_nn
      rw [mul_div_assoc', div_le_iff₀ hlogQ_pos]
      linarith
    have h1 : (M_ch : ℝ) * (approxWeight S₀ c + (D : ℝ) * ∑ j : Fin n, (q.2 j : ℝ) * ε) ≤
        (D : ℝ) * (δ₁ / 16) := by
      calc (M_ch : ℝ) * (approxWeight S₀ c + (D : ℝ) * ∑ j : Fin n, (q.2 j : ℝ) * ε)
          ≤ (M_ch : ℝ) * ((D : ℝ) * M_sum / Real.log Q) :=
            mul_le_mul_of_nonneg_left hsum_upper (Nat.cast_nonneg _)
        _ = (D : ℝ) * ((M_ch : ℝ) * (M_sum / Real.log Q)) := by ring
        _ ≤ (D : ℝ) * (δ₁ / 16) := mul_le_mul_of_nonneg_left hMsum_bd hD_pos.le
    linarith [mul_pos hD_pos hδ₁]
  -- Enumerate the `N - 1` subsets `J ≠ topBlock` and bound `μ*(N - 2) ≤ tw`
  -- and `tw / μ*(N - 1) ≤ Q^(-δ₁/4)`.
  let topJ : powersetCard (Fin n) p := topBlock hkp
  have hcard_ne : Fintype.card {J : powersetCard (Fin n) p // J ≠ topJ} = N - 1 := by
    rw [Fintype.card_subtype_compl, hcardP, Fintype.card_unique]
  let eSub : Fin (N - 1) ≃ {J : powersetCard (Fin n) p // J ≠ topJ} :=
    (Fintype.equivFinOfCardEq hcard_ne).symm
  let wInit : Fin (N - 1) → Fin N → K := fun a ↦ wVec (eSub a).val
  have hwInit_li : LinearIndependent K wInit := by
    have hliP := (TauCeti.linearIndependent_plucker_comp hy_li p).map' eLin.toLinearMap
      eLin.ker
    exact hliP.comp (fun a : Fin (N - 1) ↦ (eSub a).val)
      (Subtype.val_injective.comp eSub.injective)
  have hwInit_mod (a : Fin (N - 1)) : wInit a ∈ approxModule S₀ Lw (cw q) Q := hw_mod _
  have hwInit_body (a : Fin (N - 1)) :
      (fun I ↦ mixedEmbedding K (wInit a I)) ∈ tw • approxBody Lw (cw q) Q :=
    hw_body _ ((exists_lt_iff_ne_topBlock hkp).mpr (eSub a).property)
  set μw : Fin N → ℝ := fun l ↦
    (approxModule S₀ Lw (cw q) Q).successiveMinimum (approxBody Lw (cw q) Q) l
  have hμw_pos (l : Fin N) : 0 < μw l :=
    successiveMinimum_approx_pos hLw_inf hLw_fin (cw q) hQ_pos l.isLt
  have hμw_mono : Monotone μw := fun i j hij ↦
    successiveMinimum_approx_mono hLw_inf hLw_fin (cw q) hQ_pos hij j.isLt
  have hμw_le : μw ⟨N - 2, by omega⟩ ≤ tw := by
    have hcast : N - 2 + 1 = N - 1 := by omega
    exact Submodule.successiveMinimum_le htw_pos (hwInit_li.comp _ (Fin.cast_injective hcast))
      (fun a ↦ hwInit_mod _) (fun a ↦ hwInit_body _)
  have htw_div : tw / μw ⟨N - 1, by omega⟩ ≤ Q ^ (-(δ₁ / 4)) := by
    have ⟨hMw1, _⟩ := hMink_w (cw q) hQ_pos
    let ilast : Fin N := ⟨N - 1, by omega⟩
    have hprod_split : ∏ l : Fin N, μw l = μw ilast * ∏ l ∈ univ.erase ilast, μw l :=
      (mul_prod_erase univ μw (mem_univ ilast)).symm
    have hrest_le : ∏ l ∈ univ.erase ilast, μw l ≤ tw ^ (N - 1) := by
      calc ∏ l ∈ univ.erase ilast, μw l
          ≤ ∏ _ ∈ univ.erase ilast, tw :=
            prod_le_prod₀ (fun l _ ↦ (hμw_pos l).le) fun l hl ↦ by
              have hne : l.val ≠ N - 1 := fun h ↦ (mem_erase.mp hl).1 (Fin.ext h)
              have hle_idx : l ≤ ⟨N - 2, by omega⟩ := by simp [Fin.le_def]; omega
              exact (hμw_mono hle_idx).trans hμw_le
        _ = tw ^ (N - 1) := by rw [prod_const, card_erase_of_mem (mem_univ ilast), card_fin]
    have hμw_last_lo : A₁w ^ ((1 : ℝ) / D) * Q ^ ((3 / 8 : ℝ) * δ₁) / tw ^ (N - 1) ≤ μw ilast := by
      have hprod_ge : A₁w * Q ^ ((D : ℝ) * (3 / 8 : ℝ) * δ₁) ≤ (∏ l : Fin N, μw l) ^ D := by
        refine (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hQ_gt1.le (by linarith [hwt_le]))
          hA₁w_pos.le).trans hMw1
      have hroot : A₁w ^ ((1 : ℝ) / D) * Q ^ ((3 / 8 : ℝ) * δ₁) ≤ ∏ l : Fin N, μw l := by
        have h1 := Real.rpow_le_rpow (by positivity) hprod_ge (by positivity : (0 : ℝ) ≤ 1 / D)
        rw [Real.mul_rpow hA₁w_pos.le (Real.rpow_pos_of_pos hQ_pos _).le,
          ← Real.rpow_mul hQ_pos.le, ← Real.rpow_natCast,
          ← Real.rpow_mul (prod_nonneg fun l _ ↦ (hμw_pos l).le)] at h1
        have hD1 : (D : ℝ) * (1 / D) = 1 := mul_one_div_cancel hD_pos.ne'
        have hD2 : (D : ℝ) * (3 / 8 : ℝ) * δ₁ * (1 / D) = (3 / 8 : ℝ) * δ₁ := by
          field_simp [hD_pos.ne']
        rw [hD1, hD2, Real.rpow_one] at h1
        exact h1
      rw [div_le_iff₀ (pow_pos htw_pos _)]
      calc A₁w ^ ((1 : ℝ) / D) * Q ^ ((3 / 8 : ℝ) * δ₁)
          ≤ μw ilast * ∏ l ∈ univ.erase ilast, μw l := hprod_split ▸ hroot
        _ ≤ μw ilast * tw ^ (N - 1) := mul_le_mul_of_nonneg_left hrest_le (hμw_pos ilast).le
    rw [div_le_iff₀ (hμw_pos ilast)]
    have htwN_eq : tw * tw ^ (N - 1) = tw ^ N := by
      rw [← pow_succ', show N - 1 + 1 = N by omega]
    have hkey : tw ^ N ≤ A₁w ^ ((1 : ℝ) / D) * Q ^ ((3 / 8 : ℝ) * δ₁) * Q ^ (-(δ₁ / 4)) := by
      rw [← Real.log_le_log_iff (pow_pos htw_pos N) (by positivity)]
      rw [Real.log_pow, Real.log_mul hCw_pos.ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
        Real.log_rpow hQ_pos, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hQ_pos _).ne',
        Real.log_mul (Real.rpow_pos_of_pos hA₁w_pos _).ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
        Real.log_rpow hA₁w_pos, Real.log_rpow hQ_pos, Real.log_rpow hQ_pos]
      have h1 : 16 * (|Real.log A₁w| / D + (N : ℝ) * Real.log C_w) / δ₁ ≤ Real.log Q :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hlogQ_ge
      have h2 : 16 * (|Real.log A₁w| / D + (N : ℝ) * Real.log C_w) ≤ Real.log Q * δ₁ :=
        (div_le_iff₀ hδ₁).mp h1
      have hA1w_lo : -(|Real.log A₁w| / D) ≤ Real.log A₁w * (1 / D) := by
        have := neg_le_of_abs_le (le_rfl : |Real.log A₁w| ≤ |Real.log A₁w|)
        have h := div_le_div_of_nonneg_right this hD_pos.le
        rw [neg_div] at h
        linarith [show Real.log A₁w * (1 / D) = Real.log A₁w / D by ring]
      have hNpε : (N : ℝ) * ((p : ℝ) * ε) ≤ δ₁ / 16 := by
        have hpn' : (p : ℝ) ≤ n := Nat.cast_le.mpr hpn
        dsimp only [ε]
        calc (N : ℝ) * ((p : ℝ) * (δ₁ / (16 * (N : ℝ) * n)))
            ≤ (N : ℝ) * ((n : ℝ) * (δ₁ / (16 * (N : ℝ) * n))) := by
              gcongr
          _ = δ₁ / 16 := by field_simp [hN_pos.ne', hn_pos.ne']
      have hNlog : (N : ℝ) * (Real.log C_w + (p : ℝ) * ε * Real.log Q) =
          (N : ℝ) * Real.log C_w + ((N : ℝ) * ((p : ℝ) * ε)) * Real.log Q := by ring
      rw [hNlog]
      have : ((N : ℝ) * ((p : ℝ) * ε)) * Real.log Q ≤ (δ₁ / 16) * Real.log Q :=
        mul_le_mul_of_nonneg_right hNpε hlogQ_pos.le
      linarith
    have hmul_pos := pow_pos htw_pos (N - 1)
    have h1 := mul_le_mul_of_nonneg_right hμw_last_lo (Real.rpow_pos_of_pos hQ_pos (-(δ₁ / 4))).le
    have h2 : tw * tw ^ (N - 1) ≤ (μw ilast * Q ^ (-(δ₁ / 4))) * tw ^ (N - 1) := by
      have h3 : A₁w ^ ((1 : ℝ) / D) * Q ^ ((3 / 8 : ℝ) * δ₁) * Q ^ (-(δ₁ / 4)) =
          (A₁w ^ ((1 : ℝ) / D) * Q ^ ((3 / 8 : ℝ) * δ₁) / tw ^ (N - 1) * Q ^ (-(δ₁ / 4))) *
            tw ^ (N - 1) := by field_simp [hmul_pos.ne']
      rw [htwN_eq]
      exact hkey.trans (h3.trans_le (mul_le_mul_of_nonneg_right h1 hmul_pos.le))
    have h3 := le_of_mul_le_mul_right h2 hmul_pos
    linarith
  have hμw_gap : μw ⟨N - 2, by omega⟩ / μw ⟨N - 1, by omega⟩ ≤ Q ^ (-(δ₁ / 4)) :=
    (div_le_div_of_nonneg_right hμw_le (hμw_pos _).le).trans htw_div
  have htw_lt : tw < μw ⟨N - 1, by omega⟩ := by
    have hlt1 : Q ^ (-(δ₁ / 4)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hQ_gt1 (by linarith)
    exact (div_lt_one (hμw_pos _)).mp (htw_div.trans_lt hlt1)
  -- Pick a realizing basis `z*` for `(Lw, cw q)` and identify its hyperplane with
  -- `eLin '' wedgeSpan k p y`.
  obtain ⟨zw, hzw_li, hzw_mod, hzw_body⟩ := exists_realizing_basis hLw_inf hLw_fin (cw q) hQ_pos
  have hspan_w : Submodule.span K (Set.range wInit) =
      Submodule.span K (zw '' {l : Fin N | l.val < N - 1}) :=
    span_range_eq_span_init_of_lt_last hN2 hLw_inf hLw_fin hQ_pos htw_pos hwInit_li hwInit_mod
      hwInit_body htw_lt hzw_li hzw_mod hzw_body
  have hQq_le : Q_q q ≤ Q :=
    ((single_le_sum (f := Q_q) (fun r _ ↦ zero_le_one.trans (hQq1 r)) (mem_univ q)).trans
      (le_max_right _ _)).trans hQ_ge
  have hmem_Tq := hTq_cov q hQq_le hμw_gap hzw_li hzw_mod hzw_body
  have hwedge_eq : (wedgeSpan k p y).map eLin.toLinearMap =
      Submodule.span K (Set.range wInit) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap, TauCeti.wedgeSpan_le_iff]
      intro J hJ
      have hne : J ≠ topJ := (exists_lt_iff_ne_topBlock hkp).mp hJ
      rw [Submodule.mem_comap]
      exact Submodule.subset_span ⟨eSub.symm ⟨J, hne⟩, by simp [wInit, wVec]⟩
    · rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨plucker (y ∘ ofFinEmbEquiv.symm (eSub a).val),
        TauCeti.plucker_comp_mem_wedgeSpan y
          ((exists_lt_iff_ne_topBlock hkp).mpr (eSub a).property), rfl⟩
  have hwedge_mem_Tw : wedgeSpan k p y ∈ T_w := by
    refine mem_image.mpr ⟨Submodule.span K (zw '' {l : Fin N | l.val < N - 1}),
      mem_biUnion.mpr ⟨q, mem_univ q, hmem_Tq⟩, ?_⟩
    rw [← hspan_w, ← hwedge_eq]
    ext u
    simp
  let eC : Fin (Fintype.card (Fin n)) ≃o Fin n := Fin.castOrderIso (Fintype.card_fin n)
  let yc : Fin (Fintype.card (Fin n)) → Fin n → K := y ∘ eC
  have hyc_li : LinearIndependent K yc := hy_li.comp eC eC.injective
  have hwedge_yc : wedgeSpan k p yc = wedgeSpan k p y := by
    apply le_antisymm
    · rw [TauCeti.wedgeSpan_le_iff]
      intro Jc hJc
      let J : powersetCard (Fin n) p := Set.powersetCard.map p eC.toEmbedding Jc
      have hord : ofFinEmbEquiv.symm J = (ofFinEmbEquiv.symm Jc).trans eC.toOrderEmbedding :=
        Set.powersetCard.ofFinEmbEquiv_symm_map_orderIso eC Jc
      have hcomp : yc ∘ ofFinEmbEquiv.symm Jc = y ∘ ofFinEmbEquiv.symm J := by
        ext a l; simp [yc, hord]
      rw [hcomp]
      obtain ⟨j, hj, hjk⟩ := hJc
      exact TauCeti.plucker_comp_mem_wedgeSpan y
        ⟨eC j, mem_map.mpr ⟨j, hj, rfl⟩, by simpa [eC] using hjk⟩
    · rw [TauCeti.wedgeSpan_le_iff]
      intro J hJ
      let Jc : powersetCard (Fin (Fintype.card (Fin n))) p :=
        Set.powersetCard.map p eC.symm.toEmbedding J
      have hord :
          ofFinEmbEquiv.symm Jc = (ofFinEmbEquiv.symm J).trans eC.symm.toOrderEmbedding :=
        Set.powersetCard.ofFinEmbEquiv_symm_map_orderIso eC.symm J
      have hcomp : y ∘ ofFinEmbEquiv.symm J = yc ∘ ofFinEmbEquiv.symm Jc := by
        ext a l; simp [yc, hord]
      rw [hcomp]
      obtain ⟨j, hj, hjk⟩ := hJ
      exact TauCeti.plucker_comp_mem_wedgeSpan yc
        ⟨eC.symm j, mem_map.mpr ⟨j, hj, rfl⟩, by simpa [eC] using hjk⟩
  have hrec : recover (wedgeSpan k p y) = Submodule.span K (y '' {l : Fin n | l.val < k}) := by
    have hex : ∃ y' : Fin (Fintype.card (Fin n)) → Fin n → K, LinearIndependent K y' ∧
        wedgeSpan k p y' = wedgeSpan k p y := ⟨yc, hyc_li, hwedge_yc⟩
    simp only [recover, hex, ↓reduceDIte]
    have h1 := (TauCeti.wedgeSpan_eq_wedgeSpan_iff hex.choose_spec.1 hyc_li hkp_card).mp
      (hex.choose_spec.2.trans hwedge_yc.symm)
    rw [h1]
    congr 1
    ext v
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨eC l, by simpa [eC] using hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨eC.symm l, by simpa [eC] using hl, by simp [yc]⟩
  rw [← hy_span, ← hrec]
  exact mem_image_of_mem recover hwedge_mem_Tw

/-- **Parametric Subspace Theorem** (Bombieri–Gubler, Theorem 7.5.13):
for a number field `K`, dimension `n ≥ 2`, finite set of finite places `S₀`, linearly independent
linear forms `L v`, and negative-weight exponents `approxWeight S₀ c < 0`, there exist `Q₁` and a
finite set `T` of proper subspaces of `K^n` such that `approxSpan S₀ L c Q ≤ W` for some `W ∈ T`
whenever `Q ≥ Q₁`. -/
theorem parametric_subspace_theorem {n : ℕ} (hn : 2 ≤ n)
    (S₀ : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K))
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    (c : AbsoluteValue K ℝ → Fin n → ℝ)
    (hc : approxWeight S₀ c < 0) :
    ∃ (Q₁ : ℝ) (T : Finset (Submodule K (Fin n → K))),
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ Q : ℝ, Q₁ ≤ Q → ∃ W ∈ T, approxSpan S₀ L c Q ≤ W := by
  classical
  let D : ℕ := finrank ℚ K
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  let η : ℝ := -approxWeight S₀ c
  have hη_pos : 0 < η := neg_pos.mpr hc
  let δ₁ : ℝ := η / (2 * (D : ℝ) * (n : ℝ) ^ 2)
  have hδ₁_pos : 0 < δ₁ := by positivity
  -- Eventual properness: `∃ Q_prop, ∀ Q ≥ Q_prop, finrank (approxSpan S₀ L c Q) < n`.
  obtain ⟨Q_prop, hQ_prop⟩ :=
    Filter.eventually_atTop.mp (eventually_finrank_approxSpan_lt hLinf hLfin hc)
  -- Minkowski lower bound for `μ_{n-1}(Q)`.
  obtain ⟨A₁, _, hA₁_pos, _, hMink⟩ := minkowski_prod_successiveMinimum_bounds S₀ hLinf hLfin
  -- For every `k : Fin n` with `1 ≤ k.1`, obtain `(Q_k, T_k)` from exterior-power descent.
  let KIdx := {k : Fin n // 1 ≤ k.val}
  have hdesc (k : KIdx) :=
    exists_finset_subspaces_of_gap_at hn k.property k.val.isLt S₀ hLinf hLfin c hδ₁_pos
  choose Q_k T_k hQk1 hTk_prop hTk_cov using hdesc
  let T : Finset (Submodule K (Fin n → K)) := insert ⊥ (Finset.univ.biUnion T_k)
  have hT_prop : ∀ W ∈ T, W ≠ ⊤ := by
    intro W hW
    rcases mem_insert.mp hW with rfl | hW'
    · intro htop
      have hdim : finrank K (⊥ : Submodule K (Fin n → K)) = 0 := finrank_bot K _
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
      omega
    · obtain ⟨k, -, hWk⟩ := mem_biUnion.mp hW'
      exact hTk_prop k W hWk
  let M_gap : ℝ := max 1 (2 * |Real.log A₁| / η)
  let Q₁ : ℝ := max (max (Real.exp M_gap) Q_prop) (∑ k : KIdx, Q_k k)
  refine ⟨Q₁, T, hT_prop, fun Q hQ_ge ↦ ?_⟩
  have hQ_exp : Real.exp M_gap ≤ Q := ((le_max_left _ _).trans (le_max_left _ _)).trans hQ_ge
  have hQ_prop_le : Q_prop ≤ Q := ((le_max_right _ _).trans (le_max_left _ _)).trans hQ_ge
  have hQ_gt1 : 1 < Q :=
    (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le (le_max_left _ _))).trans_le hQ_exp
  have hQ_pos : 0 < Q := zero_lt_one.trans hQ_gt1
  have hlogQ_ge : M_gap ≤ Real.log Q := (Real.le_log_iff_exp_le hQ_pos).mpr hQ_exp
  have hlogQ_pos : 0 < Real.log Q := (zero_lt_one.trans_le (le_max_left _ _)).trans_le hlogQ_ge
  let r : ℕ := finrank K (approxSpan S₀ L c Q)
  have hr_lt : r < n := by simpa only [Fintype.card_fin] using hQ_prop Q hQ_prop_le
  by_cases hr0 : r = 0
  · refine ⟨⊥, mem_insert_self ⊥ _, ?_⟩
    rw [Submodule.finrank_eq_zero.mp hr0]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    set μ : Fin n → ℝ := fun l ↦
      (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l
    have hμ_pos (l : Fin n) : 0 < μ l := successiveMinimum_approx_pos hLinf hLfin c hQ_pos l.isLt
    have hμ_mono : Monotone μ := fun i j hij ↦
      successiveMinimum_approx_mono hLinf hLfin c hQ_pos hij j.isLt
    -- Since `r = #{l | μ l ≤ 1}` and `μ` is monotone, `μ (r - 1) ≤ 1`.
    have hμ_r : μ ⟨r - 1, by omega⟩ ≤ 1 := by
      have hcard := finrank_approxSpan hLinf hLfin c hQ_pos
      have hfilt : (univ.filter fun l : Fin n ↦ μ l ≤ 1).card = r := by
        dsimp only [r]
        rw [hcard]
        refine Finset.card_bij (fun l _ ↦ Fin.cast (Fintype.card_fin n).symm l)
          (fun l hl ↦ by simpa [μ] using hl)
          (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
          (fun l hl ↦ ⟨Fin.cast (Fintype.card_fin n) l, by simpa [μ] using hl, by ext; rfl⟩)
      by_contra hgt1
      push Not at hgt1
      have hsub : (univ.filter fun l : Fin n ↦ μ l ≤ 1) ⊆
          (univ.filter fun l : Fin n ↦ l.val < r - 1) := by
        intro l hl
        refine mem_filter.mpr ⟨mem_univ l, ?_⟩
        by_contra hge
        push Not at hge
        have := (hμ_mono (show ⟨r - 1, by omega⟩ ≤ l from hge)).trans (mem_filter.mp hl).2
        linarith
      have hle_card := Finset.card_le_card hsub
      have hlt_card : (univ.filter fun l : Fin n ↦ l.val < r - 1).card = r - 1 :=
        (Fin.card_filter_val_lt).trans (min_eq_right (by omega))
      omega
    -- Minkowski gives `μ (n - 1) ≥ Q ^ (η / (2 * D * n))`.
    have hμ_last_ge : Q ^ (η / (2 * (D : ℝ) * n)) ≤ μ ⟨n - 1, by omega⟩ := by
      have ⟨hM1, _⟩ := hMink c hQ_pos
      have hprod_le : (∏ l : Fin n, μ l) ^ D ≤ μ ⟨n - 1, by omega⟩ ^ (D * n) := by
        have h1 : ∏ l : Fin n, μ l ≤ μ ⟨n - 1, by omega⟩ ^ n := by
          calc ∏ l : Fin n, μ l
              ≤ ∏ _ : Fin n, μ ⟨n - 1, by omega⟩ :=
                prod_le_prod₀ (fun l _ ↦ (hμ_pos l).le) fun l _ ↦
                  hμ_mono (show l ≤ ⟨n - 1, by omega⟩ from by simp [Fin.le_def]; omega)
            _ = μ ⟨n - 1, by omega⟩ ^ n := by simp
        calc (∏ l : Fin n, μ l) ^ D
            ≤ (μ ⟨n - 1, by omega⟩ ^ n) ^ D :=
              pow_le_pow_left₀ (prod_nonneg fun l _ ↦ (hμ_pos l).le) h1 D
          _ = μ ⟨n - 1, by omega⟩ ^ (D * n) := by rw [← pow_mul, mul_comm]
      have h1 : A₁ * Q ^ η ≤ μ ⟨n - 1, by omega⟩ ^ (D * n) := hM1.trans hprod_le
      have hlog := Real.log_le_log (mul_pos hA₁_pos (Real.rpow_pos_of_pos hQ_pos _)) h1
      rw [Real.log_mul hA₁_pos.ne' (Real.rpow_pos_of_pos hQ_pos _).ne',
        Real.log_rpow hQ_pos, Real.log_pow, Nat.cast_mul] at hlog
      have hA1_bd : 2 * |Real.log A₁| / η ≤ Real.log Q := (le_max_right _ _).trans hlogQ_ge
      have hA1_mul : 2 * |Real.log A₁| ≤ Real.log Q * η := (div_le_iff₀ hη_pos).mp hA1_bd
      have habs := neg_le_of_abs_le (le_rfl : |Real.log A₁| ≤ |Real.log A₁|)
      have hhalf : (η / 2) * Real.log Q ≤ (D : ℝ) * n * Real.log (μ ⟨n - 1, by omega⟩) := by
        linarith
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hQ_pos _) (hμ_pos _), Real.log_rpow hQ_pos]
      have hDn_pos : (0 : ℝ) < (D : ℝ) * n := mul_pos hD_pos hn_pos
      calc η / (2 * (D : ℝ) * n) * Real.log Q
          = ((η / 2) * Real.log Q) / ((D : ℝ) * n) := by ring
        _ ≤ ((D : ℝ) * n * Real.log (μ ⟨n - 1, by omega⟩)) / ((D : ℝ) * n) :=
            div_le_div_of_nonneg_right hhalf hDn_pos.le
        _ = Real.log (μ ⟨n - 1, by omega⟩) := mul_div_cancel_left₀ _ hDn_pos.ne'
    -- Find `k ∈ {r, …, n - 1}` with `μ (k - 1) / μ k ≤ Q ^ (-δ₁)` by telescoping.
    have hex_k : ∃ k : KIdx, r ≤ k.val.val ∧
        μ ⟨k.val.val - 1, by omega⟩ / μ k.val ≤ Q ^ (-δ₁) := by
      by_contra hno
      push Not at hno
      have htel : ∏ j ∈ Finset.Ico r n,
          ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (j - 1) /
            (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) j) =
          μ ⟨r - 1, by omega⟩ / μ ⟨n - 1, by omega⟩ := by
        have hgen : ∀ m : ℕ, m ≤ n - r →
            ∏ j ∈ Finset.Ico r (r + m),
              ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (j - 1) /
                (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) j) =
              (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (r - 1) /
                (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (r + m - 1) := by
          intro m
          induction m with
          | zero =>
            intro _
            rw [add_zero, Finset.Ico_self, Finset.prod_empty,
              div_self (successiveMinimum_approx_pos hLinf hLfin c hQ_pos (by omega)).ne']
          | succ m ih =>
            intro hm
            rw [← add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right r m), ih (by omega)]
            have hpos_m : 0 < (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q)
                (r + m - 1) :=
              successiveMinimum_approx_pos hLinf hLfin c hQ_pos (by omega)
            have hsub : r + m + 1 - 1 = r + m := by omega
            rw [hsub]
            exact div_mul_div_cancel₀ hpos_m.ne'
        have h := hgen (n - r) le_rfl
        rw [Nat.add_sub_of_le hr_lt.le] at h
        exact h
      have hgt : Q ^ (-(((n - r : ℕ) : ℝ) * δ₁)) < μ ⟨r - 1, by omega⟩ / μ ⟨n - 1, by omega⟩ := by
        rw [← htel]
        have hne : (Finset.Ico r n).Nonempty := Finset.nonempty_Ico.mpr hr_lt
        have hfac_pos (j : ℕ) (hj : j ∈ Finset.Ico r n) :
            0 < (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (j - 1) /
              (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) j :=
          div_pos (successiveMinimum_approx_pos hLinf hLfin c hQ_pos
              (by have := (Finset.mem_Ico.mp hj).2; omega))
            (successiveMinimum_approx_pos hLinf hLfin c hQ_pos (Finset.mem_Ico.mp hj).2)
        rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hQ_pos _) (prod_pos hfac_pos),
          Real.log_rpow hQ_pos, Real.log_prod fun j hj ↦ (hfac_pos j hj).ne']
        calc -(((n - r : ℕ) : ℝ) * δ₁) * Real.log Q
            = ∑ _ ∈ Finset.Ico r n, (-δ₁ * Real.log Q) := by
              rw [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
          _ < ∑ j ∈ Finset.Ico r n, Real.log
                ((approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (j - 1) /
                  (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) j) := by
              refine Finset.sum_lt_sum_of_nonempty hne fun j hj ↦ ?_
              have hjr : r ≤ j := (Finset.mem_Ico.mp hj).1
              have hjn : j < n := (Finset.mem_Ico.mp hj).2
              rw [← Real.log_rpow hQ_pos]
              exact Real.log_lt_log (Real.rpow_pos_of_pos hQ_pos _)
                (hno ⟨⟨j, hjn⟩, hr1.trans hjr⟩ hjr)
      have hle : μ ⟨r - 1, by omega⟩ / μ ⟨n - 1, by omega⟩ ≤ Q ^ (-(η / (2 * (D : ℝ) * n))) := by
        rw [Real.rpow_neg hQ_pos.le, div_le_iff₀ (hμ_pos _), mul_comm _ (μ _), ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hQ_pos _)]
        calc μ ⟨r - 1, by omega⟩ * Q ^ (η / (2 * (D : ℝ) * n))
            ≤ 1 * μ ⟨n - 1, by omega⟩ :=
              mul_le_mul hμ_r hμ_last_ge (Real.rpow_pos_of_pos hQ_pos _).le zero_le_one
          _ = μ ⟨n - 1, by omega⟩ := one_mul _
      have hexp : -(η / (2 * (D : ℝ) * n)) ≤ -(((n - r : ℕ) : ℝ) * δ₁) := by
        have hnr : ((n - r : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le n r)
        dsimp only [δ₁]
        have h1 : ((n - r : ℕ) : ℝ) * (η / (2 * (D : ℝ) * (n : ℝ) ^ 2)) ≤
            (n : ℝ) * (η / (2 * (D : ℝ) * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hnr (by positivity)
        have h2 : (n : ℝ) * (η / (2 * (D : ℝ) * (n : ℝ) ^ 2)) = η / (2 * (D : ℝ) * n) := by
          field_simp [hD_pos.ne', hn_pos.ne']
        linarith
      have hcontra := hgt.trans_le (hle.trans (Real.rpow_le_rpow_of_exponent_le hQ_gt1.le hexp))
      exact lt_irrefl _ hcontra
    obtain ⟨k, hrk, hgap_k⟩ := hex_k
    obtain ⟨x, hx_li, hx_mod, hx_body⟩ := exists_realizing_basis hLinf hLfin c hQ_pos
    have hQk_le : Q_k k ≤ Q :=
      ((single_le_sum (f := Q_k) (fun k' _ ↦ zero_le_one.trans (hQk1 k')) (mem_univ k)).trans
        (le_max_right _ _)).trans hQ_ge
    have hmem_Tk := hTk_cov k hQk_le hgap_k hx_li hx_mod hx_body
    refine ⟨Submodule.span K (x '' {l : Fin n | l.val < k.val.val}),
      mem_insert_of_mem (mem_biUnion.mpr ⟨k, mem_univ k, hmem_Tk⟩), ?_⟩
    have hspan_r := approxSpan_eq_span_image hLinf hLfin c hQ_pos
      (x := x ∘ Fin.cast (Fintype.card_fin n))
      (hx_li.comp _ (Fin.cast_injective _)) (fun l ↦ hx_mod _)
      (fun l ↦ by simpa using hx_body (Fin.cast (Fintype.card_fin n) l))
    rw [hspan_r]
    refine Submodule.span_mono ?_
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨Fin.cast (Fintype.card_fin n) l, lt_of_lt_of_le (by simpa [r] using hl) hrk, rfl⟩

end Parametric

end NumberField.SchmidtDescent

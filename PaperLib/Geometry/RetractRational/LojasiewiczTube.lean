/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.ZeroSectionScaling

import PaperLib.Analysis.AnalyticOMinimality.PowerField.PuiseuxWitness

/-!
# Łojasiewicz Polynomial-Decay Tubes in Zariski-Open Neighborhoods

This module establishes quantitative Łojasiewicz polynomial-decay tube inclusions inside
Zariski-open neighborhoods `U` of the zero section `Y × {0}` (`MvPolynomial.zeroSection Y n`) in
`Y × ℝ^n` (`MvPolynomial.zariskiProd Y Set.univ`) over real affine algebraic sets `Y ⊆ σ → ℝ`
under standard Lean axioms:

- **Unpinned polynomial-decay tubes** (`MvPolynomial.exists_lojasiewicz_unpinned_tube`,
  `MvPolynomial.exists_lojasiewicz_two_add_tube`): existence of `c > 0` and `N ≥ 1` such that
  `‖v‖ < c (1 + ‖x‖²)⁻ᴺ |q(x)|` implies `(x, v) ∈ U` (and `‖v‖ < (2 + ‖x‖²)⁻ᴺ |q(x)|` with
  `c = 1`).
- **Origin-pinned polynomial-decay tube** (`MvPolynomial.exists_lojasiewicz_origin_pinned_tube`):
  existence of `N ≥ 1` such that `‖v‖ < ‖x‖ (1 + ‖x‖²)⁻ᴺ |q(x)|` implies `(x, v) ∈ U`.

## Main declarations

- `MvPolynomial.exists_lojasiewicz_unpinned_tube`
- `MvPolynomial.exists_lojasiewicz_two_add_tube`
- `MvPolynomial.exists_lojasiewicz_origin_pinned_tube`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace MvPolynomial

/-! ### 3. Łojasiewicz inequality and polynomial-decay tubes in Zariski-open neighborhoods -/

section LojasiewiczTube

private lemma continuous_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have heq : (fun a : α ↦ ∑ j ∈ insert i s, f j a) = f i + fun a ↦ ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma mvPolynomial_abs_eval_le_pow {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ) :
    ∃ (C : ℝ) (M : ℕ), 1 ≤ C ∧
      ∀ x : σ → ℝ, |eval x P| ≤ C * (1 + ∑ i : σ, x i ^ 2) ^ M := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨max 1 |c|, 0, le_max_left 1 |c|, fun x ↦ ?_⟩
    simp [le_max_right 1 |c|]
  | add p q hp hq =>
    obtain ⟨Cp, Mp, hCp, hp_le⟩ := hp
    obtain ⟨Cq, Mq, hCq, hq_le⟩ := hq
    refine ⟨Cp + Cq, max Mp Mq, by linarith, fun x ↦ ?_⟩
    have hS1 : 1 ≤ 1 + ∑ i : σ, x i ^ 2 :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))
    have hp' : |eval x p| ≤ Cp * (1 + ∑ i : σ, x i ^ 2) ^ max Mp Mq :=
      (hp_le x).trans <| mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hS1 (le_max_left Mp Mq)) (by linarith)
    have hq' : |eval x q| ≤ Cq * (1 + ∑ i : σ, x i ^ 2) ^ max Mp Mq :=
      (hq_le x).trans <| mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hS1 (le_max_right Mp Mq)) (by linarith)
    calc
      |eval x (p + q)| = |eval x p + eval x q| := by rw [map_add]
      _ ≤ |eval x p| + |eval x q| := abs_add_le _ _
      _ ≤ Cp * (1 + ∑ i : σ, x i ^ 2) ^ max Mp Mq +
            Cq * (1 + ∑ i : σ, x i ^ 2) ^ max Mp Mq := add_le_add hp' hq'
      _ = (Cp + Cq) * (1 + ∑ i : σ, x i ^ 2) ^ max Mp Mq := by ring
  | mul_X p i hp =>
    obtain ⟨Cp, Mp, hCp, hp_le⟩ := hp
    refine ⟨Cp, Mp + 1, hCp, fun x ↦ ?_⟩
    have hxi_sq : x i ^ 2 ≤ ∑ j : σ, x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    have hxi_le : |x i| ≤ 1 + ∑ j : σ, x j ^ 2 := by
      have hsq : (|x i| - 1) ^ 2 ≥ 0 := sq_nonneg _
      have habs2 : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
      nlinarith
    have hS0 : 0 ≤ 1 + ∑ j : σ, x j ^ 2 :=
      le_trans zero_le_one (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)))
    calc
      |eval x (p * X i)| = |eval x p| * |x i| := by rw [map_mul, eval_X, abs_mul]
      _ ≤ (Cp * (1 + ∑ j : σ, x j ^ 2) ^ Mp) * (1 + ∑ j : σ, x j ^ 2) :=
        mul_le_mul (hp_le x) hxi_le (abs_nonneg _) (by positivity)
      _ = Cp * (1 + ∑ j : σ, x j ^ 2) ^ (Mp + 1) := by rw [pow_succ, mul_assoc]

private lemma norm_toLp_two_sq {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : ι, x i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

private lemma exists_lojasiewicz_tube_one {σ : Type*} [Fintype σ]
    {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (n : ℕ)
    {U : Set (σ ⊕ Fin n → ℝ)} (hU : IsZariskiOpenIn U (zariskiProd Y univ))
    (hU0 : zeroSection Y n ⊆ U) :
    ∃ (c₁ : ℝ) (M₁ : ℕ), 0 < c₁ ∧ ∀ (x : Y) (v : Fin n → ℝ),
      ‖WithLp.toLp 2 v‖ < c₁ * ((1 + ‖WithLp.toLp 2 x.val‖ ^ 2) ^ M₁)⁻¹ →
        Sum.elim x.val v ∈ U := by
  obtain ⟨Z_U, hZ_U, hU_eq⟩ := isZariskiOpenIn_iff.mp hU
  let W : Set (σ ⊕ Fin n → ℝ) := zariskiProd Y univ ∩ Z_U
  have hW_alg : IsAlgebraicSet ℝ W := (hY.zariskiProd isAlgebraicSet_univ).inter hZ_U
  have hW_closed : IsClosed W := hW_alg.isClosed
  have hW_sa : TauCeti.IsSemialgebraic W := hW_alg.isSemialgebraic
  have hW_disj : ∀ w ∈ W, w ∘ Sum.inr ≠ 0 := by
    intro w ⟨hwP, hwZ⟩ h0
    have hwU : w ∈ U := hU0 (mem_zeroSection_iff.mpr ⟨(mem_zariskiProd_iff.mp hwP).1, h0⟩)
    rw [hU_eq] at hwU
    exact hwU.2 hwZ
  let B : Set (((Fin 1 ⊕ Unit) ⊕ (σ ⊕ Fin n)) → ℝ) :=
    {p | (p ∘ Sum.inr) ∉ W ∨
      1 < p (Sum.inl (Sum.inl 0)) * (1 + ∑ i : σ, p (Sum.inr (Sum.inl i)) ^ 2) ∨
      p (Sum.inl (Sum.inr ())) ≤ ∑ k : Fin n, p (Sum.inr (Sum.inr k)) ^ 2}
  have hB_sa : TauCeti.IsSemialgebraic B := by
    have h1 : TauCeti.IsSemialgebraic
        {p : ((Fin 1 ⊕ Unit) ⊕ (σ ⊕ Fin n)) → ℝ | (p ∘ Sum.inr) ∉ W} :=
      (hW_sa.preimage_comp Sum.inr).compl
    have h2 : TauCeti.IsSemialgebraic {p : ((Fin 1 ⊕ Unit) ⊕ (σ ⊕ Fin n)) → ℝ |
        1 < p (Sum.inl (Sum.inl 0)) * (1 + ∑ i : σ, p (Sum.inr (Sum.inl i)) ^ 2)} := by
      have heq : {p : ((Fin 1 ⊕ Unit) ⊕ (σ ⊕ Fin n)) → ℝ |
            1 < p (Sum.inl (Sum.inl 0)) * (1 + ∑ i : σ, p (Sum.inr (Sum.inl i)) ^ 2)} =
          {p | eval p (1 : MvPolynomial _ ℝ) <
            eval p (X (Sum.inl (Sum.inl 0)) *
              (1 + ∑ i : σ, X (Sum.inr (Sum.inl i)) ^ 2))} := by
        ext p; simp
      rw [heq]
      exact TauCeti.isSemialgebraic_eval_lt _ _
    have h3 : TauCeti.IsSemialgebraic {p : ((Fin 1 ⊕ Unit) ⊕ (σ ⊕ Fin n)) → ℝ |
        p (Sum.inl (Sum.inr ())) ≤ ∑ k : Fin n, p (Sum.inr (Sum.inr k)) ^ 2} := by
      have heq : {p : ((Fin 1 ⊕ Unit) ⊕ (σ ⊕ Fin n)) → ℝ |
            p (Sum.inl (Sum.inr ())) ≤ ∑ k : Fin n, p (Sum.inr (Sum.inr k)) ^ 2} =
          {p | eval p (X (Sum.inl (Sum.inr ())) : MvPolynomial _ ℝ) ≤
            eval p (∑ k : Fin n, X (Sum.inr (Sum.inr k)) ^ 2)} := by
        ext p; simp
      rw [heq]
      exact TauCeti.isSemialgebraic_eval_le _ _
    exact h1.union (h2.union h3)
  let A : Set (Fin 1 ⊕ Unit → ℝ) :=
    {z | 0 < z (Sum.inl 0) ∧ 0 < z (Sum.inr ()) ∧ ∀ w : σ ⊕ Fin n → ℝ, Sum.elim z w ∈ B}
  have hA_sa : TauCeti.IsSemialgebraic A := by
    have ht : TauCeti.IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ | 0 < z (Sum.inl 0)} := by
      simpa using TauCeti.isSemialgebraic_eval_pos (X (Sum.inl 0) : MvPolynomial _ ℝ)
    have hu : TauCeti.IsSemialgebraic {z : Fin 1 ⊕ Unit → ℝ | 0 < z (Sum.inr ())} := by
      simpa using TauCeti.isSemialgebraic_eval_pos (X (Sum.inr ()) : MvPolynomial _ ℝ)
    exact ht.inter (hu.inter hB_sa.setOf_forall_sumElim)
  have hex : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ u : ℝ, Sum.elim (fun _ : Fin 1 ↦ t) (fun _ ↦ u) ∈ A := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    let K_t : Set (σ ⊕ Fin n → ℝ) :=
      W ∩ ({w | t * (1 + ∑ i : σ, w (Sum.inl i) ^ 2) ≤ 1} ∩
        {w | ∑ k : Fin n, w (Sum.inr k) ^ 2 ≤ 1})
    have hK_closed : IsClosed K_t := by
      refine hW_closed.inter (IsClosed.inter ?_ ?_)
      · exact isClosed_le (continuous_const.mul (continuous_const.add
          (continuous_sum_real _ fun i _ ↦ (continuous_apply (Sum.inl i)).pow 2)))
          continuous_const
      · exact isClosed_le
          (continuous_sum_real _ fun k _ ↦ (continuous_apply (Sum.inr k)).pow 2) continuous_const
    let R_b : ℝ := max t⁻¹ 1 + 1
    have hK_compact : IsCompact K_t := by
      refine (isCompact_univ_pi fun _ : σ ⊕ Fin n ↦ isCompact_Icc (a := -R_b) (b := R_b))
        |>.of_isClosed_subset hK_closed fun w ⟨_, hwx, hwv⟩ idx _ ↦ ?_
      have hRb1 : 1 ≤ max t⁻¹ 1 := le_max_right _ _
      have hw_sq_le : w idx ^ 2 ≤ max t⁻¹ 1 := by
        cases idx with
        | inl i =>
          have hi : w (Sum.inl i) ^ 2 ≤ 1 + ∑ j : σ, w (Sum.inl j) ^ 2 := by
            linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (w (Sum.inl j)))
              (Finset.mem_univ i)]
          have hti : t * w (Sum.inl i) ^ 2 ≤ 1 :=
            (mul_le_mul_of_nonneg_left hi ht.le).trans hwx
          exact ((le_inv_mul_iff₀ ht).mpr hti |>.trans_eq (mul_one _)).trans (le_max_left _ _)
        | inr k =>
          exact (Finset.single_le_sum (fun l _ ↦ sq_nonneg (w (Sum.inr l)))
            (Finset.mem_univ k)).trans (hwv.trans hRb1)
      rw [mem_Icc, ← abs_le]
      have hsq_pos : (|w idx| - 1) ^ 2 ≥ 0 := sq_nonneg _
      have habs2 : |w idx| ^ 2 = w idx ^ 2 := sq_abs _
      dsimp only [R_b]
      nlinarith
    let φ : (σ ⊕ Fin n → ℝ) → ℝ := fun w ↦ ∑ k : Fin n, w (Sum.inr k) ^ 2
    have hφ_cont : Continuous φ :=
      continuous_sum_real _ fun k _ ↦ (continuous_apply (Sum.inr k)).pow 2
    rcases K_t.eq_empty_or_nonempty with hK_emp | hK_ne
    · refine ⟨1, ?_⟩
      dsimp only [A, B, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inr]
      refine ⟨ht, one_pos, fun w ↦ ?_⟩
      by_cases hwW : w ∈ W
      · by_cases htx : 1 < t * (1 + ∑ i : σ, w (Sum.inl i) ^ 2)
        · exact Or.inr (Or.inl htx)
        · push Not at htx
          refine Or.inr (Or.inr ?_)
          by_contra hlt
          push Not at hlt
          have hmem : w ∈ K_t := ⟨hwW, htx, hlt.le⟩
          rw [hK_emp] at hmem
          exact hmem
      · exact Or.inl hwW
    · obtain ⟨w₀, hw₀K, hw₀_min⟩ := hK_compact.exists_isMinOn hK_ne hφ_cont.continuousOn
      have hφ_w₀_pos : 0 < φ w₀ := by
        have hnonneg : 0 ≤ φ w₀ := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        refine lt_of_le_of_ne hnonneg fun h0 ↦ hW_disj w₀ hw₀K.1 ?_
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (w₀ (Sum.inr k))).mp
          h0.symm
        ext k
        exact sq_eq_zero_iff.mp (hall0 k (Finset.mem_univ k))
      refine ⟨min 1 (φ w₀), ?_⟩
      dsimp only [A, B, mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inr]
      refine ⟨ht, lt_min one_pos hφ_w₀_pos, fun w ↦ ?_⟩
      by_cases hwW : w ∈ W
      · by_cases htx : 1 < t * (1 + ∑ i : σ, w (Sum.inl i) ^ 2)
        · exact Or.inr (Or.inl htx)
        · push Not at htx
          refine Or.inr (Or.inr ?_)
          by_cases hv1 : φ w ≤ 1
          · exact (min_le_right 1 (φ w₀)).trans (hw₀_min ⟨hwW, htx, hv1⟩)
          · push Not at hv1
            exact (min_le_left 1 (φ w₀)).trans hv1.le
      · exact Or.inl hwW
  obtain ⟨u, hu_puis, hu_ev⟩ :=
    Real.exists_puiseux_witness_of_semialgebraic hA_sa (fun _ : Fin 1 ↦ Real.isPuiseuxAtZero_id) hex
  have hu_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < u t := hu_ev.mono fun _ ht ↦ ht.2.1
  have hu_ne_zero : ¬ u =ᶠ[𝓝[>] 0] 0 := by
    intro h0
    have hfalse : ∀ᶠ _ : ℝ in 𝓝[>] 0, False := by
      filter_upwards [hu_pos, h0] with t ht ht0
      simp [ht0] at ht
    exact hfalse.exists.choose_spec
  obtain ⟨r, c, hc_ne, htend⟩ := hu_puis.tendsto_div_rpow hu_ne_zero
  have hc_pos : 0 < c := by
    have hc_nonneg : 0 ≤ c := ge_of_tendsto htend <| by
      filter_upwards [hu_pos, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      exact div_nonneg ht.le (Real.rpow_pos_of_pos ht0 _).le
    exact lt_of_le_of_ne hc_nonneg hc_ne.symm
  have hev_comb : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Sum.elim (fun _ : Fin 1 ↦ t) (fun _ ↦ u t) ∈ A ∧ c / 2 < u t / t ^ (r : ℝ) :=
    hu_ev.and (htend.eventually (Ioi_mem_nhds (half_lt_self hc_pos)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_comb
  let δ : ℝ := min δ₁ 1
  have hδ_pos : 0 < δ := lt_min hδ₁_pos one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (r : ℝ)
  let c_sq : ℝ := (c / 2) * (δ / 2) ^ M₁
  have hc_sq_pos : 0 < c_sq := mul_pos (half_pos hc_pos) (pow_pos (half_pos hδ_pos) M₁)
  let c₁ : ℝ := min 1 c_sq
  have hc₁_pos : 0 < c₁ := lt_min one_pos hc_sq_pos
  refine ⟨c₁, M₁, hc₁_pos, fun x v hv_lt ↦ ?_⟩
  by_contra hnotU
  have hmem_W : Sum.elim x.val v ∈ W := by
    refine ⟨sumElim_mem_zariskiProd_iff.mpr ⟨x.property, mem_univ v⟩, ?_⟩
    by_contra hnotZ
    exact hnotU (hU_eq ▸ ⟨sumElim_mem_zariskiProd_iff.mpr ⟨x.property, mem_univ v⟩, hnotZ⟩)
  let S_x : ℝ := 1 + ∑ i : σ, x.val i ^ 2
  have hSx_ge1 : 1 ≤ S_x :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x.val i))
  have hSx_pos : 0 < S_x := lt_of_lt_of_le one_pos hSx_ge1
  let t₀ : ℝ := (δ / 2) * S_x⁻¹
  have ht₀_pos : 0 < t₀ := mul_pos (half_pos hδ_pos) (inv_pos.mpr hSx_pos)
  have ht₀_le_half : t₀ ≤ δ / 2 :=
    mul_le_of_le_one_right (half_pos hδ_pos).le (inv_le_one_of_one_le₀ hSx_ge1)
  have ht₀_lt_δ₁ : t₀ < δ₁ :=
    lt_of_le_of_lt ht₀_le_half ((half_lt_self hδ_pos).trans_le (min_le_left _ _))
  have ht₀_le1 : t₀ ≤ 1 := ht₀_le_half.trans (by linarith)
  obtain ⟨ht₀_A, ht₀_div⟩ := hδ₁_sub ⟨ht₀_pos, ht₀_lt_δ₁⟩
  have ht₀_Sx_le1 : t₀ * S_x ≤ 1 := by
    have heq : t₀ * S_x = δ / 2 := by
      dsimp only [t₀]
      rw [mul_assoc, inv_mul_cancel₀ hSx_pos.ne', mul_one]
    linarith
  have hu_le_v : u t₀ ≤ ∑ k : Fin n, v k ^ 2 := by
    have hB_mem := ht₀_A.2.2 (Sum.elim x.val v)
    dsimp only [B, mem_ofPred_eq] at hB_mem
    rcases hB_mem with hnotW | hgt1 | hle
    · exact False.elim (hnotW hmem_W)
    · exfalso
      have hgt1' : 1 < t₀ * S_x := by simpa [S_x] using hgt1
      linarith
    · simpa using hle
  have hrpow_pos : 0 < t₀ ^ (r : ℝ) := Real.rpow_pos_of_pos ht₀_pos _
  have hu_gt : (c / 2) * t₀ ^ (r : ℝ) < u t₀ := (lt_div_iff₀ hrpow_pos).mp ht₀_div
  have hpow_le : t₀ ^ M₁ ≤ t₀ ^ (r : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht₀_pos ht₀_le1 hM₁
  have hv_sq_ge : c_sq * (S_x ^ M₁)⁻¹ ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [norm_toLp_two_sq]
    have ht₀_pow : (c / 2) * t₀ ^ M₁ = c_sq * (S_x ^ M₁)⁻¹ := by
      dsimp only [t₀, c_sq]
      rw [mul_pow, inv_pow, mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hpow_le (half_pos hc_pos).le]
  have hSx_eq : S_x = 1 + ‖WithLp.toLp 2 x.val‖ ^ 2 := by rw [norm_toLp_two_sq]
  rw [hSx_eq] at hv_sq_ge
  let invP : ℝ := ((1 + ‖WithLp.toLp 2 x.val‖ ^ 2) ^ M₁)⁻¹
  have hinvP_pos : 0 < invP := inv_pos.mpr (pow_pos (hSx_eq ▸ hSx_pos) M₁)
  have hinvP_le1 : invP ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hSx_eq ▸ hSx_ge1))
  have hc₁_le1 : c₁ ≤ 1 := min_le_left _ _
  have hc₁_le_csq : c₁ ≤ c_sq := min_le_right _ _
  have hlhs_sq_le : (c₁ * invP) ^ 2 ≤ c_sq * invP := by
    calc
      (c₁ * invP) ^ 2 = (c₁ * c₁) * (invP * invP) := by ring
      _ ≤ c₁ * invP := by
        have h1 : c₁ * c₁ ≤ c₁ := mul_le_of_le_one_right hc₁_pos.le hc₁_le1
        have h2 : invP * invP ≤ invP := mul_le_of_le_one_right hinvP_pos.le hinvP_le1
        exact mul_le_mul h1 h2 (by positivity) hc₁_pos.le
      _ ≤ c_sq * invP := mul_le_mul_of_nonneg_right hc₁_le_csq hinvP_pos.le
  have hv_norm_sq_lt : ‖WithLp.toLp 2 v‖ ^ 2 < (c₁ * invP) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hv_lt
  linarith

private lemma exists_regularFunction_abs_le_pow {σ : Type*} [Fintype σ]
    {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) {q : Y → ℝ} (hq : IsRegularFunction q) :
    ∃ (C₂ : ℝ) (M₂ : ℕ), 0 < C₂ ∧
      ∀ x : Y, |q x| ≤ C₂ * (1 + ‖WithLp.toLp 2 x.val‖ ^ 2) ^ M₂ := by
  obtain ⟨P_q, Q_q, _, hQ_ne, hq_div⟩ := hq.exists_eval_div_isSumSq
  obtain ⟨C_P, M_P, hC_P, hP_le⟩ := mvPolynomial_abs_eval_le_pow P_q
  let U_Q : Set (σ ⊕ Fin 1 → ℝ) :=
    {z ∈ zariskiProd Y (univ : Set (Fin 1 → ℝ)) |
      eval z (X (Sum.inr 0) - rename Sum.inl Q_q) ≠ 0}
  have hU_Q_open : IsZariskiOpenIn U_Q (zariskiProd Y univ) :=
    isZariskiOpenIn_iff_exists_eval_ne_zero.mpr ⟨X (Sum.inr 0) - rename Sum.inl Q_q, rfl⟩
  have hU_Q_zero : zeroSection Y 1 ⊆ U_Q := by
    intro z hz
    refine ⟨zeroSection_subset_zariskiProd_univ Y 1 hz, ?_⟩
    have hz0 : z (Sum.inr 0) = 0 := congrFun (mem_zeroSection_iff.mp hz).2 0
    simp only [map_sub, eval_X, eval_rename, hz0, zero_sub, neg_ne_zero]
    exact hQ_ne ⟨z ∘ Sum.inl, (mem_zeroSection_iff.mp hz).1⟩
  obtain ⟨c_Q, M_Q, hc_Q_pos, htube_Q⟩ := exists_lojasiewicz_tube_one hY 1 hU_Q_open hU_Q_zero
  refine ⟨C_P / c_Q, M_P + M_Q, div_pos (lt_of_lt_of_le one_pos hC_P) hc_Q_pos, fun x ↦ ?_⟩
  let vQ : Fin 1 → ℝ := fun _ ↦ eval x.val Q_q
  have hnot_UQ : Sum.elim x.val vQ ∉ U_Q := by
    intro hmem
    refine hmem.2 ?_
    simp [vQ, eval_rename]
  have hQ_ge : c_Q * ((1 + ‖WithLp.toLp 2 x.val‖ ^ 2) ^ M_Q)⁻¹ ≤ ‖WithLp.toLp 2 vQ‖ := by
    by_contra hlt
    push Not at hlt
    exact hnot_UQ (htube_Q x vQ hlt)
  have hvQ_norm : ‖WithLp.toLp 2 vQ‖ = |eval x.val Q_q| := by
    have hsq : ‖WithLp.toLp 2 vQ‖ ^ 2 = |eval x.val Q_q| ^ 2 := by
      rw [norm_toLp_two_sq, sq_abs]
      simp [vQ]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  rw [hvQ_norm] at hQ_ge
  let S : ℝ := 1 + ‖WithLp.toLp 2 x.val‖ ^ 2
  have hS_pos : 0 < S := by
    have : 0 ≤ ‖WithLp.toLp 2 x.val‖ ^ 2 := sq_nonneg _
    dsimp only [S]
    linarith
  have hP_x : |eval x.val P_q| ≤ C_P * S ^ M_P := by
    simpa only [S, norm_toLp_two_sq] using hP_le x.val
  have habs_Q_pos : 0 < |eval x.val Q_q| := abs_pos.mpr (hQ_ne x)
  have hinv_Q_le : |eval x.val Q_q|⁻¹ ≤ c_Q⁻¹ * S ^ M_Q := by
    have hpos_lhs : 0 < c_Q * (S ^ M_Q)⁻¹ := mul_pos hc_Q_pos (inv_pos.mpr (pow_pos hS_pos M_Q))
    have hinv := inv_anti₀ hpos_lhs hQ_ge
    simpa only [mul_inv, inv_inv, mul_comm] using hinv
  rw [hq_div x, abs_div, div_eq_mul_inv]
  calc
    |eval x.val P_q| * |eval x.val Q_q|⁻¹ ≤ (C_P * S ^ M_P) * (c_Q⁻¹ * S ^ M_Q) :=
      mul_le_mul hP_x hinv_Q_le (inv_nonneg.mpr habs_Q_pos.le) (by positivity)
    _ = (C_P / c_Q) * S ^ (M_P + M_Q) := by rw [pow_add, div_eq_mul_inv]; ring

/-- **Unpinned Łojasiewicz polynomial-decay tube (`1 + ‖x‖²` form).** For any algebraic set
`Y ⊆ σ → ℝ` (`[Fintype σ]`), Zariski-open subset `U ⊆ Y × ℝ^n` containing `Y × {0}`, and regular
function `q : Y → ℝ`, there exist `c > 0` and `N ≥ 1` such that every `(x, v) ∈ Y × ℝ^n` satisfying
`‖v‖ < c * (1 + ‖x‖²)⁻ᴺ * |q(x)|` in the Euclidean `L²` norm belongs to `U`. -/
theorem exists_lojasiewicz_unpinned_tube {σ : Type*} [Fintype σ]
    {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (n : ℕ)
    {U : Set (σ ⊕ Fin n → ℝ)} (hU : IsZariskiOpenIn U (zariskiProd Y univ))
    (hU0 : zeroSection Y n ⊆ U) {q : Y → ℝ} (hq : IsRegularFunction q) :
    ∃ (c : ℝ) (N : ℕ), 0 < c ∧ 1 ≤ N ∧ ∀ (x : Y) (v : Fin n → ℝ),
      ‖WithLp.toLp 2 v‖ < c * ((1 + ‖WithLp.toLp 2 x.val‖ ^ 2) ^ N)⁻¹ * |q x| →
        Sum.elim x.val v ∈ U := by
  obtain ⟨c₁, M₁, hc₁_pos, htube₁⟩ := exists_lojasiewicz_tube_one hY n hU hU0
  obtain ⟨C₂, M₂, hC₂_pos, hq_le⟩ := exists_regularFunction_abs_le_pow hY hq
  let N : ℕ := max 1 (M₁ + M₂)
  refine ⟨c₁ / C₂, N, div_pos hc₁_pos hC₂_pos, le_max_left 1 _, fun x v hv ↦ htube₁ x v ?_⟩
  let S : ℝ := 1 + ‖WithLp.toLp 2 x.val‖ ^ 2
  have hS_ge1 : 1 ≤ S := le_add_of_nonneg_right (sq_nonneg _)
  have hS_pos : 0 < S := lt_of_lt_of_le one_pos hS_ge1
  have hpow_le : (S ^ N)⁻¹ ≤ (S ^ M₁)⁻¹ * (S ^ M₂)⁻¹ := by
    rw [← mul_inv, ← pow_add]
    exact inv_anti₀ (pow_pos hS_pos (M₁ + M₂)) (pow_le_pow_right₀ hS_ge1 (le_max_right 1 _))
  calc
    ‖WithLp.toLp 2 v‖ < (c₁ / C₂) * (S ^ N)⁻¹ * |q x| := hv
    _ ≤ (c₁ / C₂) * ((S ^ M₁)⁻¹ * (S ^ M₂)⁻¹) * (C₂ * S ^ M₂) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (div_pos hc₁_pos hC₂_pos).le) (hq_le x)
        (abs_nonneg _) (by positivity)
    _ = c₁ * (S ^ M₁)⁻¹ := by
      have hSM₂_ne : S ^ M₂ ≠ 0 := (pow_pos hS_pos M₂).ne'
      field_simp [hC₂_pos.ne', hSM₂_ne]

/-- **Unpinned Łojasiewicz polynomial-decay tube (`2 + ‖x‖²` form).** For any algebraic set
`Y ⊆ σ → ℝ` (`[Fintype σ]`), Zariski-open subset `U ⊆ Y × ℝ^n` containing `Y × {0}`, and regular
function `q : Y → ℝ`, there exists `N ≥ 1` such that every `(x, v) ∈ Y × ℝ^n` satisfying
`‖v‖ < (2 + ‖x‖²)⁻ᴺ * |q(x)|` in the Euclidean `L²` norm belongs to `U`. -/
theorem exists_lojasiewicz_two_add_tube {σ : Type*} [Fintype σ]
    {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (n : ℕ)
    {U : Set (σ ⊕ Fin n → ℝ)} (hU : IsZariskiOpenIn U (zariskiProd Y univ))
    (hU0 : zeroSection Y n ⊆ U) {q : Y → ℝ} (hq : IsRegularFunction q) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (x : Y) (v : Fin n → ℝ),
      ‖WithLp.toLp 2 v‖ < ((2 + ‖WithLp.toLp 2 x.val‖ ^ 2) ^ N)⁻¹ * |q x| →
        Sum.elim x.val v ∈ U := by
  obtain ⟨c, N₀, hc_pos, hN₀, htube⟩ := exists_lojasiewicz_unpinned_tube hY n hU hU0 hq
  obtain ⟨K, hK⟩ := exists_nat_gt c⁻¹
  have h2K_ge : c⁻¹ ≤ (2 : ℝ) ^ K := by
    have hk_lt : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hinv_2K : ((2 : ℝ) ^ K)⁻¹ ≤ c := by
    simpa using inv_anti₀ (inv_pos.mpr hc_pos) h2K_ge
  refine ⟨N₀ + K, by omega, fun x v hv ↦ htube x v (lt_of_lt_of_le hv ?_)⟩
  let a : ℝ := ‖WithLp.toLp 2 x.val‖ ^ 2
  have ha0 : 0 ≤ a := sq_nonneg _
  have hprod_le : (1 + a) ^ N₀ * (2 : ℝ) ^ K ≤ (2 + a) ^ (N₀ + K) := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) N₀)
      (pow_le_pow_left₀ (by norm_num) (by linarith) K) (by positivity) (by positivity)
  have hinv_le : ((2 + a) ^ (N₀ + K))⁻¹ ≤ c * ((1 + a) ^ N₀)⁻¹ := by
    calc
      ((2 + a) ^ (N₀ + K))⁻¹ ≤ ((1 + a) ^ N₀ * (2 : ℝ) ^ K)⁻¹ :=
        inv_anti₀ (by positivity) hprod_le
      _ = ((2 : ℝ) ^ K)⁻¹ * ((1 + a) ^ N₀)⁻¹ := by rw [mul_inv, mul_comm]
      _ ≤ c * ((1 + a) ^ N₀)⁻¹ := mul_le_mul_of_nonneg_right hinv_2K (by positivity)
  exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)

/-- **Origin-pinned Łojasiewicz polynomial-decay tube.** For any algebraic set `Y ⊆ σ → ℝ`
(`[Fintype σ]`), Zariski-open subset `U ⊆ Y × ℝ^n` containing `Y × {0}`, and regular function
`q : Y → ℝ`, there exists `N ≥ 1` such that every `(x, v) ∈ Y × ℝ^n` satisfying
`‖v‖ < ‖x‖ * (1 + ‖x‖²)⁻ᴺ * |q(x)|` in the Euclidean `L²` norm belongs to `U`. -/
theorem exists_lojasiewicz_origin_pinned_tube {σ : Type*} [Fintype σ]
    {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (n : ℕ)
    {U : Set (σ ⊕ Fin n → ℝ)} (hU : IsZariskiOpenIn U (zariskiProd Y univ))
    (hU0 : zeroSection Y n ⊆ U) {q : Y → ℝ} (hq : IsRegularFunction q) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (x : Y) (v : Fin n → ℝ),
      ‖WithLp.toLp 2 v‖ <
        ‖WithLp.toLp 2 x.val‖ * ((1 + ‖WithLp.toLp 2 x.val‖ ^ 2) ^ N)⁻¹ * |q x| →
        Sum.elim x.val v ∈ U := by
  obtain ⟨c, N₀, hc_pos, hN₀, htube⟩ := exists_lojasiewicz_unpinned_tube hY n hU hU0 hq
  let δ : ℝ := min 1 c
  have hδ_pos : 0 < δ := lt_min one_pos hc_pos
  have hbernoulli : ∀ k : ℕ, 1 + (k : ℝ) * δ ^ 2 ≤ (1 + δ ^ 2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      have hk0 : 0 ≤ (k : ℝ) * (δ ^ 2 * δ ^ 2) := by positivity
      calc
        1 + ((k : ℝ) + 1) * δ ^ 2 ≤ (1 + (k : ℝ) * δ ^ 2) * (1 + δ ^ 2) := by linarith
        _ ≤ (1 + δ ^ 2) ^ k * (1 + δ ^ 2) := mul_le_mul_of_nonneg_right ih (by positivity)
        _ = (1 + δ ^ 2) ^ (k + 1) := (pow_succ _ _).symm
  obtain ⟨K, hK⟩ := exists_nat_gt (c⁻¹ / δ ^ 2)
  have hpow_δ : c⁻¹ ≤ (1 + δ ^ 2) ^ K := by
    have hmul : c⁻¹ < (K : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ_pos)).mp hK
    linarith [hbernoulli K]
  have hinv_δ : ((1 + δ ^ 2) ^ K)⁻¹ ≤ c := by
    simpa using inv_anti₀ (inv_pos.mpr hc_pos) hpow_δ
  let N : ℕ := N₀ + 1 + K
  refine ⟨N, by omega, fun x v hv ↦ htube x v (lt_of_lt_of_le hv ?_)⟩
  let r : ℝ := ‖WithLp.toLp 2 x.val‖
  have hr0 : 0 ≤ r := norm_nonneg _
  let S : ℝ := 1 + r ^ 2
  have hS_ge1 : 1 ≤ S := le_add_of_nonneg_right (sq_nonneg r)
  have hS_pos : 0 < S := lt_of_lt_of_le one_pos hS_ge1
  have hrad_le : r * (S ^ N)⁻¹ ≤ c * (S ^ N₀)⁻¹ := by
    rcases le_or_gt r δ with hr_le | hr_gt
    · have hrc : r ≤ c := hr_le.trans (min_le_right 1 c)
      have hinvN : (S ^ N)⁻¹ ≤ (S ^ N₀)⁻¹ :=
        inv_anti₀ (pow_pos hS_pos N₀) (pow_le_pow_right₀ hS_ge1 (by omega))
      exact mul_le_mul hrc hinvN (by positivity) hc_pos.le
    · have hr_le_S : r ≤ S := by
        have : (r - 1) ^ 2 ≥ 0 := sq_nonneg _
        dsimp only [S]
        nlinarith
      have hδ_lt_S : 1 + δ ^ 2 ≤ S := by
        dsimp only [S]
        nlinarith
      have hSN_ge : S ^ N₀ * S * (1 + δ ^ 2) ^ K ≤ S ^ N := by
        dsimp only [N]
        rw [pow_add, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hδ_lt_S K) (by positivity)
      have hrS : r * S⁻¹ ≤ 1 := (mul_inv_le_iff₀ hS_pos).mpr (by linarith)
      calc
        r * (S ^ N)⁻¹ ≤ r * (S ^ N₀ * S * (1 + δ ^ 2) ^ K)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hSN_ge) hr0
        _ = (r * S⁻¹) * ((1 + δ ^ 2) ^ K)⁻¹ * (S ^ N₀)⁻¹ := by
          rw [mul_inv, mul_inv]; ring
        _ ≤ (1 * c) * (S ^ N₀)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hrS hinv_δ (by positivity) one_pos.le) (by positivity)
        _ = c * (S ^ N₀)⁻¹ := by ring
  exact mul_le_mul_of_nonneg_right hrad_le (abs_nonneg _)

end LojasiewiczTube

end MvPolynomial

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hilbert Weak Compactness and the $L^2$ Komlós Subsequence Theorem

Develops weak sequential compactness of norm-bounded sequences in general real Hilbert spaces and
the $L^2(\mu)$ subsequence Cesàro almost-everywhere convergence theorem on finite measure spaces.

## Main declarations

- `MeasureTheory.exists_weak_tendsto_subseq_of_norm_le`: weak sequential compactness of closed balls
  in arbitrary real Hilbert spaces via diagonal inner-product extraction and Riesz representation on
  the closed linear span.
- `MeasureTheory.exists_subseq_cesaro_tendsto_ae_of_eLpNorm_two_le`: $L^2(\mu)$ subsequence Cesàro
  almost-everywhere convergence on finite measure spaces.

## References

* Jan Fischer, Jobst Ziebell, *Tikhonov Well-Posedness and Differentiability on Asymmetrically
  Normed Spaces*, arXiv:2504.00675 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### 1. Weak sequential compactness in real Hilbert spaces -/

section HilbertWeakCompact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma exists_subseq_inner_tendsto_of_norm_le
    {x : ℕ → H} {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ m : ℕ, ∃ L : ℝ, Tendsto (fun k ↦ ⟪x m, x (φ k)⟫_ℝ) atTop (𝓝 L) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (x 0)) (hM 0)
  have hbdd : ∀ m n : ℕ, ⟪x m, x n⟫_ℝ ∈ Icc (-(M ^ 2)) (M ^ 2) := by
    intro m n
    rw [mem_Icc, ← abs_le]
    calc |⟪x m, x n⟫_ℝ| ≤ ‖x m‖ * ‖x n‖ := abs_real_inner_le_norm (x m) (x n)
      _ ≤ M * M := mul_le_mul (hM m) (hM n) (norm_nonneg _) hM0
      _ = M ^ 2 := by ring
  have hstep : ∀ (m : ℕ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∃ L : ℝ, Tendsto (fun k ↦ ⟪x m, x (τ (σ k))⟫_ℝ) atTop (𝓝 L) := by
    intro m τ _
    obtain ⟨L, _, σ, hσ, hlim⟩ :=
      isCompact_Icc.tendsto_subseq (fun k ↦ hbdd m (τ k))
    exact ⟨σ, hσ, L, hlim⟩
  choose σ hσ_mono hσ_lim using fun (p : Σ _ : ℕ, {τ : ℕ → ℕ // StrictMono τ}) ↦
    hstep p.1 p.2.val p.2.property
  let chain : ℕ → {τ : ℕ → ℕ // StrictMono τ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      ⟨prev.val ∘ σ ⟨m, prev⟩, prev.property.comp (hσ_mono ⟨m, prev⟩)⟩
  have hchain_succ : ∀ m k, (chain (m + 1)).val k = (chain m).val (σ ⟨m, chain m⟩ k) :=
    fun _ _ ↦ rfl
  have hchain_le : ∀ m d : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ k, (chain (m + d)).val k = (chain m).val (ρ k) := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, fun _ ↦ rfl⟩
    | succ d ih =>
      obtain ⟨ρ, hρ, heq⟩ := ih
      refine ⟨ρ ∘ σ ⟨m + d, chain (m + d)⟩, hρ.comp (hσ_mono ⟨m + d, chain (m + d)⟩), fun k ↦ ?_⟩
      rw [← Nat.add_assoc, hchain_succ, heq]
      rfl
  refine ⟨fun k ↦ (chain (k + 1)).val k, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [hchain_succ (k + 1) (k + 1)]
    have hlt : k < σ ⟨k + 1, chain (k + 1)⟩ (k + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self k) ((hσ_mono ⟨k + 1, chain (k + 1)⟩).id_le (k + 1))
    exact (chain (k + 1)).property hlt
  · intro m
    obtain ⟨L, hL⟩ := hσ_lim ⟨m, chain m⟩
    refine ⟨L, ?_⟩
    rw [← tendsto_add_atTop_iff_nat m]
    have hsub : ∀ k : ℕ, ∃ r : ℕ, (chain (k + m + 1)).val (k + m) = (chain (m + 1)).val r ∧
        k ≤ r := by
      intro k
      have heq_idx : k + m + 1 = (m + 1) + k := by omega
      obtain ⟨ρ, hρ, hρ_eq⟩ := hchain_le (m + 1) k
      refine ⟨ρ (k + m), ?_, le_trans (Nat.le_add_right k m) (hρ.id_le (k + m))⟩
      rw [heq_idx, hρ_eq]
    choose r hr_eq hr_ge using hsub
    have hr_strict : StrictMono r := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have h1 : (chain (k + m + 1)).val (k + m) < (chain (k + 1 + m + 1)).val (k + 1 + m) := by
        have hlt1 : (chain (k + m + 1)).val (k + m) <
            (chain (k + m + 1 + 1)).val (k + m + 1) := by
          rw [hchain_succ (k + m + 1)]
          apply (chain (k + m + 1)).property
          exact lt_of_lt_of_le (Nat.lt_succ_self _)
            ((hσ_mono ⟨k + m + 1, chain (k + m + 1)⟩).id_le _)
        have heq3 : k + 1 + m = k + m + 1 := by omega
        rwa [heq3]
      rw [hr_eq k, hr_eq (k + 1)] at h1
      exact (chain (m + 1)).property.lt_iff_lt.mp h1
    have hcomp := hL.comp hr_strict.tendsto_atTop
    convert hcomp using 1
    ext k
    simp [Function.comp, hr_eq k, hchain_succ]

/-- Every norm-bounded sequence in a real Hilbert space admits a strictly monotone subsequence that
converges weakly to an element of the same closed ball. -/
theorem exists_weak_tendsto_subseq_of_norm_le
    {x : ℕ → H} {M : ℝ} (hM : ∀ n, ‖x n‖ ≤ M) :
    ∃ (g : H) (φ : ℕ → ℕ), ‖g‖ ≤ M ∧ StrictMono φ ∧
      ∀ y : H, Tendsto (fun k ↦ ⟪y, x (φ k)⟫_ℝ) atTop (𝓝 ⟪y, g⟫_ℝ) := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (x 0)) (hM 0)
  obtain ⟨φ, hφ, hinner⟩ := exists_subseq_inner_tendsto_of_norm_le hM
  let W : Submodule ℝ H :=
    { carrier := {y : H | ∃ L : ℝ, Tendsto (fun k ↦ ⟪y, x (φ k)⟫_ℝ) atTop (𝓝 L)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨La, hLa⟩ ⟨Lb, hLb⟩
        refine ⟨La + Lb, ?_⟩
        simpa [inner_add_left] using hLa.add hLb
      smul_mem' := by
        rintro c a ⟨La, hLa⟩
        refine ⟨c * La, ?_⟩
        simpa [inner_smul_left] using hLa.const_smul c }
  have hW_closed : IsClosed (W : Set H) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u l hu hul
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hδ : 0 < ε / (4 * (M + 1)) := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hul (ε / (4 * (M + 1))) hδ
    obtain ⟨L₀, hL₀⟩ := hu N₁
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hL₀.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N₂, fun i hi j hj ↦ ?_⟩
    have huN₁ : ‖l - u N₁‖ < ε / (4 * (M + 1)) := by
      simpa [dist_eq_norm_sub, norm_sub_rev] using hN₁ N₁ le_rfl
    have hbound : ∀ k, |⟪l - u N₁, x (φ k)⟫_ℝ| ≤ ε / 4 := by
      intro k
      calc |⟪l - u N₁, x (φ k)⟫_ℝ|
          ≤ ‖l - u N₁‖ * ‖x (φ k)‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε / (4 * (M + 1))) * M :=
            mul_le_mul huN₁.le (hM _) (norm_nonneg _) hδ.le
        _ ≤ ε / 4 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
    have hmid : dist ⟪u N₁, x (φ i)⟫_ℝ ⟪u N₁, x (φ j)⟫_ℝ < ε / 2 := hN₂ i hi j hj
    rw [Real.dist_eq] at hmid ⊢
    have hsplit : ⟪l, x (φ i)⟫_ℝ - ⟪l, x (φ j)⟫_ℝ =
        ⟪l - u N₁, x (φ i)⟫_ℝ + (⟪u N₁, x (φ i)⟫_ℝ - ⟪u N₁, x (φ j)⟫_ℝ) -
          ⟪l - u N₁, x (φ j)⟫_ℝ := by
      simp [inner_sub_left]
    rw [hsplit]
    calc |⟪l - u N₁, x (φ i)⟫_ℝ + (⟪u N₁, x (φ i)⟫_ℝ - ⟪u N₁, x (φ j)⟫_ℝ) -
            ⟪l - u N₁, x (φ j)⟫_ℝ|
        ≤ |⟪l - u N₁, x (φ i)⟫_ℝ + (⟪u N₁, x (φ i)⟫_ℝ - ⟪u N₁, x (φ j)⟫_ℝ)| +
            |⟪l - u N₁, x (φ j)⟫_ℝ| := abs_sub _ _
      _ ≤ |⟪l - u N₁, x (φ i)⟫_ℝ| + |⟪u N₁, x (φ i)⟫_ℝ - ⟪u N₁, x (φ j)⟫_ℝ| +
            |⟪l - u N₁, x (φ j)⟫_ℝ| := by gcongr; exact abs_add_le _ _
      _ < ε / 4 + ε / 2 + ε / 4 := by linarith [hbound i, hbound j]
      _ = ε := by ring
  let V : Submodule ℝ H := (Submodule.span ℝ (range x)).topologicalClosure
  have hV_le : V ≤ W :=
    Submodule.topologicalClosure_minimal (s := Submodule.span ℝ (range x)) (t := W)
      (Submodule.span_le.mpr (range_subset_iff.mpr hinner)) hW_closed
  have hV_closed : IsClosed (V : Set H) := (Submodule.span ℝ (range x)).isClosed_topologicalClosure
  have : CompleteSpace V := hV_closed.completeSpace_coe
  have hV_lim : ∀ v : V,
      Tendsto (fun k ↦ ⟪(v : H), x (φ k)⟫_ℝ) atTop
        (𝓝 (limUnder atTop fun k ↦ ⟪(v : H), x (φ k)⟫_ℝ)) :=
    fun v ↦ tendsto_nhds_limUnder (hV_le v.property)
  let ℓ₀ : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ limUnder atTop fun k ↦ ⟪(v : H), x (φ k)⟫_ℝ
      map_add' := fun u v ↦ by
        have h1 := (hV_lim u).add (hV_lim v)
        have h2 : Tendsto (fun k ↦ ⟪(u : H), x (φ k)⟫_ℝ + ⟪(v : H), x (φ k)⟫_ℝ) atTop
            (𝓝 (limUnder atTop fun k ↦ ⟪((u + v : V) : H), x (φ k)⟫_ℝ)) := by
          simpa [Submodule.coe_add, inner_add_left] using hV_lim (u + v)
        exact tendsto_nhds_unique h2 h1
      map_smul' := fun c v ↦ by
        have h1 := (hV_lim v).const_smul c
        have h2 : Tendsto (fun k ↦ c * ⟪(v : H), x (φ k)⟫_ℝ) atTop
            (𝓝 (limUnder atTop fun k ↦ ⟪((c • v : V) : H), x (φ k)⟫_ℝ)) := by
          simpa [Submodule.coe_smul, inner_smul_left, smul_eq_mul] using hV_lim (c • v)
        exact tendsto_nhds_unique h2 h1 }
  let ℓ : StrongDual ℝ V :=
    ℓ₀.mkContinuous M fun v ↦ by
      rw [Real.norm_eq_abs]
      refine le_of_tendsto (hV_lim v).abs (Eventually.of_forall fun k ↦ ?_)
      calc |⟪(v : H), x (φ k)⟫_ℝ| ≤ ‖(v : H)‖ * ‖x (φ k)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖v‖ * M := mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
        _ = M * ‖v‖ := mul_comm _ _
  let gV : V := (InnerProductSpace.toDual ℝ V).symm ℓ
  have hgV_inner : ∀ v : V, ⟪v, gV⟫_ℝ = ℓ v := fun v ↦ by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨(gV : H), φ, ?_, hφ, ?_⟩
  · calc ‖(gV : H)‖ = ‖gV‖ := rfl
      _ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ ℓ
      _ ≤ M := LinearMap.mkContinuous_norm_le _ hM0 _
  · intro y
    let p : V := ⟨V.starProjection y, V.starProjection_apply_mem y⟩
    have horth : y - (p : H) ∈ Vᗮ := V.sub_starProjection_mem_orthogonal y
    have hinner_proj : ∀ v : V, ⟪y, (v : H)⟫_ℝ = ⟪(p : H), (v : H)⟫_ℝ := by
      intro v
      have h0 : ⟪(v : H), y - (p : H)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal v.property horth
      rw [inner_sub_right, sub_eq_zero] at h0
      simpa [real_inner_comm] using h0
    have hx_mem : ∀ k, x (φ k) ∈ V := fun k ↦
      subset_closure (Submodule.subset_span (mem_range_self _))
    have hlim_p : Tendsto (fun k ↦ ⟪(p : H), x (φ k)⟫_ℝ) atTop (𝓝 ⟪(p : H), (gV : H)⟫_ℝ) := by
      have hg_eq : ⟪(p : H), (gV : H)⟫_ℝ = ℓ p := hgV_inner p
      rw [hg_eq]
      exact hV_lim p
    simpa only [hinner_proj ⟨x (φ _), hx_mem _⟩, hinner_proj gV] using hlim_p

end HilbertWeakCompact

/-! ### 2. Almost-orthogonal $L^2$ Cesàro convergence and $L^2$ Komlós theorem -/

section L2Komlos

private lemma exists_almost_orthogonal_subseq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} (hu : ∀ y : H, Tendsto (fun n ↦ ⟪y, u n⟫_ℝ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j : ℕ, i < j → |⟪u (φ i), u (φ j)⟫_ℝ| ≤ (1 / 2 : ℝ) ^ j := by
  have hstep : ∀ (m : ℕ) (prev : Fin (m + 1) → ℕ),
      ∃ N : ℕ, prev ⟨m, Nat.lt_succ_self m⟩ < N ∧
        ∀ i : Fin (m + 1), |⟪u (prev i), u N⟫_ℝ| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
    intro m prev
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have hev : ∀ i : Fin (m + 1), ∀ᶠ n in atTop, |⟪u (prev i), u n⟫_ℝ| ≤ (1 / 2 : ℝ) ^ (m + 1) := by
      intro i
      have hlim := (hu (u (prev i))).abs
      rw [abs_zero] at hlim
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((1 / 2 : ℝ) ^ (m + 1)) hpos
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at h
      exact h.le
    have hall : ∀ᶠ n in atTop, prev ⟨m, Nat.lt_succ_self m⟩ < n ∧
        ∀ i : Fin (m + 1), |⟪u (prev i), u n⟫_ℝ| ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      (eventually_gt_atTop _).and (eventually_all.mpr hev)
    exact hall.exists
  let tuple : ∀ m : ℕ, Fin (m + 1) → ℕ :=
    Nat.rec (fun _ ↦ 0) fun m prev ↦
      Fin.snoc prev (Classical.choose (hstep m prev))
  have htuple_init : ∀ (m : ℕ) (i : Fin (m + 1)),
      tuple (m + 1) i.castSucc = tuple m i := fun m i ↦ Fin.snoc_castSucc _ _ i
  have htuple_last : ∀ m : ℕ,
      tuple (m + 1) ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ = Classical.choose (hstep m (tuple m)) :=
    fun m ↦ Fin.snoc_last _ _
  have htuple_le : ∀ (m j : ℕ) (hj : j ≤ m),
      tuple m ⟨j, Nat.lt_succ_of_le hj⟩ = tuple j ⟨j, Nat.lt_succ_self j⟩ := by
    intro m j hj
    induction m with
    | zero =>
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst this
      rfl
    | succ m ih =>
      rcases Nat.of_le_succ hj with hjm | rfl
      · exact (htuple_init m ⟨j, Nat.lt_succ_of_le hjm⟩).trans (ih hjm)
      · rfl
  let φ : ℕ → ℕ := fun m ↦ tuple m ⟨m, Nat.lt_succ_self m⟩
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    dsimp only [φ]
    rw [htuple_last m]
    exact (Classical.choose_spec (hstep m (tuple m))).1
  refine ⟨φ, hφ_strict, fun i j hij ↦ ?_⟩
  obtain ⟨m, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i) hij))
  have him : i ≤ m := Nat.lt_succ_iff.mp hij
  dsimp only [φ]
  rw [htuple_last m, ← htuple_le m i him]
  exact (Classical.choose_spec (hstep m (tuple m))).2 ⟨i, Nat.lt_succ_of_le him⟩

private lemma almost_orthogonal_sum_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {w : ℕ → H} (hw : ∀ i j : ℕ, i < j → |⟪w i, w j⟫_ℝ| ≤ (1 / 2 : ℝ) ^ j)
    (a b : ℕ) (hab : a ≤ b) :
    ‖∑ k ∈ Finset.Ico a b, w k‖ ^ 2 ≤
      (∑ k ∈ Finset.Ico a b, ‖w k‖ ^ 2) +
        4 - 4 * (b + 1 : ℝ) * (1 / 2 : ℝ) ^ b := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have h1 : (4 : ℝ) * (a + 1 : ℝ) * (1 / 2 : ℝ) ^ a ≤ 4 := by
      clear hw
      induction a with
      | zero => norm_num
      | succ n ih =>
        have hstep : 4 * ((n + 1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤
            4 * (n + 1 : ℝ) * (1 / 2 : ℝ) ^ n := by
          push_cast
          rw [pow_succ]
          have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
          nlinarith
        exact le_trans hstep ih
    linarith
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, Finset.sum_Ico_succ_top hab, norm_add_sq_real]
    have hinner_bound : 2 * ⟪∑ k ∈ Finset.Ico a b, w k, w b⟫_ℝ ≤
        2 * (b : ℝ) * (1 / 2 : ℝ) ^ b := by
      rw [sum_inner]
      have hsum : ∑ k ∈ Finset.Ico a b, ⟪w k, w b⟫_ℝ ≤ (b : ℝ) * (1 / 2 : ℝ) ^ b := by
        calc ∑ k ∈ Finset.Ico a b, ⟪w k, w b⟫_ℝ
            ≤ ∑ k ∈ Finset.Ico a b, |⟪w k, w b⟫_ℝ| :=
              Finset.sum_le_sum fun k _ ↦ le_abs_self _
          _ ≤ ∑ _k ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ b := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              exact hw k b (Finset.mem_Ico.mp hk).2
          _ = ((Finset.Ico a b).card : ℝ) * (1 / 2 : ℝ) ^ b := by
              simp
          _ ≤ (b : ℝ) * (1 / 2 : ℝ) ^ b := by
              gcongr
              rw [Nat.card_Ico]
              exact Nat.cast_le.mpr (Nat.sub_le b a)
      linarith
    have halg : (4 : ℝ) - 4 * (b + 1 : ℝ) * (1 / 2 : ℝ) ^ b + 2 * (b : ℝ) * (1 / 2 : ℝ) ^ b =
        4 - 4 * ((b + 1 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) ^ (b + 1) := by
      push_cast
      rw [pow_succ]
      ring
    linarith

private lemma ae_tendsto_zero_of_summable_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h : ℕ → Ω → ℝ}
    (hint : ∀ n, Integrable (fun ω ↦ (h n ω) ^ 2) μ)
    {B : ℝ} (hB : ∀ N : ℕ, ∑ n ∈ Finset.range N, ∫ ω, (h n ω) ^ 2 ∂μ ≤ B) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ h n ω) atTop (𝓝 0) := by
  have hsum_int : Summable (fun n ↦ ∫ ω, (h n ω) ^ 2 ∂μ) :=
    summable_of_sum_range_le (fun n ↦ integral_nonneg fun ω ↦ sq_nonneg _) hB
  have hae_k : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |h n ω| < ((k + 1 : ℝ))⁻¹ := by
    intro k
    let A : ℕ → Set Ω := fun n ↦ {ω | ((k + 1 : ℝ))⁻¹ ≤ |h n ω|}
    have hmarkov : ∀ n, μ.real (A n) ≤ (k + 1 : ℝ) ^ 2 * ∫ ω, (h n ω) ^ 2 ∂μ := by
      intro n
      have hc : (0 : ℝ) < ((k + 1 : ℝ)⁻¹) ^ 2 := by positivity
      have hle := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω ↦ sq_nonneg (h n ω)) (hint n) (((k + 1 : ℝ)⁻¹) ^ 2)
      have hset : {ω | ((k + 1 : ℝ)⁻¹) ^ 2 ≤ (h n ω) ^ 2} = A n := by
        ext ω
        simp only [Set.mem_ofPred_eq, A]
        rw [← sq_abs (h n ω)]
        exact ⟨fun hsq ↦ le_of_sq_le_sq hsq (abs_nonneg _),
          fun habs ↦ pow_le_pow_left₀ (by positivity) habs 2⟩
      rw [hset] at hle
      have hmul : (k + 1 : ℝ) ^ 2 * (((k + 1 : ℝ)⁻¹) ^ 2 * μ.real (A n)) = μ.real (A n) := by
        field_simp
      calc μ.real (A n)
          = (k + 1 : ℝ) ^ 2 * (((k + 1 : ℝ)⁻¹) ^ 2 * μ.real (A n)) := hmul.symm
        _ ≤ (k + 1 : ℝ) ^ 2 * ∫ ω, (h n ω) ^ 2 ∂μ := by gcongr
    have hsum_real : Summable (fun n ↦ μ.real (A n)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hmarkov
        (hsum_int.mul_left _)
    have hsum_enn : ∑' n, μ (A n) ≠ ⊤ := by
      have heq : (fun n ↦ μ (A n)) = fun n ↦ ENNReal.ofReal (μ.real (A n)) := by
        ext n
        exact (ENNReal.ofReal_toReal (measure_ne_top μ (A n))).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    have hbc := measure_limsup_atTop_eq_zero hsum_enn
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hbc
    rw [mem_limsup_iff_frequently_mem, Filter.frequently_iff_seq_forall]
    rw [Set.mem_ofPred_eq, Filter.not_eventually] at hω
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := Filter.frequently_iff_seq_forall.mp hω
    exact ⟨φ, hφ_mono, fun m ↦ not_lt.mp (hφ_mem m)⟩
  filter_upwards [ae_all_iff.mpr hae_k] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hinv : ((k + 1 : ℝ))⁻¹ < ε := by
    rw [inv_lt_comm₀ hk_pos hε]
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_trans (hN n hn) hinv

private lemma memLp_finset_sum_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ k ∈ s, MemLp (f k) p μ) :
    MemLp (fun ω ↦ ∑ k ∈ s, f k ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ k ∈ insert a s, f k ω) =
        fun ω ↦ f a ω + ∑ k ∈ s, f k ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma lp_coeFn_finset_sum_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ℕ) (x : ℕ → Lp ℝ p μ) :
    ((∑ k ∈ s, x k : Lp ℝ p μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ k ∈ s, (x k : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ p μ] with ω hω
    rw [Finset.sum_empty, hω]
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (x a) (∑ k ∈ s, x k), ih] with ω hω1 hω2
    rw [hω1, Pi.add_apply, hω2, Finset.sum_insert ha]

private lemma integrable_finset_sum_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ k ∈ insert a s, f k ω) =
        fun ω ↦ f a ω + ∑ k ∈ s, f k ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_finset_sum_real
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ℕ) {f : ℕ → Ω → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ ω, ∑ k ∈ s, f k ω ∂μ = ∑ k ∈ s, ∫ ω, f k ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ k ∈ insert a s, f k ω) =
        fun ω ↦ f a ω + ∑ k ∈ s, f k ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      Finset.sum_insert ha, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma sq_sum_le_card_mul_sum_sq_real (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ s, f k) ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, (f k) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      Finset.sum_insert ha]
    have hcs : 2 * (f a * ∑ k ∈ s, f k) ≤
        (s.card : ℝ) * (f a) ^ 2 + ∑ k ∈ s, (f k) ^ 2 := by
      have hterm : ∀ k ∈ s, 2 * (f a * f k) ≤ (f a) ^ 2 + (f k) ^ 2 := fun k _ ↦ by
        nlinarith [sq_nonneg (f a - f k)]
      calc 2 * (f a * ∑ k ∈ s, f k)
          = ∑ k ∈ s, 2 * (f a * f k) := by
            rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ ∑ k ∈ s, ((f a) ^ 2 + (f k) ^ 2) := Finset.sum_le_sum hterm
        _ = (s.card : ℝ) * (f a) ^ 2 + ∑ k ∈ s, (f k) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsq : (f a + ∑ k ∈ s, f k) ^ 2 =
        (f a) ^ 2 + 2 * (f a * ∑ k ∈ s, f k) + (∑ k ∈ s, f k) ^ 2 := by ring
    have hrhs : ((s.card : ℝ) + 1) * ((f a) ^ 2 + ∑ k ∈ s, (f k) ^ 2) =
        (f a) ^ 2 + ((s.card : ℝ) * (f a) ^ 2 + ∑ k ∈ s, (f k) ^ 2) +
          (s.card : ℝ) * ∑ k ∈ s, (f k) ^ 2 := by ring
    linarith

private lemma quartic_block_card_le (m : ℕ) :
    (m + 2) ^ 4 - (m + 1) ^ 4 ≤ 16 * (m + 1) ^ 3 := by
  have h1 : (m + 2) ^ 4 ≤ (2 * (m + 1)) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  have h2 : (2 * (m + 1)) ^ 4 = 16 * (m + 1) ^ 4 := by ring
  have h3 : (m + 1) ^ 4 = (m + 1) * (m + 1) ^ 3 := by ring
  nlinarith [Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) 4)]

private lemma exists_quartic_bracket {N : ℕ} (hN : 1 ≤ N) :
    ∃ m : ℕ, (m + 1) ^ 4 ≤ N ∧ N < (m + 2) ^ 4 := by
  let s1 := Nat.sqrt N
  have hs1_pos : 1 ≤ s1 := Nat.le_sqrt.mpr (by simpa using hN)
  let s2 := Nat.sqrt s1
  have hs2_pos : 1 ≤ s2 := Nat.le_sqrt.mpr (by simpa using hs1_pos)
  refine ⟨s2 - 1, ?_, ?_⟩
  · have hm1 : s2 - 1 + 1 = s2 := Nat.sub_add_cancel hs2_pos
    rw [hm1]
    have h1 : s2 ^ 2 ≤ s1 := by rw [sq]; exact Nat.sqrt_le s1
    have h2 : s1 ^ 2 ≤ N := by rw [sq]; exact Nat.sqrt_le N
    calc s2 ^ 4 = (s2 ^ 2) ^ 2 := by ring
      _ ≤ s1 ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ N := h2
  · have hm2 : s2 - 1 + 2 = s2 + 1 := by omega
    rw [hm2]
    have h1 : s1 < (s2 + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt s1
    have h2 : N < (s1 + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt N
    have h3 : s1 + 1 ≤ (s2 + 1) ^ 2 := Nat.succ_le_of_lt h1
    calc N < (s1 + 1) ^ 2 := h2
      _ ≤ ((s2 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
      _ = (s2 + 1) ^ 4 := by ring

/-- **$L^2$ subsequence Cesàro almost-everywhere convergence**: on a finite measure space, every
$L^2(\mu)$-norm-bounded sequence of measurable real-valued functions admits a subsequence whose
Cesàro averages, and those of every further subsequence, converge $\mu$-almost everywhere to an
$L^2(\mu)$ limit. -/
theorem exists_subseq_cesaro_tendsto_ae_of_eLpNorm_two_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ}
    (hM : ∃ M : ℝ≥0, ∀ n, eLpNorm (f n) 2 μ ≤ M) :
    ∃ (g : Ω → ℝ) (φ : ℕ → ℕ), MemLp g 2 μ ∧ StrictMono φ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ᵐ ω ∂μ,
        Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), f (φ (ψ k)) ω)
          atTop (𝓝 (g ω)) := by
  obtain ⟨M, hM⟩ := hM
  have hmem : ∀ n, MemLp (f n) 2 μ := fun n ↦
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (lt_of_le_of_lt (hM n) ENNReal.coe_lt_top)
  let x : ℕ → Lp ℝ 2 μ := fun n ↦ (hmem n).toLp (f n)
  have hx_norm : ∀ n, ‖x n‖ ≤ (M : ℝ) := by
    intro n
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (hM n)
  obtain ⟨gLp, α, hgLp_norm, hα, hweak⟩ := exists_weak_tendsto_subseq_of_norm_le hx_norm
  let u : ℕ → Lp ℝ 2 μ := fun k ↦ x (α k) - gLp
  have hu_norm : ∀ k, ‖u k‖ ≤ 2 * (M : ℝ) := by
    intro k
    calc ‖x (α k) - gLp‖ ≤ ‖x (α k)‖ + ‖gLp‖ := norm_sub_le _ _
      _ ≤ (M : ℝ) + (M : ℝ) := add_le_add (hx_norm _) hgLp_norm
      _ = 2 * (M : ℝ) := by ring
  have hu_weak : ∀ y : Lp ℝ 2 μ, Tendsto (fun k ↦ ⟪y, u k⟫_ℝ) atTop (𝓝 0) := by
    intro y
    have hsub : (fun k ↦ ⟪y, u k⟫_ℝ) = fun k ↦ ⟪y, x (α k)⟫_ℝ - ⟪y, gLp⟫_ℝ := by
      ext k
      simp [u, inner_sub_right]
    rw [hsub, ← sub_self ⟪y, gLp⟫_ℝ]
    exact (hweak y).sub_const _
  obtain ⟨β, hβ, horth⟩ := exists_almost_orthogonal_subseq hu_weak
  let g : Ω → ℝ := (gLp : Ω → ℝ)
  refine ⟨g, α ∘ β, Lp.memLp gLp, hα.comp hβ, fun ψ hψ ↦ ?_⟩
  let w : ℕ → Lp ℝ 2 μ := fun k ↦ u (β (ψ k))
  have hw_norm : ∀ k, ‖w k‖ ≤ 2 * (M : ℝ) := fun k ↦ hu_norm _
  have hw_orth : ∀ i j : ℕ, i < j → |⟪w i, w j⟫_ℝ| ≤ (1 / 2 : ℝ) ^ j := by
    intro i j hij
    have hle : j ≤ ψ j := hψ.id_le j
    dsimp only [w]
    calc |⟪u (β (ψ i)), u (β (ψ j))⟫_ℝ|
        ≤ (1 / 2 : ℝ) ^ (ψ j) := horth (ψ i) (ψ j) (hψ hij)
      _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_of_le_one (by positivity) (by norm_num) hle
  let d : ℕ → Ω → ℝ := fun k ω ↦ f (α (β (ψ k))) ω - g ω
  have hd_mem : ∀ k, MemLp (d k) 2 μ := fun k ↦ (hmem _).sub (Lp.memLp gLp)
  have hd_ae : ∀ k, d k =ᵐ[μ] (w k : Ω → ℝ) := by
    intro k
    have h1 := (hmem (α (β (ψ k)))).coeFn_toLp
    have h2 := Lp.coeFn_sub (x (α (β (ψ k)))) gLp
    filter_upwards [h1, h2] with ω hω1 hω2
    dsimp only [d, w, u, g, x]
    rw [hω2, Pi.sub_apply, hω1]
  have hw_sq_int : ∀ k, ∫ ω, (d k ω) ^ 2 ∂μ = ‖w k‖ ^ 2 := by
    intro k
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hd_ae k] with ω hω
    simp [hω, sq]
  let h1 : ℕ → Ω → ℝ := fun m ω ↦
    (((m + 1) ^ 4 : ℝ))⁻¹ * ∑ k ∈ Finset.range ((m + 1) ^ 4), d k ω
  have hh1_mem : ∀ m, MemLp (h1 m) 2 μ := fun m ↦
    (memLp_finset_sum_real _ fun k _ ↦ hd_mem k).const_mul _
  have hh1_int_le : ∀ m, ∫ ω, (h1 m ω) ^ 2 ∂μ ≤
      (4 * (M : ℝ) ^ 2 + 4) * (((m + 1 : ℝ))⁻¹) ^ 2 := by
    intro m
    let y : Lp ℝ 2 μ := (((m + 1) ^ 4 : ℝ))⁻¹ • ∑ k ∈ Finset.range ((m + 1) ^ 4), w k
    have hy_ae : (y : Ω → ℝ) =ᵐ[μ] h1 m := by
      have hsum_ae : ((∑ k ∈ Finset.range ((m + 1) ^ 4), w k : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ]
          fun ω ↦ ∑ k ∈ Finset.range ((m + 1) ^ 4), d k ω := by
        have h1' := lp_coeFn_finset_sum_real (Finset.range ((m + 1) ^ 4)) w
        filter_upwards [h1', ae_all_iff.mpr hd_ae] with ω hω1 hω2
        rw [hω1]
        exact Finset.sum_congr rfl fun k _ ↦ (hω2 k).symm
      filter_upwards [Lp.coeFn_smul (((m + 1) ^ 4 : ℝ))⁻¹
        (∑ k ∈ Finset.range ((m + 1) ^ 4), w k), hsum_ae] with ω hω1 hω2
      dsimp only [y, h1]
      rw [hω1, Pi.smul_apply, smul_eq_mul, hω2]
    have hnorm_eq : ‖y‖ ^ 2 = ∫ ω, (h1 m ω) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hy_ae] with ω hω
      simp [hω, sq]
    rw [← hnorm_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
    have hsum_sq := almost_orthogonal_sum_sq_le hw_orth 0 ((m + 1) ^ 4) (Nat.zero_le _)
    rw [Nat.Ico_zero_eq_range] at hsum_sq
    have hnonneg : (0 : ℝ) ≤ 4 * (((m + 1) ^ 4 : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) ^ ((m + 1) ^ 4) := by
      positivity
    have hsum_norm : ∑ k ∈ Finset.range ((m + 1) ^ 4), ‖w k‖ ^ 2 ≤
        ((m + 1 : ℝ) ^ 4) * (4 * (M : ℝ) ^ 2) := by
      calc ∑ k ∈ Finset.range ((m + 1) ^ 4), ‖w k‖ ^ 2
          ≤ ∑ _k ∈ Finset.range ((m + 1) ^ 4), (2 * (M : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw_norm k) 2
        _ = ((m + 1 : ℝ) ^ 4) * (4 * (M : ℝ) ^ 2) := by
            simp only [Finset.sum_const, Finset.card_range, Nat.cast_pow, Nat.cast_add,
              Nat.cast_one, nsmul_eq_mul]
            ring
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hm_ge1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith
    have hm2_ge1 : (1 : ℝ) ≤ (m + 1 : ℝ) ^ 2 := one_le_pow₀ hm_ge1
    have hm4_ge : (m + 1 : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ 4 := by
      calc (m + 1 : ℝ) ^ 2 = (m + 1 : ℝ) ^ 2 * 1 := by ring
        _ ≤ (m + 1 : ℝ) ^ 2 * (m + 1 : ℝ) ^ 2 := by nlinarith
        _ = (m + 1 : ℝ) ^ 4 := by ring
    have hm8_ge : (m + 1 : ℝ) ^ 2 ≤ ((m + 1 : ℝ) ^ 4) ^ 2 := by
      calc (m + 1 : ℝ) ^ 2 ≤ (m + 1 : ℝ) ^ 4 := hm4_ge
        _ = (m + 1 : ℝ) ^ 4 * 1 := by ring
        _ ≤ (m + 1 : ℝ) ^ 4 * (m + 1 : ℝ) ^ 4 := by nlinarith
        _ = ((m + 1 : ℝ) ^ 4) ^ 2 := by ring
    have hinv1 : (((m + 1) ^ 4 : ℝ))⁻¹ ≤ (((m + 1 : ℝ))⁻¹) ^ 2 := by
      rw [inv_pow]
      exact inv_anti₀ (by positivity) hm4_ge
    have hinv2 : ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 ≤ (((m + 1 : ℝ))⁻¹) ^ 2 := by
      rw [inv_pow, inv_pow]
      exact inv_anti₀ (by positivity) hm8_ge
    calc ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 * ‖∑ k ∈ Finset.range ((m + 1) ^ 4), w k‖ ^ 2
        ≤ ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 * (((m + 1 : ℝ) ^ 4) * (4 * (M : ℝ) ^ 2) + 4) := by
          gcongr
          linarith
      _ = (((m + 1) ^ 4 : ℝ))⁻¹ * (4 * (M : ℝ) ^ 2) + 4 * ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 := by
          have hne : ((m + 1 : ℝ) ^ 4) ≠ 0 := by positivity
          calc ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 * (((m + 1 : ℝ) ^ 4) * (4 * (M : ℝ) ^ 2) + 4)
              = ((((m + 1) ^ 4 : ℝ))⁻¹ * ((m + 1 : ℝ) ^ 4)) *
                  (((m + 1) ^ 4 : ℝ))⁻¹ * (4 * (M : ℝ) ^ 2) +
                4 * ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 := by ring
            _ = (((m + 1) ^ 4 : ℝ))⁻¹ * (4 * (M : ℝ) ^ 2) +
                4 * ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 := by rw [inv_mul_cancel₀ hne, one_mul]
      _ ≤ (((m + 1 : ℝ))⁻¹) ^ 2 * (4 * (M : ℝ) ^ 2) + 4 * (((m + 1 : ℝ))⁻¹) ^ 2 := by
          gcongr
      _ = (4 * (M : ℝ) ^ 2 + 4) * (((m + 1 : ℝ))⁻¹) ^ 2 := by ring
  let h2 : ℕ → Ω → ℝ := fun m ω ↦
    (((m + 1) ^ 4 : ℝ))⁻¹ * ∑ k ∈ Finset.Ico ((m + 1) ^ 4) ((m + 2) ^ 4), |d k ω|
  have hh2_mem : ∀ m, MemLp (h2 m) 2 μ := fun m ↦
    (memLp_finset_sum_real _ fun k _ ↦ (hd_mem k).abs).const_mul _
  have hh2_int_le : ∀ m, ∫ ω, (h2 m ω) ^ 2 ∂μ ≤
      (32 * (M : ℝ)) ^ 2 * (((m + 1 : ℝ))⁻¹) ^ 2 := by
    intro m
    let I := Finset.Ico ((m + 1) ^ 4) ((m + 2) ^ 4)
    have hcard : (I.card : ℝ) ≤ 16 * (m + 1 : ℝ) ^ 3 := by
      rw [Nat.card_Ico]
      exact_mod_cast quartic_block_card_le m
    have hpt : ∀ ω : Ω, (h2 m ω) ^ 2 ≤
        ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 * ((16 * (m + 1 : ℝ) ^ 3) *
          ∑ k ∈ I, (d k ω) ^ 2) := by
      intro ω
      dsimp only [h2]
      rw [mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq_real I (fun k ↦ |d k ω|)
      simp only [sq_abs] at hcs
      refine mul_le_mul_of_nonneg_left (le_trans hcs ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hint_rhs : Integrable (fun ω ↦
        ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 * ((16 * (m + 1 : ℝ) ^ 3) *
          ∑ k ∈ I, (d k ω) ^ 2)) μ :=
      ((integrable_finset_sum_real _ fun k _ ↦ (hd_mem k).integrable_sq).const_mul _).const_mul _
    have hsum_d : ∑ k ∈ I, ∫ ω, (d k ω) ^ 2 ∂μ ≤
        (16 * (m + 1 : ℝ) ^ 3) * (2 * (M : ℝ)) ^ 2 := by
      calc ∑ k ∈ I, ∫ ω, (d k ω) ^ 2 ∂μ
          = ∑ k ∈ I, ‖w k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ hw_sq_int k
        _ ≤ ∑ _k ∈ I, (2 * (M : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hw_norm k) 2
        _ = (I.card : ℝ) * (2 * (M : ℝ)) ^ 2 := by simp
        _ ≤ (16 * (m + 1 : ℝ) ^ 3) * (2 * (M : ℝ)) ^ 2 := by gcongr
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    calc ∫ ω, (h2 m ω) ^ 2 ∂μ
        ≤ ∫ ω, ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 * ((16 * (m + 1 : ℝ) ^ 3) *
            ∑ k ∈ I, (d k ω) ^ 2) ∂μ :=
          integral_mono (hh2_mem m).integrable_sq hint_rhs hpt
      _ = ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 * ((16 * (m + 1 : ℝ) ^ 3) *
            ∑ k ∈ I, ∫ ω, (d k ω) ^ 2 ∂μ) := by
          rw [integral_const_mul, integral_const_mul,
            integral_finset_sum_real _ fun k _ ↦ (hd_mem k).integrable_sq]
      _ ≤ ((((m + 1) ^ 4 : ℝ))⁻¹) ^ 2 * ((16 * (m + 1 : ℝ) ^ 3) *
            ((16 * (m + 1 : ℝ) ^ 3) * (2 * (M : ℝ)) ^ 2)) := by gcongr
      _ = (32 * (M : ℝ)) ^ 2 * (((m + 1 : ℝ))⁻¹) ^ 2 := by
          field_simp
          ring
  have hsum_inv_sq : Summable (fun m : ℕ ↦ (((m + 1 : ℝ))⁻¹) ^ 2) := by
    have h : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    have hcomp := h.comp_injective (fun a b (hab : a + 1 = b + 1) ↦ Nat.succ.inj hab)
    refine hcomp.congr fun m ↦ ?_
    simp [Function.comp, one_div, inv_pow]
  have hae1 : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ h1 m ω) atTop (𝓝 0) :=
    ae_tendsto_zero_of_summable_integral_sq
      (fun m ↦ (hh1_mem m).integrable_sq) fun N ↦ by
        calc ∑ m ∈ Finset.range N, ∫ ω, (h1 m ω) ^ 2 ∂μ
            ≤ ∑ m ∈ Finset.range N, (4 * (M : ℝ) ^ 2 + 4) * (((m + 1 : ℝ))⁻¹) ^ 2 :=
              Finset.sum_le_sum fun m _ ↦ hh1_int_le m
          _ = (4 * (M : ℝ) ^ 2 + 4) * ∑ m ∈ Finset.range N, (((m + 1 : ℝ))⁻¹) ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ (4 * (M : ℝ) ^ 2 + 4) * ∑' m : ℕ, (((m + 1 : ℝ))⁻¹) ^ 2 := by
              gcongr
              exact hsum_inv_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  have hae2 : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ h2 m ω) atTop (𝓝 0) :=
    ae_tendsto_zero_of_summable_integral_sq
      (fun m ↦ (hh2_mem m).integrable_sq) fun N ↦ by
        calc ∑ m ∈ Finset.range N, ∫ ω, (h2 m ω) ^ 2 ∂μ
            ≤ ∑ m ∈ Finset.range N, (32 * (M : ℝ)) ^ 2 * (((m + 1 : ℝ))⁻¹) ^ 2 :=
              Finset.sum_le_sum fun m _ ↦ hh2_int_le m
          _ = (32 * (M : ℝ)) ^ 2 * ∑ m ∈ Finset.range N, (((m + 1 : ℝ))⁻¹) ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ (32 * (M : ℝ)) ^ 2 * ∑' m : ℕ, (((m + 1 : ℝ))⁻¹) ^ 2 := by
              gcongr
              exact hsum_inv_sq.sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
  filter_upwards [hae1, hae2] with ω hω1 hω2
  have hS_zero : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), d k ω)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hω1 hω2 ⊢
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := hω1 (ε / 2) (half_pos hε)
    obtain ⟨M₂, hM₂⟩ := hω2 (ε / 2) (half_pos hε)
    let M₀ := max M₁ M₂
    refine ⟨(M₀ + 1) ^ 4, fun N hN ↦ ?_⟩
    obtain ⟨m, hm_lo, hm_hi⟩ := exists_quartic_bracket (by omega : 1 ≤ N + 1)
    have hm_ge : M₀ ≤ m := by
      by_contra hlt
      push Not at hlt
      have h1 : m + 2 ≤ M₀ + 1 := by omega
      have h2' : (m + 2) ^ 4 ≤ (M₀ + 1) ^ 4 := Nat.pow_le_pow_left h1 4
      omega
    have hm1_pos : (0 : ℝ) < ((m + 1) ^ 4 : ℝ) := by positivity
    have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hm_le_N : ((m + 1) ^ 4 : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hm_lo
    have hsum_split : ∑ k ∈ Finset.range (N + 1), d k ω =
        (∑ k ∈ Finset.range ((m + 1) ^ 4), d k ω) +
          ∑ k ∈ Finset.Ico ((m + 1) ^ 4) (N + 1), d k ω :=
      (Finset.sum_range_add_sum_Ico (fun k ↦ d k ω) hm_lo).symm
    have htail_le : |∑ k ∈ Finset.Ico ((m + 1) ^ 4) (N + 1), d k ω| ≤
        ∑ k ∈ Finset.Ico ((m + 1) ^ 4) ((m + 2) ^ 4), |d k ω| := by
      calc |∑ k ∈ Finset.Ico ((m + 1) ^ 4) (N + 1), d k ω|
          ≤ ∑ k ∈ Finset.Ico ((m + 1) ^ 4) (N + 1), |d k ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico ((m + 1) ^ 4) ((m + 2) ^ 4), |d k ω| :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (Nat.le_of_lt hm_hi))
              fun _ _ _ ↦ abs_nonneg _
    have h1_bound : |h1 m ω| < ε / 2 := by
      simpa [Real.dist_eq] using hM₁ m (le_trans (le_max_left _ _) hm_ge)
    have h2_bound : h2 m ω < ε / 2 := by
      have hh2_nonneg : 0 ≤ h2 m ω :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have h := hM₂ m (le_trans (le_max_right _ _) hm_ge)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hh2_nonneg] at h
    rw [Real.dist_eq, sub_zero, hsum_split, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN1_pos.le)]
    calc ((N + 1 : ℝ))⁻¹ * |(∑ k ∈ Finset.range ((m + 1) ^ 4), d k ω) +
            ∑ k ∈ Finset.Ico ((m + 1) ^ 4) (N + 1), d k ω|
        ≤ ((N + 1 : ℝ))⁻¹ * (|∑ k ∈ Finset.range ((m + 1) ^ 4), d k ω| +
            |∑ k ∈ Finset.Ico ((m + 1) ^ 4) (N + 1), d k ω|) := by
          gcongr
          exact abs_add_le _ _
      _ ≤ (((m + 1) ^ 4 : ℝ))⁻¹ * (|∑ k ∈ Finset.range ((m + 1) ^ 4), d k ω| +
            ∑ k ∈ Finset.Ico ((m + 1) ^ 4) ((m + 2) ^ 4), |d k ω|) := by
          exact mul_le_mul (inv_anti₀ hm1_pos hm_le_N) (add_le_add_right htail_le _)
            (by positivity) (by positivity)
      _ = |h1 m ω| + h2 m ω := by
          dsimp only [h1, h2]
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm1_pos.le), mul_add]
      _ < ε / 2 + ε / 2 := add_lt_add h1_bound h2_bound
      _ = ε := add_halves ε
  have hrewrite : (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), f (α (β (ψ k))) ω) =
      fun N : ℕ ↦ (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), d k ω) + g ω := by
    ext N
    have hsum_d : ∑ k ∈ Finset.range (N + 1), d k ω =
        (∑ k ∈ Finset.range (N + 1), f (α (β (ψ k))) ω) - (N + 1 : ℝ) * g ω := by
      simp [d, Finset.sum_sub_distrib]
    rw [hsum_d]
    have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  simp only [Function.comp_apply]
  rw [hrewrite]
  simpa using hS_zero.add_const (g ω)

end L2Komlos

end MeasureTheory


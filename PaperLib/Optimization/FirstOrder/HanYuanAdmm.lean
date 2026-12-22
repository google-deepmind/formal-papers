/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.MultiBlockAdmm

/-!
# Han–Yuan Strongly Convex Multi-Block ADMM Convergence

General Hilbert-space convergence theory for the direct multi-block alternating direction method of
multipliers (ADMM) on linearly constrained separable strongly convex optimization problems
$$\min_{x} \sum_{c=0}^{C-1} f_c(x_c) \qquad \text{s.t.} \quad \sum_{c=0}^{C-1} A_c x_c = b$$
following Han–Yuan (2012), together with concrete non-vacuity and sharpness witnesses for both
2-block and 3-block ADMM.

## Main declarations

* **Han–Yuan Lyapunov potential & descent**: `Optimization.hanYuanLyapunov`,
  `Optimization.hanYuanLyapunov_def`, `Optimization.hanYuanLyapunov_nonneg`,
  `Optimization.hanYuanLyapunov_step_le`, `Optimization.hanYuanLyapunov_step_le_opNorm`,
  `Optimization.antitone_hanYuanLyapunov`.
* **Strongly convex multi-block ADMM convergence**:
  `Optimization.tendsto_of_isMultiBlockAdmmSeq_strongConvex` (sharp threshold
  `((C : ℝ) - 2) * ρ * ‖A c‖ ^ 2 < 2 * μ c`, requiring `[FiniteDimensional ℝ F]` only on the
  constraint space `F`), `Optimization.tendsto_of_isMultiBlockAdmmSeq_hanYuan` (exact Han–Yuan
  condition `3 * ((C : ℝ) - 1) * ρ * ‖A c‖ ^ 2 < 2 * μ c`), and
  `Optimization.tendsto_of_isMultiBlockAdmmSeq_hanYuan_div` (equivalent division form).
* **Non-vacuity & sharpness witnesses**: `Optimization.exists_twoBlockAdmm_convergence_fin2`
  (2-block non-strongly-convex convergence), `Optimization.exists_multiBlockAdmm_strongConvex_fin3`
  (3-block strongly convex convergence on `Fin 3`), and
  `Optimization.exists_isMultiBlockMin_not_kkt_not_dualMin_fin2` (primal minimizer without KKT or
  dual minimizer, demonstrating necessity of the KKT hypothesis).

## References

* João F. C. Mota, *Communication-Efficient Algorithms For Distributed Optimization*,
  arXiv:1312.0263 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Optimization

/-! ### Private algebraic and analytic helpers -/

section PrivateHelpers

private lemma strong_monotone_of_mem_subdifferential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {φ : H → EReal} (hφ : TauCeti.IsStrongConvexEReal μ φ)
    {x₁ x₂ v₁ v₂ : H} (h₁ : v₁ ∈ TauCeti.subdifferential (innerₗ H) φ x₁)
    (h₂ : v₂ ∈ TauCeti.subdifferential (innerₗ H) φ x₂) :
    μ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, v₁ - v₂⟫_ℝ := by
  have h12 := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hφ h₁
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h₂)
  have h21 := TauCeti.toReal_add_inner_add_half_mul_norm_sq_le_of_mem_subdifferential hφ h₂
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) h₁)
  rw [← neg_sub x₁ x₂, inner_neg_left, norm_neg] at h12
  rw [inner_sub_right]; linarith

private lemma tendsto_of_norm_sq_le {H : Type*} [NormedAddCommGroup H] {u : ℕ → H} {W : ℕ → ℝ}
    {c : ℝ} (hc : 0 < c) (hW : Tendsto W atTop (𝓝 0)) (hle : ∀ k, c * ‖u k‖ ^ 2 ≤ W k) :
    Tendsto u atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ c⁻¹ * W k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hW.const_mul c⁻¹
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hmul
    rw [← div_eq_inv_mul, le_div_iff₀' hc]; exact hle k
  have hsqrt : Tendsto (fun k ↦ √(‖u k‖ ^ 2)) atTop (𝓝 √0) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hsqrt

private lemma norm_le_of_mul_norm_sq_le {H : Type*} [NormedAddCommGroup H] {u u₀ : H} {c B : ℝ}
    (hc : 0 < c) (hle : c * ‖u - u₀‖ ^ 2 ≤ B) : ‖u‖ ≤ √(B / c) + ‖u₀‖ := by
  have hsq : ‖u - u₀‖ ^ 2 ≤ B / c := by rwa [le_div_iff₀' hc]
  linarith [Real.le_sqrt_of_sq_le hsq, norm_le_norm_sub_add u u₀]

private lemma tendsto_zero_of_lyapunov_step {V g : ℕ → ℝ} (hVnn : ∀ k, 0 ≤ V k)
    (hgnn : ∀ k, 0 ≤ g k) (hstep : ∀ k, V (k + 1) + g k ≤ V k) : Tendsto g atTop (𝓝 0) := by
  have hbound : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k ≤ V 0 := fun K ↦ by
    have htel : ∑ k ∈ Finset.range K, g k ≤ V 0 - V K := by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ]; linarith only [ih, hstep K]
    linarith only [htel, hVnn K]
  exact (summable_of_sum_range_le hgnn hbound).tendsto_atTop_zero

private lemma card_fin_gt {C : ℕ} (c : Fin C) :
    (Finset.univ.filter fun j : Fin C ↦ c < j).card = C - 1 - c.val := by
  rw [← Finset.card_image_of_injOn (f := Fin.val) fun _ _ _ _ h ↦ Fin.ext h]
  have himg : (Finset.univ.filter fun j : Fin C ↦ c < j).image Fin.val = Finset.Ioo c.val C := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioo]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨hj, j.isLt⟩, fun ⟨hcm, hmC⟩ ↦ ⟨⟨m, hmC⟩, hcm, rfl⟩⟩
  rw [himg, Nat.card_Ioo]; omega

private lemma card_fin_lt {C : ℕ} (j : Fin C) :
    (Finset.univ.filter fun c : Fin C ↦ c < j).card = j.val := by
  rw [← Finset.card_image_of_injOn (f := Fin.val) fun _ _ _ _ h ↦ Fin.ext h]
  have himg : (Finset.univ.filter fun c : Fin C ↦ c < j).image Fin.val = Finset.Iio j.val := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    exact ⟨fun ⟨c, hc, h⟩ ↦ h ▸ hc, fun hmj ↦ ⟨⟨m, hmj.trans j.isLt⟩, hmj, rfl⟩⟩
  rw [himg, Nat.card_Iio]

private lemma norm_sum_sq_eq_sum_norm_sq_add_two_sum_lt {C : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a : Fin C → F) :
    ‖∑ c : Fin C, a c‖ ^ 2 = (∑ c : Fin C, ‖a c‖ ^ 2) +
      2 * ∑ c : Fin C, ∑ j : Fin C, if c < j then ⟪a c, a j⟫_ℝ else 0 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  have hsplit : ∀ c : Fin C, (∑ j : Fin C, ⟪a c, a j⟫_ℝ) =
      ‖a c‖ ^ 2 + (∑ j : Fin C, if c < j then ⟪a c, a j⟫_ℝ else 0) +
        (∑ j : Fin C, if j < c then ⟪a c, a j⟫_ℝ else 0) := fun c ↦ by
    rw [← real_inner_self_eq_norm_sq,
      show ⟪a c, a c⟫_ℝ = ∑ j : Fin C, if j = c then ⟪a c, a j⟫_ℝ else 0 by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy j c with hlt | rfl | hgt
    · simp [hlt, hlt.ne, not_lt_of_gt hlt]
    · simp
    · simp [hgt, hgt.ne', not_lt_of_gt hgt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsym : (∑ c : Fin C, ∑ j : Fin C, if j < c then ⟪a c, a j⟫_ℝ else 0) =
      ∑ c : Fin C, ∑ j : Fin C, if c < j then ⟪a c, a j⟫_ℝ else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> [exact real_inner_comm (a j) (a c); rfl]
  rw [hsym]; ring

private lemma neg_two_mul_sum_inner_le {C : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (a b : Fin C → F) :
    -(2 : ℝ) * (∑ c : Fin C, ∑ j : Fin C, if c < j then ⟪a c, b j⟫_ℝ else 0) ≤
      (∑ c : Fin C, ((C - 1 - c.val : ℕ) : ℝ) * ‖a c‖ ^ 2) +
        (∑ j : Fin C, (j.val : ℝ) * ‖b j‖ ^ 2) := by
  have hpair : ∀ c j : Fin C,
      -(2 : ℝ) * (if c < j then ⟪a c, b j⟫_ℝ else 0) ≤
        (if c < j then ‖a c‖ ^ 2 else 0) + (if c < j then ‖b j‖ ^ 2 else 0) := fun c j ↦ by
    split_ifs
    · have hsq : 0 ≤ ‖a c + b j‖ ^ 2 := sq_nonneg _
      rw [norm_add_sq_real] at hsq; linarith
    · norm_num
  have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpair c j
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have ha : (∑ c : Fin C, ∑ j : Fin C, if c < j then ‖a c‖ ^ 2 else 0) =
      ∑ c : Fin C, ((C - 1 - c.val : ℕ) : ℝ) * ‖a c‖ ^ 2 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_gt]
  have hb : (∑ c : Fin C, ∑ j : Fin C, if c < j then ‖b j‖ ^ 2 else 0) =
      ∑ j : Fin C, (j.val : ℝ) * ‖b j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_lt]
  rwa [ha, hb] at hsum

private lemma sub_one_sub_val_cast {C : ℕ} (c : Fin C) :
    ((C - 1 - c.val : ℕ) : ℝ) = (C : ℝ) - 1 - (c.val : ℝ) := by
  have h1 : 1 ≤ C := Nat.pos_of_ne_zero (Fin.pos c).ne'
  have h2 : c.val ≤ C - 1 := Nat.le_sub_one_of_lt c.isLt
  rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]

private lemma tendsto_finset_sum_zero {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {g : ι → ℕ → M} (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    simpa only [add_zero] using
      (hg i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma convex_epigraph_of_strongConvex {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ : ℝ} (hμ : 0 ≤ μ) {φ : H → EReal}
    (hstrong : TauCeti.IsStrongConvexEReal μ φ) :
    Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp_top : φ p.1 ≠ ⊤ := fun htop ↦ by simp [htop] at hp
  have hq_top : φ q.1 ≠ ⊤ := fun htop ↦ by simp [htop] at hq
  have hp_real : (φ p.1).toReal ≤ p.2 := by
    rwa [← EReal.coe_toReal hp_top (hstrong.1 p.1), EReal.coe_le_coe_iff] at hp
  have hq_real : (φ q.1).toReal ≤ q.2 := by
    rwa [← EReal.coe_toReal hq_top (hstrong.1 q.1), EReal.coe_le_coe_iff] at hq
  have hdom : φ (a • p.1 + b • q.1) ≠ ⊤ := hstrong.2.1 hp_top hq_top ha hb hab
  have hsc := hstrong.2.2 hp_top hq_top ha hb hab
  simp only [smul_eq_mul] at hsc
  rw [← EReal.coe_toReal hdom (hstrong.1 _), EReal.coe_le_coe_iff]
  have hquad : 0 ≤ μ / 2 * a * b * ‖p.1 - q.1‖ ^ 2 := by positivity
  nlinarith

end PrivateHelpers

/-! ### 1. Han–Yuan Lyapunov potential and one-step descent -/

section HanYuanDescent

variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Han–Yuan Lyapunov potential
`(1 / (2 * ρ)) * ‖lam_k - lamStar‖ ^ 2 + (ρ / 2) * ∑ c, c.val * ‖A c (x_k c - xStar c)‖ ^ 2`
for `C`-block strongly convex ADMM. -/
def hanYuanLyapunov (A : ∀ c : Fin C, E c →L[ℝ] F) (ρ : ℝ) (xStar : ∀ c : Fin C, E c)
    (lamStar : F) (x_k : ∀ c : Fin C, E c) (lam_k : F) : ℝ :=
  (1 / (2 * ρ)) * ‖lam_k - lamStar‖ ^ 2 +
    (ρ / 2) * ∑ c : Fin C, (c.val : ℝ) * ‖A c (x_k c - xStar c)‖ ^ 2

/-- Definitional formula for `Optimization.hanYuanLyapunov`. -/
theorem hanYuanLyapunov_def (A : ∀ c : Fin C, E c →L[ℝ] F) (ρ : ℝ) (xStar : ∀ c : Fin C, E c)
    (lamStar : F) (x_k : ∀ c : Fin C, E c) (lam_k : F) :
    hanYuanLyapunov A ρ xStar lamStar x_k lam_k =
      (1 / (2 * ρ)) * ‖lam_k - lamStar‖ ^ 2 +
        (ρ / 2) * ∑ c : Fin C, (c.val : ℝ) * ‖A c (x_k c - xStar c)‖ ^ 2 := rfl

/-- Nonnegativity of `Optimization.hanYuanLyapunov` whenever `0 < ρ`. -/
theorem hanYuanLyapunov_nonneg (A : ∀ c : Fin C, E c →L[ℝ] F) {ρ : ℝ} (hρ : 0 < ρ)
    (xStar : ∀ c : Fin C, E c) (lamStar : F) (x_k : ∀ c : Fin C, E c) (lam_k : F) :
    0 ≤ hanYuanLyapunov A ρ xStar lamStar x_k lam_k := by
  rw [hanYuanLyapunov_def]
  have hsum : 0 ≤ ∑ c : Fin C, (c.val : ℝ) * ‖A c (x_k c - xStar c)‖ ^ 2 :=
    Finset.sum_nonneg fun c _ ↦ by positivity
  positivity

private lemma admm_block_subgradient [∀ c, CompleteSpace (E c)] [CompleteSpace F]
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    (hprop : ∀ c, TauCeti.IsProper (f c))
    (hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2}) (hρ : 0 < ρ)
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam)
    (k : ℕ) (c : Fin C) :
    -(A c).adjoint (lam (k + 1) +
        ρ • ∑ j : Fin C, if c < j then A j (x k j - x (k + 1) j) else 0) ∈
      TauCeti.subdifferential (innerₗ (E c)) (f c) (x (k + 1) c) := by
  obtain ⟨hsub, hlam⟩ := hseq k
  have hm := (isMultiBlockSubMin_iff_mem_subdifferential (hprop c) (hconv c) hρ).mp (hsub c)
  rwa [add_multiBlockPartialResidual_eq_residual_add, smul_add, ← add_assoc, ← hlam] at hm

/-- Exact one-step Lyapunov descent inequality for strongly convex multi-block ADMM:
for `0 < ρ`, proper `μ c`-strongly convex block objectives `f c` (with `0 ≤ μ c`), a KKT pair
`(xStar, lamStar)`, and any multi-block ADMM sequence `(x, lam)`,
`hanYuanLyapunov ... (k + 1)` plus the blockwise descent sum
`∑ c, (μ c * ‖x (k + 1) c - xStar c‖ ^ 2`
`- (ρ / 2) * ((C : ℝ) - 2) * ‖A c (x (k + 1) c - xStar c)‖ ^ 2)`
is at most `hanYuanLyapunov ... k`. -/
theorem hanYuanLyapunov_step_le [∀ c, CompleteSpace (E c)] [CompleteSpace F]
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    {μ : Fin C → ℝ} (hprop : ∀ c, TauCeti.IsProper (f c)) (hμ : ∀ c, 0 ≤ μ c)
    (hstrong : ∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) (hρ : 0 < ρ)
    {xStar : ∀ c : Fin C, E c} {lamStar : F} (hkkt : IsMultiBlockKKT f A b xStar lamStar)
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam)
    (k : ℕ) :
    hanYuanLyapunov A ρ xStar lamStar (x (k + 1)) (lam (k + 1)) +
        ∑ c : Fin C, (μ c * ‖x (k + 1) c - xStar c‖ ^ 2 -
          (ρ / 2) * ((C : ℝ) - 2) * ‖A c (x (k + 1) c - xStar c)‖ ^ 2) ≤
      hanYuanLyapunov A ρ xStar lamStar (x k) (lam k) := by
  have hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2} := fun c ↦
    convex_epigraph_of_strongConvex (hμ c) (hstrong c)
  set a : Fin C → F := fun c ↦ A c (x (k + 1) c - xStar c)
  set d : Fin C → F := fun c ↦ A c (x k c - xStar c)
  set r : F := multiBlockResidual A b (x (k + 1))
  have hr_eq : r = ∑ c : Fin C, a c := by
    dsimp only [r, a]
    rw [multiBlockResidual_def, ← hkkt.1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ (map_sub (A c) _ _).symm
  have hblock : ∀ c : Fin C,
      μ c * ‖x (k + 1) c - xStar c‖ ^ 2 ≤
        -⟪a c, lam (k + 1) - lamStar⟫_ℝ +
          ρ * (∑ j : Fin C, if c < j then ⟪a c, a j⟫_ℝ else 0) -
          ρ * (∑ j : Fin C, if c < j then ⟪a c, d j⟫_ℝ else 0) := fun c ↦ by
    have hgc := admm_block_subgradient hprop hconv hρ hseq k c
    have hsm := strong_monotone_of_mem_subdifferential (hstrong c) hgc (hkkt.2 c)
    have htail : (∑ j : Fin C, if c < j then A j (x k j - x (k + 1) j) else 0) =
        ∑ j : Fin C, if c < j then d j - a j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · dsimp only [d, a]; rw [← map_sub]; congr 1; abel
      · rfl
    have hv : -(A c).adjoint (lam (k + 1) +
          ρ • ∑ j : Fin C, if c < j then A j (x k j - x (k + 1) j) else 0) -
          -(A c).adjoint lamStar =
        -(A c).adjoint ((lam (k + 1) - lamStar) +
          ρ • ∑ j : Fin C, if c < j then d j - a j else 0) := by
      rw [htail]; simp only [map_add, map_sub, map_smul]; abel
    rw [hv, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, inner_add_right,
      real_inner_smul_right, inner_sum] at hsm
    have hinner : (∑ j : Fin C, ⟪a c, if c < j then d j - a j else 0⟫_ℝ) =
        (∑ j : Fin C, if c < j then ⟪a c, d j⟫_ℝ else 0) -
          (∑ j : Fin C, if c < j then ⟪a c, a j⟫_ℝ else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> [exact inner_sub_right (a c) (d j) (a j); simp]
    rw [hinner] at hsm
    linarith
  have hsum_block := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hblock c
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hsum_block
  rw [← sum_inner, ← hr_eq] at hsum_block
  have hlam_id : (1 / (2 * ρ)) * ‖lam k - lamStar‖ ^ 2 -
      (1 / (2 * ρ)) * ‖lam (k + 1) - lamStar‖ ^ 2 =
      -⟪r, lam (k + 1) - lamStar⟫_ℝ + (ρ / 2) * ‖r‖ ^ 2 := by
    have hlam_eq : lam k - lamStar = (lam (k + 1) - lamStar) - ρ • r := by
      rw [(hseq k).2]; abel
    rw [hlam_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le,
      mul_pow, real_inner_comm (lam (k + 1) - lamStar) r]
    field_simp [hρ.ne']; ring
  have hr_norm : (ρ / 2) * ‖r‖ ^ 2 = (ρ / 2) * (∑ c : Fin C, ‖a c‖ ^ 2) +
      ρ * ∑ c : Fin C, ∑ j : Fin C, if c < j then ⟪a c, a j⟫_ℝ else 0 := by
    rw [hr_eq, norm_sum_sq_eq_sum_norm_sq_add_two_sum_lt]; ring
  have hcross : -ρ * (∑ c : Fin C, ∑ j : Fin C, if c < j then ⟪a c, d j⟫_ℝ else 0) ≤
      (ρ / 2) * (∑ c : Fin C, ((C - 1 - c.val : ℕ) : ℝ) * ‖a c‖ ^ 2) +
        (ρ / 2) * (∑ j : Fin C, (j.val : ℝ) * ‖d j‖ ^ 2) := by
    have hcs := mul_le_mul_of_nonneg_left (neg_two_mul_sum_inner_le a d) (half_pos hρ).le
    linarith
  have ha_coeff : (ρ / 2) * (∑ c : Fin C, ((C - 1 - c.val : ℕ) : ℝ) * ‖a c‖ ^ 2) -
      (ρ / 2) * (∑ c : Fin C, ‖a c‖ ^ 2) =
      (∑ c : Fin C, (ρ / 2) * ((C : ℝ) - 2) * ‖a c‖ ^ 2) -
        (ρ / 2) * (∑ c : Fin C, (c.val : ℝ) * ‖a c‖ ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sub_one_sub_val_cast c]; ring
  rw [hanYuanLyapunov_def, hanYuanLyapunov_def, Finset.sum_sub_distrib]
  change (1 / (2 * ρ)) * ‖lam (k + 1) - lamStar‖ ^ 2 +
      (ρ / 2) * (∑ c : Fin C, (c.val : ℝ) * ‖a c‖ ^ 2) +
      ((∑ c : Fin C, μ c * ‖x (k + 1) c - xStar c‖ ^ 2) -
        ∑ c : Fin C, (ρ / 2) * ((C : ℝ) - 2) * ‖a c‖ ^ 2) ≤
    (1 / (2 * ρ)) * ‖lam k - lamStar‖ ^ 2 + (ρ / 2) * (∑ c : Fin C, (c.val : ℝ) * ‖d c‖ ^ 2)
  linarith

/-- Operator-norm form of the one-step Han–Yuan Lyapunov descent inequality for `2 ≤ C`:
each block contributes `(μ c - (ρ / 2) * ((C : ℝ) - 2) * ‖A c‖ ^ 2) * ‖x (k + 1) c - xStar c‖ ^ 2`
of Lyapunov decrease. -/
theorem hanYuanLyapunov_step_le_opNorm [∀ c, CompleteSpace (E c)] [CompleteSpace F]
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    {μ : Fin C → ℝ} (hC : 2 ≤ C) (hprop : ∀ c, TauCeti.IsProper (f c)) (hμ : ∀ c, 0 ≤ μ c)
    (hstrong : ∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) (hρ : 0 < ρ)
    {xStar : ∀ c : Fin C, E c} {lamStar : F} (hkkt : IsMultiBlockKKT f A b xStar lamStar)
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam)
    (k : ℕ) :
    hanYuanLyapunov A ρ xStar lamStar (x (k + 1)) (lam (k + 1)) +
        ∑ c : Fin C, (μ c - (ρ / 2) * ((C : ℝ) - 2) * ‖A c‖ ^ 2) *
          ‖x (k + 1) c - xStar c‖ ^ 2 ≤
      hanYuanLyapunov A ρ xStar lamStar (x k) (lam k) := by
  have hC2 : (0 : ℝ) ≤ (C : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    linarith
  have hstep := hanYuanLyapunov_step_le hprop hμ hstrong hρ hkkt hseq k
  have hsum_le : ∑ c : Fin C, (μ c - (ρ / 2) * ((C : ℝ) - 2) * ‖A c‖ ^ 2) *
        ‖x (k + 1) c - xStar c‖ ^ 2 ≤
      ∑ c : Fin C, (μ c * ‖x (k + 1) c - xStar c‖ ^ 2 -
        (ρ / 2) * ((C : ℝ) - 2) * ‖A c (x (k + 1) c - xStar c)‖ ^ 2) := by
    refine Finset.sum_le_sum fun c _ ↦ ?_
    have hnorm : ‖A c (x (k + 1) c - xStar c)‖ ^ 2 ≤
        ‖A c‖ ^ 2 * ‖x (k + 1) c - xStar c‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((A c).le_opNorm _) 2
    have hcoef : 0 ≤ (ρ / 2) * ((C : ℝ) - 2) := by positivity
    nlinarith
  linarith

/-- Antitonicity of `k ↦ hanYuanLyapunov A ρ xStar lamStar (x k) (lam k)` along any strongly convex
multi-block ADMM sequence whenever `2 ≤ C` and `((C : ℝ) - 2) * ρ * ‖A c‖ ^ 2 ≤ 2 * μ c`. -/
theorem antitone_hanYuanLyapunov [∀ c, CompleteSpace (E c)] [CompleteSpace F]
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    {μ : Fin C → ℝ} (hC : 2 ≤ C) (hprop : ∀ c, TauCeti.IsProper (f c)) (hμ : ∀ c, 0 ≤ μ c)
    (hstrong : ∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) (hρ : 0 < ρ)
    (hbound : ∀ c : Fin C, ((C : ℝ) - 2) * ρ * ‖A c‖ ^ 2 ≤ 2 * μ c)
    {xStar : ∀ c : Fin C, E c} {lamStar : F} (hkkt : IsMultiBlockKKT f A b xStar lamStar)
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam) :
    Antitone (fun k : ℕ ↦ hanYuanLyapunov A ρ xStar lamStar (x k) (lam k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hstep := hanYuanLyapunov_step_le_opNorm hC hprop hμ hstrong hρ hkkt hseq k
    have hsum_nn : 0 ≤ ∑ c : Fin C, (μ c - (ρ / 2) * ((C : ℝ) - 2) * ‖A c‖ ^ 2) *
        ‖x (k + 1) c - xStar c‖ ^ 2 :=
      Finset.sum_nonneg fun c _ ↦
        mul_nonneg (by linarith [hbound c]) (sq_nonneg _)
    linarith

end HanYuanDescent

/-! ### 2. Strongly convex multi-block ADMM convergence theorems -/

section HanYuanConvergence

variable {C : ℕ} {E : Fin C → Type*} {F : Type*}
  [∀ c, NormedAddCommGroup (E c)] [∀ c, InnerProductSpace ℝ (E c)] [∀ c, CompleteSpace (E c)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Strongly Convex Multi-Block ADMM Global Convergence** (sharp Lyapunov threshold):
for `2 ≤ C`, proper lower semicontinuous `μ c`-strongly convex block objectives `f c` on complete
real inner product spaces `E c`, a finite-dimensional constraint space `F`, `0 < ρ`, a KKT point
`(xStar, lam₀)`, and `((C : ℝ) - 2) * ρ * ‖A c‖ ^ 2 < 2 * μ c` for every block `c`, any multi-block
ADMM sequence `(x, lam)` converges to `(xStar, lamStar)` for a dual KKT multiplier `lamStar`,
where `xStar` is the unique global primal minimizer and `lamStar` is a global dual minimizer. -/
theorem tendsto_of_isMultiBlockAdmmSeq_strongConvex
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    {μ : Fin C → ℝ} (hC : 2 ≤ C) (hprop : ∀ c, TauCeti.IsProper (f c))
    (hlsc : ∀ c, LowerSemicontinuous (f c)) (hμ : ∀ c, 0 < μ c)
    (hstrong : ∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) (hρ : 0 < ρ)
    (hbound : ∀ c : Fin C, ((C : ℝ) - 2) * ρ * ‖A c‖ ^ 2 < 2 * μ c)
    {xStar : ∀ c : Fin C, E c} (hkkt : ∃ lam₀, IsMultiBlockKKT f A b xStar lam₀)
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam) :
    ∃ lamStar : F, IsMultiBlockKKT f A b xStar lamStar ∧
      IsMultiBlockMin f A b xStar ∧ IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar) := by
  obtain ⟨lam₀, hkkt₀⟩ := hkkt
  have hμ_nn : ∀ c, 0 ≤ μ c := fun c ↦ (hμ c).le
  have hconv : ∀ c, Convex ℝ {p : E c × ℝ | f c p.1 ≤ p.2} := fun c ↦
    convex_epigraph_of_strongConvex (hμ_nn c) (hstrong c)
  have hbound_le : ∀ c : Fin C, ((C : ℝ) - 2) * ρ * ‖A c‖ ^ 2 ≤ 2 * μ c :=
    fun c ↦ (hbound c).le
  let γ : Fin C → ℝ := fun c ↦ μ c - (ρ / 2) * ((C : ℝ) - 2) * ‖A c‖ ^ 2
  have hγ_pos : ∀ c : Fin C, 0 < γ c := fun c ↦ by dsimp only [γ]; linarith [hbound c]
  let V₀ : ℕ → ℝ := fun k ↦ hanYuanLyapunov A ρ xStar lam₀ (x k) (lam k)
  let g : ℕ → ℝ := fun k ↦ ∑ c : Fin C, γ c * ‖x (k + 1) c - xStar c‖ ^ 2
  have hstep₀ : ∀ k, V₀ (k + 1) + g k ≤ V₀ k := fun k ↦
    hanYuanLyapunov_step_le_opNorm hC hprop hμ_nn hstrong hρ hkkt₀ hseq k
  have hg_zero : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_lyapunov_step (fun k ↦ hanYuanLyapunov_nonneg A hρ _ _ _ _)
      (fun k ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (hγ_pos c).le (sq_nonneg _)) hstep₀
  have hx_block_conv : ∀ c : Fin C, Tendsto (fun k ↦ x k c) atTop (𝓝 (xStar c)) := fun c ↦ by
    rw [← tendsto_add_atTop_iff_nat 1, ← tendsto_sub_nhds_zero_iff]
    exact tendsto_of_norm_sq_le (hγ_pos c) hg_zero fun k ↦
      Finset.single_le_sum (f := fun j ↦ γ j * ‖x (k + 1) j - xStar j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (hγ_pos j).le (sq_nonneg _)) (Finset.mem_univ c)
  have hx_conv : Tendsto x atTop (𝓝 xStar) := tendsto_pi_nhds.mpr hx_block_conv
  have hanti₀ : Antitone V₀ :=
    antitone_hanYuanLyapunov hC hprop hμ_nn hstrong hρ hbound_le hkkt₀ hseq
  let R : ℝ := √(V₀ 0 / (1 / (2 * ρ))) + ‖lam₀‖
  have hlam_ball : ∀ k : ℕ, lam (k + 1) ∈ Metric.closedBall (0 : F) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine norm_le_of_mul_norm_sq_le (c := 1 / (2 * ρ)) (by positivity) ?_
    have hV := hanti₀ (Nat.zero_le (k + 1))
    dsimp only [V₀] at hV; rw [hanYuanLyapunov_def] at hV
    have hsum_nn : 0 ≤ (ρ / 2) * ∑ c : Fin C, (c.val : ℝ) * ‖A c (x (k + 1) c - xStar c)‖ ^ 2 :=
      mul_nonneg (half_pos hρ).le (Finset.sum_nonneg fun c _ ↦ by positivity)
    linarith
  obtain ⟨lamStar, _, κ, hκ_mono, hlam_sub⟩ :=
    (isCompact_closedBall (0 : F) R).tendsto_subseq hlam_ball
  have hkktStar : IsMultiBlockKKT f A b xStar lamStar := by
    refine ⟨hkkt₀.1, fun c ↦ ?_⟩
    have hdiff_zero : ∀ j : Fin C,
        Tendsto (fun k ↦ A j (x k j - x (k + 1) j)) atTop (𝓝 0) := fun j ↦ by
      have hsub : Tendsto (fun k ↦ x k j - x (k + 1) j) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          (hx_block_conv j).sub ((hx_block_conv j).comp (tendsto_add_atTop_nat 1))
      simpa only [Function.comp_def, map_zero] using ((A j).continuous.tendsto 0).comp hsub
    have htail_zero : Tendsto
        (fun k ↦ ∑ j : Fin C, if c < j then A j (x k j - x (k + 1) j) else 0) atTop (𝓝 0) := by
      have hterm : ∀ j : Fin C,
          Tendsto (fun k ↦ if c < j then A j (x k j - x (k + 1) j) else 0) atTop (𝓝 0) :=
        fun j ↦ by
          by_cases hcj : c < j
          · simpa only [hcj, ↓reduceIte] using hdiff_zero j
          · simpa only [hcj, ↓reduceIte] using tendsto_const_nhds (x := (0 : F))
      exact tendsto_finset_sum_zero Finset.univ fun j _ ↦ hterm j
    have harg : Tendsto (fun n ↦ lam (κ n + 1) +
          ρ • ∑ j : Fin C, if c < j then A j (x (κ n) j - x (κ n + 1) j) else 0)
        atTop (𝓝 lamStar) := by
      simpa only [Function.comp_def, smul_zero, add_zero] using
        hlam_sub.add ((htail_zero.comp hκ_mono.tendsto_atTop).const_smul ρ)
    have hv : Tendsto (fun n ↦ -(A c).adjoint (lam (κ n + 1) +
          ρ • ∑ j : Fin C, if c < j then A j (x (κ n) j - x (κ n + 1) j) else 0))
        atTop (𝓝 (-(A c).adjoint lamStar)) :=
      (((A c).adjoint.continuous.neg).tendsto lamStar).comp harg
    have hx_sub : Tendsto (fun n ↦ x (κ n + 1) c) atTop (𝓝 (xStar c)) :=
      ((hx_block_conv c).comp (tendsto_add_atTop_nat 1)).comp hκ_mono.tendsto_atTop
    exact mem_subdifferential_of_tendsto (hprop c) (hlsc c) hx_sub hv
      fun n ↦ admm_block_subgradient hprop hconv hρ hseq (κ n) c
  let VStar : ℕ → ℝ := fun k ↦ hanYuanLyapunov A ρ xStar lamStar (x k) (lam k)
  have hVStar_lim : Tendsto VStar atTop (𝓝 (⨅ k, VStar k)) := tendsto_atTop_ciInf
    (antitone_hanYuanLyapunov hC hprop hμ_nn hstrong hρ hbound_le hkktStar hseq)
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hanYuanLyapunov_nonneg A hρ _ _ _ _⟩
  have hVStar_sub : Tendsto (fun n ↦ VStar (κ n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (1 / (2 * ρ)) * ‖lam (κ n + 1) - lamStar‖ ^ 2) atTop (𝓝 0) := by
      simpa only [Function.comp_def, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] using
        ((hlam_sub.sub (tendsto_const_nhds (x := lamStar))).norm.pow 2).const_mul (1 / (2 * ρ))
    have h2 : Tendsto (fun n ↦ (ρ / 2) *
        ∑ c : Fin C, (c.val : ℝ) * ‖A c (x (κ n + 1) c - xStar c)‖ ^ 2) atTop (𝓝 0) := by
      have hterm : ∀ c : Fin C,
          Tendsto (fun n ↦ (c.val : ℝ) * ‖A c (x (κ n + 1) c - xStar c)‖ ^ 2) atTop (𝓝 0) :=
        fun c ↦ by
          have hx_sub : Tendsto (fun n ↦ x (κ n + 1) c - xStar c) atTop (𝓝 0) := by
            simpa only [Function.comp_def, sub_self] using
              (((hx_block_conv c).comp (tendsto_add_atTop_nat 1)).comp hκ_mono.tendsto_atTop).sub
                (tendsto_const_nhds (x := xStar c))
          have hA : Tendsto (fun n ↦ A c (x (κ n + 1) c - xStar c)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, map_zero] using ((A c).continuous.tendsto 0).comp hx_sub
          simpa only [norm_zero, zero_pow two_ne_zero, mul_zero] using
            (hA.norm.pow 2).const_mul (c.val : ℝ)
      simpa only [mul_zero] using
        (tendsto_finset_sum_zero Finset.univ fun c _ ↦ hterm c).const_mul (ρ / 2)
    simpa only [VStar, hanYuanLyapunov_def, add_zero] using h1.add h2
  have hVStar_zero : Tendsto VStar atTop (𝓝 0) := by
    have hinf : (⨅ k, VStar k) = 0 := tendsto_nhds_unique
      (hVStar_lim.comp ((tendsto_add_atTop_nat 1).comp hκ_mono.tendsto_atTop)) hVStar_sub
    rwa [hinf] at hVStar_lim
  have hlam_conv : Tendsto lam atTop (𝓝 lamStar) := by
    rw [← tendsto_sub_nhds_zero_iff]
    exact tendsto_of_norm_sq_le (c := 1 / (2 * ρ)) (by positivity) hVStar_zero fun k ↦ by
      dsimp only [VStar]; rw [hanYuanLyapunov_def]
      have hsum_nn : 0 ≤ (ρ / 2) * ∑ c : Fin C, (c.val : ℝ) * ‖A c (x k c - xStar c)‖ ^ 2 :=
        mul_nonneg (half_pos hρ).le (Finset.sum_nonneg fun c _ ↦ by positivity)
      linarith
  exact ⟨lamStar, hkktStar, hkktStar.isMultiBlockMin, hkktStar.isMultiBlockDualMin,
    hx_conv, hlam_conv⟩

/-- **Han–Yuan (2012) Strongly Convex Multi-Block ADMM Convergence**:
under the classical Han–Yuan penalty bound `3 * ((C : ℝ) - 1) * ρ * ‖A c‖ ^ 2 < 2 * μ c`
(for `2 ≤ C`, `0 < μ c`, `0 < ρ`), any multi-block ADMM sequence converges to `(xStar, lamStar)`.
-/
theorem tendsto_of_isMultiBlockAdmmSeq_hanYuan
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    {μ : Fin C → ℝ} (hC : 2 ≤ C) (hprop : ∀ c, TauCeti.IsProper (f c))
    (hlsc : ∀ c, LowerSemicontinuous (f c)) (hμ : ∀ c, 0 < μ c)
    (hstrong : ∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) (hρ : 0 < ρ)
    (hbound : ∀ c : Fin C, 3 * ((C : ℝ) - 1) * ρ * ‖A c‖ ^ 2 < 2 * μ c)
    {xStar : ∀ c : Fin C, E c} (hkkt : ∃ lam₀, IsMultiBlockKKT f A b xStar lam₀)
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam) :
    ∃ lamStar : F, IsMultiBlockKKT f A b xStar lamStar ∧
      IsMultiBlockMin f A b xStar ∧ IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar) := by
  refine tendsto_of_isMultiBlockAdmmSeq_strongConvex hC hprop hlsc hμ hstrong hρ
    (fun c ↦ ?_) hkkt hseq
  have hC2 : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hcoef : (C : ℝ) - 2 ≤ 3 * ((C : ℝ) - 1) := by linarith
  have hle : ((C : ℝ) - 2) * ρ * ‖A c‖ ^ 2 ≤ 3 * ((C : ℝ) - 1) * ρ * ‖A c‖ ^ 2 := by
    have hnn : 0 ≤ ρ * ‖A c‖ ^ 2 := by positivity
    nlinarith
  exact lt_of_le_of_lt hle (hbound c)

/-- **Han–Yuan (2012) Multi-Block ADMM Convergence (division form)**:
equivalent form stating `ρ < 2 * μ c / (3 * ((C : ℝ) - 1) * ‖A c‖ ^ 2)` for every block with
`A c ≠ 0`. -/
theorem tendsto_of_isMultiBlockAdmmSeq_hanYuan_div
    {f : ∀ c : Fin C, E c → EReal} {A : ∀ c : Fin C, E c →L[ℝ] F} {b : F} {ρ : ℝ}
    {μ : Fin C → ℝ} (hC : 2 ≤ C) (hprop : ∀ c, TauCeti.IsProper (f c))
    (hlsc : ∀ c, LowerSemicontinuous (f c)) (hμ : ∀ c, 0 < μ c)
    (hstrong : ∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) (hρ : 0 < ρ)
    (hbound : ∀ c : Fin C, A c ≠ 0 → ρ < 2 * μ c / (3 * ((C : ℝ) - 1) * ‖A c‖ ^ 2))
    {xStar : ∀ c : Fin C, E c} (hkkt : ∃ lam₀, IsMultiBlockKKT f A b xStar lam₀)
    {x : ℕ → ∀ c : Fin C, E c} {lam : ℕ → F} (hseq : IsMultiBlockAdmmSeq f A b ρ x lam) :
    ∃ lamStar : F, IsMultiBlockKKT f A b xStar lamStar ∧
      IsMultiBlockMin f A b xStar ∧ IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar) := by
  refine tendsto_of_isMultiBlockAdmmSeq_hanYuan hC hprop hlsc hμ hstrong hρ
    (fun c ↦ ?_) hkkt hseq
  by_cases hA : A c = 0
  · simp only [hA, norm_zero, zero_pow two_ne_zero, mul_zero]; linarith [hμ c]
  · have hC1 : (0 : ℝ) < (C : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
      linarith
    have hden : 0 < 3 * ((C : ℝ) - 1) * ‖A c‖ ^ 2 :=
      mul_pos (mul_pos (by norm_num) hC1) (sq_pos_of_pos (norm_pos_iff.mpr hA))
    have hlt := (lt_div_iff₀ hden).mp (hbound c hA)
    linarith

end HanYuanConvergence

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma isProper_abs_ereal :
    TauCeti.IsProper (fun u : ℝ ↦ ((|u| : ℝ) : EReal)) :=
  TauCeti.isProper_coe (fun u : ℝ ↦ |u|)

private lemma convex_epigraph_abs_ereal :
    Convex ℝ {p : ℝ × ℝ | ((|p.1| : ℝ) : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
  calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
    _ = a * |p.1| + b * |q.1| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * p.2 + b * q.2 := by nlinarith

private lemma lowerSemicontinuous_abs_ereal :
    LowerSemicontinuous (fun u : ℝ ↦ ((|u| : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous

private lemma isStrongConvexEReal_half_sq :
    TauCeti.IsStrongConvexEReal (1 : ℝ) (fun u : ℝ ↦ ((u ^ 2 / 2 : ℝ) : EReal)) := by
  refine TauCeti.isStrongConvexEReal_coe (strongConvexOn_iff_convex.mpr ?_)
  have heq : (fun u : ℝ ↦ u ^ 2 / 2 - 1 / 2 * ‖u‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext u; rw [Real.norm_eq_abs, sq_abs]; ring
  rw [heq]; exact convexOn_const 0 convex_univ

private lemma isProper_half_sq :
    TauCeti.IsProper (fun u : ℝ ↦ ((u ^ 2 / 2 : ℝ) : EReal)) :=
  TauCeti.isProper_coe (fun u : ℝ ↦ u ^ 2 / 2)

private lemma lowerSemicontinuous_half_sq :
    LowerSemicontinuous (fun u : ℝ ↦ ((u ^ 2 / 2 : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp
    (by fun_prop : Continuous fun u : ℝ ↦ u ^ 2 / 2)).lowerSemicontinuous

private lemma real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫_ℝ = x * y := by
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma mem_subdifferential_half_sq (u : ℝ) :
    u ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : EReal)) u := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply, real_inner_eq_mul]
  nlinarith [sq_nonneg (z - u)]

private lemma mem_subdifferential_abs_zero (v : ℝ) (hv : |v| ≤ 1) :
    v ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z : ℝ ↦ ((|z| : ℝ) : EReal)) 0 := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply, sub_zero, real_inner_eq_mul, abs_zero, zero_add]
  calc z * v ≤ |z * v| := le_abs_self _
    _ = |z| * |v| := abs_mul z v
    _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left hv (abs_nonneg z)
    _ = |z| := mul_one _

/-- **Non-vacuity witness for 2-block ADMM convergence (non-strongly-convex)**:
on `Fin 2` with `E _ = ℝ`, `F = ℝ`, non-strongly-convex block objectives `f c u = |u|`, identity
maps `A c = id`, `b = 0`, and `ρ = 1`, a 2-block ADMM sequence exists from `(x₀, lam₀) = (1, 0)`
and converges to a KKT primal-dual optimum `(xStar, lamStar)`. -/
theorem exists_twoBlockAdmm_convergence_fin2 :
    ∃ (f : ∀ _ : Fin 2, ℝ → EReal) (A : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ) (b : ℝ) (ρ : ℝ)
      (x : ℕ → ∀ _ : Fin 2, ℝ) (lam : ℕ → ℝ) (xStar : ∀ _ : Fin 2, ℝ) (lamStar : ℝ),
      0 < ρ ∧ (∀ c, ¬ TauCeti.IsStrongConvexEReal 1 (f c)) ∧
      IsMultiBlockAdmmSeq f A b ρ x lam ∧
      IsMultiBlockKKT f A b xStar lamStar ∧ IsMultiBlockMin f A b xStar ∧
      IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto lam atTop (𝓝 lamStar) := by
  let f : ∀ _ : Fin 2, ℝ → EReal := fun _ u ↦ ((|u| : ℝ) : EReal)
  let A : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hprop : ∀ c : Fin 2, TauCeti.IsProper (f c) := fun _ ↦ isProper_abs_ereal
  have hconv : ∀ c : Fin 2, Convex ℝ {p : ℝ × ℝ | f c p.1 ≤ p.2} :=
    fun _ ↦ convex_epigraph_abs_ereal
  have hlsc : ∀ c : Fin 2, LowerSemicontinuous (f c) := fun _ ↦ lowerSemicontinuous_abs_ereal
  have hinj : ∀ c : Fin 2, Function.Injective (A c) := fun _ ↦ Function.injective_id
  have hnot_sc : ∀ c : Fin 2, ¬ TauCeti.IsStrongConvexEReal 1 (f c) := fun _ hsc ↦ by
    have h01 := hsc.2.2 (x := (0 : ℝ)) (y := (2 : ℝ)) (by simp [f]) (by simp [f])
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [f, EReal.toReal_coe, smul_eq_mul, Real.norm_eq_abs] at h01
    norm_num at h01
  have hkkt0 : IsMultiBlockKKT f A 0 (fun _ ↦ (0 : ℝ)) 0 := by
    refine ⟨by rw [isMultiBlockFeasible_iff]; simp [A], fun c ↦ ?_⟩
    have hadj : -(A c).adjoint (0 : ℝ) = 0 := by simp [A]
    rw [hadj]
    exact mem_subdifferential_abs_zero 0 (by norm_num)
  have huniq : ∀ (c : Fin 2) (r lam : ℝ), ∃! u : ℝ, IsMultiBlockSubMin f A 1 r lam c u :=
    fun c r lam ↦ existsUnique_isMultiBlockSubMin_of_injective (hprop c) (hconv c) (hlsc c)
      one_pos (hinj c) r lam
  obtain ⟨x, lam, _, _, hseq⟩ := exists_isMultiBlockAdmmSeq (b := 0) huniq (fun _ ↦ (1 : ℝ)) 0
  obtain ⟨xStar, lamStar, hkktS, hminS, hdualS, hxS, hlamS⟩ :=
    tendsto_of_isMultiBlockAdmmSeq_two hprop hconv hlsc hinj one_pos ⟨_, _, hkkt0⟩ hseq
  exact ⟨f, A, 0, 1, x, lam, xStar, lamStar, one_pos, hnot_sc, hseq, hkktS, hminS, hdualS,
    hxS, hlamS⟩

/-- **Non-vacuity witness for 3-block strongly convex Han–Yuan ADMM convergence**:
on `Fin 3` with `E _ = ℝ`, `F = ℝ`, `1`-strongly convex block objectives `f c u = u ^ 2 / 2`,
identity maps `A c = id`, `b = 3`, and penalty `ρ = 1 / 4` (satisfying Han–Yuan's bound
`3 * (3 - 1) * (1 / 4) * 1 ^ 2 = 3 / 2 < 2`), the ADMM sequence converges to the unique primal
minimizer `xStar = (1, 1, 1)` and dual multiplier `lamStar = -1`. -/
theorem exists_multiBlockAdmm_strongConvex_fin3 :
    ∃ (f : ∀ _ : Fin 3, ℝ → EReal) (A : ∀ _ : Fin 3, ℝ →L[ℝ] ℝ) (b : ℝ) (ρ : ℝ)
      (μ : Fin 3 → ℝ) (x : ℕ → ∀ _ : Fin 3, ℝ) (lam : ℕ → ℝ) (lamStar : ℝ),
      0 < ρ ∧ (∀ c, 0 < μ c) ∧ (∀ c, TauCeti.IsStrongConvexEReal (μ c) (f c)) ∧
      (∀ c, 3 * ((3 : ℝ) - 1) * ρ * ‖A c‖ ^ 2 < 2 * μ c) ∧
      IsMultiBlockAdmmSeq f A b ρ x lam ∧
      IsMultiBlockKKT f A b (fun _ ↦ (1 : ℝ)) lamStar ∧
      IsMultiBlockMin f A b (fun _ ↦ (1 : ℝ)) ∧
      IsMultiBlockDualMin f A b lamStar ∧
      Tendsto x atTop (𝓝 (fun _ ↦ (1 : ℝ))) ∧ Tendsto lam atTop (𝓝 lamStar) := by
  let f : ∀ _ : Fin 3, ℝ → EReal := fun _ u ↦ ((u ^ 2 / 2 : ℝ) : EReal)
  let A : ∀ _ : Fin 3, ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  let μ : Fin 3 → ℝ := fun _ ↦ 1
  let ρ : ℝ := 1 / 4
  have hρ : 0 < ρ := by norm_num [ρ]
  have hprop : ∀ c : Fin 3, TauCeti.IsProper (f c) := fun _ ↦ isProper_half_sq
  have hlsc : ∀ c : Fin 3, LowerSemicontinuous (f c) := fun _ ↦ lowerSemicontinuous_half_sq
  have hμ : ∀ c : Fin 3, 0 < μ c := fun _ ↦ one_pos
  have hstrong : ∀ c : Fin 3, TauCeti.IsStrongConvexEReal (μ c) (f c) :=
    fun _ ↦ isStrongConvexEReal_half_sq
  have hnormA : ∀ c : Fin 3, ‖A c‖ = 1 := fun _ ↦ ContinuousLinearMap.norm_id
  have hbound : ∀ c : Fin 3, 3 * ((3 : ℝ) - 1) * ρ * ‖A c‖ ^ 2 < 2 * μ c := fun c ↦ by
    rw [hnormA c]; norm_num [ρ, μ]
  have hkkt0 : IsMultiBlockKKT f A 3 (fun _ ↦ (1 : ℝ)) (-1) := by
    refine ⟨?_, fun c ↦ ?_⟩
    · rw [isMultiBlockFeasible_def, Fin.sum_univ_three]; norm_num [A]
    · have hadj : -(A c).adjoint (-1 : ℝ) = 1 := by
        have h1 : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ :=
          ContinuousLinearMap.adjoint_id
        dsimp only [A]; rw [h1]; norm_num
      rw [hadj]
      exact mem_subdifferential_half_sq 1
  have huniq : ∀ (c : Fin 3) (r lam : ℝ), ∃! u : ℝ, IsMultiBlockSubMin f A ρ r lam c u :=
    fun c r lam ↦ existsUnique_isMultiBlockSubMin_of_strongConvex (hprop c) (hlsc c)
      (hμ c) (hstrong c) hρ r lam
  obtain ⟨x, lam, _, _, hseq⟩ := exists_isMultiBlockAdmmSeq (b := 3) huniq (fun _ ↦ (0 : ℝ)) 0
  obtain ⟨lamStar, hkktS, hminS, hdualS, hxS, hlamS⟩ :=
    tendsto_of_isMultiBlockAdmmSeq_hanYuan (by decide : 2 ≤ 3) hprop hlsc hμ hstrong hρ
      (by simpa using hbound) ⟨-1, hkkt0⟩ hseq
  exact ⟨f, A, 3, ρ, μ, x, lam, lamStar, hρ, hμ, hstrong, hbound, hseq, hkktS, hminS, hdualS,
    hxS, hlamS⟩

private lemma sqrt_neg_convex_epigraph :
    Convex ℝ {p : ℝ × ℝ | (if 0 ≤ p.1 then ((-√p.1 : ℝ) : EReal) else (⊤ : EReal)) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp0 : 0 ≤ p.1 := by by_contra h; simp [h] at hp
  have hq0 : 0 ≤ q.1 := by by_contra h; simp [h] at hq
  simp only [hp0, ↓reduceIte, EReal.coe_le_coe_iff] at hp
  simp only [hq0, ↓reduceIte, EReal.coe_le_coe_iff] at hq
  have hab0 : 0 ≤ a * p.1 + b * q.1 := by positivity
  simp only [hab0, ↓reduceIte, EReal.coe_le_coe_iff]
  have hsq : (a * √p.1 + b * √q.1) ^ 2 ≤ a * p.1 + b * q.1 := by
    have hdiff : a * p.1 + b * q.1 - (a * √p.1 + b * √q.1) ^ 2 =
        a * b * (√p.1 - √q.1) ^ 2 := by
      rw [show a * p.1 = a * (√p.1) ^ 2 by rw [Real.sq_sqrt hp0],
        show b * q.1 = b * (√q.1) ^ 2 by rw [Real.sq_sqrt hq0],
        show b = 1 - a by linarith]; ring
    have hnn : 0 ≤ a * b * (√p.1 - √q.1) ^ 2 := by positivity
    linarith
  have hle_sqrt : a * √p.1 + b * √q.1 ≤ √(a * p.1 + b * q.1) :=
    (Real.le_sqrt (by positivity) hab0).mpr hsq
  nlinarith

private lemma sqrt_neg_lsc :
    LowerSemicontinuous (fun u : ℝ ↦ if 0 ≤ u then ((-√u : ℝ) : EReal) else (⊤ : EReal)) := by
  intro u r hr
  by_cases hu : 0 ≤ u
  · simp only [hu, ↓reduceIte] at hr
    have hcont : Continuous fun z : ℝ ↦ ((-√z : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (continuous_neg.comp Real.continuous_sqrt)
    filter_upwards [hcont.continuousAt.eventually (Ioi_mem_nhds hr)] with z hz
    by_cases hz0 : 0 ≤ z
    · simpa only [hz0, ↓reduceIte] using hz
    · simp only [hz0, ↓reduceIte]; exact lt_of_lt_of_le hr le_top
  · push Not at hu
    filter_upwards [Iio_mem_nhds hu] with z hz
    have hnz : ¬ (0 ≤ z) := not_le.mpr hz
    simp only [hnz, ↓reduceIte]
    simp only [not_le.mpr hu, ↓reduceIte] at hr
    exact hr

/-- **Sharpness witness (necessity of the KKT / dual existence hypothesis)**:
for `C = 2` with `E _ = ℝ`, `F = ℝ`, proper lower semicontinuous convex block objectives
`f 0 u = -√u` (for `u ≥ 0`, else `⊤`) and `f 1 u = 0`, maps `A 0 = id`, `A 1 = 0`, and `b = 0`,
`x = (0, 0)` is a global primal minimizer, yet no KKT multiplier `lam` exists and no dual minimizer
exists (the dual objective equals `1 / (4 * lam)` for `lam > 0` and `⊤` for `lam ≤ 0`, so the
dual infimum `0` is strictly unattained). -/
theorem exists_isMultiBlockMin_not_kkt_not_dualMin_fin2 :
    ∃ (f : ∀ _ : Fin 2, ℝ → EReal) (A : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ) (b : ℝ) (xStar : ∀ _ : Fin 2, ℝ),
      (∀ c, TauCeti.IsProper (f c)) ∧
      (∀ c, Convex ℝ {p : ℝ × ℝ | f c p.1 ≤ p.2}) ∧
      (∀ c, LowerSemicontinuous (f c)) ∧
      IsMultiBlockMin f A b xStar ∧
      (∀ lam : ℝ, ¬ IsMultiBlockKKT f A b xStar lam) ∧
      (∀ lam : ℝ, ¬ IsMultiBlockDualMin f A b lam) := by
  let g0 : ℝ → EReal := fun u ↦ if 0 ≤ u then ((-√u : ℝ) : EReal) else (⊤ : EReal)
  let f : ∀ _ : Fin 2, ℝ → EReal := fun c u ↦ if c = 0 then g0 u else ((0 : ℝ) : EReal)
  let A : ∀ _ : Fin 2, ℝ →L[ℝ] ℝ := fun c ↦ if c = 0 then ContinuousLinearMap.id ℝ ℝ else 0
  let xStar : ∀ _ : Fin 2, ℝ := fun _ ↦ 0
  have hprop : ∀ c : Fin 2, TauCeti.IsProper (f c) := fun c ↦ by
    by_cases hc : c = 0
    · subst hc
      refine TauCeti.isProper_iff.mpr ⟨fun u ↦ ?_, ⟨0, by simp [f, g0]⟩⟩
      dsimp only [f, g0]; split_ifs <;> simp
    · have hf_eq : f c = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := by ext u; simp [f, hc]
      rw [hf_eq]
      exact TauCeti.isProper_coe (fun _ : ℝ ↦ (0 : ℝ))
  have hconv : ∀ c : Fin 2, Convex ℝ {p : ℝ × ℝ | f c p.1 ≤ p.2} := fun c ↦ by
    by_cases hc : c = 0
    · subst hc; simpa [f, g0] using sqrt_neg_convex_epigraph
    · have hf_eq : f c = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := by ext u; simp [f, hc]
      rw [hf_eq]
      intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        EReal.coe_le_coe_iff] at hp hq ⊢
      nlinarith
  have hlsc : ∀ c : Fin 2, LowerSemicontinuous (f c) := fun c ↦ by
    by_cases hc : c = 0
    · subst hc; simpa [f, g0] using sqrt_neg_lsc
    · have hf_eq : f c = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := by ext u; simp [f, hc]
      rw [hf_eq]
      exact lowerSemicontinuous_const
  have hmin : IsMultiBlockMin f A 0 xStar := by
    refine ⟨by rw [isMultiBlockFeasible_def, Fin.sum_univ_two]; simp [A, xStar], fun y hy ↦ ?_⟩
    rw [isMultiBlockFeasible_def, Fin.sum_univ_two] at hy
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, ContinuousLinearMap.id_apply,
      zero_apply, add_zero, A] at hy
    rw [multiBlockObj_def, multiBlockObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [f, g0, xStar, hy]
  have hnot_kkt : ∀ lam : ℝ, ¬ IsMultiBlockKKT f A 0 xStar lam := fun lam hkkt ↦ by
    have h0 := hkkt.2 0
    have hadj : -(A 0).adjoint lam = -lam := by
      have h1 : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ :=
        ContinuousLinearMap.adjoint_id
      simp [A, h1]
    rw [hadj] at h0
    let ε : ℝ := (1 / (|lam| + 1)) ^ 2
    have hε_pos : 0 < ε := by positivity
    have hsub := TauCeti.add_le_of_mem_subdifferential (innerₗ ℝ) h0 ε
    rw [innerₗ_apply_apply, real_inner_eq_mul] at hsub
    simp only [f, g0, xStar, ↓reduceIte, le_refl, Real.sqrt_zero, neg_zero, EReal.coe_zero,
      zero_add, sub_zero, hε_pos.le, EReal.coe_le_coe_iff] at hsub
    have hsqrt : √ε = 1 / (|lam| + 1) := Real.sqrt_sq (by positivity)
    rw [hsqrt] at hsub
    have hden : 0 < |lam| + 1 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsub hden.le
    have h1 : ε * (-lam) * (|lam| + 1) = -lam / (|lam| + 1) := by
      dsimp only [ε]; field_simp [hden.ne']
    have h2 : -(1 / (|lam| + 1)) * (|lam| + 1) = -1 := by field_simp [hden.ne']
    rw [h1, h2] at hmul
    have h3 : -1 < -lam / (|lam| + 1) := by
      rw [lt_div_iff₀ hden]; linarith [le_abs_self lam]
    linarith
  have hdual_eval : ∀ lam : ℝ, multiBlockDualObj f A 0 lam =
      TauCeti.fenchelConjugate (innerₗ ℝ) g0 (-lam) := fun lam ↦ by
    rw [multiBlockDualObj_def, Fin.sum_univ_two]
    have h0 : -(A 0).adjoint lam = -lam := by
      have h1 : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ :=
        ContinuousLinearMap.adjoint_id
      simp [A, h1]
    have h1 : -(A 1).adjoint lam = 0 := by simp [A]
    have hconj1 : TauCeti.fenchelConjugate (innerₗ ℝ) (f 1) 0 = 0 := by
      refine le_antisymm ?_ ?_
      · rw [TauCeti.fenchelConjugate_le_iff]
        intro u
        simp [f, innerₗ_apply_apply]
      · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (f 1) 0 0
        simpa [f, innerₗ_apply_apply] using hle
    have hf0 : f 0 = g0 := by ext u; simp [f]
    rw [h0, h1, hconj1, hf0]; simp
  have hconj_pos : ∀ t : ℝ, 0 < t →
      TauCeti.fenchelConjugate (innerₗ ℝ) g0 (-t) = ((1 / (4 * t) : ℝ) : EReal) := fun t ht ↦ by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.fenchelConjugate_le_iff]
      intro u
      by_cases hu : 0 ≤ u
      · rw [innerₗ_apply_apply, real_inner_eq_mul]
        dsimp only [g0]; rw [ite_eq_left hu, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        set s : ℝ := √u
        have hsq : 0 ≤ (2 * t * s - 1) ^ 2 := sq_nonneg _
        have hsu : s ^ 2 = u := Real.sq_sqrt hu
        have hmul : 4 * t * (u * (-t) - -s) ≤ 1 := by
          have : 4 * t * (u * (-t) - -s) = 1 - (2 * t * s - 1) ^ 2 := by rw [← hsu]; ring
          linarith
        exact (le_div_iff₀ (by positivity)).mpr (by linarith)
      · dsimp only [g0]; rw [ite_eq_right hu]; simp
    · let u₀ : ℝ := 1 / (4 * t ^ 2)
      have hu₀ : 0 ≤ u₀ := by positivity
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g0 u₀ (-t)
      rw [innerₗ_apply_apply, real_inner_eq_mul] at hle
      dsimp only [g0] at hle; rw [ite_eq_left hu₀, ← EReal.coe_sub] at hle
      have hsqrt : √u₀ = 1 / (2 * t) := by
        rw [show u₀ = (1 / (2 * t)) ^ 2 by dsimp only [u₀]; ring]
        exact Real.sqrt_sq (by positivity)
      have hval : u₀ * (-t) - -√u₀ = 1 / (4 * t) := by
        rw [hsqrt]; dsimp only [u₀]; field_simp [ht.ne']; ring
      rwa [hval] at hle
  have hnot_dual : ∀ lam : ℝ, ¬ IsMultiBlockDualMin f A 0 lam := fun lam hdual ↦ by
    by_cases hlam : 0 < lam
    · have hle := hdual (2 * lam)
      rw [hdual_eval lam, hdual_eval (2 * lam), hconj_pos lam hlam,
        hconj_pos (2 * lam) (by positivity), EReal.coe_le_coe_iff] at hle
      have hlt : 1 / (4 * (2 * lam)) < 1 / (4 * lam) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
    · push Not at hlam
      have htop : TauCeti.fenchelConjugate (innerₗ ℝ) g0 (-lam) = ⊤ := by
        by_contra hnt
        have hnb : TauCeti.fenchelConjugate (innerₗ ℝ) g0 (-lam) ≠ ⊥ :=
          TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) (show g0 0 ≠ ⊤ by simp [g0]) (-lam)
        let M : ℝ := (TauCeti.fenchelConjugate (innerₗ ℝ) g0 (-lam)).toReal
        let u₀ : ℝ := (max M 0 + 1) ^ 2
        have hu₀ : 0 ≤ u₀ := sq_nonneg _
        have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g0 u₀ (-lam)
        rw [innerₗ_apply_apply, real_inner_eq_mul] at hle
        dsimp only [g0] at hle
        rw [ite_eq_left hu₀, ← EReal.coe_sub,
          ← EReal.coe_toReal hnt hnb, EReal.coe_le_coe_iff] at hle
        have hsqrt : √u₀ = max M 0 + 1 := Real.sqrt_sq (by positivity)
        have hnonneg : 0 ≤ u₀ * (-lam) := mul_nonneg hu₀ (neg_nonneg.mpr hlam)
        rw [hsqrt] at hle
        linarith [le_max_left M 0]
      have hle := hdual 1
      rw [hdual_eval lam, hdual_eval 1, htop, hconj_pos 1 one_pos, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
  exact ⟨f, A, 0, xStar, hprop, hconv, hlsc, hmin, hnot_kkt, hnot_dual⟩

end Witnesses

end Optimization

end

end

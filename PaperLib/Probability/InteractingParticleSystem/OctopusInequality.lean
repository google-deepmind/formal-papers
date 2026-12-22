/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.HandjaniJungreis

import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Caputo–Liggett–Richthammer Octopus Inequality and Aldous's Spectral-Gap Conjecture

Proof of the Caputo–Liggett–Richthammer (2010) octopus inequality for arbitrary orthogonal and
unitary permutation representations via an inductive sum-of-squares decomposition, the resulting
complete resolution of Aldous's spectral-gap conjecture $\gamma^{\mathrm{IP}}(q) =
\gamma^{\mathrm{RW}}(q)$ for all nonnegative symmetric pair rates and all finite simple graphs,
and the representation-level spectral-gap lower bound.

## Main declarations

* `ProbabilityTheory.octopusInequality_fin`, `ProbabilityTheory.octopusInequality_fin_div`,
  `ProbabilityTheory.octopusInequality_sym2`, `ProbabilityTheory.octopusInequality_sum_erase`,
  `ProbabilityTheory.octopusInequality_complex`,
  `ProbabilityTheory.octopusInequality_fin_three_eq_witness`.
* `ProbabilityTheory.kronReduceRate`, `ProbabilityTheory.rwSpectralGap_le_kronReduceRate`,
  `ProbabilityTheory.satisfiesAldousCondition_of_nonneg`,
  `ProbabilityTheory.ipSpectralGap_eq_rwSpectralGap`,
  `ProbabilityTheory.rwSpectralGap_mul_norm_sq_le_sum_sym2_rep`,
  `SimpleGraph.isAldousGraph_all`, `SimpleGraph.ipSpectralGap_eq_rwSpectralGap`.
-/

noncomputable section

open scoped InnerProductSpace

namespace ProbabilityTheory

/-! ### Orthogonal permutation representations and the octopus inequality -/

section OctopusHelpers

private lemma viaEmbeddingHom_swap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ι : α ↪ β) (u v : α) :
    Equiv.Perm.viaEmbeddingHom ι (Equiv.swap u v) = Equiv.swap (ι u) (ι v) := by
  ext y; rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hy : y ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hy; rw [Equiv.Perm.viaEmbedding_apply]
    by_cases hxu : x = u
    · subst hxu; simp
    · by_cases hxv : x = v
      · subst hxv; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv,
          Equiv.swap_apply_of_ne_of_ne (fun h ↦ hxu (ι.injective h)) (fun h ↦ hxv (ι.injective h))]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem (e := Equiv.swap u v) (ι := ι) y hy,
      Equiv.swap_apply_of_ne_of_ne (fun h ↦ hy ⟨u, h.symm⟩) (fun h ↦ hy ⟨v, h.symm⟩)]

private lemma injective_vec4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma swap_conj_swap_left {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap a c * Equiv.swap a b = Equiv.swap c b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_comm_of_disjoint {α : Type*} [DecidableEq α] {a b c d : α}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_braid {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap a c * Equiv.swap a b =
      Equiv.swap a c * Equiv.swap a b * Equiv.swap a c := by
  rw [swap_conj_swap_left hab hac hbc, swap_conj_swap_left hac hab hbc.symm, Equiv.swap_comm]

private lemma inner_rep_inv {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E)) (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (σ : Equiv.Perm V) (x y : E) : ⟪ρ σ x, y⟫_ℝ = ⟪x, ρ σ⁻¹ y⟫_ℝ := by
  rw [← hρ σ⁻¹ (ρ σ x) y, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self]

private lemma inner_rep_swap_symm {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x y : E) :
    ⟪ρ (Equiv.swap u v) x, y⟫_ℝ = ⟪x, ρ (Equiv.swap u v) y⟫_ℝ := by
  rw [inner_rep_inv ρ hρ, Equiv.swap_inv]

private lemma inner_one_sub_swap_eq_half_norm_sq {V E : Type*} [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x : E) :
    ⟪x, (1 - ρ (Equiv.swap u v)) x⟫_ℝ = (1 / 2 : ℝ) * ‖x - ρ (Equiv.swap u v) x‖ ^ 2 := by
  have hnorm : ‖ρ (Equiv.swap u v) x‖ = ‖x‖ := by
    have h := hρ (Equiv.swap u v) x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg x, norm_nonneg (ρ (Equiv.swap u v) x)]
  rw [norm_sub_sq_real, hnorm, LinearMap.sub_apply, one_apply_eq_self, inner_sub_right,
    real_inner_self_eq_norm_sq]; ring

private lemma inner_one_sub_swap_nonneg {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x : E) :
    0 ≤ ⟪x, (1 - ρ (Equiv.swap u v)) x⟫_ℝ := by
  rw [inner_one_sub_swap_eq_half_norm_sq ρ hρ u v x]; positivity

private lemma inner_one_sub_swap_symm {V E : Type*} [DecidableEq V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (u v : V) (x y : E) :
    ⟪(1 - ρ (Equiv.swap u v)) x, y⟫_ℝ = ⟪x, (1 - ρ (Equiv.swap u v)) y⟫_ℝ := by
  simp only [LinearMap.sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
    inner_rep_swap_symm ρ hρ u v]

private lemma sum_fin_double_split {m : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin m → Fin m → M) :
    ∑ i : Fin m, ∑ j : Fin m, F i j = (∑ i : Fin m, F i i) +
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (F i j + F j i) := by
  have hpart : ∀ i : Fin m, ∑ j : Fin m, F i j =
      F i i + (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), F i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), F i j) := fun i ↦ by
    have h1 : (Finset.univ : Finset (Fin m)) = insert i
        ((Finset.univ.filter (fun j : Fin m ↦ i < j)) ∪
          (Finset.univ.filter (fun j : Fin m ↦ j < i))) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; rcases lt_trichotomy j i with h | rfl | h <;> tauto
    conv_lhs => rw [h1]
    rw [Finset.sum_insert (by simp), Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), ← add_assoc]
  simp_rw [hpart, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < i), F i j =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), F j i := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  rw [hswap, add_assoc]

private lemma sum_prod_eq_two_mul_sum_sym2 {α : Type*} [Fintype α]
    (s : Finset α) (p : Sym2 α → Prop) [DecidablePred p]
    (hp : ∀ x y, x ≠ y → (p s(x, y) ↔ x ∈ s ∧ y ∈ s))
    (hdiag_p : ∀ x, ¬ p s(x, x)) (F : Sym2 α → ℝ) (hdiag : ∀ x, F s(x, x) = 0) :
    ∑ x ∈ s, ∑ y ∈ s, F s(x, y) = 2 * ∑ e ∈ Finset.univ.filter p, F e := by
  classical
  have h1 : ∑ x ∈ s, ∑ y ∈ s, F s(x, y) =
      ∑ q ∈ (s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2), F s(q.1, q.2) := by
    rw [← Finset.sum_product']; symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
    have heq : q.1 = q.2 := by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨hq, hne⟩)
    rw [heq, hdiag]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun q : α × α ↦ s(q.1, q.2))
    (t := Finset.univ.filter p) (fun q hq ↦ by
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hp q.1 q.2 hne).mpr (Finset.mem_product.mp hmem)⟩),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hpe : p e := (Finset.mem_filter.mp he).2
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h ↦ hdiag_p a (h ▸ hpe)
    obtain ⟨ha, hb⟩ := (hp a b hab).mp hpe
    have hfib : ((s ×ˢ s).filter (fun q ↦ q.1 ≠ q.2)).filter (fun q ↦ s(q.1, q.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨⟨ha, hb⟩, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha⟩, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hab (congrArg Prod.fst h))]; simp only [Sym2.eq_swap]; ring

/-! #### The four-point group-algebra positivity lemma in `S_4` -/

private def pairClass4 (x : Fin 4) : Bool := decide (x = 0 ∨ x = 3)

private def isH4 (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∃ b : Bool, ∀ x : Fin 4, pairClass4 (σ x) = xor b (pairClass4 x))

private def H4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {σ | isH4 σ = true}
  one_mem' := by
    change isH4 1 = true; rw [isH4, decide_eq_true_eq]; exact ⟨false, fun x ↦ by simp⟩
  mul_mem' {σ τ} hσ hτ := by
    change isH4 (σ * τ) = true; change isH4 σ = true at hσ; change isH4 τ = true at hτ
    rw [isH4, decide_eq_true_eq] at hσ hτ ⊢; obtain ⟨b₁, hb₁⟩ := hσ; obtain ⟨b₂, hb₂⟩ := hτ
    exact ⟨xor b₁ b₂, fun x ↦ by rw [Equiv.Perm.mul_apply, hb₁, hb₂, Bool.xor_assoc]⟩
  inv_mem' {σ} hσ := by
    change isH4 σ⁻¹ = true; change isH4 σ = true at hσ; rw [isH4, decide_eq_true_eq] at hσ ⊢
    obtain ⟨b, hb⟩ := hσ; refine ⟨b, fun x ↦ ?_⟩
    have h := hb (σ⁻¹ x); rw [show σ (σ⁻¹ x) = x from Equiv.apply_symm_apply σ x] at h
    rw [h]; cases b <;> cases pairClass4 (σ⁻¹ x) <;> rfl

private lemma card_filter_H4 :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) ↦ isH4 σ = true)).card = 8 := by decide

private lemma card_perm_fin4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

private def perm4Eq (σ g : Equiv.Perm (Fin 4)) : Bool :=
  (σ 0 == g 0) && (σ 1 == g 1) && (σ 2 == g 2) && (σ 3 == g 3)

private lemma perm4Eq_eq_true_iff (σ g : Equiv.Perm (Fin 4)) : perm4Eq σ g = true ↔ σ = g := by
  constructor
  · intro h; ext x; simp only [perm4Eq, Bool.and_eq_true, beq_iff_eq] at h; fin_cases x <;> tauto
  · rintro rfl; simp [perm4Eq]

private def coeffD4Z (σ : Equiv.Perm (Fin 4)) : ℤ :=
  let t03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3; let t01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let t02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2; let t12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let term (g : Equiv.Perm (Fin 4)) : ℤ :=
    (if perm4Eq σ g then 1 else 0) + (if perm4Eq σ (t03 * g) then 1 else 0) +
      (if perm4Eq σ (g * t03) then 1 else 0) + (if perm4Eq σ (t03 * g * t03) then 1 else 0)
  term 1 + term t12 - term t01 - term t02 - term (t01 * t02) - term (t02 * t01) +
    term (t01 * t03 * t02) + term (t02 * t03 * t01)

private lemma coeffD4Z_eq_isH4 :
    ∀ σ : Equiv.Perm (Fin 4), coeffD4Z σ = if isH4 σ then 2 else -1 := by decide

private lemma subgroup_avg_props {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : Equiv.Perm V →* (E →ₗ[ℝ] E)) (hτ : ∀ σ x y, ⟪τ σ x, τ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (p : Equiv.Perm V → Bool) (hinv : ∀ σ, p σ = true → p σ⁻¹ = true)
    (hmul : ∀ σ τ, p σ = true → p τ = true → p (σ * τ) = true) (r : ℝ) :
    let Q : E →ₗ[ℝ] E := r • ∑ σ ∈ Finset.univ.filter (fun σ ↦ p σ = true), τ σ
    (∀ x y : E, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) ∧ (∀ g, p g = true → τ g * Q = Q) := by
  intro Q; constructor
  · intro x y
    simp only [Q, LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
      sum_inner, inner_sum, conj_trivial]
    congr 1; refine Finset.sum_bij (fun σ _ ↦ σ⁻¹)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv σ (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun σ hσ ↦ ⟨σ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hinv σ (Finset.mem_filter.mp hσ).2⟩, inv_inv σ⟩) (fun σ _ ↦ inner_rep_inv τ hτ σ x y)
  · intro g hg
    simp only [Q, Algebra.mul_smul_comm, Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun σ _ ↦ g * σ)
      (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmul g σ hg (Finset.mem_filter.mp hσ).2⟩) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨g⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hmul g⁻¹ σ (hinv g hg) (Finset.mem_filter.mp hσ).2⟩, by simp⟩)
      (fun σ _ ↦ (map_mul τ g σ).symm)

private lemma four_point_D_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (τ : Equiv.Perm (Fin 4) →* (E →ₗ[ℝ] E))
    (hτ : ∀ σ x y, ⟪τ σ x, τ σ y⟫_ℝ = ⟪x, y⟫_ℝ) (w : E) :
    let t03 := τ (Equiv.swap 0 3); let t01 := τ (Equiv.swap 0 1)
    let t02 := τ (Equiv.swap 0 2); let t12 := τ (Equiv.swap 1 2)
    let pPos := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + t03)
    let pNeg := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - t03)
    let D := pPos * ((1 - t01) + (1 - t02) - (1 - t12)) * pPos -
      (2 : ℝ) • (pPos * t01 * pNeg * t02 * pPos + pPos * t02 * pNeg * t01 * pPos)
    0 ≤ ⟪w, D w⟫_ℝ := by
  intro t03 t01 t02 t12 pPos pNeg D
  let s03 : Equiv.Perm (Fin 4) := Equiv.swap 0 3; let s01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 4) := Equiv.swap 0 2; let s12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hp_conj : ∀ g : Equiv.Perm (Fin 4), pPos * τ g * pPos =
      ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (((if perm4Eq σ g then (1 : ℤ) else 0) +
        (if perm4Eq σ (s03 * g) then 1 else 0) + (if perm4Eq σ (g * s03) then 1 else 0) +
        (if perm4Eq σ (s03 * g * s03) then 1 else 0) : ℤ) : ℝ)) • τ σ := fun g ↦ by
    have hsum : ∀ a : Equiv.Perm (Fin 4),
        ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (if σ = a then 1 else 0)) • τ σ =
          (1 / 4 : ℝ) • τ a := fun a ↦ by
      rw [Finset.sum_eq_single a (fun _ _ hσ ↦ by simp [hσ]) (fun h ↦ absurd (Finset.mem_univ a) h)]
      simp
    simp only [Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, perm4Eq_eq_true_iff,
      mul_add, add_smul, Finset.sum_add_distrib, hsum, pPos, t03, s03, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_add, add_mul, mul_add, one_mul, mul_one, map_mul, smul_smul]
    norm_num; abel
  have hD_expand : D = pPos * τ 1 * pPos + pPos * τ s12 * pPos - pPos * τ s01 * pPos -
      pPos * τ s02 * pPos - pPos * τ (s01 * s02) * pPos - pPos * τ (s02 * s01) * pPos +
      pPos * τ (s01 * s03 * s02) * pPos + pPos * τ (s02 * s03 * s01) * pPos := by
    have hterm : ∀ a b : Equiv.Perm (Fin 4), (2 : ℝ) • (pPos * τ a * pNeg * τ b * pPos) =
        pPos * τ (a * b) * pPos - pPos * τ (a * s03 * b) * pPos := fun a b ↦ by
      calc (2 : ℝ) • (pPos * τ a * pNeg * τ b * pPos)
          = pPos * τ a * ((2 : ℝ) • pNeg) * τ b * pPos := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = pPos * τ a * (1 - t03) * τ b * pPos := by
            rw [show (2 : ℝ) • pNeg = 1 - t03 by simp only [pNeg, smul_smul]; norm_num]
        _ = pPos * τ (a * b) * pPos - pPos * τ (a * s03 * b) * pPos := by
            simp only [t03, s03, map_mul]; noncomm_ring
    dsimp only [D]; rw [smul_add, hterm s01 s02, hterm s02 s01,
      show (1 : E →ₗ[ℝ] E) - t01 + (1 - t02) - (1 - t12) = 1 + t12 - t01 - t02 by abel, map_one]
    simp only [t01, t02, t12, s01, s02, s12]; noncomm_ring
  have hD_sum : D = ∑ σ : Equiv.Perm (Fin 4), ((1 / 4 : ℝ) * (coeffD4Z σ : ℝ)) • τ σ := by
    rw [hD_expand, hp_conj 1, hp_conj s12, hp_conj s01, hp_conj s02, hp_conj (s01 * s02),
      hp_conj (s02 * s01), hp_conj (s01 * s03 * s02), hp_conj (s02 * s03 * s01)]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← add_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun σ _ ↦ congrArg (· • τ σ) ?_
    simp only [coeffD4Z, s03, s01, s02, s12, Int.cast_add, Int.cast_sub]; ring
  set qH : E →ₗ[ℝ] E := (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
  set qG : E →ₗ[ℝ] E := (1 / 24 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun _ ↦ true = true), τ σ
  obtain ⟨hqH_symm, hqH_mul⟩ := subgroup_avg_props τ hτ isH4 (fun _ h ↦ H4.inv_mem h)
    (fun _ _ h₁ h₂ ↦ H4.mul_mem h₁ h₂) (1 / 8)
  obtain ⟨hqG_symm, hqG_mul⟩ := subgroup_avg_props τ hτ (fun _ ↦ true) (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) (1 / 24)
  have hqH_symm' : ∀ x y : E, ⟪qH x, y⟫_ℝ = ⟪x, qH y⟫_ℝ := hqH_symm
  have hqH_mul' : ∀ g, isH4 g = true → τ g * qH = qH := hqH_mul
  have hqG_symm' : ∀ x y : E, ⟪qG x, y⟫_ℝ = ⟪x, qG y⟫_ℝ := hqG_symm
  have hqG_mul' : ∀ g, τ g * qG = qG := fun g ↦ hqG_mul g rfl
  have hD_eq : D = (6 : ℝ) • (qH - qG) := by
    rw [hD_sum]
    have hqH : qH = ∑ σ : Equiv.Perm (Fin 4), (if isH4 σ = true then (1 / 8 : ℝ) else 0) • τ σ := by
      dsimp only [qH]; rw [Finset.smul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> simp
    have hqG : qG = ∑ σ : Equiv.Perm (Fin 4), (1 / 24 : ℝ) • τ σ := by
      dsimp only [qG]; simp [Finset.smul_sum]
    rw [hqH, hqG, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [coeffD4Z_eq_isH4 σ, ← sub_smul, smul_smul]; congr 1; cases isH4 σ <;> norm_num
  have hqH_sq : qH * qH = qH := by
    conv_lhs => rw [show qH = (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul,
      Finset.sum_congr rfl fun σ hσ ↦ hqH_mul' σ (Finset.mem_filter.mp hσ).2,
      Finset.sum_const, card_filter_H4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqH_qG : qH * qG = qG := by
    conv_lhs => rw [show qH = (1 / 8 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun σ ↦ isH4 σ = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun σ _ ↦ hqG_mul' σ,
      Finset.sum_const, card_filter_H4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqG_sq : qG * qG = qG := by
    conv_lhs => rw [show qG = (1 / 24 : ℝ) • ∑ σ ∈ Finset.univ.filter (fun _ ↦ true = true), τ σ
      from rfl]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul, Finset.sum_congr rfl fun σ _ ↦ hqG_mul' σ,
      Finset.sum_const, show (Finset.univ.filter (fun _ : Equiv.Perm (Fin 4) ↦ true = true)).card
        = 24 by simpa using card_perm_fin4, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
  have hqG_qH : qG * qH = qG := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [mul_apply_eq_comp, hqG_symm', hqH_symm', ← mul_apply_eq_comp, hqH_qG, ← hqG_symm']
  have hproj : (qH - qG) * (qH - qG) = qH - qG := by
    rw [mul_sub, sub_mul, sub_mul, hqH_sq, hqH_qG, hqG_qH, hqG_sq]; abel
  have hsymm : ∀ x y : E, ⟪(qH - qG) x, y⟫_ℝ = ⟪x, (qH - qG) y⟫_ℝ := fun x y ↦ by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hqH_symm', hqG_symm']
  rw [hD_eq, LinearMap.smul_apply, inner_smul_right,
    show ⟪w, (qH - qG) w⟫_ℝ = ‖(qH - qG) w‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, hsymm, ← mul_apply_eq_comp, hproj]]
  positivity

/-! #### Inductive-step algebraic helpers for the octopus inequality -/

private lemma proj_identities {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T pPos pNeg : E →ₗ[ℝ] E} (hT_sq : T * T = 1) (hT_symm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hpPos : pPos = (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T))
    (hpNeg : pNeg = (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)) :
    pPos + pNeg = 1 ∧ pPos * pPos = pPos ∧ pNeg * pNeg = pNeg ∧ pPos * pNeg = 0 ∧
      pNeg * pPos = 0 ∧ pPos * T = pPos ∧ T * pPos = pPos ∧ T * pNeg = -pNeg ∧
      (∀ x y, ⟪pPos x, y⟫_ℝ = ⟪x, pPos y⟫_ℝ) ∧ (∀ x y, ⟪pNeg x, y⟫_ℝ = ⟪x, pNeg y⟫_ℝ) := by
  subst hpPos hpNeg
  have hTT : ∀ x : E, T (T x) = x := fun x ↦ by
    simpa [mul_apply_eq_comp, one_apply_eq_self] using LinearMap.congr_fun hT_sq x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  all_goals first
    | (ext x; simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.zero_apply, one_apply_eq_self,
        map_smul, map_add, map_sub, hTT]; module)
    | simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, one_apply_eq_self,
        inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, conj_trivial, hT_symm]

private lemma octopus_stepA_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A T O : E →ₗ[ℝ] E} {C' cLast C : ℝ}
    (hC' : 0 < C') (hcLast : 0 < cLast) (hC_eq : C = C' + cLast)
    (hT_sq : T * T = 1) (hT_symm : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (hA_symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hO_id : O = A + cLast • (1 - T) - (cLast / C) • (T * A * T)) (v : E) :
    let pPos : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)
    let pNeg : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)
    let M : E →ₗ[ℝ] E := pPos * A * pPos + pPos * A * pNeg + pNeg * A * pPos + (C' / 2 : ℝ) • pNeg
    let w : E := pPos v + ((C + cLast) / C') • pNeg v
    ⟪v, O v⟫_ℝ = (C' ^ 3 / (C * (C + cLast) ^ 2)) * ⟪w, A w⟫_ℝ +
        (4 * cLast * C' / (C + cLast) ^ 2) * ⟪w, M w⟫_ℝ := by
  intro pPos pNeg M w
  have hC_pos : 0 < C := by linarith
  have hK_pos : 0 < C + cLast := by linarith
  obtain ⟨hpPos_add_pNeg, hpPos_sq, hpNeg_sq, hpPos_pNeg, hpNeg_pPos, _, hT_pPos, hT_pNeg,
    hpPos_symm, hpNeg_symm⟩ := proj_identities (pPos := pPos) (pNeg := pNeg) hT_sq hT_symm rfl rfl
  let vp : E := pPos v; let vm : E := pNeg v; let lam : ℝ := (C + cLast) / C'
  have hvp_add_vm : vp + vm = v := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using LinearMap.congr_fun hpPos_add_pNeg v
  have hT_vp : T vp = vp := by change (T * pPos) v = pPos v; rw [hT_pPos]
  have hT_vm : T vm = -vm := by change (T * pNeg) v = -(pNeg v); rw [hT_pNeg]; rfl
  have hpPos_w : pPos w = vp := by
    simp only [w, map_add, map_smul, vp, ← mul_apply_eq_comp, hpPos_sq, hpPos_pNeg,
      LinearMap.zero_apply, smul_zero, add_zero]
  have hpNeg_w : pNeg w = lam • vm := by
    simp only [w, map_add, map_smul, vm, lam, ← mul_apply_eq_comp, hpNeg_pPos, hpNeg_sq,
      LinearMap.zero_apply, zero_add]
  set α := ⟪vp, A vp⟫_ℝ; set β := ⟪vp, A vm⟫_ℝ; set γ := ⟪vm, A vm⟫_ℝ; set δ := ⟪vm, vm⟫_ℝ
  have hβ' : ⟪vm, A vp⟫_ℝ = β := by rw [← hA_symm, real_inner_comm]
  have hvA : ⟪v, A v⟫_ℝ = α + 2 * β + γ := by
    conv_lhs => rw [← hvp_add_vm]
    simp only [map_add, inner_add_left, inner_add_right, hβ', α, β, γ]; ring
  have hvTAT : ⟪v, (T * A * T) v⟫_ℝ = α - 2 * β + γ := by
    have hTv : T v = vp - vm := by
      conv_lhs => rw [← hvp_add_vm]
      rw [map_add, hT_vp, hT_vm, sub_eq_add_neg]
    change ⟪v, T (A (T v))⟫_ℝ = _
    rw [← hT_symm, hTv, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hβ']; ring
  have hv1T : ⟪v, (1 - T) v⟫_ℝ = 2 * δ := by
    have h1Tv : (1 - T) v = (2 : ℝ) • vm := by
      conv_lhs => rw [← hvp_add_vm]
      simp only [LinearMap.sub_apply, one_apply_eq_self, map_add, hT_vp, hT_vm]; module
    have horth : ⟪vp, vm⟫_ℝ = 0 := by
      change ⟪pPos v, pNeg v⟫_ℝ = 0
      rw [hpPos_symm, ← mul_apply_eq_comp, hpPos_pNeg, LinearMap.zero_apply, inner_zero_right]
    rw [h1Tv, inner_smul_right, ← hvp_add_vm, inner_add_left, horth, zero_add]
  have hvO : ⟪v, O v⟫_ℝ = (α + 2 * β + γ) + cLast * (2 * δ) - (cLast / C) * (α - 2 * β + γ) := by
    rw [hO_id, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      hvA, hv1T, hvTAT]
  have hwA : ⟪w, A w⟫_ℝ = α + 2 * lam * β + lam ^ 2 * γ := by
    change ⟪vp + lam • vm, A (vp + lam • vm)⟫_ℝ = _
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hβ', α, β, γ]; ring
  have hwM : ⟪w, M w⟫_ℝ = α + 2 * lam * β + (C' / 2) * lam ^ 2 * δ := by
    have h1 : ⟪w, (pPos * A * pPos) w⟫_ℝ = α := by
      change ⟪w, pPos (A (pPos w))⟫_ℝ = α; rw [← hpPos_symm, hpPos_w]
    have h2 : ⟪w, (pPos * A * pNeg) w⟫_ℝ = lam * β := by
      change ⟪w, pPos (A (pNeg w))⟫_ℝ = lam * β
      rw [← hpPos_symm, hpPos_w, hpNeg_w, map_smul, inner_smul_right]
    have h3 : ⟪w, (pNeg * A * pPos) w⟫_ℝ = lam * β := by
      change ⟪w, pNeg (A (pPos w))⟫_ℝ = lam * β
      rw [← hpNeg_symm, hpNeg_w, hpPos_w, inner_smul_left, conj_trivial, hβ']
    have h4 : ⟪w, pNeg w⟫_ℝ = lam ^ 2 * δ := by
      rw [← hpNeg_sq, mul_apply_eq_comp, ← hpNeg_symm, hpNeg_w, inner_smul_left,
        inner_smul_right, conj_trivial]; ring
    simp only [M, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right, h1, h2, h3, h4]; ring
  rw [hvO, hwA, hwM]; dsimp only [lam]; field_simp [hC'.ne', hC_pos.ne', hK_pos.ne']; rw [hC_eq]
  ring

private lemma octopus_stepB_nonneg {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : Equiv.Perm (Fin (m + 2)) →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {c' : Fin m → ℝ} (hc' : ∀ i, 0 ≤ c' i) (hC'_pos : 0 < ∑ i : Fin m, c' i) (w : E) :
    let z : Fin (m + 2) := 0; let lLast : Fin (m + 2) := Fin.last (m + 1)
    let leaf : Fin m → Fin (m + 2) := fun i ↦ i.castSucc.succ
    let L : Fin (m + 2) → Fin (m + 2) → (E →ₗ[ℝ] E) := fun a b ↦ 1 - ρ (Equiv.swap a b)
    let T : E →ₗ[ℝ] E := ρ (Equiv.swap z lLast)
    let pPos : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)
    let pNeg : E →ₗ[ℝ] E := (1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)
    let C' : ℝ := ∑ i : Fin m, c' i
    let A : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) -
      C'⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
    let M : E →ₗ[ℝ] E := pPos * A * pPos + pPos * A * pNeg + pNeg * A * pPos + (C' / 2 : ℝ) • pNeg
    (∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) → 0 ≤ ⟪w, M w⟫_ℝ := by
  intro z lLast leaf L T pPos pNeg C' A M hA_symm
  have hC'_ne : C' ≠ 0 := hC'_pos.ne'
  have hT_sq : T * T = 1 := by simp only [T, ← map_mul, Equiv.swap_mul_self, map_one]
  obtain ⟨_, _, hpNeg_sq, hpPos_pNeg, _, hpPos_T, hT_pPos, _, hpPos_symm, hpNeg_symm⟩ :=
    proj_identities (pPos := pPos) (pNeg := pNeg) hT_sq (inner_rep_swap_symm ρ hρ z lLast) rfl rfl
  have hleaf_ne_z : ∀ i : Fin m, leaf i ≠ z := fun i ↦ Fin.succ_ne_zero _
  have hleaf_ne_last : ∀ i : Fin m, leaf i ≠ lLast := fun i h ↦ by
    have hv := congrArg Fin.val h; simp [leaf, lLast] at hv; omega
  have hzl : z ≠ lLast := fun h ↦ by have hv := congrArg Fin.val h; simp [z, lLast] at hv
  have hT_comm_leaf : ∀ i j : Fin m, T * L (leaf i) (leaf j) = L (leaf i) (leaf j) * T := by
    intro i j; have hperm := swap_comm_of_disjoint (hleaf_ne_z i).symm (hleaf_ne_z j).symm
      (hleaf_ne_last i).symm (hleaf_ne_last j).symm
    simp only [L, T, mul_sub, sub_mul, mul_one, one_mul, ← map_mul, hperm]
  let Ti : Fin m → (E →ₗ[ℝ] E) := fun i ↦ ρ (Equiv.swap z (leaf i))
  let S' : E →ₗ[ℝ] E := ∑ i : Fin m, c' i • Ti i
  let B : E →ₗ[ℝ] E := (C' / 2 : ℝ) • pNeg - pNeg * S' * pPos
  let Bs : E →ₗ[ℝ] E := (C' / 2 : ℝ) • pNeg - pPos * S' * pNeg
  have hS'_symm : ∀ x y : E, ⟪S' x, y⟫_ℝ = ⟪x, S' y⟫_ℝ := fun x y ↦ by
    simp only [S', Ti, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, conj_trivial, inner_rep_swap_symm ρ hρ]
  have hB_adj : ∀ x y : E, ⟪Bs x, y⟫_ℝ = ⟪x, B y⟫_ℝ := fun x y ↦ by
    simp only [Bs, B, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      hpNeg_symm, hpPos_symm, hS'_symm]
  have hpPos_A_pNeg : pPos * A * pNeg = -(pPos * S' * pNeg) := by
    have hleaf_zero : ∀ i j : Fin m, pPos * L (leaf i) (leaf j) * pNeg = 0 := fun i j ↦ by
      have hcomm : pPos * L (leaf i) (leaf j) = L (leaf i) (leaf j) * pPos := by
        simp only [pPos, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, add_mul, mul_add,
          one_mul, mul_one, hT_comm_leaf]
      rw [hcomm, mul_assoc, hpPos_pNeg, mul_zero]
    have hA_alt : A = C' • (1 : E →ₗ[ℝ] E) - S' - C'⁻¹ • ∑ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (c' i * c' j) • L (leaf i) (leaf j) := by
      rw [← show ∑ i : Fin m, c' i • L z (leaf i) = C' • (1 : E →ₗ[ℝ] E) - S' by
        simp only [L, Ti, S', smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, C']]
    rw [hA_alt]; simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Finset.mul_sum, Finset.sum_mul, mul_one, hpPos_pNeg, hleaf_zero, smul_zero,
      Finset.sum_const_zero, sub_zero, zero_sub]
  have hpNeg_A_pPos : pNeg * A * pPos = -(pNeg * S' * pPos) := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [LinearMap.neg_apply, inner_neg_left, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, hpNeg_symm, hA_symm, hpPos_symm,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, hpPos_A_pNeg, LinearMap.neg_apply,
      inner_neg_right, mul_apply_eq_comp, mul_apply_eq_comp, ← hpPos_symm, ← hS'_symm, ← hpNeg_symm]
  have hM_sub_BsB : M - (2 / C' : ℝ) • (Bs * B) =
      pPos * A * pPos - (2 / C' : ℝ) • (pPos * S' * pNeg * S' * pPos) := by
    have hmul : Bs * B = ((C' / 2) ^ 2 : ℝ) • pNeg - (C' / 2 : ℝ) • (pNeg * S' * pPos) -
        (C' / 2 : ℝ) • (pPos * S' * pNeg) + pPos * S' * pNeg * S' * pPos := by
      have h1 : pNeg * (pNeg * S' * pPos) = pNeg * S' * pPos := by
        rw [← mul_assoc, ← mul_assoc, hpNeg_sq]
      have h2 : pPos * S' * pNeg * pNeg = pPos * S' * pNeg := by rw [mul_assoc, hpNeg_sq]
      have h3 : pPos * S' * pNeg * (pNeg * S' * pPos) = pPos * S' * pNeg * S' * pPos := by
        calc pPos * S' * pNeg * (pNeg * S' * pPos) = pPos * S' * (pNeg * pNeg) * S' * pPos := by
              noncomm_ring
          _ = pPos * S' * pNeg * S' * pPos := by rw [hpNeg_sq]
      dsimp only [Bs, B]; simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_sub, smul_smul, hpNeg_sq, h1, h2, h3, sq]; abel
    have hBsB : (2 / C' : ℝ) • (Bs * B) = (C' / 2 : ℝ) • pNeg + pNeg * A * pPos + pPos * A * pNeg +
        (2 / C' : ℝ) • (pPos * S' * pNeg * S' * pPos) := by
      rw [hmul, hpPos_A_pNeg, hpNeg_A_pPos]; simp only [smul_add, smul_sub, smul_smul]
      rw [show (2 / C') * (C' / 2) ^ 2 = C' / 2 by field_simp [hC'_ne],
        show (2 / C') * (C' / 2) = 1 by field_simp [hC'_ne], one_smul, one_smul]; abel
    dsimp only [M]; rw [hBsB]; abel
  have hdiag_zero : ∀ i : Fin m,
      pPos * L z (leaf i) * pPos - (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos) = 0 := fun i ↦ by
    have hTi_sq : Ti i * Ti i = 1 := by simp only [Ti, ← map_mul, Equiv.swap_mul_self, map_one]
    have hbraid : Ti i * T * Ti i = T * Ti i * T := by
      simp only [Ti, T, ← map_mul, swap_braid (hleaf_ne_z i).symm hzl (hleaf_ne_last i)]
    have hterm : (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos) = pPos * L z (leaf i) * pPos := by
      calc (2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos)
          = pPos * Ti i * ((2 : ℝ) • pNeg) * Ti i * pPos := by
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        _ = pPos * Ti i * (1 - T) * Ti i * pPos := by
            rw [show (2 : ℝ) • pNeg = 1 - T by simp only [pNeg, smul_smul]; norm_num]
        _ = pPos * (Ti i * Ti i) * pPos - pPos * (Ti i * T * Ti i) * pPos := by noncomm_ring
        _ = pPos * 1 * pPos - (pPos * T) * Ti i * (T * pPos) := by rw [hTi_sq, hbraid]; noncomm_ring
        _ = pPos * L z (leaf i) * pPos := by rw [hpPos_T, hT_pPos]; simp only [L, Ti]; noncomm_ring
    rw [hterm, sub_self]
  let Dij : Fin m → Fin m → (E →ₗ[ℝ] E) := fun i j ↦
    pPos * (L z (leaf i) + L z (leaf j) - L (leaf i) (leaf j)) * pPos -
      (2 : ℝ) • (pPos * Ti i * pNeg * Ti j * pPos + pPos * Ti j * pNeg * Ti i * pPos)
  have hM_decomp : C' • (M - (2 / C' : ℝ) • (Bs * B)) =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), (c' i * c' j) • Dij i j := by
    rw [hM_sub_BsB, smul_sub, smul_smul, show C' * (2 / C') = 2 by field_simp [hC'_ne]]
    have hA_exp : C' • (pPos * A * pPos) =
        (∑ i : Fin m, (c' i * c' i) • (pPos * L z (leaf i) * pPos)) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (c' i * c' j) • (pPos * (L z (leaf i) + L z (leaf j) - L (leaf i) (leaf j)) * pPos) := by
      have h1 : C' • (pPos * A * pPos) =
          (∑ i : Fin m, ∑ j : Fin m, (c' i * c' j) • (pPos * L z (leaf j) * pPos)) -
            ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              (c' i * c' j) • (pPos * L (leaf i) (leaf j) * pPos) := by
        dsimp only [A]; simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Finset.mul_sum, Finset.sum_mul, smul_sub, smul_smul, mul_inv_cancel₀ hC'_ne, one_smul]
        congr 1; rw [show C' = ∑ i : Fin m, c' i from rfl, Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
      rw [h1, sum_fin_double_split, add_sub_assoc]; congr 1
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (c' j) (c' i), ← smul_add, ← smul_sub]; congr 1; noncomm_ring
    have hS_exp : (2 : ℝ) • (pPos * S' * pNeg * S' * pPos) =
        (∑ i : Fin m, (c' i * c' i) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos))) +
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          (c' i * c' j) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti j * pPos +
            pPos * Ti j * pNeg * Ti i * pPos)) := by
      have h1 : pPos * S' * pNeg * S' * pPos =
          ∑ i : Fin m, ∑ j : Fin m, (c' i * c' j) • (pPos * Ti i * pNeg * Ti j * pPos) := by
        dsimp only [S']; simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
      rw [h1, sum_fin_double_split, smul_add, Finset.smul_sum, Finset.smul_sum]; congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm (c' j) (c' i), ← smul_add, smul_comm]
    rw [hA_exp, hS_exp, show ∀ a₁ a₂ b₁ b₂ : E →ₗ[ℝ] E, (a₁ + b₁) - (a₂ + b₂) =
        (a₁ - a₂) + (b₁ - b₂) from fun _ _ _ _ ↦ by abel]
    have hdiag_sum : (∑ i : Fin m, (c' i * c' i) • (pPos * L z (leaf i) * pPos)) -
        (∑ i : Fin m, (c' i * c' i) • ((2 : ℝ) • (pPos * Ti i * pNeg * Ti i * pPos))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← smul_sub, hdiag_zero i, smul_zero]
    rw [hdiag_sum, zero_add]; simp only [← Finset.sum_sub_distrib, ← smul_sub, Dij]
  have hDij_nonneg : ∀ i j : Fin m, i < j → 0 ≤ ⟪w, Dij i j w⟫_ℝ := fun i j hij ↦ by
    have hij' : leaf i ≠ leaf j := fun h ↦
      hij.ne (Fin.castSucc_injective m (Fin.succ_injective _ h))
    let ι4 : Fin 4 ↪ Fin (m + 2) := ⟨![z, leaf i, leaf j, lLast], injective_vec4
      (hleaf_ne_z i).symm (hleaf_ne_z j).symm hzl hij' (hleaf_ne_last i) (hleaf_ne_last j)⟩
    let τ4 : Equiv.Perm (Fin 4) →* (E →ₗ[ℝ] E) := ρ.comp (Equiv.Perm.viaEmbeddingHom ι4)
    have h := four_point_D_nonneg τ4 (fun σ x y ↦ hρ _ x y) w
    dsimp only at h
    rw [show τ4 (Equiv.swap 0 3) = T by simp [τ4, viaEmbeddingHom_swap, ι4, T],
      show τ4 (Equiv.swap 0 1) = Ti i by simp [τ4, viaEmbeddingHom_swap, ι4, Ti],
      show τ4 (Equiv.swap 0 2) = Ti j by simp [τ4, viaEmbeddingHom_swap, ι4, Ti],
      show τ4 (Equiv.swap 1 2) = ρ (Equiv.swap (leaf i) (leaf j)) by
        simp [τ4, viaEmbeddingHom_swap, ι4]] at h
    exact h
  have hBsB_nonneg : 0 ≤ ⟪w, (Bs * B) w⟫_ℝ := by
    rw [mul_apply_eq_comp, real_inner_comm, hB_adj, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hdiff_nonneg : 0 ≤ ⟪w, (M - (2 / C' : ℝ) • (Bs * B)) w⟫_ℝ := by
    have h1 : C' * ⟪w, (M - (2 / C' : ℝ) • (Bs * B)) w⟫_ℝ = ∑ i : Fin m,
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j), c' i * c' j * ⟪w, Dij i j w⟫_ℝ := by
      rw [← inner_smul_right, ← LinearMap.smul_apply, hM_decomp]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
    have hsum_nn : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        c' i * c' j * ⟪w, Dij i j w⟫_ℝ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
      mul_nonneg (mul_nonneg (hc' i) (hc' j)) (hDij_nonneg i j (Finset.mem_filter.mp hj).2)
    nlinarith
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    inner_smul_right] at hdiff_nonneg
  linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC'_pos.le) hBsB_nonneg]

end OctopusHelpers

end ProbabilityTheory

end

@[expose] public section
noncomputable section

open scoped InnerProductSpace

namespace ProbabilityTheory

section OctopusInequality

/-- The Caputo–Liggett–Richthammer (2010) octopus inequality on `Fin (m + 1)` in denominator-free
form: for any orthogonal representation $\rho$ of $\mathfrak{S}_{\mathrm{Fin}\,(m + 1)}$ on a real
inner product space $E$ and any nonnegative weights $c \colon \mathrm{Fin}\,m \to [0, \infty)$,
\[
  \sum_{i < j} c_i c_j \langle v, (1 - \rho(i{+}1, j{+}1)) v \rangle
  \le \Bigl(\sum_i c_i\Bigr) \sum_i c_i \langle v, (1 - \rho(0, i{+}1)) v \rangle.
\] -/
theorem octopusInequality_fin {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (v : E) :
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ ≤
      (∑ i : Fin m, c i) *
        ∑ i : Fin m, c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ := by
  induction m generalizing E with
  | zero => simp
  | succ m ih =>
    let c' : Fin m → ℝ := fun i ↦ c i.castSucc; let cLast : ℝ := c (Fin.last m)
    let C' : ℝ := ∑ i : Fin m, c' i; let C : ℝ := ∑ i : Fin (m + 1), c i
    have hC_eq : C = C' + cLast := Fin.sum_univ_castSucc c
    have hc' : ∀ i : Fin m, 0 ≤ c' i := fun i ↦ hc i.castSucc
    have hcLast : 0 ≤ cLast := hc (Fin.last m)
    have hC'_nonneg : 0 ≤ C' := Finset.sum_nonneg fun i _ ↦ hc' i
    let ρ' : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E) :=
      ρ.comp (Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb)
    have hρ'_swap : ∀ u w : Fin (m + 1),
        ρ' (Equiv.swap u w) = ρ (Equiv.swap u.castSucc w.castSucc) := fun u w ↦ by
      simp [ρ', viaEmbeddingHom_swap]
    have hih : ∀ x : E,
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            c' i * c' j * ⟪x, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) x⟫_ℝ ≤
          C' * ∑ i : Fin m, c' i * ⟪x, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) x⟫_ℝ := fun x ↦ by
      have h := ih ρ' (fun σ a b ↦ hρ _ a b) hc' x
      refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hρ'_swap, Fin.succ_castSucc, Fin.succ_castSucc]
      · exact congrArg (C' * ·) (Finset.sum_congr rfl fun i _ ↦ by
          rw [hρ'_swap, Fin.castSucc_zero, Fin.succ_castSucc])
    have hdouble_split :
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
            c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ =
          (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
              c' i * c' j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) v⟫_ℝ) +
            ∑ i : Fin m, c' i * cLast *
              ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ (Fin.last (m + 1)))) v⟫_ℝ := by
      rw [Fin.sum_univ_castSucc, show Finset.univ.filter (fun j : Fin (m + 1) ↦ Fin.last m < j) =
        ∅ by ext j; simp [not_lt.mpr (Fin.le_last j)], Finset.sum_empty, add_zero]
      have hinner : ∀ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j),
              c i.castSucc * c j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.succ)) v⟫_ℝ =
            (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
                c' i * c' j * ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) v⟫_ℝ) +
              c' i * cLast *
                ⟪v, (1 - ρ (Equiv.swap i.castSucc.succ (Fin.last (m + 1)))) v⟫_ℝ := fun i ↦ by
        have hfilt : Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc < j) =
            insert (Fin.last m)
              ((Finset.univ.filter (fun j : Fin m ↦ i < j)).map Fin.castSuccEmb) := by
          ext j; refine Fin.lastCases (by simp [Fin.castSucc_lt_last])
            (fun k ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last]) j
        rw [hfilt, Finset.sum_insert (by simp [Fin.castSucc_ne_last]), Finset.sum_map, add_comm]
        simp [c', cLast, Fin.succ_last]
      simp_rw [hinner, Finset.sum_add_distrib]
    have hstar_split : ∑ i : Fin (m + 1), c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ =
        (∑ i : Fin m, c' i * ⟪v, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) v⟫_ℝ) +
          cLast * ⟪v, (1 - ρ (Equiv.swap 0 (Fin.last (m + 1)))) v⟫_ℝ := by
      rw [Fin.sum_univ_castSucc]; simp [c', cLast, Fin.succ_last]
    rcases eq_or_lt_of_le hcLast with hcLast0 | hcLast_pos
    · rw [hdouble_split, hstar_split, show (∑ i : Fin (m + 1), c i) = C' + cLast from hC_eq,
        ← hcLast0, add_zero, zero_mul, add_zero]
      simp only [mul_zero, zero_mul, Finset.sum_const_zero, add_zero]; exact hih v
    rcases eq_or_lt_of_le hC'_nonneg with hC'0 | hC'_pos
    · have hc'0 : ∀ i : Fin m, c' i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc' k).mp hC'0.symm i (Finset.mem_univ i)
      rw [hdouble_split, hstar_split, show (∑ i : Fin (m + 1), c i) = C' + cLast from hC_eq,
        ← hC'0, zero_add]; simp only [hc'0, zero_mul, Finset.sum_const_zero, zero_add]
      exact mul_nonneg hcLast (mul_nonneg hcLast (inner_one_sub_swap_nonneg ρ hρ _ _ v))
    have hC_pos : 0 < C := by linarith
    let z : Fin (m + 2) := 0; let lLast : Fin (m + 2) := Fin.last (m + 1)
    let leaf : Fin m → Fin (m + 2) := fun i ↦ i.castSucc.succ
    let L : Fin (m + 2) → Fin (m + 2) → (E →ₗ[ℝ] E) := fun a b ↦ 1 - ρ (Equiv.swap a b)
    let T : E →ₗ[ℝ] E := ρ (Equiv.swap z lLast)
    let A : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) -
      C'⁻¹ • ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
    let O : E →ₗ[ℝ] E := (∑ i : Fin m, c' i • L z (leaf i)) + cLast • L z lLast -
      C⁻¹ • (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)) -
      C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast
    suffices hO_nonneg : 0 ≤ ⟪v, O v⟫_ℝ by
      have hOv : ⟪v, O v⟫_ℝ =
          (∑ i : Fin (m + 1), c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ) -
            C⁻¹ * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i < j),
              c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ := by
        rw [hstar_split, hdouble_split]
        simp only [O, L, z, lLast, leaf, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.sum_apply, LinearMap.smul_apply, inner_sub_right, inner_add_right,
          inner_sum, inner_smul_right]; ring
      rw [hOv, sub_nonneg, inv_mul_le_iff₀ hC_pos] at hO_nonneg; exact hO_nonneg
    have hT_sq : T * T = 1 := by simp only [T, ← map_mul, Equiv.swap_mul_self, map_one]
    have hleaf_ne_z : ∀ i : Fin m, leaf i ≠ z := fun i ↦ Fin.succ_ne_zero _
    have hleaf_ne_last : ∀ i : Fin m, leaf i ≠ lLast := fun i h ↦ by
      have hv := congrArg Fin.val h; simp [leaf, lLast] at hv; omega
    have hzl : z ≠ lLast := fun h ↦ by have hv := congrArg Fin.val h; simp [z, lLast] at hv
    have hT_conj_star : ∀ i : Fin m, T * L z (leaf i) * T = L (leaf i) lLast := fun i ↦ by
      have hperm := swap_conj_swap_left hzl (hleaf_ne_z i).symm (hleaf_ne_last i).symm
      calc T * L z (leaf i) * T = T * T - T * ρ (Equiv.swap z (leaf i)) * T := by
            simp only [L]; noncomm_ring
        _ = 1 - ρ (Equiv.swap z lLast * Equiv.swap z (leaf i) * Equiv.swap z lLast) := by
            rw [hT_sq]; simp only [T, map_mul]
        _ = L (leaf i) lLast := by rw [hperm]
    have hT_conj_leaf : ∀ i j : Fin m, T * L (leaf i) (leaf j) * T = L (leaf i) (leaf j) := by
      intro i j; have hperm := swap_comm_of_disjoint (hleaf_ne_z i).symm (hleaf_ne_z j).symm
        (hleaf_ne_last i).symm (hleaf_ne_last j).symm
      have hcomm : T * L (leaf i) (leaf j) = L (leaf i) (leaf j) * T := by
        simp only [L, T, mul_sub, sub_mul, mul_one, one_mul, ← map_mul, hperm]
      rw [hcomm, mul_assoc, hT_sq, mul_one]
    have hO_id : O = A + cLast • (1 - T) - (cLast / C) • (T * A * T) := by
      have hTAT : T * A * T = (∑ i : Fin m, c' i • L (leaf i) lLast) - C'⁻¹ • ∑ i : Fin m,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            (c' i * c' j) • L (leaf i) (leaf j) := by
        simp only [A, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Finset.mul_sum, Finset.sum_mul, hT_conj_star, hT_conj_leaf]
      rw [hTAT]
      set X : E →ₗ[ℝ] E := ∑ i : Fin m, c' i • L z (leaf i)
      set Y : E →ₗ[ℝ] E := ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        (c' i * c' j) • L (leaf i) (leaf j)
      have hZ : (cLast / C) • ∑ i : Fin m, c' i • L (leaf i) lLast =
          C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast := by
        rw [Finset.smul_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
      have hY : C⁻¹ • Y = C'⁻¹ • Y - ((cLast / C) * C'⁻¹) • Y := by
        rw [← sub_smul, show C'⁻¹ - (cLast / C) * C'⁻¹ = C⁻¹ by
          field_simp [hC'_pos.ne', hC_pos.ne']; linarith [hC_eq]]
      change X + cLast • (1 - T) - C⁻¹ • Y - C⁻¹ • ∑ i : Fin m, (c' i * cLast) • L (leaf i) lLast =
        (X - C'⁻¹ • Y) + cLast • (1 - T) -
          (cLast / C) • ((∑ i : Fin m, c' i • L (leaf i) lLast) - C'⁻¹ • Y)
      simp only [smul_sub, smul_smul, hZ, hY]; abel
    have hA_symm : ∀ x y : E, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun x y ↦ by
      simp only [A, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, sum_inner, inner_sum,
        conj_trivial]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦
          congrArg (c' i * ·) (inner_one_sub_swap_symm ρ hρ _ _ x y)
      · exact congrArg (C'⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          congrArg ((c' i * c' j) * ·) (inner_one_sub_swap_symm ρ hρ _ _ x y))
    have hA_nonneg : ∀ x : E, 0 ≤ ⟪x, A x⟫_ℝ := fun x ↦ by
      have hAx : ⟪x, A x⟫_ℝ =
          (∑ i : Fin m, c' i * ⟪x, (1 - ρ (Equiv.swap 0 i.castSucc.succ)) x⟫_ℝ) -
          C'⁻¹ * ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
            c' i * c' j * ⟪x, (1 - ρ (Equiv.swap i.castSucc.succ j.castSucc.succ)) x⟫_ℝ := by
        simp only [A, L, z, leaf, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
          inner_sub_right, inner_smul_right, inner_sum]
      rw [hAx, sub_nonneg, inv_mul_le_iff₀ hC'_pos]; exact hih x
    rw [octopus_stepA_quad hC'_pos hcLast_pos hC_eq hT_sq (inner_rep_swap_symm ρ hρ z lLast)
      hA_symm hO_id v]
    have hM_nn := octopus_stepB_nonneg ρ hρ hc' hC'_pos
      (((1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) + T)) v +
        ((C + cLast) / C') • ((1 / 2 : ℝ) • ((1 : E →ₗ[ℝ] E) - T)) v) hA_symm
    exact add_nonneg (mul_nonneg (div_nonneg (pow_nonneg hC'_pos.le 3)
      (mul_nonneg hC_pos.le (sq_nonneg _))) (hA_nonneg _))
      (mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) hM_nn)

/-- Divided form of the Caputo–Liggett–Richthammer octopus inequality on `Fin (m + 1)` when the
total star weight $\sum_i c_i$ is strictly positive. -/
theorem octopusInequality_fin_div {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    {c : Fin m → ℝ} (hc : ∀ i, 0 ≤ c i) (hC : 0 < ∑ i : Fin m, c i) (v : E) :
    (∑ i : Fin m, c i)⁻¹ *
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
          c i * c j * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ ≤
      ∑ i : Fin m, c i * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ := by
  rw [inv_mul_le_iff₀ hC]; exact octopusInequality_fin ρ hρ hc v

/-- General vertex-set form of the octopus inequality with arbitrary center vertex $v_0 \in V$
and unordered-pair (`Sym2`) summation over leaf pairs. -/
theorem octopusInequality_sym2 {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (v₀ : V) {c : V → ℝ} (hc : ∀ x, x ≠ v₀ → 0 ≤ c x) (v : E) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ v₀ ∉ e),
        Sym2.lift ⟨fun x y ↦ c x * c y, fun _ _ ↦ mul_comm _ _⟩ e *
          ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ ≤
      (∑ x ∈ Finset.univ.erase v₀, c x) *
        ∑ x ∈ Finset.univ.erase v₀, c x * ⟪v, (1 - ρ (Equiv.swap v₀ x)) v⟫_ℝ := by
  set m := Fintype.card {x : V // x ≠ v₀}
  let eSub : Fin m ≃ {x : V // x ≠ v₀} := (Fintype.equivFin {x : V // x ≠ v₀}).symm
  let eV : Fin (m + 1) ≃ V :=
    { toFun := Fin.cases v₀ (fun i ↦ (eSub i).val)
      invFun := fun x ↦ if hx : x = v₀ then 0 else (eSub.symm ⟨x, hx⟩).succ
      left_inv := fun k ↦ Fin.cases (by simp) (fun i ↦ by simp [(eSub i).property]) k
      right_inv := fun x ↦ by by_cases hx : x = v₀ <;> [exact (by subst hx; simp); simp [hx]] }
  let ρ' : Equiv.Perm (Fin (m + 1)) →* (E →ₗ[ℝ] E) :=
    ρ.comp (Equiv.Perm.viaEmbeddingHom eV.toEmbedding)
  let c' : Fin m → ℝ := fun i ↦ c (eSub i).val
  have hfin := octopusInequality_fin ρ' (fun σ x y ↦ hρ _ x y) (fun i ↦ hc (eSub i).val
      (eSub i).property) v
  have hsum_c : ∑ i : Fin m, c' i = ∑ x ∈ Finset.univ.erase v₀, c x :=
    Finset.sum_bij (fun i _ ↦ (eSub i).val)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨(eSub i).property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ eSub.injective (Subtype.ext h))
      (fun x hx ↦ ⟨eSub.symm ⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, by simp⟩)
      (fun _ _ ↦ rfl)
  have hsum_star : ∑ i : Fin m, c' i * ⟪v, (1 - ρ' (Equiv.swap 0 i.succ)) v⟫_ℝ =
      ∑ x ∈ Finset.univ.erase v₀, c x * ⟪v, (1 - ρ (Equiv.swap v₀ x)) v⟫_ℝ :=
    Finset.sum_bij (fun i _ ↦ (eSub i).val)
      (fun i _ ↦ Finset.mem_erase.mpr ⟨(eSub i).property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ eSub.injective (Subtype.ext h))
      (fun x hx ↦ ⟨eSub.symm ⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, by simp⟩)
      (fun i _ ↦ by simp [ρ', viaEmbeddingHom_swap, eV, c'])
  have hsum_pairs : ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ v₀ ∉ e),
        Sym2.lift ⟨fun x y ↦ c x * c y, fun _ _ ↦ mul_comm _ _⟩ e *
          ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i < j),
        c' i * c' j * ⟪v, (1 - ρ' (Equiv.swap i.succ j.succ)) v⟫_ℝ := by
    symm; rw [Finset.sum_sigma' (Finset.univ : Finset (Fin m))
      (fun i ↦ Finset.univ.filter (fun j : Fin m ↦ i < j))
      (fun i j ↦ c' i * c' j * ⟪v, (1 - ρ' (Equiv.swap i.succ j.succ)) v⟫_ℝ)]
    refine Finset.sum_bij (fun p _ ↦ s((eSub p.1).val, (eSub p.2).val))
      (fun p hp ↦ by
        have hij : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [Sym2.mk_isDiag_iff]; exact fun h ↦ hij.ne (eSub.injective (Subtype.ext h))
        · simp only [Sym2.mem_iff, not_or]; exact ⟨(eSub p.1).property.symm,
            (eSub p.2).property.symm⟩)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Sigma.ext (eSub.injective (Subtype.ext ha))
            (heq_of_eq (eSub.injective (Subtype.ext hb)))
        · exact absurd (eSub.injective (Subtype.ext ha) ▸ eSub.injective (Subtype.ext hb) ▸ h2)
            (lt_asymm h1))
      (fun e he ↦ by
        obtain ⟨_, hnd, hv0⟩ := Finset.mem_filter.mp he
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : x ≠ y := by simpa using hnd
          have hx0 : x ≠ v₀ := fun h ↦ hv0 (by simp [h])
          have hy0 : y ≠ v₀ := fun h ↦ hv0 (by simp [h])
          let ix := eSub.symm ⟨x, hx0⟩; let iy := eSub.symm ⟨y, hy0⟩
          have hne : ix ≠ iy := fun h ↦ hxy (by
            simpa [ix, iy] using congrArg (fun k ↦ (eSub k).val) h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ⟨⟨ix, iy⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩, by simp [ix, iy]⟩
          · exact ⟨⟨iy, ix⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩, by simp [ix, iy, Sym2.eq_swap]⟩)
      (fun p _ ↦ by simp [ρ', viaEmbeddingHom_swap, eV, c', sym2Swap_mk])
  rw [hsum_pairs, ← hsum_c, ← hsum_star]; exact hfin

/-- Ordered double-sum form of the octopus inequality on a finite vertex set $V$ centered at
$v_0 \in V$. -/
theorem octopusInequality_sum_erase {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (v₀ : V) {c : V → ℝ} (hc : ∀ x, x ≠ v₀ → 0 ≤ c x) (v : E) :
    ∑ x ∈ Finset.univ.erase v₀, ∑ y ∈ Finset.univ.erase v₀,
        c x * c y * ⟪v, (1 - ρ (Equiv.swap x y)) v⟫_ℝ ≤
      2 * (∑ x ∈ Finset.univ.erase v₀, c x) *
        ∑ x ∈ Finset.univ.erase v₀, c x * ⟪v, (1 - ρ (Equiv.swap v₀ x)) v⟫_ℝ := by
  let F : Sym2 V → ℝ := fun e ↦
    Sym2.lift ⟨fun x y ↦ c x * c y, fun _ _ ↦ mul_comm _ _⟩ e * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ
  have hdouble := sum_prod_eq_two_mul_sum_sym2 (Finset.univ.erase v₀)
    (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ v₀ ∉ e)
    (fun x y hxy ↦ by simp [hxy, eq_comm]) (fun x ↦ by simp) F fun x ↦ by
    change c x * c x * ⟪v, (1 - ρ (sym2Swap s(x, x))) v⟫_ℝ = 0
    rw [sym2Swap_mk, Equiv.swap_self]; change c x * c x * ⟪v, (1 - ρ 1) v⟫_ℝ = 0; simp
  have hlhs : ∑ x ∈ Finset.univ.erase v₀, ∑ y ∈ Finset.univ.erase v₀,
        c x * c y * ⟪v, (1 - ρ (Equiv.swap x y)) v⟫_ℝ =
      ∑ x ∈ Finset.univ.erase v₀, ∑ y ∈ Finset.univ.erase v₀, F s(x, y) := by
    simp [F, sym2Swap_mk]
  rw [hlhs, hdouble, mul_assoc]
  exact mul_le_mul_of_nonneg_left (octopusInequality_sym2 ρ hρ v₀ hc v) (by norm_num)

/-- Complex unitary version of the Caputo–Liggett–Richthammer octopus inequality on any complex
inner product space $E$, obtained by restricting scalars to $\mathbb{R}$. -/
theorem octopusInequality_complex {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℂ] E))
    (hρ : ∀ σ x y, inner ℂ (ρ σ x) (ρ σ y) = inner ℂ x y)
    (v₀ : V) {c : V → ℝ} (hc : ∀ x, x ≠ v₀ → 0 ≤ c x) (v : E) :
    ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag ∧ v₀ ∉ e),
        Sym2.lift ⟨fun x y ↦ c x * c y, fun _ _ ↦ mul_comm _ _⟩ e *
          (inner ℂ v ((1 - ρ (sym2Swap e)) v)).re ≤
      (∑ x ∈ Finset.univ.erase v₀, c x) *
        ∑ x ∈ Finset.univ.erase v₀, c x * (inner ℂ v ((1 - ρ (Equiv.swap v₀ x)) v)).re := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let ρR : Equiv.Perm V →* (E →ₗ[ℝ] E) :=
    { toFun := fun σ ↦ (ρ σ).restrictScalars ℝ
      map_one' := by ext x; simp
      map_mul' := fun σ τ ↦ by ext x; simp }
  have h := octopusInequality_sym2 ρR (fun σ x y ↦ by
    change (inner ℂ (ρ σ x) (ρ σ y)).re = (inner ℂ x y).re; rw [hρ]) v₀ hc v
  simpa only [ρR, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.coe_restrictScalars, real_inner_eq_re_inner, RCLike.re_to_complex] using h

/-- Sharpness witness for the octopus inequality on `Fin 3`: for the permutation representation on
$\mathbb{R}^3$ with unit weights $c \equiv 1$ and $v = (0, 1, -1)$, equality $4 = 4$ holds. -/
theorem octopusInequality_fin_three_eq_witness :
    let ρ : Equiv.Perm (Fin 3) →* (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
      { toFun := fun σ ↦
          ⟨⟨fun f ↦ WithLp.toLp 2 (fun x ↦ f (σ⁻¹ x)), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
        map_one' := by ext f x; rfl
        map_mul' := fun σ τ ↦ by ext f x; rfl }
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, -1]
    (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ i < j),
        (1 : ℝ) * 1 * ⟪v, (1 - ρ (Equiv.swap i.succ j.succ)) v⟫_ℝ) =
      (∑ _i : Fin 2, (1 : ℝ)) *
        ∑ i : Fin 2, (1 : ℝ) * ⟪v, (1 - ρ (Equiv.swap 0 i.succ)) v⟫_ℝ := by
  intro ρ v
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    show Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j) = {1} by decide,
    show Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) < j) = ∅ by decide,
    Finset.sum_singleton, Finset.sum_empty, add_zero]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, LinearMap.sub_apply, one_apply_eq_self,
    PiLp.sub_apply, ρ, v]
  norm_num [Equiv.swap_apply_def]

end OctopusInequality

/-! ### Kron reduction and Aldous's spectral-gap conjecture -/

section AldousConjecture

/-- Kron-reduced (Schur-complement) pair rates obtained by eliminating vertex `Fin.last m` from
a pair-rate function `q` on `Fin (m + 1)`. When the total incident weight $C = \sum_i q(m, i)$ is
zero, the added clique term vanishes cleanly since `0⁻¹ = 0`. -/
def kronReduceRate {m : ℕ} (q : Sym2 (Fin (m + 1)) → ℝ) (e : Sym2 (Fin m)) : ℝ :=
  q (e.map Fin.castSucc) +
    (∑ i : Fin m, q s(Fin.last m, i.castSucc))⁻¹ *
      Sym2.lift ⟨fun i j ↦ q s(Fin.last m, i.castSucc) * q s(Fin.last m, j.castSucc),
        fun _ _ ↦ mul_comm _ _⟩ e

theorem kronReduceRate_def {m : ℕ} (q : Sym2 (Fin (m + 1)) → ℝ) (e : Sym2 (Fin m)) :
    kronReduceRate q e = q (e.map Fin.castSucc) +
      (∑ i : Fin m, q s(Fin.last m, i.castSucc))⁻¹ *
        Sym2.lift ⟨fun i j ↦ q s(Fin.last m, i.castSucc) * q s(Fin.last m, j.castSucc),
          fun _ _ ↦ mul_comm _ _⟩ e := rfl

@[simp, grind =]
theorem kronReduceRate_mk {m : ℕ} (q : Sym2 (Fin (m + 1)) → ℝ) (i j : Fin m) :
    kronReduceRate q s(i, j) = q s(i.castSucc, j.castSucc) +
      (∑ k : Fin m, q s(Fin.last m, k.castSucc))⁻¹ *
        (q s(Fin.last m, i.castSucc) * q s(Fin.last m, j.castSucc)) := rfl

theorem kronReduceRate_nonneg {m : ℕ} {q : Sym2 (Fin (m + 1)) → ℝ}
    (hq : ∀ e : Sym2 (Fin (m + 1)), ¬ e.IsDiag → 0 ≤ q e)
    {e : Sym2 (Fin m)} (he : ¬ e.IsDiag) : 0 ≤ kronReduceRate q e := by
  have hc : ∀ k : Fin m, 0 ≤ q s(Fin.last m, k.castSucc) := fun k ↦
    hq s(Fin.last m, k.castSucc) (by simpa using (Fin.castSucc_ne_last k).symm)
  induction e using Sym2.ind with
  | _ i j =>
    rw [kronReduceRate_mk]
    exact add_nonneg (hq _ (by simpa [Fin.castSucc_inj] using he))
      (mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun k _ ↦ hc k)) (mul_nonneg (hc i) (hc j)))

private lemma sum_sym2_fin_succ {m : ℕ} (F : Sym2 (Fin (m + 1)) → ℝ)
    (hdiag : F s(Fin.last m, Fin.last m) = 0) :
    ∑ e : Sym2 (Fin (m + 1)), F e =
      (∑ e : Sym2 (Fin m), F (e.map Fin.castSucc)) +
        ∑ i : Fin m, F s(Fin.last m, i.castSucc) := by
  let emb : Sym2 (Fin m) ↪ Sym2 (Fin (m + 1)) :=
    ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective m)⟩
  let starEmb : Fin m ↪ Sym2 (Fin (m + 1)) :=
    ⟨fun i ↦ s(Fin.last m, i.castSucc), fun i j h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Fin.castSucc_injective m h2
      · exact absurd h1.symm (Fin.castSucc_ne_last j)⟩
  have hpart : (Finset.univ : Finset (Sym2 (Fin (m + 1)))) =
      insert s(Fin.last m, Fin.last m) (Finset.univ.map emb ∪ Finset.univ.map starEmb) := by
    ext e; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      true_and, true_iff]
    induction e using Sym2.ind with
    | _ x y =>
      refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> refine Fin.lastCases ?_ (fun j ↦ ?_) y
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inl ⟨s(i, j), rfl⟩)
  have hdisj : Disjoint (Finset.univ.map emb) (Finset.univ.map starEmb) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨k, _, hk⟩ := Finset.mem_map.mp h2
    induction e using Sym2.ind with
    | _ i j =>
      rcases Sym2.eq_iff.mp hk with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h.symm
  have hnotmem : s(Fin.last m, Fin.last m) ∉ Finset.univ.map emb ∪ Finset.univ.map starEmb := by
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨fun e he ↦ ?_, fun k hk ↦ ?_⟩
    · induction e using Sym2.ind with
      | _ i j => rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Fin.castSucc_ne_last _ h
    · rcases Sym2.eq_iff.mp hk with ⟨_, h⟩ | ⟨_, h⟩ <;> exact Fin.castSucc_ne_last k h
  conv_lhs => rw [hpart]
  rw [Finset.sum_insert hnotmem, hdiag, zero_add, Finset.sum_union hdisj, Finset.sum_map,
    Finset.sum_map]; rfl

private lemma rwSpectralGap_nonpos_of_isolated_last {m : ℕ} (hm : 1 ≤ m)
    {q : Sym2 (Fin (m + 1)) → ℝ} (hc0 : ∀ i : Fin m, q s(Fin.last m, i.castSucc) = 0) :
    rwSpectralGap q ≤ 0 := by
  let g : EuclideanSpace ℂ (Fin (m + 1)) :=
    WithLp.toLp 2 (Fin.lastCases (m : ℂ) (fun _ ↦ (-1 : ℂ)))
  have hg_orth : inner ℂ (constOne (Fin (m + 1))) g = 0 := by
    rw [inner_constOne_eq_sum, Fin.sum_univ_castSucc]; simp [g, add_comm]
  have hg_norm : 0 < ‖g‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc, norm_neg, norm_one, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; positivity
  have hdir0 : (inner ℂ g (-rwGenerator q g)).re = 0 := by
    rw [re_inner_neg_rwGenerator_eq_sum_sym2]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      refine Fin.lastCases ?_ (fun i ↦ ?_) u <;> refine Fin.lastCases ?_ (fun j ↦ ?_) v
      · simp
      · rw [hc0 j, zero_mul]
      · rw [Sym2.eq_swap, hc0 i, zero_mul]
      · simp [g]
  have hle := markovSpectralGap_mul_norm_sq_le (rwGenerator q) hg_orth
  rw [← rwSpectralGap_def, hdir0] at hle; nlinarith

private lemma re_inner_eq_of_unit_eigenvector {Ω : Type*} [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} {f : EuclideanSpace ℂ Ω} {μ : ℝ}
    (hf : ‖f‖ = 1) (heig : (-A) f = (μ : ℂ) • f) : (inner ℂ f (-A f)).re = μ := by
  rw [show -A f = (-A) f from rfl, heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]; simp

/-- Schur-complement (Kron reduction) monotonicity of the random walk spectral gap:
eliminating vertex `Fin.last m` never decreases $\gamma^{\mathrm{RW}}$. -/
theorem rwSpectralGap_le_kronReduceRate {m : ℕ} (hm : 2 ≤ m)
    {q : Sym2 (Fin (m + 1)) → ℝ} (hq : ∀ e : Sym2 (Fin (m + 1)), ¬ e.IsDiag → 0 ≤ q e) :
    rwSpectralGap q ≤ rwSpectralGap (kronReduceRate q) := by
  set c : Fin m → ℝ := fun i ↦ q s(Fin.last m, i.castSucc)
  set C : ℝ := ∑ i : Fin m, c i
  have hc : ∀ i : Fin m, 0 ≤ c i := fun i ↦
    hq s(Fin.last m, i.castSucc) (by simpa using (Fin.castSucc_ne_last i).symm)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hc i) with hC0 | hC_pos
  · exact (rwSpectralGap_nonpos_of_isolated_last (by omega) fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc k).mp hC0.symm i (Finset.mem_univ i)).trans
      (rwSpectralGap_nonneg fun e he ↦ kronReduceRate_nonneg hq he)
  · have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
    obtain ⟨u, hu_norm, hu_orth, hu_eig⟩ := exists_unit_eigenvector_markovSpectralGap
      (isSymmetric_rwGenerator (kronReduceRate q)) (rwGenerator_constOne (kronReduceRate q))
    rw [← rwSpectralGap_def] at hu_eig
    have hu_sum : ∑ i : Fin m, u i = 0 := by simpa [inner_constOne_eq_sum] using hu_orth
    let a : ℂ := ((C⁻¹ : ℝ) : ℂ) * ∑ i : Fin m, (c i : ℂ) * u i
    let uExt : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 (Fin.lastCases a (fun i ↦ u i))
    let g : EuclideanSpace ℂ (Fin (m + 1)) :=
      uExt - ((a / ((m + 1 : ℕ) : ℂ)) • constOne (Fin (m + 1)))
    have hg_orth : inner ℂ (constOne (Fin (m + 1))) g = 0 := by
      rw [inner_constOne_eq_sum, Fin.sum_univ_castSucc]
      simp only [g, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, constOne_apply, mul_one,
        uExt, Fin.lastCases_castSucc, Fin.lastCases_last, Finset.sum_sub_distrib, hu_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
      have hm1 : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
      field_simp [hm1]; push_cast; ring
    have hg_norm : 1 ≤ ‖g‖ ^ 2 := by
      have huExt_sq : ‖uExt‖ ^ 2 = 1 + ‖a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        simp only [uExt, Fin.lastCases_castSucc, Fin.lastCases_last, ← EuclideanSpace.norm_sq_eq,
          hu_norm, one_pow]
      have hconst_sq : ‖constOne (Fin (m + 1))‖ ^ 2 = (m + 1 : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]; simp
      have hinner_uExt : inner ℂ (constOne (Fin (m + 1))) uExt = a := by
        rw [inner_constOne_eq_sum, Fin.sum_univ_castSucc]; simp [uExt, hu_sum]
      have hg_sq : ‖g‖ ^ 2 = ‖uExt‖ ^ 2 - ‖a‖ ^ 2 / (m + 1 : ℝ) := by
        have h := @norm_sub_sq ℂ _ _ _ _ uExt ((a / ((m + 1 : ℕ) : ℂ)) • constOne (Fin (m + 1)))
        rw [norm_smul, norm_div, Complex.norm_natCast, inner_smul_right, RCLike.re_to_complex,
          ← inner_conj_symm uExt (constOne (Fin (m + 1))), hinner_uExt] at h
        have hre : (a / ((m + 1 : ℕ) : ℂ) * (starRingEnd ℂ) a).re = ‖a‖ ^ 2 / (m + 1 : ℝ) := by
          rw [div_mul_eq_mul_div, mul_comm, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq,
            show ((m + 1 : ℕ) : ℂ) = (((m + 1 : ℝ)) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_div, Complex.ofReal_re]
        rw [hre, mul_pow, div_pow, hconst_sq] at h
        have hm1 : (0 : ℝ) < m + 1 := by positivity
        change ‖uExt - (a / ((m + 1 : ℕ) : ℂ)) • constOne (Fin (m + 1))‖ ^ 2 = _
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
        rw [hcast] at h; field_simp [hm1.ne'] at h ⊢; linarith
      rw [hg_sq, huExt_sq]
      linarith [div_le_self (sq_nonneg ‖a‖) (by linarith : (1 : ℝ) ≤ m + 1)]
    have hstar_var : ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 = C⁻¹ * ∑ e : Sym2 (Fin m),
        Sym2.lift ⟨fun i j ↦ c i * c j, fun _ _ ↦ mul_comm _ _⟩ e * sym2DiffNormSq u e := by
      have hdouble : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ‖u i - u j‖ ^ 2 =
          2 * C * ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 := by
        have hcsum : ∑ i : Fin m, (c i : ℂ) * (u i - a) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, a]
          rw [← Complex.ofReal_sum, show ∑ i : Fin m, c i = C from rfl,
            ← mul_assoc, mul_comm (C : ℂ) ((C⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul,
            inv_mul_cancel₀ hC_pos.ne', Complex.ofReal_one, one_mul, sub_self]
        have hcross : ∑ i : Fin m, ∑ j : Fin m,
            c i * c j * (inner ℂ (u i - a) (u j - a)).re = 0 := by
          have h0 : inner ℂ (∑ i : Fin m, (c i : ℂ) • (u i - a))
              (∑ j : Fin m, (c j : ℂ) • (u j - a)) = 0 := by
            simp only [smul_eq_mul, hcsum, inner_zero_left]
          have hre := congrArg Complex.re h0
          simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at hre
          simp_rw [Finset.mul_sum] at hre; rw [Finset.sum_comm] at hre
          rw [← hre]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hexp : ∀ i j : Fin m, ‖u i - u j‖ ^ 2 =
            ‖u i - a‖ ^ 2 + ‖u j - a‖ ^ 2 - 2 * (inner ℂ (u i - a) (u j - a)).re := fun i j ↦ by
          rw [show u i - u j = (u i - a) - (u j - a) by ring, @norm_sub_sq ℂ _ _ _ _,
            RCLike.re_to_complex]; ring
        simp_rw [hexp, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ‖u i - a‖ ^ 2 =
            C * ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show ∑ j : Fin m, c i * c j * ‖u i - a‖ ^ 2 =
            (∑ j : Fin m, c j) * (c i * ‖u i - a‖ ^ 2) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
        have h2 : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ‖u j - a‖ ^ 2 =
            C * ∑ j : Fin m, c j * ‖u j - a‖ ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ∑ i : Fin m, c i * c j * ‖u j - a‖ ^ 2 =
            (∑ i : Fin m, c i) * (c j * ‖u j - a‖ ^ 2) by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        have h3 : ∑ i : Fin m, ∑ j : Fin m,
            c i * c j * (2 * (inner ℂ (u i - a) (u j - a)).re) = 0 := by
          rw [show ∑ i : Fin m, ∑ j : Fin m, c i * c j * (2 * (inner ℂ (u i - a) (u j - a)).re) =
              2 * ∑ i : Fin m, ∑ j : Fin m, c i * c j * (inner ℂ (u i - a) (u j - a)).re by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hcross, mul_zero]
        rw [h1, h2, h3]; ring
      let F : Sym2 (Fin m) → ℝ := fun e ↦
        Sym2.lift ⟨fun i j ↦ c i * c j, fun _ _ ↦ mul_comm _ _⟩ e * sym2DiffNormSq u e
      have hsym2 : ∑ i : Fin m, ∑ j : Fin m, c i * c j * ‖u i - u j‖ ^ 2 =
          2 * ∑ e : Sym2 (Fin m), F e := by
        have hd := sum_prod_eq_two_mul_sum_sym2 (Finset.univ : Finset (Fin m))
          (fun e : Sym2 (Fin m) ↦ ¬ e.IsDiag) (fun x y hxy ↦ by simp [hxy]) (fun x ↦ by simp)
          F fun i ↦ by simp [F]
        refine (by simp [F] : _ = ∑ x : Fin m, ∑ y : Fin m, F s(x, y)).trans (hd.trans ?_)
        congr 1; refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
        have hdg : e.IsDiag := by simpa using he
        induction e using Sym2.ind with | _ i j => simp_all [F]
      have heq : C * ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 = ∑ e : Sym2 (Fin m), F e := by linarith
      rw [← heq, inv_mul_cancel_left₀ hC_pos.ne']
    have hdir_eq : (inner ℂ g (-rwGenerator q g)).re =
        (inner ℂ u (-rwGenerator (kronReduceRate q) u)).re := by
      have hshift : ∀ e : Sym2 (Fin (m + 1)), sym2DiffNormSq g e = sym2DiffNormSq uExt e :=
        fun e ↦ by induction e using Sym2.ind with | _ x y => simp [g, sub_sub_sub_cancel_right]
      rw [re_inner_neg_rwGenerator_eq_sum_sym2, re_inner_neg_rwGenerator_eq_sum_sym2]
      simp_rw [hshift]
      rw [sum_sym2_fin_succ (fun e ↦ q e * sym2DiffNormSq uExt e) (by simp)]
      have h1 : ∑ e : Sym2 (Fin m),
            q (e.map Fin.castSucc) * sym2DiffNormSq uExt (e.map Fin.castSucc) =
          ∑ e : Sym2 (Fin m), q (e.map Fin.castSucc) * sym2DiffNormSq u e :=
        Finset.sum_congr rfl fun e _ ↦ by
          induction e using Sym2.ind with | _ i j => simp [uExt]
      have h2 : ∑ i : Fin m, q s(Fin.last m, i.castSucc) *
            sym2DiffNormSq uExt s(Fin.last m, i.castSucc) =
          ∑ i : Fin m, c i * ‖u i - a‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp only [sym2DiffNormSq_mk, uExt, Fin.lastCases_last, Fin.lastCases_castSucc, c,
            norm_sub_rev]
      rw [h1, h2, hstar_var, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [kronReduceRate_def]; ring
    have hu_ray := re_inner_eq_of_unit_eigenvector hu_norm hu_eig
    have hle := markovSpectralGap_mul_norm_sq_le (rwGenerator q) hg_orth
    rw [← rwSpectralGap_def, hdir_eq, hu_ray] at hle
    have hnn : 0 ≤ rwSpectralGap q := rwSpectralGap_nonneg hq
    nlinarith

private lemma finset_univ_erase_last (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) = Finset.univ.map Fin.castSuccEmb := by
  ext x; refine Fin.lastCases (by simp [Fin.castSucc_ne_last])
    (fun i ↦ by simp [Fin.castSucc_ne_last]) x

private lemma satisfiesAldousCondition_fin :
    ∀ {n : ℕ} {q : Sym2 (Fin n) → ℝ},
      (∀ e : Sym2 (Fin n), ¬ e.IsDiag → 0 ≤ q e) → SatisfiesAldousCondition q
  | 0, _, _ => satisfiesAldousCondition_of_subsingleton _
  | 1, _, _ => satisfiesAldousCondition_of_subsingleton _
  | 2, q, _ => satisfiesAldousCondition_fin_two q
  | m + 3, q, hq => by
    rw [satisfiesAldousCondition_iff_le]
    have hnt_perm : Nontrivial (Equiv.Perm (Fin (m + 3))) :=
      ⟨⟨1, Equiv.swap 0 1, fun h ↦ by have h0 := Equiv.congr_fun h 0; simp at h0⟩⟩
    obtain ⟨f, hf_norm, hf_orth, hf_eig⟩ := exists_unit_eigenvector_markovSpectralGap
      (isSymmetric_ipGenerator q) (ipGenerator_constOne q)
    rw [← ipSpectralGap_def] at hf_eig
    by_cases hproj : ∃ k : Fin (m + 3), LinearMap.adjoint (permEvalLift k) f ≠ 0
    · obtain ⟨k, hk⟩ := hproj
      let g := LinearMap.adjoint (permEvalLift k) f
      have hg_orth : inner ℂ (constOne (Fin (m + 3))) g = 0 := by
        rw [LinearMap.adjoint_inner_right, permEvalLift_constOne, hf_orth]
      have hg_eig : (-rwGenerator q) g = (ipSpectralGap q : ℂ) • g := by
        change -(rwGenerator q (LinearMap.adjoint (permEvalLift k) f)) = _
        rw [← LinearMap.comp_apply, rwGenerator_comp_adjoint_permEvalLift, LinearMap.comp_apply,
          ← map_neg, show -ipGenerator q f = (-ipGenerator q) f from rfl, hf_eig, map_smul]
      have hle := markovSpectralGap_mul_norm_sq_le (rwGenerator q) hg_orth
      rw [← rwSpectralGap_def, show -rwGenerator q g = (-rwGenerator q) g from rfl,
        hg_eig, inner_smul_right, inner_self_eq_norm_sq_to_K] at hle
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re] at hle
      exact le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hk))
    · push Not at hproj
      let m' := m + 2
      set c : Fin m' → ℝ := fun i ↦ q s(Fin.last m', i.castSucc)
      set C : ℝ := ∑ i : Fin m', c i
      have hc : ∀ i : Fin m', 0 ≤ c i := fun i ↦
        hq s(Fin.last m', i.castSucc) (by simpa using (Fin.castSucc_ne_last i).symm)
      rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hc i) with hC0 | hC_pos
      · exact (rwSpectralGap_nonpos_of_isolated_last (by omega) fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hc k).mp hC0.symm i (Finset.mem_univ i)).trans
          (ipSpectralGap_nonneg hq)
      · let slice : Fin (m' + 1) → EuclideanSpace ℂ (Equiv.Perm (Fin m')) :=
          fun k ↦ WithLp.toLp 2 (fun τ ↦ f (permFiberEquiv m' (k, τ)))
        have hslice_orth : ∀ k : Fin (m' + 1),
            inner ℂ (constOne (Equiv.Perm (Fin m'))) (slice k) = 0 := fun k ↦ by
          rw [inner_constOne_eq_sum]
          have h0 : (LinearMap.adjoint (permEvalLift k) f) (Fin.last m') = 0 := by rw [hproj k]; rfl
          rw [adjoint_permEvalLift_apply] at h0; rw [← h0]
          refine Finset.sum_bij (fun τ _ ↦ permFiberEquiv m' (k, τ))
            (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Equiv.Perm.mul_apply]⟩)
            (fun _ _ _ _ heq ↦ congr_arg Prod.snd ((permFiberEquiv m').injective heq))
            (fun σ hσ ↦ ⟨((permFiberEquiv m').symm σ).2, Finset.mem_univ _, ?_⟩) (fun _ _ ↦ rfl)
          have hσk : σ⁻¹ (Fin.last m') = k := by
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact (Finset.mem_filter.mp hσ).2.symm
          calc permFiberEquiv m' (k, ((permFiberEquiv m').symm σ).2)
              = permFiberEquiv m' ((permFiberEquiv m').symm σ) := by
                congr 1; exact Prod.ext hσk.symm rfl
            _ = σ := (permFiberEquiv m').apply_symm_apply σ
        have hslice_norm : ∑ k : Fin (m' + 1), ‖slice k‖ ^ 2 = 1 := by
          simp_rw [EuclideanSpace.norm_sq_eq]
          change ∑ k : Fin (m' + 1), ∑ τ : Equiv.Perm (Fin m'),
            ‖f (permFiberEquiv m' (k, τ))‖ ^ 2 = 1
          rw [← Fintype.sum_prod_type', Equiv.sum_comp (permFiberEquiv m') (fun σ ↦ ‖f σ‖ ^ 2),
            ← EuclideanSpace.norm_sq_eq, hf_norm, one_pow]
        have hslice_dir : ∀ e : Sym2 (Fin m'),
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re =
              ∑ k : Fin (m' + 1),
                (inner ℂ (slice k) (-permLeftRegLap (sym2Swap e) (slice k))).re := by
          intro e; simp_rw [re_inner_neg_permLeftRegLap_eq_half_sum, ← Finset.mul_sum]; congr 1
          rw [← Equiv.sum_comp (permFiberEquiv m'), Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [show (sym2Swap (e.map Fin.castSucc))⁻¹ * permFiberEquiv m' (k, τ) =
            permFiberEquiv m' (k, (sym2Swap e)⁻¹ * τ) by
            rw [permFiberEquiv_apply, permFiberEquiv_apply, ← extendPermLast_sym2Swap,
              ← extendPermLast_inv, ← mul_assoc, ← extendPermLast_mul]]
        have hray : (inner ℂ f (-ipGenerator q f)).re = ipSpectralGap q :=
          re_inner_eq_of_unit_eigenvector hf_norm hf_eig
        let ρC : Equiv.Perm (Fin (m' + 1)) →*
            (EuclideanSpace ℂ (Equiv.Perm (Fin (m' + 1))) →ₗ[ℂ]
              EuclideanSpace ℂ (Equiv.Perm (Fin (m' + 1)))) :=
          ⟨⟨permLeftRegRep, permLeftRegRep_one⟩, permLeftRegRep_mul⟩
        have hswap_lap : ∀ u v : Fin (m' + 1),
            (inner ℂ f ((1 - ρC (Equiv.swap u v)) f)).re =
              (inner ℂ f (-permLeftRegLap (Equiv.swap u v) f)).re := fun u v ↦ by
          rw [show (1 - ρC (Equiv.swap u v)) f = -permLeftRegLap (Equiv.swap u v) f by
            ext σ; simp [permLeftRegLap_apply, ρC, Equiv.swap_inv]; ring]
        have hsym2_lap : ∀ e : Sym2 (Fin (m' + 1)),
            (inner ℂ f ((1 - ρC (sym2Swap e)) f)).re =
              (inner ℂ f (-permLeftRegLap (sym2Swap e) f)).re := fun e ↦ by
          induction e using Sym2.ind with | _ u v => rw [sym2Swap_mk, hswap_lap]
        let cExt : Fin (m' + 1) → ℝ := Fin.lastCases 0 c
        have hoct := octopusInequality_complex ρC inner_permLeftRegRep_eq (Fin.last m')
          (c := cExt) (fun x hx ↦ by
            refine Fin.lastCases (fun h ↦ absurd rfl h) (fun i _ ↦ ?_) x hx
            simpa [cExt] using hc i) f
        have hsum_cExt : ∑ x ∈ Finset.univ.erase (Fin.last m'), cExt x = C := by
          rw [finset_univ_erase_last, Finset.sum_map]; simp [cExt, C]
        have hstar_eq : ∑ x ∈ Finset.univ.erase (Fin.last m'),
              cExt x * (inner ℂ f ((1 - ρC (Equiv.swap (Fin.last m') x)) f)).re =
            ∑ i : Fin m', c i *
              (inner ℂ f (-permLeftRegLap (sym2Swap s(Fin.last m', i.castSucc)) f)).re := by
          rw [finset_univ_erase_last, Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [sym2Swap_mk, hswap_lap]; simp [cExt]
        have hpair_eq : ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin (m' + 1)) ↦
              ¬ e.IsDiag ∧ Fin.last m' ∉ e),
              Sym2.lift ⟨fun x y ↦ cExt x * cExt y, fun _ _ ↦ mul_comm _ _⟩ e *
                (inner ℂ f ((1 - ρC (sym2Swap e)) f)).re =
            ∑ e : Sym2 (Fin m'),
              Sym2.lift ⟨fun i j ↦ c i * c j, fun _ _ ↦ mul_comm _ _⟩ e *
                (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re := by
          symm
          rw [← Finset.sum_subset (Finset.filter_subset (fun e : Sym2 (Fin m') ↦ ¬ e.IsDiag) _)
            (fun e _ he ↦ by
              have hd : e.IsDiag := by simpa using he
              have hd' : (e.map Fin.castSucc).IsDiag := by
                induction e using Sym2.ind with | _ i j => simp_all
              simp [sym2Swap_of_isDiag hd'])]
          refine Finset.sum_bij (fun e _ ↦ e.map Fin.castSucc)
            (fun e he ↦ by
              induction e using Sym2.ind with
              | _ i j =>
                have hij : i ≠ j := by simpa using (Finset.mem_filter.mp he).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.castSucc_inj, hij],
                  by simp [Sym2.mem_iff, (Fin.castSucc_ne_last i).symm,
                    (Fin.castSucc_ne_last j).symm]⟩)
            (fun _ _ _ _ h ↦ Sym2.map.injective (Fin.castSucc_injective m') h)
            (fun e he ↦ by
              obtain ⟨_, hnd, hlast⟩ := Finset.mem_filter.mp he
              induction e using Sym2.ind with
              | _ x y =>
                have hx : x ≠ Fin.last m' := fun h ↦ hlast (by simp [h])
                have hy : y ≠ Fin.last m' := fun h ↦ hlast (by simp [h])
                let ix : Fin m' := ⟨x.val, Fin.val_lt_last hx⟩
                let iy : Fin m' := ⟨y.val, Fin.val_lt_last hy⟩
                refine ⟨s(ix, iy), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hd ↦ ?_⟩, ?_⟩
                · have hix : ix = iy := Sym2.mk_isDiag_iff.mp hd
                  have hxy : x = y := Fin.ext (congrArg (fun k : Fin m' ↦ k.val) hix)
                  exact hnd (by simp [hxy])
                · simp [Sym2.map_mk, show ix.castSucc = x from Fin.ext rfl,
                    show iy.castSucc = y from Fin.ext rfl])
            (fun e _ ↦ by induction e using Sym2.ind with | _ i j => rw [hsym2_lap]; simp [cExt])
        rw [hsum_cExt, hstar_eq, hpair_eq] at hoct
        have hstep_oct : ∑ e : Sym2 (Fin m'), kronReduceRate q e *
              (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re ≤
            ipSpectralGap q := by
          rw [← hray, re_inner_neg_ipGenerator_eq_sum_sym2,
            sum_sym2_fin_succ (fun e ↦ q e * (inner ℂ f (-permLeftRegLap (sym2Swap e) f)).re)
              (by rw [sym2Swap_of_isDiag (by simp : (s(Fin.last m', Fin.last m')).IsDiag)]; simp)]
          simp_rw [kronReduceRate_def, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          have hoct' : C⁻¹ * ∑ e : Sym2 (Fin m'),
                Sym2.lift ⟨fun i j ↦ c i * c j, fun _ _ ↦ mul_comm _ _⟩ e *
                  (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re ≤
              ∑ i : Fin m', c i *
                (inner ℂ f (-permLeftRegLap (sym2Swap s(Fin.last m', i.castSucc)) f)).re := by
            rw [inv_mul_le_iff₀ hC_pos]; exact hoct
          linarith
        have hstep_slice : ∑ k : Fin (m' + 1),
              (inner ℂ (slice k) (-ipGenerator (kronReduceRate q) (slice k))).re =
            ∑ e : Sym2 (Fin m'), kronReduceRate q e *
              (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re := by
          simp_rw [re_inner_neg_ipGenerator_eq_sum_sym2, hslice_dir, Finset.mul_sum]
          exact Finset.sum_comm
        have hstep_gap : ipSpectralGap (kronReduceRate q) ≤
            ∑ k : Fin (m' + 1),
              (inner ℂ (slice k) (-ipGenerator (kronReduceRate q) (slice k))).re := by
          calc ipSpectralGap (kronReduceRate q)
              = ipSpectralGap (kronReduceRate q) * ∑ k : Fin (m' + 1), ‖slice k‖ ^ 2 := by
                rw [hslice_norm, mul_one]
            _ = ∑ k : Fin (m' + 1), ipSpectralGap (kronReduceRate q) * ‖slice k‖ ^ 2 :=
                Finset.mul_sum _ _ _
            _ ≤ ∑ k : Fin (m' + 1),
                (inner ℂ (slice k) (-ipGenerator (kronReduceRate q) (slice k))).re :=
                Finset.sum_le_sum fun k _ ↦ by
                  rw [ipSpectralGap_def]
                  exact markovSpectralGap_mul_norm_sq_le (ipGenerator (kronReduceRate q))
                    (hslice_orth k)
        have hih : SatisfiesAldousCondition (kronReduceRate q) :=
          satisfiesAldousCondition_fin (fun e he ↦ kronReduceRate_nonneg hq he)
        have hmon := rwSpectralGap_le_kronReduceRate (by omega : 2 ≤ m') hq
        linarith [hih.symm]

/-- Caputo–Liggett–Richthammer (2010) proof of Aldous's spectral-gap conjecture: every
nonnegative symmetric pair-rate function on any finite vertex set satisfies Aldous's condition
$\gamma^{\mathrm{IP}}(q) = \gamma^{\mathrm{RW}}(q)$. -/
theorem satisfiesAldousCondition_of_nonneg {V : Type*} [Fintype V] {q : Sym2 V → ℝ}
    (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) : SatisfiesAldousCondition q := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  rw [← satisfiesAldousCondition_comap_equiv e q]
  exact satisfiesAldousCondition_fin fun p hp ↦
    hq (p.map e) (by induction p using Sym2.ind with | _ i j => simpa [e.injective.eq_iff] using hp)

/-- Caputo–Liggett–Richthammer (2010) spectral-gap identity: for all nonnegative symmetric pair
rates on a finite vertex set $V$, $\gamma^{\mathrm{IP}}(q) = \gamma^{\mathrm{RW}}(q)$. -/
theorem ipSpectralGap_eq_rwSpectralGap {V : Type*} [Fintype V] {q : Sym2 V → ℝ}
    (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) : ipSpectralGap q = rwSpectralGap q :=
  satisfiesAldousCondition_of_nonneg hq

/-- Representation-level spectral-gap lower bound: for any orthogonal representation $\rho$ of
$\mathfrak{S}_V$ on a real inner product space $E$ with no nonzero $\mathfrak{S}_V$-invariant
vectors, every $v \in E$ satisfies
\[
  \gamma^{\mathrm{RW}}(q) \, \|v\|^2 \le
  \sum_{\substack{e \in \mathrm{Sym}^2(V) \\ \neg e.\mathrm{IsDiag}}}
    q(e) \, \langle v, (1 - \rho(\tau_e)) v \rangle.
\] -/
theorem rwSpectralGap_mul_norm_sq_le_sum_sym2_rep {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : Equiv.Perm V →* (E →ₗ[ℝ] E))
    (hρ : ∀ σ x y, ⟪ρ σ x, ρ σ y⟫_ℝ = ⟪x, y⟫_ℝ)
    (hinv : ∀ x : E, (∀ σ : Equiv.Perm V, ρ σ x = x) → x = 0)
    {q : Sym2 V → ℝ} (hq : ∀ e : Sym2 V, ¬ e.IsDiag → 0 ≤ q e) (v : E) :
    rwSpectralGap q * ‖v‖ ^ 2 ≤
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        q e * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range fun σ : Equiv.Perm V ↦ ρ σ v)
  have _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let b := stdOrthonormalBasis ℝ S
  let F : Fin (Module.finrank ℝ S) → EuclideanSpace ℂ (Equiv.Perm V) := fun a ↦
    WithLp.toLp 2 (fun σ ↦ (⟪(b a : E), ρ σ⁻¹ v⟫_ℝ : ℂ))
  have hsum_zero : ∑ σ : Equiv.Perm V, ρ σ⁻¹ v = 0 := by
    refine hinv _ fun τ ↦ ?_; rw [map_sum]
    refine Finset.sum_bij (fun σ _ ↦ σ * τ⁻¹) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_right_cancel h) (fun σ _ ↦ ⟨σ * τ, Finset.mem_univ _, by simp⟩)
      (fun σ _ ↦ by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv])
  have hF_orth : ∀ a, inner ℂ (constOne (Equiv.Perm V)) (F a) = 0 := fun a ↦ by
    rw [inner_constOne_eq_sum]
    simp only [F, ← Complex.ofReal_sum, ← inner_sum, hsum_zero, inner_zero_right,
      Complex.ofReal_zero]
  have hmem_orbit : ∀ σ : Equiv.Perm V, ρ σ v ∈ S := fun σ ↦ Submodule.subset_span ⟨σ, rfl⟩
  have hnorm_sum : ∑ a, ‖F a‖ ^ 2 = (Fintype.card (Equiv.Perm V) : ℝ) * ‖v‖ ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq]; rw [Finset.sum_comm]
    have hpt : ∀ σ : Equiv.Perm V, ∑ a, ‖F a σ‖ ^ 2 = ‖v‖ ^ 2 := fun σ ↦ by
      let y : S := ⟨ρ σ⁻¹ v, hmem_orbit σ⁻¹⟩
      have hparseval := b.sum_sq_norm_inner_right y
      have hysq : ‖y‖ ^ 2 = ‖v‖ ^ 2 := by
        change ‖ρ σ⁻¹ v‖ ^ 2 = ‖v‖ ^ 2
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hρ]
      rw [hysq] at hparseval
      simpa only [F, Complex.norm_real, y, Submodule.coe_inner] using hparseval
    simp [hpt]
  have hdir_sum : ∀ e : Sym2 V,
      ∑ a, (inner ℂ (F a) (-permLeftRegLap (sym2Swap e) (F a))).re =
        (Fintype.card (Equiv.Perm V) : ℝ) * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ := fun e ↦ by
    simp_rw [re_inner_neg_permLeftRegLap_eq_half_sum, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have hpt : ∀ σ : Equiv.Perm V,
        ∑ a, ‖F a σ - F a ((sym2Swap e)⁻¹ * σ)‖ ^ 2 = 2 * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ :=
      fun σ ↦ by
      let y : S := ⟨ρ σ⁻¹ v - ρ (σ⁻¹ * sym2Swap e) v, S.sub_mem (hmem_orbit _) (hmem_orbit _)⟩
      have hparseval := b.sum_sq_norm_inner_right y
      have hysq : ‖y‖ ^ 2 = 2 * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ := by
        change ‖ρ σ⁻¹ v - ρ (σ⁻¹ * sym2Swap e) v‖ ^ 2 = _
        have hstep : ρ σ⁻¹ v - ρ (σ⁻¹ * sym2Swap e) v = ρ σ⁻¹ ((1 - ρ (sym2Swap e)) v) := by
          rw [map_mul, mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, map_sub]
        rw [hstep, ← real_inner_self_eq_norm_sq, hρ, real_inner_self_eq_norm_sq]
        induction e using Sym2.ind with
        | _ x z =>
          rw [sym2Swap_mk, inner_one_sub_swap_eq_half_norm_sq ρ hρ x z v, LinearMap.sub_apply,
            one_apply_eq_self]; ring
      rw [hysq] at hparseval
      refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hparseval
      simp only [F, ← Complex.ofReal_sub, Complex.norm_real, mul_inv_rev, sym2Swap_inv,
        y, Submodule.coe_inner, inner_sub_right]
    rw [Finset.sum_congr rfl fun σ _ ↦ hpt σ]; simp; ring
  have hcard_pos : (0 : ℝ) < Fintype.card (Equiv.Perm V) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_le : ∑ a, ipSpectralGap q * ‖F a‖ ^ 2 ≤
      ∑ a, (inner ℂ (F a) (-ipGenerator q (F a))).re :=
    Finset.sum_le_sum fun a _ ↦ by
      rw [ipSpectralGap_def]; exact markovSpectralGap_mul_norm_sq_le (ipGenerator q) (hF_orth a)
  rw [← Finset.mul_sum, hnorm_sum, ipSpectralGap_eq_rwSpectralGap hq] at hsum_le
  have hrhs_eq : ∑ a, (inner ℂ (F a) (-ipGenerator q (F a))).re =
      (Fintype.card (Equiv.Perm V) : ℝ) *
        ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
          q e * ⟪v, (1 - ρ (sym2Swap e)) v⟫_ℝ := by
    simp_rw [re_inner_neg_ipGenerator_eq_sum_sym2]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hdir_sum]
    rw [Finset.mul_sum, ← Finset.sum_subset
      (Finset.filter_subset (fun e : Sym2 V ↦ ¬ e.IsDiag) _) fun e _ he ↦ by
        have hd : e.IsDiag := by simpa using he
        simp [sym2Swap_of_isDiag hd]]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hrhs_eq] at hsum_le; nlinarith

end AldousConjecture

end ProbabilityTheory

namespace SimpleGraph

/-- Every finite simple graph is an Aldous graph ($\gamma^{\mathrm{IP}}(G) =
\gamma^{\mathrm{RW}}(G)$), resolving Aldous's spectral-gap conjecture for all finite graphs. -/
theorem isAldousGraph_all {V : Type*} [Fintype V] (G : SimpleGraph V) : G.IsAldousGraph :=
  ProbabilityTheory.satisfiesAldousCondition_of_nonneg fun e _ ↦ G.edgeRate_nonneg e

/-- Unweighted graph form of Caputo–Liggett–Richthammer: $\gamma^{\mathrm{IP}}(G) =
\gamma^{\mathrm{RW}}(G)$ for every finite simple graph $G$. -/
theorem ipSpectralGap_eq_rwSpectralGap {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.ipSpectralGap = G.rwSpectralGap :=
  G.isAldousGraph_all

end SimpleGraph

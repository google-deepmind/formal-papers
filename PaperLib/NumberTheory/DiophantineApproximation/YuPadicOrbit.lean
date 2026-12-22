/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicDeriv

/-!
# Translation-Orbit Distinctness for Yu's Multiplicity Estimate

This module proves that the prime translates `τ_s(P)` (`s : ℤ`) of a prime ideal
`P ⊂ YuCoordRing k Λ₀` over a characteristic-zero field `k` are pairwise distinct whenever:

1. **Additive case (`δ_X = 0`)**: `X mod P` is algebraic over the torus quotient field
   `κ_T = Frac(k[Λ₀] / (P ∩ k[Λ₀]))` (`translates_pairwise_ne_of_isAlgebraic_coordX`), proved via
   a self-contained confluent Vandermonde lemma (`confluent_vandermonde_eq_zero`).
2. **Multiplicative case (Case II)**: `e^c mod P` is algebraic over `k` for some `c ∈ Λ₀` whose
   character value `χ(c) ∈ kˣ` has infinite multiplicative order
   (`translates_pairwise_ne_of_isAlgebraic_coordExp`).
-/

@[expose] public section

open scoped Pointwise
open Polynomial

namespace NumberField.YuPadic

section OrbitDistinctness

variable {k : Type*} [Field k] [CharZero k] {n : ℕ} {Λ₀ : Submodule ℤ (Fin n → ℤ)}

omit [CharZero k] in
private theorem coordX_eq : (coordX : YuCoordRing k Λ₀) = Polynomial.X := rfl

omit [CharZero k] in
private theorem coordExp_eq (x : Λ₀) :
    (coordExp x : YuCoordRing k Λ₀) = Polynomial.C (AddMonoidAlgebra.single x (1 : k)) := rfl

/-- Confluent Vandermonde lemma: over a field `κ`, if `λ_i` are distinct
nonzero elements of a finite set `S` and `∑_{μ ∈ S} (A μ + n * B μ) * μ ^ n = 0` for all `n : ℕ`,
then `B μ = 0` for every `μ ∈ S`. -/
theorem confluent_vandermonde_eq_zero {κ : Type*} [Field κ]
    (S : Finset κ) (hS0 : ∀ μ ∈ S, μ ≠ 0) (A B : κ → κ)
    (hvan : ∀ n : ℕ, ∑ μ ∈ S, (A μ + (n : κ) * B μ) * μ ^ n = 0) :
    ∀ μ ∈ S, B μ = 0 := by
  classical
  induction S using Finset.induction_on generalizing A B with
  | empty => intro _ h; simp at h
  | @insert l₀ S' hnot ih =>
    have hl₀ : l₀ ≠ 0 := hS0 l₀ (Finset.mem_insert_self _ _)
    let Δ₁ : (ℕ → κ) → (ℕ → κ) := fun f n ↦ f (n + 1) - l₀ * f n
    have hstep1 : ∀ (μ a b : κ) (n : ℕ),
        Δ₁ (fun m ↦ (a + (m : κ) * b) * μ ^ m) n =
          ((a * (μ - l₀) + b * μ) + (n : κ) * (b * (μ - l₀))) * μ ^ n := by
      intro μ a b n
      dsimp only [Δ₁]
      push_cast
      rw [pow_succ]
      ring
    have hvan1 : ∀ n : ℕ, ∑ μ ∈ S',
        (((A μ * (μ - l₀) + B μ * μ) * (μ - l₀) + B μ * (μ - l₀) * μ) +
          (n : κ) * (B μ * (μ - l₀) * (μ - l₀))) * μ ^ n = 0 := by
      intro n
      have hΔ2 : Δ₁ (Δ₁ (fun m ↦ ∑ μ ∈ insert l₀ S', (A μ + (m : κ) * B μ) * μ ^ m)) n = 0 := by
        simp [Δ₁, hvan]
      have hlin : ∀ (g : κ → ℕ → κ) (m : ℕ),
          Δ₁ (fun m' ↦ ∑ μ ∈ insert l₀ S', g μ m') m = ∑ μ ∈ insert l₀ S', Δ₁ (g μ) m := by
        intro g m
        dsimp only [Δ₁]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have h1 : Δ₁ (fun m' ↦ ∑ μ ∈ insert l₀ S', (A μ + (m' : κ) * B μ) * μ ^ m') =
          fun m ↦ ∑ μ ∈ insert l₀ S', Δ₁ (fun m' ↦ (A μ + (m' : κ) * B μ) * μ ^ m') m :=
        funext fun m ↦ hlin (fun μ m' ↦ (A μ + (m' : κ) * B μ) * μ ^ m') m
      rw [h1, hlin] at hΔ2
      have hterm : ∀ μ ∈ insert l₀ S',
          Δ₁ (Δ₁ (fun m' ↦ (A μ + (m' : κ) * B μ) * μ ^ m')) n =
          (((A μ * (μ - l₀) + B μ * μ) * (μ - l₀) + B μ * (μ - l₀) * μ) +
            (n : κ) * (B μ * (μ - l₀) * (μ - l₀))) * μ ^ n := by
        intro μ _
        have h1' : Δ₁ (fun m' ↦ (A μ + (m' : κ) * B μ) * μ ^ m') =
            fun m : ℕ ↦ ((A μ * (μ - l₀) + B μ * μ) + (m : κ) * (B μ * (μ - l₀))) * μ ^ m :=
          funext (hstep1 μ (A μ) (B μ))
        rw [h1', hstep1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_insert hnot] at hΔ2
      simpa only [sub_self, mul_zero, zero_add, add_zero, zero_mul] using hΔ2
    have hB_S' : ∀ μ ∈ S', B μ = 0 := by
      intro μ hμ
      have h0 := ih (fun x hx ↦ hS0 x (Finset.mem_insert_of_mem hx)) _ _ hvan1 μ hμ
      have hne : μ - l₀ ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hnot (heq ▸ hμ))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hne)).resolve_right hne
    have hB_l₀ : B l₀ = 0 := by
      have hclean : ∀ n : ℕ,
          (A l₀ + (n : κ) * B l₀) * l₀ ^ n + ∑ μ ∈ S', A μ * μ ^ n = 0 := by
        intro n
        have h := hvan n
        rw [Finset.sum_insert hnot] at h
        rw [← h]
        congr 1
        refine Finset.sum_congr rfl fun μ hμ ↦ by rw [hB_S' μ hμ]; ring
      have helim : ∀ (T : Finset κ) (a b : κ) (c : κ → κ),
          l₀ ∉ T →
          (∀ n : ℕ, (a + (n : κ) * b) * l₀ ^ n + ∑ μ ∈ T, c μ * μ ^ n = 0) →
          b = 0 := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro a b _ _ h
          have h0 := h 0
          have h1 := h 1
          simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one, Finset.sum_empty] at h0
          simp only [Nat.cast_one, one_mul, pow_one, Finset.sum_empty, add_zero] at h1
          rw [h0, zero_add] at h1
          exact (mul_eq_zero.mp h1).resolve_right hl₀
        | @insert μ₀ T' hμ₀ ihT =>
          intro a b c hlT h
          have hne : l₀ - μ₀ ≠ 0 :=
            sub_ne_zero.mpr (fun heq ↦ hlT (heq ▸ Finset.mem_insert_self _ _))
          have hstep : ∀ n : ℕ,
              ((a * (l₀ - μ₀) + b * l₀) + (n : κ) * (b * (l₀ - μ₀))) * l₀ ^ n +
                ∑ μ ∈ T', (c μ * (μ - μ₀)) * μ ^ n = 0 := by
            intro n
            have hn1 := h (n + 1)
            have hn0 := h n
            have hsub : ((a + ((n + 1 : ℕ) : κ) * b) * l₀ ^ (n + 1) +
                ∑ μ ∈ insert μ₀ T', c μ * μ ^ (n + 1)) -
                μ₀ * ((a + (n : κ) * b) * l₀ ^ n +
                ∑ μ ∈ insert μ₀ T', c μ * μ ^ n) = 0 := by rw [hn1, hn0]; ring
            rw [Finset.sum_insert hμ₀, Finset.sum_insert hμ₀] at hsub
            rw [← hsub, mul_add, mul_add, Finset.mul_sum]
            push_cast
            have hsum_diff : (∑ μ ∈ T', c μ * μ ^ (n + 1)) - ∑ μ ∈ T', μ₀ * (c μ * μ ^ n) =
                ∑ μ ∈ T', c μ * (μ - μ₀) * μ ^ n := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun μ _ ↦ by rw [pow_succ]; ring
            rw [pow_succ, pow_succ]
            linear_combination -hsum_diff
          have hb0 := ihT (a * (l₀ - μ₀) + b * l₀) (b * (l₀ - μ₀)) (fun μ ↦ c μ * (μ - μ₀))
            (fun hmem ↦ hlT (Finset.mem_insert_of_mem hmem)) hstep
          exact (mul_eq_zero.mp hb0).resolve_right hne
      exact helim S' (A l₀) (B l₀) A hnot hclean
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμ'
    · exact hB_l₀
    · exact hB_S' μ hμ'

omit [CharZero k] in
private theorem translate_fix_pow {P : Ideal (YuCoordRing k Λ₀)}
    (χ : Multiplicative Λ₀ →* kˣ) {s₁ s₂ : ℤ}
    (heq : P.map (coordTranslate χ s₁).toRingHom = P.map (coordTranslate χ s₂).toRingHom) :
    ∀ j : ℕ, P.map (coordTranslate χ ((j : ℤ) * (s₁ - s₂))).toRingHom = P := by
  set m : ℤ := s₁ - s₂
  have hfix : P.map (coordTranslate χ m).toRingHom = P := by
    have h := congrArg (Ideal.map (coordTranslate χ (-s₂)).toRingHom) heq
    simp only [Ideal.map_map] at h
    have hcomp1 : ((coordTranslate χ (-s₂)).toRingHom.comp (coordTranslate χ s₁).toRingHom) =
        (coordTranslate χ m).toRingHom := by
      have htr := coordTranslate_trans χ s₁ (-s₂)
      have hsub : s₁ + -s₂ = m := (sub_eq_add_neg s₁ s₂).symm
      rw [hsub] at htr
      exact congrArg (fun e ↦ e.toRingEquiv.toRingHom) htr
    have hcomp2 : ((coordTranslate χ (-s₂)).toRingHom.comp (coordTranslate χ s₂).toRingHom) =
        RingHom.id _ := by
      have htr := coordTranslate_trans χ s₂ (-s₂)
      rw [add_neg_cancel, coordTranslate_zero] at htr
      exact congrArg (fun e ↦ e.toRingEquiv.toRingHom) htr
    rw [hcomp1, hcomp2, Ideal.map_id] at h
    exact h
  intro j
  induction j with
  | zero => simp [coordTranslate_zero]
  | succ j ih =>
    have hadd : ((j + 1 : ℕ) : ℤ) * m = (j : ℤ) * m + m := by push_cast; ring
    rw [hadd, ← coordTranslate_trans χ ((j : ℤ) * m) m]
    change P.map ((coordTranslate χ m).toRingHom.comp
      (coordTranslate χ ((j : ℤ) * m)).toRingHom) = P
    rw [← Ideal.map_map, ih, hfix]

/-- **Orbit distinctness (Case `δ_X = 0`)**: if `X mod P` is algebraic over the torus subfield
`κ_T = Frac(k[Λ₀] / (P ∩ k[Λ₀]))`, then all translates `τ_s(P)` (`s : ℤ`) are pairwise distinct. -/
theorem translates_pairwise_ne_of_isAlgebraic_coordX {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime]
    (χ : Multiplicative Λ₀ →* kˣ)
    (halgX : ∃ F ∈ P, 1 ≤ F.natDegree ∧ Polynomial.C F.leadingCoeff ∉ P) :
    ∀ s₁ s₂ : ℤ, s₁ ≠ s₂ →
      P.map (coordTranslate χ s₁).toRingHom ≠ P.map (coordTranslate χ s₂).toRingHom := by
  classical
  intro s₁ s₂ hne heq
  set m : ℤ := s₁ - s₂
  have hm0 : m ≠ 0 := sub_ne_zero.mpr hne
  have hfix_pow : ∀ j : ℕ, P.map (coordTranslate χ ((j : ℤ) * m)).toRingHom = P :=
    translate_fix_pow χ heq
  let S_deg : Set ℕ := { d | 1 ≤ d ∧ ∃ F ∈ P, F.natDegree = d ∧ Polynomial.C F.leadingCoeff ∉ P }
  have hS_ne : S_deg.Nonempty := by
    rcases halgX with ⟨F, hFP, hdeg, hlead⟩
    exact ⟨F.natDegree, hdeg, F, hFP, rfl, hlead⟩
  set d := Nat.find hS_ne
  obtain ⟨hd1, F, hFP, hFdeg, hFlead⟩ := Nat.find_spec hS_ne
  have hmin : ∀ G ∈ P, G.natDegree < d → ∀ j, Polynomial.C (G.coeff j) ∈ P := by
    intro G hGP hGlt
    suffices h : ∀ deg : ℕ, ∀ H ∈ P, H.natDegree < d → H.natDegree ≤ deg →
        ∀ j, Polynomial.C (H.coeff j) ∈ P from h G.natDegree G hGP hGlt le_rfl
    intro deg
    induction deg with
    | zero =>
      intro H hHP _ hH0 j
      by_cases hj : j = 0
      · subst hj
        have : Polynomial.C (H.coeff 0) = H := (Polynomial.eq_C_of_natDegree_eq_zero
          (Nat.eq_zero_of_le_zero hH0)).symm
        rwa [this]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact P.zero_mem
    | succ deg ih =>
      intro H hHP hHlt hHle
      by_cases hHlead : Polynomial.C H.leadingCoeff ∈ P
      · set H' := H - Polynomial.monomial H.natDegree H.leadingCoeff
        have hH'P : H' ∈ P := P.sub_mem hHP (by
          rw [← Polynomial.C_mul_X_pow_eq_monomial]
          exact P.mul_mem_right _ hHlead)
        have hH'bounds : H'.natDegree < d ∧ H'.natDegree ≤ deg := by
          by_cases hH0 : H.natDegree = 0
          · have hH'0 : H' = 0 := by
              simp only [H', Polynomial.leadingCoeff, hH0, Polynomial.monomial_zero_left]
              exact sub_eq_zero.mpr (Polynomial.eq_C_of_natDegree_eq_zero hH0)
            rw [hH'0, Polynomial.natDegree_zero]
            exact ⟨by omega, Nat.zero_le _⟩
          · have hlt : H'.natDegree < H.natDegree := by
              by_cases hH'0 : H' = 0
              · rw [hH'0, Polynomial.natDegree_zero]; omega
              · refine (Polynomial.natDegree_lt_iff_degree_lt hH'0).mpr ?_
                have hHne : H ≠ 0 := fun h0 ↦ by simp [h0] at hH0
                have hdeg_lt := Polynomial.degree_sub_lt_left
                  (by rw [Polynomial.degree_monomial _ (Polynomial.leadingCoeff_ne_zero.mpr hHne),
                    Polynomial.degree_eq_natDegree hHne])
                  hHne (by simp [Polynomial.leadingCoeff_monomial])
                rwa [Polynomial.degree_eq_natDegree hHne] at hdeg_lt
            exact ⟨lt_trans hlt hHlt, by omega⟩
        intro j
        by_cases hj : j = H.natDegree
        · rwa [hj]
        · have hcj : H'.coeff j = H.coeff j := by
            change (H - Polynomial.monomial H.natDegree H.leadingCoeff).coeff j = H.coeff j
            rw [Polynomial.coeff_sub, Polynomial.coeff_monomial]
            simp [Ne.symm hj]
          rw [← hcj]
          exact ih H' hH'P hH'bounds.1 hH'bounds.2 j
      · have hHdeg0 : H.natDegree = 0 := by
          by_contra hne0
          have hge := Nat.find_min' hS_ne ⟨Nat.pos_of_ne_zero hne0, H, hHP, rfl, hHlead⟩
          omega
        intro j
        by_cases hj : j = 0
        · subst hj
          have : Polynomial.C (H.coeff 0) = H := (Polynomial.eq_C_of_natDegree_eq_zero hHdeg0).symm
          rwa [this]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]; exact P.zero_mem
  let τ : ℤ → (YuCoordRing k Λ₀ ≃ₐ[k] YuCoordRing k Λ₀) := coordTranslate χ
  let σ : ℤ → (AddMonoidAlgebra k Λ₀ →ₐ[k] AddMonoidAlgebra k Λ₀) := fun t ↦
    AddMonoidAlgebra.lift k (AddMonoidAlgebra k Λ₀) Λ₀
      { toFun := fun x ↦ ((χ x ^ t : kˣ) : k) • AddMonoidAlgebra.single (Multiplicative.toAdd x) 1
        map_one' := by simp [← AddMonoidAlgebra.one_def]
        map_mul' := fun x y ↦ by
          simp only [map_mul, mul_zpow, Units.val_mul, toAdd_mul, Algebra.mul_smul_comm, smul_smul,
            AddMonoidAlgebra.single_mul_single, one_mul, mul_comm] }
  have hC_smul : ∀ (c : k) (q : AddMonoidAlgebra k Λ₀),
      Polynomial.C (c • q) = c • Polynomial.C q := fun c q ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
  have hτ_C : ∀ (t : ℤ) (p : AddMonoidAlgebra k Λ₀),
      τ t (Polynomial.C p) = Polynomial.C (σ t p) := by
    intro t p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p₁ p₂ h1 h2 => simp [map_add, h1, h2]
    | single x c =>
      have hsc : AddMonoidAlgebra.single x c = c • AddMonoidAlgebra.single x (1 : k) := by
        rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, hC_smul, map_smul, map_smul, hC_smul]
      congr 1
      change τ t (coordExp x) = _
      rw [coordTranslate_coordExp]
      have hσs : σ t (AddMonoidAlgebra.single x (1 : k)) =
          ((χ (Multiplicative.ofAdd x) ^ t : kˣ) : k) • AddMonoidAlgebra.single x (1 : k) := by
        simp [σ, AddMonoidAlgebra.lift_single]
      rw [hσs, hC_smul, coordExp_eq]
  have hτ_coeff : ∀ (t : ℤ) (G : YuCoordRing k Λ₀),
      τ t G = ∑ j ∈ Finset.range (G.natDegree + 1),
        Polynomial.C (σ t (G.coeff j)) * (coordX + algebraMap k _ (t : k)) ^ j := by
    intro t G
    conv_lhs => rw [G.as_sum_range]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hτ_C]
    change Polynomial.C (σ t (G.coeff j)) * (coordTranslate χ t coordX) ^ j = _
    rw [coordTranslate_coordX]
  set ad := F.coeff d
  set ad1 := F.coeff (d - 1)
  have hdegX_le : ∀ t : ℤ, (coordX + algebraMap k (YuCoordRing k Λ₀) (t : k)).natDegree ≤ 1 := by
    intro t
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp [coordX_eq]
    · simp
  have hτF_deg : ∀ n : ℕ, (τ ((n : ℤ) * m) F).natDegree ≤ d := by
    intro n
    rw [hτ_coeff, hFdeg]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hjle : j ≤ d := by have := Finset.mem_range.mp hj; omega
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left j (hdegX_le _)).trans (by omega))
  have hτF_coeff_d : ∀ n : ℕ, (τ ((n : ℤ) * m) F).coeff d = σ ((n : ℤ) * m) ad := by
    intro n
    rw [hτ_coeff, hFdeg, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
      · simp [coordX_eq, ad]
      · intro j hj hne
        have hjlt : j < d := by have := Finset.mem_range.mp hj; omega
        rw [← map_pow, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          Polynomial.coeff_mul_natCast, AddMonoidAlgebra.coeff_smul_apply, coordX_eq,
          Polynomial.coeff_X_pow]
        simp only [hjlt.ne', ↓reduceIte, smul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
    · intro j hj hne
      have hjlt : j < d := by have := Finset.mem_range.mp hj; omega
      rw [Polynomial.coeff_C_mul]
      have h0 : ((coordX + algebraMap k (YuCoordRing k Λ₀)
          (((n : ℤ) * m : ℤ) : k)) ^ j).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Polynomial.natDegree_pow_le
          (lt_of_le_of_lt (Nat.mul_le_mul_left j (hdegX_le _)) (by omega)))
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  have hτF_coeff_d1 : ∀ n : ℕ,
      (τ ((n : ℤ) * m) F).coeff (d - 1) =
        σ ((n : ℤ) * m) ad1 + ((d : k) * ((n : ℤ) * m : k)) • σ ((n : ℤ) * m) ad := by
    intro n
    rw [hτ_coeff, hFdeg, Polynomial.finsetSum_coeff]
    have hsplit : Finset.range (d + 1) = insert d (insert (d - 1) (Finset.range (d - 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    have hlow : ∑ j ∈ Finset.range (d - 1),
        (Polynomial.C (σ ((n : ℤ) * m) (F.coeff j)) *
          (coordX + algebraMap k (YuCoordRing k Λ₀)
            (((n : ℤ) * m : ℤ) : k)) ^ j).coeff (d - 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j < d - 1 := Finset.mem_range.mp hj
      rw [Polynomial.coeff_C_mul]
      have h0 : ((coordX + algebraMap k (YuCoordRing k Λ₀)
          (((n : ℤ) * m : ℤ) : k)) ^ j).coeff (d - 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt Polynomial.natDegree_pow_le
          (lt_of_le_of_lt (Nat.mul_le_mul_left j (hdegX_le _)) (by omega)))
      rw [h0, mul_zero]
    rw [hlow, add_zero]
    have hterm_d1 : (Polynomial.C (σ ((n : ℤ) * m) ad1) *
        (coordX + algebraMap k (YuCoordRing k Λ₀)
          (((n : ℤ) * m : ℤ) : k)) ^ (d - 1)).coeff (d - 1) =
        σ ((n : ℤ) * m) ad1 := by
      rw [Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single (d - 1)]
      · simp [coordX_eq]
      · intro j hj hne
        have hjlt : j < d - 1 := by have := Finset.mem_range.mp hj; omega
        rw [← map_pow, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          Polynomial.coeff_mul_natCast, AddMonoidAlgebra.coeff_smul_apply, coordX_eq,
          Polynomial.coeff_X_pow]
        simp only [hjlt.ne', ↓reduceIte, smul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    have hterm_d : (Polynomial.C (σ ((n : ℤ) * m) ad) *
        (coordX + algebraMap k (YuCoordRing k Λ₀)
          (((n : ℤ) * m : ℤ) : k)) ^ d).coeff (d - 1) =
        ((d : k) * ((n : ℤ) * m : k)) • σ ((n : ℤ) * m) ad := by
      rw [Polynomial.coeff_C_mul, add_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single (d - 1)]
      · have hsub1 : d - (d - 1) = 1 := by omega
        have hch : d.choose (d - 1) = d := by
          rw [← Nat.choose_symm (Nat.sub_le d 1), hsub1, Nat.choose_one_right]
        rw [hsub1, pow_one, hch, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          Polynomial.coeff_mul_natCast, AddMonoidAlgebra.coeff_smul_apply, coordX_eq,
          Polynomial.coeff_X_pow_self, Algebra.smul_def, Algebra.smul_def, mul_one]
        simp only [map_mul, map_natCast, map_intCast, Int.cast_mul, Int.cast_natCast]
        ring
      · intro j hj hne
        rw [← map_pow, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          Polynomial.coeff_mul_natCast, AddMonoidAlgebra.coeff_smul_apply, coordX_eq,
          Polynomial.coeff_X_pow]
        simp only [Ne.symm hne, ↓reduceIte, smul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hterm_d, hterm_d1, add_comm]
  have hrel : ∀ n : ℕ,
      Polynomial.C (σ ((n : ℤ) * m) ad * ad1 - ad * σ ((n : ℤ) * m) ad1 -
        ((d : k) * ((n : ℤ) * m : k)) • (ad * σ ((n : ℤ) * m) ad)) ∈ P := by
    intro n
    set Gn : YuCoordRing k Λ₀ :=
      Polynomial.C (σ ((n : ℤ) * m) ad) * F - Polynomial.C ad * τ ((n : ℤ) * m) F
    have hGnP : Gn ∈ P := by
      refine P.sub_mem (P.mul_mem_left _ hFP) (P.mul_mem_left _ ?_)
      rw [← hfix_pow n]
      exact Ideal.mem_map_of_mem _ hFP
    have hGn_deg : Gn.natDegree < d := by
      by_cases hGn0 : Gn = 0
      · rw [hGn0, Polynomial.natDegree_zero]; omega
      · refine (Polynomial.natDegree_lt_iff_degree_lt hGn0).mpr ?_
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro j hj
        by_cases hjd : j = d
        · subst hjd
          simp only [Gn, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hτF_coeff_d, ad]
          ring
        · have hjgt : d < j := by omega
          have h1 : F.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have h2 : (τ ((n : ℤ) * m) F).coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hτF_deg n) hjgt)
          simp [Gn, h1, h2]
    have hcoeff := hmin Gn hGnP hGn_deg (d - 1)
    have hGn_d1 : Gn.coeff (d - 1) =
        σ ((n : ℤ) * m) ad * ad1 - ad * σ ((n : ℤ) * m) ad1 -
          ((d : k) * ((n : ℤ) * m : k)) • (ad * σ ((n : ℤ) * m) ad) := by
      simp only [Gn, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hτF_coeff_d1, ad1]
      rw [mul_add, Algebra.mul_smul_comm]
      abel
    rwa [hGn_d1] at hcoeff
  let κ := P.ResidueField
  let π : YuCoordRing k Λ₀ →+* κ :=
    (algebraMap (YuCoordRing k Λ₀ ⧸ P) κ).comp (Ideal.Quotient.mk P)
  have _ : CharZero κ := by
    have hinj : Function.Injective (algebraMap k κ) := (algebraMap k κ).injective
    exact ⟨fun a b hab ↦ Nat.cast_injective (R := k) (hinj (by simpa [map_natCast] using hab))⟩
  let eig : Λ₀ → κ := fun x ↦ algebraMap k κ ((χ (Multiplicative.ofAdd x) ^ m : kˣ) : k)
  have hσ_decomp : ∀ (p : AddMonoidAlgebra k Λ₀) (n : ℕ),
      π (Polynomial.C (σ ((n : ℤ) * m) p)) =
        ∑ x ∈ p.coeff.support, (algebraMap k κ (p.coeff x) * π (coordExp x)) * (eig x) ^ n := by
    intro p n
    have hp_sum : p = ∑ x ∈ p.coeff.support,
        p.coeff x • AddMonoidAlgebra.single x (1 : k) := by
      have h1 : ∀ (s : Finset Λ₀) (f : Λ₀ → AddMonoidAlgebra k Λ₀) (x : Λ₀),
          (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := fun s f x ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
            add_apply, ih]
      ext x
      rw [h1]
      have h2 : ∑ i ∈ p.coeff.support, (p.coeff i • AddMonoidAlgebra.single i (1 : k)).coeff x =
          ∑ i ∈ p.coeff.support, if x = i then p.coeff i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, smul_apply,
          smul_eq_mul, Finsupp.single_apply]
        split_ifs <;> simp
      rw [h2, Finset.sum_ite_eq p.coeff.support x]
      split_ifs with hx
      · rfl
      · exact Finsupp.notMem_support_iff.mp hx
    conv_lhs => rw [hp_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_smul, hC_smul, Algebra.smul_def, map_mul]
    have hσx : Polynomial.C (σ ((n : ℤ) * m) (AddMonoidAlgebra.single x 1)) =
        ((χ (Multiplicative.ofAdd x) ^ ((n : ℤ) * m) : kˣ) : k) • coordExp x := by
      rw [← hτ_C, show Polynomial.C (AddMonoidAlgebra.single x (1 : k)) = coordExp x from rfl,
        coordTranslate_coordExp]
    rw [hσx, Algebra.smul_def, map_mul]
    have hpow : algebraMap k κ ((χ (Multiplicative.ofAdd x) ^ ((n : ℤ) * m) : kˣ) : k) =
        (eig x) ^ n := by
      dsimp only [eig]
      rw [mul_comm (n : ℤ) m, zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
    change algebraMap k κ (p.coeff x) * (algebraMap k κ _ * π (coordExp x)) = _
    rw [hpow]; ring
  set S : Finset κ := (ad.coeff.support ∪ ad1.coeff.support).image eig
  have hS0 : ∀ μ ∈ S, μ ≠ 0 := by
    intro μ hμ
    rcases Finset.mem_image.mp hμ with ⟨x, _, rfl⟩
    exact (map_ne_zero (algebraMap k κ)).mpr (Units.ne_zero _)
  let piece : AddMonoidAlgebra k Λ₀ → κ → κ := fun p μ ↦
    ∑ x ∈ p.coeff.support.filter (fun x ↦ eig x = μ), algebraMap k κ (p.coeff x) * π (coordExp x)
  have hsum_piece : ∀ (p : AddMonoidAlgebra k Λ₀)
      (hp : p.coeff.support ⊆ ad.coeff.support ∪ ad1.coeff.support) (n : ℕ),
      π (Polynomial.C (σ ((n : ℤ) * m) p)) = ∑ μ ∈ S, piece p μ * μ ^ n := by
    intro p hp n
    rw [hσ_decomp p n]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := p.coeff.support) (t := S) (g := eig)
      (fun x hx ↦ Finset.mem_image_of_mem eig (hp hx))
      (fun x ↦ (algebraMap k κ (p.coeff x) * π (coordExp x)) * (eig x) ^ n)
    rw [← hfib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [piece, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [(Finset.mem_filter.mp hx).2]
  set c₀ : κ := algebraMap k κ ((d : k) * (m : k))
  have hc₀_ne : c₀ ≠ 0 := by
    refine (map_ne_zero (algebraMap k κ)).mpr (mul_ne_zero ?_ ?_)
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact Int.cast_ne_zero.mpr hm0
  let A_fn : κ → κ := fun μ ↦
    piece ad μ * π (Polynomial.C ad1) - π (Polynomial.C ad) * piece ad1 μ
  let B_fn : κ → κ := fun μ ↦ -(c₀ * π (Polynomial.C ad) * piece ad μ)
  have hvan_all : ∀ n : ℕ, ∑ μ ∈ S, (A_fn μ + (n : κ) * B_fn μ) * μ ^ n = 0 := by
    intro n
    have h0 : π (Polynomial.C (σ ((n : ℤ) * m) ad * ad1 - ad * σ ((n : ℤ) * m) ad1 -
        ((d : k) * ((n : ℤ) * m : k)) • (ad * σ ((n : ℤ) * m) ad))) = 0 := by
      simp only [π, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hrel n), map_zero]
    have hπC : ∀ c : k, π (Polynomial.C (algebraMap k (AddMonoidAlgebra k Λ₀) c)) =
        algebraMap k κ c := fun _ ↦ rfl
    simp only [map_sub, map_mul, Algebra.smul_def, hπC] at h0
    rw [hsum_piece ad Finset.subset_union_left n,
      hsum_piece ad1 Finset.subset_union_right n] at h0
    have hsm : algebraMap k κ (d : k) *
        (algebraMap k κ ((n : ℤ) : k) * algebraMap k κ (m : k)) = (n : κ) * c₀ := by
      simp only [c₀, map_mul, map_natCast, map_intCast, Int.cast_natCast]; ring
    rw [← h0]
    simp only [A_fn, B_fn, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hsm]; ring
  have hB0 := confluent_vandermonde_eq_zero S hS0 A_fn B_fn hvan_all
  have had_ne : π (Polynomial.C ad) ≠ 0 := by
    intro h0
    have hmem : Polynomial.C ad ∈ P :=
      Ideal.Quotient.eq_zero_iff_mem.mp
        ((map_eq_zero_iff _ (IsFractionRing.injective _ κ)).mp h0)
    exact hFlead (by simpa [ad, Polynomial.leadingCoeff, hFdeg] using hmem)
  have hpiece0 : ∀ μ ∈ S, piece ad μ = 0 := fun μ hμ ↦ by
    have h := hB0 μ hμ
    simp only [B_fn, neg_eq_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc₀_ne had_ne)
  have had_eq0 : π (Polynomial.C ad) = 0 := by
    have h := hsum_piece ad Finset.subset_union_left 0
    have hσ0 : σ 0 ad = ad := by
      have h1 := hτ_C 0 ad
      change coordTranslate χ 0 (Polynomial.C ad) = Polynomial.C (σ 0 ad) at h1
      rw [coordTranslate_zero] at h1
      exact Polynomial.C_injective h1.symm
    simp only [Nat.cast_zero, zero_mul, hσ0, pow_zero, mul_one] at h
    rw [h]
    exact Finset.sum_eq_zero hpiece0
  exact had_ne had_eq0

omit [CharZero k] in
/-- **Orbit distinctness (Case II)**: if `e^c mod P` is algebraic over `k` and `χ(c)` has infinite
multiplicative order, then all translates `τ_s(P)` (`s : ℤ`) are pairwise distinct. -/
theorem translates_pairwise_ne_of_isAlgebraic_coordExp {P : Ideal (YuCoordRing k Λ₀)} [P.IsPrime]
    (χ : Multiplicative Λ₀ →* kˣ) {c : Λ₀}
    (hχ_inf : ∀ m : ℤ, m ≠ 0 → χ (Multiplicative.ofAdd c) ^ m ≠ 1)
    (halg : IsAlgebraic k
      (algebraMap (YuCoordRing k Λ₀ ⧸ P) P.ResidueField (Ideal.Quotient.mk P (coordExp c)))) :
    ∀ s₁ s₂ : ℤ, s₁ ≠ s₂ →
      P.map (coordTranslate χ s₁).toRingHom ≠ P.map (coordTranslate χ s₂).toRingHom := by
  classical
  intro s₁ s₂ hne heq
  set m : ℤ := s₁ - s₂
  have hm0 : m ≠ 0 := sub_ne_zero.mpr hne
  have hfix_pow : ∀ j : ℕ, P.map (coordTranslate χ ((j : ℤ) * m)).toRingHom = P :=
    translate_fix_pow χ heq
  let κ := P.ResidueField
  let π : YuCoordRing k Λ₀ →ₐ[k] κ :=
    (IsScalarTower.toAlgHom k (YuCoordRing k Λ₀ ⧸ P) κ).comp (Ideal.Quotient.mkₐ k P)
  rcases halg with ⟨f, hf0, hfeval⟩
  have hf_memP : Polynomial.aeval (coordExp c : YuCoordRing k Λ₀) f ∈ P := by
    have h0 : π (Polynomial.aeval (coordExp c : YuCoordRing k Λ₀) f) = 0 := by
      rw [← Polynomial.aeval_algHom_apply]
      exact hfeval
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      ((map_eq_zero_iff _ (IsFractionRing.injective _ κ)).mp h0)
  set μ : kˣ := χ (Multiplicative.ofAdd c) ^ m
  have hroot : ∀ j : ℕ, (f.map (algebraMap k κ)).IsRoot
      (algebraMap k κ ((μ ^ j : kˣ) : k) * π (coordExp c)) := by
    intro j
    have hmem : coordTranslate χ ((j : ℤ) * m) (Polynomial.aeval (coordExp c) f) ∈ P := by
      rw [← hfix_pow j]
      exact Ideal.mem_map_of_mem _ hf_memP
    rw [← Polynomial.aeval_algHom_apply, coordTranslate_coordExp] at hmem
    have h0 : π (Polynomial.aeval (((χ (Multiplicative.ofAdd c) ^ ((j : ℤ) * m) : kˣ) : k) •
        coordExp c) f) = 0 := by
      simp only [π, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
    rw [← Polynomial.aeval_algHom_apply, map_smul, Algebra.smul_def] at h0
    have hpow : (χ (Multiplicative.ofAdd c) ^ ((j : ℤ) * m) : kˣ) = μ ^ j := by
      dsimp only [μ]
      rw [mul_comm (j : ℤ) m, zpow_mul, zpow_natCast]
    rw [hpow, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h0
    exact h0
  have hπc_ne : π (coordExp c) ≠ 0 := by
    have h1 : π (coordExp c) * π (coordExp (-c)) = 1 := by
      rw [← map_mul, coordExp_mul_neg, map_one]
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  have hinj : Function.Injective (fun j : ℕ ↦
      algebraMap k κ ((μ ^ j : kˣ) : k) * π (coordExp c)) := by
    intro j₁ j₂ h
    have h1 := mul_right_cancel₀ hπc_ne h
    have h2 : ((μ ^ j₁ : kˣ) : k) = ((μ ^ j₂ : kˣ) : k) := (algebraMap k κ).injective h1
    have h3 : μ ^ (j₁ : ℤ) = μ ^ (j₂ : ℤ) := Units.ext (by simpa using h2)
    have h4 : χ (Multiplicative.ofAdd c) ^ (((j₁ : ℤ) - (j₂ : ℤ)) * m) = 1 := by
      have hsub : μ ^ ((j₁ : ℤ) - (j₂ : ℤ)) = 1 := by rw [zpow_sub, h3, mul_inv_cancel]
      rw [mul_comm _ m, zpow_mul]
      exact hsub
    by_contra hne_j
    have hne_z : ((j₁ : ℤ) - (j₂ : ℤ)) * m ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne_j)) hm0
    exact hχ_inf _ hne_z h4
  have hf_map_ne : f.map (algebraMap k κ) ≠ 0 := fun h ↦
    hf0 (Polynomial.map_injective _ (algebraMap k κ).injective (by simpa using h))
  have hcard_le : ∀ N : ℕ, N ≤ (f.map (algebraMap k κ)).natDegree := by
    intro N
    have hsub : (Finset.range N).image (fun j : ℕ ↦
        algebraMap k κ ((μ ^ j : kˣ) : k) * π (coordExp c)) ⊆
        (f.map (algebraMap k κ)).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_map_ne]
      exact hroot j
    calc N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image (fun j : ℕ ↦
            algebraMap k κ ((μ ^ j : kˣ) : k) * π (coordExp c))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (f.map (algebraMap k κ)).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (f.map (algebraMap k κ)).roots.card := Multiset.toFinset_card_le _
      _ ≤ (f.map (algebraMap k κ)).natDegree := Polynomial.card_roots' _
  exact Nat.not_succ_le_self _ (hcard_le ((f.map (algebraMap k κ)).natDegree + 1))

end OrbitDistinctness

end NumberField.YuPadic

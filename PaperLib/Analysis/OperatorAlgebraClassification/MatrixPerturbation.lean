module

public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixEmbedding

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.InnerProductSpace.Modulus
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Glimm Matrix-Unit Perturbation

This module proves:
1. Polar partial isometry between equal-dimension projections
   (`exists_polar_partialIsometry_between`).
2. Glimm's unitary perturbation theorem (`exists_unitary_conj_matrixUnits_into`) aligning
   approximate matrix-unit inclusions in a Type $\mathrm{II}_1$ factor.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal Matrix

namespace VonNeumannAlgebra

section AbstractGlimmPerturbation

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private def blockDiagSet {r m : ℕ} (hr : 0 < r) : Finset (Fin (r * m)) :=
  Finset.univ.image (fun t : Fin m ↦ finProdFinEquiv (⟨0, hr⟩, t))

private lemma blockDiagSet_card {r m : ℕ} (hr : 0 < r) :
    (blockDiagSet (m := m) hr).card = m := by
  dsimp only [blockDiagSet]
  rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by
    have := finProdFinEquiv.injective h
    exact congrArg Prod.snd this), Finset.card_univ, Fintype.card_fin]

private def blockShift {r m : ℕ} (hr : 0 < r) (a : Fin r) :
    Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
  Matrix.of fun p q ↦
    if (finProdFinEquiv.symm p).1 = a ∧ (finProdFinEquiv.symm q).1 = ⟨0, hr⟩ ∧
        (finProdFinEquiv.symm p).2 = (finProdFinEquiv.symm q).2 then 1 else 0

private lemma blockShift_conjTranspose_mul {r m : ℕ} (hr : 0 < r) (a b : Fin r) :
    (blockShift (m := m) hr a)ᴴ * blockShift hr b =
      if a = b then
        Matrix.diagonal (fun k ↦ if k ∈ blockDiagSet hr then (1 : ℂ) else 0)
      else 0 := by
  ext p q
  rw [Matrix.mul_apply]
  rcases hp : finProdFinEquiv.symm p with ⟨p1, p2⟩
  rcases hq : finProdFinEquiv.symm q with ⟨q1, q2⟩
  have hsum : ∑ k : Fin (r * m),
        (blockShift hr a)ᴴ p k * blockShift hr b k q =
      if a = b ∧ p1 = ⟨0, hr⟩ ∧ p = q then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single (finProdFinEquiv (a, p2))]
    · simp only [Matrix.conjTranspose_apply, blockShift, Matrix.of_apply,
        Equiv.symm_apply_apply, hp, hq, true_and]
      by_cases h1 : p1 = ⟨0, hr⟩
      · by_cases hab : a = b
        · subst hab
          by_cases hpq : p = q
          · subst hpq; rw [hp] at hq; rcases Prod.mk.inj hq with ⟨rfl, rfl⟩; simp [h1]
          · have hneq : ¬ (q1 = ⟨0, hr⟩ ∧ p2 = q2) := by
              rintro ⟨hq1, h2⟩
              exact hpq (finProdFinEquiv.symm.injective (by rw [hp, hq, h1, hq1, h2]))
            simp [h1, hpq, hneq]
        · simp [hab, h1]
      · simp [h1]
    · intro k _ hk
      rcases hk' : finProdFinEquiv.symm k with ⟨k1, k2⟩
      simp only [Matrix.conjTranspose_apply, blockShift, Matrix.of_apply, hp, hk']
      have hne : ¬ (k1 = a ∧ k2 = p2) := by
        rintro ⟨rfl, rfl⟩
        apply hk
        apply finProdFinEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hk']
      by_cases hka : k1 = a
      · have hk2 : k2 ≠ p2 := fun h2 ↦ hne ⟨hka, h2⟩
        simp [hka, hk2]
      · simp [hka]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, true_and, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have hiff : p ∈ blockDiagSet hr ↔ p1 = ⟨0, hr⟩ := by
        dsimp only [blockDiagSet]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, rfl⟩
          rw [Equiv.symm_apply_apply] at hp
          exact (Prod.mk.inj hp).1.symm
        · intro h1; refine ⟨p2, ?_⟩
          apply finProdFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply, hp, h1]
      by_cases h1 : p1 = ⟨0, hr⟩
      · simp [h1, hiff.mpr h1]
      · simp [h1, mt hiff.mp h1]
    · simp [hpq]
  · simp [hab]

private lemma blockShift_mul_conjTranspose {r m : ℕ} (hr : 0 < r) (a b : Fin r) :
    blockShift (m := m) hr a * (blockShift hr b)ᴴ =
      ∑ t : Fin m, Matrix.single (finProdFinEquiv (a, t)) (finProdFinEquiv (b, t)) 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.sum_apply]
  rcases hp : finProdFinEquiv.symm p with ⟨p1, p2⟩
  rcases hq : finProdFinEquiv.symm q with ⟨q1, q2⟩
  have hL : ∑ k : Fin (r * m), blockShift hr a p k * (blockShift hr b)ᴴ k q =
      if p1 = a ∧ q1 = b ∧ p2 = q2 then (1 : ℂ) else 0 := by
    rw [Finset.sum_eq_single (finProdFinEquiv (⟨0, hr⟩, p2))]
    · simp only [Matrix.conjTranspose_apply, blockShift, Matrix.of_apply,
        Equiv.symm_apply_apply, hp, hq, true_and]
      by_cases hpa : p1 = a
      · by_cases hqb : q1 = b
        · by_cases h2 : p2 = q2
          · simp [hpa, hqb, h2]
          · have h2' : q2 ≠ p2 := Ne.symm h2
            simp [hpa, hqb, h2, h2']
        · simp [hpa, hqb]
      · simp [hpa]
    · intro k _ hk
      rcases hk' : finProdFinEquiv.symm k with ⟨k1, k2⟩
      simp only [Matrix.conjTranspose_apply, blockShift, Matrix.of_apply, hp, hk']
      have hne : ¬ (k1 = ⟨0, hr⟩ ∧ p2 = k2) := by
        rintro ⟨h1, h2⟩
        apply hk
        apply finProdFinEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hk']
        exact Prod.ext h1 h2.symm
      by_cases hk0 : k1 = ⟨0, hr⟩
      · have hk2 : p2 ≠ k2 := fun h2 ↦ hne ⟨hk0, h2⟩
        simp [hk0, hk2]
      · simp [hk0]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL]
  rw [Finset.sum_eq_single p2]
  · simp only [Matrix.single_apply]
    have hp_iff : finProdFinEquiv (a, p2) = p ↔ p1 = a := by
      constructor
      · intro h; have h' := congrArg finProdFinEquiv.symm h
        rw [Equiv.symm_apply_apply, hp] at h'
        exact (Prod.mk.inj h').1.symm
      · intro h; apply finProdFinEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hp, h]
    have hq_iff : finProdFinEquiv (b, p2) = q ↔ q1 = b ∧ p2 = q2 := by
      constructor
      · intro h; have h' := congrArg finProdFinEquiv.symm h
        rw [Equiv.symm_apply_apply, hq] at h'
        rcases Prod.mk.inj h' with ⟨h1, h2⟩
        exact ⟨h1.symm, h2⟩
      · rintro ⟨h1, h2⟩; apply finProdFinEquiv.symm.injective
        rw [Equiv.symm_apply_apply, hq, h1, h2]
    by_cases hpa : p1 = a
    · by_cases hqb : q1 = b ∧ p2 = q2
      · have h1 := hp_iff.mpr hpa; have h2 := hq_iff.mpr hqb
        rw [h1, h2]; simp [hpa, hqb.1, hqb.2]
      · simp [hpa, hqb, mt hq_iff.mp hqb]
    · simp [hpa, mt hp_iff.mp hpa]
  · intro t _ ht
    simp only [Matrix.single_apply]
    have hne : finProdFinEquiv (a, t) ≠ p := fun h ↦
      ht (by
        have h' := congrArg finProdFinEquiv.symm h
        rw [Equiv.symm_apply_apply, hp] at h'
        exact (Prod.mk.inj h').2)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_blockShift_mul_conjTranspose {r m : ℕ} (hr : 0 < r) :
    ∑ a : Fin r, blockShift (m := m) hr a * (blockShift hr a)ᴴ = 1 := by
  ext p q
  rw [Matrix.sum_apply, Matrix.one_apply]
  let p' := finProdFinEquiv.symm p
  let q' := finProdFinEquiv.symm q
  rw [Finset.sum_eq_single p'.1]
  · rw [blockShift_mul_conjTranspose, Matrix.sum_apply, Finset.sum_eq_single p'.2]
    · simp only [Matrix.single_apply]
      have hp : finProdFinEquiv (p'.1, p'.2) = p := finProdFinEquiv.apply_symm_apply p
      simp only [hp, true_and]
    · intro t _ ht
      simp only [Matrix.single_apply]
      have hne : finProdFinEquiv (p'.1, t) ≠ p := fun h ↦
        ht (by have := congrArg (Prod.snd ∘ finProdFinEquiv.symm) h; simpa [p'] using this)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    rw [blockShift_mul_conjTranspose, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    simp only [Matrix.single_apply]
    have hne : finProdFinEquiv (a, t) ≠ p := fun h ↦
      ha (by have := congrArg (Prod.fst ∘ finProdFinEquiv.symm) h; simpa [p'] using this)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block-orthogonality identity for `Y = ∑ a, Y_blk a * Q₀ * (S a)ᴴ`. -/
private lemma glimm_block_hs_eq {r m : ℕ} (hr : 0 < r)
    (Q₀ : Matrix.unitaryGroup (Fin (r * m)) ℂ)
    (Y_blk : Fin r → Matrix (Fin (r * m)) (Fin (r * m)) ℂ)
    (hY_proj : ∀ a : Fin r, Y_blk a *
      (Q₀.val * Matrix.diagonal (fun k ↦ if k ∈ blockDiagSet hr then (1 : ℂ) else 0) * Q₀.valᴴ) =
      Y_blk a) :
    let D₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
      Matrix.diagonal (fun k ↦ if k ∈ blockDiagSet hr then (1 : ℂ) else 0)
    let P₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ := Q₀.val * D₀ * Q₀.valᴴ
    let Y : Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
      ∑ a : Fin r, Y_blk a * Q₀.val * (blockShift hr a)ᴴ
    (((Yᴴ * Y - 1)ᴴ * (Yᴴ * Y - 1)).trace).re =
      ∑ a : Fin r, ∑ b : Fin r,
        ((((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0)ᴴ *
          ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0)).trace).re := by
  intro D₀ P₀ Y
  have hD₀_sa : D₀ᴴ = D₀ := by
    dsimp only [D₀]; rw [Matrix.diagonal_conjTranspose]; congr 1; ext k
    dsimp only [Pi.star_apply]; split_ifs <;> simp
  have hD₀_sq : D₀ * D₀ = D₀ := by
    dsimp only [D₀]; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; split_ifs <;> simp
  have hP₀_sa : P₀ᴴ = P₀ := by
    dsimp only [P₀]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD₀_sa, Matrix.mul_assoc]
  have hP₀_sq : P₀ * P₀ = P₀ := by
    dsimp only [P₀]
    calc Q₀.val * D₀ * Q₀.valᴴ * (Q₀.val * D₀ * Q₀.valᴴ)
        = Q₀.val * D₀ * (Q₀.valᴴ * Q₀.val) * D₀ * Q₀.valᴴ := by simp only [Matrix.mul_assoc]
      _ = Q₀.val * (D₀ * D₀) * Q₀.valᴴ := by
          rw [show Q₀.valᴴ = star Q₀.val from rfl, Unitary.coe_star_mul_self]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Q₀.val * D₀ * Q₀.valᴴ := by rw [hD₀_sq]
  let C : Fin r → Fin r → Matrix (Fin (r * m)) (Fin (r * m)) ℂ := fun a b ↦
    Q₀.valᴴ * ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0) * Q₀.val
  have hC_sup : ∀ a b, D₀ * C a b * D₀ = C a b := fun a b ↦ by
    have hL : P₀ * ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0) * P₀ =
        (Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0 := by
      have hYa : P₀ * (Y_blk a)ᴴ = (Y_blk a)ᴴ := by
        have h := congrArg Matrix.conjTranspose (hY_proj a)
        rwa [Matrix.conjTranspose_mul, hP₀_sa] at h
      rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P₀, hYa, Matrix.mul_assoc, hY_proj b]
      split_ifs with hab
      · rw [hP₀_sq, hP₀_sq]
      · simp
    calc D₀ * C a b * D₀
        = Q₀.valᴴ * (P₀ * ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0) * P₀) * Q₀.val := by
          dsimp only [C, P₀]
          have h1 : Q₀.valᴴ * Q₀.val = 1 := Unitary.coe_star_mul_self Q₀
          calc D₀ * (Q₀.valᴴ * ((Y_blk a)ᴴ * Y_blk b - if a = b then Q₀.val * D₀ * Q₀.valᴴ else 0) *
                Q₀.val) * D₀
              = (Q₀.valᴴ * Q₀.val) * D₀ * Q₀.valᴴ *
                  ((Y_blk a)ᴴ * Y_blk b - if a = b then Q₀.val * D₀ * Q₀.valᴴ else 0) *
                  Q₀.val * D₀ * (Q₀.valᴴ * Q₀.val) := by
                rw [h1, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Q₀.valᴴ * (Q₀.val * D₀ * Q₀.valᴴ *
                  ((Y_blk a)ᴴ * Y_blk b - if a = b then Q₀.val * D₀ * Q₀.valᴴ else 0) *
                  (Q₀.val * D₀ * Q₀.valᴴ)) * Q₀.val := by simp only [Matrix.mul_assoc]
      _ = C a b := by rw [hL]
  have hY_diff : Yᴴ * Y - 1 = ∑ a : Fin r, ∑ b : Fin r,
      blockShift hr a * C a b * (blockShift hr b)ᴴ := by
    have hYstar : Yᴴ = ∑ a : Fin r, blockShift hr a * Q₀.valᴴ * (Y_blk a)ᴴ := by
      dsimp only [Y]
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have h1_sum : (1 : Matrix (Fin (r * m)) (Fin (r * m)) ℂ) =
        ∑ a : Fin r, ∑ b : Fin r,
          blockShift hr a * (Q₀.valᴴ * (if a =
              b then P₀ else 0) * Q₀.val) * (blockShift hr b)ᴴ := by
      rw [← sum_blockShift_mul_conjTranspose hr]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, P₀]
        have h1 : Q₀.valᴴ * Q₀.val = 1 := Unitary.coe_star_mul_self Q₀
        have hQ : Q₀.valᴴ * (Q₀.val * D₀ * Q₀.valᴴ) * Q₀.val = D₀ := by
          calc Q₀.valᴴ * (Q₀.val * D₀ * Q₀.valᴴ) * Q₀.val
              = (Q₀.valᴴ * Q₀.val) * D₀ * (Q₀.valᴴ * Q₀.val) := by simp only [Matrix.mul_assoc]
            _ = D₀ := by rw [h1, Matrix.one_mul, Matrix.mul_one]
        rw [hQ]
        have hSD : blockShift hr a * D₀ = blockShift hr a := by
          ext p q
          rw [Matrix.mul_diagonal]
          simp only [blockShift, Matrix.of_apply, blockDiagSet, Finset.mem_image,
            Finset.mem_univ, true_and]
          split_ifs with h1 h2
          · simp
          · exfalso; apply h2
            refine ⟨(finProdFinEquiv.symm q).2, ?_⟩
            apply finProdFinEquiv.symm.injective
            rw [Equiv.symm_apply_apply]; exact Prod.ext h1.2.1.symm rfl
          · simp
          · simp
        rw [hSD]
      · intro b _ hba; simp [Ne.symm hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    calc Yᴴ * Y - 1
        = (∑ a : Fin r, ∑ b : Fin r,
            blockShift hr a * (Q₀.valᴴ * ((Y_blk a)ᴴ * Y_blk b) * Q₀.val) * (blockShift hr b)ᴴ) -
          ∑ a : Fin r, ∑ b : Fin r,
            blockShift hr a * (Q₀.valᴴ * (if a = b then P₀ else 0) * Q₀.val) *
              (blockShift hr b)ᴴ := by
          conv_rhs => rw [← h1_sum]
          congr 1
          rw [hYstar]; dsimp only [Y]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          dsimp only [C]
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
  rw [hY_diff]
  have htr : ((∑ a : Fin r, ∑ b : Fin r, blockShift hr a * C a b * (blockShift hr b)ᴴ)ᴴ *
        (∑ a : Fin r, ∑ b : Fin r, blockShift hr a * C a b * (blockShift hr b)ᴴ)).trace =
      ∑ a : Fin r, ∑ b : Fin r, ((C a b)ᴴ * C a b).trace := by
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single a]
    · rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single b]
      · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have hDa : (blockShift hr a)ᴴ * blockShift hr a = D₀ := by
          rw [blockShift_conjTranspose_mul]; simp only [↓reduceIte]; rfl
        have hDb : (blockShift hr b)ᴴ * blockShift hr b = D₀ := by
          rw [blockShift_conjTranspose_mul]; simp only [↓reduceIte]; rfl
        have hCD0 : C a b * D₀ = C a b := by
          calc C a b * D₀ = (D₀ * C a b * D₀) * D₀ := by rw [hC_sup a b]
            _ = D₀ * C a b * (D₀ * D₀) := by simp only [Matrix.mul_assoc]
            _ = C a b := by rw [hD₀_sq, hC_sup a b]
        have hD0C : D₀ * C a b = C a b := by
          calc D₀ * C a b = D₀ * (D₀ * C a b * D₀) := by rw [hC_sup a b]
            _ = (D₀ * D₀) * C a b * D₀ := by simp only [Matrix.mul_assoc]
            _ = C a b := by rw [hD₀_sq, hC_sup a b]
        have hD0Cstar : D₀ * (C a b)ᴴ = (C a b)ᴴ := by
          have h := congrArg Matrix.conjTranspose hCD0
          rwa [Matrix.conjTranspose_mul, hD₀_sa] at h
        calc (blockShift hr b * ((C a b)ᴴ * (blockShift hr a)ᴴ) *
              (blockShift hr a * C a b * (blockShift hr b)ᴴ)).trace
            = (blockShift hr b * (C a b)ᴴ * ((blockShift hr a)ᴴ * blockShift hr a) *
                C a b * (blockShift hr b)ᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = ((blockShift hr b)ᴴ * blockShift hr b * (C a b)ᴴ * (D₀ * C a b)).trace := by
              rw [hDa, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
          _ = ((C a b)ᴴ * C a b).trace := by
              rw [hDb, hD0C, hD0Cstar]
      · intro b' _ hbb'
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        calc (blockShift hr b * ((C a b)ᴴ * (blockShift hr a)ᴴ) *
              (blockShift hr a * C a b' * (blockShift hr b')ᴴ)).trace
            = ((blockShift hr b * ((C a b)ᴴ * (blockShift hr a)ᴴ) *
                (blockShift hr a * C a b')) * (blockShift hr b')ᴴ).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((blockShift hr b')ᴴ * (blockShift hr b * ((C a b)ᴴ * (blockShift hr a)ᴴ) *
                (blockShift hr a * C a b'))).trace := by rw [Matrix.trace_mul_comm]
          _ = (((blockShift hr b')ᴴ * blockShift hr b) * ((C a b)ᴴ * (blockShift hr a)ᴴ *
                (blockShift hr a * C a b'))).trace := by simp only [Matrix.mul_assoc]
          _ = (0 : ℂ) := by rw [blockShift_conjTranspose_mul]; simp [hbb']
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro a' _ haa'
      rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_eq_zero fun b' _ ↦ ?_
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (blockShift hr b * ((C a b)ᴴ * (blockShift hr a)ᴴ) *
            (blockShift hr a' * C a' b' * (blockShift hr b')ᴴ)).trace
          = (blockShift hr b * (C a b)ᴴ * ((blockShift hr a)ᴴ * blockShift hr a') *
              (C a' b' * (blockShift hr b')ᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (0 : ℂ) := by rw [blockShift_conjTranspose_mul]; simp [Ne.symm haa']
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hconj := matrix_hs_conj_unitary (star Q₀) ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0)
  simpa [C, Matrix.star_eq_conjTranspose] using hconj

/-- Step 1 of abstract Glimm perturbation: construct a unitary `Q₀` whose rank-`m` projection
`P₀ = Q₀ * D₀ * Q₀ᴴ` approximates `f a₀ a₀` within `10 * c` in `‖·‖₂`. -/
private lemma glimm_step_proj_abstract {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (hτ1 : τ one = 1)
    (hml : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖)
    (hmr : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖τ.toGNS a‖ * ‖b‖)
    (hstar : ∀ a : A, ‖τ.toGNS (star a)‖ = ‖τ.toGNS a‖)
    (hτ_le : ∀ a : A, ‖τ a‖ ≤ ‖τ.toGNS a‖)
    {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {f : Fin r → Fin r → A}
    (hf_star : ∀ a b, star (f a b) = f b a)
    (hf_mul : ∀ a b c d, f a b * f c d = if b = c then f a d else 0)
    (hf_sum : ∑ a : Fin r, f a a = one)
    {E : Fin (r * m) → Fin (r * m) → A}
    (hE_star : ∀ p q, star (E p q) = E q p)
    (hE_mul : ∀ p q s t, E p q * E s t = if q = s then E p t else 0)
    (hE_sum : ∑ p : Fin (r * m), E p p = one)
    (hcond_norm : ∀ x : A, ‖condExpMatrix E τ x‖ ≤ ‖x‖)
    {c : ℝ} (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (happrox : ∀ a : Fin r, ∃ B : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
      ‖τ.toGNS (f a ⟨0, hr⟩ - matrixUnitsMap E B)‖ < c ^ 2) :
    let D₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
      Matrix.diagonal (fun k ↦ if k ∈ blockDiagSet hr then (1 : ℂ) else 0)
    ∃ Q₀ : Matrix.unitaryGroup (Fin (r * m)) ℂ,
      let P₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ := Q₀.val * D₀ * Q₀.valᴴ
      P₀ * P₀ = P₀ ∧ P₀ᴴ = P₀ ∧
      ‖τ.toGNS (matrixUnitsMap E P₀ - f ⟨0, hr⟩ ⟨0, hr⟩)‖ < 10 * c := by
  intro D₀
  have hN_pos : 0 < r * m := Nat.mul_pos hr hm
  let a₀ : Fin r := ⟨0, hr⟩
  set δ : ℝ := c ^ 2
  have hδ_le_c : δ ≤ c := by nlinarith
  let φ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ → A := matrixUnitsMap E
  have hφ_mul : ∀ B C, φ (B * C) = φ B * φ C := matrixUnitsMap_mul hE_mul
  have hφ_star : ∀ B, φ Bᴴ = star (φ B) := matrixUnitsMap_star hE_star
  have hφ_add : ∀ B C, φ (B + C) = φ B + φ C := matrixUnitsMap_add E
  have hφ_sub : ∀ B C, φ (B - C) = φ B - φ C := matrixUnitsMap_sub E
  have hφ_smul : ∀ (z : ℂ) B, φ (z • B) = z • φ B := matrixUnitsMap_smul E
  have hφ_norm_sq : ∀ B,
      ‖τ.toGNS (φ B)‖ ^ 2 = ((r * m : ℕ) : ℝ)⁻¹ * ((Bᴴ * B).trace).re :=
    norm_toGNS_matrixUnitsMap_sq hN_pos hτ_comm hτ1 hE_star hE_mul hE_sum
  have hφ_tau : ∀ B, τ (φ B) = (((r * m : ℕ) : ℂ)⁻¹) * B.trace :=
    tau_matrixUnitsMap hN_pos hτ_comm hτ1 hE_mul hE_sum
  have hf_norm : ∀ a b : Fin r, ‖f a b‖ ≤ 1 := fun a b ↦ by
    apply norm_le_one_of_partialIsometry
    rw [hf_star, hf_mul b a a b]; simp only [↓reduceIte]
    rw [hf_mul b b b b]; simp only [↓reduceIte]
  let X0 : Matrix (Fin (r * m)) (Fin (r * m)) ℂ := condExpMatrixCoeff E τ (f a₀ a₀)
  have hX0_norm : ‖φ X0‖ ≤ 1 := (hcond_norm (f a₀ a₀)).trans (hf_norm a₀ a₀)
  have hX0_approx : ‖τ.toGNS (φ X0 - f a₀ a₀)‖ < δ := by
    obtain ⟨B, hB⟩ := happrox a₀
    have h1 := norm_toGNS_sub_condExp_le hN_pos hτ_comm hτ1 hE_star hE_mul hE_sum (f a₀ a₀) B
    have h2 : ‖τ.toGNS (φ X0 - f a₀ a₀)‖ = ‖τ.toGNS (f a₀ a₀ - condExpMatrix E τ (f a₀ a₀))‖ := by
      have hneg : φ X0 - f a₀ a₀ = -(f a₀ a₀ - condExpMatrix E τ (f a₀ a₀)) := by
        change condExpMatrix E τ (f a₀ a₀) - f a₀ a₀ = -(f a₀ a₀ - condExpMatrix E τ (f a₀ a₀))
        abel
      rw [hneg, map_neg, norm_neg]
    rw [h2]; exact h1.trans_lt hB
  let H₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ := ((2⁻¹ : ℝ) : ℂ) • (X0 + X0ᴴ)
  have hH₀_herm : H₀.IsHermitian := by
    dsimp only [Matrix.IsHermitian, H₀]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      Complex.star_def, Complex.conj_ofReal, add_comm]
  have hH₀_norm : ‖φ H₀‖ ≤ 1 := by
    dsimp only [H₀]
    rw [hφ_smul, hφ_add, hφ_star, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_add_le (φ X0) (star (φ X0))
    rw [norm_star] at h1
    linarith [hX0_norm]
  have hH₀_approx : ‖τ.toGNS (φ H₀ - f a₀ a₀)‖ < δ := by
    have hsplit : φ H₀ - f a₀ a₀ =
        ((2⁻¹ : ℝ) : ℂ) • (φ X0 - f a₀ a₀) +
          ((2⁻¹ : ℝ) : ℂ) • star (φ X0 - f a₀ a₀) := by
      dsimp only [H₀]
      rw [hφ_smul, hφ_add, hφ_star, star_sub, hf_star a₀ a₀, smul_sub, smul_sub, smul_add]
      have hhalf : ((2⁻¹ : ℝ) : ℂ) • f a₀ a₀ + ((2⁻¹ : ℝ) : ℂ) • f a₀ a₀ = f a₀ a₀ := by
        rw [← add_smul, ← Complex.ofReal_add]; norm_num
      calc ((2⁻¹ : ℝ) : ℂ) • φ X0 + ((2⁻¹ : ℝ) : ℂ) • star (φ X0) - f a₀ a₀
          = ((2⁻¹ : ℝ) : ℂ) • φ X0 + ((2⁻¹ : ℝ) : ℂ) • star (φ X0) -
              (((2⁻¹ : ℝ) : ℂ) • f a₀ a₀ + ((2⁻¹ : ℝ) : ℂ) • f a₀ a₀) := by rw [hhalf]
        _ = _ := by abel
    rw [hsplit, map_add, map_smul, map_smul]
    have htr := norm_add_le (((2⁻¹ : ℝ) : ℂ) • τ.toGNS (φ X0 - f a₀ a₀))
      (((2⁻¹ : ℝ) : ℂ) • τ.toGNS (star (φ X0 - f a₀ a₀)))
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hstar] at htr
    linarith [hX0_approx]
  have hH₀_idem : ‖τ.toGNS (φ (H₀ * H₀ - H₀))‖ < 3 * δ := by
    have hfac : φ (H₀ * H₀ - H₀) =
        φ H₀ * (φ H₀ - f a₀ a₀) + (φ H₀ - f a₀ a₀) * f a₀ a₀ - (φ H₀ - f a₀ a₀) := by
      rw [hφ_sub, hφ_mul, mul_sub, sub_mul]
      have hf2 : f a₀ a₀ * f a₀ a₀ = f a₀ a₀ := by rw [hf_mul]; simp only [↓reduceIte]
      rw [hf2]; abel
    rw [hfac, map_sub, map_add]
    have h1 := norm_sub_le
      (τ.toGNS (φ H₀ * (φ H₀ - f a₀ a₀)) + τ.toGNS ((φ H₀ - f a₀ a₀) * f a₀ a₀))
      (τ.toGNS (φ H₀ - f a₀ a₀))
    have h2 := norm_add_le
      (τ.toGNS (φ H₀ * (φ H₀ - f a₀ a₀))) (τ.toGNS ((φ H₀ - f a₀ a₀) * f a₀ a₀))
    have h3 : ‖τ.toGNS (φ H₀ * (φ H₀ - f a₀ a₀))‖ ≤ 1 * ‖τ.toGNS (φ H₀ - f a₀ a₀)‖ :=
      (hml _ _).trans (mul_le_mul_of_nonneg_right hH₀_norm (norm_nonneg _))
    have h4 : ‖τ.toGNS ((φ H₀ - f a₀ a₀) * f a₀ a₀)‖ ≤ ‖τ.toGNS (φ H₀ - f a₀ a₀)‖ * 1 :=
      (hmr _ _).trans (mul_le_mul_of_nonneg_left (hf_norm a₀ a₀) (norm_nonneg _))
    linarith
  obtain ⟨Q₀, P_hi, hP₀_sq, hP₀_sa, hPhi_sq, hPhi_sa, hPhi_H₀, hP₀_Phi⟩ :=
    exists_hermitian_rank_proj_approx H₀ hH₀_herm (blockDiagSet hr)
  let P₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ := Q₀.val * D₀ * Q₀.valᴴ
  have hPhi_H₀_gns : ‖τ.toGNS (φ (P_hi - H₀))‖ < 6 * δ := by
    have hsq : ‖τ.toGNS (φ (P_hi - H₀))‖ ^ 2 ≤ 4 * ‖τ.toGNS (φ (H₀ * H₀ - H₀))‖ ^ 2 := by
      rw [hφ_norm_sq, hφ_norm_sq]
      nlinarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (r * m))]
    nlinarith [norm_nonneg (τ.toGNS (φ (P_hi - H₀))),
      norm_nonneg (τ.toGNS (φ (H₀ * H₀ - H₀)))]
  have hPhi_f₀ : ‖τ.toGNS (φ P_hi - f a₀ a₀)‖ < 7 * δ := by
    have hsplit : φ P_hi - f a₀ a₀ = φ (P_hi - H₀) + (φ H₀ - f a₀ a₀) := by
      rw [hφ_sub]; abel
    rw [hsplit, map_add]
    linarith [norm_add_le (τ.toGNS (φ (P_hi - H₀))) (τ.toGNS (φ H₀ - f a₀ a₀))]
  have hP₀_Phi_gns : ‖τ.toGNS (φ (P₀ - P_hi))‖ < 3 * c := by
    have htr_f0 :
        (τ (f a₀ a₀)).re = ((r * m : ℕ) : ℝ)⁻¹ * ((blockDiagSet (m := m) hr).card : ℝ) := by
      rw [tau_matrixUnits_eq hr hτ_comm hτ1 hf_mul hf_sum a₀ a₀]
      simp only [↓reduceIte, blockDiagSet_card hr, Nat.cast_mul, ← Complex.ofReal_natCast,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      field_simp
    have htr_hi : (τ (φ P_hi)).re = ((r * m : ℕ) : ℝ)⁻¹ * (P_hi.trace).re := by
      rw [hφ_tau, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have hsq : ‖τ.toGNS (φ (P₀ - P_hi))‖ ^ 2 < 7 * δ := by
      rw [hφ_norm_sq, hP₀_Phi]
      have habs : ((r * m : ℕ) : ℝ)⁻¹ * |(P_hi.trace).re - ((blockDiagSet (m := m) hr).card : ℝ)| =
          |(τ (φ P_hi - f a₀ a₀)).re| := by
        rw [map_sub, Complex.sub_re, htr_hi, htr_f0, ← mul_sub, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (r * m)))]
      rw [habs]
      calc |(τ (φ P_hi - f a₀ a₀)).re| ≤ ‖τ (φ P_hi - f a₀ a₀)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖τ.toGNS (φ P_hi - f a₀ a₀)‖ := hτ_le _
        _ < 7 * δ := hPhi_f₀
    nlinarith [norm_nonneg (τ.toGNS (φ (P₀ - P_hi)))]
  have hP₀_f₀ : ‖τ.toGNS (φ P₀ - f a₀ a₀)‖ < 10 * c := by
    have hsplit : φ P₀ - f a₀ a₀ = φ (P₀ - P_hi) + (φ P_hi - f a₀ a₀) := by
      rw [hφ_sub]; abel
    rw [hsplit, map_add]
    linarith [norm_add_le (τ.toGNS (φ (P₀ - P_hi))) (τ.toGNS (φ P_hi - f a₀ a₀))]
  exact ⟨Q₀, hP₀_sq, hP₀_sa, hP₀_f₀⟩

/-- Steps 2–4 of abstract Glimm perturbation: lift `Q₀` to a matrix unitary `V` whose conjugated
block-shift matrix units `g a b = V * (S a * (S b)ᴴ) * Vᴴ` approximate `f a a₀` within
`75 * r * c` in `‖·‖₂`. -/
private lemma glimm_step_unitary_abstract {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (hτ1 : τ one = 1)
    (hml : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖)
    (hmr : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖τ.toGNS a‖ * ‖b‖)
    (hstar : ∀ a : A, ‖τ.toGNS (star a)‖ = ‖τ.toGNS a‖)
    (hτ_le : ∀ a : A, ‖τ a‖ ≤ ‖τ.toGNS a‖)
    {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {f : Fin r → Fin r → A}
    (hf_star : ∀ a b, star (f a b) = f b a)
    (hf_mul : ∀ a b c d, f a b * f c d = if b = c then f a d else 0)
    (hf_sum : ∑ a : Fin r, f a a = one)
    {E : Fin (r * m) → Fin (r * m) → A}
    (hE_star : ∀ p q, star (E p q) = E q p)
    (hE_mul : ∀ p q s t, E p q * E s t = if q = s then E p t else 0)
    (hE_sum : ∑ p : Fin (r * m), E p p = one)
    (hcond_norm : ∀ x : A, ‖condExpMatrix E τ x‖ ≤ ‖x‖)
    {c : ℝ} (hc_pos : 0 < c) (hc_le1 : c ≤ 1)
    (happrox : ∀ a : Fin r, ∃ B : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
      ‖τ.toGNS (f a ⟨0, hr⟩ - matrixUnitsMap E B)‖ < c ^ 2) :
    ∃ V : Matrix.unitaryGroup (Fin (r * m)) ℂ,
      ∀ a : Fin r,
        ‖τ.toGNS (matrixUnitsMap E (V.val * (blockShift hr a * (blockShift hr ⟨0, hr⟩)ᴴ) * V.valᴴ) -
          f a ⟨0, hr⟩)‖ ≤ 75 * (r : ℝ) * c := by
  have hN_pos : 0 < r * m := Nat.mul_pos hr hm
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let a₀ : Fin r := ⟨0, hr⟩
  set δ : ℝ := c ^ 2
  have hδ_le_c : δ ≤ c := by nlinarith
  let φ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ → A := matrixUnitsMap E
  have hφ_mul : ∀ B C, φ (B * C) = φ B * φ C := matrixUnitsMap_mul hE_mul
  have hφ_star : ∀ B, φ Bᴴ = star (φ B) := matrixUnitsMap_star hE_star
  have hφ_add : ∀ B C, φ (B + C) = φ B + φ C := matrixUnitsMap_add E
  have hφ_sub : ∀ B C, φ (B - C) = φ B - φ C := matrixUnitsMap_sub E
  have hφ_smul : ∀ (z : ℂ) B, φ (z • B) = z • φ B := matrixUnitsMap_smul E
  have hφ_zero : φ 0 = 0 := matrixUnitsMap_zero E
  have hφ_norm_sq : ∀ B,
      ‖τ.toGNS (φ B)‖ ^ 2 = ((r * m : ℕ) : ℝ)⁻¹ * ((Bᴴ * B).trace).re :=
    norm_toGNS_matrixUnitsMap_sq hN_pos hτ_comm hτ1 hE_star hE_mul hE_sum
  have hφ_pi : ∀ B : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
      (Bᴴ * B) * (Bᴴ * B) = Bᴴ * B → ‖φ B‖ ≤ 1 := fun B hB ↦ by
    apply norm_le_one_of_partialIsometry
    rw [← hφ_star, ← hφ_mul, ← hφ_mul, hB]
  have hf_norm : ∀ a b : Fin r, ‖f a b‖ ≤ 1 := fun a b ↦ by
    apply norm_le_one_of_partialIsometry
    rw [hf_star, hf_mul b a a b]; simp only [↓reduceIte]
    rw [hf_mul b b b b]; simp only [↓reduceIte]
  let X : Fin r → Matrix (Fin (r * m)) (Fin (r * m)) ℂ := fun a ↦
    condExpMatrixCoeff E τ (f a a₀)
  have hX_norm : ∀ a : Fin r, ‖φ (X a)‖ ≤ 1 := fun a ↦
    (hcond_norm (f a a₀)).trans (hf_norm a a₀)
  have hX_approx : ∀ a : Fin r, ‖τ.toGNS (φ (X a) - f a a₀)‖ < δ := fun a ↦ by
    obtain ⟨B, hB⟩ := happrox a
    have h1 := norm_toGNS_sub_condExp_le hN_pos hτ_comm hτ1 hE_star hE_mul hE_sum (f a a₀) B
    have h2 : ‖τ.toGNS (φ (X a) - f a a₀)‖ = ‖τ.toGNS (f a a₀ - condExpMatrix E τ (f a a₀))‖ := by
      have hneg : φ (X a) - f a a₀ = -(f a a₀ - condExpMatrix E τ (f a a₀)) := by
        change condExpMatrix E τ (f a a₀) - f a a₀ = -(f a a₀ - condExpMatrix E τ (f a a₀))
        abel
      rw [hneg, map_neg, norm_neg]
    rw [h2]; exact h1.trans_lt hB
  obtain ⟨Q₀, hP₀_sq, hP₀_sa, hP₀_f₀⟩ := glimm_step_proj_abstract hτ_comm hτ1 hml hmr hstar hτ_le
    hr hm hf_star hf_mul hf_sum hE_star hE_mul hE_sum hcond_norm hc_pos hc_le1 happrox
  let D₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
    Matrix.diagonal (fun k ↦ if k ∈ blockDiagSet hr then (1 : ℂ) else 0)
  let P₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ := Q₀.val * D₀ * Q₀.valᴴ
  have hP₀_sq' : P₀ * P₀ = P₀ := hP₀_sq
  have hP₀_sa' : P₀ᴴ = P₀ := hP₀_sa
  have hQ₀_sm : Q₀.valᴴ * Q₀.val = 1 := Unitary.coe_star_mul_self Q₀
  have hQ₀_ms : Q₀.val * Q₀.valᴴ = 1 := Unitary.coe_mul_star_self Q₀
  let Y_blk : Fin r → Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
    fun a ↦ if a = a₀ then P₀ else X a * P₀
  have hY_proj : ∀ a : Fin r, Y_blk a * P₀ = Y_blk a := fun a ↦ by
    dsimp only [Y_blk]; split_ifs with ha
    · exact hP₀_sq'
    · rw [Matrix.mul_assoc, hP₀_sq']
  have hP₀_norm : ‖φ P₀‖ ≤ 1 := hφ_pi P₀ (by rw [hP₀_sa', hP₀_sq', hP₀_sq'])
  have hY_norm : ∀ a : Fin r, ‖φ (Y_blk a)‖ ≤ 1 := fun a ↦ by
    dsimp only [Y_blk]; split_ifs with ha
    · exact hP₀_norm
    · rw [hφ_mul]
      have h1 := norm_mul_le (φ (X a)) (φ P₀)
      nlinarith [hX_norm a, hP₀_norm, norm_nonneg (φ (X a)), norm_nonneg (φ P₀)]
  have hY_approx : ∀ a : Fin r, ‖τ.toGNS (φ (Y_blk a) - f a a₀)‖ ≤ 11 * c := fun a ↦ by
    dsimp only [Y_blk]; split_ifs with ha
    · subst ha; linarith
    · have hsplit : φ (X a * P₀) - f a a₀ =
          φ (X a) * (φ P₀ - f a₀ a₀) + (φ (X a) - f a a₀) * f a₀ a₀ := by
        rw [hφ_mul, mul_sub, sub_mul, hf_mul a a₀ a₀ a₀]
        simp only [↓reduceIte]; abel
      rw [hsplit, map_add]
      have h1 := norm_add_le (τ.toGNS (φ (X a) * (φ P₀ - f a₀ a₀)))
        (τ.toGNS ((φ (X a) - f a a₀) * f a₀ a₀))
      have h2 : ‖τ.toGNS (φ (X a) * (φ P₀ - f a₀ a₀))‖ ≤ 1 * ‖τ.toGNS (φ P₀ - f a₀ a₀)‖ :=
        (hml _ _).trans (mul_le_mul_of_nonneg_right (hX_norm a) (norm_nonneg _))
      have h3 : ‖τ.toGNS ((φ (X a) - f a a₀) * f a₀ a₀)‖ ≤ ‖τ.toGNS (φ (X a) - f a a₀)‖ * 1 :=
        (hmr _ _).trans (mul_le_mul_of_nonneg_left (hf_norm a₀ a₀) (norm_nonneg _))
      linarith [hX_approx a]
  have hY_gram : ∀ a b : Fin r,
      ‖τ.toGNS (φ ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0))‖ ≤ 32 * c := fun a b ↦ by
    have hsplit : φ ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0) =
        star (φ (Y_blk a) - f a a₀) * φ (Y_blk b) +
          star (f a a₀) * (φ (Y_blk b) - f b a₀) +
          (if a = b then f a₀ a₀ - φ P₀ else 0) := by
      rw [hφ_sub, hφ_mul, hφ_star, star_sub, sub_mul, mul_sub, hf_star a a₀, hf_mul a₀ a b a₀]
      split_ifs with hab <;> simp [hφ_zero]
    rw [hsplit, map_add, map_add]
    have h1 := norm_add_le
      (τ.toGNS (star (φ (Y_blk a) - f a a₀) * φ (Y_blk b)) +
        τ.toGNS (star (f a a₀) * (φ (Y_blk b) - f b a₀)))
      (τ.toGNS (if a = b then f a₀ a₀ - φ P₀ else 0))
    have h2 := norm_add_le (τ.toGNS (star (φ (Y_blk a) - f a a₀) * φ (Y_blk b)))
      (τ.toGNS (star (f a a₀) * (φ (Y_blk b) - f b a₀)))
    have h3 : ‖τ.toGNS (star (φ (Y_blk a) - f a a₀) * φ (Y_blk b))‖ ≤ 11 * c := by
      calc ‖τ.toGNS (star (φ (Y_blk a) - f a a₀) * φ (Y_blk b))‖
          ≤ ‖τ.toGNS (star (φ (Y_blk a) - f a a₀))‖ * ‖φ (Y_blk b)‖ := hmr _ _
        _ ≤ ‖τ.toGNS (φ (Y_blk a) - f a a₀)‖ * 1 := by
            rw [hstar]; exact mul_le_mul_of_nonneg_left (hY_norm b) (norm_nonneg _)
        _ ≤ 11 * c := by linarith [hY_approx a]
    have h4 : ‖τ.toGNS (star (f a a₀) * (φ (Y_blk b) - f b a₀))‖ ≤ 11 * c := by
      calc ‖τ.toGNS (star (f a a₀) * (φ (Y_blk b) - f b a₀))‖
          ≤ ‖star (f a a₀)‖ * ‖τ.toGNS (φ (Y_blk b) - f b a₀)‖ := hml _ _
        _ ≤ 1 * (11 * c) := by
            rw [norm_star]
            exact mul_le_mul (hf_norm a a₀) (hY_approx b) (norm_nonneg _) zero_le_one
        _ = 11 * c := one_mul _
    have h5 : ‖τ.toGNS (if a = b then f a₀ a₀ - φ P₀ else 0)‖ ≤ 10 * c := by
      split_ifs with hab
      · rw [show f a₀ a₀ - φ P₀ = -(φ P₀ - f a₀ a₀) by abel, map_neg, norm_neg]; linarith
      · simp only [map_zero, norm_zero]; positivity
    linarith
  let Y : Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
    ∑ a : Fin r, Y_blk a * Q₀.val * (blockShift hr a)ᴴ
  have hY_gram_total : ‖τ.toGNS (φ (Yᴴ * Y - 1))‖ ≤ 32 * (r : ℝ) * c := by
    have hsq : ‖τ.toGNS (φ (Yᴴ * Y - 1))‖ ^ 2 ≤ (32 * (r : ℝ) * c) ^ 2 := by
      rw [hφ_norm_sq, glimm_block_hs_eq hr Q₀ Y_blk hY_proj, Finset.mul_sum]
      calc ∑ a : Fin r, ((r * m : ℕ) : ℝ)⁻¹ * ∑ b : Fin r,
              ((((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0)ᴴ *
                ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0)).trace).re
          = ∑ a : Fin r, ∑ b : Fin r,
              ‖τ.toGNS (φ ((Y_blk a)ᴴ * Y_blk b - if a = b then P₀ else 0))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ (hφ_norm_sq _).symm
        _ ≤ ∑ _a : Fin r, ∑ _b : Fin r, (32 * c) ^ 2 :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hY_gram a b) 2
        _ = (32 * (r : ℝ) * c) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnn_rhs : 0 ≤ 32 * (r : ℝ) * c := by positivity
    nlinarith [norm_nonneg (τ.toGNS (φ (Yᴴ * Y - 1)))]
  obtain ⟨V, hV⟩ := exists_matrix_unitary_polar_approx Y
  have hV_sm : V.valᴴ * V.val = 1 := Unitary.coe_star_mul_self V
  have hYV : ‖τ.toGNS (φ (Y - V.val))‖ ≤ 32 * (r : ℝ) * c := by
    have hsq : ‖τ.toGNS (φ (Y - V.val))‖ ^ 2 ≤ ‖τ.toGNS (φ (Yᴴ * Y - 1))‖ ^ 2 := by
      rw [hφ_norm_sq, hφ_norm_sq]
      exact mul_le_mul_of_nonneg_left hV (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hle : ‖τ.toGNS (φ (Y - V.val))‖ ≤ ‖τ.toGNS (φ (Yᴴ * Y - 1))‖ := by
      nlinarith [norm_nonneg (τ.toGNS (φ (Y - V.val))), norm_nonneg (τ.toGNS (φ (Yᴴ * Y - 1)))]
    exact hle.trans hY_gram_total
  have hS_norm : ∀ a : Fin r, ‖φ (blockShift hr a)‖ ≤ 1 := fun a ↦ by
    apply hφ_pi
    rw [blockShift_conjTranspose_mul]; simp only [↓reduceIte, Matrix.diagonal_mul_diagonal]
    congr 1; ext k; split_ifs <;> simp
  have hV_norm : ‖φ V.val‖ ≤ 1 := hφ_pi V.val (by rw [hV_sm, Matrix.mul_one])
  have hQ₀_norm : ‖φ Q₀.val‖ ≤ 1 := hφ_pi Q₀.val (by rw [hQ₀_sm, Matrix.mul_one])
  have hYS : ∀ a : Fin r, Y * blockShift hr a = Y_blk a * Q₀.val := fun a ↦ by
    dsimp only [Y]
    rw [Finset.sum_mul, Finset.sum_eq_single a]
    · rw [Matrix.mul_assoc, blockShift_conjTranspose_mul]
      simp only [↓reduceIte]
      calc Y_blk a * Q₀.val * D₀
            = (Y_blk a * Q₀.val * D₀) * (Q₀.valᴴ * Q₀.val) := by rw [hQ₀_sm, Matrix.mul_one]
        _ = (Y_blk a * P₀) * Q₀.val := by dsimp only [P₀]; simp only [Matrix.mul_assoc]
        _ = Y_blk a * Q₀.val := by rw [hY_proj a]
    · intro b _ hba
      rw [Matrix.mul_assoc, blockShift_conjTranspose_mul]; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  refine ⟨V, fun a ↦ ?_⟩
  let g_a : Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
    V.val * (blockShift hr a * (blockShift hr a₀)ᴴ) * V.valᴴ
  have hdiff : g_a - Y_blk a =
      (V.val - Y) * blockShift hr a * (V.val * blockShift hr a₀)ᴴ +
        (Y * blockShift hr a) * ((V.val - Y) * blockShift hr a₀)ᴴ := by
    have hYY : (Y * blockShift hr a) * (Y * blockShift hr a₀)ᴴ = Y_blk a := by
      rw [hYS a, hYS a₀, Matrix.conjTranspose_mul]
      have hYa0 : Y_blk a₀ = P₀ := by simp [Y_blk]
      calc Y_blk a * Q₀.val * (Q₀.valᴴ * (Y_blk a₀)ᴴ)
          = Y_blk a * (Q₀.val * Q₀.valᴴ) * P₀ := by rw [hYa0, hP₀_sa']; simp only [Matrix.mul_assoc]
        _ = Y_blk a * P₀ := by rw [hQ₀_ms, Matrix.mul_one]
        _ = Y_blk a := hY_proj a
    have hg_eq : g_a = (V.val * blockShift hr a) * (V.val * blockShift hr a₀)ᴴ := by
      dsimp only [g_a]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hg_eq, ← hYY, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.conjTranspose_sub,
      Matrix.mul_sub]
    abel
  have hvg : ‖τ.toGNS (φ g_a - φ (Y_blk a))‖ ≤ 64 * (r : ℝ) * c := by
    have h1 : φ g_a - φ (Y_blk a) =
        φ (V.val - Y) * (φ (blockShift hr a) * star (φ V.val * φ (blockShift hr a₀))) +
          (φ (Y_blk a) * φ Q₀.val) * star (φ (V.val - Y) * φ (blockShift hr a₀)) := by
      rw [← hφ_sub, hdiff, hYS a, hφ_add, hφ_mul, hφ_mul, hφ_mul, hφ_mul, hφ_star, hφ_star,
        hφ_mul, hφ_mul, mul_assoc (φ (V.val - Y))]
    rw [h1, map_add]
    have hVY_norm : ‖τ.toGNS (φ (V.val - Y))‖ ≤ 32 * (r : ℝ) * c := by
      rw [show V.val - Y = -(Y - V.val) by abel, show φ (-(Y - V.val)) = -φ (Y - V.val) by
        rw [show -(Y - V.val) = (-1 : ℂ) • (Y - V.val) by simp, hφ_smul, neg_one_smul],
        map_neg, norm_neg]
      exact hYV
    have ht1 : ‖τ.toGNS (φ (V.val - Y) *
        (φ (blockShift hr a) * star (φ V.val * φ (blockShift hr a₀))))‖ ≤ 32 * (r : ℝ) * c := by
      have hbn : ‖φ (blockShift hr a) * star (φ V.val * φ (blockShift hr a₀))‖ ≤ 1 := by
        calc ‖φ (blockShift hr a) * star (φ V.val * φ (blockShift hr a₀))‖
            ≤ ‖φ (blockShift hr a)‖ * ‖φ V.val * φ (blockShift hr a₀)‖ := by
              rw [← norm_star (φ V.val * φ (blockShift hr a₀))]; exact norm_mul_le _ _
          _ ≤ 1 * (‖φ V.val‖ * ‖φ (blockShift hr a₀)‖) :=
              mul_le_mul (hS_norm a) (norm_mul_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (1 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hV_norm (hS_norm a₀) (norm_nonneg _) zero_le_one) zero_le_one
          _ = 1 := by ring
      exact (hmr _ _).trans ((mul_le_mul_of_nonneg_left hbn (norm_nonneg _)).trans
        (by linarith))
    have ht2 : ‖τ.toGNS ((φ (Y_blk a) * φ Q₀.val) *
        star (φ (V.val - Y) * φ (blockShift hr a₀)))‖ ≤ 32 * (r : ℝ) * c := by
      have han : ‖φ (Y_blk a) * φ Q₀.val‖ ≤ 1 := by
        calc ‖φ (Y_blk a) * φ Q₀.val‖ ≤ ‖φ (Y_blk a)‖ * ‖φ Q₀.val‖ := norm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul (hY_norm a) hQ₀_norm (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hst : ‖τ.toGNS (star (φ (V.val - Y) * φ (blockShift hr a₀)))‖ ≤ 32 * (r : ℝ) * c := by
        rw [hstar]
        exact (hmr _ _).trans ((mul_le_mul_of_nonneg_left (hS_norm a₀) (norm_nonneg _)).trans
          (by linarith))
      exact (hml _ _).trans ((mul_le_mul_of_nonneg_right han (norm_nonneg _)).trans
        (by linarith))
    exact (norm_add_le _ _).trans (by linarith)
  have hsplit : φ g_a - f a a₀ = (φ g_a - φ (Y_blk a)) + (φ (Y_blk a) - f a a₀) := by abel
  change ‖τ.toGNS (φ g_a - f a a₀)‖ ≤ 75 * (r : ℝ) * c
  rw [hsplit, map_add]
  have h11 : 11 * c ≤ 11 * (r : ℝ) * c := by nlinarith
  exact (norm_add_le _ _).trans (by linarith [hY_approx a])

/-- Core abstract Glimm perturbation theorem over `[NonUnitalCStarAlgebra A]`. -/
private lemma glimm_perturbation_abstract {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (h1_mul : ∀ x : A, one * x = x) (hmul_1 : ∀ x : A, x * one = x)
    (hτ1 : τ one = 1)
    (hml : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖)
    (hmr : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖τ.toGNS a‖ * ‖b‖)
    (hstar : ∀ a : A, ‖τ.toGNS (star a)‖ = ‖τ.toGNS a‖)
    (hτ_le : ∀ a : A, ‖τ a‖ ≤ ‖τ.toGNS a‖)
    {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {f : Fin r → Fin r → A}
    (hf_star : ∀ a b, star (f a b) = f b a)
    (hf_mul : ∀ a b c d, f a b * f c d = if b = c then f a d else 0)
    (hf_sum : ∑ a : Fin r, f a a = one)
    {E : Fin (r * m) → Fin (r * m) → A}
    (hE_star : ∀ p q, star (E p q) = E q p)
    (hE_mul : ∀ p q s t, E p q * E s t = if q = s then E p t else 0)
    (hE_sum : ∑ p : Fin (r * m), E p p = one)
    (hcond_norm : ∀ x : A, ‖condExpMatrix E τ x‖ ≤ ‖x‖)
    (hpolar : ∀ P : A, IsStarProjection P → τ P = τ (f ⟨0, hr⟩ ⟨0, hr⟩) →
      ∃ u : A, star u * u = f ⟨0, hr⟩ ⟨0, hr⟩ ∧ u * star u = P ∧
        ‖τ.toGNS (u - f ⟨0, hr⟩ ⟨0, hr⟩)‖ ≤ 2 * ‖τ.toGNS (P - f ⟨0, hr⟩ ⟨0, hr⟩)‖)
    {ε : ℝ} (hε : 0 < ε)
    (happrox : ∀ a : Fin r, ∃ B : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
      ‖τ.toGNS (f a ⟨0, hr⟩ - matrixUnitsMap E B)‖ <
        (min 1 (ε / (250 * (r : ℝ) ^ 2))) ^ 2) :
    ∃ (w : A) (E' : Fin (r * m) → Fin (r * m) → A),
      star w * w = one ∧ w * star w = one ∧
      ‖τ.toGNS (w - one)‖ < ε ∧
      (∀ p q, star (E' p q) = E' q p) ∧
      (∀ p q s t, E' p q * E' s t = if q = s then E' p t else 0) ∧
      (∑ p : Fin (r * m), E' p p = one) ∧
      (∀ a b : Fin r, ∑ t : Fin m,
        E' (finProdFinEquiv (a, t)) (finProdFinEquiv (b, t)) = f a b) ∧
      (∀ B : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
        ∃ B' : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
          matrixUnitsMap E' B' = star w * matrixUnitsMap E B * w) := by
  have hN_pos : 0 < r * m := Nat.mul_pos hr hm
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let a₀ : Fin r := ⟨0, hr⟩
  set c : ℝ := min 1 (ε / (250 * (r : ℝ) ^ 2))
  have hc_pos : 0 < c := lt_min one_pos (div_pos hε (by positivity))
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le_eps : 250 * (r : ℝ) ^ 2 * c ≤ ε := by
    have h1 : c ≤ ε / (250 * (r : ℝ) ^ 2) := min_le_right _ _
    have h2 : (0 : ℝ) < 250 * (r : ℝ) ^ 2 := by positivity
    exact (le_div_iff₀' h2).mp h1
  let φ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ → A := matrixUnitsMap E
  have hφ_mul : ∀ B C, φ (B * C) = φ B * φ C := matrixUnitsMap_mul hE_mul
  have hφ_star : ∀ B, φ Bᴴ = star (φ B) := matrixUnitsMap_star hE_star
  have hφ_add : ∀ B C, φ (B + C) = φ B + φ C := matrixUnitsMap_add E
  have hφ_smul : ∀ (z : ℂ) B, φ (z • B) = z • φ B := matrixUnitsMap_smul E
  have hφ_zero : φ 0 = 0 := matrixUnitsMap_zero E
  have hφ_one : φ 1 = one := matrixUnitsMap_one E hE_sum
  have hφ_tau : ∀ B, τ (φ B) = (((r * m : ℕ) : ℂ)⁻¹) * B.trace :=
    tau_matrixUnitsMap hN_pos hτ_comm hτ1 hE_mul hE_sum
  have hf_norm : ∀ a b : Fin r, ‖f a b‖ ≤ 1 := fun a b ↦ by
    apply norm_le_one_of_partialIsometry
    rw [hf_star, hf_mul b a a b]; simp only [↓reduceIte]
    rw [hf_mul b b b b]; simp only [↓reduceIte]
  obtain ⟨V, hv_approx⟩ := glimm_step_unitary_abstract hτ_comm hτ1 hml hmr hstar hτ_le
    hr hm hf_star hf_mul hf_sum hE_star hE_mul hE_sum hcond_norm hc_pos hc_le1 happrox
  have hV_sm : V.valᴴ * V.val = 1 := Unitary.coe_star_mul_self V
  have hV_ms : V.val * V.valᴴ = 1 := Unitary.coe_mul_star_self V
  let D₀ : Matrix (Fin (r * m)) (Fin (r * m)) ℂ :=
    Matrix.diagonal (fun k ↦ if k ∈ blockDiagSet hr then (1 : ℂ) else 0)
  let g : Fin r → Fin r → Matrix (Fin (r * m)) (Fin (r * m)) ℂ := fun a b ↦
    V.val * (blockShift hr a * (blockShift hr b)ᴴ) * V.valᴴ
  let v : Fin r → A := fun a ↦ φ (g a a₀)
  have hg_star : ∀ a b, (g a b)ᴴ = g b a := fun a b ↦ by
    dsimp only [g]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hg_mul : ∀ a b c' d, g a b * g c' d = if b = c' then g a d else 0 := fun a b c' d ↦ by
    dsimp only [g]
    calc V.val * (blockShift hr a * (blockShift hr b)ᴴ) * V.valᴴ *
          (V.val * (blockShift hr c' * (blockShift hr d)ᴴ) * V.valᴴ)
        = V.val * blockShift hr a * ((blockShift hr b)ᴴ * (V.valᴴ * V.val) * blockShift hr c') *
            (blockShift hr d)ᴴ * V.valᴴ := by simp only [Matrix.mul_assoc]
      _ = V.val * blockShift hr a * ((blockShift hr b)ᴴ * blockShift hr c') *
            (blockShift hr d)ᴴ * V.valᴴ := by rw [hV_sm, Matrix.mul_one]
      _ = if b = c' then V.val * (blockShift hr a * (blockShift hr d)ᴴ) * V.valᴴ else 0 := by
          rw [blockShift_conjTranspose_mul]
          split_ifs with hbc
          · have hSD : blockShift hr a * D₀ = blockShift hr a := by
              ext p q
              rw [Matrix.mul_diagonal]
              simp only [blockShift, Matrix.of_apply, blockDiagSet, Finset.mem_image,
                Finset.mem_univ, true_and]
              split_ifs with h1 h2
              · simp
              · exfalso; apply h2
                refine ⟨(finProdFinEquiv.symm q).2, ?_⟩
                apply finProdFinEquiv.symm.injective
                rw [Equiv.symm_apply_apply]; exact Prod.ext h1.2.1.symm rfl
              · simp
              · simp
            change V.val * blockShift hr a * D₀ * (blockShift hr d)ᴴ * V.valᴴ = _
            rw [Matrix.mul_assoc V.val, hSD]; simp only [Matrix.mul_assoc]
          · simp
  have hg_sum : ∑ a : Fin r, g a a = 1 := by
    dsimp only [g]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_blockShift_mul_conjTranspose hr, Matrix.mul_one,
      hV_ms]
  have hva0_proj : IsStarProjection (v a₀) := by
    refine ⟨?_, ?_⟩
    · change v a₀ * v a₀ = v a₀
      dsimp only [v]; rw [← hφ_mul, hg_mul]; simp only [↓reduceIte]
    · change star (v a₀) = v a₀
      dsimp only [v]; rw [← hφ_star, hg_star]
  have hva0_tau : τ (v a₀) = τ (f a₀ a₀) := by
    dsimp only [v]
    rw [hφ_tau, tau_matrixUnits_eq hr hτ_comm hτ1 hf_mul hf_sum a₀ a₀]
    simp only [↓reduceIte]
    have htr : (g a₀ a₀).trace = (m : ℂ) := by
      dsimp only [g]
      rw [matrix_trace_conj_unitary, Matrix.trace_mul_comm, blockShift_conjTranspose_mul]
      simp only [↓reduceIte, Matrix.trace_diagonal, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter, blockDiagSet_card hr]
    rw [htr, Nat.cast_mul]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  obtain ⟨u₀, hu₀_src, hu₀_rng, hu₀_approx⟩ := hpolar (v a₀) hva0_proj hva0_tau
  have hu₀_norm : ‖u₀‖ ≤ 1 := by
    apply norm_le_one_of_partialIsometry
    rw [hu₀_src, hf_mul]; simp only [↓reduceIte]
  have hu₀_left : v a₀ * u₀ = u₀ := by
    have h1 : star (v a₀ * u₀ - u₀) * (v a₀ * u₀ - u₀) = 0 := by
      rw [star_sub, star_mul, hva0_proj.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub]
      have h2 : star u₀ * v a₀ * (v a₀ * u₀) = star u₀ * u₀ := by
        calc star u₀ * v a₀ * (v a₀ * u₀)
            = star u₀ * (v a₀ * v a₀) * u₀ := by simp only [mul_assoc]
          _ = star u₀ * (u₀ * star u₀) * u₀ := by rw [hva0_proj.isIdempotentElem.eq, ← hu₀_rng]
          _ = (star u₀ * u₀) * (star u₀ * u₀) := by simp only [mul_assoc]
          _ = star u₀ * u₀ := by rw [hu₀_src, hf_mul]; simp only [↓reduceIte]
      have h3 : star u₀ * v a₀ * u₀ = star u₀ * u₀ := by
        calc star u₀ * v a₀ * u₀ = star u₀ * (u₀ * star u₀) * u₀ := by rw [← hu₀_rng]
          _ = (star u₀ * u₀) * (star u₀ * u₀) := by simp only [mul_assoc]
          _ = star u₀ * u₀ := by rw [hu₀_src, hf_mul]; simp only [↓reduceIte]
      rw [← mul_assoc (star u₀) (v a₀) u₀, h2, h3]; abel
    have h0 : ‖v a₀ * u₀ - u₀‖ = 0 := by
      have hsq : ‖v a₀ * u₀ - u₀‖ * ‖v a₀ * u₀ - u₀‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, h1, norm_zero]
      nlinarith [norm_nonneg (v a₀ * u₀ - u₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hu₀_right : u₀ * f a₀ a₀ = u₀ := by
    have h1 : star (u₀ * f a₀ a₀ - u₀) * (u₀ * f a₀ a₀ - u₀) = 0 := by
      rw [star_sub, star_mul, hf_star a₀ a₀, sub_mul, mul_sub, mul_sub]
      have h2 : f a₀ a₀ * (star u₀ * u₀) * f a₀ a₀ = f a₀ a₀ := by
        dsimp only [a₀]
        rw [hu₀_src, hf_mul]; simp only [↓reduceIte]; rw [hf_mul]; simp only [↓reduceIte]
      have h3 : f a₀ a₀ * (star u₀ * u₀) = f a₀ a₀ := by
        dsimp only [a₀]; rw [hu₀_src, hf_mul]; simp only [↓reduceIte]
      have h4 : (star u₀ * u₀) * f a₀ a₀ = f a₀ a₀ := by
        dsimp only [a₀]; rw [hu₀_src, hf_mul]; simp only [↓reduceIte]
      calc f a₀ a₀ * star u₀ * (u₀ * f a₀ a₀) - f a₀ a₀ * star u₀ * u₀ -
            (star u₀ * (u₀ * f a₀ a₀) - star u₀ * u₀)
          = f a₀ a₀ * (star u₀ * u₀) * f a₀ a₀ - f a₀ a₀ * (star u₀ * u₀) -
              ((star u₀ * u₀) * f a₀ a₀ - star u₀ * u₀) := by simp only [mul_assoc]
        _ = 0 := by rw [h2, h3, h4, hu₀_src]; abel
    have h0 : ‖u₀ * f a₀ a₀ - u₀‖ = 0 := by
      have hsq : ‖u₀ * f a₀ a₀ - u₀‖ * ‖u₀ * f a₀ a₀ - u₀‖ = 0 := by
        rw [← CStarRing.norm_star_mul_self, h1, norm_zero]
      nlinarith [norm_nonneg (u₀ * f a₀ a₀ - u₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let w : A := ∑ a : Fin r, v a * u₀ * f a₀ a
  have hw_star_w : star w * w = one := by
    dsimp only [w]
    rw [star_sum, Finset.sum_mul, ← hf_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · rw [star_mul, star_mul, hf_star a₀ a]
      have hvv : star (v a) * v a = v a₀ := by
        dsimp only [v]
        rw [← hφ_star, hg_star, ← hφ_mul, hg_mul]
        simp only [↓reduceIte]
      calc f a a₀ * (star u₀ * star (v a)) * (v a * u₀ * f a₀ a)
          = f a a₀ * star u₀ * (star (v a) * v a) * u₀ * f a₀ a := by simp only [mul_assoc]
        _ = f a a₀ * star u₀ * (v a₀ * u₀) * f a₀ a := by rw [hvv]; simp only [mul_assoc]
        _ = f a a₀ * (star u₀ * u₀) * f a₀ a := by rw [hu₀_left]; simp only [mul_assoc]
        _ = f a a := by
            rw [hu₀_src, hf_mul a a₀ a₀ a₀]; simp only [↓reduceIte]
            rw [hf_mul a a₀ a₀ a]; simp only [↓reduceIte]
    · intro b _ hba
      rw [star_mul, star_mul, hf_star a₀ a]
      have hvv : star (v a) * v b = 0 := by
        dsimp only [v]
        rw [← hφ_star, hg_star, ← hφ_mul, hg_mul]
        simp [Ne.symm hba, hφ_zero]
      calc f a a₀ * (star u₀ * star (v a)) * (v b * u₀ * f a₀ b)
          = f a a₀ * star u₀ * (star (v a) * v b) * (u₀ * f a₀ b) := by simp only [mul_assoc]
        _ = 0 := by rw [hvv, mul_zero, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hw_conj_f : ∀ a b : Fin r, w * f a b * star w = φ (g a b) := fun a b ↦ by
    dsimp only [w]
    have hL : (∑ c' : Fin r, v c' * u₀ * f a₀ c') * f a b = v a * u₀ * f a₀ b := by
      rw [Finset.sum_mul, Finset.sum_eq_single a]
      · rw [mul_assoc, hf_mul a₀ a a b]; simp only [↓reduceIte]
      · intro c' _ hca; rw [mul_assoc, hf_mul a₀ c' a b]; simp [hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hL, star_sum, Finset.mul_sum, Finset.sum_eq_single b]
    · rw [star_mul, star_mul, hf_star a₀ b]
      calc v a * u₀ * f a₀ b * (f b a₀ * (star u₀ * star (v b)))
          = v a * u₀ * (f a₀ b * f b a₀) * star u₀ * star (v b) := by simp only [mul_assoc]
        _ = v a * (u₀ * f a₀ a₀) * star u₀ * star (v b) := by
            rw [hf_mul a₀ b b a₀]; simp only [↓reduceIte, mul_assoc]
        _ = v a * (u₀ * star u₀) * star (v b) := by rw [hu₀_right]; simp only [mul_assoc]
        _ = v a * v a₀ * star (v b) := by rw [hu₀_rng]
        _ = φ (g a b) := by
            dsimp only [v]
            rw [← hφ_star, hg_star, ← hφ_mul, hg_mul]
            simp only [↓reduceIte]
            rw [← hφ_mul, hg_mul]; simp only [↓reduceIte]
    · intro c' _ hcb
      rw [star_mul, star_mul, hf_star a₀ c']
      calc v a * u₀ * f a₀ b * (f c' a₀ * (star u₀ * star (v c')))
          = v a * u₀ * (f a₀ b * f c' a₀) * (star u₀ * star (v c')) := by simp only [mul_assoc]
        _ = 0 := by rw [hf_mul a₀ b c' a₀]; simp [Ne.symm hcb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  have hw_w_star : w * star w = one := by
    calc w * star w = w * one * star w := by rw [hmul_1]
      _ = w * (∑ a : Fin r, f a a) * star w := by rw [hf_sum]
      _ = ∑ a : Fin r, w * f a a * star w := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a : Fin r, φ (g a a) := Finset.sum_congr rfl fun a _ ↦ hw_conj_f a a
      _ = φ (∑ a : Fin r, g a a) := by
          clear * -; dsimp only [φ]; simp only [matrixUnitsMap_eq]
          simp only [Matrix.sum_apply, Finset.sum_smul]
          calc ∑ a : Fin r, ∑ i, ∑ j, g a a i j • E i j
              = ∑ i, ∑ a : Fin r, ∑ j, g a a i j • E i j := Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ a : Fin r, g a a i j • E i j :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = one := by rw [hg_sum, hφ_one]
  have hw_approx : ‖τ.toGNS (w - one)‖ < ε := by
    have hsplit : w - one =
        ∑ a : Fin r, ((v a - f a a₀) * (u₀ * f a₀ a) +
          f a a₀ * ((u₀ - f a₀ a₀) * f a₀ a)) := by
      dsimp only [w]
      rw [← hf_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [sub_mul, sub_mul, mul_sub, hf_mul a₀ a₀ a₀ a]
      simp only [↓reduceIte]
      rw [hf_mul a a₀ a₀ a]; simp only [↓reduceIte, mul_assoc]; abel
    have hterm : ∀ a : Fin r,
        ‖τ.toGNS ((v a - f a a₀) * (u₀ * f a₀ a) +
          f a a₀ * ((u₀ - f a₀ a₀) * f a₀ a))‖ ≤ 225 * (r : ℝ) * c := fun a ↦ by
      rw [map_add]
      have ht1 : ‖τ.toGNS ((v a - f a a₀) * (u₀ * f a₀ a))‖ ≤ 75 * (r : ℝ) * c := by
        have hun : ‖u₀ * f a₀ a‖ ≤ 1 := by
          calc ‖u₀ * f a₀ a‖ ≤ ‖u₀‖ * ‖f a₀ a‖ := norm_mul_le _ _
            _ ≤ 1 * 1 := mul_le_mul hu₀_norm (hf_norm a₀ a) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact (hmr _ _).trans ((mul_le_mul_of_nonneg_left hun (norm_nonneg _)).trans
          (by linarith [hv_approx a]))
      have ht2 : ‖τ.toGNS (f a a₀ * ((u₀ - f a₀ a₀) * f a₀ a))‖ ≤ 150 * (r : ℝ) * c := by
        have h2a : ‖τ.toGNS ((u₀ - f a₀ a₀) * f a₀ a)‖ ≤ 150 * (r : ℝ) * c :=
          (hmr _ _).trans ((mul_le_mul_of_nonneg_left (hf_norm a₀ a) (norm_nonneg _)).trans
            (by linarith [hu₀_approx, hv_approx a₀]))
        exact (hml _ _).trans ((mul_le_mul_of_nonneg_right (hf_norm a a₀) (norm_nonneg _)).trans
          (by linarith))
      exact (norm_add_le _ _).trans (by linarith)
    rw [hsplit, map_sum]
    calc ‖∑ a : Fin r, τ.toGNS ((v a - f a a₀) * (u₀ * f a₀ a) +
            f a a₀ * ((u₀ - f a₀ a₀) * f a₀ a))‖
        ≤ ∑ a : Fin r, ‖τ.toGNS ((v a - f a a₀) * (u₀ * f a₀ a) +
            f a a₀ * ((u₀ - f a₀ a₀) * f a₀ a))‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin r, (225 * (r : ℝ) * c) := Finset.sum_le_sum fun a _ ↦ hterm a
      _ = 225 * (r : ℝ) ^ 2 * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < 250 * (r : ℝ) ^ 2 * c := by nlinarith [sq_pos_of_pos hr_posR]
      _ ≤ ε := hc_le_eps
  let E' : Fin (r * m) → Fin (r * m) → A := fun p q ↦
    star w * φ (V.val * Matrix.single p q 1 * V.valᴴ) * w
  have hE'_map : ∀ B : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
      matrixUnitsMap E' B = star w * φ (V.val * B * V.valᴴ) * w := fun B ↦ by
    have hB : B = ∑ p : Fin (r * m), ∑ q : Fin (r * m), B p q • Matrix.single p q 1 := by
      ext i j
      rw [Matrix.sum_apply, Finset.sum_eq_single i]
      · rw [Matrix.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro q _ hqj; simp [hqj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro p _ hpi
        rw [Matrix.sum_apply]
        refine Finset.sum_eq_zero fun q _ ↦ by simp [hpi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hVBV : V.val * B * V.valᴴ =
        ∑ p : Fin (r * m), ∑ q : Fin (r * m),
          B p q • (V.val * Matrix.single p q 1 * V.valᴴ) := by
      conv_lhs => rw [hB]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have hlin : ∀ (s : Finset (Fin (r * m)))
        (F : Fin (r * m) → Matrix (Fin (r * m)) (Fin (r * m)) ℂ),
        φ (∑ k ∈ s, F k) = ∑ k ∈ s, φ (F k) := fun s F ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp [hφ_zero]
      | @insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hφ_add, ih]
    have hφVBV : φ (V.val * B * V.valᴴ) =
        ∑ p : Fin (r * m), ∑ q : Fin (r * m),
          B p q • φ (V.val * Matrix.single p q 1 * V.valᴴ) := by
      rw [hVBV, hlin]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hlin]
      exact Finset.sum_congr rfl fun q _ ↦ hφ_smul _ _
    rw [hφVBV, Finset.mul_sum _ _ (star w), Finset.sum_mul _ _ w, matrixUnitsMap_eq]
    dsimp only [E']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum _ _ (star w), Finset.sum_mul _ _ w]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
  refine ⟨w, E', hw_star_w, hw_w_star, hw_approx, ?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    dsimp only [E']
    rw [star_mul, star_mul, star_star, ← hφ_star,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    have hsing : (Matrix.single p q (1 : ℂ))ᴴ = Matrix.single q p 1 := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    rw [hsing, mul_assoc]
  · intro p q s' t
    dsimp only [E']
    calc star w * φ (V.val * Matrix.single p q 1 * V.valᴴ) * w *
          (star w * φ (V.val * Matrix.single s' t 1 * V.valᴴ) * w)
        = star w * φ (V.val * Matrix.single p q 1 * V.valᴴ) * (w * star w) *
            φ (V.val * Matrix.single s' t 1 * V.valᴴ) * w := by simp only [mul_assoc]
      _ = star w * (φ (V.val * Matrix.single p q 1 * V.valᴴ) *
            φ (V.val * Matrix.single s' t 1 * V.valᴴ)) * w := by
          rw [hw_w_star, hmul_1]; simp only [mul_assoc]
      _ = if q = s' then star w * φ (V.val * Matrix.single p t 1 * V.valᴴ) * w else 0 := by
          rw [← hφ_mul]
          have hmul : V.val * Matrix.single p q 1 * V.valᴴ *
              (V.val * Matrix.single s' t 1 * V.valᴴ) =
              V.val * (Matrix.single p q 1 * Matrix.single s' t 1) * V.valᴴ := by
            calc V.val * Matrix.single p q 1 * V.valᴴ * (V.val * Matrix.single s' t 1 * V.valᴴ)
                = V.val * Matrix.single p q 1 *
                    (V.valᴴ * V.val) * Matrix.single s' t 1 * V.valᴴ := by
                  simp only [Matrix.mul_assoc]
              _ = V.val * (Matrix.single p q 1 * Matrix.single s' t 1) * V.valᴴ := by
                  rw [hV_sm]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          rw [hmul]
          by_cases hqs : q = s'
          · subst hqs
            rw [Matrix.single_mul_single_same, mul_one]; simp only [↓reduceIte]
          · have hzero : Matrix.single p q (1 : ℂ) * Matrix.single s' t 1 = 0 := by
              ext i j
              rw [Matrix.mul_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              simp only [Matrix.single_apply]
              split_ifs <;> simp_all
            rw [hzero]
            simp [hqs, hφ_zero]
  · have h1 : ∑ p : Fin (r * m), E' p p = matrixUnitsMap E' 1 := (matrixUnitsMap_one E' rfl).symm
    rw [h1, hE'_map 1, Matrix.mul_one, hV_ms, hφ_one, hmul_1, hw_star_w]
  · intro a b
    have hsum_map : ∑ t : Fin m, E' (finProdFinEquiv (a, t)) (finProdFinEquiv (b, t)) =
        matrixUnitsMap E' (blockShift hr a * (blockShift hr b)ᴴ) := by
      rw [blockShift_mul_conjTranspose]
      have hlin : ∀ (s : Finset (Fin m)) (F : Fin m → Matrix (Fin (r * m)) (Fin (r * m)) ℂ),
          matrixUnitsMap E' (∑ t ∈ s, F t) = ∑ t ∈ s, matrixUnitsMap E' (F t) := fun s F ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp [matrixUnitsMap_zero]
        | @insert t s ht ih =>
            rw [Finset.sum_insert ht, Finset.sum_insert ht, matrixUnitsMap_add, ih]
      rw [hlin]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [matrixUnitsMap_single, one_smul]
    rw [hsum_map, hE'_map,
      show V.val * (blockShift hr a * (blockShift hr b)ᴴ) * V.valᴴ = g a b from rfl,
      ← hw_conj_f a b]
    calc star w * (w * f a b * star w) * w
        = (star w * w) * f a b * (star w * w) := by simp only [mul_assoc]
      _ = f a b := by rw [hw_star_w, h1_mul, hmul_1]
  · intro B
    refine ⟨V.valᴴ * B * V.val, ?_⟩
    rw [hE'_map]
    have h1 : V.val * (V.valᴴ * B * V.val) * V.valᴴ = B := by
      calc V.val * (V.valᴴ * B * V.val) * V.valᴴ
          = (V.val * V.valᴴ) * B * (V.val * V.valᴴ) := by simp only [Matrix.mul_assoc]
        _ = B := by rw [hV_ms, Matrix.one_mul, Matrix.mul_one]
    rw [h1]

end AbstractGlimmPerturbation


section ConcreteMatrixPerturbation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Polar partial isometry between two equal-dimension projections `P, Q ∈ M` satisfying
`u^* u = Q`, `u u^* = P`, and `‖u - Q‖₂ ≤ 2 ‖P - Q‖₂`. -/
theorem exists_polar_partialIsometry_between {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {P Q : M} (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hDPQ : D P = D Q) :
    ∃ u : M, star u * u = Q ∧ u * star u = P ∧
      ‖τ.toGNS (u - Q)‖ ≤ 2 * ‖τ.toGNS (P - Q)‖ := by
  have hD := hT.2.2.1
  let X : M := P * Q
  have hXQ : X * Q = X := by dsimp only [X]; rw [mul_assoc, hQ.isIdempotentElem.eq]
  have hPX : P * X = X := by dsimp only [X]; rw [← mul_assoc, hP.isIdempotentElem.eq]
  let T : H →L[ℂ] H := X.val
  let W : M := ⟨T.polarFactor, M.polarFactor_mem X.property⟩
  let A : M := CFC.sqrt (star X * X)
  have hA_nn : 0 ≤ A := CFC.sqrt_nonneg (star X * X)
  have hA_sa : IsSelfAdjoint A := hA_nn.isSelfAdjoint
  have hA_sq : A * A = star X * X := CFC.sqrt_mul_sqrt_self (star X * X) (star_mul_self_nonneg X)
  have hA_eq : (A : H →L[ℂ] H) = T.modulus := by
    have h1 : (A : H →L[ℂ] H) * (A : H →L[ℂ] H) = T.modulus * T.modulus :=
      (congrArg Subtype.val hA_sq).trans T.modulus_comp_modulus.symm
    exact (CFC.mul_self_eq_mul_self_iff (A : H →L[ℂ] H) T.modulus
      (Subtype.coe_le_coe.mpr hA_nn) T.modulus_nonneg).mp h1
  have hWA : W * A = X := by
    apply Subtype.ext; change T.polarFactor ∘L (A : H →L[ℂ] H) = T
    rw [hA_eq]; exact T.polarFactor_comp_modulus
  have hker_sub : ∀ ξ : H, (1 - Q.val) ξ ∈ T.ker := fun ξ ↦ by
    rw [LinearMap.mem_ker]
    have h0 : X * (1 - Q) = 0 := by rw [mul_sub, mul_one, hXQ, sub_self]
    exact DFunLike.congr_fun (congrArg Subtype.val h0) ξ
  have hWQ : W * Q = W := by
    have h0 : W * (1 - Q) = 0 := by
      apply Subtype.ext; ext ξ; change T.polarFactor ((1 - Q.val) ξ) = 0
      exact T.polarFactor_apply_of_mem_ker (hker_sub ξ)
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  have hPW : P * W = W := by
    have h0 : (1 - P) * W = 0 := by
      apply Subtype.ext; ext ξ
      have hrng : T.polarFactor ξ ∈ T.range.topologicalClosure := by
        rw [← T.range_polarFactor]; exact ⟨ξ, rfl⟩
      have hsub : T.range.topologicalClosure ≤ (1 - P.val).ker := by
        refine T.range.topologicalClosure_minimal ?_ ((1 - P.val).isClosed_ker)
        rintro _ ⟨η, rfl⟩
        rw [LinearMap.mem_ker]
        have h1 : (1 - P) * X = 0 := by rw [sub_mul, one_mul, hPX, sub_self]
        exact DFunLike.congr_fun (congrArg Subtype.val h1) η
      exact hsub hrng
    rw [sub_mul, one_mul, sub_eq_zero] at h0; exact h0.symm
  have hAQ : A * Q = A := by
    have h0 : A * (1 - Q) = 0 := by
      apply Subtype.ext; ext ξ; change (A : H →L[ℂ] H) ((1 - Q.val) ξ) = 0
      rw [hA_eq]
      have hmem : (1 - Q.val) ξ ∈ T.modulus.ker := T.ker_modulus.symm ▸ hker_sub ξ
      exact hmem
    rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0.symm
  have hQA : Q * A = A := by
    have h := congrArg star hAQ
    rwa [star_mul, hQ.isSelfAdjoint.star_eq, hA_sa.star_eq] at h
  have hW_src : IsStarProjection (star W * W) := by
    have hpi := T.isPartialIsometry_polarFactor.isStarProjection_adjoint_comp_self
    exact ⟨Subtype.ext hpi.isIdempotentElem, Subtype.ext hpi.isSelfAdjoint⟩
  have hW_rng : IsStarProjection (W * star W) := by
    have hpi := T.isPartialIsometry_polarFactor.isStarProjection_comp_adjoint
    exact ⟨Subtype.ext hpi.isIdempotentElem, Subtype.ext hpi.isSelfAdjoint⟩
  have hW_src_A : (star W * W) * A = A := by
    have hA_src : A * (star W * W) = A := by
      apply Subtype.ext; ext ξ
      change (A : H →L[ℂ] H) ((T.polarFactor.adjoint ∘L T.polarFactor) ξ) = (A : H →L[ℂ] H) ξ
      rw [hA_eq, T.adjoint_polarFactor_comp_polarFactor]
      have hmem : ξ - T.kerᗮ.starProjection ξ ∈ T.modulus.ker := by
        rw [T.ker_modulus]
        have horth := Submodule.sub_starProjection_mem_orthogonal (K := T.kerᗮ) ξ
        rwa [Submodule.orthogonal_orthogonal] at horth
      have h0 : T.modulus (ξ - T.kerᗮ.starProjection ξ) = 0 := hmem
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
    have h := congrArg star hA_src
    rwa [star_mul, hW_src.isSelfAdjoint.star_eq, hA_sa.star_eq] at h
  have hW_le_Q : StarProjection.ProjLe (star W * W) Q := by
    rw [StarProjection.projLe_iff, mul_assoc, hWQ]
  have hW_le_P : StarProjection.ProjLe (W * star W) P := by
    rw [StarProjection.projLe_iff]
    have hstarPW : star W * P = star W := by
      have h := congrArg star hPW; rwa [star_mul, hP.isSelfAdjoint.star_eq] at h
    rw [mul_assoc, hstarPW]
  let Qrem : M := Q - star W * W
  let Prem : M := P - W * star W
  have hQrem : IsStarProjection Qrem := projLe_isStarProjection_sub hQ hW_src hW_le_Q
  have hPrem : IsStarProjection Prem := projLe_isStarProjection_sub hP hW_rng hW_le_P
  have hQrem_orth : (star W * W) * Qrem = 0 := by
    dsimp only [Qrem]; rw [mul_sub, hW_le_Q.mul_eq, hW_src.isIdempotentElem.eq, sub_self]
  have hPrem_orth : (W * star W) * Prem = 0 := by
    dsimp only [Prem]; rw [mul_sub, hW_le_P.mul_eq, hW_rng.isIdempotentElem.eq, sub_self]
  have hD_rem : D Qrem = D Prem := by
    have hD_eq : D (star W * W) = D (W * star W) :=
      hD.congr_of_murrayVonNeumannEquiv hW_src hW_rng
        (StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨W, rfl, rfl⟩)
    have hsumQ : D (star W * W) + D Qrem = D Q := by
      rw [← hD.map_add_of_mul_eq_zero hW_src hQrem hQrem_orth]; congr 1; dsimp only [Qrem]; abel
    have hsumP : D (W * star W) + D Prem = D P := by
      rw [← hD.map_add_of_mul_eq_zero hW_rng hPrem hPrem_orth]; congr 1; dsimp only [Prem]; abel
    have hne : D (star W * W) ≠ ⊤ := by
      have hDQ_le1 : D Q ≤ 1 := by
        have hm : D Q ∈ StarProjection.dimensionRange M D :=
          StarProjection.mem_dimensionRange_iff.mpr ⟨Q, hQ, rfl⟩
        rwa [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
      have hle : D (star W * W) ≤ 1 := by rw [← hsumQ] at hDQ_le1; exact le_self_add.trans hDQ_le1
      exact (hle.trans_lt ENNReal.one_lt_top).ne
    have hadd : D (star W * W) + D Qrem = D (star W * W) + D Prem := by
      rw [hsumQ, hD_eq, hsumP, hDPQ]
    exact (ENNReal.add_right_inj hne).mp hadd
  obtain ⟨W', hW'_star, hW'_mul, hW'_left, hW'_right⟩ :=
    exists_partialIsometry_of_dimension_eq hT hQrem hPrem hD_rem
  let u : M := W + W'
  have hW_pi : W * (star W * W) = W :=
    Subtype.ext T.isPartialIsometry_polarFactor.comp_adjoint_comp
  have hWW'_star : star W * W' = 0 := by
    have hstarW_rng : star W * (W * star W) = star W := by
      have h := congrArg star hW_pi
      simpa only [star_mul, star_star, mul_assoc] using h
    calc star W * W' = (star W * (W * star W)) * (Prem * W') := by rw [hstarW_rng, hW'_left]
      _ = star W * ((W * star W) * Prem) * W' := by simp only [mul_assoc]
      _ = 0 := by rw [hPrem_orth, mul_zero, zero_mul]
  have hW_W'_mul : W * star W' = 0 := by
    have hstarW'_Qrem : Qrem * star W' = star W' := by
      have h := congrArg star hW'_right
      rwa [star_mul, hQrem.isSelfAdjoint.star_eq] at h
    calc W * star W' = (W * (star W * W)) * (Qrem * star W') := by rw [hW_pi, hstarW'_Qrem]
      _ = W * ((star W * W) * Qrem) * star W' := by simp only [mul_assoc]
      _ = 0 := by rw [hQrem_orth, mul_zero, zero_mul]
  have hu_src : star u * u = Q := by
    have hW'W : star W' * W = 0 := by
      have h := congrArg star hWW'_star; simpa [star_mul] using h
    dsimp only [u]
    rw [star_add, add_mul, mul_add, mul_add, hWW'_star, hW'W, hW'_star, add_zero, zero_add]
    dsimp only [Qrem]; abel
  have hu_rng : u * star u = P := by
    have hW'W : W' * star W = 0 := by
      have h := congrArg star hW_W'_mul; simpa [star_mul] using h
    dsimp only [u]
    rw [star_add, add_mul, mul_add, mul_add, hW_W'_mul, hW'W, hW'_mul, add_zero, zero_add]
    dsimp only [Prem]; abel
  have huQ : u * Q = u := by
    have hQrem_le := projLe_sub_left hQ hW_src hW_le_Q
    dsimp only [u]; rw [add_mul, hWQ, ← hW'_right, mul_assoc, hQrem_le.mul_eq]
  have huA : u * A = X := by
    have hQremA : Qrem * A = 0 := by dsimp only [Qrem]; rw [sub_mul, hQA, hW_src_A, sub_self]
    have hW'A : W' * A = 0 := by
      calc W' * A = (W' * Qrem) * A := by rw [hW'_right]
        _ = W' * (Qrem * A) := by rw [mul_assoc]
        _ = 0 := by rw [hQremA, mul_zero]
    dsimp only [u]; rw [add_mul, hWA, hW'A, add_zero]
  exact ⟨u, hu_src, hu_rng,
    polar_partialIsometry_norm_le (norm_toGNS_mul_left_vn τ) (norm_toGNS_mul_right_vn hτ)
      hP hQ hA_nn hA_sq hAQ hQA hu_src huQ huA⟩

/-- **Glimm unitary perturbation of matrix units**: if `r × r` unital matrix units `f` are
approximately contained in `r * m × r * m` unital matrix units `E` in `‖·‖₂`, then a unitary
`w ∈ M` close to `1` conjugates `E` into aligned `r * m × r * m` matrix units `E'` whose
block-diagonal sums recover `f` exactly. -/
theorem exists_unitary_conj_matrixUnits_into {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    {f : Fin r → Fin r → M}
    (hf_star : ∀ a b, star (f a b) = f b a)
    (hf_mul : ∀ a b c d, f a b * f c d = if b = c then f a d else 0)
    (hf_sum : ∑ a : Fin r, f a a = 1)
    {E : Fin (r * m) → Fin (r * m) → M}
    (hE_star : ∀ p q, star (E p q) = E q p)
    (hE_mul : ∀ p q s t, E p q * E s t = if q = s then E p t else 0)
    (hE_sum : ∑ p : Fin (r * m), E p p = 1)
    {ε : ℝ} (hε : 0 < ε)
    (happrox : ∀ a : Fin r, ∃ B : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
      ‖τ.toGNS (f a ⟨0, hr⟩ - matrixUnitsMap E B)‖ <
        (min 1 (ε / (250 * (r : ℝ) ^ 2))) ^ 2) :
    ∃ (w : M) (E' : Fin (r * m) → Fin (r * m) → M),
      star w * w = 1 ∧ w * star w = 1 ∧
      ‖τ.toGNS (w - 1)‖ < ε ∧
      (∀ p q, star (E' p q) = E' q p) ∧
      (∀ p q s t, E' p q * E' s t = if q = s then E' p t else 0) ∧
      (∑ p : Fin (r * m), E' p p = 1) ∧
      (∀ a b : Fin r, ∑ t : Fin m,
        E' (finProdFinEquiv (a, t)) (finProdFinEquiv (b, t)) = f a b) ∧
      (∀ B : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
        ∃ B' : Matrix (Fin (r * m)) (Fin (r * m)) ℂ,
          matrixUnitsMap E' B' = star w * matrixUnitsMap E B * w) := by
  have hpolar : ∀ P : M, IsStarProjection P → τ P = τ (f ⟨0, hr⟩ ⟨0, hr⟩) →
      ∃ u : M, star u * u = f ⟨0, hr⟩ ⟨0, hr⟩ ∧ u * star u = P ∧
        ‖τ.toGNS (u - f ⟨0, hr⟩ ⟨0, hr⟩)‖ ≤ 2 * ‖τ.toGNS (P - f ⟨0, hr⟩ ⟨0, hr⟩)‖ := by
    intro P hP hτP
    have hf0 : IsStarProjection (f ⟨0, hr⟩ ⟨0, hr⟩) :=
      ⟨by change f _ _ * f _ _ = _; rw [hf_mul]; simp only [↓reduceIte], hf_star _ _⟩
    have hD_eq : D P = D (f ⟨0, hr⟩ ⟨0, hr⟩) := by
      have hre := congrArg Complex.re hτP
      rw [hτ_proj P hP, hτ_proj _ hf0, Complex.ofReal_re, Complex.ofReal_re] at hre
      have hP_ne : D P ≠ ⊤ := by
        have hm : D P ∈ StarProjection.dimensionRange M D :=
          StarProjection.mem_dimensionRange_iff.mpr ⟨P, hP, rfl⟩
        rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
        exact (hm.trans_lt ENNReal.one_lt_top).ne
      have hf_ne : D (f ⟨0, hr⟩ ⟨0, hr⟩) ≠ ⊤ := by
        have hm : D (f ⟨0, hr⟩ ⟨0, hr⟩) ∈ StarProjection.dimensionRange M D :=
          StarProjection.mem_dimensionRange_iff.mpr ⟨_, hf0, rfl⟩
        rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
        exact (hm.trans_lt ENNReal.one_lt_top).ne
      exact (ENNReal.toReal_eq_toReal_iff' hP_ne hf_ne).mp hre
    exact exists_polar_partialIsometry_between hT hτ hP hf0 hD_eq
  exact glimm_perturbation_abstract hτ.map_mul_comm one_mul mul_one hτ.map_one
    (norm_toGNS_mul_left_vn τ) (norm_toGNS_mul_right_vn hτ) (norm_toGNS_star_vn hτ)
    (norm_apply_le_toGNS_vn hτ) hr hm hf_star hf_mul hf_sum hE_star hE_mul hE_sum
    (norm_condExpMatrix_le (Nat.mul_pos hr hm) hτ hE_star hE_mul hE_sum) hpolar hε happrox

end ConcreteMatrixPerturbation

end VonNeumannAlgebra

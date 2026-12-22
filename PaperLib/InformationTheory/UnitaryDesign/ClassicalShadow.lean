module

public import PaperLib.InformationTheory.UnitaryDesign.ThreeDesignTwirl

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Empirical Classical-Shadow Channels and Unitary 2- and 3-Design Moment Bounds

Empirical classical-shadow measurement channels over finite ensembles in `Matrix d d ℂ`, their
exact depolarizing formula `(|d| + 1)⁻¹ • (O + O.trace • 1)` and linear inversion
`twoDesignShadowInverse` over unitary `2`-designs, and the empirical shadow third-moment
contraction and Hermitian bounds over unitary `3`-designs, proved under standard Lean axioms.

## Main declarations
* `Matrix.empiricalShadowChannel`: empirical classical-shadow channel over `S`, with linearity,
  `⋆`-equivariance, trace symmetry, positivity, unitality, and trace preservation.
* `Matrix.empiricalShadowChannel_eq_of_isUnitaryDesign_two`, `Matrix.twoDesignShadowInverse`,
  `Matrix.empiricalShadowChannel_twoDesignShadowInverse`,
  `Matrix.twoDesignShadowInverse_empiricalShadowChannel`: `2`-design depolarizing identity and
  two-sided linear inversion.
* `Matrix.empiricalShadowThirdMoment`,
  `Matrix.empiricalShadowThirdMoment_eq_of_isUnitaryDesign_three`,
  `Matrix.empiricalShadowThirdMoment_twoDesignShadowInverse_eq`,
  `Matrix.empiricalShadowThirdMoment_twoDesignShadowInverse_le_three_trace_sq`,
  `Matrix.empiricalShadowThirdMoment_twoDesignShadowInverse_le_of_trace_eq_zero`: exact `3`-design
  third-moment trace contraction and universal / traceless Hermitian shadow bounds.

## References

* Mohsen Heidari, Wojciech Szpankowski, *New Bounds on Quantum Sample Complexity of Measurement
  Classes*, arXiv:2408.12683 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Empirical classical-shadow measurement channel -/

section EmpiricalShadowChannel

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Uniform empirical classical-shadow measurement channel over `S : Finset (Matrix d d ℂ)`. -/
def empiricalShadowChannel (S : Finset (Matrix d d ℂ)) (O : Matrix d d ℂ) : Matrix d d ℂ :=
  (S.card : ℂ)⁻¹ • ∑ V ∈ S, ∑ j : d, ((Vᴴ * O * V) j j) • (V * Matrix.single j j 1 * Vᴴ)

/-- Definitional expansion of `Matrix.empiricalShadowChannel`. -/
theorem empiricalShadowChannel_def (S : Finset (Matrix d d ℂ)) (O : Matrix d d ℂ) :
    empiricalShadowChannel S O =
      (S.card : ℂ)⁻¹ • ∑ V ∈ S, ∑ j : d,
        ((Vᴴ * O * V) j j) • (V * Matrix.single j j 1 * Vᴴ) := by rfl

/-- The empirical classical-shadow channel over the empty ensemble is `0`. -/
@[simp, grind =] theorem empiricalShadowChannel_empty (O : Matrix d d ℂ) :
    empiricalShadowChannel (∅ : Finset (Matrix d d ℂ)) O = 0 := by simp [empiricalShadowChannel_def]

/-- The empirical classical-shadow channel maps `0` to `0`. -/
@[simp] theorem empiricalShadowChannel_zero (S : Finset (Matrix d d ℂ)) :
    empiricalShadowChannel S (0 : Matrix d d ℂ) = 0 := by simp [empiricalShadowChannel_def]

/-- The empirical classical-shadow channel is additive in the input matrix `O`. -/
theorem empiricalShadowChannel_add (S : Finset (Matrix d d ℂ)) (O₁ O₂ : Matrix d d ℂ) :
    empiricalShadowChannel S (O₁ + O₂) =
      empiricalShadowChannel S O₁ + empiricalShadowChannel S O₂ := by
  simp only [empiricalShadowChannel_def, mul_add, add_mul, Matrix.add_apply, add_smul,
    Finset.sum_add_distrib, smul_add]

/-- The empirical classical-shadow channel is `ℂ`-homogeneous in the input matrix `O`. -/
theorem empiricalShadowChannel_smul (S : Finset (Matrix d d ℂ)) (c : ℂ) (O : Matrix d d ℂ) :
    empiricalShadowChannel S (c • O) = c • empiricalShadowChannel S O := by
  rw [empiricalShadowChannel_def, empiricalShadowChannel_def]
  have hterm (V : Matrix d d ℂ) (j : d) :
      ((Vᴴ * (c • O) * V) j j) • (V * Matrix.single j j 1 * Vᴴ) =
        c • (((Vᴴ * O * V) j j) • (V * Matrix.single j j 1 * Vᴴ)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_smul]
  simp_rw [hterm, ← Finset.smul_sum]; exact smul_comm _ _ _

/-- The empirical classical-shadow channel commutes with conjugate transposition. -/
@[simp] theorem empiricalShadowChannel_conjTranspose (S : Finset (Matrix d d ℂ))
    (O : Matrix d d ℂ) : (empiricalShadowChannel S O)ᴴ = empiricalShadowChannel S Oᴴ := by
  simp only [empiricalShadowChannel_def, conjTranspose_smul, conjTranspose_sum]
  have hcard : star ((S.card : ℂ)⁻¹) = (S.card : ℂ)⁻¹ := by simp [star_inv₀]
  rw [hcard]; congr 1; refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hct : (Vᴴ * O * V)ᴴ = Vᴴ * Oᴴ * V := by simp [conjTranspose_mul, Matrix.mul_assoc]
  have hcoeff : star ((Vᴴ * O * V) j j) = (Vᴴ * Oᴴ * V) j j := by rw [← conjTranspose_apply, hct]
  have hproj : (V * Matrix.single j j (1 : ℂ) * Vᴴ)ᴴ = V * Matrix.single j j 1 * Vᴴ := by
    simp [conjTranspose_mul, conjTranspose_single, Matrix.mul_assoc]
  rw [hcoeff, hproj]

private lemma unitary_mul_eq_one {V : Matrix d d ℂ} (hV : V ∈ Matrix.unitaryGroup d ℂ) :
    Vᴴ * V = 1 ∧ V * Vᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact ⟨Unitary.star_mul_self_of_mem hV, Unitary.mul_star_self_of_mem hV⟩

private lemma trace_mul_conj_single_one (A V : Matrix d d ℂ) (j : d) :
    (A * (V * Matrix.single j j (1 : ℂ) * Vᴴ)).trace = (Vᴴ * A * V) j j := by
  have hcyc : (A * (V * Matrix.single j j (1 : ℂ) * Vᴴ)).trace =
      ((Vᴴ * A * V) * Matrix.single j j (1 : ℂ)).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]; simp [Matrix.mul_assoc]
  rw [hcyc, trace]; simp only [diag_apply]
  have hdiag (i : d) : ((Vᴴ * A * V) * Matrix.single j j (1 : ℂ)) i i =
      if i = j then (Vᴴ * A * V) j j else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij, hij.symm]
  simp_rw [hdiag]; simp

/-- Over any nonempty finite subset `S` of `Matrix.unitaryGroup d ℂ`, `empiricalShadowChannel S` is
unital (`empiricalShadowChannel S 1 = 1`). -/
theorem empiricalShadowChannel_one_of_unitary {S : Finset (Matrix d d ℂ)} (hne : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) : empiricalShadowChannel S 1 = 1 := by
  have hsum : (∑ j : d, Matrix.single j j (1 : ℂ)) = (1 : Matrix d d ℂ) := by
    ext a b; rw [Matrix.sum_apply]; rcases eq_or_ne a b with rfl | hab <;> simp [single_apply, *]
  rw [empiricalShadowChannel_def]
  have hV : ∀ V ∈ S,
      (∑ j : d, ((Vᴴ * (1 : Matrix d d ℂ) * V) j j) • (V * Matrix.single j j 1 * Vᴴ)) = 1 := by
    intro V hVS; rcases unitary_mul_eq_one (hU V hVS) with ⟨hVV, hVV'⟩
    simp only [Matrix.mul_one, hVV, one_apply_eq, one_smul]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, Matrix.mul_one, hVV']
  rw [Finset.sum_congr rfl hV, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_smul]

/-- Over any nonempty finite subset `S` of `Matrix.unitaryGroup d ℂ`, `empiricalShadowChannel S`
preserves matrix trace. -/
theorem trace_empiricalShadowChannel_of_unitary {S : Finset (Matrix d d ℂ)} (hne : S.Nonempty)
    (hU : ∀ V ∈ S, V ∈ Matrix.unitaryGroup d ℂ) (O : Matrix d d ℂ) :
    (empiricalShadowChannel S O).trace = O.trace := by
  rw [empiricalShadowChannel_def, trace_smul, trace_sum]
  have hV : ∀ V ∈ S,
      (∑ j : d, ((Vᴴ * O * V) j j) • (V * Matrix.single j j 1 * Vᴴ)).trace = O.trace := by
    intro V hVS; rcases unitary_mul_eq_one (hU V hVS) with ⟨hVV, hVV'⟩
    have htrj (j : d) : (V * Matrix.single j j (1 : ℂ) * Vᴴ).trace = 1 := by
      have h1 := trace_mul_conj_single_one (1 : Matrix d d ℂ) V j
      rwa [Matrix.one_mul, Matrix.mul_one, hVV, one_apply_eq] at h1
    rw [trace_sum]; simp only [trace_smul, htrj, smul_eq_mul, mul_one]
    change (Vᴴ * O * V).trace = O.trace
    rw [trace_mul_comm, ← Matrix.mul_assoc, hVV', Matrix.one_mul]
  rw [Finset.sum_congr rfl hV, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_mul]

/-- The empirical classical-shadow channel is symmetric with respect to `(A, B) ↦ (A * B).trace`. -/
theorem trace_mul_empiricalShadowChannel (S : Finset (Matrix d d ℂ)) (A B : Matrix d d ℂ) :
    (A * empiricalShadowChannel S B).trace = (empiricalShadowChannel S A * B).trace := by
  have hexpand (X Y : Matrix d d ℂ) : (X * empiricalShadowChannel S Y).trace =
      (S.card : ℂ)⁻¹ * ∑ V ∈ S, ∑ j : d, (Vᴴ * Y * V) j j * (Vᴴ * X * V) j j := by
    rw [empiricalShadowChannel_def, Matrix.mul_smul, trace_smul, smul_eq_mul, Finset.mul_sum,
      trace_sum]
    congr 1; refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [Finset.mul_sum, trace_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_conj_single_one]
  rw [trace_mul_comm (empiricalShadowChannel S A) B, hexpand A B, hexpand B A]
  congr 1; exact Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The empirical classical-shadow channel preserves Hermiticity. -/
theorem IsHermitian.empiricalShadowChannel {O : Matrix d d ℂ} (hO : O.IsHermitian)
    (S : Finset (Matrix d d ℂ)) : (Matrix.empiricalShadowChannel S O).IsHermitian := by
  rw [IsHermitian, empiricalShadowChannel_conjTranspose, hO.eq]

/-- The empirical classical-shadow channel preserves positive semidefiniteness. -/
theorem PosSemidef.empiricalShadowChannel {O : Matrix d d ℂ} (hO : O.PosSemidef)
    (S : Finset (Matrix d d ℂ)) : (Matrix.empiricalShadowChannel S O).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hO.isHermitian.empiricalShadowChannel S) fun x ↦ ?_
  rw [empiricalShadowChannel_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine mul_nonneg (by simp) ?_
  rw [sum_mulVec, dotProduct_sum]; refine Finset.sum_nonneg fun V _ ↦ ?_
  rw [sum_mulVec, dotProduct_sum]; refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hdiag : 0 ≤ (Vᴴ * O * V) j j := by
    have hpsd := (hO.conjTranspose_mul_mul_same V).dotProduct_mulVec_nonneg (Pi.single j 1)
    rwa [show star (Pi.single j (1 : ℂ)) ⬝ᵥ ((Vᴴ * O * V) *ᵥ Pi.single j 1) = (Vᴴ * O * V) j j by
      simp [mulVec_single]] at hpsd
  have hidem : Matrix.single j j (1 : ℂ) * (Matrix.single j j (1 : ℂ))ᴴ = Matrix.single j j 1 := by
    rw [conjTranspose_single, star_one, single_mul_single_same, mul_one]
  rw [show V * Matrix.single j j (1 : ℂ) * Vᴴ =
      (V * Matrix.single j j 1) * (V * Matrix.single j j 1)ᴴ by
    symm; simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.single j j 1), hidem]]
  exact mul_nonneg hdiag
    ((posSemidef_self_mul_conjTranspose (V * Matrix.single j j 1)).dotProduct_mulVec_nonneg x)

end EmpiricalShadowChannel

/-! ### 2. Exact `2`-design depolarizing channel and linear shadow inversion -/

section TwoDesignShadowPrelim

variable {d : Type*} [Fintype d]

private lemma conjTranspose_mul_mul_diag_apply (V O : Matrix d d ℂ) (j : d) :
    (Vᴴ * O * V) j j = ∑ x : d, ∑ y : d, star (V x j) * O x y * V y j := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]; rw [Finset.sum_comm]

private lemma mul_ite_one_zero {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (z : ℂ) :
    z * (if P then (1 : ℂ) else 0) = if Q then z else 0 := by
  by_cases hQ : Q
  · rw [ite_eq_left_iff.mpr fun hp ↦ False.elim (hp (h.mpr hQ)),
      ite_eq_left_iff.mpr fun hq ↦ False.elim (hq hQ), mul_one]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hQ (h.mp hp)),
      ite_eq_right_iff.mpr fun hq ↦ False.elim (hQ hq), mul_zero]

private lemma sum_ite_eq_univ {α : Type*} [Fintype α] [DecidableEq α] (a : α) (f : α → ℂ) :
    (∑ x : α, if x = a then f x else 0) = f a := by
  rw [Finset.sum_ite_eq' Finset.univ a]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ a))

private lemma sum_sum_mul_div {α β : Type*} [Fintype α] [Fintype β] (f g : α → β → ℂ) (c : ℂ) :
    (∑ x : α, ∑ y : β, f x y * (g x y / c)) = (∑ x : α, ∑ y : β, f x y * g x y) / c := by
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ ↦ (mul_div_assoc _ _ _).symm

private lemma sum_sum_mul_add {α β : Type*} [Fintype α] [Fintype β] (f g h : α → β → ℂ) :
    (∑ x : α, ∑ y : β, f x y * (g x y + h x y)) =
      (∑ x : α, ∑ y : β, f x y * g x y) + (∑ x : α, ∑ y : β, f x y * h x y) := by
  simp_rw [mul_add, Finset.sum_add_distrib]

end TwoDesignShadowPrelim

section TwoDesignShadow

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma piKronecker_single_const_conj_entry (V : Matrix d d ℂ) (k : ℕ) (j : d)
    (α β : Fin k → d) :
    (piKronecker (fun _ : Fin k ↦ V) *
        Matrix.single (fun _ : Fin k ↦ j) (fun _ : Fin k ↦ j) (1 : ℂ) *
        (piKronecker (fun _ : Fin k ↦ V))ᴴ) α β =
      (∏ r : Fin k, V (α r) j) * (∏ r : Fin k, star (V (β r) j)) := by
  let cj : Fin k → d := fun _ ↦ j
  simp only [Matrix.mul_apply, piKronecker_conjTranspose, piKronecker_apply, conjTranspose_apply]
  have hinner (σ : Fin k → d) :
      (∑ τ : Fin k → d, (∏ i : Fin k, V (α i) (τ i)) * Matrix.single cj cj (1 : ℂ) τ σ) =
        if σ = cj then ∏ i : Fin k, V (α i) j else 0 := by
    rw [Finset.sum_eq_single cj (fun τ _ hτ ↦ by simp [hτ.symm])
      (fun hcj ↦ False.elim (hcj (Finset.mem_univ _)))]
    simp only [Matrix.single_apply, true_and, eq_comm (a := cj)]
    split_ifs with hσ
    · subst hσ; simp [cj]
    · simp
  rw [Finset.sum_congr rfl fun σ _ ↦ by rw [hinner σ],
    Finset.sum_eq_single cj (fun σ _ hσ ↦ by simp [hσ])
      (fun hcj ↦ False.elim (hcj (Finset.mem_univ _))),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

private lemma mul_single_one_mul_conjTranspose_apply (V : Matrix d d ℂ) (j a b : d) :
    (V * Matrix.single j j (1 : ℂ) * Vᴴ) a b = V a j * star (V b j) := by
  have hleft (k : d) : (V * Matrix.single j j (1 : ℂ)) a k = if k = j then V a j else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj.symm])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
    rcases eq_or_ne k j with rfl | hkj
    · simp
    · simp [hkj, hkj.symm]
  rw [Matrix.mul_apply]; simp_rw [hleft, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ j]; simp [conjTranspose_apply]

private lemma shadow_term_eq_sum_piKronecker_two (V O : Matrix d d ℂ) (j a b : d) :
    (((Vᴴ * O * V) j j) • (V * Matrix.single j j (1 : ℂ) * Vᴴ)) a b =
      ∑ x : d, ∑ y : d, O x y *
        (piKronecker (fun _ : Fin 2 ↦ V) *
          Matrix.single (fun _ : Fin 2 ↦ j) (fun _ : Fin 2 ↦ j) (1 : ℂ) *
          (piKronecker (fun _ : Fin 2 ↦ V))ᴴ) ![y, a] ![x, b] := by
  rw [Matrix.smul_apply, smul_eq_mul, conjTranspose_mul_mul_diag_apply,
    mul_single_one_mul_conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [piKronecker_single_const_conj_entry, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one]; ring

private lemma empiricalShadowChannel_apply_eq_sum_empiricalTensorTwirl_two
    (S : Finset (Matrix d d ℂ)) (O : Matrix d d ℂ) (a b : d) :
    empiricalShadowChannel S O a b =
      ∑ j : d, ∑ x : d, ∑ y : d, O x y *
        empiricalTensorTwirl S 2
          (Matrix.single (fun _ : Fin 2 ↦ j) (fun _ : Fin 2 ↦ j) (1 : ℂ)) ![y, a] ![x, b] := by
  rw [empiricalShadowChannel_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, shadow_term_eq_sum_piKronecker_two]
  conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [empiricalTensorTwirl_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun V _ ↦ by ring

/-- **Exact `2`-design classical-shadow channel formula:** over any unitary `2`-design `S`,
`empiricalShadowChannel S O = ((|d| : ℂ) + 1)⁻¹ • (O + O.trace • 1)`. -/
theorem empiricalShadowChannel_eq_of_isUnitaryDesign_two {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 2 S) (O : Matrix d d ℂ) :
    empiricalShadowChannel S O = ((Fintype.card d : ℂ) + 1)⁻¹ • (O + O.trace • 1) := by
  by_cases hd : Nonempty d
  · ext a b; rw [empiricalShadowChannel_apply_eq_sum_empiricalTensorTwirl_two]
    have hj (j : d) :
        (∑ x : d, ∑ y : d, O x y * empiricalTensorTwirl S 2
            (Matrix.single (fun _ : Fin 2 ↦ j) (fun _ : Fin 2 ↦ j) (1 : ℂ)) ![y, a] ![x, b]) =
          ((O + O.trace • 1) a b) / ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1)) := by
      have htw (x y : d) : empiricalTensorTwirl S 2
            (Matrix.single (fun _ : Fin 2 ↦ j) (fun _ : Fin 2 ↦ j) (1 : ℂ)) ![y, a] ![x, b] =
          ((if y = x ∧ a = b then (1 : ℂ) else 0) + (if y = b ∧ a = x then 1 else 0)) /
            ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1)) := by
        rw [empiricalTensorTwirl_two_single_const_of_isUnitaryDesign hS]; rfl
      refine ((Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [htw x y]).trans
        (sum_sum_mul_div (fun x y ↦ O x y) _ _)).trans ?_
      congr 1; refine (sum_sum_mul_add (fun x y ↦ O x y) _ _).trans ?_
      have ht1 : (∑ x : d, ∑ y : d, O x y * (if y = x ∧ a = b then (1 : ℂ) else 0)) =
          (O.trace • (1 : Matrix d d ℂ)) a b := by
        rcases eq_or_ne a b with rfl | hab
        · have hx (x : d) : (∑ y : d, O x y * (if y = x ∧ a = a then (1 : ℂ) else 0)) = O x x :=
            (Finset.sum_congr rfl fun y _ ↦ mul_ite_one_zero (and_iff_left rfl) (O x y)).trans
              (sum_ite_eq_univ x (fun y ↦ O x y))
          rw [Finset.sum_congr rfl fun x _ ↦ hx x, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
            mul_one, trace]; rfl
        · have hx (x : d) : (∑ y : d, O x y * (if y = x ∧ a = b then (1 : ℂ) else 0)) = 0 :=
            Finset.sum_eq_zero fun y _ ↦ by
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hab h.2), mul_zero]
          rw [Finset.sum_congr rfl fun x _ ↦ hx x, Finset.sum_const_zero, Matrix.smul_apply,
            one_apply_ne hab, smul_eq_mul, mul_zero]
      have ht2 : (∑ x : d, ∑ y : d, O x y * (if y = b ∧ a = x then (1 : ℂ) else 0)) = O a b := by
        have hx (x : d) : (∑ y : d, O x y * (if y = b ∧ a = x then (1 : ℂ) else 0)) =
            if x = a then O a b else 0 := by
          rcases eq_or_ne x a with rfl | hxa
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
            exact (Finset.sum_congr rfl fun y _ ↦
              mul_ite_one_zero (and_iff_left rfl) (O x y)).trans (sum_ite_eq_univ b (fun y ↦ O x y))
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxa h)]
            exact Finset.sum_eq_zero fun y _ ↦ by
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxa h.2.symm), mul_zero]
        exact (Finset.sum_congr rfl fun x _ ↦ hx x).trans (sum_ite_eq_univ a (fun _ ↦ O a b))
      rw [ht1, ht2, Matrix.add_apply, add_comm]
    simp_rw [hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (Fintype.card d)
    rw [Matrix.smul_apply, smul_eq_mul]; field_simp [hcard, hcard1]
  · have : IsEmpty d := not_nonempty_iff.mp hd
    ext a; exact False.elim (IsEmpty.false a)

/-- Linear classical-shadow inversion map `O ↦ ((|d| : ℂ) + 1) • O - O.trace • 1` inverting the
`2`-design measurement channel `empiricalShadowChannel S`. -/
def twoDesignShadowInverse (O : Matrix d d ℂ) : Matrix d d ℂ :=
  ((Fintype.card d : ℂ) + 1) • O - O.trace • 1

/-- Definitional expansion of `Matrix.twoDesignShadowInverse`. -/
theorem twoDesignShadowInverse_def (O : Matrix d d ℂ) :
    twoDesignShadowInverse O = ((Fintype.card d : ℂ) + 1) • O - O.trace • 1 := by rfl

/-- `Matrix.twoDesignShadowInverse` maps `0` to `0`. -/
@[simp] theorem twoDesignShadowInverse_zero : twoDesignShadowInverse (0 : Matrix d d ℂ) = 0 := by
  simp [twoDesignShadowInverse_def]

/-- `Matrix.twoDesignShadowInverse` is additive. -/
theorem twoDesignShadowInverse_add (O₁ O₂ : Matrix d d ℂ) :
    twoDesignShadowInverse (O₁ + O₂) = twoDesignShadowInverse O₁ + twoDesignShadowInverse O₂ := by
  simp only [twoDesignShadowInverse_def, smul_add, trace_add, add_smul]; abel

/-- `Matrix.twoDesignShadowInverse` is `ℂ`-homogeneous. -/
theorem twoDesignShadowInverse_smul (c : ℂ) (O : Matrix d d ℂ) :
    twoDesignShadowInverse (c • O) = c • twoDesignShadowInverse O := by
  rw [twoDesignShadowInverse_def, twoDesignShadowInverse_def, smul_sub, smul_comm, trace_smul,
    smul_eq_mul, mul_smul]

/-- `Matrix.twoDesignShadowInverse` commutes with conjugate transposition. -/
@[simp] theorem twoDesignShadowInverse_conjTranspose (O : Matrix d d ℂ) :
    (twoDesignShadowInverse O)ᴴ = twoDesignShadowInverse Oᴴ := by
  simp only [twoDesignShadowInverse_def, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    trace_conjTranspose]; congr 2; simp

/-- `Matrix.twoDesignShadowInverse` preserves Hermiticity. -/
theorem IsHermitian.twoDesignShadowInverse {O : Matrix d d ℂ} (hO : O.IsHermitian) :
    (Matrix.twoDesignShadowInverse O).IsHermitian := by
  rw [IsHermitian, twoDesignShadowInverse_conjTranspose, hO.eq]

/-- `Matrix.twoDesignShadowInverse` fixes the identity matrix `1`. -/
@[simp] theorem twoDesignShadowInverse_one : twoDesignShadowInverse (1 : Matrix d d ℂ) = 1 := by
  rw [twoDesignShadowInverse_def, trace_one, ← sub_smul]; ring_nf
  exact one_smul ℂ (1 : Matrix d d ℂ)

/-- `Matrix.twoDesignShadowInverse` preserves matrix trace. -/
@[simp] theorem trace_twoDesignShadowInverse (O : Matrix d d ℂ) :
    (twoDesignShadowInverse O).trace = O.trace := by
  rw [twoDesignShadowInverse_def, trace_sub, trace_smul, trace_smul, trace_one, smul_eq_mul,
    smul_eq_mul]; ring

/-- Right-inverse identity: over any unitary `2`-design `S`, `empiricalShadowChannel S` inverts
`twoDesignShadowInverse`. -/
theorem empiricalShadowChannel_twoDesignShadowInverse {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 2 S) (O : Matrix d d ℂ) :
    empiricalShadowChannel S (twoDesignShadowInverse O) = O := by
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (Fintype.card d)
  rw [empiricalShadowChannel_eq_of_isUnitaryDesign_two hS, trace_twoDesignShadowInverse,
    twoDesignShadowInverse_def, sub_add_cancel, smul_smul, inv_mul_cancel₀ hcard1, one_smul]

/-- Left-inverse identity: over any unitary `2`-design `S`, `twoDesignShadowInverse` inverts
`empiricalShadowChannel S`. -/
theorem twoDesignShadowInverse_empiricalShadowChannel {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 2 S) (O : Matrix d d ℂ) :
    twoDesignShadowInverse (empiricalShadowChannel S O) = O := by
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (Fintype.card d)
  rw [empiricalShadowChannel_eq_of_isUnitaryDesign_two hS, twoDesignShadowInverse_smul,
    twoDesignShadowInverse_add, twoDesignShadowInverse_smul, twoDesignShadowInverse_one,
    twoDesignShadowInverse_def, sub_add_cancel, smul_smul, inv_mul_cancel₀ hcard1, one_smul]

end TwoDesignShadow

/-! ### 3. Empirical shadow third moment and `3`-design trace bounds -/

section EmpiricalShadowThirdMomentBasic

variable {d : Type*} [Fintype d]

/-- Empirical third-order classical-shadow moment
`(S.card : ℝ)⁻¹ * ∑ V ∈ S, ∑ j : d, ((Vᴴ * σ * V) j j).re * (((Vᴴ * A * V) j j).re) ^ 2`. -/
def empiricalShadowThirdMoment (S : Finset (Matrix d d ℂ)) (σ A : Matrix d d ℂ) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ V ∈ S, ∑ j : d, ((Vᴴ * σ * V) j j).re * (((Vᴴ * A * V) j j).re) ^ 2

/-- Definitional expansion of `Matrix.empiricalShadowThirdMoment`. -/
theorem empiricalShadowThirdMoment_def (S : Finset (Matrix d d ℂ)) (σ A : Matrix d d ℂ) :
    empiricalShadowThirdMoment S σ A =
      (S.card : ℝ)⁻¹ * ∑ V ∈ S, ∑ j : d,
        ((Vᴴ * σ * V) j j).re * (((Vᴴ * A * V) j j).re) ^ 2 := by rfl

/-- The empirical shadow third moment over the empty ensemble is `0`. -/
@[simp, grind =] theorem empiricalShadowThirdMoment_empty (σ A : Matrix d d ℂ) :
    empiricalShadowThirdMoment (∅ : Finset (Matrix d d ℂ)) σ A = 0 := by
  simp [empiricalShadowThirdMoment_def]

/-- When `σ` is positive semidefinite, `empiricalShadowThirdMoment S σ A` is nonnegative. -/
theorem empiricalShadowThirdMoment_nonneg (S : Finset (Matrix d d ℂ)) {σ : Matrix d d ℂ}
    (hσ : σ.PosSemidef) (A : Matrix d d ℂ) : 0 ≤ empiricalShadowThirdMoment S σ A := by
  classical
  rw [empiricalShadowThirdMoment_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun V _ ↦ ?_)
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (sq_nonneg _)
  have hpsd := (hσ.conjTranspose_mul_mul_same V).dotProduct_mulVec_nonneg (Pi.single j 1)
  rw [show star (Pi.single j (1 : ℂ)) ⬝ᵥ ((Vᴴ * σ * V) *ᵥ Pi.single j 1) = (Vᴴ * σ * V) j j by
    simp [mulVec_single]] at hpsd
  exact (Complex.nonneg_iff.mp hpsd).1

private lemma isHermitian_conj_diag_eq_ofReal_re {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (V : Matrix d d ℂ) (j : d) : (((Vᴴ * H * V) j j).re : ℂ) = (Vᴴ * H * V) j j := by
  have hct : (Vᴴ * H * V)ᴴ = Vᴴ * H * V := by simp [conjTranspose_mul, Matrix.mul_assoc, hH.eq]
  have hconj : star ((Vᴴ * H * V) j j) = (Vᴴ * H * V) j j := by rw [← conjTranspose_apply, hct]
  rwa [Complex.star_def, Complex.conj_eq_iff_re] at hconj

private lemma isHermitian_trace_eq_ofReal_re {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (H.trace.re : ℂ) = H.trace := by
  have hconj : star H.trace = H.trace := by rw [← trace_conjTranspose, hH.eq]
  rwa [Complex.star_def, Complex.conj_eq_iff_re] at hconj

private lemma isHermitian_trace_mul_eq_ofReal_re {H₁ H₂ : Matrix d d ℂ}
    (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    (((H₁ * H₂).trace).re : ℂ) = (H₁ * H₂).trace := by
  have hconj : star (H₁ * H₂).trace = (H₁ * H₂).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, h₁.eq, h₂.eq, trace_mul_comm]
  rwa [Complex.star_def, Complex.conj_eq_iff_re] at hconj

private lemma isHermitian_mul_self {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (H * H).IsHermitian := by rw [IsHermitian, conjTranspose_mul, hH.eq]

private lemma sum_perm_fin_three {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    (∑ π : Equiv.Perm (Fin 3), f π) =
      f 1 + f (Equiv.swap 1 2) + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) +
        f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 0 2 * Equiv.swap 1 2) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2} := by decide
  rw [huniv]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private lemma sum_perm_fin_three_contractions (σ A : Matrix d d ℂ) :
    (∑ π : Equiv.Perm (Fin 3), ∑ β : Fin 3 → d,
        σ (β 0) (β (π 0)) * A (β 1) (β (π 1)) * A (β 2) (β (π 2))) =
      σ.trace * (A.trace) ^ 2 + σ.trace * (A * A).trace +
        2 * A.trace * (σ * A).trace + 2 * (σ * (A * A)).trace := by
  let e : d × d × d ≃ (Fin 3 → d) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun f ↦ (f 0, f 1, f 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun f ↦ by funext r; fin_cases r <;> rfl }
  have heval (π : Equiv.Perm (Fin 3)) :
      (∑ β : Fin 3 → d, σ (β 0) (β (π 0)) * A (β 1) (β (π 1)) * A (β 2) (β (π 2))) =
        ∑ x : d, ∑ y : d, ∑ z : d,
          σ x (![x, y, z] (π 0)) * A y (![x, y, z] (π 1)) * A z (![x, y, z] (π 2)) := by
    rw [← e.sum_comp]; simp [e, Fintype.sum_prod_type]
  rw [sum_perm_fin_three]; simp_rw [heval]
  have hp1 : (∑ x : d, ∑ y : d, ∑ z : d, σ x x * A y y * A z z) = σ.trace * (A.trace) ^ 2 := by
    rw [sq, trace, trace]; simp only [diag_apply]; conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hp2 : (∑ x : d, ∑ y : d, ∑ z : d, σ x x * A y z * A z y) = σ.trace * (A * A).trace := by
    rw [trace, trace]; simp only [diag_apply, Matrix.mul_apply]; conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
  have hp3 : (∑ x : d, ∑ y : d, ∑ z : d, σ x y * A y x * A z z) = (σ * A).trace * A.trace := by
    rw [trace, trace]; simp only [diag_apply, Matrix.mul_apply]; conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.mul_sum]
  have hp4 : (∑ x : d, ∑ y : d, ∑ z : d, σ x z * A y y * A z x) = (σ * A).trace * A.trace := by
    rw [← hp3]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hp5 : (∑ x : d, ∑ y : d, ∑ z : d, σ x y * A y z * A z x) = (σ * (A * A)).trace := by
    rw [trace]; simp only [diag_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun z _ ↦ by ring
  have hp6 : (∑ x : d, ∑ y : d, ∑ z : d, σ x z * A y x * A z y) = (σ * (A * A)).trace := by
    rw [← hp5]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hv0 (x y z : d) : (![x, y, z] : Fin 3 → d) 0 = x := rfl
  have hv1 (x y z : d) : (![x, y, z] : Fin 3 → d) 1 = y := rfl
  have hv2 (x y z : d) : (![x, y, z] : Fin 3 → d) 2 = z := rfl
  have hs12 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 ∧
      (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
  have hs01 : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 = 1 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1 = 0 ∧
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 2 = 2 := by decide
  have hs02 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 ∧
      (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
  simp only [Equiv.Perm.one_apply, Equiv.Perm.mul_apply, hs12.1, hs12.2.1, hs12.2.2, hs01.1,
    hs01.2.1, hs01.2.2, hs02.1, hs02.2.1, hs02.2.2, hv0, hv1, hv2, hp1, hp2, hp3, hp4, hp5, hp6]
  ring

private lemma density_hermitian_moment_bounds {σ O : Matrix d d ℂ} (hσ : σ.IsDensityMatrix)
    (hO : O.IsHermitian) :
    0 ≤ (σ * (O * O)).trace.re ∧ (σ * (O * O)).trace.re ≤ (O * O).trace.re ∧
      ((σ * O).trace.re) ^ 2 ≤ (σ * (O * O)).trace.re := by
  classical
  let U : Matrix d d ℂ := hσ.isHermitian.eigenvectorUnitary
  rcases unitary_mul_eq_one hσ.isHermitian.eigenvectorUnitary.property with ⟨hUstarU, hUUstar⟩
  let ev : d → ℝ := hσ.isHermitian.eigenvalues
  have hev_nonneg (i : d) : 0 ≤ ev i := hσ.posSemidef.eigenvalues_nonneg i
  let D : Matrix d d ℂ := diagonal (RCLike.ofReal ∘ ev)
  have hspec : σ = U * D * Uᴴ := hσ.isHermitian.spectral_theorem
  have hev_sum : ∑ i : d, ev i = 1 := by
    have htr : σ.trace = ∑ i : d, (ev i : ℂ) := by
      rw [hspec, trace_mul_comm, ← Matrix.mul_assoc, hUstarU, Matrix.one_mul, trace_diagonal]; rfl
    have h1 := hσ.re_trace; rw [htr] at h1; simpa using h1
  have hev_le_one (i : d) : ev i ≤ 1 := by
    rw [← hev_sum]; exact Finset.single_le_sum (fun j _ ↦ hev_nonneg j) (Finset.mem_univ i)
  let B : Matrix d d ℂ := Uᴴ * O * U
  have hB : B.IsHermitian := by
    dsimp [B]; simp [IsHermitian, conjTranspose_mul, hO.eq, Matrix.mul_assoc]
  have hBB_eq : B * B = Uᴴ * (O * O) * U := by
    dsimp [B]; rw [show (Uᴴ * O * U) * (Uᴴ * O * U) = Uᴴ * O * (U * Uᴴ) * O * U by
      simp [Matrix.mul_assoc], hUUstar]; simp [Matrix.mul_assoc]
  have hBdiag_sq (i : d) : (B i i).re ^ 2 ≤ ((B * B) i i).re := by
    have hBB_re : ((B * B) i i).re = ∑ k : d, Complex.normSq (B i k) := by
      rw [show (B * B) i i = ∑ k : d, (Complex.normSq (B i k) : ℂ) by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show B k i = star (B i k) by rw [← conjTranspose_apply, hB.eq], Complex.star_def,
          Complex.mul_conj]]; simp
    have hBii_im : (B i i).im = 0 :=
      (congrArg Complex.im (isHermitian_conj_diag_eq_ofReal_re hO U i)).symm.trans
        (Complex.ofReal_im _)
    rw [show (B i i).re ^ 2 = Complex.normSq (B i i) by
        rw [Complex.normSq_apply, hBii_im, mul_zero, add_zero, sq], hBB_re]
    exact Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg (B i k)) (Finset.mem_univ i)
  have hBBdiag_nonneg (i : d) : 0 ≤ ((B * B) i i).re := (sq_nonneg _).trans (hBdiag_sq i)
  have hOO_tr : (O * O).trace.re = ∑ i : d, ((B * B) i i).re := by
    rw [← show (B * B).trace = (O * O).trace by
      rw [hBB_eq, trace_mul_comm, ← Matrix.mul_assoc U, hUUstar, Matrix.one_mul], trace]; simp
  have hσ_mul_tr (M : Matrix d d ℂ) :
      (σ * M).trace.re = ∑ i : d, ev i * ((Uᴴ * M * U) i i).re := by
    rw [show (σ * M).trace = ∑ i : d, (ev i : ℂ) * (Uᴴ * M * U) i i by
      rw [show (σ * M).trace = (D * (Uᴴ * M * U)).trace by
        rw [hspec, Matrix.mul_assoc U D Uᴴ, Matrix.mul_assoc U (D * Uᴴ) M, trace_mul_comm U]
        simp only [Matrix.mul_assoc], trace]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [diag_apply, diagonal_mul]; rfl, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hσO_tr : (σ * O).trace.re = ∑ i : d, ev i * (B i i).re := hσ_mul_tr O
  have hσOO_tr : (σ * (O * O)).trace.re = ∑ i : d, ev i * ((B * B) i i).re := by
    rw [hσ_mul_tr (O * O), ← hBB_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [hσOO_tr]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev_nonneg i) (hBBdiag_nonneg i)
  · rw [hσOO_tr, hOO_tr]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_right (hev_le_one i) (hBBdiag_nonneg i)).trans_eq (one_mul _)
  · rw [hσO_tr, hσOO_tr]
    have hjensen : (∑ i : d, ev i * (B i i).re) ^ 2 ≤ ∑ i : d, ev i * (B i i).re ^ 2 := by
      have hnonneg : 0 ≤ ∑ i : d, ∑ j : d, ev i * ev j * ((B i i).re - (B j j).re) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (hev_nonneg i) (hev_nonneg j)) (sq_nonneg _)
      have hexpand : (∑ i : d, ∑ j : d, ev i * ev j * ((B i i).re - (B j j).re) ^ 2) =
          2 * ((∑ i : d, ev i * (B i i).re ^ 2) - (∑ i : d, ev i * (B i i).re) ^ 2) := by
        let μ₁ : ℝ := ∑ j : d, ev j * (B j j).re
        let μ₂ : ℝ := ∑ j : d, ev j * (B j j).re ^ 2
        have hinner (i : d) : (∑ j : d, ev i * ev j * ((B i i).re - (B j j).re) ^ 2) =
            ev i * (B i i).re ^ 2 - (2 * μ₁) * (ev i * (B i i).re) + μ₂ * ev i := by
          have hpt (j : d) : ev i * ev j * ((B i i).re - (B j j).re) ^ 2 =
              ev i * (B i i).re ^ 2 * ev j - (2 * (ev i * (B i i).re)) * (ev j * (B j j).re) +
                ev i * (ev j * (B j j).re ^ 2) := by ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hev_sum]
          dsimp [μ₁, μ₂]; ring
        simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hev_sum]
        dsimp [μ₁, μ₂]; ring
      linarith
    exact hjensen.trans
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hBdiag_sq i) (hev_nonneg i))

private lemma prod_three_double_sums (f g : d → d → ℂ) :
    (∑ x₀ : d, ∑ y₀ : d, f x₀ y₀) * ((∑ x₁ : d, ∑ y₁ : d, g x₁ y₁) ^ 2) =
      ∑ x₀ : d, ∑ y₀ : d, ∑ x₁ : d, ∑ y₁ : d, ∑ x₂ : d, ∑ y₂ : d,
        f x₀ y₀ * g x₁ y₁ * g x₂ y₂ := by
  rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun y₂ _ ↦ by ring

end EmpiricalShadowThirdMomentBasic

section ThreeDesignShadowBounds

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma shadow_third_term_eq_sum_piKronecker_three (V σ A : Matrix d d ℂ) (j : d) :
    (Vᴴ * σ * V) j j * ((Vᴴ * A * V) j j) ^ 2 =
      ∑ α : Fin 3 → d, ∑ β : Fin 3 → d,
        σ (β 0) (α 0) * A (β 1) (α 1) * A (β 2) (α 2) *
          (piKronecker (fun _ : Fin 3 ↦ V) *
            Matrix.single (fun _ : Fin 3 ↦ j) (fun _ : Fin 3 ↦ j) (1 : ℂ) *
            (piKronecker (fun _ : Fin 3 ↦ V))ᴴ) α β := by
  let e : ((d × d) × (d × d) × (d × d)) ≃ (Fin 3 → d) × (Fin 3 → d) :=
    { toFun := fun p ↦ (![p.1.2, p.2.1.2, p.2.2.2], ![p.1.1, p.2.1.1, p.2.2.1])
      invFun := fun q ↦ ((q.2 0, q.1 0), (q.2 1, q.1 1), (q.2 2, q.1 2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨α, β⟩ ↦ Prod.ext (by funext r; fin_cases r <;> rfl)
        (by funext r; fin_cases r <;> rfl) }
  have hv0 (x y z : d) : (![x, y, z] : Fin 3 → d) 0 = x := rfl
  have hv1 (x y z : d) : (![x, y, z] : Fin 3 → d) 1 = y := rfl
  have hv2 (x y z : d) : (![x, y, z] : Fin 3 → d) 2 = z := rfl
  conv_rhs => rw [← Fintype.sum_prod_type', ← e.sum_comp]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]
  simp_rw [piKronecker_single_const_conj_entry, Fin.prod_univ_three, hv0, hv1, hv2]
  rw [conjTranspose_mul_mul_diag_apply V σ j, conjTranspose_mul_mul_diag_apply V A j,
    prod_three_double_sums (fun x y ↦ star (V x j) * σ x y * V y j)
      (fun x y ↦ star (V x j) * A x y * V y j)]
  exact Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦
    Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun y₁ _ ↦
      Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ by ring

/-- **Exact `3`-design classical-shadow third-moment identity:** over any unitary `3`-design `S`,
for every density matrix `σ` and Hermitian matrix `A`, `empiricalShadowThirdMoment S σ A` equals
`((A.trace.re)^2 + (A * A).trace.re + 2 * A.trace.re * (σ * A).trace.re +`
`2 * (σ * (A * A)).trace.re) / ((|d| + 1) * (|d| + 2))`. -/
theorem empiricalShadowThirdMoment_eq_of_isUnitaryDesign_three {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 3 S) {σ A : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (hA : A.IsHermitian) :
    empiricalShadowThirdMoment S σ A =
      ((A.trace.re) ^ 2 + (A * A).trace.re + 2 * A.trace.re * (σ * A).trace.re +
        2 * (σ * (A * A)).trace.re) /
        (((Fintype.card d : ℝ) + 1) * ((Fintype.card d : ℝ) + 2)) := by
  have hd : Nonempty d := hσ.nonempty
  apply Complex.ofReal_injective
  have hlhs : ((empiricalShadowThirdMoment S σ A : ℝ) : ℂ) =
      (S.card : ℂ)⁻¹ * ∑ V ∈ S, ∑ j : d, (Vᴴ * σ * V) j j * ((Vᴴ * A * V) j j) ^ 2 := by
    rw [empiricalShadowThirdMoment_def]; push_cast; congr 1
    refine Finset.sum_congr rfl fun V _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [isHermitian_conj_diag_eq_ofReal_re hσ.isHermitian V j,
      isHermitian_conj_diag_eq_ofReal_re hA V j]
  have htwirl : (S.card : ℂ)⁻¹ * (∑ V ∈ S, ∑ j : d, (Vᴴ * σ * V) j j * ((Vᴴ * A * V) j j) ^ 2) =
      ∑ j : d, ∑ α : Fin 3 → d, ∑ β : Fin 3 → d,
        σ (β 0) (α 0) * A (β 1) (α 1) * A (β 2) (α 2) * empiricalTensorTwirl S 3
          (Matrix.single (fun _ : Fin 3 ↦ j) (fun _ : Fin 3 ↦ j) (1 : ℂ)) α β := by
    simp_rw [shadow_third_term_eq_sum_piKronecker_three]
    conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [empiricalTensorTwirl_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    conv_lhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    conv_lhs => rw [Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun V _ ↦ by ring
  have hsum3_comm (f : (Fin 3 → d) → (Fin 3 → d) → ℂ)
      (g : (Fin 3 → d) → (Fin 3 → d) → Equiv.Perm (Fin 3) → ℂ) :
      (∑ α : Fin 3 → d, ∑ β : Fin 3 → d, f α β * ∑ z : Equiv.Perm (Fin 3), g α β z) =
        ∑ z : Equiv.Perm (Fin 3), ∑ α : Fin 3 → d, ∑ β : Fin 3 → d, f α β * g α β z := by
    simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hj (j : d) :
      (∑ α : Fin 3 → d, ∑ β : Fin 3 → d,
        σ (β 0) (α 0) * A (β 1) (α 1) * A (β 2) (α 2) * empiricalTensorTwirl S 3
          (Matrix.single (fun _ : Fin 3 ↦ j) (fun _ : Fin 3 ↦ j) (1 : ℂ)) α β) =
        ((A.trace) ^ 2 + (A * A).trace + 2 * A.trace * (σ * A).trace +
          2 * (σ * (A * A)).trace) /
          ((Fintype.card d : ℂ) * ((Fintype.card d : ℂ) + 1) * ((Fintype.card d : ℂ) + 2)) := by
    refine ((Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by
        rw [empiricalTensorTwirl_three_single_const_of_isUnitaryDesign hS]).trans
      (sum_sum_mul_div (fun (α β : Fin 3 → d) ↦ σ (β 0) (α 0) * A (β 1) (α 1) * A (β 2) (α 2))
        _ _)).trans ?_
    congr 1
    refine (hsum3_comm (fun (α β : Fin 3 → d) ↦ σ (β 0) (α 0) * A (β 1) (α 1) * A (β 2) (α 2))
      _).trans ?_
    have hinner (π : Equiv.Perm (Fin 3)) :
        (∑ α : Fin 3 → d, ∑ β : Fin 3 → d, (σ (β 0) (α 0) * A (β 1) (α 1) * A (β 2) (α 2)) *
            if ∀ r : Fin 3, α r = β (π r) then (1 : ℂ) else 0) =
          ∑ β : Fin 3 → d, σ (β 0) (β (π 0)) * A (β 1) (β (π 1)) * A (β 2) (β (π 2)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
      exact (Finset.sum_congr rfl fun α _ ↦
        mul_ite_one_zero ⟨fun h ↦ funext h, fun h r ↦ congrFun h r⟩
          (σ (β 0) (α 0) * A (β 1) (α 1) * A (β 2) (α 2))).trans
        (sum_ite_eq_univ (β ∘ π) (fun α ↦ σ (β 0) (α 0) * A (β 1) (α 1) * A (β 2) (α 2)))
    rw [Finset.sum_congr rfl fun π _ ↦ hinner π, sum_perm_fin_three_contractions, hσ.trace]; ring
  rw [hlhs, htwirl]; simp_rw [hj, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (Fintype.card d)
  have hcard2 : ((Fintype.card d : ℂ) + 2) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d + 1)
  push_cast
  rw [isHermitian_trace_eq_ofReal_re hA, isHermitian_trace_eq_ofReal_re (isHermitian_mul_self hA),
    isHermitian_trace_mul_eq_ofReal_re hσ.isHermitian hA,
    isHermitian_trace_mul_eq_ofReal_re hσ.isHermitian (isHermitian_mul_self hA)]
  field_simp [hcard, hcard1, hcard2]

/-- **Exact `3`-design third moment of classical-shadow inverse estimators:** over any unitary
`3`-design `S`, for every density matrix `σ` and Hermitian observable `O`, evaluating
`empiricalShadowThirdMoment S σ` on `twoDesignShadowInverse O` yields
`((|d| + 1) * ((O * O).trace.re + 2 * (σ * (O * O)).trace.re) - (O.trace.re)^2 -`
`2 * O.trace.re * (σ * O).trace.re) / (|d| + 2)`. -/
theorem empiricalShadowThirdMoment_twoDesignShadowInverse_eq {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 3 S) {σ O : Matrix d d ℂ} (hσ : σ.IsDensityMatrix) (hO : O.IsHermitian) :
    empiricalShadowThirdMoment S σ (twoDesignShadowInverse O) =
      (((Fintype.card d : ℝ) + 1) * ((O * O).trace.re + 2 * (σ * (O * O)).trace.re) -
        (O.trace.re) ^ 2 - 2 * O.trace.re * (σ * O).trace.re) / ((Fintype.card d : ℝ) + 2) := by
  let A := twoDesignShadowInverse O; let N : ℝ := Fintype.card d
  let t₁ : ℝ := O.trace.re; let t₂ : ℝ := (O * O).trace.re
  let s₁ : ℝ := (σ * O).trace.re; let s₂ : ℝ := (σ * (O * O)).trace.re
  rw [empiricalShadowThirdMoment_eq_of_isUnitaryDesign_three hS hσ hO.twoDesignShadowInverse]
  have hAtr : A.trace.re = t₁ := by dsimp [A, t₁]; rw [trace_twoDesignShadowInverse]
  have hOtr : O.trace = (t₁ : ℂ) := (isHermitian_trace_eq_ofReal_re hO).symm
  have hOOtr : (O * O).trace = (t₂ : ℂ) :=
    (isHermitian_trace_eq_ofReal_re (isHermitian_mul_self hO)).symm
  have hσOtr : (σ * O).trace = (s₁ : ℂ) :=
    (isHermitian_trace_mul_eq_ofReal_re hσ.isHermitian hO).symm
  have hσOOtr : (σ * (O * O)).trace = (s₂ : ℂ) :=
    (isHermitian_trace_mul_eq_ofReal_re hσ.isHermitian (isHermitian_mul_self hO)).symm
  have hA_eq : A = ((N : ℂ) + 1) • O - (t₁ : ℂ) • (1 : Matrix d d ℂ) := by
    dsimp [A, N]; rw [twoDesignShadowInverse_def, hOtr]; rfl
  have hAA : A * A = (((N : ℂ) + 1) ^ 2) • (O * O) - (2 * ((N : ℂ) + 1) * (t₁ : ℂ)) • O +
      ((t₁ : ℂ) ^ 2) • (1 : Matrix d d ℂ) := by
    rw [hA_eq]; ext i j
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.one_mul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hAAtr : (A * A).trace.re = (N + 1) ^ 2 * t₂ - (N + 2) * t₁ ^ 2 := by
    rw [show (A * A).trace = (((N + 1) ^ 2 * t₂ - (N + 2) * t₁ ^ 2 : ℝ) : ℂ) by
      rw [hAA, trace_add, trace_sub, trace_smul, trace_smul, trace_smul, trace_one, hOOtr, hOtr]
      simp only [N, smul_eq_mul]; push_cast; ring, Complex.ofReal_re]
  have hσAtr : (σ * A).trace.re = (N + 1) * s₁ - t₁ := by
    rw [show (σ * A).trace = (((N + 1) * s₁ - t₁ : ℝ) : ℂ) by
      rw [hA_eq, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
        trace_smul, hσ.trace, hσOtr]; simp only [smul_eq_mul]; push_cast; ring, Complex.ofReal_re]
  have hσAAtr : (σ * (A * A)).trace.re = (N + 1) ^ 2 * s₂ - 2 * (N + 1) * t₁ * s₁ + t₁ ^ 2 := by
    rw [show (σ * (A * A)).trace = (((N + 1) ^ 2 * s₂ - 2 * (N + 1) * t₁ * s₁ + t₁ ^ 2 : ℝ) : ℂ) by
      rw [hAA, mul_add, mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one, trace_add, trace_sub, trace_smul, trace_smul, trace_smul, hσ.trace,
        hσOOtr, hσOtr]; simp only [smul_eq_mul]; push_cast; ring, Complex.ofReal_re]
  rw [hAtr, hAAtr, hσAtr, hσAAtr]
  have hN1 : N + 1 ≠ 0 := by positivity
  have hN2 : N + 2 ≠ 0 := by positivity
  change _ = ((N + 1) * (t₂ + 2 * s₂) - t₁ ^ 2 - 2 * t₁ * s₁) / (N + 2)
  field_simp [hN1, hN2]; ring

/-- **General `3`-design shadow third-moment bound:** over any unitary `3`-design `S`, for every
density matrix `σ` and Hermitian observable `O`, the third moment of `twoDesignShadowInverse O`
is at most `3 * (O * O).trace.re`. -/
theorem empiricalShadowThirdMoment_twoDesignShadowInverse_le_three_trace_sq
    {S : Finset (Matrix d d ℂ)} (hS : IsUnitaryDesign 3 S) {σ O : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) (hO : O.IsHermitian) :
    empiricalShadowThirdMoment S σ (twoDesignShadowInverse O) ≤ 3 * (O * O).trace.re := by
  rw [empiricalShadowThirdMoment_twoDesignShadowInverse_eq hS hσ hO]
  rcases density_hermitian_moment_bounds hσ hO with ⟨hs2_nonneg, hs2_le, hcs⟩
  let N : ℝ := Fintype.card d
  have hN2_pos : 0 < N + 2 := by positivity
  rw [div_le_iff₀ hN2_pos]
  change (N + 1) * ((O * O).trace.re + 2 * (σ * (O * O)).trace.re) - (O.trace.re) ^ 2 -
      2 * O.trace.re * (σ * O).trace.re ≤ 3 * (O * O).trace.re * (N + 2)
  have hdiff : 3 * (O * O).trace.re * (N + 2) -
      ((N + 1) * ((O * O).trace.re + 2 * (σ * (O * O)).trace.re) - (O.trace.re) ^ 2 -
        2 * O.trace.re * (σ * O).trace.re) =
      (2 * N + 5) * ((O * O).trace.re - (σ * (O * O)).trace.re) + 2 * (σ * (O * O)).trace.re +
        (O.trace.re + (σ * O).trace.re) ^ 2 +
        ((σ * (O * O)).trace.re - ((σ * O).trace.re) ^ 2) := by ring
  have h1 : 0 ≤ (2 * N + 5) * ((O * O).trace.re - (σ * (O * O)).trace.re) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hs2_le)
  have h2 : 0 ≤ (O.trace.re + (σ * O).trace.re) ^ 2 := sq_nonneg _
  linarith

/-- **Traceless `3`-design shadow third-moment bound:** over any unitary `3`-design `S`, for every
density matrix `σ` and traceless Hermitian observable `O` (`O.trace = 0`), the third moment of
`twoDesignShadowInverse O` is at most `3 * ((|d| + 1) / (|d| + 2)) * (O * O).trace.re`. -/
theorem empiricalShadowThirdMoment_twoDesignShadowInverse_le_of_trace_eq_zero
    {S : Finset (Matrix d d ℂ)} (hS : IsUnitaryDesign 3 S) {σ O : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) (hO : O.IsHermitian) (htr : O.trace = 0) :
    empiricalShadowThirdMoment S σ (twoDesignShadowInverse O) ≤
      3 * (((Fintype.card d : ℝ) + 1) / ((Fintype.card d : ℝ) + 2)) * (O * O).trace.re := by
  rw [empiricalShadowThirdMoment_twoDesignShadowInverse_eq hS hσ hO, htr]
  simp only [Complex.zero_re, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mul_zero, zero_mul]
  rcases density_hermitian_moment_bounds hσ hO with ⟨_, hs2_le, _⟩
  let N : ℝ := Fintype.card d
  have hN1_nonneg : 0 ≤ N + 1 := by positivity
  have hN2_pos : 0 < N + 2 := by positivity
  rw [div_le_iff₀ hN2_pos]
  calc
    ((Fintype.card d : ℝ) + 1) * ((O * O).trace.re + 2 * (σ * (O * O)).trace.re)
      ≤ ((Fintype.card d : ℝ) + 1) * (3 * (O * O).trace.re) :=
        mul_le_mul_of_nonneg_left (by linarith) hN1_nonneg
    _ = 3 * (((Fintype.card d : ℝ) + 1) / ((Fintype.card d : ℝ) + 2)) * (O * O).trace.re *
          ((Fintype.card d : ℝ) + 2) := by dsimp [N] at hN2_pos; field_simp [hN2_pos.ne']

end ThreeDesignShadowBounds

end Matrix

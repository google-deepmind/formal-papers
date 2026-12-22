/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.InterchangeProcess
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Algebra.Order.Chebyshev

/-!
# Aldous's Spectral-Gap Condition and the Handjani–Jungreis Theorem

Aldous's spectral-gap equality $\gamma^{\mathrm{IP}}(q) = \gamma^{\mathrm{RW}}(q)$ for pair-rate
interchange processes and finite simple graphs, exact small-system evaluations, the coset fiber
bijection on symmetric groups, the Handjani–Jungreis inductive criterion, pendant-vertex
monotonicity, Aldous's property for finite trees and path graphs with the $2/n^2$ path-gap lower
bound, and the signed negative-rate counterexample on $\mathrm{Fin}\,3$.

## Main definitions and results

* `ProbabilityTheory.SatisfiesAldousCondition`, `ProbabilityTheory.satisfiesAldousCondition_iff`,
  `ProbabilityTheory.satisfiesAldousCondition_iff_le`,
  `ProbabilityTheory.satisfiesAldousCondition_comap_equiv`.
* `ProbabilityTheory.rwSpectralGap_of_subsingleton`,
  `ProbabilityTheory.ipSpectralGap_of_subsingleton`,
  `ProbabilityTheory.satisfiesAldousCondition_of_subsingleton`,
  `ProbabilityTheory.rwSpectralGap_fin_two`, `ProbabilityTheory.ipSpectralGap_fin_two`,
  `ProbabilityTheory.satisfiesAldousCondition_fin_two`,
  `ProbabilityTheory.rwSpectralGap_of_card_eq_two`,
  `ProbabilityTheory.ipSpectralGap_of_card_eq_two`,
  `ProbabilityTheory.satisfiesAldousCondition_of_card_eq_two`.
* `ProbabilityTheory.extendPermLast`, `ProbabilityTheory.permFiberEquiv`.
* `ProbabilityTheory.satisfiesAldousCondition_of_increasing_step`,
  `ProbabilityTheory.satisfiesAldousCondition_forall_of_increasing_rates`,
  `ProbabilityTheory.satisfiesAldousCondition_of_increasing_rates`.
* `ProbabilityTheory.ipSpectralGap_const_neg_one_fin_three_le`,
  `ProbabilityTheory.rwSpectralGap_const_neg_one_fin_three`,
  `ProbabilityTheory.not_satisfiesAldousCondition_const_neg_one_fin_three`,
  `ProbabilityTheory.exists_not_satisfiesAldousCondition_fin_three`,
  `ProbabilityTheory.exists_pos_satisfiesAldousCondition_fin_two`.
* `SimpleGraph.IsAldousGraph`, `SimpleGraph.isAldousGraph_iff`,
  `SimpleGraph.Iso.isAldousGraph_iff`, `SimpleGraph.isAldousGraph_of_subsingleton`,
  `SimpleGraph.rwSpectralGap_le_comap_castSucc_of_pendant`, `SimpleGraph.isAldousGraph_of_pendant`,
  `SimpleGraph.IsTree.isAldousGraph`, `SimpleGraph.isAldousGraph_pathGraph`,
  `SimpleGraph.two_div_sq_le_rwSpectralGap_pathGraph`.

## References

* S. Handjani and D. Jungreis, *Rate of convergence for shuffling cards by transpositions*,
  J. Theoret. Probab. 9 (1996), 983–993.
-/

public section
noncomputable section

namespace ProbabilityTheory

/-! ### Aldous's spectral-gap condition -/

section AldousCondition
variable {V : Type*} [Fintype V]

/-- A pair-rate function $q \colon \mathrm{Sym}^2(V) \to \mathbb{R}$ satisfies Aldous's
spectral-gap condition if $\gamma^{\mathrm{IP}}(q) = \gamma^{\mathrm{RW}}(q)$. -/
@[expose]
def SatisfiesAldousCondition (q : Sym2 V → ℝ) : Prop :=
  ipSpectralGap q = rwSpectralGap q

@[simp, grind =]
theorem satisfiesAldousCondition_iff {q : Sym2 V → ℝ} :
    SatisfiesAldousCondition q ↔ ipSpectralGap q = rwSpectralGap q := Iff.rfl

/-- Equivalent one-sided characterization of Aldous's condition via spectral-gap contraction. -/
theorem satisfiesAldousCondition_iff_le {q : Sym2 V → ℝ} :
    SatisfiesAldousCondition q ↔ rwSpectralGap q ≤ ipSpectralGap q :=
  ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (ipSpectralGap_le_rwSpectralGap q) h⟩

/-- Relabeling invariance of Aldous's condition under vertex bijections. -/
theorem satisfiesAldousCondition_comap_equiv {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (e : V₁ ≃ V₂) (q : Sym2 V₂ → ℝ) :
    SatisfiesAldousCondition (fun p ↦ q (p.map e)) ↔ SatisfiesAldousCondition q := by
  simp [ipSpectralGap_comap_equiv, rwSpectralGap_comap_equiv]

end AldousCondition

/-! ### Small-system evaluations and coset fiber bijection -/

section SmallSystems

/-- On a subsingleton vertex set, the random walk spectral gap vanishes. -/
theorem rwSpectralGap_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V] (q : Sym2 V → ℝ) :
    rwSpectralGap q = 0 := by
  rw [rwSpectralGap_def, markovSpectralGap_of_subsingleton]

/-- On a subsingleton vertex set, the interchange process spectral gap vanishes. -/
theorem ipSpectralGap_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V] (q : Sym2 V → ℝ) :
    ipSpectralGap q = 0 := by
  classical
  rw [ipSpectralGap_def, markovSpectralGap_of_subsingleton]

/-- Every pair-rate function on a subsingleton vertex set satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (q : Sym2 V → ℝ) : SatisfiesAldousCondition q := by
  rw [satisfiesAldousCondition_iff, ipSpectralGap_of_subsingleton, rwSpectralGap_of_subsingleton]

private lemma re_inner_eq_markovSpectralGap_of_eigenvector {Ω : Type*} [Fintype Ω]
    {A : Module.End ℂ (EuclideanSpace ℂ Ω)} {f : EuclideanSpace ℂ Ω}
    (hf : ‖f‖ = 1) (heig : (-A) f = (markovSpectralGap A : ℂ) • f) :
    (inner ℂ f (-A f)).re = markovSpectralGap A := by
  rw [show -A f = (-A) f from rfl, heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hf]
  simp

/-- Exact random walk spectral gap $\gamma^{\mathrm{RW}}(q) = 2 q(\{0, 1\})$ on
$\mathrm{Fin}\,2$. -/
theorem rwSpectralGap_fin_two (q : Sym2 (Fin 2) → ℝ) :
    rwSpectralGap q = 2 * q s(0, 1) := by
  obtain ⟨f, hfn, hfo, hfe⟩ := exists_unit_eigenvector_markovSpectralGap
    (isSymmetric_rwGenerator q) (rwGenerator_constOne q)
  have hsum : f 0 + f 1 = 0 := by
    simpa [inner_constOne_eq_sum, Fin.sum_univ_two] using hfo
  have hf1 : f 1 = -f 0 := eq_neg_of_add_eq_zero_right hsum
  have hnorm : ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq f
    simpa [hfn, Fin.sum_univ_two] using h.symm
  have hf0_sq : ‖f 0‖ ^ 2 = 1 / 2 := by
    rw [hf1, norm_neg] at hnorm; linarith
  have hray := re_inner_eq_markovSpectralGap_of_eigenvector hfn hfe
  rw [← rwSpectralGap_def] at hray
  rw [← hray, re_inner_neg_rwGenerator_eq_sum_sym2]
  rw [Finset.sum_eq_single s(0, 1) (fun e _ he ↦ by
    have hd : e.IsDiag := by
      induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    simp [sym2DiffNormSq_of_isDiag f hd]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [sym2DiffNormSq_mk, hf1, sub_neg_eq_add, show f 0 + f 0 = (2 : ℂ) * f 0 by ring,
    norm_mul, Complex.norm_ofNat, mul_pow, hf0_sq]
  ring

/-- Exact interchange spectral gap $\gamma^{\mathrm{IP}}(q) = 2 q(\{0, 1\})$ on
$\mathrm{Fin}\,2$. -/
theorem ipSpectralGap_fin_two (q : Sym2 (Fin 2) → ℝ) :
    ipSpectralGap q = 2 * q s(0, 1) := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ τ := by decide
  have : Nontrivial (Equiv.Perm (Fin 2)) := ⟨⟨1, τ, hne⟩⟩
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by decide
  obtain ⟨h, hhn, hho, hhe⟩ := exists_unit_eigenvector_markovSpectralGap
    (isSymmetric_ipGenerator q) (ipGenerator_constOne q)
  have hsum : h 1 + h τ = 0 := by
    simpa [inner_constOne_eq_sum, huniv, hne] using hho
  have hhτ : h τ = -h 1 := eq_neg_of_add_eq_zero_right hsum
  have hnorm : ‖h 1‖ ^ 2 + ‖h τ‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq h
    simpa [hhn, huniv, hne] using h1.symm
  have hh1_sq : ‖h 1‖ ^ 2 = 1 / 2 := by
    rw [hhτ, norm_neg] at hnorm; linarith
  have hray := re_inner_eq_markovSpectralGap_of_eigenvector hhn hhe
  rw [← ipSpectralGap_def] at hray
  rw [← hray, re_inner_neg_ipGenerator_eq_sum_sym2]
  rw [Finset.sum_eq_single s(0, 1) (fun e _ he ↦ by
    have hd : e.IsDiag := by
      induction e using Sym2.ind with
      | _ a b => fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    simp [sym2Swap_of_isDiag hd]) (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
  rw [sym2Swap_mk, re_inner_neg_permLeftRegLap_eq_half_sum, huniv, Finset.sum_pair hne]
  have hinv1 : τ⁻¹ * 1 = τ := by decide
  have hinvτ : τ⁻¹ * τ = 1 := inv_mul_cancel τ
  change q s(0, 1) * ((1 / 2 : ℝ) * (‖h 1 - h (τ⁻¹ * 1)‖ ^ 2 + ‖h τ - h (τ⁻¹ * τ)‖ ^ 2)) = _
  rw [hinv1, hinvτ, hhτ, sub_neg_eq_add,
    show h 1 + h 1 = (2 : ℂ) * h 1 by ring,
    show -h 1 - h 1 = -(2 : ℂ) * h 1 by ring,
    norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, mul_pow, hh1_sq]
  ring

/-- Every pair-rate function on $\mathrm{Fin}\,2$ satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_fin_two (q : Sym2 (Fin 2) → ℝ) :
    SatisfiesAldousCondition q := by
  rw [satisfiesAldousCondition_iff, ipSpectralGap_fin_two, rwSpectralGap_fin_two]

private def equivFinTwoOfCardEqTwo {V : Type*} [Fintype V] (hcard : Fintype.card V = 2)
    {u v : V} (huv : u ≠ v) : Fin 2 ≃ V :=
  Equiv.ofBijective (fun i : Fin 2 ↦ if i = 0 then u else v) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [huv.symm],
        by simpa using hcard.symm⟩

/-- Exact random walk spectral gap on any two-element finite vertex set. -/
theorem rwSpectralGap_of_card_eq_two {V : Type*} [Fintype V] (hcard : Fintype.card V = 2)
    {u v : V} (huv : u ≠ v) (q : Sym2 V → ℝ) :
    rwSpectralGap q = 2 * q s(u, v) := by
  let e := equivFinTwoOfCardEqTwo hcard huv
  rw [← rwSpectralGap_comap_equiv e q, rwSpectralGap_fin_two]
  simp [e, equivFinTwoOfCardEqTwo]

/-- Exact interchange spectral gap on any two-element finite vertex set. -/
theorem ipSpectralGap_of_card_eq_two {V : Type*} [Fintype V] (hcard : Fintype.card V = 2)
    {u v : V} (huv : u ≠ v) (q : Sym2 V → ℝ) :
    ipSpectralGap q = 2 * q s(u, v) := by
  let e := equivFinTwoOfCardEqTwo hcard huv
  rw [← ipSpectralGap_comap_equiv e q, ipSpectralGap_fin_two]
  simp [e, equivFinTwoOfCardEqTwo]

/-- Every pair-rate function on a two-element finite vertex set satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_of_card_eq_two {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 2) (q : Sym2 V → ℝ) :
    SatisfiesAldousCondition q := by
  let e : Fin 2 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  exact (satisfiesAldousCondition_comap_equiv e q).mp (satisfiesAldousCondition_fin_two _)

/-- Extension of a permutation $\tau \in \mathfrak{S}_{\mathrm{Fin}\,m}$ to
$\mathfrak{S}_{\mathrm{Fin}\,(m + 1)}$ fixing `Fin.last m`. -/
@[expose]
def extendPermLast {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases (Fin.last m) (fun x ↦ (τ x).castSucc)
  invFun := Fin.lastCases (Fin.last m) (fun x ↦ (τ.symm x).castSucc)
  left_inv x := by refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp
  right_inv x := by refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp

@[simp, grind =]
theorem extendPermLast_last {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendPermLast τ (Fin.last m) = Fin.last m := by
  simp [extendPermLast]

@[simp, grind =]
theorem extendPermLast_castSucc {m : ℕ} (τ : Equiv.Perm (Fin m)) (x : Fin m) :
    extendPermLast τ x.castSucc = (τ x).castSucc := by
  simp [extendPermLast]

@[simp]
theorem extendPermLast_one {m : ℕ} :
    extendPermLast (1 : Equiv.Perm (Fin m)) = 1 := by
  ext x; refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp

/-- `extendPermLast` preserves permutation multiplication. -/
theorem extendPermLast_mul {m : ℕ} (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    extendPermLast (τ₁ * τ₂) = extendPermLast τ₁ * extendPermLast τ₂ := by
  ext x; refine Fin.lastCases ?_ (fun y ↦ ?_) x <;> simp [Equiv.Perm.mul_apply]

@[simp]
theorem extendPermLast_inv {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    extendPermLast τ⁻¹ = (extendPermLast τ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← extendPermLast_mul, inv_mul_cancel, extendPermLast_one]

/-- `extendPermLast` sends a swap on `Fin m` to the embedded swap on `Fin (m + 1)`. -/
theorem extendPermLast_swap {m : ℕ} (u v : Fin m) :
    extendPermLast (Equiv.swap u v) = Equiv.swap u.castSucc v.castSucc := by
  ext x
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last u).symm (Fin.castSucc_ne_last v).symm]
  · simp only [extendPermLast_castSucc, Equiv.swap_apply_def]
    split_ifs <;> simp_all

/-- `extendPermLast` intertwines `sym2Swap` with `Sym2.map Fin.castSucc`. -/
theorem extendPermLast_sym2Swap {m : ℕ} (e : Sym2 (Fin m)) :
    extendPermLast (sym2Swap e) = sym2Swap (e.map Fin.castSucc) := by
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.map_mk, sym2Swap_mk, sym2Swap_mk, extendPermLast_swap]

/-- Coset fiber bijection $\Phi_m \colon \mathrm{Fin}\,(m + 1) \times \mathfrak{S}_{\mathrm{Fin}\,m}
\xrightarrow{\sim} \mathfrak{S}_{\mathrm{Fin}\,(m + 1)}$ sending $(k, \tau)$ to
$\widetilde{\tau} \circ (k\ m)$. -/
@[expose]
def permFiberEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := extendPermLast p.2 * Equiv.swap p.1 (Fin.last m)
  invFun σ :=
    let k := σ⁻¹ (Fin.last m)
    let ρ := σ * Equiv.swap k (Fin.last m)
    have hfix : ρ (Fin.last m) = Fin.last m := by
      simp [ρ, k, Equiv.Perm.mul_apply]
    have hfix_inv : ρ.symm (Fin.last m) = Fin.last m :=
      (Equiv.symm_apply_eq ρ).mpr hfix.symm
    (k, {
      toFun := fun x ↦ ⟨(ρ x.castSucc).val,
        Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.injective (h.trans hfix.symm))⟩
      invFun := fun x ↦ ⟨(ρ.symm x.castSucc).val,
        Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.symm.injective (h.trans hfix_inv.symm))⟩
      left_inv := fun x ↦ Fin.ext <| by
        have hcast : (⟨(ρ x.castSucc).val,
            Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x (ρ.injective (h.trans hfix.symm))⟩ :
            Fin m).castSucc = ρ x.castSucc := Fin.ext rfl
        change (ρ.symm _).val = x.val
        rw [hcast, Equiv.symm_apply_apply]; rfl
      right_inv := fun x ↦ Fin.ext <| by
        have hcast : (⟨(ρ.symm x.castSucc).val,
            Fin.val_lt_last fun h ↦ Fin.castSucc_ne_last x
              (ρ.symm.injective (h.trans hfix_inv.symm))⟩ :
            Fin m).castSucc = ρ.symm x.castSucc := Fin.ext rfl
        change (ρ _).val = x.val
        rw [hcast, Equiv.apply_symm_apply]; rfl
    })
  left_inv p := by
    rcases p with ⟨k, τ⟩
    have hk : (extendPermLast τ * Equiv.swap k (Fin.last m))⁻¹ (Fin.last m) = k := by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      simp [Equiv.Perm.mul_apply]
    apply Prod.ext
    · exact hk
    · ext x
      change ((extendPermLast τ * Equiv.swap k (Fin.last m) *
        Equiv.swap ((extendPermLast τ * Equiv.swap k (Fin.last m))⁻¹ (Fin.last m)) (Fin.last m))
        x.castSucc).val = (τ x).val
      rw [hk, mul_assoc, Equiv.swap_mul_self, mul_one, extendPermLast_castSucc, Fin.val_castSucc]
  right_inv σ := by
    dsimp only
    suffices h : extendPermLast _ = σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m) by
      rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]
    ext z
    refine Fin.lastCases ?_ (fun y ↦ ?_) z
    · rw [extendPermLast_last]; simp [Equiv.Perm.mul_apply]
    · rw [extendPermLast_castSucc]; rfl

@[simp, grind =]
theorem permFiberEquiv_apply (m : ℕ) (p : Fin (m + 1) × Equiv.Perm (Fin m)) :
    permFiberEquiv m p = extendPermLast p.2 * Equiv.swap p.1 (Fin.last m) := rfl

@[simp, grind =]
theorem permFiberEquiv_symm_apply_fst (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    ((permFiberEquiv m).symm σ).1 = σ⁻¹ (Fin.last m) := rfl

@[simp, grind =]
theorem permFiberEquiv_symm_apply_snd_castSucc (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (x : Fin m) :
    (((permFiberEquiv m).symm σ).2 x).castSucc =
      (σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m)) x.castSucc :=
  Fin.ext rfl

/-- Characterization of the second component of `(permFiberEquiv m).symm σ` via `extendPermLast`. -/
theorem extendPermLast_permFiberEquiv_symm_snd (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    extendPermLast ((permFiberEquiv m).symm σ).2 =
      σ * Equiv.swap (σ⁻¹ (Fin.last m)) (Fin.last m) := by
  ext z
  refine Fin.lastCases ?_ (fun y ↦ ?_) z
  · rw [extendPermLast_last]; simp [Equiv.Perm.mul_apply]
  · rw [extendPermLast_castSucc, permFiberEquiv_symm_apply_snd_castSucc]

end SmallSystems

/-! ### Handjani–Jungreis inductive theorem -/

section HandjaniJungreis

/-- Single-step Handjani–Jungreis theorem: if $m \ge 2$, $q_m$ satisfies Aldous's condition,
$q_{m + 1} \ge 0$ on off-diagonal pairs, $q_m \le q_{m + 1} \circ \iota_{m, *}$ on off-diagonal
pairs, and $\gamma^{\mathrm{RW}}(q_{m + 1}) \le \gamma^{\mathrm{RW}}(q_m)$, then $q_{m + 1}$
satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_of_increasing_step {m : ℕ} (hm : 2 ≤ m)
    {q_m : Sym2 (Fin m) → ℝ} {q_succ : Sym2 (Fin (m + 1)) → ℝ}
    (hAld : SatisfiesAldousCondition q_m)
    (h_nonneg : ∀ e : Sym2 (Fin (m + 1)), ¬ e.IsDiag → 0 ≤ q_succ e)
    (h_inc : ∀ e : Sym2 (Fin m), ¬ e.IsDiag → q_m e ≤ q_succ (e.map Fin.castSucc))
    (h_gap : rwSpectralGap q_succ ≤ rwSpectralGap q_m) :
    SatisfiesAldousCondition q_succ := by
  rw [satisfiesAldousCondition_iff_le]
  have hnt_perm : Nontrivial (Equiv.Perm (Fin (m + 1))) :=
    ⟨⟨1, Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, fun h ↦ by
      have h0 := Equiv.congr_fun h ⟨0, by omega⟩
      simp [Fin.ext_iff] at h0⟩⟩
  obtain ⟨f, hf_norm, hf_orth, hf_eig⟩ := exists_unit_eigenvector_markovSpectralGap
    (isSymmetric_ipGenerator q_succ) (ipGenerator_constOne q_succ)
  rw [← ipSpectralGap_def] at hf_eig
  by_cases hproj : ∃ k : Fin (m + 1), LinearMap.adjoint (permEvalLift k) f ≠ 0
  · obtain ⟨k, hk⟩ := hproj
    let g := LinearMap.adjoint (permEvalLift k) f
    have hg_orth : inner ℂ (constOne (Fin (m + 1))) g = 0 := by
      rw [LinearMap.adjoint_inner_right, permEvalLift_constOne, hf_orth]
    have hg_eig : (-rwGenerator q_succ) g = (ipSpectralGap q_succ : ℂ) • g := by
      change -(rwGenerator q_succ (LinearMap.adjoint (permEvalLift k) f)) = _
      rw [← LinearMap.comp_apply, rwGenerator_comp_adjoint_permEvalLift, LinearMap.comp_apply,
        ← map_neg, show -ipGenerator q_succ f = (-ipGenerator q_succ) f from rfl, hf_eig, map_smul]
    have hle := markovSpectralGap_mul_norm_sq_le (rwGenerator q_succ) hg_orth
    rw [← rwSpectralGap_def, show -rwGenerator q_succ g = (-rwGenerator q_succ) g from rfl,
      hg_eig, inner_smul_right, inner_self_eq_norm_sq_to_K] at hle
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hle
    exact le_of_mul_le_mul_right hle (sq_pos_of_pos (norm_pos_iff.mpr hk))
  · push Not at hproj
    let slice : Fin (m + 1) → EuclideanSpace ℂ (Equiv.Perm (Fin m)) :=
      fun k ↦ WithLp.toLp 2 (fun τ ↦ f (permFiberEquiv m (k, τ)))
    have hslice_orth : ∀ k : Fin (m + 1),
        inner ℂ (constOne (Equiv.Perm (Fin m))) (slice k) = 0 := fun k ↦ by
      rw [inner_constOne_eq_sum]
      have h0 : (LinearMap.adjoint (permEvalLift k) f) (Fin.last m) = 0 := by
        rw [hproj k]; rfl
      rw [adjoint_permEvalLift_apply] at h0
      rw [← h0]
      refine Finset.sum_bij (fun τ _ ↦ permFiberEquiv m (k, τ))
        (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp [Equiv.Perm.mul_apply]⟩)
        (fun τ₁ _ τ₂ _ heq ↦ congr_arg Prod.snd ((permFiberEquiv m).injective heq))
        (fun σ hσ ↦ ⟨((permFiberEquiv m).symm σ).2, Finset.mem_univ _, ?_⟩)
        (fun _ _ ↦ rfl)
      have hσk : σ⁻¹ (Fin.last m) = k := by
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        exact (Finset.mem_filter.mp hσ).2.symm
      calc permFiberEquiv m (k, ((permFiberEquiv m).symm σ).2)
          = permFiberEquiv m ((permFiberEquiv m).symm σ) := by
            congr 1; exact Prod.ext hσk.symm rfl
        _ = σ := (permFiberEquiv m).apply_symm_apply σ
    have hslice_norm : ∑ k : Fin (m + 1), ‖slice k‖ ^ 2 = 1 := by
      simp_rw [EuclideanSpace.norm_sq_eq]
      change ∑ k : Fin (m + 1), ∑ τ : Equiv.Perm (Fin m), ‖f (permFiberEquiv m (k, τ))‖ ^ 2 = 1
      rw [← Fintype.sum_prod_type', Equiv.sum_comp (permFiberEquiv m) (fun σ ↦ ‖f σ‖ ^ 2),
        ← EuclideanSpace.norm_sq_eq, hf_norm, one_pow]
    have hslice_dir : ∀ e : Sym2 (Fin m),
        (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re =
          ∑ k : Fin (m + 1), (inner ℂ (slice k) (-permLeftRegLap (sym2Swap e) (slice k))).re := by
      intro e
      simp_rw [re_inner_neg_permLeftRegLap_eq_half_sum, ← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp (permFiberEquiv m), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
      have hmul : (sym2Swap (e.map Fin.castSucc))⁻¹ * permFiberEquiv m (k, τ) =
          permFiberEquiv m (k, (sym2Swap e)⁻¹ * τ) := by
        rw [permFiberEquiv_apply, permFiberEquiv_apply, ← extendPermLast_sym2Swap,
          ← extendPermLast_inv, ← mul_assoc, ← extendPermLast_mul]
      rw [hmul]
    have hray : (inner ℂ f (-ipGenerator q_succ f)).re = ipSpectralGap q_succ := by
      rw [ipSpectralGap_def]
      exact re_inner_eq_markovSpectralGap_of_eigenvector hf_norm (by rwa [← ipSpectralGap_def])
    let emb : Sym2 (Fin m) ↪ Sym2 (Fin (m + 1)) :=
      ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective m)⟩
    have hstep1 :
        ∑ e : Sym2 (Fin m), q_succ (e.map Fin.castSucc) *
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re ≤
          ipSpectralGap q_succ := by
      rw [← hray, re_inner_neg_ipGenerator_eq_sum_sym2]
      calc ∑ e : Sym2 (Fin m), q_succ (e.map Fin.castSucc) *
              (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re
          = ∑ e' ∈ Finset.univ.map emb,
              q_succ e' * (inner ℂ f (-permLeftRegLap (sym2Swap e') f)).re := by
            rw [Finset.sum_map]; rfl
        _ ≤ ∑ e' : Sym2 (Fin (m + 1)),
              q_succ e' * (inner ℂ f (-permLeftRegLap (sym2Swap e') f)).re := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e' _ _ ↦ ?_
            by_cases hd : e'.IsDiag
            · simp [sym2Swap_of_isDiag hd]
            · exact mul_nonneg (h_nonneg e' hd) (re_inner_neg_permLeftRegLap_nonneg _ f)
    have hstep2 :
        ∑ e : Sym2 (Fin m), q_m e *
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re ≤
          ∑ e : Sym2 (Fin m), q_succ (e.map Fin.castSucc) *
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re := by
      refine Finset.sum_le_sum fun e _ ↦ ?_
      by_cases hd : e.IsDiag
      · have hd' : (e.map Fin.castSucc).IsDiag := by
          induction e using Sym2.ind with
          | _ u v => simp_all
        simp [sym2Swap_of_isDiag hd']
      · exact mul_le_mul_of_nonneg_right (h_inc e hd) (re_inner_neg_permLeftRegLap_nonneg _ f)
    have hstep3 :
        ∑ k : Fin (m + 1), (inner ℂ (slice k) (-ipGenerator q_m (slice k))).re =
          ∑ e : Sym2 (Fin m), q_m e *
            (inner ℂ f (-permLeftRegLap (sym2Swap (e.map Fin.castSucc)) f)).re := by
      simp_rw [re_inner_neg_ipGenerator_eq_sum_sym2, hslice_dir, Finset.mul_sum]
      exact Finset.sum_comm
    have hstep4 :
        ipSpectralGap q_m ≤
          ∑ k : Fin (m + 1), (inner ℂ (slice k) (-ipGenerator q_m (slice k))).re := by
      calc ipSpectralGap q_m
          = ipSpectralGap q_m * ∑ k : Fin (m + 1), ‖slice k‖ ^ 2 := by rw [hslice_norm, mul_one]
        _ = ∑ k : Fin (m + 1), ipSpectralGap q_m * ‖slice k‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ k : Fin (m + 1), (inner ℂ (slice k) (-ipGenerator q_m (slice k))).re := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [ipSpectralGap_def]
            exact markovSpectralGap_mul_norm_sq_le (ipGenerator q_m) (hslice_orth k)
    linarith [hAld.symm, h_gap]

/-- Handjani–Jungreis increasing-sequence theorem: if pair rates $(q_k)_{2 \le k \le N}$ are
nonnegative, edgewise nondecreasing under `Fin.castSucc`, and have nonincreasing random walk
spectral gaps, then every $q_k$ for $2 \le k \le N$ satisfies Aldous's condition. -/
theorem satisfiesAldousCondition_forall_of_increasing_rates {N : ℕ}
    (q : ∀ k : ℕ, Sym2 (Fin k) → ℝ)
    (h_nonneg : ∀ k, 2 ≤ k → k ≤ N → ∀ e : Sym2 (Fin k), ¬ e.IsDiag → 0 ≤ q k e)
    (h_inc : ∀ k, 2 ≤ k → k < N → ∀ e : Sym2 (Fin k), ¬ e.IsDiag →
      q k e ≤ q (k + 1) (e.map Fin.castSucc))
    (h_gap : ∀ k, 2 ≤ k → k < N → rwSpectralGap (q (k + 1)) ≤ rwSpectralGap (q k)) :
    ∀ k, 2 ≤ k → k ≤ N → SatisfiesAldousCondition (q k) := by
  intro k hk2 hkN
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk2 with h2 | hlt
    · have hk1 : k = 1 := by omega
      subst hk1
      exact satisfiesAldousCondition_fin_two (q 2)
    · have hk2' : 2 ≤ k := by omega
      exact satisfiesAldousCondition_of_increasing_step hk2'
        (ih hk2' (by omega))
        (h_nonneg (k + 1) hk2 hkN)
        (h_inc k hk2' (by omega))
        (h_gap k hk2' (by omega))

/-- Final-index corollary of the Handjani–Jungreis increasing-sequence theorem. -/
theorem satisfiesAldousCondition_of_increasing_rates {N : ℕ} (hN : 2 ≤ N)
    (q : ∀ k : ℕ, Sym2 (Fin k) → ℝ)
    (h_nonneg : ∀ k, 2 ≤ k → k ≤ N → ∀ e : Sym2 (Fin k), ¬ e.IsDiag → 0 ≤ q k e)
    (h_inc : ∀ k, 2 ≤ k → k < N → ∀ e : Sym2 (Fin k), ¬ e.IsDiag →
      q k e ≤ q (k + 1) (e.map Fin.castSucc))
    (h_gap : ∀ k, 2 ≤ k → k < N → rwSpectralGap (q (k + 1)) ≤ rwSpectralGap (q k)) :
    SatisfiesAldousCondition (q N) :=
  satisfiesAldousCondition_forall_of_increasing_rates q h_nonneg h_inc h_gap N hN le_rfl

end HandjaniJungreis

/-! ### Signed negative-rate counterexample and non-vacuity -/

section Counterexample

/-- On $\mathrm{Fin}\,3$ with constant negative rate $q \equiv -1$, the alternating sign character
witnesses $\gamma^{\mathrm{IP}}(q) \le -6$. -/
theorem ipSpectralGap_const_neg_one_fin_three_le :
    ipSpectralGap (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)) ≤ -6 := by
  let sgn : EuclideanSpace ℂ (Equiv.Perm (Fin 3)) :=
    WithLp.toLp 2 (fun σ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ))
  have hsgn_norm_apply : ∀ σ : Equiv.Perm (Fin 3), ‖sgn σ‖ = 1 := fun σ ↦ by
    change ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hsgn_orth : inner ℂ (constOne (Equiv.Perm (Fin 3))) sgn = 0 := by
    rw [inner_constOne_eq_sum]
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hτ : (Equiv.Perm.sign τ : ℤ) = -1 := by
      simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    have hneg : ∑ σ : Equiv.Perm (Fin 3), sgn σ = -(∑ σ : Equiv.Perm (Fin 3), sgn σ) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      change ((Equiv.Perm.sign (τ * σ) : ℤ) : ℂ) = -((Equiv.Perm.sign σ : ℤ) : ℂ)
      rw [map_mul, Units.val_mul, hτ, neg_one_mul, Int.cast_neg]
    have h2 : (2 : ℂ) * ∑ σ : Equiv.Perm (Fin 3), sgn σ = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hsgn_norm_sq : ‖sgn‖ ^ 2 = 6 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hsgn_norm_apply, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]; decide
    exact_mod_cast hcard
  have hterm : ∀ e : Sym2 (Fin 3), ¬ e.IsDiag →
      (inner ℂ sgn (-permLeftRegLap (sym2Swap e) sgn)).re = 12 := fun e he ↦ by
    rw [re_inner_neg_permLeftRegLap_eq_half_sum]
    have hsign : (Equiv.Perm.sign (sym2Swap e)⁻¹ : ℤ) = -1 := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := by simpa using he
        rw [sym2Swap_inv, sym2Swap_mk, Equiv.Perm.sign_swap huv]; rfl
    have hdiff : ∀ σ : Equiv.Perm (Fin 3),
        ‖sgn σ - sgn ((sym2Swap e)⁻¹ * σ)‖ ^ 2 = 4 := fun σ ↦ by
      have hmul : sgn ((sym2Swap e)⁻¹ * σ) = -sgn σ := by
        change ((Equiv.Perm.sign ((sym2Swap e)⁻¹ * σ) : ℤ) : ℂ) =
          -((Equiv.Perm.sign σ : ℤ) : ℂ)
        rw [map_mul, Units.val_mul, hsign, neg_one_mul, Int.cast_neg]
      rw [hmul, sub_neg_eq_add, show sgn σ + sgn σ = (2 : ℂ) * sgn σ by ring,
        norm_mul, Complex.norm_ofNat, hsgn_norm_apply]
      norm_num
    simp_rw [hdiff, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]; norm_num
    rw [hcard]; norm_num
  have hdir : (inner ℂ sgn (-ipGenerator (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)) sgn)).re = -36 := by
    rw [re_inner_neg_ipGenerator_eq_sum_sym2]
    rw [show ∑ e : Sym2 (Fin 3), (-1 : ℝ) * (inner ℂ sgn (-permLeftRegLap (sym2Swap e) sgn)).re =
        ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin 3) ↦ ¬ e.IsDiag),
          (-1 : ℝ) * (inner ℂ sgn (-permLeftRegLap (sym2Swap e) sgn)).re by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
        simp [sym2Swap_of_isDiag (by simpa using he : e.IsDiag)]]
    rw [Finset.sum_congr rfl fun e he ↦ by rw [hterm e (Finset.mem_filter.mp he).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard3 : (Finset.univ.filter (fun e : Sym2 (Fin 3) ↦ ¬ e.IsDiag)).card = 3 := by decide
    rw [hcard3]; norm_num
  have hle := markovSpectralGap_mul_norm_sq_le
    (ipGenerator (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ))) hsgn_orth
  rw [← ipSpectralGap_def, hsgn_norm_sq, hdir] at hle
  linarith

/-- On $\mathrm{Fin}\,3$ with constant negative rate $q \equiv -1$, the random walk spectral gap
equals $-3$. -/
theorem rwSpectralGap_const_neg_one_fin_three :
    rwSpectralGap (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)) = -3 := by
  obtain ⟨f, hfn, hfo, hfe⟩ := exists_unit_eigenvector_markovSpectralGap
    (isSymmetric_rwGenerator (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)))
    (rwGenerator_constOne _)
  have hsum : f 0 + f 1 + f 2 = 0 := by
    simpa [inner_constOne_eq_sum, Fin.sum_univ_three, add_assoc] using hfo
  have hnorm : ‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 + ‖f 2‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq f
    simpa [hfn, Fin.sum_univ_three, add_assoc] using h.symm
  have hray := re_inner_eq_markovSpectralGap_of_eigenvector hfn hfe
  rw [← rwSpectralGap_def] at hray
  rw [← hray, re_inner_neg_rwGenerator_eq_sum_sym2]
  have hfilt : (Finset.univ.filter (fun e : Sym2 (Fin 3) ↦ ¬ e.IsDiag)) =
      {s(0, 1), s(0, 2), s(1, 2)} := by decide
  rw [show ∑ e : Sym2 (Fin 3), (-1 : ℝ) * sym2DiffNormSq f e =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 (Fin 3) ↦ ¬ e.IsDiag),
        (-1 : ℝ) * sym2DiffNormSq f e by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ by
      simp [sym2DiffNormSq_of_isDiag f (by simpa using he : e.IsDiag)]]
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [sym2DiffNormSq_mk]
  have hpara : ‖f 0 - f 1‖ ^ 2 + ‖f 0 - f 2‖ ^ 2 + ‖f 1 - f 2‖ ^ 2 +
      ‖f 0 + f 1 + f 2‖ ^ 2 = 3 * (‖f 0‖ ^ 2 + ‖f 1‖ ^ 2 + ‖f 2‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  rw [hsum, norm_zero, zero_pow two_ne_zero, add_zero, hnorm, mul_one] at hpara
  linarith

/-- Constant negative pair rate $q \equiv -1$ on $\mathrm{Fin}\,3$ violates Aldous's condition. -/
theorem not_satisfiesAldousCondition_const_neg_one_fin_three :
    ¬ SatisfiesAldousCondition (fun _ : Sym2 (Fin 3) ↦ (-1 : ℝ)) := by
  rw [satisfiesAldousCondition_iff]
  linarith [ipSpectralGap_const_neg_one_fin_three_le, rwSpectralGap_const_neg_one_fin_three]

/-- Negative witness for `SatisfiesAldousCondition`: signed pair rates can violate Aldous's
spectral-gap equality. -/
theorem exists_not_satisfiesAldousCondition_fin_three :
    ∃ q : Sym2 (Fin 3) → ℝ, ¬ SatisfiesAldousCondition q :=
  ⟨fun _ ↦ (-1 : ℝ), not_satisfiesAldousCondition_const_neg_one_fin_three⟩

/-- Positive non-vacuity witness for `SatisfiesAldousCondition` with strictly positive rates. -/
theorem exists_pos_satisfiesAldousCondition_fin_two :
    ∃ q : Sym2 (Fin 2) → ℝ,
      (∀ e : Sym2 (Fin 2), ¬ e.IsDiag → 0 < q e) ∧ SatisfiesAldousCondition q :=
  ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, satisfiesAldousCondition_fin_two _⟩

end Counterexample
end ProbabilityTheory

/-! ### Aldous graphs, pendant-vertex monotonicity, trees, and path graphs -/

namespace SimpleGraph
section AldousGraph

/-- A finite simple graph $G$ is an Aldous graph if its unweighted edge rate satisfies Aldous's
spectral-gap condition, i.e., $\gamma^{\mathrm{IP}}(G) = \gamma^{\mathrm{RW}}(G)$. -/
@[expose]
def IsAldousGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ProbabilityTheory.SatisfiesAldousCondition G.edgeRate

@[simp, grind =]
theorem isAldousGraph_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    G.IsAldousGraph ↔ G.ipSpectralGap = G.rwSpectralGap := by
  rw [IsAldousGraph, ProbabilityTheory.satisfiesAldousCondition_iff,
    ← G.ipSpectralGap_def, ← G.rwSpectralGap_def]

/-- Graph-isomorphism invariance of the Aldous-graph property. -/
theorem Iso.isAldousGraph_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    G₁.IsAldousGraph ↔ G₂.IsAldousGraph := by
  simp [φ.ipSpectralGap_eq, φ.rwSpectralGap_eq]

/-- Every simple graph on a subsingleton vertex set is an Aldous graph. -/
theorem isAldousGraph_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) : G.IsAldousGraph := by
  rw [isAldousGraph_iff, G.ipSpectralGap_def, G.rwSpectralGap_def,
    ProbabilityTheory.ipSpectralGap_of_subsingleton,
    ProbabilityTheory.rwSpectralGap_of_subsingleton]

private lemma edgeRate_comap_castSucc {m : ℕ} (G : SimpleGraph (Fin (m + 1))) (e : Sym2 (Fin m)) :
    (G.comap Fin.castSucc).edgeRate e = G.edgeRate (e.map Fin.castSucc) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk]
    by_cases h : G.Adj u.castSucc v.castSucc
    · rw [edgeRate_of_mem (G := G.comap Fin.castSucc) (by simpa using h),
        edgeRate_of_mem (G := G) (by simpa using h)]
    · rw [edgeRate_of_notMem (G := G.comap Fin.castSucc) (by simpa using h),
        edgeRate_of_notMem (G := G) (by simpa using h)]

/-- Pendant-vertex monotonicity for the unweighted random walk spectral gap: if $m \ge 2$ and
`Fin.last m` has at most one neighbor in `Fin m`, then $\gamma^{\mathrm{RW}}(G) \le
\gamma^{\mathrm{RW}}(G[\mathrm{Fin}\,m])$. -/
theorem rwSpectralGap_le_comap_castSucc_of_pendant {m : ℕ} (hm : 2 ≤ m)
    (G : SimpleGraph (Fin (m + 1)))
    (hdeg : ∀ x y : Fin m, G.Adj (Fin.last m) x.castSucc → G.Adj (Fin.last m) y.castSucc → x = y) :
    G.rwSpectralGap ≤ (G.comap Fin.castSucc).rwSpectralGap := by
  classical
  let H := G.comap Fin.castSucc
  have hw_ex : ∃ w : Fin m, ∀ x : Fin m, G.Adj (Fin.last m) x.castSucc → x = w := by
    by_cases h : ∃ x : Fin m, G.Adj (Fin.last m) x.castSucc
    · obtain ⟨w, hw⟩ := h; exact ⟨w, fun x hx ↦ hdeg x w hx hw⟩
    · push Not at h; exact ⟨⟨0, by omega⟩, fun x hx ↦ absurd hx (h x)⟩
  obtain ⟨w, hw⟩ := hw_ex
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  obtain ⟨f, hfn, hfo, hfe⟩ := ProbabilityTheory.exists_unit_eigenvector_markovSpectralGap
    (ProbabilityTheory.isSymmetric_rwGenerator H.edgeRate)
    (ProbabilityTheory.rwGenerator_constOne H.edgeRate)
  have hf_sum : ∑ x : Fin m, f x = 0 := by
    simpa [ProbabilityTheory.inner_constOne_eq_sum] using hfo
  let c : ℂ := f w / ((m + 1 : ℕ) : ℂ)
  let u : EuclideanSpace ℂ (Fin (m + 1)) :=
    WithLp.toLp 2 (Fin.lastCases (f w) (fun x ↦ f x))
  let g : EuclideanSpace ℂ (Fin (m + 1)) :=
    u - c • ProbabilityTheory.constOne (Fin (m + 1))
  have hg_apply_cast : ∀ x : Fin m, g x.castSucc = f x - c := fun x ↦ by
    simp [g, u]
  have hg_apply_last : g (Fin.last m) = f w - c := by
    simp [g, u]
  have hg_orth : inner ℂ (ProbabilityTheory.constOne (Fin (m + 1))) g = 0 := by
    rw [ProbabilityTheory.inner_constOne_eq_sum, Fin.sum_univ_castSucc]
    simp_rw [hg_apply_cast, hg_apply_last]
    rw [Finset.sum_sub_distrib, hf_sum, zero_sub, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    dsimp only [c]
    field_simp [hm1]
    push_cast
    ring
  have hg_norm_sq : 1 ≤ ‖g‖ ^ 2 := by
    have hu_eq : u = g + c • ProbabilityTheory.constOne (Fin (m + 1)) := by
      simp [g]
    have hpyth : ‖u‖ ^ 2 = ‖g‖ ^ 2 + ‖c • ProbabilityTheory.constOne (Fin (m + 1))‖ ^ 2 := by
      rw [hu_eq, norm_add_sq (𝕜 := ℂ), RCLike.re_to_complex, inner_smul_right,
        ← inner_conj_symm, hg_orth, map_zero, mul_zero, Complex.zero_re]
      ring
    have hu_sq : ‖u‖ ^ 2 = 1 + ‖f w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hfsq : ∑ x : Fin m, ‖f x‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hfn, one_pow]
      rw [← hfsq]
      simp [u]
    have hc_sq : ‖c • ProbabilityTheory.constOne (Fin (m + 1))‖ ^ 2 =
        ‖f w‖ ^ 2 / ((m + 1 : ℕ) : ℝ) := by
      rw [norm_smul, mul_pow, ProbabilityTheory.norm_constOne_sq, Fintype.card_fin]
      dsimp only [c]
      rw [norm_div, Complex.norm_natCast, div_pow]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      field_simp [hm1.ne']
    have hle_div : ‖f w‖ ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ ‖f w‖ ^ 2 :=
      div_le_self (sq_nonneg _) (by exact_mod_cast (by omega : 1 ≤ m + 1))
    linarith
  have hdir : (inner ℂ g (-G.rwGenerator g)).re = (inner ℂ f (-H.rwGenerator f)).re := by
    rw [G.rwGenerator_def, H.rwGenerator_def,
      ProbabilityTheory.re_inner_neg_rwGenerator_eq_sum_sym2,
      ProbabilityTheory.re_inner_neg_rwGenerator_eq_sum_sym2]
    let emb : Sym2 (Fin m) ↪ Sym2 (Fin (m + 1)) :=
      ⟨Sym2.map Fin.castSucc, Sym2.map.injective (Fin.castSucc_injective m)⟩
    symm
    calc ∑ e : Sym2 (Fin m), H.edgeRate e * ProbabilityTheory.sym2DiffNormSq f e
        = ∑ e : Sym2 (Fin m), G.edgeRate (e.map Fin.castSucc) *
            ProbabilityTheory.sym2DiffNormSq g (e.map Fin.castSucc) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [edgeRate_comap_castSucc]
          congr 1
          induction e using Sym2.ind with
          | _ x y => simp [hg_apply_cast]
      _ = ∑ e' ∈ Finset.univ.map emb, G.edgeRate e' * ProbabilityTheory.sym2DiffNormSq g e' := by
          rw [Finset.sum_map]; rfl
      _ = ∑ e' : Sym2 (Fin (m + 1)), G.edgeRate e' * ProbabilityTheory.sym2DiffNormSq g e' := by
          refine Finset.sum_subset (Finset.subset_univ _) fun e' _ he' ↦ ?_
          induction e' using Sym2.ind with
          | _ a b =>
            revert he'
            refine Fin.lastCases ?_ (fun x ↦ ?_) a
            · refine Fin.lastCases ?_ (fun y ↦ ?_) b
              · intro _; simp
              · intro _
                by_cases hadj : G.Adj (Fin.last m) y.castSucc
                · have hyw : y = w := hw y hadj
                  subst hyw
                  simp [hg_apply_last, hg_apply_cast]
                · rw [edgeRate_of_notMem (G := G) (by simpa using hadj), zero_mul]
            · refine Fin.lastCases ?_ (fun y ↦ ?_) b
              · intro _
                by_cases hadj : G.Adj (Fin.last m) x.castSucc
                · have hxw : x = w := hw x hadj
                  subst hxw
                  simp [hg_apply_last, hg_apply_cast]
                · rw [edgeRate_of_notMem (G := G) (by simpa [G.adj_comm] using hadj), zero_mul]
              · intro he'
                exfalso
                exact he' (Finset.mem_map.mpr ⟨s(x, y), Finset.mem_univ _, rfl⟩)
  have hf_val : (inner ℂ f (-H.rwGenerator f)).re = H.rwSpectralGap := by
    rw [H.rwGenerator_def, H.rwSpectralGap_def, ProbabilityTheory.rwSpectralGap_def,
      show -ProbabilityTheory.rwGenerator H.edgeRate f =
        (-ProbabilityTheory.rwGenerator H.edgeRate) f from rfl,
      hfe, inner_smul_right, inner_self_eq_norm_sq_to_K, hfn]
    simp
  have hle := ProbabilityTheory.markovSpectralGap_mul_norm_sq_le G.rwGenerator hg_orth
  rw [G.rwGenerator_def, ← ProbabilityTheory.rwSpectralGap_def, ← G.rwSpectralGap_def] at hle
  rw [← G.rwGenerator_def, hdir, hf_val] at hle
  have hnn : 0 ≤ G.rwSpectralGap := G.rwSpectralGap_nonneg
  nlinarith

/-- Aldous-graph inheritance under adding a pendant (degree $\le 1$) vertex. -/
theorem isAldousGraph_of_pendant {m : ℕ} (hm : 2 ≤ m) (G : SimpleGraph (Fin (m + 1)))
    (hdeg : ∀ x y : Fin m, G.Adj (Fin.last m) x.castSucc → G.Adj (Fin.last m) y.castSucc → x = y)
    (hH : (G.comap Fin.castSucc).IsAldousGraph) : G.IsAldousGraph := by
  have hAld : ProbabilityTheory.SatisfiesAldousCondition (G.comap Fin.castSucc).edgeRate := hH
  have hgap := rwSpectralGap_le_comap_castSucc_of_pendant hm G hdeg
  rw [G.rwSpectralGap_def, (G.comap Fin.castSucc).rwSpectralGap_def] at hgap
  exact ProbabilityTheory.satisfiesAldousCondition_of_increasing_step hm hAld
    (fun e _ ↦ G.edgeRate_nonneg e)
    (fun e _ ↦ le_of_eq (edgeRate_comap_castSucc G e))
    hgap

private lemma isAldousGraph_of_isTree_fin :
    ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.IsTree → G.IsAldousGraph
  | 0, G, _ => G.isAldousGraph_of_subsingleton
  | 1, G, _ => G.isAldousGraph_of_subsingleton
  | 2, G, _ => ProbabilityTheory.satisfiesAldousCondition_fin_two G.edgeRate
  | m + 3, G, hG => by
    classical
    have : Nontrivial (Fin (m + 3)) :=
      ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
    let σ : Equiv.Perm (Fin (m + 3)) := Equiv.swap v (Fin.last (m + 2))
    let G' : SimpleGraph (Fin (m + 3)) := G.comap σ
    let φ : G' ≃g G := { toEquiv := σ, map_rel_iff' := Iff.rfl }
    have hG' : G'.IsTree := φ.isTree_iff.mpr hG
    have hdeg_last : G'.degree (Fin.last (m + 2)) = 1 := by
      rw [degree_eq_one_iff_existsUnique_adj] at hv ⊢
      obtain ⟨u, huv, hu⟩ := hv
      refine ⟨σ⁻¹ u, by simpa [G', σ] using huv, fun y hy ↦ ?_⟩
      have hσy : σ y = u := hu (σ y) (by simpa [G', σ] using hy)
      simpa using congr_arg σ.symm hσy
    have hpend : ∀ x y : Fin (m + 2),
        G'.Adj (Fin.last (m + 2)) x.castSucc →
        G'.Adj (Fin.last (m + 2)) y.castSucc → x = y := fun x y hx hy ↦ by
      obtain ⟨u, _, hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_last
      exact Fin.castSucc_injective _ ((hu _ hx).trans (hu _ hy).symm)
    let H : SimpleGraph (Fin (m + 2)) := G'.comap Fin.castSucc
    let ψ : H ≃g G'.induce ({Fin.last (m + 2)}ᶜ : Set (Fin (m + 3))) :=
      { toFun := fun x ↦ ⟨x.castSucc, Fin.castSucc_ne_last x⟩
        invFun := fun z ↦ ⟨z.val.val, Fin.val_lt_last z.property⟩
        left_inv := fun x ↦ Fin.ext rfl
        right_inv := fun z ↦ Subtype.ext (Fin.ext rfl)
        map_rel_iff' := Iff.rfl }
    have hH_tree : H.IsTree :=
      ψ.isTree_iff.mpr
        ⟨hG'.connected.induce_compl_singleton_of_degree_eq_one hdeg_last,
          hG'.isAcyclic.induce _⟩
    have hH_ald : H.IsAldousGraph := isAldousGraph_of_isTree_fin H hH_tree
    exact φ.isAldousGraph_iff.mp (isAldousGraph_of_pendant (by omega) G' hpend hH_ald)

/-- Every finite tree is an Aldous graph. -/
theorem IsTree.isAldousGraph {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    G.IsAldousGraph := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let φ : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G'] }
  exact φ.isAldousGraph_iff.mpr (isAldousGraph_of_isTree_fin G' (φ.isTree_iff.mp hG))

/-- Every finite path graph $P_n$ is an Aldous graph. -/
theorem isAldousGraph_pathGraph (n : ℕ) : (SimpleGraph.pathGraph n).IsAldousGraph := by
  rcases n with _ | n
  · exact isAldousGraph_of_subsingleton _
  · exact (isTree_pathGraph_add_one n).isAldousGraph

private lemma telescope_fin_diff {n : ℕ} (f : EuclideanSpace ℂ (Fin n))
    (a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    f ⟨b, hb⟩ - f ⟨a, by omega⟩ =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.val ∧ k.val < b),
        (f ⟨k.val + 1, by omega⟩ - f ⟨k.val, by omega⟩) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    have hemp : Finset.univ.filter (fun k : Fin (n - 1) ↦ 0 ≤ k.val ∧ k.val < 0) = ∅ := by
      ext k; simp
    rw [hemp, Finset.sum_empty, sub_self]
  | succ c ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · have hemp : Finset.univ.filter (fun k : Fin (n - 1) ↦ c + 1 ≤ k.val ∧ k.val < c + 1) = ∅ := by
        ext k; simp
      rw [hemp, Finset.sum_empty, sub_self]
    · have hac : a ≤ c := by omega
      let kc : Fin (n - 1) := ⟨c, by omega⟩
      have hfilt : Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.val ∧ k.val < c + 1) =
          insert kc (Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.val ∧ k.val < c)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kc]
        omega
      have hnotmem : kc ∉ Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.val ∧ k.val < c) := by
        simp [kc]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih hac (by omega)]
      ring

/-- Quadratic lower bound $2 / n^2 \le \gamma^{\mathrm{RW}}(P_n)$ for every path graph on
$n \ge 2$ vertices. -/
theorem two_div_sq_le_rwSpectralGap_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    2 / (n : ℝ) ^ 2 ≤ (SimpleGraph.pathGraph n).rwSpectralGap := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  obtain ⟨f, hfn, hfo, hfe⟩ := ProbabilityTheory.exists_unit_eigenvector_markovSpectralGap
    (ProbabilityTheory.isSymmetric_rwGenerator (pathGraph n).edgeRate)
    (ProbabilityTheory.rwGenerator_constOne (pathGraph n).edgeRate)
  have hf_sum : ∑ x : Fin n, f x = 0 := by
    simpa [ProbabilityTheory.inner_constOne_eq_sum] using hfo
  have hf_norm_sq : ∑ x : Fin n, ‖f x‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hfn, one_pow]
  let d : Fin (n - 1) → ℂ := fun k ↦ f ⟨k.val + 1, by omega⟩ - f ⟨k.val, by omega⟩
  let E : ℝ := ∑ k : Fin (n - 1), ‖d k‖ ^ 2
  have hE_eq : E = (pathGraph n).rwSpectralGap := by
    have hray : (inner ℂ f (-(pathGraph n).rwGenerator f)).re = (pathGraph n).rwSpectralGap := by
      rw [(pathGraph n).rwGenerator_def, (pathGraph n).rwSpectralGap_def,
        ProbabilityTheory.rwSpectralGap_def,
        show -ProbabilityTheory.rwGenerator (pathGraph n).edgeRate f =
          (-ProbabilityTheory.rwGenerator (pathGraph n).edgeRate) f from rfl,
        hfe, inner_smul_right, inner_self_eq_norm_sq_to_K, hfn]
      simp
    rw [← hray, (pathGraph n).re_inner_neg_rwGenerator_eq_sum_sym2]
    refine Finset.sum_bij (fun k _ ↦ s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [mem_edgeSet, pathGraph_adj]; left; rfl⟩)
      (fun k₁ _ k₂ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (congrArg (Fin.val (n := n)) h1)
        · exfalso
          have h1' : k₁.val = k₂.val + 1 := congrArg (Fin.val (n := n)) h1
          have h2' : k₁.val + 1 = k₂.val := congrArg (Fin.val (n := n)) h2
          omega)
      (fun e he ↦ by
        have hadj := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ u v =>
          rw [mem_edgeSet, pathGraph_adj] at hadj
          rcases hadj with h | h
          · refine ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
            congr 1; exact Fin.ext h
          · refine ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
            rw [Sym2.eq_swap]; congr 1; exact Fin.ext h)
      (fun k _ ↦ by
        simp [d, norm_sub_rev])
  have hpair_le : ∀ i j : Fin n, ‖f j - f i‖ ^ 2 ≤ (n : ℝ) * E := by
    have hle_ordered : ∀ a b : ℕ, (hab : a ≤ b) → (hb : b < n) →
        ‖f ⟨b, hb⟩ - f ⟨a, by omega⟩‖ ^ 2 ≤ (n : ℝ) * E := fun a b hab hb ↦ by
      let S := Finset.univ.filter (fun k : Fin (n - 1) ↦ a ≤ k.val ∧ k.val < b)
      have htel : f ⟨b, hb⟩ - f ⟨a, by omega⟩ = ∑ k ∈ S, d k :=
        telescope_fin_diff f a b hab hb
      have htri : ‖f ⟨b, hb⟩ - f ⟨a, by omega⟩‖ ≤ ∑ k ∈ S, ‖d k‖ := by
        rw [htel]; exact norm_sum_le S d
      have hsq1 : ‖f ⟨b, hb⟩ - f ⟨a, by omega⟩‖ ^ 2 ≤ (∑ k ∈ S, ‖d k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : (∑ k ∈ S, ‖d k‖) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, ‖d k‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hcard_le : (S.card : ℝ) ≤ (n : ℝ) := by
        have h1 : S.card ≤ Fintype.card (Fin (n - 1)) := Finset.card_le_univ S
        rw [Fintype.card_fin] at h1
        exact_mod_cast (by omega : S.card ≤ n)
      have hsum_le : ∑ k ∈ S, ‖d k‖ ^ 2 ≤ E :=
        Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg ‖d k‖
      calc ‖f ⟨b, hb⟩ - f ⟨a, by omega⟩‖ ^ 2
          ≤ (S.card : ℝ) * ∑ k ∈ S, ‖d k‖ ^ 2 := hsq1.trans hcs
        _ ≤ (n : ℝ) * E :=
          mul_le_mul hcard_le hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
    intro i j
    rcases le_total i.val j.val with h | h
    · exact hle_ordered i.val j.val h j.isLt
    · rw [norm_sub_rev]; exact hle_ordered j.val i.val h i.isLt
  have hdouble_eq : ∑ i : Fin n, ∑ j : Fin n, ‖f j - f i‖ ^ 2 = 2 * (n : ℝ) := by
    have hsplit : ∀ i j : Fin n,
        ‖f j - f i‖ ^ 2 = ‖f j‖ ^ 2 + ‖f i‖ ^ 2 - 2 * (inner ℂ (f j) (f i)).re := fun i j ↦ by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ _i : Fin n, ∑ j : Fin n, ‖f j‖ ^ 2 = (n : ℝ) := by
      simp [hf_norm_sq]
    have h2 : ∑ i : Fin n, ∑ _j : Fin n, ‖f i‖ ^ 2 = (n : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hf_norm_sq]
    have h3 : ∑ i : Fin n, ∑ j : Fin n, 2 * (inner ℂ (f j) (f i)).re = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum, ← Complex.re_sum, ← sum_inner, hf_sum, inner_zero_left,
        Complex.zero_re, mul_zero]
    rw [h1, h2, h3]; ring
  have hdouble_le : ∑ i : Fin n, ∑ j : Fin n, ‖f j - f i‖ ^ 2 ≤ (n : ℝ) ^ 3 * E := by
    calc ∑ i : Fin n, ∑ j : Fin n, ‖f j - f i‖ ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, (n : ℝ) * E :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j
      _ = (n : ℝ) ^ 3 * E := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hdouble_eq, hE_eq] at hdouble_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
  nlinarith

end AldousGraph
end SimpleGraph

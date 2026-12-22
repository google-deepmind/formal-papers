module

public import PaperLib.Geometry.IndexTheory.SphereThreeDirac.Spectrum
public import Mathlib.Algebra.DirectSum.Module

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Round Dirac Operator on $S^3$: Weight Spaces and Multiplicity Laws

$\mathrm{Spin}(2) \times \mathrm{Spin}(2)$ weight subspaces of `Poly4` and `PolySpinor`, exact
weight multiplicities (`0` or `1`) in `biharmonicSubmodule 2 j k`, `HarmonicDiracPlus k`, and
`HarmonicDiracMinus k`, and `DirectSum.IsInternal` weight decompositions of both eigenspaces.

## Main declarations

* `SphereThreeDirac.torusScalarWeightSpace`, `SphereThreeDirac.spinTorusWeightSpace`,
  `SphereThreeDirac.parityNeg`.
* `SphereThreeDirac.finrank_biharmonicWeightSpace`.
* `SphereThreeDirac.finrank_harmonicDiracPlus_weightSpace`,
  `SphereThreeDirac.finrank_harmonicDiracMinus_weightSpace`.
* `SphereThreeDirac.isInternal_harmonicDiracPlus_weightSpace`,
  `SphereThreeDirac.isInternal_harmonicDiracMinus_weightSpace`.

## References

* Sanchita Sharma, *Second-Jet Equivariant $η$ Separations on Lens Spaces*, arXiv:2606.06403
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal MvPolynomial

namespace SphereThreeDirac

/-! ### Section 1: Weight Spaces and Biharmonic Weight Multiplicities -/

section WeightSpaces

open MvPolynomial

/-- Scalar `(c₁, c₂)`-weight subspace of `Poly4` under `torusScalarPolyAct`. -/
def torusScalarWeightSpace (c₁ c₂ : ℤ) : Submodule ℂ Poly4 where
  carrier := {p | ∀ u v : Circle, torusScalarPolyAct u v p = ((u : ℂ) ^ c₁ * (v : ℂ) ^ c₂) • p}
  zero_mem' u v := by simp
  add_mem' hp hq u v := by simp [map_add, hp u v, hq u v, smul_add]
  smul_mem' a p hp u v := by simp [map_smul, hp u v, smul_comm a]

theorem torusScalarWeightSpace_def (c₁ c₂ : ℤ) :
    torusScalarWeightSpace c₁ c₂ =
      { carrier := {p | ∀ u v : Circle,
          torusScalarPolyAct u v p = ((u : ℂ) ^ c₁ * (v : ℂ) ^ c₂) • p}
        zero_mem' := fun u v ↦ by simp
        add_mem' := fun hp hq u v ↦ by simp [map_add, hp u v, hq u v, smul_add]
        smul_mem' := fun a p hp u v ↦ by simp [map_smul, hp u v, smul_comm a] } := by rfl

@[simp] theorem mem_torusScalarWeightSpace_iff {c₁ c₂ : ℤ} {p : Poly4} :
    p ∈ torusScalarWeightSpace c₁ c₂ ↔
      ∀ u v : Circle, torusScalarPolyAct u v p = ((u : ℂ) ^ c₁ * (v : ℂ) ^ c₂) • p := by rfl

/-- Spinor `(a₁, a₂)`-weight subspace of `PolySpinor` under `spinTorusPolyAct`. -/
def spinTorusWeightSpace (a₁ a₂ : ℤ) : Submodule ℂ PolySpinor where
  carrier := {x | ∀ u v : Circle, spinTorusPolyAct u v x = ((u : ℂ) ^ a₁ * (v : ℂ) ^ a₂) • x}
  zero_mem' u v := by simp
  add_mem' hx hy u v := by simp [map_add, hx u v, hy u v, smul_add]
  smul_mem' c x hx u v := by simp [map_smul, hx u v, smul_comm c]

theorem spinTorusWeightSpace_def (a₁ a₂ : ℤ) :
    spinTorusWeightSpace a₁ a₂ =
      { carrier := {x | ∀ u v : Circle,
          spinTorusPolyAct u v x = ((u : ℂ) ^ a₁ * (v : ℂ) ^ a₂) • x}
        zero_mem' := fun u v ↦ by simp
        add_mem' := fun hx hy u v ↦ by simp [map_add, hx u v, hy u v, smul_add]
        smul_mem' := fun c x hx u v ↦ by simp [map_smul, hx u v, smul_comm c] } := by rfl

@[simp] theorem mem_spinTorusWeightSpace_iff {a₁ a₂ : ℤ} {x : PolySpinor} :
    x ∈ spinTorusWeightSpace a₁ a₂ ↔
      ∀ u v : Circle, spinTorusPolyAct u v x = ((u : ℂ) ^ a₁ * (v : ℂ) ^ a₂) • x := by rfl

/-- Number of strictly negative entries in a weight `(a₁, a₂) : ℤ × ℤ`. -/
def parityNeg (a₁ a₂ : ℤ) : ℕ := (if a₁ < 0 then 1 else 0) + (if a₂ < 0 then 1 else 0)

theorem parityNeg_def :
    parityNeg = fun a₁ a₂ ↦ (if a₁ < 0 then 1 else 0) + (if a₂ < 0 then 1 else 0) := by rfl

@[simp] theorem parityNeg_apply (a₁ a₂ : ℤ) :
    parityNeg a₁ a₂ = (if a₁ < 0 then 1 else 0) + (if a₂ < 0 then 1 else 0) := by rfl

private lemma spinTorusWeightSpace_eq_prod (a₁ a₂ : ℤ) :
    spinTorusWeightSpace a₁ a₂ =
      (torusScalarWeightSpace (a₁ + 1) (a₂ - 1)).prod
        (torusScalarWeightSpace (a₁ - 1) (a₂ + 1)) := by
  ext ⟨p₁, p₂⟩
  simp only [mem_spinTorusWeightSpace_iff, Submodule.mem_prod, mem_torusScalarWeightSpace_iff,
    spinTorusPolyAct_apply, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd]
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩, fun ⟨h₁, h₂⟩ u v ↦ ⟨?_, ?_⟩⟩
  · have hu := Circle.coe_ne_zero u; have hv := Circle.coe_ne_zero v
    calc torusScalarPolyAct u v p₁
        = ((u : ℂ) * (v : ℂ)⁻¹) • (((u : ℂ)⁻¹ * (v : ℂ)) • torusScalarPolyAct u v p₁) := by
            rw [smul_smul, show ((u : ℂ) * (v : ℂ)⁻¹) * ((u : ℂ)⁻¹ * (v : ℂ)) = 1 by field_simp,
              one_smul]
      _ = ((u : ℂ) * (v : ℂ)⁻¹) • (((u : ℂ) ^ a₁ * (v : ℂ) ^ a₂) • p₁) := by rw [(h u v).1]
      _ = ((u : ℂ) ^ (a₁ + 1) * (v : ℂ) ^ (a₂ - 1)) • p₁ := by
            rw [smul_smul]; congr 1; rw [zpow_add₀ hu, zpow_sub₀ hv, zpow_one]; field_simp
  · have hu := Circle.coe_ne_zero u; have hv := Circle.coe_ne_zero v
    calc torusScalarPolyAct u v p₂
        = ((u : ℂ)⁻¹ * (v : ℂ)) • (((u : ℂ) * (v : ℂ)⁻¹) • torusScalarPolyAct u v p₂) := by
            rw [smul_smul, show ((u : ℂ)⁻¹ * (v : ℂ)) * ((u : ℂ) * (v : ℂ)⁻¹) = 1 by field_simp,
              one_smul]
      _ = ((u : ℂ)⁻¹ * (v : ℂ)) • (((u : ℂ) ^ a₁ * (v : ℂ) ^ a₂) • p₂) := by rw [(h u v).2]
      _ = ((u : ℂ) ^ (a₁ - 1) * (v : ℂ) ^ (a₂ + 1)) • p₂ := by
            rw [smul_smul]; congr 1; rw [zpow_sub₀ hu, zpow_add₀ hv, zpow_one]; field_simp
  · have hu := Circle.coe_ne_zero u; have hv := Circle.coe_ne_zero v
    rw [h₁ u v, smul_smul]; congr 1; rw [zpow_add₀ hu, zpow_sub₀ hv, zpow_one]; field_simp
  · have hu := Circle.coe_ne_zero u; have hv := Circle.coe_ne_zero v
    rw [h₂ u v, smul_smul]; congr 1; rw [zpow_sub₀ hu, zpow_add₀ hv, zpow_one]; field_simp

private lemma circle_zpow_eq_one_iff (c : ℤ) : (∀ u : Circle, (u : ℂ) ^ c = 1) ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h u ↦ by simp [h]⟩
  by_contra hc
  let θ : ℝ := 1 / ((c.natAbs : ℝ) + 1)
  have hθ : 0 < θ := by positivity
  have hexp : Complex.exp ((c : ℂ) * (θ : ℂ) * Complex.I) = 1 := by
    have hu := h (Circle.exp θ)
    rw [Circle.coe_exp, ← Complex.exp_intCast_mul] at hu
    simpa [mul_assoc, mul_left_comm] using hu
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have hre : (c : ℝ) * θ = (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this
  have hlt : |(c : ℝ) * θ| < 1 := by
    rw [abs_mul, abs_of_pos hθ, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    dsimp [θ]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Int.cast_zero, zero_mul, mul_eq_zero] at hre
    rcases hre with hc0 | hθ0
    · exact hc (Int.cast_injective (hc0.trans Int.cast_zero.symm))
    · exact hθ.ne' hθ0
  · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hge : 1 ≤ |(n : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]; nlinarith [Real.pi_gt_three]
    linarith [hre ▸ hge]

private def monoDeg₁ (s : (Fin 2 ⊕ Fin 2) →₀ ℕ) : ℤ := (s (Sum.inr 0) : ℤ) - s (Sum.inl 0)

private def monoDeg₂ (s : (Fin 2 ⊕ Fin 2) →₀ ℕ) : ℤ := (s (Sum.inr 1) : ℤ) - s (Sum.inl 1)

private lemma torusScalarPolyAct_coeff_weight (u v : Circle) (p : Poly4)
    (s : (Fin 2 ⊕ Fin 2) →₀ ℕ) :
    (torusScalarPolyAct u v p).coeff s =
      ((u : ℂ) ^ (2 * monoDeg₁ s) * (v : ℂ) ^ (2 * monoDeg₂ s)) * p.coeff s := by
  conv_lhs => rw [p.as_sum, map_sum]
  have hm (t : (Fin 2 ⊕ Fin 2) →₀ ℕ) (c : ℂ) :
      torusScalarPolyAct u v (monomial t c) =
        ((u : ℂ) ^ (2 * monoDeg₁ t) * (v : ℂ) ^ (2 * monoDeg₂ t)) • monomial t c := by
    have hpow (w : Circle) (a b : ℕ) : ((w : ℂ) ^ (-2 : ℤ)) ^ a * ((w : ℂ) ^ (2 : ℤ)) ^ b =
        (w : ℂ) ^ (2 * ((b : ℤ) - a)) := by
      simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (Circle.coe_ne_zero w)]; congr 1; ring
    have hX (i : Fin 2 ⊕ Fin 2) : torusScalarPolyAct u v (X i) =
        (match i with
          | Sum.inl 0 => (u : ℂ) ^ (-2 : ℤ) | Sum.inl 1 => (v : ℂ) ^ (-2 : ℤ)
          | Sum.inr 0 => (u : ℂ) ^ (2 : ℤ)  | Sum.inr 1 => (v : ℂ) ^ (2 : ℤ)) • X i := by
      rcases i with r | r <;> fin_cases r <;> simp
    rw [monomial_eq,
      Finsupp.prod_of_support_subset t (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      ← smul_eq_C_mul, map_smul, map_prod]
    simp_rw [map_pow, hX, smul_eq_C_mul, mul_pow, ← map_pow]
    simp only [Fintype.prod_sum_type, Fin.prod_univ_two, monoDeg₁, monoDeg₂]
    rw [← hpow u, ← hpow v, map_mul, map_mul, map_mul]; ring
  simp_rw [hm, coeff_sum, smul_monomial, smul_eq_mul, coeff_monomial]
  rw [Finset.sum_eq_single s] <;> [simp; (intro t _ hts; simp [hts.symm]);
    (intro hns; simp [notMem_support_iff.mp hns])]

private lemma torusScalarWeightSpace_eq_restrictSupport (c₁ c₂ : ℤ) :
    torusScalarWeightSpace c₁ c₂ =
      restrictSupport ℂ
        {s : (Fin 2 ⊕ Fin 2) →₀ ℕ | 2 * monoDeg₁ s = c₁ ∧ 2 * monoDeg₂ s = c₂} := by
  ext p
  rw [mem_torusScalarWeightSpace_iff, mem_restrictSupport_iff, Set.subset_def]
  constructor
  · intro h s hs
    have hcoeff (u v : Circle) :
        (u : ℂ) ^ (2 * monoDeg₁ s) * (v : ℂ) ^ (2 * monoDeg₂ s) =
          (u : ℂ) ^ c₁ * (v : ℂ) ^ c₂ := by
      have hc := congrArg (fun q : Poly4 ↦ q.coeff s) (h u v)
      rw [torusScalarPolyAct_coeff_weight] at hc
      simp only [AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hc
      exact mul_right_cancel₀ (mem_support_iff.mp hs) hc
    refine ⟨sub_eq_zero.mp ((circle_zpow_eq_one_iff _).mp fun u ↦ ?_),
      sub_eq_zero.mp ((circle_zpow_eq_one_iff _).mp fun v ↦ ?_)⟩
    · have hu := hcoeff u 1; simp only [Circle.coe_one, one_zpow, mul_one] at hu
      rw [zpow_sub₀ (Circle.coe_ne_zero u), hu, div_self (zpow_ne_zero _ (Circle.coe_ne_zero u))]
    · have hv := hcoeff 1 v; simp only [Circle.coe_one, one_zpow, one_mul] at hv
      rw [zpow_sub₀ (Circle.coe_ne_zero v), hv, div_self (zpow_ne_zero _ (Circle.coe_ne_zero v))]
  · intro h u v; ext s
    rw [torusScalarPolyAct_coeff_weight]
    simp only [AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hs : s ∈ p.support
    · obtain ⟨h1, h2⟩ := h s hs; rw [h1, h2]
    · simp [notMem_support_iff.mp hs]

private lemma torusScalarWeightSpace_eq_bot_of_not_even {c₁ c₂ : ℤ} (h : ¬ Even c₁ ∨ ¬ Even c₂) :
    torusScalarWeightSpace c₁ c₂ = ⊥ := by
  rw [torusScalarWeightSpace_eq_restrictSupport, eq_bot_iff]; intro p hp
  rw [mem_restrictSupport_iff, Set.subset_def] at hp
  rw [Submodule.mem_bot]; by_contra hp0
  obtain ⟨s, hs⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hp0)
  obtain ⟨h1, h2⟩ := hp s hs
  rcases h with h1' | h2'
  · exact h1' ⟨monoDeg₁ s, by omega⟩
  · exact h2' ⟨monoDeg₂ s, by omega⟩

private lemma abs_add_abs_parity (j k : ℕ) {m₁ m₂ : ℤ} (h : (k : ℤ) - j = m₁ + m₂) :
    ∃ q : ℤ, (j : ℤ) + k - (|m₁| + |m₂|) = 2 * q := by
  rcases le_total 0 m₁ with h1 | h1 <;> rcases le_total 0 m₂ with h2 | h2
  · exact ⟨j, by rw [abs_of_nonneg h1, abs_of_nonneg h2]; omega⟩
  · exact ⟨j + m₂, by rw [abs_of_nonneg h1, abs_of_nonpos h2]; omega⟩
  · exact ⟨j + m₁, by rw [abs_of_nonpos h1, abs_of_nonneg h2]; omega⟩
  · exact ⟨j + m₁ + m₂, by rw [abs_of_nonpos h1, abs_of_nonpos h2]; omega⟩

private lemma bihomogeneousWeightSpace_finrank (j k : ℕ) (m₁ m₂ : ℤ) :
    Module.finrank ℂ ↥(bihomogeneousSubmodule 2 j k ⊓ torusScalarWeightSpace (2 * m₁) (2 * m₂)) =
      if (k : ℤ) - j = m₁ + m₂ ∧ |m₁| + |m₂| ≤ (j : ℤ) + k then
        (((j : ℤ) + k - (|m₁| + |m₂|)) / 2 + 1).toNat
      else 0 := by
  let S : Set ((Fin 2 ⊕ Fin 2) →₀ ℕ) :=
    {s | holoDeg s = j ∧ antiHoloDeg s = k ∧ monoDeg₁ s = m₁ ∧ monoDeg₂ s = m₂}
  have hres : bihomogeneousSubmodule 2 j k ⊓ torusScalarWeightSpace (2 * m₁) (2 * m₂) =
      restrictSupport ℂ S := by
    ext p
    simp only [Submodule.mem_inf, mem_bihomogeneousSubmodule_iff,
      torusScalarWeightSpace_eq_restrictSupport, mem_restrictSupport_iff, Set.subset_def, S,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ s hs ↦ ⟨(h1 s hs).1, (h1 s hs).2, by have := (h2 s hs).1; omega,
        by have := (h2 s hs).2; omega⟩,
      fun h ↦ ⟨fun s hs ↦ ⟨(h s hs).1, (h s hs).2.1⟩, fun s hs ↦ ⟨by rw [(h s hs).2.2.1],
        by rw [(h s hs).2.2.2]⟩⟩⟩
  rw [hres, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ S)]
  by_cases hcond : (k : ℤ) - j = m₁ + m₂ ∧ |m₁| + |m₂| ≤ (j : ℤ) + k
  · simp only [eq_true hcond, ite_true]
    let a : ℤ := max 0 (-m₁)
    let b : ℤ := min (j : ℤ) (k - m₁)
    let mkS (t : ℤ) : (Fin 2 ⊕ Fin 2) →₀ ℕ := Finsupp.onFinset Finset.univ
      (fun i ↦ match i with
        | Sum.inl 0 => t.toNat | Sum.inl 1 => (j - t).toNat
        | Sum.inr 0 => (t + m₁).toNat | Sum.inr 1 => (k - t - m₁).toNat)
      (fun _ _ ↦ Finset.mem_univ _)
    let e : ↥S ≃ ↥(Finset.Icc a b) :=
      { toFun := fun s ↦ ⟨s.val (Sum.inl 0), Finset.mem_Icc.mpr <| by
          have ⟨hj, hk, hm1, hm2⟩ := s.property
          rw [holoDeg_def, Fin.sum_univ_two] at hj
          rw [antiHoloDeg_def, Fin.sum_univ_two] at hk
          dsimp [monoDeg₁, monoDeg₂] at hm1 hm2; dsimp [a, b]; omega⟩
        invFun := fun t ↦ ⟨mkS t.val, by
          have ht := Finset.mem_Icc.mp t.property; dsimp [a, b] at ht
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [holoDeg_def, Fin.sum_univ_two]; dsimp [mkS]; omega
          · rw [antiHoloDeg_def, Fin.sum_univ_two]; dsimp [mkS]; omega
          · dsimp [monoDeg₁, mkS]; omega
          · dsimp [monoDeg₂, mkS]; omega⟩
        left_inv := fun s ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
          have ⟨hj, hk, hm1, hm2⟩ := s.property
          rw [holoDeg_def, Fin.sum_univ_two] at hj
          rw [antiHoloDeg_def, Fin.sum_univ_two] at hk
          dsimp [monoDeg₁, monoDeg₂] at hm1 hm2
          rcases i with r | r <;> fin_cases r <;> dsimp [mkS] <;> omega
        right_inv := fun t ↦ Subtype.ext <| by
          have ht := Finset.mem_Icc.mp t.property; dsimp [a, b] at ht; dsimp [mkS]; omega }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    congr 1; dsimp [a, b]
    rcases le_total 0 m₁ with hm1 | hm1 <;> rcases le_total 0 m₂ with hm2 | hm2 <;>
      [rw [abs_of_nonneg hm1, abs_of_nonneg hm2] at *;
       rw [abs_of_nonneg hm1, abs_of_nonpos hm2] at *;
       rw [abs_of_nonpos hm1, abs_of_nonneg hm2] at *;
       rw [abs_of_nonpos hm1, abs_of_nonpos hm2] at *] <;> omega
  · simp only [eq_false hcond, ite_false]
    have : IsEmpty ↥S := ⟨fun s ↦ by
      have ⟨hj, hk, hm1, hm2⟩ := s.property
      rw [holoDeg_def, Fin.sum_univ_two] at hj
      rw [antiHoloDeg_def, Fin.sum_univ_two] at hk
      dsimp [monoDeg₁, monoDeg₂] at hm1 hm2
      rcases le_total 0 m₁ with hm1' | hm1' <;> rcases le_total 0 m₂ with hm2' | hm2'
      · exact hcond ⟨by omega, by rw [abs_of_nonneg hm1', abs_of_nonneg hm2']; omega⟩
      · exact hcond ⟨by omega, by rw [abs_of_nonneg hm1', abs_of_nonpos hm2']; omega⟩
      · exact hcond ⟨by omega, by rw [abs_of_nonpos hm1', abs_of_nonneg hm2']; omega⟩
      · exact hcond ⟨by omega, by rw [abs_of_nonpos hm1', abs_of_nonpos hm2']; omega⟩⟩
    exact Nat.card_of_isEmpty

private lemma torusScalarPolyAct_normSqPoly (u v : Circle) :
    torusScalarPolyAct u v (normSqPoly 2) = normSqPoly 2 := by
  have hterm (r : Fin 2) : torusScalarPolyAct u v (X (Sum.inl r) * X (Sum.inr r)) =
      X (Sum.inl r) * X (Sum.inr r) := by
    fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, map_mul, torusScalarPolyAct_X_inl_zero,
        torusScalarPolyAct_X_inr_zero, smul_eq_C_mul]
      rw [mul_mul_mul_comm, ← map_mul, ← zpow_add₀ (Circle.coe_ne_zero u),
        neg_add_cancel, zpow_zero, map_one, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, map_mul, torusScalarPolyAct_X_inl_one,
        torusScalarPolyAct_X_inr_one, smul_eq_C_mul]
      rw [mul_mul_mul_comm, ← map_mul, ← zpow_add₀ (Circle.coe_ne_zero v),
        neg_add_cancel, zpow_zero, map_one, one_mul]
  rw [normSqPoly_def, map_sum]; exact Finset.sum_congr rfl fun r _ ↦ hterm r

/-- Exact multiplicity (`0` or `1`) of weight `(2 m₁, 2 m₂)` in `biharmonicSubmodule 2 j k`. -/
theorem finrank_biharmonicWeightSpace (j k : ℕ) (m₁ m₂ : ℤ) :
    Module.finrank ℂ ↥(biharmonicSubmodule 2 j k ⊓ torusScalarWeightSpace (2 * m₁) (2 * m₂)) =
      if (k : ℤ) - j = m₁ + m₂ ∧ |m₁| + |m₂| ≤ (j : ℤ) + k then 1 else 0 := by
  rcases j with _ | j
  · rw [biharmonicSubmodule_zero_left, bihomogeneousWeightSpace_finrank]
    split_ifs with h <;> [skip; rfl]
    obtain ⟨q, hq⟩ := abs_add_abs_parity 0 k h.1
    have hq0 : q = 0 := by
      have : |m₁| + |m₂| ≥ m₁ + m₂ := add_le_add (le_abs_self _) (le_abs_self _)
      omega
    rw [hq, hq0, mul_zero]; simp
  · rcases k with _ | k
    · rw [biharmonicSubmodule_zero_right, bihomogeneousWeightSpace_finrank]
      split_ifs with h <;> [skip; rfl]
      obtain ⟨q, hq⟩ := abs_add_abs_parity (j + 1) 0 h.1
      have hq0 : q = 0 := by
        have : |m₁| + |m₂| ≥ -(m₁ + m₂) := by
          linarith [neg_le_abs m₁, neg_le_abs m₂]
        omega
      rw [hq, hq0, mul_zero]; simp
    · let W := torusScalarWeightSpace (2 * m₁) (2 * m₂)
      let H := biharmonicSubmodule 2 (j + 1) (k + 1)
      let B₁ := bihomogeneousSubmodule 2 (j + 1) (k + 1)
      let B₀ := bihomogeneousSubmodule 2 j k
      let M := LinearMap.mulLeft ℂ (normSqPoly 2)
      have hdisj : Disjoint (H ⊓ W) ((B₀ ⊓ W).map M) :=
        disjoint_biharmonicSubmodule_map_mulLeft_normSqPoly.mono
          inf_le_left (Submodule.map_mono inf_le_left)
      have hsup0 : H ⊔ B₀.map M = B₁ :=
        biharmonicSubmodule_sup_map_mulLeft_normSqPoly (m := 2) (j := j) (k := k)
      have hsup : (H ⊓ W) ⊔ (B₀ ⊓ W).map M = B₁ ⊓ W := by
        refine le_antisymm (sup_le (inf_le_inf_right _ inf_le_left) (fun p ⟨q, hq, hp⟩ ↦ ?_))
          (fun p ⟨hpB, hpW⟩ ↦ ?_)
        · rw [← hp]; refine ⟨?_, ?_⟩
          · exact hsup0 ▸ Submodule.mem_sup_right (Submodule.mem_map_of_mem hq.1)
          · intro u v
            rw [LinearMap.mulLeft_apply, map_mul, torusScalarPolyAct_normSqPoly,
              mem_torusScalarWeightSpace_iff.mp hq.2 u v, smul_eq_C_mul, smul_eq_C_mul]; ring
        · have hp' : p ∈ H ⊔ B₀.map M := hsup0.symm ▸ hpB
          rcases Submodule.mem_sup.mp hp' with ⟨h, hh, _, ⟨q, hq, rfl⟩, rfl⟩
          have hmem (u v : Circle) :
              (torusScalarPolyAct u v h - ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • h) ∈ H ∧
              (torusScalarPolyAct u v q - ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • q) ∈ B₀ ∧
              (torusScalarPolyAct u v h - ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • h) +
                M (torusScalarPolyAct u v q -
                  ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • q) = 0 := by
            refine ⟨Submodule.sub_mem _ (torusScalarPolyAct_mem_biharmonic u v hh)
                (Submodule.smul_mem _ _ hh),
              Submodule.sub_mem _ (mem_bihomogeneousSubmodule_iff.mpr
                (isBihomogeneous_torusScalarPolyAct u v (mem_bihomogeneousSubmodule_iff.mp hq)))
                (Submodule.smul_mem _ _ hq), ?_⟩
            have hact := mem_torusScalarWeightSpace_iff.mp hpW u v
            rw [map_add, LinearMap.mulLeft_apply, map_mul, torusScalarPolyAct_normSqPoly] at hact
            calc (torusScalarPolyAct u v h - ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • h) +
                  M (torusScalarPolyAct u v q - ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • q)
                = (torusScalarPolyAct u v h + normSqPoly 2 * torusScalarPolyAct u v q) -
                    ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • (h + normSqPoly 2 * q) := by
                    rw [LinearMap.mulLeft_apply, mul_sub, mul_smul_comm, smul_add]; abel
              _ = 0 := by rw [hact, sub_self]
          have hzero (u v : Circle) :
              torusScalarPolyAct u v h - ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • h = 0 ∧
              M (torusScalarPolyAct u v q - ((u : ℂ) ^ (2 * m₁) * (v : ℂ) ^ (2 * m₂)) • q) = 0 :=
            Submodule.disjoint_iff_add_eq_zero.mp
              disjoint_biharmonicSubmodule_map_mulLeft_normSqPoly
              (hmem u v).1 (Submodule.mem_map_of_mem (hmem u v).2.1) (hmem u v).2.2
          have hhW : h ∈ W := fun u v ↦ sub_eq_zero.mp (hzero u v).1
          have hqW : q ∈ W := fun u v ↦ sub_eq_zero.mp <|
            (mul_eq_zero.mp (hzero u v).2).resolve_left normSqPoly_ne_zero
          exact Submodule.mem_sup.mpr ⟨h, ⟨hh, hhW⟩, M q, Submodule.mem_map_of_mem ⟨hq, hqW⟩, rfl⟩
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq (H ⊓ W) ((B₀ ⊓ W).map M)
      rw [hsup, hdisj.eq_bot, finrank_bot, add_zero,
        ← (Submodule.equivMapOfInjective M (mul_right_injective₀ normSqPoly_ne_zero)
          (B₀ ⊓ W)).finrank_eq] at hdim
      have hB₁ := bihomogeneousWeightSpace_finrank (j + 1) (k + 1) m₁ m₂
      have hB₀ := bihomogeneousWeightSpace_finrank j k m₁ m₂
      dsimp [H, B₁, B₀, W] at hdim
      rw [hB₁, hB₀] at hdim
      clear hB₁ hB₀
      push_cast at hdim ⊢
      by_cases heq : (k : ℤ) - j = m₁ + m₂
      · have heq1 : (k : ℤ) + 1 - ((j : ℤ) + 1) = m₁ + m₂ := by omega
        obtain ⟨q, hq⟩ := abs_add_abs_parity j k heq
        have hq1 : (j : ℤ) + 1 + ((k : ℤ) + 1) - (|m₁| + |m₂|) = 2 * (q + 1) := by omega
        rcases lt_trichotomy q (-1) with hq_lt | rfl | hq_gt
        · have hb1 : ¬ (|m₁| + |m₂| ≤ (j : ℤ) + 1 + ((k : ℤ) + 1)) := by omega
          have hb0 : ¬ (|m₁| + |m₂| ≤ (j : ℤ) + k) := by omega
          simp only [eq_false hb1, eq_false hb0, and_false, ite_false] at hdim ⊢; omega
        · have hb1 : |m₁| + |m₂| ≤ (j : ℤ) + 1 + ((k : ℤ) + 1) := by omega
          have hb0 : ¬ (|m₁| + |m₂| ≤ (j : ℤ) + k) := by omega
          simp only [eq_true heq, eq_true heq1, eq_true hb1, eq_false hb0, and_self, and_false,
            ite_true, ite_false, hq1] at hdim ⊢
          simp at hdim; omega
        · have hb1 : |m₁| + |m₂| ≤ (j : ℤ) + 1 + ((k : ℤ) + 1) := by omega
          have hb0 : |m₁| + |m₂| ≤ (j : ℤ) + k := by omega
          simp only [eq_true heq, eq_true heq1, eq_true hb1, eq_true hb0, and_self, ite_true,
            hq1, hq] at hdim ⊢
          have hs1 : (2 * (q + 1) / 2 + 1).toNat = q.toNat + 2 := by omega
          have hs0 : (2 * q / 2 + 1).toNat = q.toNat + 1 := by omega
          omega
      · have heq1 : (k : ℤ) + 1 - ((j : ℤ) + 1) ≠ m₁ + m₂ := by omega
        simp only [eq_false heq, eq_false heq1, false_and, ite_false] at hdim ⊢; omega

end WeightSpaces

/-! ### Section 2: Dirac Eigenspace Weight Multiplicities and Internal Splitting -/

section WeightMultiplicitiesAndSplitting

open MvPolynomial

private lemma polyM1_eq_smul_of_mem_weight {m₁ m₂ : ℤ} {p : Poly4}
    (hp : p ∈ torusScalarWeightSpace (2 * m₁) (2 * m₂)) :
    polyM1 p = ((m₂ - m₁ : ℤ) : ℂ) • p := by
  rw [torusScalarWeightSpace_eq_restrictSupport, mem_restrictSupport_iff, Set.subset_def] at hp
  have hx (i : Fin 2 ⊕ Fin 2) (s : (Fin 2 ⊕ Fin 2) →₀ ℕ) (c : ℂ) :
      X i * pderiv i (monomial s c) = (s i : ℂ) • monomial s c := by
    rw [X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul]
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨h1, h2⟩ := hp s hs
  simp only [polyM1_apply, hx, ← sub_smul, ← add_smul]
  congr 1
  have hint : (s (Sum.inl 0) : ℤ) - s (Sum.inr 0) - s (Sum.inl 1) + s (Sum.inr 1) = m₂ - m₁ := by
    dsimp [monoDeg₁, monoDeg₂] at h1 h2; omega
  exact_mod_cast hint

private lemma iSupIndep_biharmonicSpinor :
    iSupIndep (fun p : ℕ × ℕ ↦ BiharmonicSpinor p.1 p.2) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum q hq
  have hcoord (p : ℕ × ℕ) (hp : p ∈ s) :
      (v p).1 ∈ biharmonicSubmodule 2 p.1 p.2 ∧ (v p).2 ∈ biharmonicSubmodule 2 p.1 p.2 :=
    mem_BiharmonicSpinor_iff.mp (hv p hp)
  have hzero (f : PolySpinor → Poly4)
      (hfb : ∀ p ∈ s, f (v p) ∈ biharmonicSubmodule 2 p.1 p.2)
      (hfs : ∑ p ∈ s, f (v p) = 0) : f (v q) = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := Finset.ne_empty_iff_nonempty.mp (mt support_eq_empty.mp hne)
    have hmq := (mem_biharmonicSubmodule_iff.mp (hfb q hq)).1 m hm
    have hcoeff : ∑ p ∈ s, (f (v p)).coeff m = 0 := by
      have := congrArg (fun g : Poly4 ↦ g.coeff m) hfs
      simpa [coeff_sum] using this
    have hrest : ∀ p ∈ s, p ≠ q → (f (v p)).coeff m = 0 := fun p hp hpq ↦ by
      by_contra hmp
      have hmp' := (mem_biharmonicSubmodule_iff.mp (hfb p hp)).1 m (mem_support_iff.mpr hmp)
      exact hpq (Prod.ext (hmp'.1.symm.trans hmq.1) (hmp'.2.symm.trans hmq.2))
    rw [Finset.sum_eq_single q hrest (fun hnq ↦ (hnq hq).elim)] at hcoeff
    exact (mem_support_iff.mp hm) hcoeff
  exact Prod.ext
    (hzero Prod.fst (fun p hp ↦ (hcoord p hp).1)
      (by simpa only [Prod.fst_sum, Prod.fst_zero] using congrArg Prod.fst hsum))
    (hzero Prod.snd (fun p hp ↦ (hcoord p hp).2)
      (by simpa only [Prod.snd_sum, Prod.snd_zero] using congrArg Prod.snd hsum))

private lemma iSup_antidiag_inf_spinTorusWeightSpace (K : ℕ) (a₁ a₂ : ℤ) :
    (⨆ p ∈ Finset.antidiagonal K, BiharmonicSpinor p.1 p.2) ⊓ spinTorusWeightSpace a₁ a₂ =
      ⨆ p ∈ Finset.antidiagonal K, BiharmonicSpinor p.1 p.2 ⊓ spinTorusWeightSpace a₁ a₂ := by
  refine le_antisymm ?_
    (iSup₂_le fun p hp ↦
      inf_le_inf_right _ (le_iSup₂ (f := fun p _ ↦ BiharmonicSpinor p.1 p.2) p hp))
  intro x ⟨hxA, hxW⟩
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hxA
  have hyW (u v : Circle) : ∀ p ∈ Finset.antidiagonal K,
      spinTorusPolyAct u v (y p).val - ((u : ℂ) ^ a₁ * (v : ℂ) ^ a₂) • (y p).val = 0 := by
    have hsum0 : ∑ p ∈ Finset.antidiagonal K,
        (spinTorusPolyAct u v (y p).val - ((u : ℂ) ^ a₁ * (v : ℂ) ^ a₂) • (y p).val) = 0 := by
      simp only [Finset.sum_sub_distrib, ← map_sum, ← Finset.smul_sum, hy]
      exact sub_eq_zero.mpr (mem_spinTorusWeightSpace_iff.mp hxW u v)
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp iSupIndep_biharmonicSpinor
      (Finset.antidiagonal K) _ (fun p _ ↦ Submodule.sub_mem _
        (spinTorusPolyAct_mem_biharmonicSpinor u v (y p).property) (Submodule.smul_mem _ _
            (y p).property))
      hsum0
  rw [← hy]
  exact Submodule.sum_mem _ fun p hp ↦ Submodule.mem_iSup_of_mem p
    (Submodule.mem_iSup_of_mem hp ⟨(y p).property, fun u v ↦ sub_eq_zero.mp (hyW u v p hp)⟩)

private lemma biharmonicSpinor_inf_weightSpace_eq_bot {j k : ℕ} {a₁ a₂ : ℤ}
    (h : ¬ Odd a₁ ∨ ¬ Odd a₂ ∨ (k : ℤ) - j ≠ (a₁ + a₂) / 2) :
    BiharmonicSpinor j k ⊓ spinTorusWeightSpace a₁ a₂ = ⊥ := by
  rw [BiharmonicSpinor_def, spinTorusWeightSpace_eq_prod, Submodule.prod_inf_prod]
  have hbot (c₁ c₂ : ℤ) (hc : c₁ + c₂ = a₁ + a₂) (hc1 : c₁ = a₁ + 1 ∨ c₁ = a₁ - 1) :
      biharmonicSubmodule 2 j k ⊓ torusScalarWeightSpace c₁ c₂ = ⊥ := by
    by_cases he : Even c₁ ∧ Even c₂
    · obtain ⟨m₁, rfl⟩ := he.1; obtain ⟨m₂, rfl⟩ := he.2
      simp_rw [← two_mul] at *
      have hne : (k : ℤ) - j ≠ m₁ + m₂ := by
        rcases h with h1 | h2 | h3
        · exfalso; apply h1
          rcases hc1 with h | h <;> [exact ⟨m₁ - 1, by omega⟩; exact ⟨m₁, by omega⟩]
        · exfalso; apply h2
          rcases hc1 with h | h <;> [exact ⟨m₂, by omega⟩; exact ⟨m₂ - 1, by omega⟩]
        · omega
      have h0 := finrank_biharmonicWeightSpace j k m₁ m₂
      simp only [eq_false hne, false_and, ite_false] at h0
      exact Submodule.finrank_eq_zero.mp h0
    · rw [not_and_or] at he
      rw [torusScalarWeightSpace_eq_bot_of_not_even he, inf_bot_eq]
  rw [hbot (a₁ + 1) (a₂ - 1) (by ring) (Or.inl rfl),
    hbot (a₁ - 1) (a₂ + 1) (by ring) (Or.inr rfl), Submodule.prod_bot]

private lemma odd_weight_bounds (K : ℕ) {q₁ q₂ : ℤ} :
    let a₁ := 2 * q₁ + 1; let a₂ := 2 * q₂ + 1
    let m₁ := q₁ + 1; let m₂ := q₂
    (((K : ℤ) - (m₁ + m₂)) % 2 = 0 →
      (|a₁| + |a₂| ≤ 2 * ((K : ℤ) + 1) ↔
        |m₁| + |m₂| ≤ (K : ℤ) ∨ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ))) ∧
    (((K : ℤ) - (m₁ + m₂)) % 2 = 0 →
      (|a₁| + |a₂| ≤ 2 * (K : ℤ) ↔
        |m₁| + |m₂| ≤ (K : ℤ) ∧ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ))) ∧
    (|a₁| + |a₂| ≤ 2 * ((K : ℤ) + 1) →
      (parityNeg a₁ a₂ % 2 = (K + 1 - (|a₁| + |a₂|).natAbs / 2 + 1) % 2 ↔
        ((K : ℤ) - (m₁ + m₂)) % 2 = 0)) ∧
    (|a₁| + |a₂| ≤ 2 * (K : ℤ) →
      (parityNeg a₁ a₂ % 2 = (K - (|a₁| + |a₂|).natAbs / 2) % 2 ↔
        ((K : ℤ) - (m₁ + m₂)) % 2 = 0)) ∧
    (((K : ℤ) - (m₁ + m₂)) % 2 = 0 →
      |m₁| + |m₂| ≤ (K : ℤ) → (K : ℤ) < |m₁ - 1| + |m₂ + 1| → m₂ - m₁ = K) ∧
    (((K : ℤ) - (m₁ + m₂)) % 2 = 0 →
      (K : ℤ) < |m₁| + |m₂| → |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ) → -(m₂ + 1 - (m₁ - 1)) = K) := by
  intro a₁ a₂ m₁ m₂
  have hN : ((|a₁| + |a₂|).natAbs : ℤ) = |a₁| + |a₂| := Int.natAbs_of_nonneg (by positivity)
  rcases le_or_gt 0 q₁ with hq1 | hq1 <;> rcases le_or_gt 0 q₂ with hq2 | hq2
  · have hb : |a₁| = a₁ ∧ |a₂| = a₂ ∧ |m₁| = m₁ ∧ |m₂| = m₂ ∧
        |m₁ - 1| = m₁ - 1 ∧ |m₂ + 1| = m₂ + 1 :=
      ⟨abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega),
        abs_of_nonneg (by omega), abs_of_nonneg (by omega), abs_of_nonneg (by omega)⟩
    have hpn : parityNeg a₁ a₂ = 0 := by dsimp [parityNeg]; split_ifs <;> omega
    rw [hb.1, hb.2.1] at hN
    rw [hpn, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
    have hdiv : (a₁ + a₂).natAbs / 2 = (q₁ + q₂ + 1).toNat := by omega
    rw [hdiv]
    refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      by omega, by omega⟩
  · have hb : |a₁| = a₁ ∧ |a₂| = -a₂ ∧ |m₁| = m₁ ∧ |m₂| = -m₂ ∧
        |m₁ - 1| = m₁ - 1 ∧ |m₂ + 1| = -(m₂ + 1) :=
      ⟨abs_of_nonneg (by omega), abs_of_neg (by omega), abs_of_nonneg (by omega),
        abs_of_neg (by omega), abs_of_nonneg (by omega), abs_of_nonpos (by omega)⟩
    have hpn : parityNeg a₁ a₂ = 1 := by dsimp [parityNeg]; split_ifs <;> omega
    rw [hb.1, hb.2.1] at hN
    rw [hpn, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
    have hdiv : (a₁ + -a₂).natAbs / 2 = (q₁ - q₂).toNat := by omega
    rw [hdiv]
    refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      by omega, by omega⟩
  · have hb : |a₁| = -a₁ ∧ |a₂| = a₂ ∧ |m₁| = -m₁ ∧ |m₂| = m₂ ∧
        |m₁ - 1| = -(m₁ - 1) ∧ |m₂ + 1| = m₂ + 1 :=
      ⟨abs_of_neg (by omega), abs_of_nonneg (by omega), abs_of_nonpos (by omega),
        abs_of_nonneg (by omega), abs_of_neg (by omega), abs_of_nonneg (by omega)⟩
    have hpn : parityNeg a₁ a₂ = 1 := by dsimp [parityNeg]; split_ifs <;> omega
    rw [hb.1, hb.2.1] at hN
    rw [hpn, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
    have hdiv : (-a₁ + a₂).natAbs / 2 = (q₂ - q₁).toNat := by omega
    rw [hdiv]
    refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      by omega, by omega⟩
  · have hb : |a₁| = -a₁ ∧ |a₂| = -a₂ ∧ |m₁| = -m₁ ∧ |m₂| = -m₂ ∧
        |m₁ - 1| = -(m₁ - 1) ∧ |m₂ + 1| = -(m₂ + 1) :=
      ⟨abs_of_neg (by omega), abs_of_neg (by omega), abs_of_nonpos (by omega),
        abs_of_neg (by omega), abs_of_neg (by omega), abs_of_nonpos (by omega)⟩
    have hpn : parityNeg a₁ a₂ = 2 := by dsimp [parityNeg]; split_ifs <;> omega
    rw [hb.1, hb.2.1] at hN
    rw [hpn, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2]
    have hdiv : (-a₁ + -a₂).natAbs / 2 = (-q₁ - q₂ - 1).toNat := by omega
    rw [hdiv]
    refine ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega,
      by omega, by omega⟩

private lemma submodule_eq_sup_eigenspaces_of_sq_w {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : Submodule ℂ M) (T : M →ₗ[ℂ] M) (lam : ℂ) (hlam : 2 * lam ≠ 0)
    (hS : ∀ x ∈ S, T x ∈ S) (hsq : ∀ x ∈ S, (T ^ 2) x = (lam ^ 2) • x) :
    S = (S ⊓ LinearMap.ker (T - lam • LinearMap.id)) ⊔
        (S ⊓ LinearMap.ker (T + lam • LinearMap.id)) ∧
      Disjoint (S ⊓ LinearMap.ker (T - lam • LinearMap.id))
        (S ⊓ LinearMap.ker (T + lam • LinearMap.id)) := by
  refine ⟨le_antisymm (fun x hx ↦ ?_) (sup_le inf_le_left inf_le_left),
    Submodule.disjoint_def.mpr fun x hx1 hx2 ↦ ?_⟩
  · set xp := (2 * lam)⁻¹ • (T x + lam • x); set xm := (2 * lam)⁻¹ • (lam • x - T x)
    have hT2 : T (T x) = (lam ^ 2) • x := hsq x hx
    have h1 : (2 * lam)⁻¹ * lam ^ 2 = lam * ((2 * lam)⁻¹ * lam) := by ring
    have h2 : (2 * lam)⁻¹ * lam = lam * (2 * lam)⁻¹ := by ring
    refine Submodule.mem_sup.mpr ⟨xp, ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ (hS x hx)
      (Submodule.smul_mem _ _ hx)), LinearMap.mem_ker.mpr <| by
        change T xp - lam • xp = 0; dsimp [xp]
        rw [map_smul, map_add, map_smul, hT2, smul_add, smul_smul, smul_add, smul_smul, h1, h2]
        module⟩, xm, ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hx)
      (hS x hx)), LinearMap.mem_ker.mpr <| by
        change T xm + lam • xm = 0; dsimp [xm]
        rw [map_smul, map_sub, map_smul, hT2, smul_sub, smul_smul, smul_sub, smul_smul, h1, h2]
        module⟩, by dsimp [xp, xm]; rw [← smul_add,
          show (T x + lam • x) + (lam • x - T x) = (2 * lam) • x by module,
          smul_smul, inv_mul_cancel₀ hlam, one_smul]⟩
  · have h1 : T x = lam • x := sub_eq_zero.mp (by simpa using LinearMap.mem_ker.mp hx1.2)
    have h2 : T x = (-lam) • x := by
      simpa [add_eq_zero_iff_eq_neg, ← neg_smul] using LinearMap.mem_ker.mp hx2.2
    exact (smul_eq_zero.mp (by rw [two_mul, add_smul]; nth_rw 1 [← h1]; rw [h2, neg_smul,
      neg_add_cancel])).resolve_left hlam

private lemma finrank_antidiag_dirac_weight (K : ℕ) (a₁ a₂ : ℤ) :
    let A := ⨆ p ∈ Finset.antidiagonal K, BiharmonicSpinor p.1 p.2
    let W := spinTorusWeightSpace a₁ a₂
    let T : PolySpinor →ₗ[ℂ] PolySpinor := diracZeroPolyOp + LinearMap.id
    let lam : ℂ := (K : ℂ) + 1
    Module.finrank ℂ ↥(A ⊓ W ⊓ LinearMap.ker (T - lam • LinearMap.id)) =
      (if Odd a₁ ∧ Odd a₂ ∧ |a₁| + |a₂| ≤ 2 * ((K : ℤ) + 1) ∧
          parityNeg a₁ a₂ % 2 = (K + 1 - (|a₁| + |a₂|).natAbs / 2 + 1) % 2 then 1 else 0) ∧
    Module.finrank ℂ ↥(A ⊓ W ⊓ LinearMap.ker (T + lam • LinearMap.id)) =
      (if Odd a₁ ∧ Odd a₂ ∧ |a₁| + |a₂| ≤ 2 * (K : ℤ) ∧
          parityNeg a₁ a₂ % 2 = (K - (|a₁| + |a₂|).natAbs / 2) % 2 then 1 else 0) := by
  classical
  intro A W T lam
  have hAW : A ⊓ W = ⨆ p ∈ Finset.antidiagonal K, BiharmonicSpinor p.1 p.2 ⊓ W :=
    iSup_antidiag_inf_spinTorusWeightSpace K a₁ a₂
  by_cases ho : Odd a₁ ∧ Odd a₂
  · obtain ⟨ho1, ho2⟩ := ho
    obtain ⟨q₁, rfl⟩ := ho1; obtain ⟨q₂, rfl⟩ := ho2
    let m₁ : ℤ := q₁ + 1; let m₂ : ℤ := q₂
    have hm₁ : (2 * q₁ + 1) + 1 = 2 * m₁ := by ring
    have hm₂ : (2 * q₂ + 1) - 1 = 2 * m₂ := by ring
    have hm₁' : (2 * q₁ + 1) - 1 = 2 * (m₁ - 1) := by ring
    have hm₂' : (2 * q₂ + 1) + 1 = 2 * (m₂ + 1) := by ring
    obtain ⟨hb1, hb2, hpar1, hpar2, hsign1, hsign2⟩ := odd_weight_bounds K (q₁ := q₁) (q₂ := q₂)
    by_cases hpair : ∃ p ∈ Finset.antidiagonal K, (p.2 : ℤ) - p.1 = m₁ + m₂
    · obtain ⟨⟨j₀, k₀⟩, hp₀, hkj₀⟩ := hpair
      have hj₀k₀ : j₀ + k₀ = K := Finset.mem_antidiagonal.mp hp₀
      have hparK : ((K : ℤ) - (m₁ + m₂)) % 2 = 0 := by omega
      have hcollapse : A ⊓ W = BiharmonicSpinor j₀ k₀ ⊓ W := by
        rw [hAW]; refine le_antisymm (iSup₂_le fun p hp ↦ ?_)
          (le_iSup₂ (f := fun p _ ↦ BiharmonicSpinor p.1 p.2 ⊓ W) (j₀, k₀) hp₀)
        by_cases hpeq : p = (j₀, k₀)
        · subst hpeq; exact le_rfl
        · have hpK : p.1 + p.2 = K := Finset.mem_antidiagonal.mp hp
          rcases p with ⟨j, k⟩
          have hkj : (k : ℤ) - j ≠ (2 * q₁ + 1 + (2 * q₂ + 1)) / 2 := fun h ↦
            hpeq (Prod.ext (by dsimp at hkj₀; omega) (by dsimp at hkj₀; omega))
          rw [biharmonicSpinor_inf_weightSpace_eq_bot (Or.inr (Or.inr hkj))]
          exact bot_le
      let V := BiharmonicSpinor j₀ k₀ ⊓ W
      let Vp := V ⊓ LinearMap.ker (T - lam • LinearMap.id)
      let Vm := V ⊓ LinearMap.ker (T + lam • LinearMap.id)
      have hT_mem : ∀ x ∈ V, T x ∈ V := fun x ⟨hxB, hxW⟩ ↦
        ⟨Submodule.add_mem _ (diracZeroPolyOp_mem_biharmonicSpinor hxB) hxB,
         fun u v ↦ by
           simp only [T, LinearMap.add_apply, LinearMap.id_apply, map_add]
           rw [← diracZeroPolyOp_spinTorusPolyAct, mem_spinTorusWeightSpace_iff.mp hxW u v,
             map_smul, smul_add]⟩
      have hT_sq : ∀ x ∈ V, (T ^ 2) x = (lam ^ 2) • x := fun x ⟨hxB, _⟩ ↦ by
        have hcast : (j₀ : ℂ) + k₀ = K := by exact_mod_cast hj₀k₀
        simpa [T, lam, hcast] using diracZeroPolyOp_add_id_sq_mem_biharmonicSpinor hxB
      have hlam2 : 2 * lam ≠ 0 := by
        dsimp [lam]; exact mul_ne_zero two_ne_zero (by exact_mod_cast Nat.succ_ne_zero K)
      obtain ⟨hsup, hdisj⟩ := submodule_eq_sup_eigenspaces_of_sq_w V T lam hlam2 hT_mem hT_sq
      have : FiniteDimensional ℂ V := by
        have hBV : V ≤ BiharmonicSpinor j₀ k₀ := inf_le_left
        have : FiniteDimensional ℂ (BiharmonicSpinor j₀ k₀) := by
          rw [BiharmonicSpinor_def]
          exact Module.Finite.equiv ((biharmonicSubmodule 2 j₀ k₀).prodEquiv
            (biharmonicSubmodule 2 j₀ k₀)).symm
        exact Submodule.finiteDimensional_of_le hBV
      have hdim_sum : Module.finrank ℂ Vp + Module.finrank ℂ Vm = Module.finrank ℂ V := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
        rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero] at h
        exact h.symm
      let V₁ := biharmonicSubmodule 2 j₀ k₀ ⊓ torusScalarWeightSpace (2 * m₁) (2 * m₂)
      let V₂ := biharmonicSubmodule 2 j₀ k₀ ⊓ torusScalarWeightSpace (2 * (m₁ - 1)) (2 * (m₂ + 1))
      have hVprod : V = V₁.prod V₂ := by
        dsimp [V, W, V₁, V₂]
        rw [BiharmonicSpinor_def, spinTorusWeightSpace_eq_prod, Submodule.prod_inf_prod,
          hm₁, hm₂, hm₁', hm₂']
      have hdim_prod : Module.finrank ℂ V = Module.finrank ℂ V₁ + Module.finrank ℂ V₂ := by
        rw [hVprod, (Submodule.prodEquiv V₁ V₂).finrank_eq, Module.finrank_prod]
      have hjkZ : (j₀ : ℤ) + k₀ = K := by exact_mod_cast hj₀k₀
      have hd₁ : Module.finrank ℂ V₁ = if |m₁| + |m₂| ≤ (K : ℤ) then 1 else 0 := by
        dsimp [V₁]; rw [finrank_biharmonicWeightSpace, hkj₀, hjkZ]; simp
      have hd₂ : Module.finrank ℂ V₂ = if |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ) then 1 else 0 := by
        dsimp [V₂]; rw [finrank_biharmonicWeightSpace,
          show (m₁ - 1) + (m₂ + 1) = m₁ + m₂ by ring, hkj₀, hjkZ]; simp
      have htwo_not : ∀ (s : ℂ), s = lam ∨ s = -lam →
          V₁ ≠ ⊥ → V₂ ≠ ⊥ → (∀ x ∈ V, T x = s • x) → False := fun s hs_lam hV1 hV2 hs ↦ by
        obtain ⟨p₁, hp₁, hp₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV1
        obtain ⟨p₂, hp₂, hp₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV2
        have hT1 := hs (p₁, 0) (hVprod.symm ▸ Submodule.mem_prod.mpr ⟨hp₁, zero_mem _⟩)
        have hT2 := hs (0, p₂) (hVprod.symm ▸ Submodule.mem_prod.mpr ⟨zero_mem _, hp₂⟩)
        have hm1p := polyM1_eq_smul_of_mem_weight hp₁.2
        have hm2p := polyM1_eq_smul_of_mem_weight hp₂.2
        have hc1 : (((m₂ - m₁ : ℤ) : ℂ) + 1) • p₁ = s • p₁ := by
          have := congrArg Prod.fst hT1
          simp only [T, LinearMap.add_apply, LinearMap.id_apply, diracZeroPolyOp_apply,
            map_zero, add_zero, Prod.fst_add, Prod.smul_fst, hm1p] at this
          rwa [add_smul, one_smul]
        have hc2 : (((-(m₂ + 1 - (m₁ - 1)) : ℤ) : ℂ) + 1) • p₂ = s • p₂ := by
          have := congrArg Prod.snd hT2
          simp only [T, LinearMap.add_apply, LinearMap.id_apply, diracZeroPolyOp_apply,
            map_zero, zero_sub, Prod.snd_add, Prod.smul_snd, hm2p] at this
          rw [← neg_smul] at this; push_cast at this ⊢; rwa [add_smul, one_smul]
        have hs1 := smul_left_injective ℂ hp₁0 hc1
        have hs2 := smul_left_injective ℂ hp₂0 hc2
        have hsum0 : (0 : ℂ) = s + s := by
          calc (0 : ℂ) = (((m₂ - m₁ : ℤ) : ℂ) + 1) +
                (((-(m₂ + 1 - (m₁ - 1)) : ℤ) : ℂ) + 1) := by push_cast; ring
            _ = s + s := by rw [hs1, hs2]
        rcases hs_lam with rfl | rfl
        · exact hlam2 (by linear_combination -hsum0)
        · exact hlam2 (by linear_combination hsum0)
      have hplus : Module.finrank ℂ Vp =
          if |m₁| + |m₂| ≤ (K : ℤ) ∨ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ) then 1 else 0 := by
        rw [hd₁, hd₂] at hdim_prod
        by_cases h1 : |m₁| + |m₂| ≤ (K : ℤ) <;> by_cases h2 : |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ)
        · simp only [eq_true h1, eq_true h2, ite_true] at hdim_prod
          have hV1ne : V₁ ≠ ⊥ := fun hb ↦ by
            rw [hb, finrank_bot] at hd₁; simp only [eq_true h1, ite_true] at hd₁; omega
          have hV2ne : V₂ ≠ ⊥ := fun hb ↦ by
            rw [hb, finrank_bot] at hd₂; simp only [eq_true h2, ite_true] at hd₂; omega
          have hp_pos : 0 < Module.finrank ℂ Vp := by
            by_contra h0
            have hbot : Vp = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
            have hbot' : V ⊓ LinearMap.ker (T - lam • LinearMap.id) = ⊥ := hbot
            have heq : V = Vm := by rw [hsup, hbot', bot_sup_eq]
            exact htwo_not (-lam) (Or.inr rfl) hV1ne hV2ne fun x hx ↦ by
              have hk := LinearMap.mem_ker.mp (heq ▸ hx).2
              rwa [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
                add_eq_zero_iff_eq_neg, ← neg_smul] at hk
          have hm_pos : 0 < Module.finrank ℂ Vm := by
            by_contra h0
            have hbot : Vm = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
            have hbot' : V ⊓ LinearMap.ker (T + lam • LinearMap.id) = ⊥ := hbot
            have heq : V = Vp := by rw [hsup, hbot', sup_bot_eq]
            exact htwo_not lam (Or.inl rfl) hV1ne hV2ne fun x hx ↦ by
              have hk := LinearMap.mem_ker.mp (heq ▸ hx).2
              rwa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                sub_eq_zero] at hk
          simp only [eq_true h1, true_or, ite_true]; omega
        · simp only [eq_true h1, eq_false h2, ite_true, ite_false] at hdim_prod
          have hV2 : V₂ = ⊥ := (Submodule.finrank_eq_zero (S := V₂)).mp
            (by rw [hd₂]; simp only [eq_false h2, ite_false])
          have hsign := hsign1 hparK h1 (lt_of_not_ge h2)
          have hV1ne : V₁ ≠ ⊥ := fun hb ↦ by
            rw [hb, finrank_bot] at hd₁; simp only [eq_true h1, ite_true] at hd₁; omega
          obtain ⟨p₁, hp₁, hp₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV1ne
          have hx1V : (p₁, (0 : Poly4)) ∈ V :=
            hVprod.symm ▸ Submodule.mem_prod.mpr ⟨hp₁, zero_mem _⟩
          have hTx2 : (T (p₁, (0 : Poly4))).2 = 0 := by
            have h2m : (T (p₁, (0 : Poly4))).2 ∈ V₂ :=
              (Submodule.mem_prod.mp (hVprod ▸ hT_mem _ hx1V)).2
            rwa [hV2, Submodule.mem_bot] at h2m
          have hx1p : (p₁, (0 : Poly4)) ∈ Vp := ⟨hx1V, LinearMap.mem_ker.mpr <| by
            refine Prod.ext ?_ (by simpa [T, Prod.snd_zero] using hTx2)
            have hm1p := polyM1_eq_smul_of_mem_weight hp₁.2
            have hK1 : (m₂ - m₁ : ℤ) = K := hsign
            simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.id_apply, diracZeroPolyOp_apply, map_zero, add_zero, Prod.fst_sub,
              Prod.fst_add, Prod.smul_fst, Prod.fst_zero, hm1p, hK1]
            dsimp [lam]; push_cast; module⟩
          have hpos : 0 < Module.finrank ℂ Vp := by
            by_contra h0
            have hb : Vp = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
            rw [hb, Submodule.mem_bot] at hx1p; exact hp₁0 (congrArg Prod.fst hx1p)
          simp only [eq_true h1, true_or, ite_true]; omega
        · simp only [eq_false h1, eq_true h2, ite_false, ite_true] at hdim_prod
          have hV1 : V₁ = ⊥ := (Submodule.finrank_eq_zero (S := V₁)).mp
            (by rw [hd₁]; simp only [eq_false h1, ite_false])
          have hsign := hsign2 hparK (lt_of_not_ge h1) h2
          have hV2ne : V₂ ≠ ⊥ := fun hb ↦ by
            rw [hb, finrank_bot] at hd₂; simp only [eq_true h2, ite_true] at hd₂; omega
          obtain ⟨p₂, hp₂, hp₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV2ne
          have hx2V : ((0 : Poly4), p₂) ∈ V :=
            hVprod.symm ▸ Submodule.mem_prod.mpr ⟨zero_mem _, hp₂⟩
          have hTx1 : (T ((0 : Poly4), p₂)).1 = 0 := by
            have h1m : (T ((0 : Poly4), p₂)).1 ∈ V₁ :=
              (Submodule.mem_prod.mp (hVprod ▸ hT_mem _ hx2V)).1
            rwa [hV1, Submodule.mem_bot] at h1m
          have hx2p : ((0 : Poly4), p₂) ∈ Vp := ⟨hx2V, LinearMap.mem_ker.mpr <| by
            refine Prod.ext (by simpa [T, Prod.fst_zero] using hTx1) ?_
            have hm2p := polyM1_eq_smul_of_mem_weight hp₂.2
            simp only [T, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.id_apply, diracZeroPolyOp_apply, map_zero, zero_sub, Prod.snd_sub,
              Prod.snd_add, Prod.smul_snd, Prod.snd_zero, hm2p]
            rw [← neg_smul, ← Int.cast_neg, show -(m₂ + 1 - (m₁ - 1)) = (K : ℤ) from hsign]
            dsimp [lam]; push_cast; module⟩
          have hpos : 0 < Module.finrank ℂ Vp := by
            by_contra h0
            have hb : Vp = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
            rw [hb, Submodule.mem_bot] at hx2p; exact hp₂0 (congrArg Prod.snd hx2p)
          simp only [eq_true h2, or_true, ite_true]; omega
        · simp only [eq_false h1, eq_false h2, ite_false] at hdim_prod
          simp only [eq_false h1, eq_false h2, or_self, ite_false]; omega
      rw [hcollapse]
      have ho1' : Odd (2 * q₁ + 1) := ⟨q₁, rfl⟩
      have ho2' : Odd (2 * q₂ + 1) := ⟨q₂, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hplus]; simp only [eq_true ho1', eq_true ho2', true_and]
        by_cases hB : |2 * q₁ + 1| + |2 * q₂ + 1| ≤ 2 * ((K : ℤ) + 1)
        · have hB' : |m₁| + |m₂| ≤ (K : ℤ) ∨ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ) :=
            (hb1 hparK).mp hB
          simp only [eq_true hB', eq_true hB, eq_true ((hpar1 hB).mpr hparK), and_self, ite_true]
        · have hB' : ¬ (|m₁| + |m₂| ≤ (K : ℤ) ∨ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ)) :=
            fun hc ↦ hB ((hb1 hparK).mpr hc)
          simp only [eq_false hB', eq_false hB, false_and, ite_false]
      · have hminus : Module.finrank ℂ Vm =
            if |m₁| + |m₂| ≤ (K : ℤ) ∧ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ) then 1 else 0 := by
          rw [hd₁, hd₂] at hdim_prod; rw [hplus] at hdim_sum
          by_cases h1 : |m₁| + |m₂| ≤ (K : ℤ) <;> by_cases h2 : |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ)
          · simp only [eq_true h1, eq_true h2, and_self, true_or,
              ite_true] at hdim_prod hdim_sum ⊢
            omega
          · simp only [eq_true h1, eq_false h2, and_false, true_or, ite_true,
              ite_false] at hdim_prod hdim_sum ⊢
            omega
          · simp only [eq_false h1, eq_true h2, false_and, or_true, ite_false,
              ite_true] at hdim_prod hdim_sum ⊢
            omega
          · simp only [eq_false h1, eq_false h2, and_self, or_self,
              ite_false] at hdim_prod hdim_sum ⊢
            omega
        rw [hminus]; simp only [eq_true ho1', eq_true ho2', true_and]
        by_cases hB : |2 * q₁ + 1| + |2 * q₂ + 1| ≤ 2 * (K : ℤ)
        · have hB' : |m₁| + |m₂| ≤ (K : ℤ) ∧ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ) :=
            (hb2 hparK).mp hB
          simp only [eq_true hB', eq_true hB, eq_true ((hpar2 hB).mpr hparK), and_self, ite_true]
        · have hB' : ¬ (|m₁| + |m₂| ≤ (K : ℤ) ∧ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ)) :=
            fun hc ↦ hB ((hb2 hparK).mpr hc)
          simp only [eq_false hB', eq_false hB, false_and, ite_false]
    · have hbot : A ⊓ W = ⊥ := by
        rw [hAW, eq_bot_iff]; refine iSup₂_le fun p hp ↦ ?_
        have hne' : (p.2 : ℤ) - p.1 ≠ (2 * q₁ + 1 + (2 * q₂ + 1)) / 2 := fun hkj ↦
          hpair ⟨p, hp, by dsimp [m₁, m₂]; omega⟩
        rw [biharmonicSpinor_inf_weightSpace_eq_bot (Or.inr (Or.inr hne'))]
      have hz1 : Module.finrank ℂ ↥(A ⊓ W ⊓ LinearMap.ker (T - lam • LinearMap.id)) = 0 := by
        rw [hbot, bot_inf_eq, finrank_bot]
      have hz2 : Module.finrank ℂ ↥(A ⊓ W ⊓ LinearMap.ker (T + lam • LinearMap.id)) = 0 := by
        rw [hbot, bot_inf_eq, finrank_bot]
      rw [hz1, hz2]
      have hbad : ¬ (((K : ℤ) - (m₁ + m₂)) % 2 = 0 ∧
          (|m₁| + |m₂| ≤ (K : ℤ) ∨ |m₁ - 1| + |m₂ + 1| ≤ (K : ℤ))) := by
        rintro ⟨hpk, hle⟩
        have hbounds : -(K : ℤ) ≤ m₁ + m₂ ∧ m₁ + m₂ ≤ (K : ℤ) := by
          rcases hle with h | h
          · exact ⟨by linarith [neg_le_abs m₁, neg_le_abs m₂],
              by linarith [le_abs_self m₁, le_abs_self m₂]⟩
          · have : m₁ - 1 + (m₂ + 1) = m₁ + m₂ := by ring
            exact ⟨by linarith [neg_le_abs (m₁ - 1), neg_le_abs (m₂ + 1)],
              by linarith [le_abs_self (m₁ - 1), le_abs_self (m₂ + 1)]⟩
        exact hpair ⟨(((K : ℤ) - (m₁ + m₂)).toNat / 2, ((K : ℤ) + (m₁ + m₂)).toNat / 2),
          Finset.mem_antidiagonal.mpr (by omega), by omega⟩
      have hf1 : ¬ (|2 * q₁ + 1| + |2 * q₂ + 1| ≤ 2 * ((K : ℤ) + 1) ∧
          parityNeg (2 * q₁ + 1) (2 * q₂ + 1) % 2 =
            (K + 1 - (|2 * q₁ + 1| + |2 * q₂ + 1|).natAbs / 2 + 1) % 2) := fun ⟨hl, hp⟩ ↦
        let hpk := (hpar1 hl).mp hp
        hbad ⟨hpk, (hb1 hpk).mp hl⟩
      have hf2 : ¬ (|2 * q₁ + 1| + |2 * q₂ + 1| ≤ 2 * (K : ℤ) ∧
          parityNeg (2 * q₁ + 1) (2 * q₂ + 1) % 2 =
            (K - (|2 * q₁ + 1| + |2 * q₂ + 1|).natAbs / 2) % 2) := fun ⟨hl, hp⟩ ↦
        let hpk := (hpar2 hl).mp hp
        hbad ⟨hpk, Or.inl ((hb2 hpk).mp hl).1⟩
      refine ⟨?_, ?_⟩
      · simp only [eq_false hf1, and_false, ite_false]
      · simp only [eq_false hf2, and_false, ite_false]
  · rw [not_and_or] at ho
    have hbot : A ⊓ W = ⊥ := by
      rw [hAW, eq_bot_iff]; refine iSup₂_le fun p _ ↦ ?_
      rw [biharmonicSpinor_inf_weightSpace_eq_bot (by
        rcases ho with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2))]
    have hz1 : Module.finrank ℂ ↥(A ⊓ W ⊓ LinearMap.ker (T - lam • LinearMap.id)) = 0 := by
      rw [hbot, bot_inf_eq, finrank_bot]
    have hz2 : Module.finrank ℂ ↥(A ⊓ W ⊓ LinearMap.ker (T + lam • LinearMap.id)) = 0 := by
      rw [hbot, bot_inf_eq, finrank_bot]
    rw [hz1, hz2]
    rcases ho with h1 | h2
    · refine ⟨?_, ?_⟩ <;> simp only [eq_false h1, false_and, ite_false]
    · refine ⟨?_, ?_⟩ <;> simp only [eq_false h2, false_and, and_false, ite_false]

/-- Exact multiplicity (`0` or `1`) of spin weight `(a₁, a₂)` in `HarmonicDiracPlus k`. -/
theorem finrank_harmonicDiracPlus_weightSpace (k : ℕ) (a₁ a₂ : ℤ) :
    Module.finrank ℂ ↥(HarmonicDiracPlus k ⊓ spinTorusWeightSpace a₁ a₂) =
      if Odd a₁ ∧ Odd a₂ ∧ |a₁| + |a₂| ≤ 2 * ((k : ℤ) + 1) ∧
          parityNeg a₁ a₂ % 2 = (k + 1 - (|a₁| + |a₂|).natAbs / 2 + 1) % 2 then
        1 else 0 := by
  have hker : LinearMap.ker (diracPolyOp - ((k : ℂ) + 3 / 2) • LinearMap.id) =
      LinearMap.ker ((diracZeroPolyOp + (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor)) -
        ((k : ℂ) + 1) • LinearMap.id) := by
    congr 1; refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      diracPolyOp_def]
    module
  rw [HarmonicDiracPlus_def, hker, inf_right_comm]
  exact (finrank_antidiag_dirac_weight k a₁ a₂).1

/-- Exact multiplicity (`0` or `1`) of spin weight `(a₁, a₂)` in `HarmonicDiracMinus k`. -/
theorem finrank_harmonicDiracMinus_weightSpace (k : ℕ) (a₁ a₂ : ℤ) :
    Module.finrank ℂ ↥(HarmonicDiracMinus k ⊓ spinTorusWeightSpace a₁ a₂) =
      if Odd a₁ ∧ Odd a₂ ∧ |a₁| + |a₂| ≤ 2 * ((k : ℤ) + 1) ∧
          parityNeg a₁ a₂ % 2 = (k + 1 - (|a₁| + |a₂|).natAbs / 2) % 2 then
        1 else 0 := by
  have hker : LinearMap.ker (diracPolyOp + ((k : ℂ) + 3 / 2) • LinearMap.id) =
      LinearMap.ker ((diracZeroPolyOp + (LinearMap.id : PolySpinor →ₗ[ℂ] PolySpinor)) +
        (((k + 1 : ℕ) : ℂ) + 1) • LinearMap.id) := by
    congr 1; refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, diracPolyOp_def]
    push_cast; module
  rw [HarmonicDiracMinus_def, hker, inf_right_comm]
  exact (finrank_antidiag_dirac_weight (k + 1) a₁ a₂).2

private lemma weight_sum_mem_invariant (T : Submodule ℂ PolySpinor)
    (hT : ∀ u v : Circle, ∀ x ∈ T, spinTorusPolyAct u v x ∈ T) :
    ∀ (n : ℕ) (s : Finset (ℤ × ℤ)) (f : ℤ × ℤ → PolySpinor),
      s.card = n → (∀ w ∈ s, f w ∈ spinTorusWeightSpace w.1 w.2) →
      (∑ w ∈ s, f w) ∈ T → ∀ w ∈ s, f w ∈ T := by
  intro n; induction n with
  | zero =>
    intro s _ hcard _ _ w hw; rw [Finset.card_eq_zero.mp hcard] at hw
    exact False.elim (Finset.notMem_empty _ hw)
  | succ n ih =>
    intro s f hcard hf hsum w hw
    by_cases he : s.erase w = ∅
    · have hs : s = {w} := by
        ext z; constructor
        · intro hz; rw [Finset.mem_singleton]; by_contra hne
          exact Finset.notMem_empty _ (he ▸ Finset.mem_erase.mpr ⟨hne, hz⟩)
        · intro hz; rw [Finset.mem_singleton.mp hz]; exact hw
      rwa [hs, Finset.sum_singleton] at hsum
    · obtain ⟨w₁, hw₁⟩ := Finset.ne_empty_iff_nonempty.mp he
      obtain ⟨hne, hw₁s⟩ := Finset.mem_erase.mp hw₁
      have hsep : ∃ u v : Circle,
          (u : ℂ) ^ w.1 * (v : ℂ) ^ w.2 ≠ (u : ℂ) ^ w₁.1 * (v : ℂ) ^ w₁.2 := by
        by_contra hno; push Not at hno
        have h1 : w.1 = w₁.1 := sub_eq_zero.mp ((circle_zpow_eq_one_iff _).mp fun u ↦ by
          have hu := hno u 1; simp only [Circle.coe_one, one_zpow, mul_one] at hu
          rw [zpow_sub₀ (Circle.coe_ne_zero u), hu,
            div_self (zpow_ne_zero _ (Circle.coe_ne_zero u))])
        have h2 : w.2 = w₁.2 := sub_eq_zero.mp ((circle_zpow_eq_one_iff _).mp fun v ↦ by
          have hv := hno 1 v; simp only [Circle.coe_one, one_zpow, one_mul] at hv
          rw [zpow_sub₀ (Circle.coe_ne_zero v), hv,
            div_self (zpow_ne_zero _ (Circle.coe_ne_zero v))])
        exact hne (Prod.ext h1 h2).symm
      obtain ⟨u₀, v₀, hne_c⟩ := hsep
      let c₁ : ℂ := (u₀ : ℂ) ^ w₁.1 * (v₀ : ℂ) ^ w₁.2
      let L : PolySpinor →ₗ[ℂ] PolySpinor := spinTorusPolyAct u₀ v₀ - c₁ • LinearMap.id
      have hLf_sum : (∑ x ∈ s.erase w₁, L (f x)) ∈ T := by
        have h1 : L (f w₁) = 0 := by
          simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            mem_spinTorusWeightSpace_iff.mp (hf w₁ hw₁s) u₀ v₀, sub_self, c₁]
        have h2 : ∑ x ∈ s, L (f x) = ∑ x ∈ s.erase w₁, L (f x) := by
          rw [← Finset.add_sum_erase s _ hw₁s, h1, zero_add]
        rw [← h2, ← map_sum]
        exact Submodule.sub_mem _ (hT u₀ v₀ _ hsum) (Submodule.smul_mem _ _ hsum)
      have hLf_mem : ∀ x ∈ s.erase w₁, L (f x) ∈ spinTorusWeightSpace x.1 x.2 := fun x hx ↦ by
        have hxW := hf x (Finset.mem_erase.mp hx).2
        simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          mem_spinTorusWeightSpace_iff.mp hxW u₀ v₀, ← sub_smul]
        exact Submodule.smul_mem _ _ hxW
      have hLw := ih (s.erase w₁) (fun x ↦ L (f x))
        (by rw [Finset.card_erase_of_mem hw₁s, hcard]; simp)
        hLf_mem hLf_sum w (Finset.mem_erase.mpr ⟨hne.symm, hw⟩)
      have hLfw : L (f w) = ((u₀ : ℂ) ^ w.1 * (v₀ : ℂ) ^ w.2 - c₁) • f w := by
        simp only [L, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          mem_spinTorusWeightSpace_iff.mp (hf w hw) u₀ v₀, ← sub_smul]
      rw [hLfw] at hLw
      have hsub0 : (u₀ : ℂ) ^ w.1 * (v₀ : ℂ) ^ w.2 - c₁ ≠ 0 := sub_ne_zero.mpr hne_c
      have hmem := Submodule.smul_mem T ((u₀ : ℂ) ^ w.1 * (v₀ : ℂ) ^ w.2 - c₁)⁻¹ hLw
      rwa [smul_smul, inv_mul_cancel₀ hsub0, one_smul] at hmem

private lemma iSup_spinTorusWeightSpace_eq_top :
    (⨆ w : ℤ × ℤ, spinTorusWeightSpace w.1 w.2) = ⊤ := by
  rw [eq_top_iff]; intro ⟨p₁, p₂⟩ _
  have hpoly (p : Poly4) (m : Poly4 → PolySpinor)
      (hm_add : ∀ a b, m (a + b) = m a + m b)
      (hm_mono : ∀ s c, ∃ w : ℤ × ℤ, m (monomial s c) ∈ spinTorusWeightSpace w.1 w.2) :
      m p ∈ ⨆ w : ℤ × ℤ, spinTorusWeightSpace w.1 w.2 := by
    rw [p.as_sum]
    induction p.support using Finset.induction with
    | empty => simp [show m 0 = 0 from by have := hm_add 0 0; simpa using this.symm]
    | @insert s t hst ih =>
      rw [Finset.sum_insert hst, hm_add]
      obtain ⟨w, hw⟩ := hm_mono s (p.coeff s)
      exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem w hw) ih
  have h1 := hpoly p₁ (fun q ↦ (q, 0)) (fun _ _ ↦ Prod.ext rfl (add_zero 0).symm) fun s c ↦
    ⟨(2 * monoDeg₁ s - 1, 2 * monoDeg₂ s + 1), fun u v ↦ by
      have hu := Circle.coe_ne_zero u; have hv := Circle.coe_ne_zero v
      have hcoeff : ∀ t, (torusScalarPolyAct u v (monomial s c)).coeff t =
          (((u : ℂ) ^ (2 * monoDeg₁ s) * (v : ℂ) ^ (2 * monoDeg₂ s)) •
            monomial s c).coeff t := fun t ↦ by
        rw [torusScalarPolyAct_coeff_weight]
        simp only [AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hts : t = s
        · subst hts; rfl
        · simp [coeff_monomial, hts]
      have hm := MvPolynomial.ext_iff.mpr hcoeff
      refine Prod.ext ?_ (by simp)
      simp only [spinTorusPolyAct_apply, hm, smul_smul, Prod.smul_fst]
      congr 1; rw [zpow_sub₀ hu, zpow_add₀ hv, zpow_one]; field_simp⟩
  have h2 := hpoly p₂ (fun q ↦ (0, q)) (fun _ _ ↦ Prod.ext (add_zero 0).symm rfl) fun s c ↦
    ⟨(2 * monoDeg₁ s + 1, 2 * monoDeg₂ s - 1), fun u v ↦ by
      have hu := Circle.coe_ne_zero u; have hv := Circle.coe_ne_zero v
      have hcoeff : ∀ t, (torusScalarPolyAct u v (monomial s c)).coeff t =
          (((u : ℂ) ^ (2 * monoDeg₁ s) * (v : ℂ) ^ (2 * monoDeg₂ s)) •
            monomial s c).coeff t := fun t ↦ by
        rw [torusScalarPolyAct_coeff_weight]
        simp only [AddMonoidAlgebra.coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hts : t = s
        · subst hts; rfl
        · simp [coeff_monomial, hts]
      have hm := MvPolynomial.ext_iff.mpr hcoeff
      refine Prod.ext (by simp) ?_
      simp only [spinTorusPolyAct_apply, hm, smul_smul, Prod.smul_snd]
      congr 1; rw [zpow_add₀ hu, zpow_sub₀ hv, zpow_one]; field_simp⟩
  simpa using Submodule.add_mem _ h1 h2

private lemma isInternal_weightSpace_of_invariant (S : Submodule ℂ PolySpinor)
    (hS : ∀ u v : Circle, ∀ x ∈ S, spinTorusPolyAct u v x ∈ S) :
    DirectSum.IsInternal (fun w : ℤ × ℤ ↦ (spinTorusWeightSpace w.1 w.2).comap S.subtype) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum w hw
    have hmem := weight_sum_mem_invariant ⊥ (fun _ _ x hx ↦ by
      rw [Submodule.mem_bot] at hx; subst hx; simp) s.card s (fun x ↦ (v x : PolySpinor)) rfl
      (fun x hx ↦ hv x hx) (by rw [Submodule.mem_bot]; simpa using congrArg Subtype.val hsum) w hw
    exact Subtype.ext (by simpa using hmem)
  · rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have htop : x ∈ ⨆ w : ℤ × ℤ, spinTorusWeightSpace w.1 w.2 :=
      iSup_spinTorusWeightSpace_eq_top ▸ trivial
    obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp htop
    obtain ⟨g, hsum⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hF
    have hmem : ∀ w ∈ F, (g w : PolySpinor) ∈ S :=
      weight_sum_mem_invariant S hS F.card F (fun w ↦ (g w : PolySpinor)) rfl
        (fun w _ ↦ (g w).property) (hsum ▸ hx)
    have hEq : (⟨x, hx⟩ : S) =
        ∑ w ∈ F.attach, (⟨(g w.val : PolySpinor), hmem w.val w.property⟩ : S) := by
      ext1; simp only [Submodule.coe_sum]
      rw [Finset.sum_attach F (fun w ↦ (g w : PolySpinor)), hsum]
    rw [hEq]
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.mem_iSup_of_mem w.val (g w.val).property

/-- Internal direct sum decomposition of `HarmonicDiracPlus k` into weight spaces. -/
theorem isInternal_harmonicDiracPlus_weightSpace (k : ℕ) :
    DirectSum.IsInternal (fun w : ℤ × ℤ ↦
      (spinTorusWeightSpace w.1 w.2).comap (HarmonicDiracPlus k).subtype) := by
  refine isInternal_weightSpace_of_invariant (HarmonicDiracPlus k) fun u v x hx ↦ ?_
  rw [mem_HarmonicDiracPlus_iff] at hx ⊢
  refine ⟨?_, by rw [diracPolyOp_spinTorusPolyAct, hx.2, map_smul]⟩
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hx.1
  rw [← hy, map_sum]
  exact Submodule.sum_mem _ fun p hp ↦ Submodule.mem_iSup_of_mem p
    (Submodule.mem_iSup_of_mem hp (spinTorusPolyAct_mem_biharmonicSpinor u v (y p).property))

/-- Internal direct sum decomposition of `HarmonicDiracMinus k` into weight spaces. -/
theorem isInternal_harmonicDiracMinus_weightSpace (k : ℕ) :
    DirectSum.IsInternal (fun w : ℤ × ℤ ↦
      (spinTorusWeightSpace w.1 w.2).comap (HarmonicDiracMinus k).subtype) := by
  refine isInternal_weightSpace_of_invariant (HarmonicDiracMinus k) fun u v x hx ↦ ?_
  rw [mem_HarmonicDiracMinus_iff] at hx ⊢
  refine ⟨?_, by rw [diracPolyOp_spinTorusPolyAct, hx.2, map_smul]⟩
  obtain ⟨y, hy⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hx.1
  rw [← hy, map_sum]
  exact Submodule.sum_mem _ fun p hp ↦ Submodule.mem_iSup_of_mem p
    (Submodule.mem_iSup_of_mem hp (spinTorusPolyAct_mem_biharmonicSpinor u v (y p).property))

end WeightMultiplicitiesAndSplitting

end SphereThreeDirac


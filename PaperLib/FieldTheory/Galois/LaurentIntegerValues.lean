module

public import PaperLib.FieldTheory.Galois.SmoothBranchConvergence

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Lagrange

/-!
# Integer-Value Bounds for Convergent Laurent Tails via Divided Differences

This module proves the analytic divided-difference bound underlying Hilbert's irreducibility
theorem over `ℚ`: if `ψ ∈ ℂ[[X]]` satisfies a geometric coefficient bound
`HasGeomBound ψ R` and is not a polynomial in `ℚ[X]`, then for every degree `M : ℕ`
and block width `H : ℕ`, for all sufficiently large `A : ℕ` at most `M + 1` integers
`n ∈ [A, A + H]` satisfy `(n : ℂ) ^ M * evalPS ψ (n⁻¹) ∈ ℤ`.

The proof splits into two cases:
- **Nonzero Laurent tail** (`∃ r, coeff (M + 1 + r) ψ ≠ 0`): combining `m`-fold Rolle's theorem
  with Lagrange divided differences and term-by-term differentiation of the Laurent tail.
- **Polynomial with an irrational coefficient** (`∀ j > M, coeff j ψ = 0`): Lagrange interpolation
  over `ℚ` forces at most `M` integer values.

## Main declarations

- `PaperLib.FieldTheory.Galois.exists_bound_card_int_values_of_not_rat_poly`: uniform bound
  `≤ M + 1` on the number of integers `n ∈ [A, A + H]` with `(n : ℂ) ^ M * evalPS ψ (n⁻¹) ∈ ℤ`
  for sufficiently large `A`.
-/

public section

open Polynomial

namespace PaperLib.FieldTheory.Galois

/-! ### 1. `m`-fold Rolle's theorem and Lagrange divided-difference integer-value bound -/

section RolleLagrange

private lemma iteratedDeriv_polynomial_eval (P : Polynomial ℝ) :
    ∀ (m : ℕ) (x : ℝ), iteratedDeriv m (fun t ↦ P.eval t) x = (derivative^[m] P).eval x := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hfun : iteratedDeriv m (fun t ↦ P.eval t) = fun t ↦ (derivative^[m] P).eval t :=
      _root_.funext fun t ↦ ih t
    rw [hfun]
    exact (Polynomial.hasDerivAt _ x).deriv

private lemma differentiable_iteratedDeriv_polynomial_eval (P : Polynomial ℝ) (k : ℕ) :
    Differentiable ℝ (iteratedDeriv k (fun t ↦ P.eval t)) := by
  have hfun : iteratedDeriv k (fun t ↦ P.eval t) = fun t ↦ (derivative^[k] P).eval t :=
    _root_.funext fun t ↦ iteratedDeriv_polynomial_eval P k t
  rw [hfun]
  exact fun x ↦ (Polynomial.hasDerivAt _ x).differentiableAt

private lemma iteratedDeriv_polynomial_eval_of_natDegree_le {P : Polynomial ℝ} {m : ℕ}
    (hdeg : P.natDegree ≤ m) (x : ℝ) :
    iteratedDeriv m (fun t ↦ P.eval t) x = (m.factorial : ℝ) * P.coeff m := by
  rw [iteratedDeriv_polynomial_eval]
  have hdeg0 : (derivative^[m] P).natDegree = 0 := by
    have hle : (derivative^[m] P).natDegree ≤ P.natDegree - m := by
      clear hdeg
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (natDegree_derivative_le _).trans (by omega)
    omega
  rw [eq_C_of_natDegree_eq_zero hdeg0, eval_C, coeff_iterate_derivative, zero_add]
  simp [Nat.descFactorial_self]

private lemma iteratedDeriv_polynomial_eval_of_natDegree_lt {P : Polynomial ℝ} {m : ℕ}
    (hdeg : P.natDegree < m) (x : ℝ) :
    iteratedDeriv m (fun t ↦ P.eval t) x = 0 := by
  rw [iteratedDeriv_polynomial_eval_of_natDegree_le hdeg.le,
    coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

private lemma iteratedDeriv_sub_on_open {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) :
    ∀ (k : ℕ),
    (∀ j < k, ∀ x ∈ U, DifferentiableAt ℝ (iteratedDeriv j f) x) →
    (∀ j < k, ∀ x ∈ U, DifferentiableAt ℝ (iteratedDeriv j g) x) →
    ∀ x ∈ U, iteratedDeriv k (fun t ↦ f t - g t) x = iteratedDeriv k f x - iteratedDeriv k g x := by
  intro k
  induction k with
  | zero => intro _ _ x _; simp
  | succ k ih =>
    intro hf hg x hx
    have hev : iteratedDeriv k (fun t ↦ f t - g t) =ᶠ[nhds x]
        fun t ↦ iteratedDeriv k f t - iteratedDeriv k g t := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy ↦ ?_⟩
      exact ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)) y hy
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_succ]
    exact deriv_sub (hf k (Nat.lt_succ_self k) x hx) (hg k (Nat.lt_succ_self k) x hx)

private lemma exists_iteratedDeriv_eq_zero_of_zeros {g : ℝ → ℝ} {a b : ℝ} :
    ∀ (k : ℕ),
    (∀ j < k, ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (iteratedDeriv j g) x) →
    (∃ z : Fin (k + 1) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Set.Icc a b) ∧ (∀ i, g (z i) = 0)) →
    ∃ ξ ∈ Set.Icc a b, iteratedDeriv k g ξ = 0 := by
  intro k
  induction k generalizing g with
  | zero =>
    rintro _ ⟨z, -, hz_mem, hz0⟩
    exact ⟨z 0, hz_mem 0, by simpa using hz0 0⟩
  | succ k ih =>
    rintro hdiff ⟨z, hz_mono, hz_mem, hz0⟩
    have hstep : ∀ i : Fin (k + 1),
        ∃ w ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv g w = 0 := fun i ↦ by
      have hlt : z i.castSucc < z i.succ := hz_mono Fin.castSucc_lt_succ
      have hcont : ContinuousOn g (Set.Icc (z i.castSucc) (z i.succ)) := fun x hx ↦ by
        have hxab : x ∈ Set.Icc a b :=
          ⟨(hz_mem i.castSucc).1.trans hx.1, hx.2.trans (hz_mem i.succ).2⟩
        have hd := hdiff 0 (Nat.zero_lt_succ k) x hxab
        rw [iteratedDeriv_zero] at hd
        exact hd.continuousAt.continuousWithinAt
      exact exists_deriv_eq_zero hlt hcont ((hz0 i.castSucc).trans (hz0 i.succ).symm)
    choose w hw_mem hw0 using hstep
    have hw_mono : StrictMono w := by
      refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
      exact (hw_mem i.castSucc).2.trans (hw_mem i.succ).1
    have hw_ab : ∀ i : Fin (k + 1), w i ∈ Set.Icc a b := fun i ↦
      ⟨(hz_mem i.castSucc).1.trans (hw_mem i).1.le, (hw_mem i).2.le.trans (hz_mem i.succ).2⟩
    have hdiff' : ∀ j < k, ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (iteratedDeriv j (deriv g)) x := by
      intro j hj x hx
      have heq : iteratedDeriv j (deriv g) = iteratedDeriv (j + 1) g :=
        (iteratedDeriv_succ' (n := j) (f := g)).symm
      rw [heq]
      exact hdiff (j + 1) (Nat.succ_lt_succ hj) x hx
    obtain ⟨ξ, hξ_mem, hξ0⟩ := ih hdiff' ⟨w, hw_mono, hw_ab, hw0⟩
    rw [← iteratedDeriv_succ'] at hξ0
    exact ⟨ξ, hξ_mem, hξ0⟩

private lemma exists_int_mul_lagrange_coeff {m : ℕ} (x : Fin (m + 1) → ℕ)
    (hx : StrictMono x) (z : Fin (m + 1) → ℤ) :
    let V_set := (Finset.univ.product Finset.univ).filter
      (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2)
    let V : ℤ := ∏ p ∈ V_set, ((x p.2 : ℤ) - (x p.1 : ℤ))
    let P : Polynomial ℝ :=
      Lagrange.interpolate Finset.univ (fun i ↦ (x i : ℝ)) (fun i ↦ (z i : ℝ))
    0 < V ∧ ∃ K : ℤ, (V : ℝ) * P.coeff m = (K : ℝ) := by
  intro V_set V P
  have hV_pos : 0 < V := by
    refine Finset.prod_pos fun p hp ↦ ?_
    simp only [V_set, Finset.mem_filter] at hp
    have hlt : x p.1 < x p.2 := hx hp.2
    omega
  have hvinj : Set.InjOn (fun i : Fin (m + 1) ↦ (x i : ℝ))
      (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
    intro i _ j _ hij
    exact hx.injective (Nat.cast_injective hij)
  have hPcoeff : P.coeff m = ∑ i : Fin (m + 1),
      (z i : ℝ) * (∏ j ∈ Finset.univ.erase i, ((x i : ℝ) - (x j : ℝ)))⁻¹ := by
    dsimp only [P]
    rw [Lagrange.interpolate_apply, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_C_mul]
    have hdeg : (Lagrange.basis Finset.univ (fun k : Fin (m + 1) ↦ (x k : ℝ)) i).natDegree = m := by
      rw [Lagrange.natDegree_basis hvinj (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hlc := Lagrange.leadingCoeff_basis hvinj (Finset.mem_univ i)
    rw [leadingCoeff, hdeg] at hlc
    rw [hlc]
  have hdvd : ∀ i : Fin (m + 1),
      (∏ j ∈ Finset.univ.erase i, ((x i : ℤ) - (x j : ℤ))) ∣ V := by
    intro i
    let e : Fin (m + 1) → Fin (m + 1) × Fin (m + 1) := fun j ↦ if j < i then (j, i) else (i, j)
    have he_mem : ∀ j ∈ Finset.univ.erase i, e j ∈ V_set := fun j hj ↦ by
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp only [V_set, Finset.mem_filter, e]
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have he_inj : Set.InjOn e (Finset.univ.erase i : Set (Fin (m + 1))) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hne₁ : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
      have hne₂ : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
      dsimp only [e] at heq
      split_ifs at heq with h1 h2 h2
      · exact congrArg Prod.fst heq
      · exact absurd (congrArg Prod.fst heq) hne₁
      · exact absurd (congrArg Prod.fst heq).symm hne₂
      · exact congrArg Prod.snd heq
    have hsub : (Finset.univ.erase i).image e ⊆ V_set := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      exact he_mem j hj
    have hprod_split : (∏ p ∈ (Finset.univ.erase i).image e, ((x p.2 : ℤ) - (x p.1 : ℤ))) ∣ V :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [Finset.prod_image he_inj] at hprod_split
    have hsign : (∏ j ∈ Finset.univ.erase i, ((x (e j).2 : ℤ) - (x (e j).1 : ℤ))) =
        (∏ j ∈ Finset.univ.erase i, (if j < i then (1 : ℤ) else -1)) *
          (∏ j ∈ Finset.univ.erase i, ((x i : ℤ) - (x j : ℤ))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [e]
      split_ifs <;> ring
    rw [hsign] at hprod_split
    exact dvd_trans (dvd_mul_left _ _) hprod_split
  choose q hq using hdvd
  refine ⟨hV_pos, ∑ i : Fin (m + 1), (z i) * (q i), ?_⟩
  rw [hPcoeff, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden_ne : (∏ j ∈ Finset.univ.erase i, ((x i : ℝ) - (x j : ℝ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (fun h ↦ hne (hx.injective (Nat.cast_injective h)).symm)
  have hqR : (V : ℝ) = (∏ j ∈ Finset.univ.erase i, ((x i : ℝ) - (x j : ℝ))) * (q i : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) (hq i)
    push_cast at this
    exact this
  rw [hqR]
  push_cast
  field_simp [hden_ne]

/-- **Divided-difference integer-value bound**: if `f : ℝ → ℝ` is `m`-times differentiable on an
open neighborhood `U` of `[A, A + H]` (`H ≥ 1`) with `iteratedDeriv m f x ≠ 0` and
`|iteratedDeriv m f x| * H ^ ((m + 1) ^ 2) < 1` on `[A, A + H]`, then at most `m` integers in
`[A, A + H]` satisfy `f n ∈ ℤ`. -/
private lemma card_int_values_le_of_iteratedDeriv_bound
    {f : ℝ → ℝ} {m A H : ℕ} {U : Set ℝ} (hH : 1 ≤ H) (hU : IsOpen U)
    (hIccU : Set.Icc (A : ℝ) ((A + H : ℕ) : ℝ) ⊆ U)
    (hdiff : ∀ j < m, ∀ x ∈ U, DifferentiableAt ℝ (iteratedDeriv j f) x)
    (hnonzero : ∀ x ∈ Set.Icc (A : ℝ) ((A + H : ℕ) : ℝ), iteratedDeriv m f x ≠ 0)
    (hbound : ∀ x ∈ Set.Icc (A : ℝ) ((A + H : ℕ) : ℝ),
      |iteratedDeriv m f x| * ((H : ℝ) ^ ((m + 1) ^ 2)) < 1)
    (S : Finset ℕ) (hS_sub : ∀ n ∈ S, A ≤ n ∧ n ≤ A + H)
    (hS_int : ∀ n ∈ S, ∃ z : ℤ, f (n : ℝ) = (z : ℝ)) :
    S.card ≤ m := by
  by_contra hcard
  push Not at hcard
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  let emb : Fin (m + 1) ↪o ℕ := T.orderEmbOfFin hTcard
  let x : Fin (m + 1) → ℕ := fun i ↦ emb i
  have hx_mono : StrictMono x := emb.strictMono
  have hx_mem : ∀ i, x i ∈ S := fun i ↦ hTS (Finset.orderEmbOfFin_mem T hTcard i)
  choose z hz using fun i : Fin (m + 1) ↦ hS_int (x i) (hx_mem i)
  let P : Polynomial ℝ :=
    Lagrange.interpolate Finset.univ (fun i ↦ (x i : ℝ)) (fun i ↦ (z i : ℝ))
  have hvinj : Set.InjOn (fun i : Fin (m + 1) ↦ (x i : ℝ))
      (↑(Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
    intro i _ j _ hij
    exact hx_mono.injective (Nat.cast_injective hij)
  have hPdeg : P.natDegree ≤ m := by
    have hlt := Lagrange.degree_interpolate_lt (fun i ↦ (z i : ℝ)) hvinj
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    by_cases hP0 : P = 0
    · rw [hP0, natDegree_zero]; omega
    · exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hlt)
  let g : ℝ → ℝ := fun t ↦ f t - P.eval t
  have hPdiff : ∀ j < m, ∀ t ∈ U, DifferentiableAt ℝ (iteratedDeriv j (fun s ↦ P.eval s)) t :=
    fun j _ t _ ↦ differentiable_iteratedDeriv_polynomial_eval P j t
  have hg_sub : ∀ j ≤ m, ∀ t ∈ U,
      iteratedDeriv j g t = iteratedDeriv j f t - iteratedDeriv j (fun s ↦ P.eval s) t :=
    fun j hj ↦ iteratedDeriv_sub_on_open hU j
      (fun l hl ↦ hdiff l (lt_of_lt_of_le hl hj))
      (fun l hl ↦ hPdiff l (lt_of_lt_of_le hl hj))
  have hg_diff : ∀ j < m, ∀ t ∈ Set.Icc (A : ℝ) ((A + H : ℕ) : ℝ),
      DifferentiableAt ℝ (iteratedDeriv j g) t := by
    intro j hj t ht
    have htU : t ∈ U := hIccU ht
    have hev : iteratedDeriv j g =ᶠ[nhds t]
        fun s ↦ iteratedDeriv j f s - iteratedDeriv j (fun u ↦ P.eval u) s :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds htU, fun s hs ↦ hg_sub j hj.le s hs⟩
    exact ((hdiff j hj t htU).sub (hPdiff j hj t htU)).congr_of_eventuallyEq hev
  have hg_zeros : ∃ w : Fin (m + 1) → ℝ, StrictMono w ∧
      (∀ i, w i ∈ Set.Icc (A : ℝ) ((A + H : ℕ) : ℝ)) ∧ (∀ i, g (w i) = 0) := by
    refine ⟨fun i ↦ (x i : ℝ), fun i j hij ↦ Nat.cast_lt.mpr (hx_mono hij), fun i ↦ ?_, fun i ↦ ?_⟩
    · have hb := hS_sub (x i) (hx_mem i)
      dsimp only
      exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
    · dsimp only [g, P]
      rw [Lagrange.eval_interpolate_at_node (fun j ↦ (z j : ℝ)) hvinj (Finset.mem_univ i),
        hz i, sub_self]
  obtain ⟨ξ, hξ_mem, hξ0⟩ := exists_iteratedDeriv_eq_zero_of_zeros m hg_diff hg_zeros
  rw [hg_sub m le_rfl ξ (hIccU hξ_mem),
    iteratedDeriv_polynomial_eval_of_natDegree_le hPdeg ξ, sub_eq_zero] at hξ0
  set V_set := (Finset.univ.product Finset.univ).filter
    (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2)
  set V : ℤ := ∏ p ∈ V_set, ((x p.2 : ℤ) - (x p.1 : ℤ))
  obtain ⟨hV_pos, K, hK⟩ := exists_int_mul_lagrange_coeff x hx_mono z
  have hVK : (V : ℝ) * iteratedDeriv m f ξ = (m.factorial : ℝ) * (K : ℝ) := by
    rw [hξ0, ← mul_assoc, mul_comm (V : ℝ) (m.factorial : ℝ), mul_assoc, hK]
  have hK_ne : K ≠ 0 := by
    intro hK0
    rw [hK0, Int.cast_zero, mul_zero] at hVK
    rcases mul_eq_zero.mp hVK with hV0 | hf0
    · exact (Int.cast_pos (R := ℝ)).mpr hV_pos |>.ne' hV0
    · exact hnonzero ξ hξ_mem hf0
  have hK_abs : (1 : ℝ) ≤ |(K : ℝ)| := by
    have : (1 : ℤ) ≤ |K| := Int.one_le_abs hK_ne
    exact_mod_cast this
  have hfac_ge : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hV_le : (V : ℝ) ≤ (H : ℝ) ^ ((m + 1) ^ 2) := by
    have hV_prod : (V : ℝ) = ∏ p ∈ V_set, ((x p.2 : ℝ) - (x p.1 : ℝ)) := by
      dsimp only [V]; push_cast; rfl
    rw [hV_prod]
    have hcard_le : V_set.card ≤ (m + 1) ^ 2 := by
      calc V_set.card ≤ (Finset.univ.product Finset.univ :
            Finset (Fin (m + 1) × Fin (m + 1))).card := Finset.card_filter_le _ _
        _ = (m + 1) ^ 2 := by simp [sq]
    calc ∏ p ∈ V_set, ((x p.2 : ℝ) - (x p.1 : ℝ))
        ≤ ∏ _p ∈ V_set, (H : ℝ) := by
          gcongr with p hp
          · intro p hp
            simp only [V_set, Finset.mem_filter] at hp
            have hlt : x p.1 < x p.2 := hx_mono hp.2
            have : (x p.1 : ℝ) < (x p.2 : ℝ) := by exact_mod_cast hlt
            linarith
          · have h1 := hS_sub (x p.1) (hx_mem p.1)
            have h2 := hS_sub (x p.2) (hx_mem p.2)
            have hle : x p.2 ≤ x p.1 + H := by omega
            have hler : (x p.2 : ℝ) ≤ (x p.1 : ℝ) + (H : ℝ) := by exact_mod_cast hle
            linarith
      _ = (H : ℝ) ^ V_set.card := Finset.prod_const _
      _ ≤ (H : ℝ) ^ ((m + 1) ^ 2) :=
          pow_le_pow_right₀ (by exact_mod_cast hH : (1 : ℝ) ≤ H) hcard_le
  have h1le : (1 : ℝ) ≤ |iteratedDeriv m f ξ| * (H : ℝ) ^ ((m + 1) ^ 2) := by
    have hVposR : (0 : ℝ) < (V : ℝ) := Int.cast_pos.mpr hV_pos
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (m.factorial : ℝ) * |(K : ℝ)| := mul_le_mul hfac_ge hK_abs (by positivity) (by positivity)
      _ = |(m.factorial : ℝ) * (K : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m.factorial)]
      _ = |(V : ℝ) * iteratedDeriv m f ξ| := by rw [hVK]
      _ = |iteratedDeriv m f ξ| * (V : ℝ) := by
          rw [abs_mul, abs_of_pos hVposR, mul_comm]
      _ ≤ |iteratedDeriv m f ξ| * (H : ℝ) ^ ((m + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hV_le (abs_nonneg _)
  exact absurd (h1le.trans_lt (hbound ξ hξ_mem)) (lt_irrefl 1)

end RolleLagrange

/-! ### 2. Laurent tail derivatives and integer-value sparsity for non-rational series -/

section LaurentTailBound

private noncomputable def laurentTerm (b : ℕ → ℝ) (k r : ℕ) (x : ℝ) : ℝ :=
  b r * ((-1 : ℝ) ^ k * (∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ)) *
    x ^ (-(r + 1 + k : ℤ)))

private lemma hasDerivAt_laurentTerm (b : ℕ → ℝ) (k r : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (laurentTerm b k r) (laurentTerm b (k + 1) r x) x := by
  unfold laurentTerm
  have hz := hasDerivAt_zpow (-(r + 1 + k : ℤ)) x (Or.inl hx)
  have hc := (hz.const_mul ((-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ))).const_mul
    (b r)
  convert hc using 1
  rw [Finset.prod_range_succ, pow_succ]
  have hexp : (-(r + 1 + ((k + 1 : ℕ) : ℤ))) = -(r + 1 + (k : ℤ)) - 1 := by push_cast; omega
  rw [hexp]
  push_cast
  ring

private lemma prod_range_add_le_pow (r k : ℕ) :
    ∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ) ≤ ((r + 1 + k : ℕ) : ℝ) ^ k := by
  calc ∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ)
      ≤ ∏ _j ∈ Finset.range k, ((r + 1 + k : ℕ) : ℝ) := by
        gcongr with j hj
        rw [Finset.mem_range] at hj
        omega
    _ = ((r + 1 + k : ℕ) : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_range]

private lemma norm_laurentTerm_le {b : ℕ → ℝ} {C R : ℝ} {M : ℕ}
    (hC : 0 ≤ C) (hR : 0 < R) (hb : ∀ r, |b r| ≤ C * R ^ (M + 1 + r))
    (k r : ℕ) {x : ℝ} (hx : 2 * R < x) :
    ‖laurentTerm b k r x‖ ≤
      (C * R ^ (M + 1) / (2 * R) ^ (1 + k)) * (((r + 1 + k : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ r) := by
  have hx_pos : 0 < x := lt_trans (by positivity) hx
  rw [Real.norm_eq_abs, laurentTerm, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (a := ∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ))
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
    abs_of_pos (zpow_pos hx_pos _)]
  have hzpow : x ^ (-(r + 1 + k : ℤ)) ≤ (2 * R) ^ (-(r + 1 + k : ℤ)) := by
    rw [zpow_neg, zpow_neg]
    have hpow : (2 * R) ^ (r + 1 + k : ℤ) ≤ x ^ (r + 1 + k : ℤ) := by
      have hcast : (r + 1 + k : ℤ) = ((r + 1 + k : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, zpow_natCast, zpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hx.le _
    exact inv_anti₀ (zpow_pos (by positivity) _) hpow
  have h2R : (2 * R) ^ (-(r + 1 + k : ℤ)) = (1 / (2 * R) ^ (1 + k)) * (1 / (2 * R)) ^ r := by
    have hcast : (r + 1 + k : ℤ) = ((r + (1 + k) : ℕ) : ℤ) := by push_cast; omega
    rw [zpow_neg, hcast, zpow_natCast, pow_add, one_div, one_div, inv_pow, mul_inv, mul_comm]
  calc |b r| * ((∏ j ∈ Finset.range k, ((r + 1 + j : ℕ) : ℝ)) * x ^ (-(r + 1 + k : ℤ)))
      ≤ (C * R ^ (M + 1 + r)) *
          (((r + 1 + k : ℕ) : ℝ) ^ k * (2 * R) ^ (-(r + 1 + k : ℤ))) := by
        refine mul_le_mul (hb r) ?_ (by positivity) (by positivity)
        exact mul_le_mul (prod_range_add_le_pow r k) hzpow (by positivity) (by positivity)
    _ = (C * R ^ (M + 1) * R ^ r) *
          (((r + 1 + k : ℕ) : ℝ) ^ k * ((1 / (2 * R) ^ (1 + k)) * (1 / (2 * R)) ^ r)) := by
        rw [pow_add, h2R]; ring
    _ = (C * R ^ (M + 1) / (2 * R) ^ (1 + k)) *
          (((r + 1 + k : ℕ) : ℝ) ^ k * (R * (1 / (2 * R))) ^ r) := by
        rw [mul_pow]; ring
    _ = (C * R ^ (M + 1) / (2 * R) ^ (1 + k)) *
          (((r + 1 + k : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ r) := by
        have hhalf : R * (1 / (2 * R)) = 1 / 2 := by field_simp [hR.ne']
        rw [hhalf]

private lemma summable_shift_pow_mul_half (k : ℕ) :
    Summable fun r : ℕ ↦ ((r + 1 + k : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ r := by
  have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  have hshift : Summable fun r : ℕ ↦ ((r + (1 + k) : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ (r + (1 + k)) :=
    (summable_nat_add_iff (1 + k)).mpr h0
  have hmul : Summable fun r : ℕ ↦
      (2 : ℝ) ^ (1 + k) * (((r + (1 + k) : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ (r + (1 + k))) :=
    hshift.mul_left ((2 : ℝ) ^ (1 + k))
  refine hmul.congr fun r ↦ ?_
  rw [pow_add (1 / 2 : ℝ), show r + (1 + k) = r + 1 + k by omega]
  have h1 : (2 : ℝ) ^ (1 + k) * (1 / 2 : ℝ) ^ (1 + k) = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ (1 + k) * (((r + 1 + k : ℕ) : ℝ) ^ k * ((1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (1 + k)))
      = ((2 : ℝ) ^ (1 + k) * (1 / 2 : ℝ) ^ (1 + k)) *
          (((r + 1 + k : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ r) := by ring
    _ = ((r + 1 + k : ℕ) : ℝ) ^ k * (1 / 2 : ℝ) ^ r := by rw [h1, one_mul]

private lemma iteratedDeriv_tsum_laurent {b : ℕ → ℝ} {C R : ℝ} {M : ℕ}
    (hC : 0 ≤ C) (hR : 0 < R) (hb : ∀ r, |b r| ≤ C * R ^ (M + 1 + r)) :
    ∀ (k : ℕ),
      (∀ x ∈ Set.Ioi (2 * R),
        iteratedDeriv k (fun y ↦ ∑' r : ℕ, laurentTerm b 0 r y) x =
          ∑' r : ℕ, laurentTerm b k r x) ∧
      (∀ x ∈ Set.Ioi (2 * R),
        DifferentiableAt ℝ (iteratedDeriv k (fun y ↦ ∑' r : ℕ, laurentTerm b 0 r y)) x) := by
  have hsum_k : ∀ k, ∀ x ∈ Set.Ioi (2 * R), Summable fun r : ℕ ↦ laurentTerm b k r x := by
    intro k x hx
    refine Summable.of_norm_bounded
      ((summable_shift_pow_mul_half k).mul_left (C * R ^ (M + 1) / (2 * R) ^ (1 + k))) fun r ↦ ?_
    exact norm_laurentTerm_le hC hR hb k r hx
  have hderiv_k : ∀ k, ∀ x ∈ Set.Ioi (2 * R),
      HasDerivAt (fun y ↦ ∑' r : ℕ, laurentTerm b k r y)
        (∑' r : ℕ, laurentTerm b (k + 1) r x) x := by
    intro k x hx
    refine hasDerivAt_tsum_of_isPreconnected
      (u := fun r ↦ (C * R ^ (M + 1) / (2 * R) ^ (1 + (k + 1))) *
        (((r + 1 + (k + 1) : ℕ) : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ r))
      ((summable_shift_pow_mul_half (k + 1)).mul_left _)
      isOpen_Ioi isPreconnected_Ioi
      (fun r y hy ↦ hasDerivAt_laurentTerm b k r (ne_of_gt (lt_trans (by positivity) hy)))
      (fun r y hy ↦ norm_laurentTerm_le hC hR hb (k + 1) r hy)
      (y₀ := 2 * R + 1) (by simp) (hsum_k k (2 * R + 1) (by simp)) hx
  intro k
  induction k with
  | zero =>
    refine ⟨fun x _ ↦ by simp, fun x hx ↦ ?_⟩
    rw [iteratedDeriv_zero]
    exact (hderiv_k 0 x hx).differentiableAt
  | succ k ih =>
    have heq : ∀ x ∈ Set.Ioi (2 * R),
        iteratedDeriv (k + 1) (fun y ↦ ∑' r : ℕ, laurentTerm b 0 r y) x =
          ∑' r : ℕ, laurentTerm b (k + 1) r x := by
      intro x hx
      have hev : iteratedDeriv k (fun y ↦ ∑' r : ℕ, laurentTerm b 0 r y) =ᶠ[nhds x]
          fun y ↦ ∑' r : ℕ, laurentTerm b k r y :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi (2 * R), isOpen_Ioi.mem_nhds hx, ih.1⟩
      rw [iteratedDeriv_succ, hev.deriv_eq, (hderiv_k k x hx).deriv]
    refine ⟨heq, fun x hx ↦ ?_⟩
    have hev : iteratedDeriv (k + 1) (fun y ↦ ∑' r : ℕ, laurentTerm b 0 r y) =ᶠ[nhds x]
        fun y ↦ ∑' r : ℕ, laurentTerm b (k + 1) r y :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi (2 * R), isOpen_Ioi.mem_nhds hx, heq⟩
    exact (hderiv_k (k + 1) x hx).differentiableAt.congr_of_eventuallyEq hev

/-- Case 2A: if `ψ ∈ ℂ[[X]]` has `HasGeomBound ψ R` and `∃ r, coeff (M + 1 + r) ψ ≠ 0`, then for
every fixed block width `H` and all sufficiently large `A`, at most `M + 1` integers
`n ∈ [A, A + H]` satisfy `(n : ℂ) ^ M * evalPS ψ (n⁻¹) ∈ ℤ`. -/
private lemma exists_bound_card_int_values_of_tail_nonzero {ψ : PowerSeries ℂ} {R : ℝ}
    (hψ : HasGeomBound ψ R) (M : ℕ) (htail : ∃ r : ℕ, PowerSeries.coeff (M + 1 + r) ψ ≠ 0)
    (H : ℕ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ S : Finset ℕ,
      (∀ n ∈ S, A ≤ n ∧ n ≤ A + H) →
      (∀ n ∈ S, ∃ z : ℤ, (n : ℂ) ^ M * evalPS ψ ((n : ℂ)⁻¹) = (z : ℂ)) →
      S.card ≤ M + 1 := by
  classical
  rcases hψ with ⟨hR, C, hC, hbound⟩
  obtain ⟨r₁, hr₁⟩ := htail
  have hproj_ex : ∃ (proj : ℂ →ₗ[ℝ] ℝ),
      (∀ z : ℂ, |proj z| ≤ ‖z‖) ∧
      (∀ z : ℤ, ∃ w : ℤ, proj (z : ℂ) = (w : ℝ)) ∧
      (∃ r : ℕ, proj (PowerSeries.coeff (M + 1 + r) ψ) ≠ 0) := by
    by_cases hre : (PowerSeries.coeff (M + 1 + r₁) ψ).re ≠ 0
    · exact ⟨Complex.reLm, fun z ↦ Complex.abs_re_le_norm z, fun z ↦ ⟨z, by simp⟩, ⟨r₁, hre⟩⟩
    · have him : (PowerSeries.coeff (M + 1 + r₁) ψ).im ≠ 0 := fun him ↦ hr₁ (by
        apply Complex.ext
        · simpa using hre
        · simpa using him)
      exact ⟨Complex.imLm, fun z ↦ Complex.abs_im_le_norm z, fun z ↦ ⟨0, by simp⟩, ⟨r₁, him⟩⟩
  obtain ⟨proj, hproj_le, hproj_int, hproj_ne⟩ := hproj_ex
  let b : ℕ → ℝ := fun r ↦ proj (PowerSeries.coeff (M + 1 + r) ψ)
  have hb_bd : ∀ r, |b r| ≤ C * R ^ (M + 1 + r) := fun r ↦
    (hproj_le _).trans (hbound (M + 1 + r))
  let r₀ : ℕ := Nat.find hproj_ne
  have hr₀_ne : b r₀ ≠ 0 := Nat.find_spec hproj_ne
  have hr₀_lt : ∀ r < r₀, b r = 0 := fun r hr ↦ by
    by_contra h
    exact Nat.find_min hproj_ne hr h
  let m : ℕ := M + 1
  let P_poly : Polynomial ℝ :=
    ∑ j ∈ Finset.range (M + 1), Polynomial.C (proj (PowerSeries.coeff j ψ)) * X ^ (M - j)
  have hP_deg : P_poly.natDegree < m := by
    by_cases hM : P_poly = 0
    · rw [hM, natDegree_zero]; omega
    · refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j hj ↦ ?_⟩
      dsimp only [Function.comp_apply]
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)
  let T : ℝ → ℝ := fun x ↦ ∑' r : ℕ, laurentTerm b 0 r x
  let f : ℝ → ℝ := fun x ↦ P_poly.eval x + T x
  have hf_eq_evalPS : ∀ n : ℕ, 2 * R < (n : ℝ) →
      f (n : ℝ) = proj ((n : ℂ) ^ M * evalPS ψ ((n : ℂ)⁻¹)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := lt_trans (by positivity) hn
    have hu : ‖((n : ℂ)⁻¹)‖ * R < 1 := by
      rw [norm_inv, Complex.norm_natCast]
      rw [inv_mul_lt_iff₀ hn_pos, mul_one]
      linarith
    have hsum : Summable fun k : ℕ ↦ PowerSeries.coeff k ψ * ((n : ℂ)⁻¹) ^ k :=
      HasGeomBound.summable ⟨hR, C, hC, hbound⟩ hu
    have hsum_mul : Summable fun k : ℕ ↦ (n : ℂ) ^ M * (PowerSeries.coeff k ψ * ((n : ℂ)⁻¹) ^ k) :=
      hsum.mul_left ((n : ℂ) ^ M)
    rw [evalPS_eq_tsum, ← tsum_mul_left]
    rw [← hsum_mul.sum_add_tsum_nat_add (M + 1)]
    have hcont_proj : Continuous proj := by
      have hlip : ∀ z, ‖proj z‖ ≤ 1 * ‖z‖ := fun z ↦ by
        rw [Real.norm_eq_abs, one_mul]; exact hproj_le z
      exact (LinearMap.mkContinuous proj 1 hlip).continuous
    have htsum_proj : proj (∑' k : ℕ, (n : ℂ) ^ M *
        (PowerSeries.coeff (k + (M + 1)) ψ * ((n : ℂ)⁻¹) ^ (k + (M + 1)))) =
        ∑' k : ℕ, proj ((n : ℂ) ^ M *
          (PowerSeries.coeff (k + (M + 1)) ψ * ((n : ℂ)⁻¹) ^ (k + (M + 1)))) :=
      (((summable_nat_add_iff (M + 1)).mpr hsum_mul).hasSum.map
        proj.toAddMonoidHom hcont_proj).tsum_eq.symm
    rw [map_add, map_sum, htsum_proj]
    dsimp only [f]
    congr 1
    · dsimp only [P_poly]
      rw [← coe_evalRingHom, map_sum]
      simp_rw [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
        intro h0; subst h0; simp at hn_pos)
      have hpow_eq : (n : ℂ) ^ M * (PowerSeries.coeff j ψ * ((n : ℂ)⁻¹) ^ j) =
          (((n : ℝ) ^ (M - j)) : ℝ) • PowerSeries.coeff j ψ := by
        rw [Complex.real_smul, inv_pow, ← mul_assoc, mul_comm ((n : ℂ) ^ M), mul_assoc]
        have hsub : (n : ℂ) ^ M * ((n : ℂ) ^ j)⁻¹ = (n : ℂ) ^ (M - j) := by
          have : M = (M - j) + j := by omega
          conv_lhs => rw [this, pow_add]
          rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hnC), mul_one]
        rw [hsub]
        push_cast
        ring
      rw [hpow_eq, map_smul, smul_eq_mul, mul_comm]
    · dsimp only [T]
      refine tsum_congr fun r ↦ ?_
      dsimp only [laurentTerm, b]
      simp only [pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, one_mul, Nat.cast_zero,
        add_zero]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
        intro h0; subst h0; simp at hn_pos)
      have hpow_eq : (n : ℂ) ^ M * (PowerSeries.coeff (r + (M + 1)) ψ *
          ((n : ℂ)⁻¹) ^ (r + (M + 1))) =
          ((n : ℝ) ^ (-(r + 1 : ℤ))) • PowerSeries.coeff (M + 1 + r) ψ := by
        rw [show r + (M + 1) = M + (r + 1) by omega]
        rw [show M + 1 + r = M + (r + 1) by omega]
        rw [Complex.real_smul, inv_pow, pow_add, mul_inv, ← mul_assoc,
          mul_comm ((n : ℂ) ^ M), mul_assoc, ← mul_assoc ((n : ℂ) ^ M),
          mul_inv_cancel₀ (pow_ne_zero M hnC), one_mul]
        have hz : (((n : ℝ) ^ (-(r + 1 : ℤ)) : ℝ) : ℂ) = ((n : ℂ) ^ (r + 1))⁻¹ := by
          rw [zpow_neg, show (r + 1 : ℤ) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
          push_cast; rfl
        rw [hz, mul_comm]
      rw [hpow_eq, map_smul, smul_eq_mul, mul_comm]
  -- Derivatives of `f` on `Set.Ioi (2 * R)`
  have hT_deriv := iteratedDeriv_tsum_laurent hC hR hb_bd
  have hf_sub : ∀ k, ∀ x ∈ Set.Ioi (2 * R),
      iteratedDeriv k f x =
        iteratedDeriv k (fun y ↦ P_poly.eval y) x + iteratedDeriv k T x := by
    intro k
    induction k with
    | zero => intro x _; simp [f]
    | succ k ihk =>
      intro x hx
      have hev : iteratedDeriv k f =ᶠ[nhds x]
          fun y ↦ iteratedDeriv k (fun s ↦ P_poly.eval s) y + iteratedDeriv k T y :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi (2 * R), isOpen_Ioi.mem_nhds hx, ihk⟩
      rw [iteratedDeriv_succ, hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_succ]
      exact deriv_add (differentiable_iteratedDeriv_polynomial_eval P_poly k x)
        ((hT_deriv k).2 x hx)
  have hf_diff : ∀ j < m, ∀ x ∈ Set.Ioi (2 * R), DifferentiableAt ℝ (iteratedDeriv j f) x := by
    intro j _ x hx
    have hev : iteratedDeriv j f =ᶠ[nhds x]
        fun y ↦ iteratedDeriv j (fun s ↦ P_poly.eval s) y + iteratedDeriv j T y :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi (2 * R), isOpen_Ioi.mem_nhds hx, hf_sub j⟩
    exact ((differentiable_iteratedDeriv_polynomial_eval P_poly j x).add
      ((hT_deriv j).2 x hx)).congr_of_eventuallyEq hev
  -- Exact asymptotic of `iteratedDeriv m f x = ∑' r, laurentTerm b m r x` on `x > 2 * R`
  let L₀ : ℝ := (∏ j ∈ Finset.range m, ((r₀ + 1 + j : ℕ) : ℝ)) * |b r₀|
  have hL₀_pos : 0 < L₀ := by
    refine mul_pos (Finset.prod_pos fun j _ ↦ by positivity) (abs_pos.mpr hr₀_ne)
  -- Bound the tail `r ≥ r₀ + 1` by `C_tail * x ^ (-(r₀ + 2 + m : ℤ))` for `x > 2 * R`
  let C_tail : ℝ := (C * R ^ (M + 1 + r₀ + 1)) *
    ∑' s : ℕ, ((s + 1 + (r₀ + 1 + m) : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ s
  have hsum_tail : Summable fun s : ℕ ↦
      ((s + 1 + (r₀ + 1 + m) : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ s := by
    have h0 := summable_shift_pow_mul_half (r₀ + 1 + m)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_) h0
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ s + 1 + (r₀ + 1 + m))) (by omega)
  have hC_tail_nonneg : 0 ≤ C_tail :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  have hderiv_asymp : ∀ x : ℝ, 2 * R < x →
      |iteratedDeriv m f x - laurentTerm b m r₀ x| ≤
        C_tail * x ^ (-(r₀ + 2 + m : ℤ)) := by
    intro x hx
    have hx_pos : 0 < x := lt_trans (by positivity) hx
    rw [hf_sub m x hx, iteratedDeriv_polynomial_eval_of_natDegree_lt hP_deg x, zero_add,
      (hT_deriv m).1 x hx]
    have hsum_m : Summable fun r : ℕ ↦ laurentTerm b m r x :=
      Summable.of_norm_bounded
        ((summable_shift_pow_mul_half m).mul_left (C * R ^ (M + 1) / (2 * R) ^ (1 + m)))
        (fun r ↦ norm_laurentTerm_le hC hR hb_bd m r hx)
    rw [← hsum_m.sum_add_tsum_nat_add (r₀ + 1)]
    have hhead : ∑ r ∈ Finset.range (r₀ + 1), laurentTerm b m r x = laurentTerm b m r₀ x := by
      rw [Finset.sum_range_succ]
      have hprev : ∑ r ∈ Finset.range r₀, laurentTerm b m r x = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        rw [laurentTerm, hr₀_lt r (Finset.mem_range.mp hr), zero_mul]
      rw [hprev, zero_add]
    rw [hhead, add_sub_cancel_left]
    have htail_sum : Summable fun s : ℕ ↦ laurentTerm b m (s + (r₀ + 1)) x :=
      (summable_nat_add_iff (r₀ + 1)).mpr hsum_m
    have hbd_s : ∀ s : ℕ, ‖laurentTerm b m (s + (r₀ + 1)) x‖ ≤
        (C * R ^ (M + 1 + r₀ + 1) * x ^ (-(r₀ + 2 + m : ℤ))) *
          (((s + 1 + (r₀ + 1 + m) : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ s) := by
      intro s
      rw [Real.norm_eq_abs, laurentTerm, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul,
        abs_of_nonneg (a := ∏ j ∈ Finset.range m, ((s + (r₀ + 1) + 1 + j : ℕ) : ℝ))
          (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
        abs_of_pos (zpow_pos hx_pos _)]
      have hprod : ∏ j ∈ Finset.range m, ((s + (r₀ + 1) + 1 + j : ℕ) : ℝ) ≤
          ((s + 1 + (r₀ + 1 + m) : ℕ) : ℝ) ^ m := by
        refine (prod_range_add_le_pow (s + (r₀ + 1)) m).trans ?_
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega :
          s + (r₀ + 1) + 1 + m ≤ s + 1 + (r₀ + 1 + m))) m
      have hpowx : x ^ (-(s + (r₀ + 1) + 1 + m : ℤ)) =
          x ^ (-(r₀ + 2 + m : ℤ)) * (x⁻¹) ^ s := by
        have h1 : -(s + (r₀ + 1) + 1 + m : ℤ) = -(r₀ + 2 + m : ℤ) + (-(s : ℤ)) := by omega
        rw [h1, zpow_add₀ hx_pos.ne', zpow_neg x (s : ℤ), zpow_natCast, inv_pow]
      have hRx : R ^ s * (x⁻¹) ^ s ≤ (1 / 2 : ℝ) ^ s := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ s
        rw [mul_inv_le_iff₀ hx_pos]
        linarith
      calc |b (s + (r₀ + 1))| *
            ((∏ j ∈ Finset.range m, ((s + (r₀ + 1) + 1 + j : ℕ) : ℝ)) *
              x ^ (-(s + (r₀ + 1) + 1 + m : ℤ)))
          ≤ (C * R ^ (M + 1 + (s + (r₀ + 1)))) *
              (((s + 1 + (r₀ + 1 + m) : ℕ) : ℝ) ^ m * (x ^ (-(r₀ + 2 + m : ℤ)) * (x⁻¹) ^ s)) := by
            rw [← hpowx]
            refine mul_le_mul (hb_bd _) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = (C * R ^ (M + 1 + r₀ + 1) * x ^ (-(r₀ + 2 + m : ℤ))) *
              (((s + 1 + (r₀ + 1 + m) : ℕ) : ℝ) ^ m * (R ^ s * (x⁻¹) ^ s)) := by
            rw [show M + 1 + (s + (r₀ + 1)) = (M + 1 + r₀ + 1) + s by omega, pow_add]; ring
        _ ≤ (C * R ^ (M + 1 + r₀ + 1) * x ^ (-(r₀ + 2 + m : ℤ))) *
              (((s + 1 + (r₀ + 1 + m) : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ s) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hRx (by positivity)
    have htail_norm : Summable fun s : ℕ ↦ ‖laurentTerm b m (s + (r₀ + 1)) x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_s (hsum_tail.mul_left _)
    have hnorm := norm_tsum_le_tsum_norm htail_norm
    rw [Real.norm_eq_abs] at hnorm
    calc |∑' s : ℕ, laurentTerm b m (s + (r₀ + 1)) x|
        ≤ ∑' s : ℕ, ‖laurentTerm b m (s + (r₀ + 1)) x‖ := hnorm
      _ ≤ ∑' s : ℕ, (C * R ^ (M + 1 + r₀ + 1) * x ^ (-(r₀ + 2 + m : ℤ))) *
            (((s + 1 + (r₀ + 1 + m) : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ s) :=
          Summable.tsum_le_tsum hbd_s htail_norm (hsum_tail.mul_left _)
      _ = C_tail * x ^ (-(r₀ + 2 + m : ℤ)) := by
          rw [tsum_mul_left]; dsimp only [C_tail]; ring
  -- Choose threshold `A₀`
  let H' : ℕ := max 1 H
  have hH' : 1 ≤ H' := le_max_left 1 H
  let X₀ : ℝ := max (2 * R + 1) (max (2 * C_tail / L₀ + 1)
    (2 * L₀ * (H' : ℝ) ^ ((m + 1) ^ 2) + 1))
  obtain ⟨A₀, hA₀⟩ := exists_nat_gt X₀
  refine ⟨A₀, fun A hA S hS_Icc hS_intC ↦ ?_⟩
  have hA_gt : X₀ < (A : ℝ) := lt_of_lt_of_le hA₀ (by exact_mod_cast hA)
  have hA_2R : 2 * R < (A : ℝ) := by
    have : 2 * R + 1 ≤ X₀ := le_max_left _ _
    linarith
  have hA_tail : 2 * C_tail / L₀ < (A : ℝ) := by
    have : 2 * C_tail / L₀ + 1 ≤ X₀ := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hA_bd : 2 * L₀ * (H' : ℝ) ^ ((m + 1) ^ 2) < (A : ℝ) := by
    have : 2 * L₀ * (H' : ℝ) ^ ((m + 1) ^ 2) + 1 ≤ X₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by
    have : (1 : ℝ) ≤ 2 * R + 1 := by linarith
    have : 2 * R + 1 ≤ X₀ := le_max_left _ _
    linarith
  have hIccU : Set.Icc (A : ℝ) ((A + H' : ℕ) : ℝ) ⊆ Set.Ioi (2 * R) := fun x hx ↦
    lt_of_lt_of_le hA_2R hx.1
  have hlead_abs : ∀ x : ℝ, 0 < x →
      |laurentTerm b m r₀ x| = L₀ * x ^ (-(r₀ + 1 + m : ℤ)) := fun x hx ↦ by
    dsimp only [laurentTerm, L₀]
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (a := ∏ j ∈ Finset.range m, ((r₀ + 1 + j : ℕ) : ℝ))
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
      abs_of_pos (zpow_pos hx _)]
    ring
  have hnonzero : ∀ x ∈ Set.Icc (A : ℝ) ((A + H' : ℕ) : ℝ), iteratedDeriv m f x ≠ 0 := by
    intro x hx
    have hxU : 2 * R < x := hIccU hx
    have hx_pos : 0 < x := lt_trans (by positivity) hxU
    have hx_tail : 2 * C_tail / L₀ < x := lt_of_lt_of_le hA_tail hx.1
    have hdiff_le := hderiv_asymp x hxU
    have hct : C_tail * x ^ (-(r₀ + 2 + m : ℤ)) < (L₀ / 2) * x ^ (-(r₀ + 1 + m : ℤ)) := by
      have hexp : x ^ (-(r₀ + 2 + m : ℤ)) = x ^ (-(r₀ + 1 + m : ℤ)) * x⁻¹ := by
        rw [show -(r₀ + 2 + m : ℤ) = -(r₀ + 1 + m : ℤ) + (-1 : ℤ) by omega,
          zpow_add₀ hx_pos.ne', zpow_neg_one]
      rw [hexp, show C_tail * (x ^ (-(r₀ + 1 + m : ℤ)) * x⁻¹) =
          (C_tail / x) * x ^ (-(r₀ + 1 + m : ℤ)) by rw [div_eq_mul_inv]; ring]
      refine mul_lt_mul_of_pos_right ?_ (zpow_pos hx_pos _)
      rw [div_lt_iff₀ hx_pos]
      have : 2 * C_tail < L₀ * x := by
        have := (div_lt_iff₀ hL₀_pos).mp hx_tail
        linarith
      linarith
    intro h0
    rw [h0, zero_sub, abs_neg, hlead_abs x hx_pos] at hdiff_le
    have hpos : 0 < L₀ * x ^ (-(r₀ + 1 + m : ℤ)) := mul_pos hL₀_pos (zpow_pos hx_pos _)
    linarith
  have hbound_x : ∀ x ∈ Set.Icc (A : ℝ) ((A + H' : ℕ) : ℝ),
      |iteratedDeriv m f x| * ((H' : ℝ) ^ ((m + 1) ^ 2)) < 1 := by
    intro x hx
    have hxU : 2 * R < x := hIccU hx
    have hx_pos : 0 < x := lt_trans (by positivity) hxU
    have hx_ge1 : 1 ≤ x := hA_ge1.trans hx.1
    have hx_tail : 2 * C_tail / L₀ < x := lt_of_lt_of_le hA_tail hx.1
    have hdiff_le := hderiv_asymp x hxU
    have hct : C_tail * x ^ (-(r₀ + 2 + m : ℤ)) ≤ L₀ * x ^ (-(r₀ + 1 + m : ℤ)) := by
      have hexp : x ^ (-(r₀ + 2 + m : ℤ)) = x ^ (-(r₀ + 1 + m : ℤ)) * x⁻¹ := by
        rw [show -(r₀ + 2 + m : ℤ) = -(r₀ + 1 + m : ℤ) + (-1 : ℤ) by omega,
          zpow_add₀ hx_pos.ne', zpow_neg_one]
      rw [hexp, show C_tail * (x ^ (-(r₀ + 1 + m : ℤ)) * x⁻¹) =
          (C_tail / x) * x ^ (-(r₀ + 1 + m : ℤ)) by rw [div_eq_mul_inv]; ring]
      refine mul_le_mul_of_nonneg_right ?_ (zpow_pos hx_pos _).le
      rw [div_le_iff₀ hx_pos]
      have : 2 * C_tail < L₀ * x := by
        have := (div_lt_iff₀ hL₀_pos).mp hx_tail
        linarith
      linarith
    have habs_le : |iteratedDeriv m f x| ≤ 2 * L₀ * x⁻¹ := by
      have htri : |iteratedDeriv m f x| ≤
          |iteratedDeriv m f x - laurentTerm b m r₀ x| + |laurentTerm b m r₀ x| := by
        simpa [sub_add_cancel] using abs_add_le (iteratedDeriv m f x - laurentTerm b m r₀ x)
          (laurentTerm b m r₀ x)
      have hzpow_le : x ^ (-(r₀ + 1 + m : ℤ)) ≤ x⁻¹ := by
        rw [zpow_neg, ← zpow_neg_one, zpow_neg, zpow_one]
        have hcast : (r₀ + 1 + m : ℤ) = ((r₀ + 1 + m : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast, zpow_natCast]
        exact inv_anti₀ hx_pos (by
          calc x = x ^ 1 := (pow_one x).symm
            _ ≤ x ^ (r₀ + 1 + m) := pow_le_pow_right₀ hx_ge1 (by omega))
      calc |iteratedDeriv m f x|
          ≤ C_tail * x ^ (-(r₀ + 2 + m : ℤ)) + L₀ * x ^ (-(r₀ + 1 + m : ℤ)) := by
            rw [← hlead_abs x hx_pos]; linarith
        _ ≤ 2 * L₀ * x ^ (-(r₀ + 1 + m : ℤ)) := by linarith
        _ ≤ 2 * L₀ * x⁻¹ := mul_le_mul_of_nonneg_left hzpow_le (by positivity)
    have hlt_x : 2 * L₀ * (H' : ℝ) ^ ((m + 1) ^ 2) < x := lt_of_lt_of_le hA_bd hx.1
    calc |iteratedDeriv m f x| * (H' : ℝ) ^ ((m + 1) ^ 2)
        ≤ (2 * L₀ * x⁻¹) * (H' : ℝ) ^ ((m + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right habs_le (by positivity)
      _ = (2 * L₀ * (H' : ℝ) ^ ((m + 1) ^ 2)) / x := by rw [div_eq_mul_inv]; ring
      _ < 1 := (div_lt_one hx_pos).mpr hlt_x
  have hS_sub : ∀ n ∈ S, A ≤ n ∧ n ≤ A + H' := by
    intro n hn
    have hI := hS_Icc n hn
    exact ⟨hI.1, hI.2.trans (Nat.add_le_add_left (le_max_right 1 H) A)⟩
  have hS_int : ∀ n ∈ S, ∃ w : ℤ, f (n : ℝ) = (w : ℝ) := by
    intro n hn
    obtain ⟨z, hz⟩ := hS_intC n hn
    have hnA : A ≤ n := (hS_sub n hn).1
    have hn2R : 2 * R < (n : ℝ) := lt_of_lt_of_le hA_2R (by exact_mod_cast hnA)
    rw [hf_eq_evalPS n hn2R, hz]
    exact hproj_int z
  exact card_int_values_le_of_iteratedDeriv_bound hH' isOpen_Ioi hIccU hf_diff hnonzero hbound_x
    S hS_sub hS_int

/-- Case 2B: if `ψ ∈ ℂ[[X]]` vanishes above degree `M` and has at least one non-rational
coefficient, then at most `M` positive integers `n` satisfy `(n : ℂ) ^ M * evalPS ψ (n⁻¹) ∈ ℤ`. -/
private lemma card_int_values_le_of_poly_not_rat {ψ : PowerSeries ℂ} {M : ℕ}
    (hvan : ∀ j, M < j → PowerSeries.coeff j ψ = 0)
    (hnotrat : ∃ j ≤ M, PowerSeries.coeff j ψ ∉ Set.range (algebraMap ℚ ℂ))
    (S : Finset ℕ) (hS_pos : ∀ n ∈ S, 1 ≤ n)
    (hS_int : ∀ n ∈ S, ∃ z : ℤ, (n : ℂ) ^ M * evalPS ψ ((n : ℂ)⁻¹) = (z : ℂ)) :
    S.card ≤ M := by
  classical
  by_contra hcard
  push Not at hcard
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcard)
  let P : Polynomial ℂ :=
    ∑ j ∈ Finset.range (M + 1), Polynomial.C (PowerSeries.coeff j ψ) * X ^ (M - j)
  have hP_deg : P.degree < (T.card : WithBot ℕ) := by
    rw [hTcard, Nat.succ_eq_add_one]
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    have hbot : (⊥ : WithBot ℕ) < ((M + 1 : ℕ) : WithBot ℕ) := WithBot.bot_lt_coe (M + 1)
    rw [Finset.sup_lt_iff hbot]
    intro j hj
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le (M - j) _) ?_
    exact_mod_cast (by omega : M - j < M + 1)
  have hP_eval : ∀ n ∈ T, P.eval (n : ℂ) = (n : ℂ) ^ M * evalPS ψ ((n : ℂ)⁻¹) := by
    intro n hn
    have hn_pos : 1 ≤ n := hS_pos n (hTS hn)
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [evalPS_eq_tsum, tsum_eq_sum (s := Finset.range (M + 1))]
    · rw [Finset.mul_sum]
      dsimp only [P]
      rw [← coe_evalRingHom, map_sum]
      simp_rw [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hpow : (n : ℂ) ^ M * ((n : ℂ)⁻¹) ^ j = (n : ℂ) ^ (M - j) := by
        rw [inv_pow]
        conv_lhs => rw [show M = (M - j) + j by omega]
        rw [pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hnC), mul_one]
      rw [← mul_assoc, mul_comm ((n : ℂ) ^ M), mul_assoc, hpow]
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [hvan k (by omega), zero_mul]
  choose z hz using fun n : T ↦ hS_int n.val (hTS n.property)
  let z' : ℕ → ℚ := fun n ↦ if h : n ∈ T then (z ⟨n, h⟩ : ℚ) else 0
  let Q : Polynomial ℚ := Lagrange.interpolate T (fun n ↦ (n : ℚ)) z'
  have hvinjC : Set.InjOn (fun n : ℕ ↦ (n : ℂ)) (T : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.cast_injective h
  have hvinjQ : Set.InjOn (fun n : ℕ ↦ (n : ℚ)) (T : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.cast_injective h
  have hQ_map_deg : (Q.map (algebraMap ℚ ℂ)).degree < (T.card : WithBot ℕ) := by
    exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt z' hvinjQ)
  have hPQ : P = Q.map (algebraMap ℚ ℂ) := by
    have hdiff_deg : (P - Q.map (algebraMap ℚ ℂ)).degree < (T.card : WithBot ℕ) :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt hP_deg hQ_map_deg)
    refine sub_eq_zero.mp ?_
    by_contra hne
    have hroots : T.image (fun n : ℕ ↦ (n : ℂ)) ⊆ (P - Q.map (algebraMap ℚ ℂ)).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
      have hnQ : (n : ℂ) = algebraMap ℚ ℂ (n : ℚ) := by simp
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, hP_eval n hn]
      conv_lhs => arg 2; rw [hnQ, Polynomial.eval_map_apply,
        Lagrange.eval_interpolate_at_node z' hvinjQ hn]
      simp only [z', hn, ↓reduceDIte, map_intCast]
      rw [hz ⟨n, hn⟩, sub_self]
    have hcard_le : T.card ≤ (P - Q.map (algebraMap ℚ ℂ)).natDegree := by
      calc T.card = (T.image (fun n : ℕ ↦ (n : ℂ))).card :=
            (Finset.card_image_of_injOn hvinjC).symm
        _ ≤ (P - Q.map (algebraMap ℚ ℂ)).roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ (P - Q.map (algebraMap ℚ ℂ)).roots.card := Multiset.toFinset_card_le _
        _ ≤ (P - Q.map (algebraMap ℚ ℂ)).natDegree := card_roots' _
    have hlt : (P - Q.map (algebraMap ℚ ℂ)).natDegree < T.card :=
      (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hdiff_deg
    omega
  obtain ⟨j₀, hj₀M, hj₀_nr⟩ := hnotrat
  have hcoeffP : P.coeff (M - j₀) = PowerSeries.coeff j₀ ψ := by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j hj hne
      rw [Finset.mem_range] at hj
      have hne' : M - j₀ ≠ M - j := by omega
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hrat : PowerSeries.coeff j₀ ψ ∈ Set.range (algebraMap ℚ ℂ) := by
    rw [← hcoeffP, hPQ, coeff_map]
    exact ⟨Q.coeff (M - j₀), rfl⟩
  exact hj₀_nr hrat

/-- Combined Cases 2A & 2B: if `ψ ∈ ℂ[[X]]` has `HasGeomBound ψ R` and is not a polynomial in
`ℚ[X]` of degree `≤ M`, then for every block width `H` and all sufficiently large `A`, at most
`M + 1` integers `n ∈ [A, A + H]` satisfy `(n : ℂ) ^ M * evalPS ψ (n⁻¹) ∈ ℤ`. -/
theorem exists_bound_card_int_values_of_not_rat_poly {ψ : PowerSeries ℂ} {R : ℝ}
    (hψ : HasGeomBound ψ R) (M : ℕ)
    (hnot : ¬ ∃ p : Polynomial ℚ, ψ = Polynomial.aeval (PowerSeries.X : PowerSeries ℂ)
      (p.map (algebraMap ℚ ℂ))) (H : ℕ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∀ S : Finset ℕ,
      (∀ n ∈ S, A ≤ n ∧ n ≤ A + H) →
      (∀ n ∈ S, ∃ z : ℤ, (n : ℂ) ^ M * evalPS ψ ((n : ℂ)⁻¹) = (z : ℂ)) →
      S.card ≤ M + 1 := by
  by_cases htail : ∃ r : ℕ, PowerSeries.coeff (M + 1 + r) ψ ≠ 0
  · exact exists_bound_card_int_values_of_tail_nonzero hψ M htail H
  · push Not at htail
    have hvan : ∀ j, M < j → PowerSeries.coeff j ψ = 0 := fun j hj ↦ by
      have : j = M + 1 + (j - (M + 1)) := by omega
      rw [this]
      exact htail (j - (M + 1))
    have hnotrat : ∃ j ≤ M, PowerSeries.coeff j ψ ∉ Set.range (algebraMap ℚ ℂ) := by
      by_contra hall
      push Not at hall
      choose q hq using fun j : Fin (M + 1) ↦ hall j.val (by omega)
      let p : Polynomial ℚ := ∑ j : Fin (M + 1), Polynomial.C (q j) * X ^ j.val
      refine hnot ⟨p, ?_⟩
      ext k
      rw [show PowerSeries.coeff k (aeval (PowerSeries.X : PowerSeries ℂ)
          (p.map (algebraMap ℚ ℂ))) = (p.map (algebraMap ℚ ℂ)).coeff k by
        clear hnot; induction (p.map (algebraMap ℚ ℂ)) using Polynomial.induction_on' with
        | add a b ha hb => simp [ha, hb]
        | monomial m c =>
          rw [aeval_monomial, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X_pow, coeff_monomial]; split_ifs <;> grind]
      rw [coeff_map]
      by_cases hk : k ≤ M
      · dsimp only [p]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp_rw [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single (⟨k, by omega⟩ : Fin (M + 1))]
        · simp [hq]
        · intro j _ hne
          have hne' : k ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
          simp [hne']
        · intro hnot'; exact absurd (Finset.mem_univ _) hnot'
      · rw [hvan k (by omega)]
        have hp_deg : p.natDegree ≤ M := by
          refine (natDegree_sum_le _ _).trans ?_
          rw [Finset.fold_max_le]
          refine ⟨Nat.zero_le M, fun j _ ↦ ?_⟩
          exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
        rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    refine ⟨1, fun A hA S hS_Icc hS_intC ↦ ?_⟩
    have hle := card_int_values_le_of_poly_not_rat hvan hnotrat S
      (fun n hn ↦ hA.trans (hS_Icc n hn).1) hS_intC
    omega

end LaurentTailBound

end PaperLib.FieldTheory.Galois

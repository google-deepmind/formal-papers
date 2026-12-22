module

public import PaperLib.Geometry.Hyperbolic.Quaternionic.Action

import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Bergman Metric Axioms, Faithfulness, and Transitivity of $\mathrm{Sp}(n, 1)$

This module completes the metric space axioms for the Bergman distance on $n$-dimensional
quaternionic hyperbolic space $\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$) and establishes the exact
action kernel of $\mathrm{Sp}(n, 1)$, faithfulness of the projective group $\mathrm{PSp}(n, 1)$,
generation of $\mathrm{Sp}(n, 1)$ by Heisenberg translations, dilations, block rotations, and the
inversion $J$, and the transitivity properties of $\mathrm{Sp}(n, 1)$ on
$\mathbf{H}_{\mathbb{H}}^n$ and $\partial\mathbf{H}_{\mathbb{H}}^n$.

## Main declarations

- `QuaternionicHyperbolic.bergmanDist_triangle`,
  `QuaternionicHyperbolic.abs_bergmanInfDist_sub_le`: triangle inequality for `bergmanDist` and
  $1$-Lipschitz continuity of `bergmanInfDist` for nonempty subsets of `Space n`.
- `QuaternionicHyperbolic.smul_eq_self_boundary_iff`,
  `QuaternionicHyperbolic.smul_eq_self_space_iff`,
  `QuaternionicHyperbolic.smul_eq_self_closedSpace_iff`,
  `QuaternionicHyperbolic.psp_smul_eq_self_boundary_iff`,
  `QuaternionicHyperbolic.psp_smul_eq_self_space_iff`,
  `QuaternionicHyperbolic.psp_smul_eq_self_closedSpace_iff`: exact kernel $\{\pm I_{n+1}\}$ of
  $\mathrm{Sp}(n, 1)$ and faithfulness of $\mathrm{PSp}(n, 1)$ on
  $\partial\mathbf{H}_{\mathbb{H}}^n$, $\mathbf{H}_{\mathbb{H}}^n$, and
  $\overline{\mathbf{H}_{\mathbb{H}}^n}$.
- `QuaternionicHyperbolic.closure_generators_eq_top`: generation of $\mathrm{Sp}(n, 1)$ by
  `heisenbergSp`, `dilationSp`, `rotationSp`, and `siegelJSp`.
- `QuaternionicHyperbolic.exists_sp_smul_eq_boundary`,
  `QuaternionicHyperbolic.exists_sp_smul_eq_pair_boundary`,
  `QuaternionicHyperbolic.exists_sp_smul_pair_boundary_eq`: transitivity and double transitivity of
  $\mathrm{Sp}(n, 1)$ on $\partial\mathbf{H}_{\mathbb{H}}^n$.
- `QuaternionicHyperbolic.exists_sp_smul_eq_space`,
  `QuaternionicHyperbolic.exists_sp_smul_space_eq`,
  `QuaternionicHyperbolic.exists_sp_smul_eq_boundary_space`,
  `QuaternionicHyperbolic.exists_sp_smul_boundary_space_eq`,
  `QuaternionicHyperbolic.exists_sp_smul_eq_pair_space`,
  `QuaternionicHyperbolic.exists_sp_smul_pair_space_eq`: transitivity of $\mathrm{Sp}(n, 1)$ on
  $\mathbf{H}_{\mathbb{H}}^n$, on
  $\partial\mathbf{H}_{\mathbb{H}}^n \times \mathbf{H}_{\mathbb{H}}^n$,
  and on pairs of points in $\mathbf{H}_{\mathbb{H}}^n$ at equal Bergman distance.

## References

* Wensheng Cao, *Congruence classes of points in quaternionic hyperbolic spaces*,
  arXiv:1505.01240 (2015) (source licensed under CC BY 4.0).
-/

public section

open Metric Matrix Set Topology
open scoped Quaternion RightActions

namespace QuaternionicHyperbolic

private lemma fzl {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ Fin.last n :=
  fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_zero, Fin.val_last] at this; omega

private lemma flz {n : ℕ} (hn : 1 ≤ n) : Fin.last n ≠ (0 : Fin (n + 1)) := (fzl hn).symm

private lemma q_sm (q : ℍ[ℝ]) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_ms (q : ℍ[ℝ]) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]

private lemma q_cs {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℍ[ℝ]) = ∑ i ∈ s, (f i : ℍ[ℝ]) := map_sum (algebraMap ℝ ℍ[ℝ]) f s

private lemma q_rs {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuaternionAlgebra.reₗ (R := ℝ) (-1) 0 (-1)) f s

private lemma isLift_o {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeBoundary (originPoint hn)) (originLift n) :=
  stdLift_origin hn ▸ isLift_stdLift hn (coeBoundary (originPoint hn))

private lemma isLift_inf {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeBoundary (inftyPoint hn)) (inftyLift n) :=
  stdLift_infty hn ▸ isLift_stdLift hn (coeBoundary (inftyPoint hn))

private lemma isLift_b {n : ℕ} (hn : 1 ≤ n) :
    IsLift (coeInterior (basePoint hn)) (baseLift n) :=
  stdLift_base hn ▸ isLift_stdLift hn (coeInterior (basePoint hn))

private lemma vg_zero {n : ℕ} (hn : 1 ≤ n) : verticalGeodesic hn 0 = basePoint hn :=
  (bergmanDist_eq_zero_iff hn).mp (by simpa using bergmanDist_geodesic_points hn 0)

private lemma cases_zlm {n : ℕ} {P : Fin (n + 1) → Prop}
    (h0 : P 0) (hl : P (Fin.last n)) (hm : ∀ k : Fin (n - 1), P (midIdx k))
    (i : Fin (n + 1)) : P i := by
  by_cases hi0 : i = 0
  · subst hi0; exact h0
  · by_cases hil : i = Fin.last n
    · subst hil; exact hl
    · have hp : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
      have ht : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) fun h ↦ hil (Fin.ext h)
      have hx : midIdx ⟨i.val - 1, by omega⟩ = i :=
        Fin.ext ((val_midIdx _).trans (Nat.sub_add_cancel hp))
      exact hx ▸ hm ⟨i.val - 1, by omega⟩

private lemma mat_eq_of_mulVec_eq {m : ℕ} {M N : Matrix (Fin m) (Fin m) ℍ[ℝ]}
    (h : ∀ z, M *ᵥ z = N *ᵥ z) : M = N :=
  Matrix.ext fun i j ↦ by
    simpa [Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul] using
      congrFun (h (Pi.single j 1)) i

section BergmanMetric

private lemma exists_isLift_hermQuad_eq_neg_one {n : ℕ} (hn : 1 ≤ n) (p : Space n) :
    ∃ z : Fin (n + 1) → ℍ[ℝ], IsLift (coeInterior p) z ∧ hermQuad z = -1 := by
  let z₀ := stdLift hn (coeInterior p)
  have hz₀ : hermQuad z₀ < 0 :=
    isNegative_iff.mp (isLift_stdLift hn (coeInterior p)).isNegative_of_interior
  have hpos : 0 < -hermQuad z₀ := neg_pos.mpr hz₀
  have hs : 0 < Real.sqrt (-hermQuad z₀) := Real.sqrt_pos.mpr hpos
  let c : ℝ := (Real.sqrt (-hermQuad z₀))⁻¹
  have hc : (c : ℍ[ℝ]) ≠ 0 := fun h ↦ (inv_pos.mpr hs).ne' <| by
    have hr := congrArg QuaternionAlgebra.re h
    rwa [Quaternion.re_coe, Quaternion.re_zero] at hr
  refine ⟨vecScale z₀ c, (isLift_stdLift hn (coeInterior p)).vecScale hc, ?_⟩
  rw [hermQuad_vecScale, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
    inv_pow, Real.sq_sqrt hpos.le, inv_neg, neg_mul, inv_mul_cancel₀ hz₀.ne]

private lemma orth_cauchy_schwarz {n : ℕ} (hn : 1 ≤ n) {y u v : Fin (n + 1) → ℍ[ℝ]}
    (hy : IsNegative y) (hu : hermForm y u = 0) (hv : hermForm y v = 0) :
    ‖hermForm u v‖ ≤ Real.sqrt (hermQuad u) * Real.sqrt (hermQuad v) := by
  have hnonneg : ∀ w, hermForm y w = 0 → 0 ≤ hermQuad w := fun w hw ↦ by
    by_cases hw0 : w = 0
    · simp [hw0]
    · exact (hermQuad_pos_of_hermForm_eq_zero hn hy hw0 hw).le
  have hqu : 0 ≤ hermQuad u := hnonneg u hu
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hqv : 0 < hermQuad v := hermQuad_pos_of_hermForm_eq_zero hn hy hv0 hv
    let ν : ℍ[ℝ] := hermForm u v * (((hermQuad v)⁻¹ : ℝ) : ℍ[ℝ])
    have hw_orth : hermForm y (u + vecScale v (-ν)) = 0 := by
      rw [hermForm_add_right, hermForm_vecScale_right, hu, hv, mul_zero, add_zero]
    have hw_nn : 0 ≤ hermQuad (u + vecScale v (-ν)) := hnonneg _ hw_orth
    rw [hermQuad_add, hermForm_vecScale_right, hermQuad_vecScale, norm_neg] at hw_nn
    have hre : (star (-ν) * hermForm u v).re = -((hermQuad v)⁻¹ * ‖hermForm u v‖ ^ 2) := by
      dsimp only [ν]
      rw [star_neg, star_mul, Quaternion.star_coe, neg_mul, mul_assoc, q_sm,
        ← Quaternion.coe_mul, Quaternion.re_neg, Quaternion.re_coe]
    have hnv : ‖ν‖ ^ 2 * hermQuad v = (hermQuad v)⁻¹ * ‖hermForm u v‖ ^ 2 := by
      dsimp only [ν]
      rw [norm_mul, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqv), mul_pow,
        mul_assoc, sq ((hermQuad v)⁻¹), inv_mul_cancel_right₀ hqv.ne', mul_comm]
    rw [hre, hnv] at hw_nn
    have hsq : ‖hermForm u v‖ ^ 2 ≤ hermQuad u * hermQuad v := by
      have h1 : (hermQuad v)⁻¹ * ‖hermForm u v‖ ^ 2 ≤ hermQuad u := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hqv.le
      rwa [mul_inv_cancel_left₀ hqv.ne', mul_comm] at h2
    calc ‖hermForm u v‖
      _ = Real.sqrt (‖hermForm u v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (hermQuad u * hermQuad v) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (hermQuad u) * Real.sqrt (hermQuad v) := Real.sqrt_mul hqu _

/-- Triangle inequality for the Bergman distance on $\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$):
$\rho(p, r) \le \rho(p, q) + \rho(q, r)$. -/
theorem bergmanDist_triangle {n : ℕ} (hn : 1 ≤ n) (p q r : Space n) :
    bergmanDist hn p r ≤ bergmanDist hn p q + bergmanDist hn q r := by
  obtain ⟨z, hz, hqz⟩ := exists_isLift_hermQuad_eq_neg_one hn p
  obtain ⟨y, hy, hqy⟩ := exists_isLift_hermQuad_eq_neg_one hn q
  obtain ⟨w, hw, hqw⟩ := exists_isLift_hermQuad_eq_neg_one hn r
  set d₁ := bergmanDist hn p q
  set d₂ := bergmanDist hn q r
  set d₃ := bergmanDist hn p r
  have hc₁ : Real.cosh (d₁ / 2) = ‖hermForm z y‖ := by
    simpa [hqz, hqy] using cosh_half_bergmanDist hn hz hy
  have hc₂ : Real.cosh (d₂ / 2) = ‖hermForm w y‖ := by
    rw [norm_hermForm_comm y w]
    simpa [hqy, hqw] using cosh_half_bergmanDist hn hy hw
  have hc₃ : Real.cosh (d₃ / 2) = ‖hermForm z w‖ := by
    simpa [hqz, hqw] using cosh_half_bergmanDist hn hz hw
  let α : ℍ[ℝ] := -hermForm z y
  let β : ℍ[ℝ] := -hermForm w y
  let u : Fin (n + 1) → ℍ[ℝ] := z - vecScale y α
  let v : Fin (n + 1) → ℍ[ℝ] := w - vecScale y β
  have hyy : hermForm y y = -1 := by
    rw [hermForm_self_eq_coe, hqy, Quaternion.coe_neg, Quaternion.coe_one]
  have huy0 : hermForm u y = 0 := by
    simp only [u, α, hermForm_sub_left, hermForm_vecScale_left, hyy, neg_mul_neg, one_mul,
      sub_self]
  have hyu : hermForm y u = 0 := by rw [hermForm_conj_symm, huy0, star_zero]
  have hvy0 : hermForm v y = 0 := by
    simp only [v, β, hermForm_sub_left, hermForm_vecScale_left, hyy, neg_mul_neg, one_mul,
      sub_self]
  have hyv : hermForm y v = 0 := by rw [hermForm_conj_symm, hvy0, star_zero]
  have hqu : hermQuad u = Real.sinh (d₁ / 2) ^ 2 := by
    have h1 : hermQuad z = hermQuad (vecScale y α + u) :=
      congrArg hermQuad (add_sub_cancel _ _).symm
    rw [hqz, hermQuad_add, hermQuad_vecScale, hqy, hermForm_vecScale_left, hyu, zero_mul,
      Quaternion.re_zero, mul_zero, add_zero] at h1
    have hnα : ‖α‖ ^ 2 = Real.cosh (d₁ / 2) ^ 2 := by
      rw [show ‖α‖ = Real.cosh (d₁ / 2) by simp [α, hc₁]]
    linarith [Real.cosh_sq_sub_sinh_sq (d₁ / 2)]
  have hqv : hermQuad v = Real.sinh (d₂ / 2) ^ 2 := by
    have h1 : hermQuad w = hermQuad (vecScale y β + v) :=
      congrArg hermQuad (add_sub_cancel _ _).symm
    rw [hqw, hermQuad_add, hermQuad_vecScale, hqy, hermForm_vecScale_left, hyv, zero_mul,
      Quaternion.re_zero, mul_zero, add_zero] at h1
    have hnβ : ‖β‖ ^ 2 = Real.cosh (d₂ / 2) ^ 2 := by
      rw [show ‖β‖ = Real.cosh (d₂ / 2) by simp [β, hc₂]]
    linarith [Real.cosh_sq_sub_sinh_sq (d₂ / 2)]
  have hsu : Real.sqrt (hermQuad u) = Real.sinh (d₁ / 2) := by
    rw [hqu]
    exact Real.sqrt_sq
      (Real.sinh_nonneg_iff.mpr (div_nonneg (bergmanDist_nonneg hn p q) zero_le_two))
  have hsv : Real.sqrt (hermQuad v) = Real.sinh (d₂ / 2) := by
    rw [hqv]
    exact Real.sqrt_sq
      (Real.sinh_nonneg_iff.mpr (div_nonneg (bergmanDist_nonneg hn q r) zero_le_two))
  have hzw : hermForm z w = -(star β * α) + hermForm u v := by
    conv_lhs => rw [(add_sub_cancel (vecScale y α) z).symm, (add_sub_cancel (vecScale y β) w).symm]
    change hermForm (vecScale y α + u) (vecScale y β + v) = _
    simp [hermForm_add_left, hermForm_add_right, hyy, hyv, huy0]
  have hcosh_le : Real.cosh (d₃ / 2) ≤ Real.cosh ((d₁ + d₂) / 2) := by
    calc Real.cosh (d₃ / 2)
      _ = ‖hermForm z w‖ := hc₃
      _ ≤ ‖-(star β * α)‖ + ‖hermForm u v‖ := by rw [hzw]; exact norm_add_le _ _
      _ = Real.cosh (d₁ / 2) * Real.cosh (d₂ / 2) + ‖hermForm u v‖ := by
          rw [norm_neg, norm_mul, norm_star, show ‖α‖ = Real.cosh (d₁ / 2) by simp [α, hc₁],
            show ‖β‖ = Real.cosh (d₂ / 2) by simp [β, hc₂], mul_comm]
      _ ≤ Real.cosh (d₁ / 2) * Real.cosh (d₂ / 2) +
            Real.sinh (d₁ / 2) * Real.sinh (d₂ / 2) := by
          gcongr
          exact (orth_cauchy_schwarz hn (by rw [isNegative_iff, hqy]; norm_num) hyu hyv).trans_eq
            (by rw [hsu, hsv])
      _ = Real.cosh ((d₁ + d₂) / 2) := by rw [add_div, Real.cosh_add]
  have ha : 0 ≤ (d₁ + d₂) / 2 :=
    div_nonneg (add_nonneg (bergmanDist_nonneg hn p q) (bergmanDist_nonneg hn q r)) zero_le_two
  have hb : 0 ≤ d₃ / 2 := div_nonneg (bergmanDist_nonneg hn p r) zero_le_two
  by_contra! hlt
  set eu := Real.exp ((d₁ + d₂) / 2)
  set ev := Real.exp (d₃ / 2)
  have heu1 : 1 ≤ eu := Real.one_le_exp ha
  have heuv : eu < ev := Real.exp_lt_exp.mpr (by linarith)
  have heu_pos : 0 < eu := by linarith
  have hev_pos : 0 < ev := by linarith
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg] at hcosh_le
  have hprod : 0 < (ev - eu) * (ev * eu - 1) :=
    mul_pos (by linarith) (by nlinarith)
  have hle : (ev - eu) * (ev * eu - 1) ≤ 0 := by
    have hm := mul_le_mul_of_nonneg_right hcosh_le (mul_pos hev_pos heu_pos).le
    have h1 : (ev + ev⁻¹) / 2 * (ev * eu) = (ev ^ 2 * eu + eu) / 2 := by
      field_simp [hev_pos.ne']
    have h2 : (eu + eu⁻¹) / 2 * (ev * eu) = (ev * eu ^ 2 + ev) / 2 := by
      field_simp [heu_pos.ne']
    rw [h1, h2] at hm
    linarith [show (ev - eu) * (ev * eu - 1) = (ev ^ 2 * eu + eu) - (ev * eu ^ 2 + ev) by ring]
  linarith

/-- Subset Bergman distance is $1$-Lipschitz on $\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$) for any
nonempty subset $S \subseteq \mathbf{H}_{\mathbb{H}}^n$:
$|\rho(S, z) - \rho(S, w)| \le \rho(z, w)$. -/
theorem abs_bergmanInfDist_sub_le {n : ℕ} (hn : 1 ≤ n) {S : Set (Space n)} (hS : S.Nonempty)
    (z w : Space n) :
    |bergmanInfDist hn S z - bergmanInfDist hn S w| ≤ bergmanDist hn z w := by
  have hsub : ∀ a b : Space n, bergmanInfDist hn S a - bergmanInfDist hn S b ≤
      bergmanDist hn a b := fun a b ↦ by
    have hle : bergmanInfDist hn S a - bergmanDist hn a b ≤ bergmanInfDist hn S b :=
      le_bergmanInfDist hn hS fun u hu ↦ by
        linarith [bergmanInfDist_le hn hu (z := a), bergmanDist_triangle hn a b u]
    linarith
  exact abs_sub_le_iff.mpr ⟨hsub z w, bergmanDist_comm hn w z ▸ hsub w z⟩

end BergmanMetric

section KernelAndFaithfulness

private lemma diagSp_sign_of_fix {n : ℕ} (hn : 1 ≤ n) (μ : ℍ[ℝ]) (hμ : μ ≠ 0)
    (A : unitary (Matrix (Fin (n - 1)) (Fin (n - 1)) ℍ[ℝ])) (h1 : ‖μ‖ = 1)
    (hcomm : ∀ q : ℍ[ℝ], q.re = 0 → μ * q * star μ = q)
    (hmid : ∀ k j : Fin (n - 1), (A.val *ᵥ Pi.single k (1 : ℍ[ℝ])) j * star μ =
      (Pi.single k (1 : ℍ[ℝ]) : Fin (n - 1) → ℍ[ℝ]) j) :
    diagSp hn μ hμ A = 1 ∨ diagSp hn μ hμ A = -1 := by
  have hsm : star μ * μ = 1 := by rw [q_sm, h1, one_pow, Quaternion.coe_one]
  have hc : ∀ q : ℍ[ℝ], q.re = 0 → μ * q = q * μ := fun q hq ↦ by
    simpa [mul_assoc, hsm] using congrArg (· * μ) (hcomm q hq)
  have hi := hc ⟨0, 1, 0, 0⟩ rfl; have hj := hc ⟨0, 0, 1, 0⟩ rfl
  have himI : μ.imI = 0 := by
    have h := congrArg QuaternionAlgebra.imK hj
    simp only [QuaternionAlgebra.imK_mul, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub] at h
    linarith
  have himJ : μ.imJ = 0 := by
    have h := congrArg QuaternionAlgebra.imK hi
    simp only [QuaternionAlgebra.imK_mul, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub] at h
    linarith
  have himK : μ.imK = 0 := by
    have h := congrArg QuaternionAlgebra.imJ hi
    simp only [QuaternionAlgebra.imJ_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add,
      sub_zero, zero_sub] at h
    linarith
  have hsq : μ.re ^ 2 = 1 := by
    have h := congrArg QuaternionAlgebra.re hsm
    simp only [QuaternionAlgebra.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, himI, himJ, himK, neg_zero, mul_zero, add_zero,
      sub_zero, Quaternion.re_one] at h
    linarith
  rcases sq_eq_one_iff.mp hsq with hre1 | hre_neg
  · have hμ1 : μ = 1 := QuaternionAlgebra.ext hre1 himI himJ himK
    have hA1 : A = 1 := Subtype.ext (Matrix.ext fun j k ↦ by
      have hjk := hmid k j
      rw [hμ1, star_one, mul_one, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul,
        Matrix.col_apply, mul_one] at hjk
      simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hjk)
    left; subst hμ1; subst hA1; exact diagSp_one hn
  · have hμn : μ = -1 := QuaternionAlgebra.ext hre_neg (by simp [himI]) (by simp [himJ])
      (by simp [himK])
    have hAn : A.val = -1 := Matrix.ext fun j k ↦ by
      have hjk := hmid k j
      rw [hμn, star_neg, star_one, mul_neg, mul_one, Matrix.mulVec_single, Pi.smul_apply,
        op_smul_eq_mul, Matrix.col_apply, mul_one] at hjk
      rw [neg_eq_iff_eq_neg.mp hjk, Matrix.neg_apply, Matrix.one_apply, Pi.single_apply]
    right
    refine Sp.ext (mat_eq_of_mulVec_eq fun z ↦ ?_)
    rw [Sp.val_neg, Sp.val_one, Matrix.neg_mulVec, Matrix.one_mulVec]
    exact funext (cases_zlm (by simp [hμn]) (by simp [hμn]) fun k ↦ by
      simp [hAn, Matrix.neg_mulVec])

/-- Exact kernel theorem on $\partial\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$):
an element $g \in \mathrm{Sp}(n, 1)$ acts trivially on $\partial\mathbf{H}_{\mathbb{H}}^n$ iff
$g = \pm I_{n+1}$. -/
theorem smul_eq_self_boundary_iff {n : ℕ} (hn : 1 ≤ n) {g : Sp n} :
    (∀ p : Boundary n, g • p = p) ↔ g = 1 ∨ g = -1 := by
  refine ⟨fun hfix ↦ ?_, fun h p ↦ h.elim (fun h1 ↦ by rw [h1, one_smul])
    (fun h2 ↦ by rw [h2, neg_one_smul_boundary])⟩
  obtain ⟨μ, hμ, A, rfl⟩ := (mem_stabilizer_origin_infty_iff hn g).mp
    ⟨hfix (originPoint hn), hfix (inftyPoint hn)⟩
  have hfin : ∀ (v : Fin (n - 1) → ℍ[ℝ]) (τ : ℍ[ℝ]) (hτ : τ.re = 0),
      let z₀ : ℍ[ℝ] := -(((∑ k : Fin (n - 1), ‖v k‖ ^ 2) / 2 : ℝ) : ℍ[ℝ]) + τ
      μ * z₀ * star μ = z₀ ∧ ∀ j : Fin (n - 1), (A.val *ᵥ v) j * star μ = v j := by
    intro v τ hτ
    let p : Boundary n := heisenbergSp hn v τ hτ • originPoint hn
    have hp_ne : coeBoundary p ≠ coeBoundary (inftyPoint hn) := fun h ↦ by
      have h0 := congrArg (fun x ↦ (heisenbergSp hn v τ hτ)⁻¹ • x) (coeBoundary_injective n h)
      dsimp only [p] at h0; rw [inv_smul_smul, heisenbergSp_inv, heisenbergSp_smul_infty] at h0
      exact inftyPoint_ne_originPoint hn h0.symm
    have hstd : stdLift hn (diagSp hn μ hμ A • coeBoundary p) = stdLift hn (coeBoundary p) := by
      rw [← coeBoundary_smul, hfix p]
    rw [stdLift_diagSp_smul hn μ hμ A hp_ne, stdLift_heisenbergSp_smul_origin] at hstd
    refine ⟨?_, fun j ↦ ?_⟩
    · have h0 := congrFun hstd 0
      rw [vecScale_apply, diagSp_mulVec_zero, heisenbergSp_mulVec_zero] at h0
      simpa [originLift_of_ne_last (fzl hn), originLift_of_ne_last (midIdx_ne_last _)] using h0
    · have hj := congrFun hstd (midIdx j)
      rw [vecScale_apply, diagSp_mulVec_midIdx] at hj
      have hmid : (fun k ↦ ((heisenbergSp hn v τ hτ).val *ᵥ originLift n) (midIdx k)) = v :=
        funext fun k ↦ by simp [originLift_of_ne_last (midIdx_ne_last k)]
      rw [hmid, heisenbergSp_mulVec_midIdx, originLift_of_ne_last (midIdx_ne_last j),
        originLift_last, zero_add, mul_one] at hj
      exact hj
  have hcomm : ∀ q : ℍ[ℝ], q.re = 0 → μ * q * star μ = q := fun q hq ↦ by
    simpa using (hfin 0 q hq).1
  have h1 : ‖μ‖ = 1 := by
    have hni : ‖(⟨0, 1, 0, 0⟩ : ℍ[ℝ])‖ = 1 := by
      have h := congrArg QuaternionAlgebra.re (q_sm ⟨0, 1, 0, 0⟩)
      rw [Quaternion.re_coe] at h
      have h1' : (star (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩).re = 1 := by simp
      rw [h1'] at h; nlinarith [norm_nonneg (⟨0, 1, 0, 0⟩ : ℍ[ℝ])]
    have hi := congrArg norm (hcomm ⟨0, 1, 0, 0⟩ rfl)
    simp only [norm_mul, norm_star, hni, mul_one] at hi; nlinarith [norm_nonneg μ]
  exact diagSp_sign_of_fix hn μ hμ A h1 hcomm fun k ↦ (hfin (Pi.single k 1) 0 Quaternion.re_zero).2

private def mkFinLift {n : ℕ} (a : ℍ[ℝ]) (v : Fin (n - 1) → ℍ[ℝ]) : Fin (n + 1) → ℍ[ℝ] :=
  fun i ↦ if i = 0 then a else if i = Fin.last n then 1
    else if hi : 0 < i.val ∧ i.val < n then v ⟨i.val - 1, by omega⟩ else 0

private lemma hermQuad_mkFinLift {n : ℕ} (hn : 1 ≤ n) (a : ℍ[ℝ]) (v : Fin (n - 1) → ℍ[ℝ]) :
    hermQuad (mkFinLift a v) = 2 * a.re + ∑ k : Fin (n - 1), ‖v k‖ ^ 2 := by
  rw [hermQuad_eq_fin hn]
  have h0 : mkFinLift a v 0 = a := by simp [mkFinLift]
  have hl : mkFinLift a v (Fin.last n) = 1 := by simp [mkFinLift, flz hn]
  have hm : ∀ k, mkFinLift a v (midIdx k) = v k := fun k ↦ by
    have hk : k.val + 1 < n := by omega
    simp [mkFinLift, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]
  simp only [h0, hl, hm, mul_one, Quaternion.re_star]

/-- Exact kernel theorem on $\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$):
an element $g \in \mathrm{Sp}(n, 1)$ acts trivially on $\mathbf{H}_{\mathbb{H}}^n$ iff
$g = \pm I_{n+1}$. -/
theorem smul_eq_self_space_iff {n : ℕ} (hn : 1 ≤ n) {g : Sp n} :
    (∀ p : Space n, g • p = p) ↔ g = 1 ∨ g = -1 := by
  refine ⟨fun hfix ↦ ?_, fun h p ↦ h.elim (fun h1 ↦ by rw [h1, one_smul])
    (fun h2 ↦ by rw [h2, neg_one_smul_space])⟩
  let v₀ := mkFinLift (n := n) (-1) 0
  let v₁ := mkFinLift (n := n) (-((2 : ℝ) : ℍ[ℝ])) 0
  have hv₀ : IsNegative v₀ := by rw [isNegative_iff, hermQuad_mkFinLift hn]; simp
  have hv₁ : IsNegative v₁ := by rw [isNegative_iff, hermQuad_mkFinLift hn]; simp
  have hv₂ : IsNegative (v₀ + v₁) := by
    rw [isNegative_iff, hermQuad_eq_fin hn]
    have h0 : (v₀ + v₁) 0 = ((-3 : ℝ) : ℍ[ℝ]) := by
      simp only [Pi.add_apply, v₀, v₁, mkFinLift, ↓reduceIte, ← Quaternion.coe_one,
        ← Quaternion.coe_neg, ← Quaternion.coe_add]; norm_num
    have hl : (v₀ + v₁) (Fin.last n) = ((2 : ℝ) : ℍ[ℝ]) := by
      simp only [Pi.add_apply, v₀, v₁, mkFinLift, flz hn, ↓reduceIte, ← Quaternion.coe_one,
        ← Quaternion.coe_add]; norm_num
    have hm : ∀ k, (v₀ + v₁) (midIdx k) = 0 := fun k ↦ by
      have hk : k.val + 1 < n := by omega
      simp [v₀, v₁, mkFinLift, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]
    rw [h0, hl, Finset.sum_eq_zero fun k _ ↦ by rw [hm k, norm_zero, zero_pow two_ne_zero],
      Quaternion.star_coe, ← Quaternion.coe_mul, Quaternion.re_coe]; norm_num
  have hsc : ∀ (v : Fin (n + 1) → ℍ[ℝ]) (hv : IsNegative v),
      ∃ q : ℍ[ℝ], q ≠ 0 ∧ g.val *ᵥ v = vecScale v q := fun v hv ↦
    (project_eq_iff hv.ne_zero (mulVec_ne_zero g hv.ne_zero)).mp
      (by
        simpa [val_smul_space, sp_smul_project] using
          (congrArg Space.val (hfix (mkSpace v hv))).symm)
  obtain ⟨q₀, hq₀, hgv₀⟩ := hsc v₀ hv₀
  obtain ⟨q₁, _, hgv₁⟩ := hsc v₁ hv₁
  obtain ⟨q₂, _, hgv₂⟩ := hsc (v₀ + v₁) hv₂
  have hsum : vecScale v₀ q₀ + vecScale v₁ q₁ = vecScale (v₀ + v₁) q₂ := by
    rw [← hgv₀, ← hgv₁, ← hgv₂, ← Matrix.mulVec_add]
  have h2eq : ((2 : ℝ) : ℍ[ℝ]) = 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Quaternion.coe_add, Quaternion.coe_one,
      one_add_one_eq_two]
  have heq0 : -q₀ + -(2 * q₁) = -(3 * q₂) := by
    have h := congrFun hsum 0
    simp only [Pi.add_apply, vecScale_apply, v₀, v₁, mkFinLift, ↓reduceIte, h2eq] at h
    simpa [show (-1 + -2 : ℍ[ℝ]) = -3 by norm_num, neg_mul] using h
  have heql : q₀ + q₁ = 2 * q₂ := by
    have h := congrFun hsum (Fin.last n)
    simp only [Pi.add_apply, vecScale_apply, v₀, v₁, mkFinLift, flz hn, ↓reduceIte, one_mul] at h
    simpa [show (1 + 1 : ℍ[ℝ]) = 2 by norm_num] using h
  have hq01 : q₁ = q₀ := by
    have h1 : (2 : ℍ[ℝ]) * (-q₀ + -(2 * q₁)) + (3 : ℍ[ℝ]) * (q₀ + q₁) = 0 := by
      rw [heq0, heql]; noncomm_ring
    have h2 : (2 : ℍ[ℝ]) * (-q₀ + -(2 * q₁)) + (3 : ℍ[ℝ]) * (q₀ + q₁) = q₀ - q₁ := by noncomm_ring
    exact (sub_eq_zero.mp (h2.symm.trans h1)).symm
  have hgo : g • originPoint hn = originPoint hn := by
    apply coeBoundary_injective n
    have ho : originLift n = v₀ + v₀ - v₁ := funext (cases_zlm
      (by
        simp only [Pi.sub_apply, Pi.add_apply, originLift_of_ne_last (fzl hn), v₀, v₁, mkFinLift,
          ↓reduceIte, h2eq]
        norm_num)
      (by simp [v₀, v₁, mkFinLift, flz hn])
      (fun k ↦ by
        have hk : k.val + 1 < n := by omega
        simp [v₀, v₁, mkFinLift, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]))
    have hv : g.val *ᵥ originLift n = vecScale (originLift n) q₀ := by
      rw [ho, Matrix.mulVec_sub, Matrix.mulVec_add, hgv₀, hgv₁, hq01]
      funext i; simp only [Pi.sub_apply, Pi.add_apply, vecScale_apply]; noncomm_ring
    have hl := (isLift_o hn).smul g; rw [← coeBoundary_smul, hv] at hl
    exact hl.eq_point ((isLift_o hn).vecScale hq₀)
  have hginf : g • inftyPoint hn = inftyPoint hn := by
    apply coeBoundary_injective n
    have hi : inftyLift n = v₁ - v₀ := funext (cases_zlm
      (by
        simp only [Pi.sub_apply, inftyLift_zero, v₀, v₁, mkFinLift, ↓reduceIte, h2eq]
        norm_num)
      (by simp [v₀, v₁, mkFinLift, flz hn])
      (fun k ↦ by
        have hk : k.val + 1 < n := by omega
        simp [v₀, v₁, mkFinLift, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]))
    have hv : g.val *ᵥ inftyLift n = vecScale (inftyLift n) q₀ := by
      rw [hi, Matrix.mulVec_sub, hgv₁, hgv₀, hq01]
      funext i; simp only [Pi.sub_apply, vecScale_apply]; noncomm_ring
    have hl := (isLift_inf hn).smul g; rw [← coeBoundary_smul, hv] at hl
    exact hl.eq_point ((isLift_inf hn).vecScale hq₀)
  obtain ⟨μ, hμ, A, rfl⟩ := (mem_stabilizer_origin_infty_iff hn g).mp ⟨hgo, hginf⟩
  have h1 : ‖μ‖ = 1 := (diagSp_smul_basePoint_eq_iff hn μ hμ A).mp (hfix (basePoint hn))
  have hms : μ * star μ = 1 := by rw [q_ms, h1, one_pow, Quaternion.coe_one]
  have hff : ∀ (a : ℍ[ℝ]) (v : Fin (n - 1) → ℍ[ℝ]), 2 * a.re + ∑ k, ‖v k‖ ^ 2 < 0 →
      μ * a * star μ = a ∧ ∀ j, (A.val *ᵥ v) j * star μ = v j := fun a v hneg ↦ by
    have hz : IsNegative (mkFinLift a v) := by
      rw [isNegative_iff, hermQuad_mkFinLift hn]; exact hneg
    have hsz : stdLift hn (coeInterior (mkSpace (mkFinLift a v) hz)) = mkFinLift a v :=
      (eq_stdLift_of_isLift_of_last_eq_one hn (isLift_iff.mpr ⟨hz.ne_zero, by simp⟩)
        (by simp [mkFinLift, flz hn])).symm
    have hstd : stdLift hn (diagSp hn μ hμ A • coeInterior (mkSpace (mkFinLift a v) hz)) =
        mkFinLift a v := by rw [← coeInterior_smul, hfix _, hsz]
    rw [stdLift_diagSp_smul hn μ hμ A (coeInterior_ne_coeBoundary _ _), hsz] at hstd
    refine ⟨by simpa [mkFinLift] using congrFun hstd 0, fun j ↦ ?_⟩
    have hm : (fun k ↦ mkFinLift a v (midIdx k)) = v := funext fun k ↦ by
      have hk : k.val + 1 < n := by omega
      simp [mkFinLift, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hk]
    have hj := congrFun hstd (midIdx j); rw [vecScale_apply, diagSp_mulVec_midIdx, hm] at hj
    have hjb : j.val + 1 < n := by omega
    simpa [mkFinLift, midIdx_ne_zero, midIdx_ne_last, val_midIdx, hjb] using hj
  refine diagSp_sign_of_fix hn μ hμ A h1 (fun q hq ↦ ?_) fun k j ↦ ?_
  · have h := (hff (-1 + q) 0 (by simp [hq])).1
    rw [mul_add, add_mul, mul_neg, mul_one, neg_mul, hms] at h; exact add_left_cancel h
  · exact (hff (-1) (Pi.single k 1) (by
      have hsum : ∑ l : Fin (n - 1),
          ‖(Pi.single k (1 : ℍ[ℝ]) : Fin (n - 1) → ℍ[ℝ]) l‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb])
          (fun h ↦ absurd (Finset.mem_univ k) h), Pi.single_eq_same, norm_one, one_pow]
      rw [hsum]; simp)).2 j

/-- Exact kernel theorem on $\overline{\mathbf{H}_{\mathbb{H}}^n}$ ($n \ge 1$):
an element $g \in \mathrm{Sp}(n, 1)$ acts trivially on $\overline{\mathbf{H}_{\mathbb{H}}^n}$ iff
$g = \pm I_{n+1}$. -/
theorem smul_eq_self_closedSpace_iff {n : ℕ} (hn : 1 ≤ n) {g : Sp n} :
    (∀ p : ClosedSpace n, g • p = p) ↔ g = 1 ∨ g = -1 :=
  ⟨fun h ↦ (smul_eq_self_boundary_iff hn).mp fun p ↦
      coeBoundary_injective n (by rw [coeBoundary_smul]; exact h (coeBoundary p)),
    fun h p ↦ h.elim (fun h1 ↦ by rw [h1, one_smul])
      (fun h2 ↦ by rw [h2, neg_one_smul_closedSpace])⟩

/-- Faithfulness of $\mathrm{PSp}(n, 1)$ on $\partial\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$). -/
theorem psp_smul_eq_self_boundary_iff {n : ℕ} (hn : 1 ≤ n) {g : PSp n} :
    (∀ p : Boundary n, g • p = p) ↔ g = 1 := by
  induction g using QuotientGroup.induction_on with | H h =>
  rw [QuotientGroup.eq_one_iff, mem_centerSignSubgroup_iff]
  simpa [quotient_mk_smul_boundary] using smul_eq_self_boundary_iff hn (g := h)

/-- Faithfulness of $\mathrm{PSp}(n, 1)$ on $\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$). -/
theorem psp_smul_eq_self_space_iff {n : ℕ} (hn : 1 ≤ n) {g : PSp n} :
    (∀ p : Space n, g • p = p) ↔ g = 1 := by
  induction g using QuotientGroup.induction_on with | H h =>
  rw [QuotientGroup.eq_one_iff, mem_centerSignSubgroup_iff]
  simpa [quotient_mk_smul_space] using smul_eq_self_space_iff hn (g := h)

/-- Faithfulness of $\mathrm{PSp}(n, 1)$ on $\overline{\mathbf{H}_{\mathbb{H}}^n}$ ($n \ge 1$). -/
theorem psp_smul_eq_self_closedSpace_iff {n : ℕ} (hn : 1 ≤ n) {g : PSp n} :
    (∀ p : ClosedSpace n, g • p = p) ↔ g = 1 := by
  induction g using QuotientGroup.induction_on with | H h =>
  rw [QuotientGroup.eq_one_iff, mem_centerSignSubgroup_iff]
  simpa [quotient_mk_smul_closedSpace] using smul_eq_self_closedSpace_iff hn (g := h)

end KernelAndFaithfulness

section Transitivity

/-- Transitivity of $\mathrm{Sp}(n, 1)$ on $\partial\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$):
every boundary point lies in the $\mathrm{Sp}(n, 1)$-orbit of `originPoint hn`. -/
theorem exists_sp_smul_eq_boundary {n : ℕ} (hn : 1 ≤ n) (p : Boundary n) :
    ∃ g : Sp n, g • originPoint hn = p := by
  by_cases hp : p = inftyPoint hn
  · subst hp; exact ⟨siegelJSp n, siegelJSp_smul_origin hn⟩
  · obtain ⟨v, τ, hτ, h⟩ := exists_heisenbergSp_smul_origin_eq hn hp
    exact ⟨heisenbergSp hn v τ hτ, h⟩

/-- Double transitivity on $\partial\mathbf{H}_{\mathbb{H}}^n$ (canonical form, $n \ge 1$):
any distinct $p_1, p_2 \in \partial\mathbf{H}_{\mathbb{H}}^n$ can be mapped to $(o, \infty)$. -/
theorem exists_sp_smul_eq_pair_boundary {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ : Boundary n}
    (hne : p₁ ≠ p₂) : ∃ g : Sp n, g • p₁ = originPoint hn ∧ g • p₂ = inftyPoint hn := by
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : Sp n, g₁ • p₂ = inftyPoint hn := by
    by_cases hp₂ : p₂ = inftyPoint hn
    · exact ⟨1, by simp [hp₂]⟩
    · obtain ⟨v, τ, hτ, hv⟩ := exists_heisenbergSp_smul_origin_eq hn hp₂
      exact ⟨siegelJSp n * (heisenbergSp hn v τ hτ)⁻¹, by
        rw [mul_smul, ← hv, inv_smul_smul, siegelJSp_smul_origin]⟩
  have hne' : g₁ • p₁ ≠ inftyPoint hn := fun h ↦ hne (MulAction.injective g₁ (h.trans hg₁.symm))
  obtain ⟨v, τ, hτ, hv⟩ := exists_heisenbergSp_smul_origin_eq hn hne'
  exact ⟨(heisenbergSp hn v τ hτ)⁻¹ * g₁, by rw [mul_smul, ← hv, inv_smul_smul],
    by rw [mul_smul, hg₁, heisenbergSp_inv, heisenbergSp_smul_infty]⟩

/-- Double transitivity of $\mathrm{Sp}(n, 1)$ on $\partial\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$):
any pair of distinct boundary points can be mapped to any other pair of distinct boundary
points. -/
theorem exists_sp_smul_pair_boundary_eq {n : ℕ} (hn : 1 ≤ n) {p₁ p₂ q₁ q₂ : Boundary n}
    (hp : p₁ ≠ p₂) (hq : q₁ ≠ q₂) : ∃ g : Sp n, g • p₁ = q₁ ∧ g • p₂ = q₂ := by
  obtain ⟨g₁, hg₁o, hg₁i⟩ := exists_sp_smul_eq_pair_boundary hn hp
  obtain ⟨g₂, hg₂o, hg₂i⟩ := exists_sp_smul_eq_pair_boundary hn hq
  exact ⟨g₂⁻¹ * g₁, by rw [mul_smul, hg₁o, ← hg₂o, inv_smul_smul],
    by rw [mul_smul, hg₁i, ← hg₂i, inv_smul_smul]⟩

/-- Generation of $\mathrm{Sp}(n, 1)$ ($n \ge 1$): the Heisenberg translations, dilations,
block rotations, and the inversion $J$ generate the entire group $\mathrm{Sp}(n, 1)$. -/
theorem closure_generators_eq_top {n : ℕ} (hn : 1 ≤ n) :
    Subgroup.closure
      ({g : Sp n | ∃ v τ hτ, g = heisenbergSp hn v τ hτ} ∪
        {g : Sp n | ∃ r hr, g = dilationSp hn r hr} ∪
        {g : Sp n | ∃ u hu A, g = rotationSp hn u hu A} ∪
        {siegelJSp n}) = ⊤ := by
  set S := Subgroup.closure
    ({g : Sp n | ∃ v τ hτ, g = heisenbergSp hn v τ hτ} ∪
      {g : Sp n | ∃ r hr, g = dilationSp hn r hr} ∪
      {g : Sp n | ∃ u hu A, g = rotationSp hn u hu A} ∪
      {siegelJSp n})
  have hT : ∀ v τ hτ, heisenbergSp hn v τ hτ ∈ S := fun v τ hτ ↦
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inl ⟨v, τ, hτ, rfl⟩)))
  have hD : ∀ r hr, dilationSp hn r hr ∈ S := fun r hr ↦
    Subgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩)))
  have hR : ∀ u hu A, rotationSp hn u hu A ∈ S := fun u hu A ↦
    Subgroup.subset_closure (Or.inl (Or.inr ⟨u, hu, A, rfl⟩))
  have hJ : siegelJSp n ∈ S := Subgroup.subset_closure (Or.inr rfl)
  rw [eq_top_iff]; intro g _
  have hne : g • originPoint hn ≠ g • inftyPoint hn :=
    fun h ↦ (inftyPoint_ne_originPoint hn).symm (MulAction.injective g h)
  obtain ⟨h₁, hh₁_mem, hh₁_inf⟩ : ∃ h₁ ∈ S, h₁ • (g • inftyPoint hn) = inftyPoint hn := by
    by_cases hinf : g • inftyPoint hn = inftyPoint hn
    · exact ⟨1, one_mem S, by simp [hinf]⟩
    · obtain ⟨v, τ, hτ, hv⟩ := exists_heisenbergSp_smul_origin_eq hn hinf
      exact ⟨siegelJSp n * (heisenbergSp hn v τ hτ)⁻¹, mul_mem hJ (inv_mem (hT v τ hτ)), by
        rw [mul_smul, ← hv, inv_smul_smul, siegelJSp_smul_origin]⟩
  have ho_ne : h₁ • (g • originPoint hn) ≠ inftyPoint hn := fun h ↦
    hne (MulAction.injective h₁ (h.trans hh₁_inf.symm))
  obtain ⟨v, τ, hτ, hv⟩ := exists_heisenbergSp_smul_origin_eq hn ho_ne
  let h := (heisenbergSp hn v τ hτ)⁻¹ * h₁
  have hh_mem : h ∈ S := mul_mem (inv_mem (hT v τ hτ)) hh₁_mem
  have hstab : (h * g) • originPoint hn = originPoint hn ∧
      (h * g) • inftyPoint hn = inftyPoint hn :=
    ⟨by rw [mul_smul, mul_smul, ← hv, inv_smul_smul],
      by rw [mul_smul, mul_smul, hh₁_inf, heisenbergSp_inv, heisenbergSp_smul_infty]⟩
  obtain ⟨μ, hμ, A, hhg⟩ := (mem_stabilizer_origin_infty_iff hn (h * g)).mp hstab
  have hhg_mem : h * g ∈ S := by
    rw [hhg, diagSp_eq_dilationSp_mul_rotationSp]; exact mul_mem (hD _ _) (hR _ _ _)
  simpa [inv_mul_cancel_left] using mul_mem (inv_mem hh_mem) hhg_mem

private lemma exists_sp_smul_space_fix_infty {n : ℕ} (hn : 1 ≤ n) (p : Space n) :
    ∃ g : Sp n, g • p = basePoint hn ∧ g • inftyPoint hn = inftyPoint hn := by
  let z := stdLift hn (coeInterior p)
  have hzl : z (Fin.last n) = 1 := stdLift_last_of_interior hn p
  have hneg : hermQuad z < 0 :=
    isNegative_iff.mp (isLift_stdLift hn (coeInterior p)).isNegative_of_interior
  rw [hermQuad_stdLift_eq hn (coeInterior_ne_coeBoundary p (inftyPoint hn))] at hneg
  let v : Fin (n - 1) → ℍ[ℝ] := fun k ↦ -z (midIdx k)
  let τ : ℍ[ℝ] := -(z 0 - ((z 0).re : ℍ[ℝ]))
  have hτ : τ.re = 0 := by simp [τ]
  set s : ℝ := -(z 0).re - (∑ k : Fin (n - 1), ‖z (midIdx k)‖ ^ 2) / 2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  let r : ℝ := (Real.sqrt s)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hs_pos)
  have hr_ne : (r : ℍ[ℝ]) ≠ 0 := fun h ↦
    hr_pos.ne' (by simpa using congrArg QuaternionAlgebra.re h)
  let g : Sp n := dilationSp hn r hr_pos * heisenbergSp hn v τ hτ
  refine ⟨g, coeInterior_injective n ?_, by simp [g, mul_smul, dilationSp_def]⟩
  have hT_vec : (heisenbergSp hn v τ hτ).val *ᵥ z = Pi.single 0 (-(s : ℍ[ℝ])) + originLift n := by
    refine funext (cases_zlm ?_ (by simp [hzl, flz hn])
      (fun k ↦ by simp [v, hzl, midIdx_ne_zero, midIdx_ne_last]))
    simp only [heisenbergSp_mulVec_zero, hzl, mul_one, Pi.add_apply, Pi.single_eq_same,
      originLift_of_ne_last (fzl hn), add_zero]
    have hs1 : ∑ k : Fin (n - 1), star (v k) * z (midIdx k) =
        -((∑ k : Fin (n - 1), ‖z (midIdx k)‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [q_cs, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [v, q_sm]
    have hs2 : ∑ k : Fin (n - 1), ‖v k‖ ^ 2 = ∑ k : Fin (n - 1), ‖z (midIdx k)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [v]
    rw [hs1, hs2, sub_neg_eq_add]
    have hhalf : (((∑ k : Fin (n - 1), ‖z (midIdx k)‖ ^ 2) / 2 : ℝ) : ℍ[ℝ]) +
        (((∑ k : Fin (n - 1), ‖z (midIdx k)‖ ^ 2) / 2 : ℝ) : ℍ[ℝ]) =
        ((∑ k : Fin (n - 1), ‖z (midIdx k)‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
      rw [← Quaternion.coe_add, add_halves]
    have hse : -(s : ℍ[ℝ]) =
        ((z 0).re : ℍ[ℝ]) + (((∑ k : Fin (n - 1), ‖z (midIdx k)‖ ^ 2) / 2 : ℝ) : ℍ[ℝ]) := by
      dsimp only [s]; rw [← Quaternion.coe_neg, ← Quaternion.coe_add]; congr 1; ring
    rw [hse, ← hhalf]; dsimp only [τ]; abel
  have hD_vec : vecScale (g.val *ᵥ z) (r : ℍ[ℝ]) = baseLift n := by
    have hmul : g.val *ᵥ z = (dilationSp hn r hr_pos).val *ᵥ
        ((heisenbergSp hn v τ hτ).val *ᵥ z) := by simp [g, Matrix.mulVec_mulVec]
    rw [hmul, hT_vec]
    refine funext (cases_zlm ?_
      (by simp [vecScale_apply, dilationSp_def, flz hn, baseLift_def, hr_ne])
      (fun k ↦ by
        rw [vecScale_apply, dilationSp_def, diagSp_mulVec_midIdx]
        simp [midIdx_ne_zero, midIdx_ne_last, baseLift_def, mulVec, dotProduct]))
    simp only [vecScale_apply, dilationSp_def, diagSp_mulVec_zero, Pi.add_apply, Pi.single_eq_same,
      originLift_of_ne_last (fzl hn), add_zero, baseLift_def, inftyLift_zero]
    have hr2 : r * s * r = 1 := by
      dsimp only [r]
      rw [show (Real.sqrt s)⁻¹ * s * (Real.sqrt s)⁻¹ = s / (Real.sqrt s) ^ 2 by ring,
        Real.sq_sqrt hs_pos.le, div_self hs_pos.ne']
    rw [mul_neg, neg_mul, ← Quaternion.coe_mul, ← Quaternion.coe_mul, hr2, Quaternion.coe_one]
  have hl := ((isLift_stdLift hn (coeInterior p)).smul g).vecScale hr_ne
  rw [← coeInterior_smul, hD_vec] at hl; exact hl.eq_point (isLift_b hn)

/-- Transitivity of $\mathrm{Sp}(n, 1)$ on $\mathbf{H}_{\mathbb{H}}^n$ (canonical form,
$n \ge 1$): every point of $\mathbf{H}_{\mathbb{H}}^n$ can be mapped to `basePoint hn`. -/
theorem exists_sp_smul_eq_space {n : ℕ} (hn : 1 ≤ n) (p : Space n) :
    ∃ g : Sp n, g • p = basePoint hn :=
  let ⟨g, hp, _⟩ := exists_sp_smul_space_fix_infty hn p; ⟨g, hp⟩

/-- Transitivity of $\mathrm{Sp}(n, 1)$ on $\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$). -/
theorem exists_sp_smul_space_eq {n : ℕ} (hn : 1 ≤ n) (p q : Space n) :
    ∃ g : Sp n, g • p = q := by
  obtain ⟨g₁, hg₁⟩ := exists_sp_smul_eq_space hn p
  obtain ⟨g₂, hg₂⟩ := exists_sp_smul_eq_space hn q
  exact ⟨g₂⁻¹ * g₁, by rw [mul_smul, hg₁, ← hg₂, inv_smul_smul]⟩

/-- Transitivity of $\mathrm{Sp}(n, 1)$ on $\partial\mathbf{H}_{\mathbb{H}}^n \times
\mathbf{H}_{\mathbb{H}}^n$ (canonical form, $n \ge 1$). -/
theorem exists_sp_smul_eq_boundary_space {n : ℕ} (hn : 1 ≤ n) (u : Boundary n) (p : Space n) :
    ∃ g : Sp n, g • u = originPoint hn ∧ g • p = basePoint hn := by
  obtain ⟨h, hh⟩ := exists_sp_smul_eq_boundary hn u
  let g₁ : Sp n := siegelJSp n * h⁻¹
  have hg₁ : g₁ • u = inftyPoint hn := by
    rw [mul_smul, ← hh, inv_smul_smul, siegelJSp_smul_origin]
  obtain ⟨g₂, hg₂p, hg₂i⟩ := exists_sp_smul_space_fix_infty hn (g₁ • p)
  exact ⟨siegelJSp n * g₂ * g₁, by rw [mul_smul, mul_smul, hg₁, hg₂i, siegelJSp_smul_infty],
    by rw [mul_smul, mul_smul, hg₂p, siegelJSp_smul_base]⟩

/-- Transitivity of $\mathrm{Sp}(n, 1)$ on $\partial\mathbf{H}_{\mathbb{H}}^n \times
\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$). -/
theorem exists_sp_smul_boundary_space_eq {n : ℕ} (hn : 1 ≤ n)
    (u₁ u₂ : Boundary n) (p₁ p₂ : Space n) : ∃ g : Sp n, g • u₁ = u₂ ∧ g • p₁ = p₂ := by
  obtain ⟨g₁, hg₁u, hg₁p⟩ := exists_sp_smul_eq_boundary_space hn u₁ p₁
  obtain ⟨g₂, hg₂u, hg₂p⟩ := exists_sp_smul_eq_boundary_space hn u₂ p₂
  exact ⟨g₂⁻¹ * g₁, by rw [mul_smul, hg₁u, ← hg₂u, inv_smul_smul],
    by rw [mul_smul, hg₁p, ← hg₂p, inv_smul_smul]⟩

private noncomputable def cayleyM (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  let c : ℍ[ℝ] := ((Real.sqrt 2)⁻¹ : ℝ)
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then c
    else if i = 0 ∧ j = Fin.last n then c
    else if i = Fin.last n ∧ j = 0 then c
    else if i = Fin.last n ∧ j = Fin.last n then -c
    else if i ≠ 0 ∧ i ≠ Fin.last n ∧ i = j then 1
    else 0

private def ballJ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Matrix.diagonal fun i ↦ if i = Fin.last n then (-1 : ℍ[ℝ]) else 1

private def blkU {n : ℕ} (U : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] :=
  Matrix.of fun i j ↦
    if hi : i.val < n then if hj : j.val < n then U ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j = Fin.last n then 1 else 0

private lemma ballJ_cs {n : ℕ} (u : Fin (n + 1) → ℍ[ℝ]) (a : Fin n) :
    (ballJ n *ᵥ u) a.castSucc = u a.castSucc := by
  rw [ballJ, Matrix.mulVec_diagonal]; simp [Fin.castSucc_ne_last]

private lemma ballJ_l {n : ℕ} (u : Fin (n + 1) → ℍ[ℝ]) :
    (ballJ n *ᵥ u) (Fin.last n) = -u (Fin.last n) := by rw [ballJ, Matrix.mulVec_diagonal]; simp

private lemma cayley_sq :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) +
      (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) = 1 := by
  rw [← Quaternion.coe_mul, ← Quaternion.coe_add, ← mul_inv, Real.mul_self_sqrt zero_le_two]
  norm_num

private lemma cayleyM_mv0 {n : ℕ} (hn : 1 ≤ n) (z : Fin (n + 1) → ℍ[ℝ]) :
    (cayleyM n *ᵥ z) 0 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * z 0 +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * z (Fin.last n) := by
  have h0 : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  have hl : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨flz hn, Finset.mem_univ _⟩
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hl,
    Finset.sum_eq_zero fun j hj ↦ by
      rcases Finset.mem_erase.mp hj with ⟨hjl, hj0'⟩
      simp [cayleyM, (Finset.mem_erase.mp hj0').1, hjl], add_zero]
  simp [cayleyM]

private lemma cayleyM_mvl {n : ℕ} (hn : 1 ≤ n) (z : Fin (n + 1) → ℍ[ℝ]) :
    (cayleyM n *ᵥ z) (Fin.last n) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * z 0 -
        (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) * z (Fin.last n) := by
  have h0 : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  have hl : Fin.last n ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨flz hn, Finset.mem_univ _⟩
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ hl,
    Finset.sum_eq_zero fun j hj ↦ by
      rcases Finset.mem_erase.mp hj with ⟨hjl, hj0'⟩
      simp [cayleyM, flz hn, (Finset.mem_erase.mp hj0').1, hjl], add_zero]
  simp [cayleyM, flz hn, sub_eq_add_neg]

private lemma cayleyM_mvm {n : ℕ} (z : Fin (n + 1) → ℍ[ℝ]) (k : Fin (n - 1)) :
    (cayleyM n *ᵥ z) (midIdx k) = z (midIdx k) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (midIdx k)]
  · simp [cayleyM, midIdx_ne_zero, midIdx_ne_last]
  · intro j _ hj; simp [cayleyM, midIdx_ne_zero, midIdx_ne_last, Ne.symm hj]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma cayleyM_ct {n : ℕ} (hn : 1 ≤ n) : (cayleyM n)ᴴ = cayleyM n :=
  Matrix.ext fun i j ↦
    cases_zlm (P := fun r ↦ (cayleyM n)ᴴ r j = cayleyM n r j)
      (cases_zlm (P := fun c ↦ (cayleyM n)ᴴ 0 c = cayleyM n 0 c)
        (by simp [cayleyM]) (by simp [cayleyM, fzl hn])
        (fun b ↦ by simp [cayleyM, midIdx_ne_zero, midIdx_ne_last]) j)
      (cases_zlm (P := fun c ↦ (cayleyM n)ᴴ (Fin.last n) c = cayleyM n (Fin.last n) c)
        (by simp [cayleyM, flz hn]) (by simp [cayleyM, flz hn])
        (fun b ↦ by simp [cayleyM, flz hn, midIdx_ne_zero, midIdx_ne_last]) j)
      (fun a ↦ cases_zlm (P := fun c ↦ (cayleyM n)ᴴ (midIdx a) c = cayleyM n (midIdx a) c)
        (by simp [cayleyM, midIdx_ne_zero, midIdx_ne_last])
        (by simp [cayleyM, flz hn, midIdx_ne_zero, midIdx_ne_last])
        (fun b ↦ by
          by_cases hab : a = b
          · subst hab; simp [cayleyM, midIdx_ne_zero, midIdx_ne_last]
          · have hne : midIdx a ≠ midIdx b := fun h ↦ hab (midIdx_injective n h)
            simp [cayleyM, midIdx_ne_zero, midIdx_ne_last, hne, hne.symm]) j) i

private lemma cayleyM_sq {n : ℕ} (hn : 1 ≤ n) : cayleyM n * cayleyM n = 1 := by
  refine mat_eq_of_mulVec_eq fun z ↦ ?_
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  refine funext (cases_zlm ?_ ?_ fun k ↦ by rw [cayleyM_mvm, cayleyM_mvm])
  · rw [cayleyM_mv0 hn, cayleyM_mv0 hn, cayleyM_mvl hn]
    set c : ℍ[ℝ] := (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ])
    calc c * (c * z 0 + c * z (Fin.last n)) + c * (c * z 0 - c * z (Fin.last n))
      _ = (c * c + c * c) * z 0 := by noncomm_ring
      _ = z 0 := by rw [cayley_sq, one_mul]
  · rw [cayleyM_mvl hn, cayleyM_mv0 hn, cayleyM_mvl hn]
    set c : ℍ[ℝ] := (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ])
    calc c * (c * z 0 + c * z (Fin.last n)) - c * (c * z 0 - c * z (Fin.last n))
      _ = (c * c + c * c) * z (Fin.last n) := by noncomm_ring
      _ = z (Fin.last n) := by rw [cayley_sq, one_mul]

private lemma cayleyM_ballJ {n : ℕ} (hn : 1 ≤ n) : cayleyM n * ballJ n * cayleyM n = siegelJ n := by
  refine mat_eq_of_mulVec_eq fun z ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hb0 : ∀ v : Fin (n + 1) → ℍ[ℝ], (ballJ n *ᵥ v) 0 = v 0 := fun v ↦ by
    rw [ballJ, Matrix.mulVec_diagonal]; simp [fzl hn]
  have hbm : ∀ (v : Fin (n + 1) → ℍ[ℝ]) (k : Fin (n - 1)),
      (ballJ n *ᵥ v) (midIdx k) = v (midIdx k) := fun v k ↦ by
    rw [ballJ, Matrix.mulVec_diagonal]; simp [midIdx_ne_last]
  refine funext (cases_zlm ?_ ?_ fun k ↦ by
    rw [cayleyM_mvm, hbm, cayleyM_mvm, siegelJ_mulVec_midIdx])
  · rw [cayleyM_mv0 hn, hb0, ballJ_l, cayleyM_mv0 hn, cayleyM_mvl hn, siegelJ_mulVec_zero]
    set c : ℍ[ℝ] := (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ])
    calc c * (c * z 0 + c * z (Fin.last n)) + c * -(c * z 0 - c * z (Fin.last n))
      _ = (c * c + c * c) * z (Fin.last n) := by noncomm_ring
      _ = z (Fin.last n) := by rw [cayley_sq, one_mul]
  · rw [cayleyM_mvl hn, hb0, ballJ_l, cayleyM_mv0 hn, cayleyM_mvl hn, siegelJ_mulVec_last]
    set c : ℍ[ℝ] := (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ])
    calc c * (c * z 0 + c * z (Fin.last n)) - c * -(c * z 0 - c * z (Fin.last n))
      _ = (c * c + c * c) * z 0 := by noncomm_ring
      _ = z 0 := by rw [cayley_sq, one_mul]

private lemma blkU_ballJ {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    (blkU U.val)ᴴ * ballJ n * blkU U.val = ballJ n := by
  have hU : U.valᴴ * U.val = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.property.1
  have hct : (blkU U.val)ᴴ = blkU U.valᴴ := Matrix.ext fun i j ↦ by
    refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
      simp [blkU, Matrix.conjTranspose_apply, Fin.val_castSucc, Fin.is_lt]
  rw [hct]; refine Matrix.ext fun i j ↦ ?_; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [ballJ, Matrix.mul_diagonal]
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
  · simp [blkU, Fin.val_castSucc, Fin.is_lt]
  · simp [blkU, Fin.val_castSucc, Fin.is_lt, (Fin.castSucc_ne_last _).symm]
  · simp [blkU, Fin.val_castSucc, Fin.is_lt, Fin.castSucc_ne_last]
  · have hab := congrFun (congrFun hU a) b; rw [Matrix.mul_apply, Matrix.one_apply] at hab
    simpa [blkU, Fin.val_castSucc, Fin.is_lt, Fin.castSucc_ne_last, Matrix.diagonal_apply,
      Fin.castSucc_inj, Matrix.mul_apply] using hab

private noncomputable def cayleySp {n : ℕ} (hn : 1 ≤ n)
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) : Sp n where
  val := cayleyM n * blkU U.val * cayleyM n
  conjTranspose_mul_siegelJ_mul := by
    have hC := cayleyM_ct hn; have hC2 := cayleyM_sq hn; have hJ := cayleyM_ballJ hn
    calc (cayleyM n * blkU U.val * cayleyM n)ᴴ * siegelJ n * (cayleyM n * blkU U.val * cayleyM n)
      _ = cayleyM n * (blkU U.val)ᴴ * (cayleyM n * cayleyM n) * ballJ n *
            (cayleyM n * cayleyM n) * blkU U.val * cayleyM n := by
          rw [← hJ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hC]
          simp only [Matrix.mul_assoc]
      _ = cayleyM n * ((blkU U.val)ᴴ * ballJ n * blkU U.val) * cayleyM n := by
          rw [hC2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = siegelJ n := by rw [blkU_ballJ U, hJ]

private lemma cayleyM_base {n : ℕ} (hn : 1 ≤ n) :
    cayleyM n *ᵥ baseLift n = Pi.single (Fin.last n) (-((Real.sqrt 2 : ℝ) : ℍ[ℝ])) := by
  have h2c : (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) + (((Real.sqrt 2)⁻¹ : ℝ) : ℍ[ℝ]) =
      ((Real.sqrt 2 : ℝ) : ℍ[ℝ]) := by
    rw [← Quaternion.coe_add]; congr 1
    have hp : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hp]; linarith [Real.sq_sqrt zero_le_two]
  refine funext (cases_zlm ?_ ?_ fun k ↦ ?_)
  · rw [cayleyM_mv0 hn]; simp [baseLift_def, fzl hn, flz hn]
  · rw [cayleyM_mvl hn]
    simp only [baseLift_def, Pi.add_apply, inftyLift_zero, originLift_of_ne_last (fzl hn), add_zero,
      inftyLift_of_ne_zero (flz hn), originLift_last, zero_add, mul_neg, mul_one, Pi.single_eq_same]
    rw [sub_eq_add_neg, ← neg_add, h2c]
  · rw [cayleyM_mvm]; simp [baseLift_def, midIdx_ne_zero, midIdx_ne_last]

private lemma hermForm_cayley {n : ℕ} (hn : 1 ≤ n) (z w : Fin (n + 1) → ℍ[ℝ]) :
    hermForm z w = star (cayleyM n *ᵥ w) ⬝ᵥ (ballJ n *ᵥ (cayleyM n *ᵥ z)) := by
  calc hermForm z w
    _ = star w ⬝ᵥ ((cayleyM n * (ballJ n * cayleyM n)) *ᵥ z) := by
        rw [hermForm_def, ← cayleyM_ballJ hn, Matrix.mul_assoc]
    _ = (star w ᵥ* (cayleyM n)ᴴ) ⬝ᵥ (ballJ n *ᵥ (cayleyM n *ᵥ z)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          cayleyM_ct hn]
    _ = star (cayleyM n *ᵥ w) ⬝ᵥ (ballJ n *ᵥ (cayleyM n *ᵥ z)) := by rw [Matrix.star_mulVec]

private lemma cayley_pair_base_geodesic {n : ℕ} (hn : 1 ≤ n) (q : Space n) :
    ∃ k : Sp n, k • basePoint hn = basePoint hn ∧
      k • q = verticalGeodesic hn (bergmanDist hn (basePoint hn) q) := by
  set d := bergmanDist hn (basePoint hn) q
  rcases eq_or_lt_of_le (bergmanDist_nonneg hn (basePoint hn) q) with hd0 | hd_pos
  · have hd0' : d = 0 := hd0.symm
    have hq : q = basePoint hn := ((bergmanDist_eq_zero_iff hn).mp hd0').symm
    exact ⟨1, one_smul _ _, by rw [one_smul, hq, hd0', vg_zero hn]⟩
  let w := stdLift hn (coeInterior q)
  have hw_lift : IsLift (coeInterior q) w := isLift_stdLift hn (coeInterior q)
  have hw_neg : hermQuad w < 0 := isNegative_iff.mp hw_lift.isNegative_of_interior
  let u : Fin (n + 1) → ℍ[ℝ] := cayleyM n *ᵥ w
  let uPlus : Fin n → ℍ[ℝ] := fun a ↦ u a.castSucc
  let xM : ℍ[ℝ] := u (Fin.last n)
  have hqw : hermQuad w = (∑ a : Fin n, ‖uPlus a‖ ^ 2) - ‖xM‖ ^ 2 := by
    rw [hermQuad_def, hermForm_cayley hn]; change (star u ⬝ᵥ (ballJ n *ᵥ u)).re = _
    rw [dotProduct, Fin.sum_univ_castSucc, Quaternion.re_add, q_rs]
    have h1 : ∑ a : Fin n, (star u a.castSucc * (ballJ n *ᵥ u) a.castSucc).re =
        ∑ a : Fin n, ‖uPlus a‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ by
      rw [Pi.star_apply, ballJ_cs, q_sm, Quaternion.re_coe]
    have h2 : (star u (Fin.last n) * (ballJ n *ᵥ u) (Fin.last n)).re = -‖xM‖ ^ 2 := by
      rw [Pi.star_apply, ballJ_l, mul_neg, Quaternion.re_neg, q_sm, Quaternion.re_coe]
    rw [h1, h2, sub_eq_add_neg]
  have hx_ne : xM ≠ 0 := fun hx0 ↦ by
    have hnn : 0 ≤ ∑ a : Fin n, ‖uPlus a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hx0, norm_zero, zero_pow two_ne_zero, sub_zero] at hqw; linarith
  have hfb : hermForm w (baseLift n) = ((Real.sqrt 2 : ℝ) : ℍ[ℝ]) * xM := by
    rw [hermForm_cayley hn, cayleyM_base hn]
    change star (Pi.single (Fin.last n) (-((Real.sqrt 2 : ℝ) : ℍ[ℝ]))) ⬝ᵥ (ballJ n *ᵥ u) = _
    rw [dotProduct, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun a _ ↦ by
      simp [Fin.castSucc_ne_last], zero_add, Pi.star_apply, Pi.single_eq_same, ballJ_l, star_neg,
      Quaternion.star_coe, neg_mul_neg]
  let b : Fin n → ℍ[ℝ] := fun a ↦ uPlus a * xM⁻¹
  let bLp : PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ]) := WithLp.toLp 2 b
  have hb_sq : ‖bLp‖ ^ 2 = (∑ a : Fin n, ‖uPlus a‖ ^ 2) / ‖xM‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [bLp, b, norm_mul, norm_inv, mul_pow, ← Finset.sum_mul, div_eq_mul_inv, inv_pow]
  have hcosh : Real.cosh (d / 2) ^ 2 = (1 - ‖bLp‖ ^ 2)⁻¹ := by
    have h := cosh_half_bergmanDist_sq hn (isLift_b hn) hw_lift
    rw [norm_hermForm_comm, hfb, norm_mul, Quaternion.norm_coe, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt zero_le_two,
      hermQuad_baseLift hn, hqw] at h
    have hx2 : ‖xM‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hx_ne)).ne'
    have hden : (∑ a : Fin n, ‖uPlus a‖ ^ 2) - ‖xM‖ ^ 2 ≠ 0 := by linarith
    rw [h, hb_sq, show 1 - (∑ a, ‖uPlus a‖ ^ 2) / ‖xM‖ ^ 2 =
      -((∑ a, ‖uPlus a‖ ^ 2) - ‖xM‖ ^ 2) / ‖xM‖ ^ 2 by field_simp [hx2]; ring, inv_div]
    field_simp [hx2, hden]
  set t : ℝ := (Real.exp d - 1) / (Real.exp d + 1)
  have he_gt : 1 < Real.exp d := Real.one_lt_exp_iff.mpr hd_pos
  have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
  have hcosh_t : Real.cosh (d / 2) ^ 2 = (1 - t ^ 2)⁻¹ := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hsq : Real.exp (d / 2) ^ 2 = Real.exp d := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have he1 : Real.exp (d / 2) ≠ 0 := (Real.exp_pos _).ne'
    have he2 : Real.exp d + 1 ≠ 0 := by linarith
    rw [show 1 - t ^ 2 = 4 * Real.exp d / (Real.exp d + 1) ^ 2 by
      dsimp only [t]; field_simp [he2]; ring, inv_div]
    field_simp [he1, he2]; rw [← hsq]; ring
  have hb_eq_t : ‖bLp‖ = t := by
    have hinv : 1 - ‖bLp‖ ^ 2 = 1 - t ^ 2 := inv_injective (hcosh.symm.trans hcosh_t)
    nlinarith [norm_nonneg bLp, ht_pos]
  let idx0 : Fin n := ⟨0, hn⟩
  let b0 : PiLp 2 (fun _ : Fin n ↦ ℍ[ℝ]) := t⁻¹ • bLp
  have hb0 : ‖b0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), hb_eq_t,
      inv_mul_cancel₀ ht_pos.ne']
  obtain ⟨U₀, hU₀⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq idx0 hb0
  let U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := U₀⁻¹
  have hUb0 : U.val *ᵥ WithLp.ofLp b0 = Pi.single idx0 1 := by
    have h1 := congrArg (fun v ↦ U.val *ᵥ WithLp.ofLp v) hU₀
    rw [TauCeti.quaternionUnitaryIsometry_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec] at h1
    have hUU : U.val * U₀.val = 1 := congrArg Subtype.val (inv_mul_cancel U₀)
    rw [hUU, Matrix.one_mulVec] at h1; exact h1.symm
  have hUb : U.val *ᵥ b = Pi.single idx0 (t : ℍ[ℝ]) := by
    have hsm : b = t • WithLp.ofLp b0 := funext fun a ↦ by
      have ha : (WithLp.ofLp b0) a = t⁻¹ • b a := rfl
      rw [Pi.smul_apply, ha, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    rw [hsm, Matrix.mulVec_smul, hUb0]
    funext a; by_cases ha : a = idx0 <;> simp [ha, ← Quaternion.coe_mul_eq_smul]
  have hUu : U.val *ᵥ uPlus = fun a ↦ (Pi.single idx0 (t : ℍ[ℝ]) : Fin n → ℍ[ℝ]) a * xM := by
    have hup : uPlus = fun a ↦ b a * xM := funext fun a ↦ by simp [b, inv_mul_cancel_right₀ hx_ne]
    rw [hup, show (U.val *ᵥ fun a ↦ b a * xM) = fun a ↦ (U.val *ᵥ b) a * xM from funext fun a ↦ by
      simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc], hUb]
  let vt : Fin (n + 1) → ℍ[ℝ] := Pi.single 0 (t : ℍ[ℝ]) + originLift n
  have hBu : blkU U.val *ᵥ u = vecScale vt xM := by
    refine funext (Fin.lastCases ?_ fun a ↦ ?_)
    · rw [mulVec, dotProduct, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun c _ ↦ by
        simp [blkU], zero_add]
      simp [blkU, vt, vecScale_apply, xM, flz hn]
    · rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
      have hm : ∑ c : Fin n, blkU U.val a.castSucc c.castSucc * u c.castSucc =
          (U.val *ᵥ uPlus) a := by
        simp [blkU, Fin.val_castSucc, Fin.is_lt, mulVec, dotProduct, uPlus]
      have hl0 : blkU U.val a.castSucc (Fin.last n) = 0 := by
        simp [blkU, Fin.val_castSucc, Fin.is_lt]
      rw [hm, hUu, hl0, zero_mul, add_zero, vecScale_apply]; dsimp only; congr 1
      by_cases ha : a = idx0
      · subst ha; rw [show idx0.castSucc = (0 : Fin (n + 1)) from Fin.ext rfl]
        simp [vt, originLift_of_ne_last (fzl hn)]
      · have h0 : a.castSucc ≠ (0 : Fin (n + 1)) := fun h ↦
          ha (Fin.ext (by simpa [idx0] using congrArg Fin.val h))
        simp [vt, ha, h0]
  set lam : ℍ[ℝ] := (((Real.sqrt 2)⁻¹ * (-2 / (Real.exp d + 1)) : ℝ) : ℍ[ℝ])
  have hlam : lam ≠ 0 := fun h ↦ by
    have he := congrArg QuaternionAlgebra.re h; simp only [lam, Quaternion.re_coe,
      Quaternion.re_zero, mul_eq_zero, inv_eq_zero, div_eq_zero_iff] at he
    rcases he with hs | (h2 | hp)
    · exact (Real.sqrt_pos.mpr zero_lt_two).ne' hs
    · norm_num at h2
    · linarith
  have hCvt : cayleyM n *ᵥ vt = vecScale (verticalGeodesicLift n d) lam := by
    have he2 : Real.exp d + 1 ≠ 0 := by linarith
    refine funext (cases_zlm ?_ ?_ fun k ↦ ?_)
    · rw [cayleyM_mv0 hn]
      simp only [vt, Pi.add_apply, Pi.single_eq_same, originLift_of_ne_last (fzl hn), add_zero,
        Pi.single_eq_of_ne (flz hn), originLift_last, zero_add, mul_one, vecScale_apply,
        verticalGeodesicLift_def, neg_mul]
      rw [← Quaternion.coe_mul, ← Quaternion.coe_add, ← Quaternion.coe_mul, ← Quaternion.coe_neg]
      congr 1; dsimp only [t]; field_simp [he2]; ring
    · rw [cayleyM_mvl hn]
      simp only [vt, Pi.add_apply, Pi.single_eq_same, originLift_of_ne_last (fzl hn), add_zero,
        Pi.single_eq_of_ne (flz hn), originLift_last, zero_add, mul_one, vecScale_apply,
        verticalGeodesicLift_def, one_mul]
      rw [← Quaternion.coe_mul, ← Quaternion.coe_sub]
      congr 1; dsimp only [t]; field_simp [he2]; ring
    · rw [cayleyM_mvm]
      simp [vt, verticalGeodesicLift_def, midIdx_ne_zero, midIdx_ne_last]
  refine ⟨cayleySp hn U, coeInterior_injective n ?_, coeInterior_injective n ?_⟩
  · have hB : blkU U.val *ᵥ (cayleyM n *ᵥ baseLift n) = cayleyM n *ᵥ baseLift n := by
      rw [cayleyM_base hn]
      refine funext (Fin.lastCases (by simp [Matrix.mulVec_single, blkU]) fun a ↦ by
        simp [Matrix.mulVec_single, blkU, Fin.val_castSucc, Fin.is_lt, Fin.castSucc_ne_last])
    have hv : (cayleySp hn U).val *ᵥ baseLift n = baseLift n := by
      change (cayleyM n * blkU U.val * cayleyM n) *ᵥ baseLift n = baseLift n
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hB,
        Matrix.mulVec_mulVec, cayleyM_sq hn, Matrix.one_mulVec]
    have hl := (isLift_b hn).smul (cayleySp hn U); rw [← coeInterior_smul, hv] at hl
    exact hl.eq_point (isLift_b hn)
  · have hv : (cayleySp hn U).val *ᵥ w = vecScale (verticalGeodesicLift n d) (lam * xM) := by
      change (cayleyM n * blkU U.val * cayleyM n) *ᵥ w = _
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hBu, mulVec_vecScale,
        hCvt, vecScale_mul]
    have hl := hw_lift.smul (cayleySp hn U); rw [← coeInterior_smul, hv] at hl
    exact hl.eq_point ((isLift_verticalGeodesic hn d).vecScale (mul_ne_zero hlam hx_ne))

/-- Two-point homogeneity on $\mathbf{H}_{\mathbb{H}}^n$ (canonical form, $n \ge 1$):
for any $p, q \in \mathbf{H}_{\mathbb{H}}^n$, there exists $g \in \mathrm{Sp}(n, 1)$ mapping
$p \mapsto p_0$ and $q \mapsto \gamma(\rho(p, q))$. -/
theorem exists_sp_smul_eq_pair_space {n : ℕ} (hn : 1 ≤ n) (p q : Space n) :
    ∃ g : Sp n, g • p = basePoint hn ∧ g • q = verticalGeodesic hn (bergmanDist hn p q) := by
  obtain ⟨g₁, hg₁⟩ := exists_sp_smul_eq_space hn p
  obtain ⟨k, hkb, hkq⟩ := cayley_pair_base_geodesic hn (g₁ • q)
  exact ⟨k * g₁, by rw [mul_smul, hg₁, hkb], by rw [mul_smul, hkq, ← hg₁, bergmanDist_smul]⟩

/-- Two-point homogeneity on $\mathbf{H}_{\mathbb{H}}^n$ ($n \ge 1$):
any two pairs in $\mathbf{H}_{\mathbb{H}}^n$ at equal Bergman distance lie in the same
$\mathrm{Sp}(n, 1)$-orbit. -/
theorem exists_sp_smul_pair_space_eq {n : ℕ} (hn : 1 ≤ n) {p₁ q₁ p₂ q₂ : Space n}
    (hd : bergmanDist hn p₁ q₁ = bergmanDist hn p₂ q₂) :
    ∃ g : Sp n, g • p₁ = p₂ ∧ g • q₁ = q₂ := by
  obtain ⟨g₁, hg₁p, hg₁q⟩ := exists_sp_smul_eq_pair_space hn p₁ q₁
  obtain ⟨g₂, hg₂p, hg₂q⟩ := exists_sp_smul_eq_pair_space hn p₂ q₂
  exact ⟨g₂⁻¹ * g₁, by rw [mul_smul, hg₁p, ← hg₂p, inv_smul_smul],
    by rw [mul_smul, hg₁q, hd, ← hg₂q, inv_smul_smul]⟩

end Transitivity

end QuaternionicHyperbolic

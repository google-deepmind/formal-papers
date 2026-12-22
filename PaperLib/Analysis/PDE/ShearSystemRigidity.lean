/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.FirstOrderRigidity

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Coupled First-Order Linear PDE Rigidity with Shear Coupling on `(W^{1,2}_0(Ω))^{2+r}`

Proves `ParametricSurface.firstOrderSystemWithShear_eq_zero_of_w1p0`: on a bounded open domain
$\Omega \subset \mathbb{R}^2$, if
$u = (u_0, u_1, u_2, \dots, u_{1+r}) \in (W^{1,2}_0(\Omega))^{2+r}$
satisfies
$$
  \partial_0 u_0 = \sum_j A_{0,j} u_j, \qquad
  \partial_1 u_1 = \sum_j B_{1,j} u_j, \qquad
  \partial_0 u_1 + \partial_1 u_0 = \sum_j C_j u_j
$$
with $C^1$ coefficients $A_0, B_1, C$ on an open neighborhood $V \supseteq \overline{\Omega}$,
together with $\partial_\alpha u_{2+k} = \sum_j D_{\alpha,k,j} u_j$ ($\alpha \in \{0, 1\}$,
$0 \le k < r$) with bounded measurable coefficients $D$, then $u = 0$.

## Main declarations

* `ParametricSurface.firstOrderSystemWithShear_eq_zero_of_w1p0`.

## References

* Trung Hieu Giang, *Existence and uniqueness results for a nonlinear Budiansky-Sanders shell
  model*, arXiv:2411.17405 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv Matrix NNReal
open scoped TestFunction Topology

namespace ParametricSurface

open TauCeti.PDE
open PaperLib.Analysis.EllipticBoundarySystems

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section FirstOrderSystemWithShear

variable {Ω : Opens ℝ²}

private def shearToIdx {r : ℕ} (j : Fin (3 + r)) : Fin (2 + r) :=
  ⟨if (j : ℕ) < 2 then (j : ℕ) else (j : ℕ) - 1, by have := j.isLt; split_ifs <;> omega⟩

private def shearOfIdx {r : ℕ} (m : Fin (2 + r)) : Fin (3 + r) :=
  ⟨if (m : ℕ) < 2 then (m : ℕ) else (m : ℕ) + 1, by have := m.isLt; split_ifs <;> omega⟩

private lemma shearOfIdx_ne2 {r : ℕ} (m : Fin (2 + r)) : (shearOfIdx m : ℕ) ≠ 2 := by
  dsimp only [shearOfIdx]; split_ifs <;> omega

private lemma shearOfIdx_toIdx {r : ℕ} {j : Fin (3 + r)} (hj2 : (j : ℕ) ≠ 2) :
    shearOfIdx (shearToIdx j) = j := by
  ext; dsimp only [shearToIdx, shearOfIdx]; split_ifs <;> omega

private lemma shearToIdx_ofIdx {r : ℕ} (m : Fin (2 + r)) : shearToIdx (shearOfIdx m) = m := by
  ext; dsimp only [shearToIdx, shearOfIdx]; split_ifs <;> omega

private def shearExtZ {B : Opens ℝ²} {r : ℕ} (U : Fin (2 + r) → W1p0 volume B 2)
    (W0 : W1p0 volume B 2) (i : Fin (3 + r)) : W1p0 volume B 2 :=
  if h0 : (i : ℕ) = 0 then U 0
  else if h1 : (i : ℕ) = 1 then U 1
  else if h2 : (i : ℕ) = 2 then W0
  else U ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

private lemma shearExtZ_ofIdx {B : Opens ℝ²} {r : ℕ} (U : Fin (2 + r) → W1p0 volume B 2)
    (W0 : W1p0 volume B 2) (m : Fin (2 + r)) : shearExtZ U W0 (shearOfIdx m) = U m := by
  by_cases hm0 : (m : ℕ) = 0
  · have hidx : shearOfIdx m = 0 := by
      ext; dsimp only [shearOfIdx]; simp [hm0]
    rw [hidx]; dsimp only [shearExtZ]; simp only [Fin.val_zero, ↓reduceDIte]
    exact congrArg U (Fin.ext hm0.symm)
  · by_cases hm1 : (m : ℕ) = 1
    · have hidx : shearOfIdx m = ⟨1, by omega⟩ := by
        ext; dsimp only [shearOfIdx]; split_ifs <;> omega
      rw [hidx]; dsimp only [shearExtZ]
      have h10 : ¬((1 : ℕ) = 0) := by omega
      simp only [h10, ↓reduceDIte]
      exact congrArg U (Fin.ext (by
        have h1lt : 1 < 2 + r := by omega
        simp [hm1, Nat.mod_eq_of_lt h1lt]))
    · have hidx : shearOfIdx m = ⟨(m : ℕ) + 1, by omega⟩ := by
        ext; dsimp only [shearOfIdx]; split_ifs <;> omega
      rw [hidx]; dsimp only [shearExtZ]
      have hne0 : ¬((m : ℕ) + 1 = 0) := by omega
      have hne1 : ¬((m : ℕ) + 1 = 1) := by omega
      have hne2 : ¬((m : ℕ) + 1 = 2) := by omega
      simp only [hne0, hne1, hne2, ↓reduceDIte]
      exact congrArg U (Fin.ext (by simp))

private lemma shearExtZ_two {B : Opens ℝ²} {r : ℕ} (U : Fin (2 + r) → W1p0 volume B 2)
    (W0 : W1p0 volume B 2) : shearExtZ U W0 ⟨2, by omega⟩ = W0 := by
  dsimp only [shearExtZ]; norm_num

private lemma shearExtZ_toIdx {B : Opens ℝ²} {r : ℕ} (U : Fin (2 + r) → W1p0 volume B 2)
    (W0 : W1p0 volume B 2) {j : Fin (3 + r)} (hj2 : (j : ℕ) ≠ 2) :
    shearExtZ U W0 j = U (shearToIdx j) :=
  (congrArg (shearExtZ U W0) (shearOfIdx_toIdx hj2).symm).trans (shearExtZ_ofIdx U W0 _)

private lemma shearSumReindex {B : Opens ℝ²} {r : ℕ}
    (g : Fin (2 + r) → Lp ℝ 2 (volume.restrict (B : Set ℝ²))) :
    (∑ j : Fin (3 + r), if (j : ℕ) = 2 then 0 else g (shearToIdx j)) = ∑ m : Fin (2 + r), g m := by
  trans (∑ j ∈ Finset.univ.filter (fun j : Fin (3 + r) ↦ (j : ℕ) ≠ 2), g (shearToIdx j))
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : (j : ℕ) = 2 <;> simp [hj]
  · refine Finset.sum_nbij' shearToIdx shearOfIdx (fun _ _ ↦ Finset.mem_univ _)
      (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, shearOfIdx_ne2 m⟩)
      (fun _ hj ↦ shearOfIdx_toIdx (Finset.mem_filter.mp hj).2)
      (fun m _ ↦ shearToIdx_ofIdx m) (fun _ _ ↦ rfl)

private def shearRow2Coeff {r : ℕ} (A₀ B₁ : Fin (2 + r) → ℝ² → ℝ)
    (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ) (s : Fin (2 + r)) (y : ℝ²) : ℝ :=
  fderiv ℝ (A₀ s) y (EuclideanSpace.single 1 1) + A₀ 1 y * B₁ s y +
    ∑ k : Fin r, A₀ ⟨2 + (k : ℕ), by omega⟩ y * D 1 k s y

private def shearExtM (Ω : Opens ℝ²) {r : ℕ} (A₀ B₁ C : Fin (2 + r) → ℝ² → ℝ)
    (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ) (i j : Fin (3 + r)) (x : ℝ²) : ℝ :=
  if h0 : (i : ℕ) = 0 then
    if (j : ℕ) = 2 then 0 else (Ω : Set ℝ²).indicator (A₀ (shearToIdx j)) x
  else if h1 : (i : ℕ) = 1 then
    if (j : ℕ) = 2 then -1 else (Ω : Set ℝ²).indicator (C (shearToIdx j)) x
  else if h2 : (i : ℕ) = 2 then
    if (j : ℕ) = 2 then (Ω : Set ℝ²).indicator (A₀ 0) x
    else (Ω : Set ℝ²).indicator (shearRow2Coeff A₀ B₁ D (shearToIdx j)) x
  else
    let k : Fin r := ⟨(i : ℕ) - 3, by have := i.isLt; omega⟩
    if (j : ℕ) = 2 then 0 else (Ω : Set ℝ²).indicator (D 0 k (shearToIdx j)) x

private lemma hpde_Z_row0 {Ω B : Opens ℝ²} {r : ℕ}
    (A₀ B₁ C : Fin (2 + r) → ℝ² → ℝ) (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (shearExtM Ω A₀ B₁ C D i j)
      (volume.restrict (B : Set ℝ²)))
    {M_all : ℝ} (hM_all_nonneg : 0 ≤ M_all)
    (hM_bound : ∀ i j, ∀ᵐ x ∂volume.restrict (B : Set ℝ²), |shearExtM Ω A₀ B₁ C D i j x| ≤ M_all)
    (U PA₀ : Fin (2 + r) → W1p0 volume B 2) (W0 : W1p0 volume B 2)
    (hPA₀_val : ∀ j, W1p.value (PA₀ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (A₀ j) x * W1p.value (U j : W1p volume B 2) x)
    (hU0_pde : w1pPartialDerivL 0 (U 0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PA₀ j : W1p volume B 2))
    {i : Fin (3 + r)} (hi0 : (i : ℕ) = 0) :
    w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2) =
      ∑ j : Fin (3 + r),
        lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
          (W1p.value (shearExtZ U W0 j : W1p volume B 2)) := by
  have hZi : shearExtZ U W0 i = U 0 := by simp only [shearExtZ, hi0, ↓reduceDIte]
  have hL : w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2) =
      ∑ j : Fin (3 + r), if (j : ℕ) = 2 then 0 else
        W1p.value (PA₀ (shearToIdx j) : W1p volume B 2) :=
    (congrArg (fun w : W1p0 volume B 2 ↦ w1pPartialDerivL 0 (w : W1p volume B 2)) hZi).trans
      (hU0_pde.trans (shearSumReindex (fun m ↦ W1p.value (PA₀ m : W1p volume B 2))).symm)
  refine hL.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  by_cases hj2 : (j : ℕ) = 2
  · simp only [hj2, ↓reduceIte]
    apply Lp.ext
    filter_upwards [lpMulBound_apply_ae (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg
        (hM_bound i j) (W1p.value (shearExtZ U W0 j : W1p volume B 2)),
      Lp.coeFn_zero ℝ 2 (volume.restrict (B : Set ℝ²))] with x hx hz
    have hM0 : shearExtM Ω A₀ B₁ C D i j x = 0 := by
      dsimp only [shearExtM]; simp only [hi0, hj2, ↓reduceDIte, ↓reduceIte]
    have hR0 : lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
        (W1p.value (shearExtZ U W0 j : W1p volume B 2)) x = 0 :=
      hx.trans (by rw [hM0, zero_mul])
    exact hz.trans hR0.symm
  · simp only [hj2, ↓reduceIte]
    have hZj := shearExtZ_toIdx U W0 hj2
    apply Lp.ext
    filter_upwards [lpMulBound_apply_ae (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg
        (hM_bound i j) (W1p.value (shearExtZ U W0 j : W1p volume B 2)),
      hPA₀_val (shearToIdx j)] with x hx1 hx2
    have hM_eq : shearExtM Ω A₀ B₁ C D i j x = (Ω : Set ℝ²).indicator (A₀ (shearToIdx j)) x := by
      dsimp only [shearExtM]; simp only [hi0, hj2, ↓reduceDIte, ↓reduceIte]
    refine hx2.trans (Eq.symm (hx1.trans ?_))
    rw [hM_eq, hZj]

private lemma hpde_Z_row1 {Ω B : Opens ℝ²} {r : ℕ}
    (A₀ B₁ C : Fin (2 + r) → ℝ² → ℝ) (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (shearExtM Ω A₀ B₁ C D i j)
      (volume.restrict (B : Set ℝ²)))
    {M_all : ℝ} (hM_all_nonneg : 0 ≤ M_all)
    (hM_bound : ∀ i j, ∀ᵐ x ∂volume.restrict (B : Set ℝ²), |shearExtM Ω A₀ B₁ C D i j x| ≤ M_all)
    (U PC : Fin (2 + r) → W1p0 volume B 2) (W0 : W1p0 volume B 2)
    (hPC_val : ∀ j, W1p.value (PC j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (C j) x * W1p.value (U j : W1p volume B 2) x)
    (hU01_pde : w1pPartialDerivL 0 (U 1 : W1p volume B 2) +
      w1pPartialDerivL 1 (U 0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PC j : W1p volume B 2))
    (hW0_val_in : w1pPartialDerivL 1 (U 0 : W1p volume B 2) = W1p.value (W0 : W1p volume B 2))
    {i : Fin (3 + r)} (hi1 : (i : ℕ) = 1) :
    w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2) =
      ∑ j : Fin (3 + r),
        lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
          (W1p.value (shearExtZ U W0 j : W1p volume B 2)) := by
  have hZi : shearExtZ U W0 i = U 1 := by simp only [shearExtZ, hi1, ↓reduceDIte]; norm_num
  have hj2_mem : (⟨2, by omega⟩ : Fin (3 + r)) ∈ Finset.univ := Finset.mem_univ _
  have hL : w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2) =
      -W1p.value (W0 : W1p volume B 2) +
        ∑ j : Fin (3 + r), if (j : ℕ) = 2 then 0 else
          W1p.value (PC (shearToIdx j) : W1p volume B 2) := by
    calc w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2)
        = w1pPartialDerivL 0 (U 1 : W1p volume B 2) :=
            congrArg (fun w : W1p0 volume B 2 ↦ w1pPartialDerivL 0 (w : W1p volume B 2)) hZi
      _ = (∑ m : Fin (2 + r), W1p.value (PC m : W1p volume B 2)) -
            w1pPartialDerivL 1 (U 0 : W1p volume B 2) := eq_sub_of_add_eq hU01_pde
      _ = -W1p.value (W0 : W1p volume B 2) +
            ∑ j : Fin (3 + r), if (j : ℕ) = 2 then 0 else
              W1p.value (PC (shearToIdx j) : W1p volume B 2) :=
            (sub_eq_neg_add _ _).trans (congr_arg₂ (· + ·)
              (congrArg Neg.neg hW0_val_in)
              (shearSumReindex (fun m ↦ W1p.value (PC m : W1p volume B 2))).symm)
  have hterm2 : lpMulBound (shearExtM Ω A₀ B₁ C D i ⟨2, by omega⟩) (hM_meas i _) hM_all_nonneg
      (hM_bound i _) (W1p.value (shearExtZ U W0 ⟨2, by omega⟩ : W1p volume B 2)) =
      -W1p.value (W0 : W1p volume B 2) := by
    apply Lp.ext
    filter_upwards [lpMulBound_apply_ae (shearExtM Ω A₀ B₁ C D i ⟨2, by omega⟩) (hM_meas i _)
        hM_all_nonneg (hM_bound i _)
        (W1p.value (shearExtZ U W0 ⟨2, by omega⟩ : W1p volume B 2)),
      Lp.coeFn_neg (W1p.value (W0 : W1p volume B 2))] with x hx1 hx2
    have hM_eq : shearExtM Ω A₀ B₁ C D i ⟨2, by omega⟩ x = -1 := by
      dsimp only [shearExtM]; simp only [hi1, ↓reduceDIte]; norm_num
    refine (hx1.trans ?_).trans hx2.symm
    rw [hM_eq, shearExtZ_two, neg_one_mul]; rfl
  have hR : (∑ j : Fin (3 + r),
      lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
        (W1p.value (shearExtZ U W0 j : W1p volume B 2))) =
      -W1p.value (W0 : W1p volume B 2) +
        ∑ j : Fin (3 + r), if (j : ℕ) = 2 then 0 else
          lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
            (W1p.value (shearExtZ U W0 j : W1p volume B 2)) := by
    rw [← Finset.add_sum_erase Finset.univ _ hj2_mem, hterm2]
    congr 1
    rw [← Finset.sum_erase_add Finset.univ
      (fun j : Fin (3 + r) ↦ if (j : ℕ) = 2 then 0 else
        lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
          (W1p.value (shearExtZ U W0 j : W1p volume B 2))) hj2_mem]
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : (j : ℕ) ≠ 2 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    simp only [hj2, ↓reduceIte]
  refine hL.trans ((congrArg (-W1p.value (W0 : W1p volume B 2) + ·)
    (Finset.sum_congr rfl fun j _ ↦ ?_)).trans hR.symm)
  by_cases hj2 : (j : ℕ) = 2
  · simp only [hj2, ↓reduceIte]
  · simp only [hj2, ↓reduceIte]
    have hZj := shearExtZ_toIdx U W0 hj2
    apply Lp.ext
    filter_upwards [lpMulBound_apply_ae (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg
        (hM_bound i j) (W1p.value (shearExtZ U W0 j : W1p volume B 2)),
      hPC_val (shearToIdx j)] with x hx1 hx2
    have hM_eq : shearExtM Ω A₀ B₁ C D i j x = (Ω : Set ℝ²).indicator (C (shearToIdx j)) x := by
      dsimp only [shearExtM]; simp only [hi1, hj2, ↓reduceDIte, ↓reduceIte]; norm_num
    have hZ_val : W1p.value (shearExtZ U W0 j : W1p volume B 2) x =
        W1p.value (U (shearToIdx j) : W1p volume B 2) x :=
      congrArg (fun w : W1p0 volume B 2 ↦ W1p.value (w : W1p volume B 2) x) hZj
    exact hx2.trans ((hx1.trans (congr_arg₂ (· * ·) hM_eq hZ_val)).symm)

private lemma row2_algebra_id {r : ℕ} (a df b1 : Fin (2 + r) → ℝ)
    (d1 : Fin r → Fin (2 + r) → ℝ) (u : Fin (2 + r) → ℝ) (w0 : ℝ) :
    (df 0 * u 0 + a 0 * w0) +
      (df 1 * u 1 + a 1 * ∑ s : Fin (2 + r), b1 s * u s) +
      ∑ k : Fin r, (df ⟨2 + (k : ℕ), by omega⟩ * u ⟨2 + (k : ℕ), by omega⟩ +
        a ⟨2 + (k : ℕ), by omega⟩ * ∑ s : Fin (2 + r), d1 k s * u s) =
    a 0 * w0 + ∑ s : Fin (2 + r),
      (df s + a 1 * b1 s + ∑ k : Fin r, a ⟨2 + (k : ℕ), by omega⟩ * d1 k s) * u s := by
  simp only [add_mul, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hca0 : Fin.castAdd r (0 : Fin 2) = 0 := rfl
  have hca1 : Fin.castAdd r (1 : Fin 2) = (1 : Fin (2 + r)) :=
    Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
  have hsplit : (∑ s : Fin (2 + r), df s * u s) =
      df 0 * u 0 + df 1 * u 1 +
        ∑ k : Fin r, df ⟨2 + (k : ℕ), by omega⟩ * u ⟨2 + (k : ℕ), by omega⟩ := by
    rw [Fin.sum_univ_add (a := 2) (b := r), Fin.sum_univ_two]
    simp only [hca0, hca1]; rfl
  have hb1 : (∑ s : Fin (2 + r), a 1 * (b1 s * u s)) =
      ∑ s : Fin (2 + r), a 1 * b1 s * u s :=
    Finset.sum_congr rfl fun s _ ↦ (mul_assoc _ _ _).symm
  have hlast : (∑ s : Fin (2 + r), ∑ k : Fin r, a ⟨2 + (k : ℕ), by omega⟩ * (d1 k s * u s)) =
      ∑ s : Fin (2 + r), (∑ k : Fin r, a ⟨2 + (k : ℕ), by omega⟩ * d1 k s) * u s :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
  rw [hsplit, hb1, hlast]
  ring

private lemma hpde_Z_row2 {Ω B : Opens ℝ²} {r : ℕ}
    (A₀ B₁ C : Fin (2 + r) → ℝ² → ℝ) (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hD_meas : ∀ α k j, AEStronglyMeasurable (D α k j) (volume.restrict (Ω : Set ℝ²)))
    {MD : ℝ} (hMD : 0 ≤ MD)
    (hDM : ∀ α k j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |D α k j x| ≤ MD)
    (hM_meas : ∀ i j, AEStronglyMeasurable (shearExtM Ω A₀ B₁ C D i j)
      (volume.restrict (B : Set ℝ²)))
    {M_all : ℝ} (hM_all_nonneg : 0 ≤ M_all)
    (hM_bound : ∀ i j, ∀ᵐ x ∂volume.restrict (B : Set ℝ²), |shearExtM Ω A₀ B₁ C D i j x| ≤ M_all)
    (u : Fin (2 + r) → W1p0 volume Ω 2) (U PA₀ PB₁ : Fin (2 + r) → W1p0 volume B 2)
    (W0 : W1p0 volume B 2)
    (hU_val_ae : ∀ j, W1p.value (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (W1p.value (u j : W1p volume Ω 2)))
    (hU_deriv_ae : ∀ α j, w1pPartialDerivL α (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (w1pPartialDerivL α (u j : W1p volume Ω 2)))
    (hPA₀_deriv : ∀ j, w1pPartialDerivL 1 (PA₀ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ j) y (EuclideanSpace.single 1 1)) x *
          W1p.value (U j : W1p volume B 2) x +
        (Ω : Set ℝ²).indicator (A₀ j) x * w1pPartialDerivL 1 (U j : W1p volume B 2) x)
    (hPB₁_val : ∀ j, W1p.value (PB₁ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (B₁ j) x * W1p.value (U j : W1p volume B 2) x)
    (hU1_pde : w1pPartialDerivL 1 (U 1 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PB₁ j : W1p volume B 2))
    (heqD : ∀ (α : Fin 2) (k : Fin r),
      w1pPartialDerivL α (u (Fin.natAdd 2 k) : W1p volume Ω 2) =
        ∑ j : Fin (2 + r),
          lpMulBound (D α k j) (hD_meas α k j) hMD (hDM α k j)
            (W1p.value (u j : W1p volume Ω 2)))
    (hW0_val_in : w1pPartialDerivL 1 (U 0 : W1p volume B 2) = W1p.value (W0 : W1p volume B 2))
    (hW0_deriv0_in : w1pPartialDerivL 0 (W0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), w1pPartialDerivL 1 (PA₀ j : W1p volume B 2))
    {i : Fin (3 + r)} (hi2 : (i : ℕ) = 2) :
    w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2) =
      ∑ j : Fin (3 + r),
        lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
          (W1p.value (shearExtZ U W0 j : W1p volume B 2)) := by
  have ae_imp_of_ae_Ω {P : ℝ² → Prop} (hP : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), P x) :
      ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∈ (Ω : Set ℝ²) → P x :=
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hP).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hZi : shearExtZ U W0 i = W0 := by simp only [shearExtZ, hi2, ↓reduceDIte]; norm_num
  have hL0 : w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2) =
      ∑ m : Fin (2 + r), w1pPartialDerivL 1 (PA₀ m : W1p volume B 2) :=
    (congrArg (fun w : W1p0 volume B 2 ↦ w1pPartialDerivL 0 (w : W1p volume B 2)) hZi).trans
      hW0_deriv0_in
  refine hL0.trans ?_
  apply Lp.ext
  have hsum_L := Lp.coeFn_fun_finsetSum Finset.univ
    (fun m : Fin (2 + r) ↦ w1pPartialDerivL 1 (PA₀ m : W1p volume B 2))
  have hsum_R := Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin (3 + r) ↦
      lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
        (W1p.value (shearExtZ U W0 j : W1p volume B 2)))
  filter_upwards [hsum_L, hsum_R,
    ae_all_iff.2 hPA₀_deriv,
    ae_all_iff.2 fun j : Fin (3 + r) ↦
      lpMulBound_apply_ae (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
        (W1p.value (shearExtZ U W0 j : W1p volume B 2)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun s : Fin (2 + r) ↦ W1p.value (PB₁ s : W1p volume B 2)),
    ae_all_iff.2 hPB₁_val,
    ae_all_iff.2 fun k : Fin r ↦ hU_deriv_ae 1 ⟨2 + (k : ℕ), by omega⟩,
    ae_all_iff.2 fun k : Fin r ↦ ae_imp_of_ae_Ω
      (Lp.coeFn_fun_finsetSum Finset.univ (fun s : Fin (2 + r) ↦
        lpMulBound (D 1 k s) (hD_meas 1 k s) hMD (hDM 1 k s)
          (W1p.value (u s : W1p volume Ω 2)))),
    ae_all_iff.2 fun k : Fin r ↦ ae_all_iff.2 fun s : Fin (2 + r) ↦
      ae_imp_of_ae_Ω
        (lpMulBound_apply_ae (D 1 k s) (hD_meas 1 k s) hMD (hDM 1 k s)
          (W1p.value (u s : W1p volume Ω 2))),
    ae_all_iff.2 hU_val_ae]
    with x hL hR hderivA hmulZ hsumB hvalB hextD1 hsumD1 hmulD1 hcoeU
  have hU1_x : w1pPartialDerivL 1 (U 1 : W1p volume B 2) x =
      ∑ s : Fin (2 + r), (Ω : Set ℝ²).indicator (B₁ s) x * W1p.value (U s : W1p volume B 2) x := by
    have h1 := congrArg (fun f : Lp ℝ 2 (volume.restrict (B : Set ℝ²)) ↦ f x) hU1_pde
    rw [h1, hsumB]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hvalB s]
  have hUk_x (k : Fin r) :
      w1pPartialDerivL 1 (U ⟨2 + (k : ℕ), by omega⟩ : W1p volume B 2) x =
      ∑ s : Fin (2 + r),
        (Ω : Set ℝ²).indicator (D 1 k s) x * W1p.value (U s : W1p volume B 2) x := by
    refine (hextD1 k).trans ?_
    by_cases hxΩ : x ∈ (Ω : Set ℝ²)
    · have heq1k_x : w1pPartialDerivL 1 (u ⟨2 + (k : ℕ), by omega⟩ : W1p volume Ω 2) x =
          ∑ j : Fin (2 + r),
            lpMulBound (D 1 k j) (hD_meas 1 k j) hMD (hDM 1 k j)
              (W1p.value (u j : W1p volume Ω 2)) x :=
        (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) ↦ f x) (heqD 1 k)).trans
          (hsumD1 k hxΩ)
      refine (indicator_of_mem hxΩ _).trans (heq1k_x.trans (Finset.sum_congr rfl fun s _ ↦ ?_))
      have hu_s : W1p.value (u s : W1p volume Ω 2) x = W1p.value (U s : W1p volume B 2) x :=
        (indicator_of_mem hxΩ _).symm.trans (hcoeU s).symm
      exact (hmulD1 k s hxΩ).trans (congr_arg₂ (· * ·) (indicator_of_mem hxΩ _).symm hu_s)
    · rw [indicator_of_notMem hxΩ]
      symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [indicator_of_notMem hxΩ, zero_mul]
  have hW0_x : w1pPartialDerivL 1 (U 0 : W1p volume B 2) x = W1p.value (W0 : W1p volume B 2) x :=
    congrArg (fun f : Lp ℝ 2 (volume.restrict (B : Set ℝ²)) ↦ f x) hW0_val_in
  let uVal : Fin (2 + r) → ℝ := fun s ↦ W1p.value (U s : W1p volume B 2) x
  let uDeriv : Fin (2 + r) → ℝ := fun s ↦ w1pPartialDerivL 1 (U s : W1p volume B 2) x
  have hLHS_x : (∑ m : Fin (2 + r), w1pPartialDerivL 1 (PA₀ m : W1p volume B 2) x) =
      (Ω : Set ℝ²).indicator (A₀ 0) x * W1p.value (W0 : W1p volume B 2) x +
        ∑ s : Fin (2 + r), (Ω : Set ℝ²).indicator (shearRow2Coeff A₀ B₁ D s) x * uVal s := by
    have h1 : (∑ m : Fin (2 + r), w1pPartialDerivL 1 (PA₀ m : W1p volume B 2) x) =
        ∑ m : Fin (2 + r),
          ((Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ m) y (EuclideanSpace.single 1 1)) x *
              uVal m +
            (Ω : Set ℝ²).indicator (A₀ m) x * uDeriv m) :=
      Finset.sum_congr rfl fun m _ ↦ hderivA m
    refine h1.trans ?_
    have hca0 : Fin.castAdd r (0 : Fin 2) = 0 := rfl
    have hca1 : Fin.castAdd r (1 : Fin 2) = (1 : Fin (2 + r)) :=
      Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    rw [Fin.sum_univ_add (a := 2) (b := r), Fin.sum_univ_two]
    simp only [hca0, hca1]
    have hterm0 : (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ 0) y (EuclideanSpace.single 1 1)) x *
        uVal 0 + (Ω : Set ℝ²).indicator (A₀ 0) x * uDeriv 0 =
        (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ 0) y (EuclideanSpace.single 1 1)) x *
          uVal 0 + (Ω : Set ℝ²).indicator (A₀ 0) x * W1p.value (W0 : W1p volume B 2) x :=
      congrArg (_ + ·) (congrArg (_ * ·) hW0_x)
    have hterm1 : (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ 1) y (EuclideanSpace.single 1 1)) x *
        uVal 1 + (Ω : Set ℝ²).indicator (A₀ 1) x * uDeriv 1 =
        (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ 1) y (EuclideanSpace.single 1 1)) x *
          uVal 1 + (Ω : Set ℝ²).indicator (A₀ 1) x *
            ∑ s : Fin (2 + r), (Ω : Set ℝ²).indicator (B₁ s) x * uVal s :=
      congrArg (_ + ·) (congrArg (_ * ·) hU1_x)
    have hsumk : (∑ k : Fin r,
        ((Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ ⟨2 + (k : ℕ), by omega⟩) y
            (EuclideanSpace.single 1 1)) x * uVal ⟨2 + (k : ℕ), by omega⟩ +
          (Ω : Set ℝ²).indicator (A₀ ⟨2 + (k : ℕ), by omega⟩) x *
            uDeriv ⟨2 + (k : ℕ), by omega⟩)) =
        ∑ k : Fin r,
          ((Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ ⟨2 + (k : ℕ), by omega⟩) y
              (EuclideanSpace.single 1 1)) x * uVal ⟨2 + (k : ℕ), by omega⟩ +
            (Ω : Set ℝ²).indicator (A₀ ⟨2 + (k : ℕ), by omega⟩) x *
              ∑ s : Fin (2 + r), (Ω : Set ℝ²).indicator (D 1 k s) x * uVal s) :=
      Finset.sum_congr rfl fun k _ ↦
        congrArg (_ + ·) (congrArg (_ * ·) (hUk_x k))
    refine (congr_arg₂ (· + ·) (congr_arg₂ (· + ·) hterm0 hterm1) hsumk).trans ?_
    dsimp only [shearRow2Coeff, uVal]
    by_cases hxΩ : x ∈ (Ω : Set ℝ²)
    · simp only [indicator_of_mem hxΩ]
      exact row2_algebra_id (fun s ↦ A₀ s x)
        (fun s ↦ fderiv ℝ (A₀ s) x (EuclideanSpace.single 1 1))
        (fun s ↦ B₁ s x) (fun k s ↦ D 1 k s x)
        (fun s ↦ W1p.value (U s : W1p volume B 2) x) (W1p.value (W0 : W1p volume B 2) x)
    · simp only [indicator_of_notMem hxΩ, zero_mul, add_zero, Finset.sum_const_zero]
  let idx2 : Fin (3 + r) := ⟨2, by omega⟩
  let termR : Fin (3 + r) → ℝ := fun j ↦
    shearExtM Ω A₀ B₁ C D i j x * W1p.value (shearExtZ U W0 j : W1p volume B 2) x
  have hRHS_x : (∑ j : Fin (3 + r),
      lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
        (W1p.value (shearExtZ U W0 j : W1p volume B 2)) x) =
      (Ω : Set ℝ²).indicator (A₀ 0) x * W1p.value (W0 : W1p volume B 2) x +
        ∑ s : Fin (2 + r), (Ω : Set ℝ²).indicator (shearRow2Coeff A₀ B₁ D s) x * uVal s := by
    have h1 : (∑ j : Fin (3 + r),
        lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
          (W1p.value (shearExtZ U W0 j : W1p volume B 2)) x) = ∑ j : Fin (3 + r), termR j :=
      Finset.sum_congr rfl fun j _ ↦ hmulZ j
    refine h1.trans ?_
    rw [← Finset.add_sum_erase Finset.univ termR (Finset.mem_univ idx2)]
    have hRHS2 : termR idx2 =
        (Ω : Set ℝ²).indicator (A₀ 0) x * W1p.value (W0 : W1p volume B 2) x := by
      have hM2 : shearExtM Ω A₀ B₁ C D i idx2 x = (Ω : Set ℝ²).indicator (A₀ 0) x := by
        dsimp only [shearExtM, idx2]; simp only [hi2, ↓reduceDIte, ↓reduceIte]; norm_num
      have hZ2 : shearExtZ U W0 idx2 = W0 := shearExtZ_two U W0
      dsimp only [termR]
      exact congr_arg₂ (· * ·) hM2
        (congrArg (fun w : W1p0 volume B 2 ↦ W1p.value (w : W1p volume B 2) x) hZ2)
    rw [hRHS2]
    congr 1
    have herase_eq : (Finset.univ : Finset (Fin (3 + r))).erase idx2 =
        Finset.univ.filter (fun j : Fin (3 + r) ↦ (j : ℕ) ≠ 2) := by
      ext j; simp [Fin.ext_iff, idx2]
    rw [herase_eq]
    refine Finset.sum_nbij' shearToIdx shearOfIdx (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_ ?_
    · intro s _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, shearOfIdx_ne2 s⟩
    · intro j hj
      exact shearOfIdx_toIdx (Finset.mem_filter.mp hj).2
    · intro s _; exact shearToIdx_ofIdx s
    · intro j hj
      have hj2 : (j : ℕ) ≠ 2 := (Finset.mem_filter.mp hj).2
      have hM_eq : shearExtM Ω A₀ B₁ C D i j x =
          (Ω : Set ℝ²).indicator (shearRow2Coeff A₀ B₁ D (shearToIdx j)) x := by
        dsimp only [shearExtM]; simp only [hi2, hj2, ↓reduceDIte, ↓reduceIte]; norm_num
      have hZj : shearExtZ U W0 j = U (shearToIdx j) := shearExtZ_toIdx U W0 hj2
      dsimp only [termR, uVal]
      exact congr_arg₂ (· * ·) hM_eq
        (congrArg (fun w : W1p0 volume B 2 ↦ W1p.value (w : W1p volume B 2) x) hZj)
  exact hL.trans (hLHS_x.trans (hRHS_x.symm.trans hR.symm))

private lemma shearExtM_rowRest_val {Ω : Opens ℝ²} {r : ℕ}
    (A₀ B₁ C : Fin (2 + r) → ℝ² → ℝ) (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    {i : Fin (3 + r)} (hi0 : (i : ℕ) ≠ 0) (hi1 : (i : ℕ) ≠ 1) (hi2 : (i : ℕ) ≠ 2)
    (j : Fin (3 + r)) (x : ℝ²) :
    shearExtM Ω A₀ B₁ C D i j x =
      if (j : ℕ) = 2 then 0 else
        (Ω : Set ℝ²).indicator (D 0 ⟨(i : ℕ) - 3, by have := i.isLt; omega⟩ (shearToIdx j)) x := by
  dsimp only [shearExtM]
  simp only [hi0, hi1, hi2, ↓reduceDIte]

private lemma hpde_Z_rowRest {Ω B : Opens ℝ²} {r : ℕ}
    (A₀ B₁ C : Fin (2 + r) → ℝ² → ℝ) (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hD_meas : ∀ α k j, AEStronglyMeasurable (D α k j) (volume.restrict (Ω : Set ℝ²)))
    {MD : ℝ} (hMD : 0 ≤ MD)
    (hDM : ∀ α k j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |D α k j x| ≤ MD)
    (hM_meas : ∀ i j, AEStronglyMeasurable (shearExtM Ω A₀ B₁ C D i j)
      (volume.restrict (B : Set ℝ²)))
    {M_all : ℝ} (hM_all_nonneg : 0 ≤ M_all)
    (hM_bound : ∀ i j, ∀ᵐ x ∂volume.restrict (B : Set ℝ²), |shearExtM Ω A₀ B₁ C D i j x| ≤ M_all)
    (u : Fin (2 + r) → W1p0 volume Ω 2) (U : Fin (2 + r) → W1p0 volume B 2)
    (W0 : W1p0 volume B 2)
    (hU_val_ae : ∀ j, W1p.value (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (W1p.value (u j : W1p volume Ω 2)))
    (hU_deriv_ae : ∀ α j, w1pPartialDerivL α (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (w1pPartialDerivL α (u j : W1p volume Ω 2)))
    (heqD : ∀ (α : Fin 2) (k : Fin r),
      w1pPartialDerivL α (u (Fin.natAdd 2 k) : W1p volume Ω 2) =
        ∑ j : Fin (2 + r),
          lpMulBound (D α k j) (hD_meas α k j) hMD (hDM α k j)
            (W1p.value (u j : W1p volume Ω 2)))
    {i : Fin (3 + r)} (hi0 : (i : ℕ) ≠ 0) (hi1 : (i : ℕ) ≠ 1) (hi2 : (i : ℕ) ≠ 2) :
    w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2) =
      ∑ j : Fin (3 + r),
        lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
          (W1p.value (shearExtZ U W0 j : W1p volume B 2)) := by
  have ae_imp_of_ae_Ω {P : ℝ² → Prop} (hP : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), P x) :
      ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∈ (Ω : Set ℝ²) → P x :=
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hP).filter_mono
      (ae_mono Measure.restrict_le_self)
  let k : Fin r := ⟨(i : ℕ) - 3, by have := i.isLt; omega⟩
  have hZi : shearExtZ U W0 i = U ⟨2 + (k : ℕ), by omega⟩ := by
    simp only [shearExtZ, hi0, hi1, hi2, ↓reduceDIte, k]
    congr 1; ext; dsimp only; omega
  refine (congrArg (fun w : W1p0 volume B 2 ↦ w1pPartialDerivL 0 (w : W1p volume B 2))
    hZi).trans ?_
  apply Lp.ext
  filter_upwards [hU_deriv_ae 0 ⟨2 + (k : ℕ), by omega⟩,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin (3 + r) ↦
      lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
        (W1p.value (shearExtZ U W0 j : W1p volume B 2))),
    ae_all_iff.2 fun j : Fin (3 + r) ↦
      lpMulBound_apply_ae (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
        (W1p.value (shearExtZ U W0 j : W1p volume B 2)),
    ae_imp_of_ae_Ω
      (Lp.coeFn_fun_finsetSum Finset.univ (fun s : Fin (2 + r) ↦
        lpMulBound (D 0 k s) (hD_meas 0 k s) hMD (hDM 0 k s)
          (W1p.value (u s : W1p volume Ω 2)))),
    ae_all_iff.2 fun s : Fin (2 + r) ↦
      ae_imp_of_ae_Ω
        (lpMulBound_apply_ae (D 0 k s) (hD_meas 0 k s) hMD (hDM 0 k s)
          (W1p.value (u s : W1p volume Ω 2))),
    ae_all_iff.2 hU_val_ae]
    with x h1 hsumR hmulZ hsumD0 hmulD0 hcoeU
  rw [h1, hsumR]
  by_cases hxΩ : x ∈ (Ω : Set ℝ²)
  · have heq0k_x : w1pPartialDerivL 0 (u ⟨2 + (k : ℕ), by omega⟩ : W1p volume Ω 2) x =
        ∑ j : Fin (2 + r),
          lpMulBound (D 0 k j) (hD_meas 0 k j) hMD (hDM 0 k j)
            (W1p.value (u j : W1p volume Ω 2)) x :=
      (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) ↦ f x) (heqD 0 k)).trans
        (hsumD0 hxΩ)
    refine (indicator_of_mem hxΩ _).trans (heq0k_x.trans ?_)
    have hL_eq : (∑ s : Fin (2 + r),
        lpMulBound (D 0 k s) (hD_meas 0 k s) hMD (hDM 0 k s)
          (W1p.value (u s : W1p volume Ω 2)) x) =
        ∑ j : Fin (3 + r), if (j : ℕ) = 2 then 0 else
          D 0 k (shearToIdx j) x * W1p.value (u (shearToIdx j) : W1p volume Ω 2) x := by
      trans (∑ j ∈ Finset.univ.filter (fun j : Fin (3 + r) ↦ (j : ℕ) ≠ 2),
          lpMulBound (D 0 k (shearToIdx j)) (hD_meas 0 k _) hMD (hDM 0 k _)
            (W1p.value (u (shearToIdx j) : W1p volume Ω 2)) x)
      · symm
        refine Finset.sum_nbij' shearToIdx shearOfIdx (fun _ _ ↦ Finset.mem_univ _)
          (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, shearOfIdx_ne2 m⟩)
          (fun _ hj ↦ shearOfIdx_toIdx (Finset.mem_filter.mp hj).2)
          (fun m _ ↦ shearToIdx_ofIdx m) (fun _ _ ↦ rfl)
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj2 : (j : ℕ) = 2
        · simp only [hj2, ne_eq, not_true_eq_false, ↓reduceIte]
        · simp only [hj2, ne_eq, not_false_eq_true, ↓reduceIte, hmulD0 (shearToIdx j) hxΩ]
    refine hL_eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hmulZ j, shearExtM_rowRest_val A₀ B₁ C D hi0 hi1 hi2 j x]
    by_cases hj2 : (j : ℕ) = 2
    · simp only [hj2, ↓reduceIte, zero_mul]
    · simp only [hj2, ↓reduceIte, indicator_of_mem hxΩ, shearExtZ_toIdx U W0 hj2,
        hcoeU (shearToIdx j)]
      rfl
  · refine (indicator_of_notMem hxΩ _).trans (Eq.symm (Finset.sum_eq_zero fun j _ ↦ ?_))
    rw [hmulZ j, shearExtM_rowRest_val A₀ B₁ C D hi0 hi1 hi2 j x, indicator_of_notMem hxΩ]
    split_ifs <;> ring

private lemma shearExtM_aestronglyMeasurable {Ω B : Opens ℝ²} (hΩB : Ω ≤ B)
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {r : ℕ}
    (A₀ : Fin (2 + r) → ℝ² → ℝ) (hA₀ : ∀ j, ContDiffOn ℝ 1 (A₀ j) V)
    (B₁ : Fin (2 + r) → ℝ² → ℝ) (hB₁ : ∀ j, ContDiffOn ℝ 1 (B₁ j) V)
    (C : Fin (2 + r) → ℝ² → ℝ) (hC : ∀ j, ContDiffOn ℝ 1 (C j) V)
    (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hD_meas : ∀ α k j, AEStronglyMeasurable (D α k j) (volume.restrict (Ω : Set ℝ²)))
    (i j : Fin (3 + r)) :
    AEStronglyMeasurable (shearExtM Ω A₀ B₁ C D i j) (volume.restrict (B : Set ℝ²)) := by
  have hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  have hmeas_extΩ {f : ℝ² → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ω : Set ℝ²))) :
      AEStronglyMeasurable ((Ω : Set ℝ²).indicator f) (volume.restrict (B : Set ℝ²)) := by
    rw [aestronglyMeasurable_indicator_iff Ω.isOpen.measurableSet,
      Measure.restrict_restrict_of_subset hsub]
    exact hf
  by_cases hi0 : (i : ℕ) = 0
  · by_cases hj2 : (j : ℕ) = 2
    · have hfn : shearExtM Ω A₀ B₁ C D i j = fun _ ↦ 0 := by
        ext x; dsimp only [shearExtM]; simp only [hi0, hj2, ↓reduceDIte, ↓reduceIte]
      rw [hfn]; exact aestronglyMeasurable_const
    · have hfn : shearExtM Ω A₀ B₁ C D i j =
          (Ω : Set ℝ²).indicator (A₀ (shearToIdx j)) := by
        ext x; dsimp only [shearExtM]; simp only [hi0, hj2, ↓reduceDIte, ↓reduceIte]
      rw [hfn]
      exact hmeas_extΩ (((hA₀ _).continuousOn.mono hclV).mono subset_closure
        |>.aestronglyMeasurable Ω.isOpen.measurableSet)
  · by_cases hi1 : (i : ℕ) = 1
    · by_cases hj2 : (j : ℕ) = 2
      · have hfn : shearExtM Ω A₀ B₁ C D i j = fun _ ↦ -1 := by
          ext x; dsimp only [shearExtM]; simp only [hi1, hj2, ↓reduceDIte, ↓reduceIte]; norm_num
        rw [hfn]; exact aestronglyMeasurable_const
      · have hfn : shearExtM Ω A₀ B₁ C D i j =
            (Ω : Set ℝ²).indicator (C (shearToIdx j)) := by
          ext x; dsimp only [shearExtM]; simp only [hi1, hj2, ↓reduceDIte, ↓reduceIte]; norm_num
        rw [hfn]
        exact hmeas_extΩ (((hC _).continuousOn.mono hclV).mono subset_closure
          |>.aestronglyMeasurable Ω.isOpen.measurableSet)
    · by_cases hi2 : (i : ℕ) = 2
      · by_cases hj2 : (j : ℕ) = 2
        · have hfn : shearExtM Ω A₀ B₁ C D i j = (Ω : Set ℝ²).indicator (A₀ 0) := by
            ext x; dsimp only [shearExtM]; simp only [hi2, hj2, ↓reduceDIte, ↓reduceIte]; norm_num
          rw [hfn]
          exact hmeas_extΩ (((hA₀ 0).continuousOn.mono hclV).mono subset_closure
            |>.aestronglyMeasurable Ω.isOpen.measurableSet)
        · have hfn : shearExtM Ω A₀ B₁ C D i j =
              (Ω : Set ℝ²).indicator (shearRow2Coeff A₀ B₁ D (shearToIdx j)) := by
            ext x; dsimp only [shearExtM]; simp only [hi2, hj2, ↓reduceDIte, ↓reduceIte]; norm_num
          rw [hfn]
          refine hmeas_extΩ ?_
          rw [show shearRow2Coeff A₀ B₁ D (shearToIdx j) = fun y ↦
            fderiv ℝ (A₀ (shearToIdx j)) y (EuclideanSpace.single 1 1) +
              A₀ 1 y * B₁ (shearToIdx j) y +
              ∑ k : Fin r, A₀ ⟨2 + (k : ℕ), by omega⟩ y * D 1 k (shearToIdx j) y from rfl]
          have h1 : AEStronglyMeasurable
              (fun y ↦ fderiv ℝ (A₀ (shearToIdx j)) y (EuclideanSpace.single 1 1))
              (volume.restrict (Ω : Set ℝ²)) := by
            have hcont := (hA₀ (shearToIdx j)).continuousOn_fderiv_of_isOpen hV le_rfl
            exact (((ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single 1 1)).continuous.comp_continuousOn
              (hcont.mono hclV)).mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
          have h2 : AEStronglyMeasurable (fun y ↦ A₀ 1 y * B₁ (shearToIdx j) y)
              (volume.restrict (Ω : Set ℝ²)) :=
            ((((hA₀ 1).continuousOn.mul (hB₁ (shearToIdx j)).continuousOn).mono hclV).mono
              subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet
          refine (h1.add h2).add (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_)
          have hAk : AEStronglyMeasurable (A₀ ⟨2 + (k : ℕ), by omega⟩)
              (volume.restrict (Ω : Set ℝ²)) :=
            (((hA₀ _).continuousOn.mono hclV).mono subset_closure).aestronglyMeasurable
              Ω.isOpen.measurableSet
          exact hAk.mul (hD_meas 1 k (shearToIdx j))
      · by_cases hj2 : (j : ℕ) = 2
        · have hfn : shearExtM Ω A₀ B₁ C D i j = fun _ ↦ 0 := by
            ext x; dsimp only [shearExtM]; simp only [hi0, hi1, hi2, hj2, ↓reduceDIte, ↓reduceIte]
          rw [hfn]; exact aestronglyMeasurable_const
        · have hfn : shearExtM Ω A₀ B₁ C D i j =
              (Ω : Set ℝ²).indicator
                (D 0 ⟨(i : ℕ) - 3, by have := i.isLt; omega⟩ (shearToIdx j)) := by
            ext x; dsimp only [shearExtM]; simp only [hi0, hi1, hi2, hj2, ↓reduceDIte, ↓reduceIte]
          rw [hfn]
          exact hmeas_extΩ (hD_meas 0 _ (shearToIdx j))

private lemma shearExtM_bound_ae {Ω B : Opens ℝ²}
    {r : ℕ}
    (A₀ B₁ C : Fin (2 + r) → ℝ² → ℝ)
    (MA₀ MB₁ MC : Fin (2 + r) → ℝ)
    (hMA₀_nn : ∀ j, 0 ≤ MA₀ j)
    (hMA₀_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |A₀ j x| ≤ MA₀ j)
    (hMA₀_d : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), ‖fderiv ℝ (A₀ j) x‖ ≤ MA₀ j)
    (hMB₁_nn : ∀ j, 0 ≤ MB₁ j)
    (hMB₁_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |B₁ j x| ≤ MB₁ j)
    (hMC_nn : ∀ j, 0 ≤ MC j)
    (hMC_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |C j x| ≤ MC j)
    (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    {MD : ℝ} (hMD : 0 ≤ MD)
    (hDM : ∀ α k j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |D α k j x| ≤ MD) :
    ∃ M_all : ℝ, 0 ≤ M_all ∧
      ∀ i j, ∀ᵐ x ∂volume.restrict (B : Set ℝ²),
        |shearExtM Ω A₀ B₁ C D i j x| ≤ M_all := by
  let termBound : Fin (2 + r) → ℝ := fun m ↦
    MA₀ m + MC m + MA₀ 1 * MB₁ m + ∑ k : Fin r, MA₀ ⟨2 + (k : ℕ), by omega⟩ * MD
  have hterm_nn (m : Fin (2 + r)) : 0 ≤ termBound m :=
    add_nonneg (add_nonneg (add_nonneg (hMA₀_nn m) (hMC_nn m))
      (mul_nonneg (hMA₀_nn 1) (hMB₁_nn m)))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hMA₀_nn _) hMD)
  let M_all : ℝ := 1 + MD + ∑ m : Fin (2 + r), termBound m
  have hM_all_nonneg : 0 ≤ M_all :=
    add_nonneg (add_nonneg zero_le_one hMD) (Finset.sum_nonneg fun m _ ↦ hterm_nn m)
  refine ⟨M_all, hM_all_nonneg, fun i j ↦ ?_⟩
  have hae_D : ∀ᵐ x ∂volume.restrict (B : Set ℝ²), ∀ α k s, x ∈ (Ω : Set ℝ²) → |D α k s x| ≤ MD :=
    ae_all_iff.2 fun α ↦ ae_all_iff.2 fun k ↦ ae_all_iff.2 fun s ↦
      ((ae_restrict_iff' Ω.isOpen.measurableSet).1 (hDM α k s)).filter_mono
        (ae_mono Measure.restrict_le_self)
  filter_upwards [hae_D] with x hxD
  have hterm_le (m : Fin (2 + r)) : termBound m ≤ ∑ s : Fin (2 + r), termBound s :=
    Finset.single_le_sum (fun s _ ↦ hterm_nn s) (Finset.mem_univ m)
  dsimp only [shearExtM]
  split_ifs
  · simp only [abs_zero]; exact hM_all_nonneg
  · by_cases hxΩ : x ∈ (Ω : Set ℝ²)
    · rw [indicator_of_mem hxΩ]
      have h1 := hMA₀_v (shearToIdx j) x (subset_closure hxΩ)
      have h2 : MA₀ (shearToIdx j) ≤ termBound (shearToIdx j) := by
        dsimp only [termBound]
        linarith [hMC_nn (shearToIdx j), mul_nonneg (hMA₀_nn 1) (hMB₁_nn (shearToIdx j)),
          Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r)))
            fun k _ ↦ mul_nonneg (hMA₀_nn ⟨2 + (k : ℕ), by omega⟩) hMD]
      linarith [hterm_le (shearToIdx j),
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (2 + r)))) fun s _ ↦ hterm_nn s]
    · rw [indicator_of_notMem hxΩ, abs_zero]; exact hM_all_nonneg
  · norm_num [M_all]
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (2 + r)))) fun s _ ↦ hterm_nn s]
  · by_cases hxΩ : x ∈ (Ω : Set ℝ²)
    · rw [indicator_of_mem hxΩ]
      have h1 := hMC_v (shearToIdx j) x (subset_closure hxΩ)
      have h2 : MC (shearToIdx j) ≤ termBound (shearToIdx j) := by
        dsimp only [termBound]
        linarith [hMA₀_nn (shearToIdx j), mul_nonneg (hMA₀_nn 1) (hMB₁_nn (shearToIdx j)),
          Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r)))
            fun k _ ↦ mul_nonneg (hMA₀_nn ⟨2 + (k : ℕ), by omega⟩) hMD]
      linarith [hterm_le (shearToIdx j),
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (2 + r)))) fun s _ ↦ hterm_nn s]
    · rw [indicator_of_notMem hxΩ, abs_zero]; exact hM_all_nonneg
  · by_cases hxΩ : x ∈ (Ω : Set ℝ²)
    · rw [indicator_of_mem hxΩ]
      have h1 := hMA₀_v 0 x (subset_closure hxΩ)
      have h2 : MA₀ 0 ≤ termBound 0 := by
        dsimp only [termBound]
        linarith [hMC_nn 0, mul_nonneg (hMA₀_nn 1) (hMB₁_nn 0),
          Finset.sum_nonneg (s := (Finset.univ : Finset (Fin r)))
            fun k _ ↦ mul_nonneg (hMA₀_nn ⟨2 + (k : ℕ), by omega⟩) hMD]
      linarith [hterm_le 0,
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (2 + r)))) fun s _ ↦ hterm_nn s]
    · rw [indicator_of_notMem hxΩ, abs_zero]; exact hM_all_nonneg
  · by_cases hxΩ : x ∈ (Ω : Set ℝ²)
    · rw [indicator_of_mem hxΩ]
      dsimp only [shearRow2Coeff]
      have hdf : |fderiv ℝ (A₀ (shearToIdx j)) x (EuclideanSpace.single 1 1)| ≤
          MA₀ (shearToIdx j) := by
        have hop := ContinuousLinearMap.le_opNorm
          (fderiv ℝ (A₀ (shearToIdx j)) x) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
        have hnorm1 : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : ℝ²)‖ = 1 := by simp
        rw [hnorm1, mul_one] at hop
        exact (Real.norm_eq_abs _ ▸ hop).trans (hMA₀_d (shearToIdx j) x (subset_closure hxΩ))
      have hab : |A₀ 1 x * B₁ (shearToIdx j) x| ≤ MA₀ 1 * MB₁ (shearToIdx j) := by
        rw [abs_mul]
        exact mul_le_mul (hMA₀_v 1 x (subset_closure hxΩ))
          (hMB₁_v (shearToIdx j) x (subset_closure hxΩ)) (abs_nonneg _) (hMA₀_nn 1)
      have hsumD : |∑ k : Fin r, A₀ ⟨2 + (k : ℕ), by omega⟩ x * D 1 k (shearToIdx j) x| ≤
          ∑ k : Fin r, MA₀ ⟨2 + (k : ℕ), by omega⟩ * MD :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hMA₀_v _ x (subset_closure hxΩ)) (hxD 1 k (shearToIdx j) hxΩ)
            (abs_nonneg _) (hMA₀_nn _))
      have htri : |fderiv ℝ (A₀ (shearToIdx j)) x (EuclideanSpace.single 1 1) +
          A₀ 1 x * B₁ (shearToIdx j) x +
          ∑ k : Fin r, A₀ ⟨2 + (k : ℕ), by omega⟩ x * D 1 k (shearToIdx j) x| ≤
          termBound (shearToIdx j) := by
        dsimp only [termBound]
        linarith [abs_add_le
          (fderiv ℝ (A₀ (shearToIdx j)) x (EuclideanSpace.single 1 1) +
            A₀ 1 x * B₁ (shearToIdx j) x)
          (∑ k : Fin r, A₀ ⟨2 + (k : ℕ), by omega⟩ x * D 1 k (shearToIdx j) x),
          abs_add_le (fderiv ℝ (A₀ (shearToIdx j)) x (EuclideanSpace.single 1 1))
            (A₀ 1 x * B₁ (shearToIdx j) x),
          hMC_nn (shearToIdx j)]
      linarith [hterm_le (shearToIdx j),
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (2 + r)))) fun s _ ↦ hterm_nn s]
    · rw [indicator_of_notMem hxΩ, abs_zero]; exact hM_all_nonneg
  · simp only [abs_zero]; exact hM_all_nonneg
  · by_cases hxΩ : x ∈ (Ω : Set ℝ²)
    · rw [indicator_of_mem hxΩ]
      have h1 := hxD 0 ⟨(i : ℕ) - 3, by have := i.isLt; omega⟩ (shearToIdx j) hxΩ
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (2 + r)))) fun s _ ↦ hterm_nn s]
    · rw [indicator_of_notMem hxΩ, abs_zero]; exact hM_all_nonneg

private lemma hpde_Z_all {Ω B : Opens ℝ²} {r : ℕ}
    (A₀ B₁ C : Fin (2 + r) → ℝ² → ℝ) (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hD_meas : ∀ α k j, AEStronglyMeasurable (D α k j) (volume.restrict (Ω : Set ℝ²)))
    {MD : ℝ} (hMD : 0 ≤ MD)
    (hDM : ∀ α k j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |D α k j x| ≤ MD)
    (hM_meas : ∀ i j, AEStronglyMeasurable (shearExtM Ω A₀ B₁ C D i j)
      (volume.restrict (B : Set ℝ²)))
    {M_all : ℝ} (hM_all_nonneg : 0 ≤ M_all)
    (hM_bound : ∀ i j, ∀ᵐ x ∂volume.restrict (B : Set ℝ²), |shearExtM Ω A₀ B₁ C D i j x| ≤ M_all)
    (u : Fin (2 + r) → W1p0 volume Ω 2) (U PA₀ PB₁ PC : Fin (2 + r) → W1p0 volume B 2)
    (W0 : W1p0 volume B 2)
    (hU_val_ae : ∀ j, W1p.value (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (W1p.value (u j : W1p volume Ω 2)))
    (hU_deriv_ae : ∀ α j, w1pPartialDerivL α (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (w1pPartialDerivL α (u j : W1p volume Ω 2)))
    (hPA₀_val : ∀ j, W1p.value (PA₀ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (A₀ j) x * W1p.value (U j : W1p volume B 2) x)
    (hPA₀_deriv : ∀ j, w1pPartialDerivL 1 (PA₀ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ j) y (EuclideanSpace.single 1 1)) x *
          W1p.value (U j : W1p volume B 2) x +
        (Ω : Set ℝ²).indicator (A₀ j) x * w1pPartialDerivL 1 (U j : W1p volume B 2) x)
    (hPB₁_val : ∀ j, W1p.value (PB₁ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (B₁ j) x * W1p.value (U j : W1p volume B 2) x)
    (hPC_val : ∀ j, W1p.value (PC j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (C j) x * W1p.value (U j : W1p volume B 2) x)
    (hU0_pde : w1pPartialDerivL 0 (U 0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PA₀ j : W1p volume B 2))
    (hU1_pde : w1pPartialDerivL 1 (U 1 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PB₁ j : W1p volume B 2))
    (hU01_pde : w1pPartialDerivL 0 (U 1 : W1p volume B 2) +
      w1pPartialDerivL 1 (U 0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PC j : W1p volume B 2))
    (heqD : ∀ (α : Fin 2) (k : Fin r),
      w1pPartialDerivL α (u (Fin.natAdd 2 k) : W1p volume Ω 2) =
        ∑ j : Fin (2 + r),
          lpMulBound (D α k j) (hD_meas α k j) hMD (hDM α k j)
            (W1p.value (u j : W1p volume Ω 2)))
    (hW0_val_in : w1pPartialDerivL 1 (U 0 : W1p volume B 2) = W1p.value (W0 : W1p volume B 2))
    (hW0_deriv0_in : w1pPartialDerivL 0 (W0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), w1pPartialDerivL 1 (PA₀ j : W1p volume B 2)) :
    ∀ i : Fin (3 + r),
      w1pPartialDerivL 0 (shearExtZ U W0 i : W1p volume B 2) =
        ∑ j : Fin (3 + r),
          lpMulBound (shearExtM Ω A₀ B₁ C D i j) (hM_meas i j) hM_all_nonneg (hM_bound i j)
            (W1p.value (shearExtZ U W0 j : W1p volume B 2)) := by
  intro i
  by_cases hi0 : (i : ℕ) = 0
  · exact hpde_Z_row0 A₀ B₁ C D hM_meas hM_all_nonneg hM_bound U PA₀ W0 hPA₀_val hU0_pde hi0
  · by_cases hi1 : (i : ℕ) = 1
    · exact hpde_Z_row1 A₀ B₁ C D hM_meas hM_all_nonneg hM_bound U PC W0
        hPC_val hU01_pde hW0_val_in hi1
    · by_cases hi2 : (i : ℕ) = 2
      · exact hpde_Z_row2 A₀ B₁ C D hD_meas hMD hDM hM_meas hM_all_nonneg hM_bound
          u U PA₀ PB₁ W0 hU_val_ae hU_deriv_ae hPA₀_deriv hPB₁_val hU1_pde heqD
          hW0_val_in hW0_deriv0_in hi2
      · exact hpde_Z_rowRest A₀ B₁ C D hD_meas hMD hDM hM_meas hM_all_nonneg hM_bound u U W0
          hU_val_ae hU_deriv_ae heqD hi0 hi1 hi2

private lemma w1p_value_zero (B : Opens ℝ²) : W1p.value (0 : W1p volume B 2) = 0 :=
  norm_le_zero_iff.mp ((W1p.norm_value_le (0 : W1p volume B 2)).trans_eq norm_zero)

private lemma firstOrderSystemWithShear_core {Ω B : Opens ℝ²} (hΩB : Ω ≤ B)
    (hbB : IsBounded (B : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {r : ℕ}
    (A₀ : Fin (2 + r) → ℝ² → ℝ) (hA₀ : ∀ j, ContDiffOn ℝ 1 (A₀ j) V)
    (B₁ : Fin (2 + r) → ℝ² → ℝ) (hB₁ : ∀ j, ContDiffOn ℝ 1 (B₁ j) V)
    (C : Fin (2 + r) → ℝ² → ℝ) (hC : ∀ j, ContDiffOn ℝ 1 (C j) V)
    (MA₀ MB₁ MC : Fin (2 + r) → ℝ)
    (hMA₀_nn : ∀ j, 0 ≤ MA₀ j) (hMA₀_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |A₀ j x| ≤ MA₀ j)
    (hMA₀_d : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), ‖fderiv ℝ (A₀ j) x‖ ≤ MA₀ j)
    (hMB₁_nn : ∀ j, 0 ≤ MB₁ j) (hMB₁_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |B₁ j x| ≤ MB₁ j)
    (hMC_nn : ∀ j, 0 ≤ MC j) (hMC_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |C j x| ≤ MC j)
    (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hD_meas : ∀ α k j, AEStronglyMeasurable (D α k j) (volume.restrict (Ω : Set ℝ²)))
    {MD : ℝ} (hMD : 0 ≤ MD)
    (hDM : ∀ α k j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |D α k j x| ≤ MD)
    (u : Fin (2 + r) → W1p0 volume Ω 2) (U : Fin (2 + r) → W1p0 volume B 2)
    (hU_val_ae : ∀ j, W1p.value (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (W1p.value (u j : W1p volume Ω 2)))
    (hU_deriv_ae : ∀ α j, w1pPartialDerivL α (U j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      (Ω : Set ℝ²).indicator (w1pPartialDerivL α (u j : W1p volume Ω 2)))
    (PA₀ PB₁ PC : Fin (2 + r) → W1p0 volume B 2)
    (hPA₀_val : ∀ j, W1p.value (PA₀ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (A₀ j) x * W1p.value (U j : W1p volume B 2) x)
    (hPA₀_deriv : ∀ j, w1pPartialDerivL 1 (PA₀ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ j) y (EuclideanSpace.single 1 1)) x *
          W1p.value (U j : W1p volume B 2) x +
        (Ω : Set ℝ²).indicator (A₀ j) x * w1pPartialDerivL 1 (U j : W1p volume B 2) x)
    (hPB₁_val : ∀ j, W1p.value (PB₁ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (B₁ j) x * W1p.value (U j : W1p volume B 2) x)
    (hPC_val : ∀ j, W1p.value (PC j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (C j) x * W1p.value (U j : W1p volume B 2) x)
    (hU0_pde : w1pPartialDerivL 0 (U 0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PA₀ j : W1p volume B 2))
    (hU1_pde : w1pPartialDerivL 1 (U 1 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PB₁ j : W1p volume B 2))
    (hU01_pde : w1pPartialDerivL 0 (U 1 : W1p volume B 2) +
      w1pPartialDerivL 1 (U 0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PC j : W1p volume B 2))
    (heqD : ∀ (α : Fin 2) (k : Fin r),
      w1pPartialDerivL α (u (Fin.natAdd 2 k) : W1p volume Ω 2) =
        ∑ j : Fin (2 + r),
          lpMulBound (D α k j) (hD_meas α k j) hMD (hDM α k j)
            (W1p.value (u j : W1p volume Ω 2)))
    (W0 : W1p0 volume B 2)
    (hW0_val_in : w1pPartialDerivL 1 (U 0 : W1p volume B 2) = W1p.value (W0 : W1p volume B 2))
    (hW0_deriv0_in : w1pPartialDerivL 0 (W0 : W1p volume B 2) =
      ∑ j : Fin (2 + r), w1pPartialDerivL 1 (PA₀ j : W1p volume B 2)) :
    u = 0 := by
  have hM_meas : ∀ i j,
      AEStronglyMeasurable (shearExtM Ω A₀ B₁ C D i j) (volume.restrict (B : Set ℝ²)) :=
    shearExtM_aestronglyMeasurable hΩB hV hclV A₀ hA₀ B₁ hB₁ C hC D hD_meas
  obtain ⟨M_all, hM_all_nonneg, hM_bound⟩ :=
    shearExtM_bound_ae A₀ B₁ C MA₀ MB₁ MC hMA₀_nn hMA₀_v hMA₀_d
      hMB₁_nn hMB₁_v hMC_nn hMC_v D hMD hDM
  have hpde_Z := hpde_Z_all A₀ B₁ C D hD_meas hMD hDM hM_meas hM_all_nonneg hM_bound
    u U PA₀ PB₁ PC W0 hU_val_ae hU_deriv_ae hPA₀_val hPA₀_deriv hPB₁_val hPC_val
    hU0_pde hU1_pde hU01_pde heqD hW0_val_in hW0_deriv0_in
  have hZ0 : shearExtZ U W0 = 0 :=
    firstOrderLinearPDE_eq_zero_of_w1p0 hbB (shearExtM Ω A₀ B₁ C D) hM_meas hM_all_nonneg
      hM_bound (shearExtZ U W0) hpde_Z
  funext m
  have hUm0 : (U m : W1p volume B 2) = 0 :=
    congrArg Subtype.val (by rw [← shearExtZ_ofIdx U W0 m, hZ0]; rfl : U m = 0)
  apply Subtype.ext
  apply W1p.ext_value
  have hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  have hUval : W1p.value (U m : W1p volume B 2) = 0 :=
    (congrArg W1p.value hUm0).trans (w1p_value_zero B)
  have hval_zero : W1p.value (u m : W1p volume Ω 2) = 0 := by
    apply Lp.ext
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hU_val_ae m),
      ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_zero ℝ 2 (volume.restrict (B : Set ℝ²))),
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set ℝ²)),
      ae_restrict_mem Ω.isOpen.measurableSet] with x hx hzB hz hxΩ
    have h0x : W1p.value (U m : W1p volume B 2) x = 0 :=
      (congrArg (fun f : Lp ℝ 2 (volume.restrict (B : Set ℝ²)) ↦ f x) hUval).trans hzB
    rw [hx, indicator_of_mem hxΩ] at h0x
    exact h0x.trans hz.symm
  exact hval_zero.trans (w1p_value_zero Ω).symm

private lemma ibp_on_opens {B : Opens ℝ²} (α : Fin 2) (w : W1p volume B 2) (φ : 𝓓(B, ℝ)) :
    ∫ x, (∂_{EuclideanSpace.single α (1 : ℝ)} φ : 𝓓(B, ℝ)) x * W1p.value w x =
      -∫ x, (φ : ℝ² → ℝ) x * w1pPartialDerivL α w x := by
  have hweak := (W1p.hasWeakFDerivOn w).hasWeakLineDerivOn (EuclideanSpace.single α (1 : ℝ))
  have h1 := hweak.integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hL : ∀ x, lineDeriv ℝ (φ : ℝ² → ℝ) x (EuclideanSpace.single α (1 : ℝ)) • W1p.value w x =
      (∂_{EuclideanSpace.single α (1 : ℝ)} φ : 𝓓(B, ℝ)) x * W1p.value w x := fun x ↦ by
    rw [TestFunction.lineDerivOp_apply, smul_eq_mul]
  have hR : ∀ᵐ x ∂volume, (φ : ℝ² → ℝ) x •
      innerSL ℝ (W1p.gradient w x) (EuclideanSpace.single α (1 : ℝ)) =
      (φ : ℝ² → ℝ) x * w1pPartialDerivL α w x := by
    have hae := (ae_restrict_iff' B.isOpen.measurableSet).1 (w1pPartialDerivL_apply_ae α w)
    filter_upwards [hae] with x hx
    by_cases hxB : x ∈ (B : Set ℝ²)
    · rw [smul_eq_mul, innerSL_apply_apply, hx hxB]
    · have hnot : x ∉ tsupport (φ : ℝ² → ℝ) := fun hm ↦ hxB (φ.tsupport_subset hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  simp_rw [hL] at h1
  exact h1.trans (congrArg Neg.neg (integral_congr_ae hR))

private lemma integrable_testFunction_mul_lp2 {B : Opens ℝ²} (φ : 𝓓(B, ℝ))
    (f : Lp ℝ 2 (volume.restrict (B : Set ℝ²))) :
    Integrable (fun x ↦ (φ : ℝ² → ℝ) x * f x) volume := by
  have hmeas : Integrable (fun x ↦ (φ : ℝ² → ℝ) x * f x) (volume.restrict (B : Set ℝ²)) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport :
      MemLp (φ : ℝ² → ℝ) 2 (volume.restrict (B : Set ℝ²))).integrable_mul (Lp.memLp _)
  rw [← integrableOn_univ, ← Set.union_compl_self (B : Set ℝ²)]
  refine (integrableOn_union.mpr ⟨hmeas, ?_⟩).congr_fun_ae ?_
  · exact (integrableOn_zero (μ := volume) (s := (B : Set ℝ²)ᶜ)).congr_fun
      (fun x hx ↦ by
        have hnot : x ∉ tsupport (φ : ℝ² → ℝ) := fun hm ↦ hx (φ.tsupport_subset hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]) B.isOpen.measurableSet.compl
  · filter_upwards with x; simp

private lemma integrable_finset_sum_test {ι : Type*} (s : Finset ι) (f : ι → ℝ² → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) volume) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_test {ι : Type*} (s : Finset ι) (f : ι → ℝ² → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) volume) :
    (∫ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_test s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma crossDeriv_ibp_PC {B : Opens ℝ²} {m : ℕ}
    (PC : Fin m → W1p0 volume B 2) (φ : 𝓓(B, ℝ)) :
    ∫ x, (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ : 𝓓(B, ℝ)) x *
        (∑ j : Fin m, W1p.value (PC j : W1p volume B 2)) x =
      -∫ x, (φ : ℝ² → ℝ) x *
        (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2)) x := by
  let e1 : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hae1 := (ae_restrict_iff' B.isOpen.measurableSet).1
    (Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin m ↦ W1p.value (PC j : W1p volume B 2)))
  have hae2 := (ae_restrict_iff' B.isOpen.measurableSet).1
    (Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin m ↦ w1pPartialDerivL 1 (PC j : W1p volume B 2)))
  have hL : ∫ x, (∂_{e1} φ : 𝓓(B, ℝ)) x *
      (∑ j : Fin m, W1p.value (PC j : W1p volume B 2)) x =
      ∑ j : Fin m, ∫ x, (∂_{e1} φ : 𝓓(B, ℝ)) x * W1p.value (PC j : W1p volume B 2) x := by
    rw [← integral_finset_sum_test Finset.univ _
      fun j _ ↦ integrable_testFunction_mul_lp2 (∂_{e1} φ) _]
    refine integral_congr_ae ?_
    filter_upwards [hae1] with x hx
    by_cases hxB : x ∈ (B : Set ℝ²)
    · rw [hx hxB, Finset.mul_sum]
    · have hnot : x ∉ tsupport (∂_{e1} φ : 𝓓(B, ℝ)) := fun hm ↦
        hxB ((∂_{e1} φ).tsupport_subset hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hR : -∫ x, (φ : ℝ² → ℝ) x *
      (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2)) x =
      ∑ j : Fin m, (-∫ x, (φ : ℝ² → ℝ) x * w1pPartialDerivL 1 (PC j : W1p volume B 2) x) := by
    rw [Finset.sum_neg_distrib,
      ← integral_finset_sum_test Finset.univ _ fun j _ ↦ integrable_testFunction_mul_lp2 φ _]
    refine congrArg Neg.neg (integral_congr_ae ?_)
    filter_upwards [hae2] with x hx
    by_cases hxB : x ∈ (B : Set ℝ²)
    · rw [hx hxB, Finset.mul_sum]
    · have hnot : x ∉ tsupport (φ : ℝ² → ℝ) := fun hm ↦ hxB (φ.tsupport_subset hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hL, hR]
  exact Finset.sum_congr rfl fun j _ ↦ ibp_on_opens 1 (PC j : W1p volume B 2) φ

private lemma crossDeriv_hasWeakLineDerivOn_zero {B : Opens ℝ²} (hbB : IsBounded (B : Set ℝ²))
    {m : ℕ}
    (U0 : W1p0 volume B 2) (PA₀ : Fin m → W1p0 volume B 2)
    (D₀ : Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hD₀ : D₀ = ∑ j : Fin m, w1pPartialDerivL 1 (PA₀ j : W1p volume B 2))
    (hU0_pde : w1pPartialDerivL 0 (U0 : W1p volume B 2) =
      ∑ j : Fin m, W1p.value (PA₀ j : W1p volume B 2)) :
    HasWeakLineDerivOn volume B
      (w1pPartialDerivL 1 (U0 : W1p volume B 2)) D₀
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  have : Fact (volume (B : Set ℝ²) < (⊤ : ℝ≥0∞)) := ⟨hbB.measure_lt_top⟩
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    (show IntegrableOn _ (B : Set ℝ²) volume from
      (Lp.memLp (w1pPartialDerivL 1 (U0 : W1p volume B 2))).integrable
        (by norm_num)).locallyIntegrableOn,
    (show IntegrableOn _ (B : Set ℝ²) volume from
      (Lp.memLp D₀).integrable (by norm_num)).locallyIntegrableOn,
    fun φ ↦ ?_⟩
  let e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have h1 : ∫ x, lineDeriv ℝ (φ : ℝ² → ℝ) x e0 * w1pPartialDerivL 1 (U0 : W1p volume B 2) x =
      ∫ x, (∂_{e0} φ : 𝓓(B, ℝ)) x * w1pPartialDerivL 1 (U0 : W1p volume B 2) x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [TestFunction.lineDerivOp_apply])
  have h2 : ∫ x, (∂_{e0} φ : 𝓓(B, ℝ)) x * w1pPartialDerivL 1 (U0 : W1p volume B 2) x =
      -∫ x, (∂_{e1} (∂_{e0} φ) : 𝓓(B, ℝ)) x * W1p.value (U0 : W1p volume B 2) x := by
    linarith [ibp_on_opens 1 (U0 : W1p volume B 2) (∂_{e0} φ)]
  have h3 : -∫ x, (∂_{e1} (∂_{e0} φ) : 𝓓(B, ℝ)) x * W1p.value (U0 : W1p volume B 2) x =
      -∫ x, (∂_{e0} (∂_{e1} φ) : 𝓓(B, ℝ)) x * W1p.value (U0 : W1p volume B 2) x := by
    rw [TestFunction.lineDerivOp_comm φ e1 e0]
  have h4 : -∫ x, (∂_{e0} (∂_{e1} φ) : 𝓓(B, ℝ)) x * W1p.value (U0 : W1p volume B 2) x =
      ∫ x, (∂_{e1} φ : 𝓓(B, ℝ)) x * w1pPartialDerivL 0 (U0 : W1p volume B 2) x := by
    rw [ibp_on_opens 0 (U0 : W1p volume B 2) (∂_{e1} φ), neg_neg]
  have h5 : ∫ x, (∂_{e1} φ : 𝓓(B, ℝ)) x * w1pPartialDerivL 0 (U0 : W1p volume B 2) x =
      ∫ x, (∂_{e1} φ : 𝓓(B, ℝ)) x * (∑ j : Fin m, W1p.value (PA₀ j : W1p volume B 2)) x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hU0_pde])
  have h6 : -∫ x, (φ : ℝ² → ℝ) x *
      (∑ j : Fin m, w1pPartialDerivL 1 (PA₀ j : W1p volume B 2)) x =
      -∫ x, (φ : ℝ² → ℝ) x * D₀ x :=
    congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hD₀]))
  simp_rw [smul_eq_mul]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans ((crossDeriv_ibp_PC PA₀ φ).trans h6)))))

private lemma crossDeriv_ibp_PB1 {B : Opens ℝ²} {m : ℕ}
    (U1 : W1p0 volume B 2) (PB₁ : Fin m → W1p0 volume B 2)
    (hU1_pde : w1pPartialDerivL 1 (U1 : W1p volume B 2) =
      ∑ j : Fin m, W1p.value (PB₁ j : W1p volume B 2))
    (φ : 𝓓(B, ℝ)) :
    ∫ x, (∂_{EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} φ : 𝓓(B, ℝ)) x *
        w1pPartialDerivL 0 (U1 : W1p volume B 2) x =
      -∫ x, (φ : ℝ² → ℝ) x *
        (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)) x := by
  let e0 : ℝ² := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hae1 := (ae_restrict_iff' B.isOpen.measurableSet).1
    (Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin m ↦ W1p.value (PB₁ j : W1p volume B 2)))
  have hae2 := (ae_restrict_iff' B.isOpen.measurableSet).1
    (Lp.coeFn_fun_finsetSum Finset.univ
      (fun j : Fin m ↦ w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)))
  have h1 : ∫ x, (∂_{e1} φ : 𝓓(B, ℝ)) x * w1pPartialDerivL 0 (U1 : W1p volume B 2) x =
      -∫ x, (∂_{e0} (∂_{e1} φ) : 𝓓(B, ℝ)) x * W1p.value (U1 : W1p volume B 2) x := by
    linarith [ibp_on_opens 0 (U1 : W1p volume B 2) (∂_{e1} φ)]
  have h2 : -∫ x, (∂_{e0} (∂_{e1} φ) : 𝓓(B, ℝ)) x * W1p.value (U1 : W1p volume B 2) x =
      -∫ x, (∂_{e1} (∂_{e0} φ) : 𝓓(B, ℝ)) x * W1p.value (U1 : W1p volume B 2) x := by
    rw [TestFunction.lineDerivOp_comm φ e0 e1]
  have h3 : -∫ x, (∂_{e1} (∂_{e0} φ) : 𝓓(B, ℝ)) x * W1p.value (U1 : W1p volume B 2) x =
      ∫ x, (∂_{e0} φ : 𝓓(B, ℝ)) x * (∑ j : Fin m, W1p.value (PB₁ j : W1p volume B 2)) x := by
    rw [ibp_on_opens 1 (U1 : W1p volume B 2) (∂_{e0} φ), neg_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by rw [hU1_pde])
  have hL : ∫ x, (∂_{e0} φ : 𝓓(B, ℝ)) x *
      (∑ j : Fin m, W1p.value (PB₁ j : W1p volume B 2)) x =
      ∑ j : Fin m, ∫ x, (∂_{e0} φ : 𝓓(B, ℝ)) x * W1p.value (PB₁ j : W1p volume B 2) x := by
    have hsumL : (∫ x, ∑ j : Fin m, (∂_{e0} φ : 𝓓(B, ℝ)) x * W1p.value (PB₁ j : W1p volume B 2) x) =
        ∑ j : Fin m, ∫ x, (∂_{e0} φ : 𝓓(B, ℝ)) x * W1p.value (PB₁ j : W1p volume B 2) x :=
      integral_finset_sum_test Finset.univ _
        fun j _ ↦ integrable_testFunction_mul_lp2 (∂_{e0} φ) _
    refine (integral_congr_ae ?_).trans hsumL
    filter_upwards [hae1] with x hx
    by_cases hxB : x ∈ (B : Set ℝ²)
    · exact (congrArg (fun z ↦ (∂_{e0} φ : 𝓓(B, ℝ)) x * z) (hx hxB)).trans (Finset.mul_sum _ _ _)
    · have hnot : x ∉ tsupport (∂_{e0} φ : 𝓓(B, ℝ)) := fun hm ↦
        hxB ((∂_{e0} φ).tsupport_subset hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hR : -∫ x, (φ : ℝ² → ℝ) x *
      (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)) x =
      ∑ j : Fin m, (-∫ x, (φ : ℝ² → ℝ) x * w1pPartialDerivL 0 (PB₁ j : W1p volume B 2) x) := by
    have hsumR : (∫ x, ∑ j : Fin m,
        (φ : ℝ² → ℝ) x * w1pPartialDerivL 0 (PB₁ j : W1p volume B 2) x) =
        ∑ j : Fin m, ∫ x, (φ : ℝ² → ℝ) x * w1pPartialDerivL 0 (PB₁ j : W1p volume B 2) x :=
      integral_finset_sum_test Finset.univ _ fun j _ ↦ integrable_testFunction_mul_lp2 φ _
    have hR0 : (∫ x, (φ : ℝ² → ℝ) x *
        (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)) x) =
        ∑ j : Fin m, ∫ x, (φ : ℝ² → ℝ) x * w1pPartialDerivL 0 (PB₁ j : W1p volume B 2) x := by
      refine (integral_congr_ae ?_).trans hsumR
      filter_upwards [hae2] with x hx
      by_cases hxB : x ∈ (B : Set ℝ²)
      · exact (congrArg (fun z ↦ (φ : ℝ² → ℝ) x * z) (hx hxB)).trans (Finset.mul_sum _ _ _)
      · have hnot : x ∉ tsupport (φ : ℝ² → ℝ) := fun hm ↦ hxB (φ.tsupport_subset hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    exact (congrArg Neg.neg hR0).trans
      (Finset.sum_neg_distrib (f := fun j : Fin m ↦
        ∫ x, (φ : ℝ² → ℝ) x * w1pPartialDerivL 0 (PB₁ j : W1p volume B 2) x)).symm
  refine h1.trans (h2.trans (h3.trans (hL.trans ?_)))
  exact (Finset.sum_congr rfl fun j _ ↦ ibp_on_opens 0 (PB₁ j : W1p volume B 2) φ).trans hR.symm

private lemma crossDeriv_hasWeakLineDerivOn_one {B : Opens ℝ²} (hbB : IsBounded (B : Set ℝ²))
    {m : ℕ}
    (U0 U1 : W1p0 volume B 2) (PB₁ PC : Fin m → W1p0 volume B 2)
    (D₁ : Lp ℝ 2 (volume.restrict (B : Set ℝ²)))
    (hD₁ : D₁ = (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2)) -
      (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)))
    (hU1_pde : w1pPartialDerivL 1 (U1 : W1p volume B 2) =
      ∑ j : Fin m, W1p.value (PB₁ j : W1p volume B 2))
    (hU01_pde : w1pPartialDerivL 0 (U1 : W1p volume B 2) +
      w1pPartialDerivL 1 (U0 : W1p volume B 2) =
      ∑ j : Fin m, W1p.value (PC j : W1p volume B 2)) :
    HasWeakLineDerivOn volume B
      (w1pPartialDerivL 1 (U0 : W1p volume B 2)) D₁
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  have : Fact (volume (B : Set ℝ²) < (⊤ : ℝ≥0∞)) := ⟨hbB.measure_lt_top⟩
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    (show IntegrableOn _ (B : Set ℝ²) volume from
      (Lp.memLp (w1pPartialDerivL 1 (U0 : W1p volume B 2))).integrable
        (by norm_num)).locallyIntegrableOn,
    (show IntegrableOn _ (B : Set ℝ²) volume from
      (Lp.memLp D₁).integrable (by norm_num)).locallyIntegrableOn,
    fun φ ↦ ?_⟩
  let e1 : ℝ² := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hsplit : w1pPartialDerivL 1 (U0 : W1p volume B 2) =
      (∑ j : Fin m, W1p.value (PC j : W1p volume B 2)) -
        w1pPartialDerivL 0 (U1 : W1p volume B 2) :=
    eq_sub_of_add_eq' hU01_pde
  have hae_sub := (ae_restrict_iff' B.isOpen.measurableSet).1
    (Lp.coeFn_sub (∑ j : Fin m, W1p.value (PC j : W1p volume B 2))
      (w1pPartialDerivL 0 (U1 : W1p volume B 2)))
  have hae_D1 := (ae_restrict_iff' B.isOpen.measurableSet).1
    (hD₁ ▸ Lp.coeFn_sub (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2))
      (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)))
  have hA : ∫ x, lineDeriv ℝ (φ : ℝ² → ℝ) x e1 * w1pPartialDerivL 1 (U0 : W1p volume B 2) x =
      (∫ x, (∂_{e1} φ : 𝓓(B, ℝ)) x * (∑ j : Fin m, W1p.value (PC j : W1p volume B 2)) x) -
        (∫ x, (∂_{e1} φ : 𝓓(B, ℝ)) x * w1pPartialDerivL 0 (U1 : W1p volume B 2) x) := by
    have h1 : ∫ x, lineDeriv ℝ (φ : ℝ² → ℝ) x e1 * w1pPartialDerivL 1 (U0 : W1p volume B 2) x =
        ∫ x, ((∂_{e1} φ : 𝓓(B, ℝ)) x * (∑ j : Fin m, W1p.value (PC j : W1p volume B 2)) x -
          (∂_{e1} φ : 𝓓(B, ℝ)) x * w1pPartialDerivL 0 (U1 : W1p volume B 2) x) := by
      refine integral_congr_ae ?_
      filter_upwards [hae_sub] with x hx
      have hL0 : lineDeriv ℝ (φ : ℝ² → ℝ) x e1 * w1pPartialDerivL 1 (U0 : W1p volume B 2) x =
          (∂_{e1} φ : 𝓓(B, ℝ)) x *
            ((∑ j : Fin m, W1p.value (PC j : W1p volume B 2)) -
              w1pPartialDerivL 0 (U1 : W1p volume B 2)) x :=
        congr_arg₂ (· * ·) (TestFunction.lineDerivOp_apply φ e1 x).symm
          (congrArg (fun f : Lp ℝ 2 (volume.restrict (B : Set ℝ²)) ↦ f x) hsplit)
      refine hL0.trans ?_
      by_cases hxB : x ∈ (B : Set ℝ²)
      · exact (congrArg (fun z ↦ (∂_{e1} φ : 𝓓(B, ℝ)) x * z) (hx hxB)).trans (mul_sub _ _ _)
      · have hnot : x ∉ tsupport (∂_{e1} φ : 𝓓(B, ℝ)) := fun hm ↦
          hxB ((∂_{e1} φ).tsupport_subset hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
    exact h1.trans (integral_sub (integrable_testFunction_mul_lp2 (∂_{e1} φ) _)
      (integrable_testFunction_mul_lp2 (∂_{e1} φ) _))
  have hB : -((∫ x, (φ : ℝ² → ℝ) x *
        (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2)) x) -
      (∫ x, (φ : ℝ² → ℝ) x *
        (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)) x)) =
      -∫ x, (φ : ℝ² → ℝ) x * D₁ x := by
    have hsubR : (∫ x, ((φ : ℝ² → ℝ) x *
        (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2)) x -
        (φ : ℝ² → ℝ) x *
        (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)) x)) =
        (∫ x, (φ : ℝ² → ℝ) x *
          (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2)) x) -
        (∫ x, (φ : ℝ² → ℝ) x *
          (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)) x) :=
      integral_sub (integrable_testFunction_mul_lp2 φ _)
        (integrable_testFunction_mul_lp2 φ _)
    refine (congrArg Neg.neg hsubR.symm).trans (congrArg Neg.neg (integral_congr_ae ?_))
    filter_upwards [hae_D1] with x hx
    by_cases hxB : x ∈ (B : Set ℝ²)
    · exact ((congrArg (fun z ↦ (φ : ℝ² → ℝ) x * z) (hx hxB)).trans (mul_sub _ _ _)).symm
    · have hnot : x ∉ tsupport (φ : ℝ² → ℝ) := fun hm ↦ hxB (φ.tsupport_subset hm)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  simp_rw [smul_eq_mul]
  exact hA.trans ((congr_arg₂ (· - ·) (crossDeriv_ibp_PC PC φ)
    (crossDeriv_ibp_PB1 U1 PB₁ hU1_pde φ)).trans ((by ring :
      -(∫ x, (φ : ℝ² → ℝ) x * (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2)) x) -
        -(∫ x, (φ : ℝ² → ℝ) x * (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)) x) =
      -((∫ x, (φ : ℝ² → ℝ) x * (∑ j : Fin m, w1pPartialDerivL 1 (PC j : W1p volume B 2)) x) -
        (∫ x, (φ : ℝ² → ℝ) x * (∑ j : Fin m, w1pPartialDerivL 0 (PB₁ j : W1p volume B 2)) x))).trans
    hB))

private lemma firstOrderSystemWithShear_buildW0 {Ω B : Opens ℝ²} (hΩB : Ω ≤ B)
    (hbB : IsBounded (B : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {R : ℝ} (hclK : closure (Ω : Set ℝ²) ⊆ Metric.closedBall 0 R)
    (hKB : Metric.closedBall (0 : ℝ²) R ⊆ (B : Set ℝ²))
    {r : ℕ}
    (A₀ : Fin (2 + r) → ℝ² → ℝ) (hA₀ : ∀ j, ContDiffOn ℝ 1 (A₀ j) V)
    (B₁ : Fin (2 + r) → ℝ² → ℝ) (hB₁ : ∀ j, ContDiffOn ℝ 1 (B₁ j) V)
    (C : Fin (2 + r) → ℝ² → ℝ) (hC : ∀ j, ContDiffOn ℝ 1 (C j) V)
    (MA₀ MB₁ MC : Fin (2 + r) → ℝ)
    (hMA₀_nn : ∀ j, 0 ≤ MA₀ j) (hMA₀_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |A₀ j x| ≤ MA₀ j)
    (hMA₀_d : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), ‖fderiv ℝ (A₀ j) x‖ ≤ MA₀ j)
    (hMB₁_nn : ∀ j, 0 ≤ MB₁ j) (hMB₁_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |B₁ j x| ≤ MB₁ j)
    (hMC_nn : ∀ j, 0 ≤ MC j) (hMC_v : ∀ j, ∀ x ∈ closure (Ω : Set ℝ²), |C j x| ≤ MC j)
    (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hD_meas : ∀ α k j, AEStronglyMeasurable (D α k j) (volume.restrict (Ω : Set ℝ²)))
    {MD : ℝ} (hMD : 0 ≤ MD)
    (hDM : ∀ α k j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |D α k j x| ≤ MD)
    (u : Fin (2 + r) → W1p0 volume Ω 2)
    (PA₀ PB₁ PC : Fin (2 + r) → W1p0 volume B 2)
    (hPA₀_val : ∀ j, W1p.value (PA₀ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (A₀ j) x *
        W1p.value ((W1p0.extendByZeroL hΩB (u j) : W1p0 volume B 2) : W1p volume B 2) x)
    (hPA₀_deriv : ∀ j, w1pPartialDerivL 1 (PA₀ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (fun y ↦ fderiv ℝ (A₀ j) y (EuclideanSpace.single 1 1)) x *
          W1p.value ((W1p0.extendByZeroL hΩB (u j) : W1p0 volume B 2) : W1p volume B 2) x +
        (Ω : Set ℝ²).indicator (A₀ j) x *
          w1pPartialDerivL 1 ((W1p0.extendByZeroL hΩB (u j) : W1p0 volume B 2) : W1p volume B 2) x)
    (hPB₁_val : ∀ j, W1p.value (PB₁ j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (B₁ j) x *
        W1p.value ((W1p0.extendByZeroL hΩB (u j) : W1p0 volume B 2) : W1p volume B 2) x)
    (hPC_val : ∀ j, W1p.value (PC j : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (C j) x *
        W1p.value ((W1p0.extendByZeroL hΩB (u j) : W1p0 volume B 2) : W1p volume B 2) x)
    (hU0_pde : w1pPartialDerivL 0
        ((W1p0.extendByZeroL hΩB (u 0) : W1p0 volume B 2) : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PA₀ j : W1p volume B 2))
    (hU1_pde : w1pPartialDerivL 1
        ((W1p0.extendByZeroL hΩB (u 1) : W1p0 volume B 2) : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PB₁ j : W1p volume B 2))
    (hU01_pde : w1pPartialDerivL 0
        ((W1p0.extendByZeroL hΩB (u 1) : W1p0 volume B 2) : W1p volume B 2) +
      w1pPartialDerivL 1
        ((W1p0.extendByZeroL hΩB (u 0) : W1p0 volume B 2) : W1p volume B 2) =
      ∑ j : Fin (2 + r), W1p.value (PC j : W1p volume B 2))
    (heqD : ∀ (α : Fin 2) (k : Fin r),
      w1pPartialDerivL α (u (Fin.natAdd 2 k) : W1p volume Ω 2) =
        ∑ j : Fin (2 + r),
          lpMulBound (D α k j) (hD_meas α k j) hMD (hDM α k j)
            (W1p.value (u j : W1p volume Ω 2))) :
    u = 0 := by
  let hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  let D₀ : Lp ℝ 2 (volume.restrict (B : Set ℝ²)) :=
    ∑ j : Fin (2 + r), w1pPartialDerivL 1 (PA₀ j : W1p volume B 2)
  let D₁ : Lp ℝ 2 (volume.restrict (B : Set ℝ²)) :=
    (∑ j : Fin (2 + r), w1pPartialDerivL 1 (PC j : W1p volume B 2)) -
      (∑ j : Fin (2 + r), w1pPartialDerivL 0 (PB₁ j : W1p volume B 2))
  have hW_line0 := crossDeriv_hasWeakLineDerivOn_zero hbB
    (W1p0.extendByZeroL hΩB (u 0)) PA₀ D₀ rfl hU0_pde
  have hW_line1 := crossDeriv_hasWeakLineDerivOn_one hbB
    (W1p0.extendByZeroL hΩB (u 0)) (W1p0.extendByZeroL hΩB (u 1)) PB₁ PC D₁ rfl hU1_pde hU01_pde
  let w : Lp ℝ 2 (volume.restrict (B : Set ℝ²)) :=
    w1pPartialDerivL 1 ((W1p0.extendByZeroL hΩB (u 0) : W1p0 volume B 2) : W1p volume B 2)
  have hw_supp : ∀ᵐ x ∂volume.restrict (B : Set ℝ²),
      x ∉ Metric.closedBall (0 : ℝ²) R → w x = 0 := by
    filter_upwards [extendByZero_w1pPartialDerivL_ae hΩB 1 (u 0),
      coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.nullMeasurableSet hsub
        (w1pPartialDerivL 1 (u 0 : W1p volume Ω 2))] with x h1 h2 hxK
    dsimp only [w]
    rw [h1, h2]
    exact indicator_of_notMem (fun hxΩ ↦ hxK (hclK (subset_closure hxΩ))) _
  let D_vec : Fin 2 → Lp ℝ 2 (volume.restrict (B : Set ℝ²)) :=
    fun α ↦ match α with | 0 => D₀ | 1 => D₁
  have hD_vec : ∀ α : Fin 2, HasWeakLineDerivOn volume B w (D_vec α)
      (EuclideanSpace.single α (1 : ℝ)) := fun α ↦ by
    fin_cases α; exacts [hW_line0, hW_line1]
  exact firstOrderSystemWithShear_core hΩB hbB hV hclV A₀ hA₀ B₁ hB₁ C hC
    MA₀ MB₁ MC hMA₀_nn hMA₀_v hMA₀_d hMB₁_nn hMB₁_v hMC_nn hMC_v
    D hD_meas hMD hDM u (fun j ↦ W1p0.extendByZeroL hΩB (u j))
    (fun j ↦ W1p0.value_extendByZeroL hΩB (u j) ▸
      coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub
        (W1p.value (u j : W1p volume Ω 2)))
    (fun α j ↦ (extendByZero_w1pPartialDerivL_ae hΩB α (u j)).trans
      (coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub _))
    PA₀ PB₁ PC hPA₀_val hPA₀_deriv hPB₁_val hPC_val
    hU0_pde hU1_pde hU01_pde heqD
    (compactSupportLiftW1p0 (isCompact_closedBall (0 : ℝ²) R) hKB w hw_supp D_vec hD_vec)
    (value_compactSupportLiftW1p0 (isCompact_closedBall (0 : ℝ²) R) hKB w hw_supp D_vec
      hD_vec).symm
    (w1pPartialDerivL_compactSupportLiftW1p0 (isCompact_closedBall (0 : ℝ²) R) hKB w hw_supp
      D_vec hD_vec 0)

private lemma add_indicator_w1pPartialDerivL_ae {Ω B : Opens ℝ²} (hΩB : Ω ≤ B)
    (u0 u1 : W1p0 volume Ω 2) (U0 U1 : W1p0 volume B 2)
    (h1' : w1pPartialDerivL 0 (U1 : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (w1pPartialDerivL 0 (u1 : W1p volume Ω 2)) x)
    (h2' : w1pPartialDerivL 1 (U0 : W1p volume B 2) =ᵐ[volume.restrict (B : Set ℝ²)]
      fun x ↦ (Ω : Set ℝ²).indicator (w1pPartialDerivL 1 (u0 : W1p volume Ω 2)) x) :
    w1pPartialDerivL 0 (U1 : W1p volume B 2) + w1pPartialDerivL 1 (U0 : W1p volume B 2) =ᵐ[
      volume.restrict (B : Set ℝ²)]
      extendByZeroLpₗᵢ ℝ volume Ω.isOpen.nullMeasurableSet (SetLike.coe_subset_coe.mpr hΩB)
        (w1pPartialDerivL 0 (u1 : W1p volume Ω 2) + w1pPartialDerivL 1 (u0 : W1p volume Ω 2)) := by
  have hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  have ae_imp_of_ae_Ω {P : ℝ² → Prop} (hP : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), P x) :
      ∀ᵐ x ∂volume.restrict (B : Set ℝ²), x ∈ (Ω : Set ℝ²) → P x :=
    ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hP).filter_mono
      (ae_mono Measure.restrict_le_self)
  filter_upwards [Lp.coeFn_add (w1pPartialDerivL 0 (U1 : W1p volume B 2))
      (w1pPartialDerivL 1 (U0 : W1p volume B 2)),
    h1', h2',
    coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub
      (w1pPartialDerivL 0 (u1 : W1p volume Ω 2) + w1pPartialDerivL 1 (u0 : W1p volume Ω 2)),
    ae_imp_of_ae_Ω
      (Lp.coeFn_add (w1pPartialDerivL 0 (u1 : W1p volume Ω 2))
        (w1pPartialDerivL 1 (u0 : W1p volume Ω 2)))] with x hadd h1 h2 h3 h4
  refine (hadd.trans ((congr_arg₂ (· + ·) h1 h2).trans ?_)).trans h3.symm
  by_cases hxΩ : x ∈ (Ω : Set ℝ²)
  · exact (congr_arg₂ (· + ·) (indicator_of_mem hxΩ _) (indicator_of_mem hxΩ _)).trans
      ((h4 hxΩ).symm.trans (indicator_of_mem hxΩ _).symm)
  · simp only [indicator_of_notMem hxΩ, add_zero]

/-- **Rigidity of coupled first-order linear systems with shear coupling on
`(W^{1,2}_0(Ω))^{2+r}`**: if `u = (u_0, u_1, u_2, ..., u_{1+r}) ∈ (W^{1,2}_0(Ω))^{2+r}` satisfies
`∂_0 u_0 = ∑_j A_{0,j} u_j`, `∂_1 u_1 = ∑_j B_{1,j} u_j`,
`∂_0 u_1 + ∂_1 u_0 = ∑_j C_j u_j` with `C¹` coefficients `A_0, B_1, C` on an open neighborhood `V`
of `closure Ω`, and `∂_α u_{2+k} = ∑_j D_{α,k,j} u_j` (`α ∈ {0, 1}`, `k : Fin r`) with bounded
measurable `D`, then `u = 0`. -/
theorem firstOrderSystemWithShear_eq_zero_of_w1p0 (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {r : ℕ}
    (A₀ : Fin (2 + r) → ℝ² → ℝ) (hA₀ : ∀ j, ContDiffOn ℝ 1 (A₀ j) V)
    (B₁ : Fin (2 + r) → ℝ² → ℝ) (hB₁ : ∀ j, ContDiffOn ℝ 1 (B₁ j) V)
    (C : Fin (2 + r) → ℝ² → ℝ) (hC : ∀ j, ContDiffOn ℝ 1 (C j) V)
    (D : Fin 2 → Fin r → Fin (2 + r) → ℝ² → ℝ)
    (hD_meas : ∀ α k j, AEStronglyMeasurable (D α k j) (volume.restrict (Ω : Set ℝ²)))
    {MD : ℝ} (hMD : 0 ≤ MD)
    (hDM : ∀ α k j, ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |D α k j x| ≤ MD)
    (u : Fin (2 + r) → W1p0 volume Ω 2)
    (heq0 : w1pPartialDerivL 0 (u 0 : W1p volume Ω 2) =
      ∑ j : Fin (2 + r),
        continuousOnClosureMulL hb ((hA₀ j).continuousOn.mono hclV)
          (W1p.value (u j : W1p volume Ω 2)))
    (heq1 : w1pPartialDerivL 1 (u 1 : W1p volume Ω 2) =
      ∑ j : Fin (2 + r),
        continuousOnClosureMulL hb ((hB₁ j).continuousOn.mono hclV)
          (W1p.value (u j : W1p volume Ω 2)))
    (heq01 : w1pPartialDerivL 0 (u 1 : W1p volume Ω 2) +
        w1pPartialDerivL 1 (u 0 : W1p volume Ω 2) =
      ∑ j : Fin (2 + r),
        continuousOnClosureMulL hb ((hC j).continuousOn.mono hclV)
          (W1p.value (u j : W1p volume Ω 2)))
    (heqD : ∀ (α : Fin 2) (k : Fin r),
      w1pPartialDerivL α (u (Fin.natAdd 2 k) : W1p volume Ω 2) =
        ∑ j : Fin (2 + r),
          lpMulBound (D α k j) (hD_meas α k j) hMD (hDM α k j)
            (W1p.value (u j : W1p volume Ω 2))) :
    u = 0 := by
  obtain ⟨R, hRpos, hΩR⟩ := hb.subset_ball_lt 0 0
  let B : Opens ℝ² := ⟨Metric.ball 0 (R + 1), Metric.isOpen_ball⟩
  have hΩB : Ω ≤ B := fun x hx ↦
    Metric.mem_ball.mpr ((Metric.mem_ball.mp (hΩR hx)).trans (by linarith))
  have hclK : closure (Ω : Set ℝ²) ⊆ Metric.closedBall 0 R :=
    closure_minimal (fun x hx ↦ Metric.ball_subset_closedBall (hΩR hx)) Metric.isClosed_closedBall
  have hKB : Metric.closedBall (0 : ℝ²) R ⊆ (B : Set ℝ²) :=
    Metric.closedBall_subset_ball (by linarith)
  have hsub : (Ω : Set ℝ²) ⊆ (B : Set ℝ²) := SetLike.coe_subset_coe.mpr hΩB
  have c1Bound (ψ : ℝ² → ℝ) (hψ : ContDiffOn ℝ 1 ψ V) :
      ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ closure (Ω : Set ℝ²), |ψ x| ≤ M) ∧
        (∀ x ∈ closure (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) := by
    have hcontD : ContinuousOn (fderiv ℝ ψ) V := hψ.continuousOn_fderiv_of_isOpen hV le_rfl
    rcases (closure (Ω : Set ℝ²)).eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun x hx ↦ by rw [hemp] at hx; exact False.elim hx,
        fun x hx ↦ by rw [hemp] at hx; exact False.elim hx⟩
    · obtain ⟨x₁, hx₁, hmax1⟩ := hb.isCompact_closure.exists_isMaxOn hne
        (hψ.continuousOn.norm.mono hclV)
      obtain ⟨x₂, hx₂, hmax2⟩ := hb.isCompact_closure.exists_isMaxOn hne
        (hcontD.norm.mono hclV)
      refine ⟨max ‖ψ x₁‖ ‖fderiv ℝ ψ x₂‖, le_max_of_le_left (norm_nonneg _),
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hle : ‖ψ x‖ ≤ ‖ψ x₁‖ := hmax1 hx
        simpa only [Real.norm_eq_abs] using hle.trans (le_max_left _ _)
      · have hle : ‖fderiv ℝ ψ x‖ ≤ ‖fderiv ℝ ψ x₂‖ := hmax2 hx
        exact hle.trans (le_max_right _ _)
  choose MA₀ hMA₀_nn hMA₀_v hMA₀_d using fun j ↦ c1Bound (A₀ j) (hA₀ j)
  choose MB₁ hMB₁_nn hMB₁_v _ using fun j ↦ c1Bound (B₁ j) (hB₁ j)
  choose MC hMC_nn hMC_v _ using fun j ↦ c1Bound (C j) (hC j)
  have hU0_pde : w1pPartialDerivL 0
      ((W1p0.extendByZeroL hΩB (u 0) : W1p0 volume B 2) : W1p volume B 2) =
      ∑ j : Fin (2 + r),
        W1p.value (prodExtW1p0 hb hΩB hV hclV (A₀ j) (hA₀ j) (u j) : W1p volume B 2) := by
    have h0 := (extendByZero_w1pPartialDerivL_ae hΩB 0 (u 0)).trans
      (EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) ↦
          (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.nullMeasurableSet
            (SetLike.coe_subset_coe.mpr hΩB) f : ℝ² → ℝ)) heq0))
    exact prodExtW1p0_sum_eq hb hΩB hV hclV u A₀ hA₀ _ h0
  have hU1_pde : w1pPartialDerivL 1
      ((W1p0.extendByZeroL hΩB (u 1) : W1p0 volume B 2) : W1p volume B 2) =
      ∑ j : Fin (2 + r),
        W1p.value (prodExtW1p0 hb hΩB hV hclV (B₁ j) (hB₁ j) (u j) : W1p volume B 2) := by
    have h1 := (extendByZero_w1pPartialDerivL_ae hΩB 1 (u 1)).trans
      (EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) ↦
          (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.nullMeasurableSet
            (SetLike.coe_subset_coe.mpr hΩB) f : ℝ² → ℝ)) heq1))
    exact prodExtW1p0_sum_eq hb hΩB hV hclV u B₁ hB₁ _ h1
  have hU01_pde : w1pPartialDerivL 0
      ((W1p0.extendByZeroL hΩB (u 1) : W1p0 volume B 2) : W1p volume B 2) +
      w1pPartialDerivL 1
        ((W1p0.extendByZeroL hΩB (u 0) : W1p0 volume B 2) : W1p volume B 2) =
      ∑ j : Fin (2 + r),
        W1p.value (prodExtW1p0 hb hΩB hV hclV (C j) (hC j) (u j) : W1p volume B 2) :=
    prodExtW1p0_sum_eq hb hΩB hV hclV u C hC _
      ((add_indicator_w1pPartialDerivL_ae hΩB (u 0) (u 1) _ _
        ((extendByZero_w1pPartialDerivL_ae hΩB 0 (u 1)).trans
          (coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub _))
        ((extendByZero_w1pPartialDerivL_ae hΩB 1 (u 0)).trans
          (coeFn_extendByZeroLpₗᵢ (μ := volume) ℝ Ω.isOpen.nullMeasurableSet hsub _))).trans
        (EventuallyEq.of_eq (congrArg
          (fun f : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) ↦
            (extendByZeroLpₗᵢ ℝ volume Ω.isOpen.nullMeasurableSet hsub f : ℝ² → ℝ)) heq01)))
  exact firstOrderSystemWithShear_buildW0 hΩB Metric.isBounded_ball hV hclV hclK hKB
    A₀ hA₀ B₁ hB₁ C hC
    MA₀ MB₁ MC hMA₀_nn hMA₀_v hMA₀_d hMB₁_nn hMB₁_v hMC_nn hMC_v
    D hD_meas hMD hDM u
    (fun j ↦ prodExtW1p0 hb hΩB hV hclV (A₀ j) (hA₀ j) (u j))
    (fun j ↦ prodExtW1p0 hb hΩB hV hclV (B₁ j) (hB₁ j) (u j))
    (fun j ↦ prodExtW1p0 hb hΩB hV hclV (C j) (hC j) (u j))
    (fun j ↦ prodExtW1p0_value_ae hb hΩB hV hclV (A₀ j) (hA₀ j) (u j))
    (fun j ↦ prodExtW1p0_deriv_ae hb hΩB hV hclV (A₀ j) (hA₀ j) 1 (u j))
    (fun j ↦ prodExtW1p0_value_ae hb hΩB hV hclV (B₁ j) (hB₁ j) (u j))
    (fun j ↦ prodExtW1p0_value_ae hb hΩB hV hclV (C j) (hC j) (u j))
    hU0_pde hU1_pde hU01_pde heqD

end FirstOrderSystemWithShear

end ParametricSurface

end

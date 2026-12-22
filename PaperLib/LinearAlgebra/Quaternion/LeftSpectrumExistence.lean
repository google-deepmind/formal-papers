/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Quaternion.LeftEigenvalue

import PaperLib.LinearAlgebra.Quaternion.SymplecticFibration
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup

/-!
# Wood's Theorem on Existence of Quaternionic Left Eigenvalues

This module proves **Wood's theorem (1985)** over the real division algebra
$\mathbb{H} = \mathbb{H}[\mathbb{R}]$ under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): every square quaternionic matrix $A \in M_n(\mathbb{H})$ on a nonempty finite index
type $n$ possesses a nonempty left spectrum `A.quatLeftSpectrum`
(`PaperLib.Matrix.nonempty_quatLeftSpectrum`, `PaperLib.Matrix.exists_isQuatLeftEigenpair`).

If $\sigma_{\mathrm{L}}(A)$ were empty, $q I_d - A$ would remain invertible throughout
$\mathbb{H}$, and composing radial/affine deformations with the continuous right Gram--Schmidt
retraction `Matrix.quatGramSchmidtRetract` would make the scalar diagonal map
$\delta_d : S^3 \to \mathrm{Sp}(d)$, $q \mapsto q I_d$, nullhomotopic on $\pi_3$. On the other
hand, $\pi_3$-injectivity of corner block stabilization
(`Matrix.injective_homotopyGroupMap_quatUnitaryBlockSuccHom`), basepoint-preserving planar
rotations exchanging diagonal slots, and the Eckmann--Hilton law on $\pi_3(\mathrm{Sp}(d))$ express
$(\delta_d)_*(\gamma) = (\varepsilon_{d - 1})_*(\gamma^d)$, contradicting $\pi_3(S^3) \cong
\mathbb{Z}$ for $d \ge 1$.

## Main results

* `PaperLib.Matrix.nonempty_quatLeftSpectrum`: Wood's theorem that `A.quatLeftSpectrum` is
  nonempty for every $A \in M_n(\mathbb{H})$ on a nonempty finite index type $n$.
* `PaperLib.Matrix.exists_isQuatLeftEigenpair`: eigenpair existence form of Wood's theorem.

## References

* R. M. W. Wood, *Quaternionic eigenvalues*, Bull. London Math. Soc. **17** (1985), no. 2,
  137–138, `doi:10.1112/blms/17.2.137`.
* Andrew Baker, *Right eigenvalues for quaternionic matrices: A topological approach*, Linear
  Algebra Appl. **286** (1999), no. 1–3, 303–309, `doi:10.1016/s0024-3795(98)10181-7`.
* Leiba Rodman, *Topics in Quaternion Linear Algebra*, Princeton University Press, Princeton, NJ,
  2014, ISBN 978-0-691-16185-3, `doi:10.23943/princeton/9780691161853.001.0001`.
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics **218**,
  Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.
* Michael Sebek, *Computing Left Eigenvalues of Quaternion Matrices*, arXiv:2603.00018 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion Matrix unitInterval Topology Topology.Homotopy
open Topology.Homotopy

namespace PaperLib.Matrix

open _root_.Matrix

noncomputable section

private abbrev SpGroup (d : ℕ) := unitary (Matrix (Fin d) (Fin d) ℍ[ℝ])

private abbrev S3 := Metric.sphere (0 : ℍ[ℝ]) 1

private theorem map_coe_mul_map_coe_local {m n p : Type*} [Fintype n] (M : Matrix m n ℝ)
    (N : Matrix n p ℝ) :
    M.map ((↑) : ℝ → ℍ[ℝ]) * N.map ((↑) : ℝ → ℍ[ℝ]) = (M * N).map ((↑) : ℝ → ℍ[ℝ]) :=
  _root_.Matrix.ext fun i k ↦ by
    simp only [_root_.Matrix.mul_apply, map_apply, ← Quaternion.algebraMap_def, map_sum, map_mul]

private theorem spGroup_coe_inv {d : ℕ} (U : SpGroup d) : (U⁻¹).val = star U.val := by
  have h1 : (U⁻¹).val * U.val = 1 := Subtype.ext_iff.mp (inv_mul_cancel U)
  calc (U⁻¹).val = (U⁻¹).val * (U.val * star U.val) := by rw [U.property.2, mul_one]
    _ = ((U⁻¹).val * U.val) * star U.val := (_root_.Matrix.mul_assoc _ _ _).symm
    _ = star U.val := by rw [h1, one_mul]

private theorem continuousInv_spGroup (d : ℕ) : ContinuousInv (SpGroup d) where
  continuous_inv := by
    rw [continuous_induced_rng]
    exact (continuous_star.comp continuous_subtypeVal).congr fun U ↦ (spGroup_coe_inv U).symm

private theorem s3_star_mul_self (q : S3) : star (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, ← Quaternion.coe_one, Quaternion.coe_inj,
    Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.mp q.property, one_mul]

private theorem s3_mul_star_self (q : S3) : (q : ℍ[ℝ]) * star (q : ℍ[ℝ]) = 1 := by
  simpa using s3_star_mul_self ⟨star (q : ℍ[ℝ]), by
    rw [mem_sphere_zero_iff_norm, norm_star]; exact mem_sphere_zero_iff_norm.mp q.property⟩

private theorem diagonal_mem_spGroup {d : ℕ} {f : Fin d → ℍ[ℝ]} (hf : ∀ i, ‖f i‖ = 1) :
    diagonal f ∈ SpGroup d := by
  rw [Unitary.mem_iff, star_eq_conjTranspose]
  have hconj : (diagonal f)ᴴ = diagonal (star f) :=
    _root_.Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hconj, diagonal_mul_diagonal, diagonal_mul_diagonal]
  refine ⟨_root_.Matrix.ext fun i j ↦ ?_, _root_.Matrix.ext fun i j ↦ ?_⟩ <;>
    (by_cases hij : i = j
     · subst hij
       have hq : f i ∈ S3 := mem_sphere_zero_iff_norm.mpr (hf i)
       simp [s3_star_mul_self ⟨f i, hq⟩, s3_mul_star_self ⟨f i, hq⟩, one_apply_eq]
     · simp [hij, one_apply_ne hij])

/-! ### Nullhomotopy of $\delta_d : S^3 \to \mathrm{Sp}(d)$ under empty left spectrum -/

private def s3Base : S3 := ⟨1, by simp⟩

private theorem isUnit_scalarMulDiag {d : ℕ} {r : ℝ} (hr : r ≠ 0) (q : S3) :
    IsUnit (diagonal fun _ : Fin d ↦ r • (q : ℍ[ℝ])) := by
  refine ⟨⟨diagonal fun _ ↦ r • (q : ℍ[ℝ]),
    diagonal fun _ ↦ r⁻¹ • star (q : ℍ[ℝ]), ?_, ?_⟩, rfl⟩ <;>
  · rw [diagonal_mul_diagonal]; refine _root_.Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, one_apply_eq]; rw [smul_mul_smul_comm]
      first | rw [mul_inv_cancel₀ hr, s3_mul_star_self q, one_smul]
            | rw [inv_mul_cancel₀ hr, s3_star_mul_self q, one_smul]
    · simp [hij, one_apply_ne hij]

private def scalarDiagSp (d : ℕ) : C(S3, SpGroup d) where
  toFun q := ⟨diagonal fun _ : Fin d ↦ (q : ℍ[ℝ]),
    diagonal_mem_spGroup fun _ ↦ mem_sphere_zero_iff_norm.mp q.property⟩
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using continuous_subtypeVal
    · simpa [diagonal_apply_ne _ hij] using continuous_const) _

private theorem scalarDiagSp_s3Base (d : ℕ) : scalarDiagSp d s3Base = 1 :=
  Subtype.ext (_root_.Matrix.ext fun i j ↦ by
    by_cases hij : i = j <;> simp [scalarDiagSp, s3Base, hij])

private theorem isUnit_one_sub_of_quatSpectralNorm_lt_one {d : ℕ}
    {X : Matrix (Fin d) (Fin d) ℍ[ℝ]} (hX : X.quatSpectralNorm < 1) : IsUnit (1 - X) := by
  by_contra hnot
  obtain ⟨x, hx⟩ := mem_quatLeftSpectrum_iff.mp (zero_mem_quatLeftSpectrum_iff.mpr hnot)
  rcases isQuatLeftEigenpair_iff.mp hx with ⟨hx0, hx⟩
  have hx_eq : X *ᵥ x = x := by
    have h1 : (1 - X) *ᵥ x = 0 := by simpa using hx
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at h1; exact h1.symm
  have hpos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr fun h ↦ hx0 (WithLp.toLp_injective 2 h)
  have hle := norm_mulVec_le_quatSpectralNorm X x
  rw [hx_eq] at hle; have hlt := mul_lt_mul_of_pos_right hX hpos; rw [one_mul] at hlt; linarith

private def normalizeSphereMap {d : ℕ} (f : C(S3, SpGroup d)) : C(S3, SpGroup d) where
  toFun q := (f s3Base)⁻¹ * f q
  continuous_toFun := by
    have : ContinuousInv (SpGroup d) := continuousInv_spGroup d
    exact continuous_const.mul f.continuous

private theorem normalizeSphereMap_s3Base {d : ℕ} (f : C(S3, SpGroup d)) :
    normalizeSphereMap f s3Base = 1 := inv_mul_cancel (f s3Base)

private theorem homotopyGroup_map_normalize_eq_of_free_homotopy {d : ℕ}
    (H : C(I × S3, SpGroup d)) (a : HomotopyGroup (Fin 3) S3 s3Base) :
    HomotopyGroup.map (normalizeSphereMap (H.curry 0))
        (normalizeSphereMap_s3Base (H.curry 0)) a =
      HomotopyGroup.map (normalizeSphereMap (H.curry 1))
        (normalizeSphereMap_s3Base (H.curry 1)) a := by
  have : ContinuousInv (SpGroup d) := continuousInv_spGroup d
  let Ht : C(I × S3, SpGroup d) :=
    ⟨fun p ↦ (H (p.1, s3Base))⁻¹ * H p,
      ((H.continuous.comp (continuous_fst.prodMk continuous_const)).inv).mul H.continuous⟩
  induction a using Quotient.inductionOn with
  | h γ =>
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
    refine Quotient.sound (GenLoop.homotopic_of_continuousMap
      ⟨fun p ↦ Ht (p.1, γ.val p.2),
        Ht.continuous.comp (continuous_fst.prodMk (γ.val.continuous.comp continuous_snd))⟩
      (fun x ↦ by
        rw [GenLoop.map_apply]
        change (H (0, s3Base))⁻¹ * H (0, γ.val x) =
          (H.curry 0 s3Base)⁻¹ * H.curry 0 (γ.val x); rfl)
      (fun x ↦ by
        rw [GenLoop.map_apply]
        change (H (1, s3Base))⁻¹ * H (1, γ.val x) =
          (H.curry 1 s3Base)⁻¹ * H.curry 1 (γ.val x); rfl)
      (fun t z hz ↦ by simp [Ht, GenLoop.boundary γ z hz, inv_mul_cancel]))

private def gsDiagSubHomotopy {d : ℕ} (A : Matrix (Fin d) (Fin d) ℍ[ℝ])
    (f : C(I × S3, ℝ)) (g : C(I × S3, ℝ))
    (hu : ∀ p, IsUnit (diagonal (fun _ : Fin d ↦ f p • (p.2 : ℍ[ℝ])) - g p • A)) :
    C(I × S3, SpGroup d) where
  toFun p :=
    quatGramSchmidtRetract d ⟨diagonal (fun _ : Fin d ↦ f p • (p.2 : ℍ[ℝ])) - g p • A, hu p⟩
  continuous_toFun := (continuous_quatGramSchmidtRetract d).comp (Continuous.subtype_mk
    ((continuous_matrix fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq]
        exact f.continuous.smul (continuous_subtypeVal.comp continuous_snd)
      · simpa [diagonal_apply_ne _ hij] using continuous_const).sub
        (g.continuous.smul continuous_const)) _)

private theorem homotopyGroup_scalarDiagSp_eq_one_of_empty {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℍ[ℝ]} (hA : A.quatLeftSpectrum = ∅)
    (a : HomotopyGroup (Fin 3) S3 s3Base) :
    HomotopyGroup.map (scalarDiagSp d) (scalarDiagSp_s3Base d) a = 1 := by
  -- Step 1: every `μ I_d - A` is a unit, and `R = ‖A‖₂ + 1` dominates `A`.
  have hM_unit : ∀ μ : ℍ[ℝ], IsUnit (diagonal (fun _ : Fin d ↦ μ) - A) := fun μ ↦ by
    have hnot : μ ∉ A.quatLeftSpectrum := by simp [hA]
    rw [mem_quatLeftSpectrum_iff_not_isUnit, not_not] at hnot; simpa [neg_sub] using hnot.neg
  set R : ℝ := A.quatSpectralNorm + 1
  have hR_pos : 0 < R := by linarith [quatSpectralNorm_nonneg A]
  have ht : Continuous fun p : I × S3 ↦ (p.1 : ℝ) := continuous_subtypeVal.comp continuous_fst
  -- Step 2: construct the three Gram-Schmidt-retracted homotopies from `M(0)` to `δ_d`.
  let H1 := gsDiagSubHomotopy A ⟨fun p ↦ (p.1 : ℝ) * R, ht.mul continuous_const⟩
    (ContinuousMap.const _ 1) fun p ↦ by simpa using hM_unit (((p.1 : ℝ) * R) • (p.2 : ℍ[ℝ]))
  have hH2_unit : ∀ p : I × S3,
      IsUnit (diagonal (fun _ : Fin d ↦ R • (p.2 : ℍ[ℝ])) - (p.1 : ℝ) • A) := fun p ↦ by
    obtain ⟨uD, huD⟩ := isUnit_scalarMulDiag (d := d) hR_pos.ne' p.2
    let Dinv : Matrix (Fin d) (Fin d) ℍ[ℝ] := diagonal fun _ ↦ R⁻¹ • star (p.2 : ℍ[ℝ])
    have hDDinv : uD.val * Dinv = 1 := by
      rw [huD, diagonal_mul_diagonal]; refine _root_.Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, one_apply_eq]
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hR_pos.ne', s3_mul_star_self p.2, one_smul]
      · simp [hij, one_apply_ne hij]
    rw [← huD, show uD.val - (p.1 : ℝ) • A = uD.val * (1 - Dinv * ((p.1 : ℝ) • A)) by
      rw [mul_sub, mul_one, ← _root_.Matrix.mul_assoc, hDDinv, one_mul]]
    refine uD.isUnit.mul (isUnit_one_sub_of_quatSpectralNorm_lt_one ?_)
    have hDinv_norm : Dinv.quatSpectralNorm ≤ R⁻¹ := by
      rw [quatSpectralNorm_diagonal, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      intro i; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_star,
        mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
    have hsA_norm : ((p.1 : ℝ) • A).quatSpectralNorm ≤ A.quatSpectralNorm := by
      rw [quatSpectralNorm_smul, abs_of_nonneg p.1.property.1]
      exact mul_le_of_le_one_left (quatSpectralNorm_nonneg A) p.1.property.2
    calc (Dinv * ((p.1 : ℝ) • A)).quatSpectralNorm
          ≤ Dinv.quatSpectralNorm * ((p.1 : ℝ) • A).quatSpectralNorm :=
            quatSpectralNorm_mul_le _ _
      _ ≤ R⁻¹ * A.quatSpectralNorm := mul_le_mul hDinv_norm hsA_norm
            (quatSpectralNorm_nonneg _) (inv_nonneg.mpr hR_pos.le)
      _ < 1 := by rw [inv_mul_lt_one₀ hR_pos]; linarith
  let H2 := gsDiagSubHomotopy A (ContinuousMap.const _ R) ⟨fun p ↦ (p.1 : ℝ), ht⟩ hH2_unit
  let H3 := gsDiagSubHomotopy A
    ⟨fun p ↦ (1 - (p.1 : ℝ)) * R + (p.1 : ℝ),
      ((continuous_const.sub ht).mul continuous_const).add ht⟩
    (ContinuousMap.const _ 0) fun p ↦ by
      simpa using isUnit_scalarMulDiag (d := d) (r := (1 - (p.1 : ℝ)) * R + (p.1 : ℝ)) (by
        have h1 : 0 ≤ (1 - (p.1 : ℝ)) * R := mul_nonneg (sub_nonneg.mpr p.1.property.2) hR_pos.le
        rcases eq_or_lt_of_le p.1.property.1 with h0 | hpos
        · simp [← h0, hR_pos.ne']
        · linarith) p.2
  -- Step 3: match the endpoints of `H1`, `H2`, `H3` and transport triviality on `π₃`.
  have h10 : normalizeSphereMap (H1.curry 0) = ContinuousMap.const S3 1 :=
    ContinuousMap.ext fun q ↦ by
      have hconst : H1 (0, q) = H1 (0, s3Base) :=
        Subtype.ext (_root_.Matrix.ext fun i j ↦ by simp [H1, gsDiagSubHomotopy])
      change (H1 (0, s3Base))⁻¹ * H1 (0, q) = 1; rw [hconst, inv_mul_cancel]
  have h12 : H1.curry 1 = H2.curry 1 :=
    ContinuousMap.ext fun q ↦
      Subtype.ext (_root_.Matrix.ext fun i j ↦ by simp [H1, H2, gsDiagSubHomotopy])
  have h23 : H2.curry 0 = H3.curry 0 :=
    ContinuousMap.ext fun q ↦
      Subtype.ext (_root_.Matrix.ext fun i j ↦ by simp [H2, H3, gsDiagSubHomotopy])
  have h31 : H3.curry 1 = scalarDiagSp d := ContinuousMap.ext fun q ↦ by
    have hunit : IsUnit (scalarDiagSp d q).val := by
      simpa [scalarDiagSp] using isUnit_scalarMulDiag (d := d) one_ne_zero q
    have hq : (H3.curry 1) q = quatGramSchmidtRetract d ⟨(scalarDiagSp d q).val, hunit⟩ :=
      Subtype.ext (_root_.Matrix.ext fun i j ↦ by simp [H3, gsDiagSubHomotopy, scalarDiagSp])
    rw [hq]; exact quatGramSchmidtRetract_of_mem_unitary (scalarDiagSp d q).property hunit
  have h0_one : HomotopyGroup.map (normalizeSphereMap (H1.curry 0))
      (normalizeSphereMap_s3Base (H1.curry 0)) a = 1 := by
    rw [HomotopyGroup.map_congr h10 (normalizeSphereMap_s3Base _) rfl]
    exact HomotopyGroup.map_continuousMap_const_apply_eq_one 1 rfl a
  have h_end : HomotopyGroup.map (normalizeSphereMap (H3.curry 1))
        (normalizeSphereMap_s3Base (H3.curry 1)) a =
      HomotopyGroup.map (scalarDiagSp d) (scalarDiagSp_s3Base d) a :=
    HomotopyGroup.map_congr (by
      rw [h31]; refine ContinuousMap.ext fun q ↦ Subtype.ext (_root_.Matrix.ext fun i j ↦ ?_)
      change ((scalarDiagSp d s3Base)⁻¹ * scalarDiagSp d q).val i j =
        (scalarDiagSp d q).val i j
      rw [scalarDiagSp_s3Base, inv_one, one_mul]) _ _ a
  rw [← h_end, ← homotopyGroup_map_normalize_eq_of_free_homotopy H3 a,
    HomotopyGroup.map_congr (congr_arg normalizeSphereMap h23).symm
      (normalizeSphereMap_s3Base _) (normalizeSphereMap_s3Base _) a,
    homotopyGroup_map_normalize_eq_of_free_homotopy H2 a,
    HomotopyGroup.map_congr (congr_arg normalizeSphereMap h12).symm
      (normalizeSphereMap_s3Base _) (normalizeSphereMap_s3Base _) a,
    ← homotopyGroup_map_normalize_eq_of_free_homotopy H1 a, h0_one]

/-! ### Slot embeddings, planar rotations, Eckmann--Hilton, and Wood's theorem -/

private def slotSp (d : ℕ) (r : Fin d) : C(S3, SpGroup d) where
  toFun q := ⟨diagonal fun i ↦ if i = r then (q : ℍ[ℝ]) else 1,
    diagonal_mem_spGroup fun i ↦ by
      by_cases hi : i = r <;> simp [hi, mem_sphere_zero_iff_norm.mp q.property]⟩
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i j ↦ by
    by_cases hij : i = j
    · subst hij; by_cases hir : i = r
      · subst hir; simpa using continuous_subtypeVal
      · simpa [hir] using continuous_const
    · simpa [diagonal_apply_ne _ hij] using continuous_const) _

private theorem slotSp_s3Base (d : ℕ) (r : Fin d) : slotSp d r s3Base = 1 :=
  Subtype.ext (_root_.Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; by_cases hir : i = r <;> simp [slotSp, s3Base, hir, one_apply_eq]
    · simp [slotSp, hij, one_apply_ne hij])

private def s3HomeoSpOne : S3 ≃ₜ SpGroup 1 where
  toFun := slotSp 1 0
  invFun U := ⟨U.val 0 0, by
    rw [mem_sphere_zero_iff_norm]
    have h := congr_fun (congr_fun U.property.1 0) 0
    rw [star_eq_conjTranspose, _root_.Matrix.mul_apply, Finset.univ_unique,
      Finset.sum_singleton] at h
    simp only [conjTranspose_apply, one_apply_eq, Quaternion.star_mul_self,
      ← Quaternion.coe_one, Quaternion.coe_inj, Quaternion.normSq_eq_norm_mul_self] at h
    change ‖U.val 0 0‖ * ‖U.val 0 0‖ = 1 at h; nlinarith [norm_nonneg (U.val 0 0)]⟩
  left_inv q := Subtype.ext (by simp [slotSp])
  right_inv U := Subtype.ext (_root_.Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j; simp [slotSp])
  continuous_toFun := (slotSp 1 0).continuous_toFun
  continuous_invFun := by
    rw [continuous_induced_rng]
    exact (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp continuous_subtypeVal

private theorem injective_homotopyGroupMap_slotSp_zero_one :
    Function.Injective
      (HomotopyGroup.map (N := Fin 3) (slotSp 1 0) (slotSp_s3Base 1 0)) := by
  have hbase : s3HomeoSpOne s3Base = 1 := slotSp_s3Base 1 0
  have hmap : (⟨s3HomeoSpOne, s3HomeoSpOne.continuous⟩ : C(S3, SpGroup 1)) = slotSp 1 0 :=
    ContinuousMap.ext fun _ ↦ rfl
  have heq : HomotopyGroup.map (N := Fin 3) (slotSp 1 0) (slotSp_s3Base 1 0) =
      HomotopyGroup.homeomorphEquivOfEq s3HomeoSpOne hbase :=
    funext fun a ↦ by
      rw [HomotopyGroup.homeomorphEquivOfEq_apply]
      exact HomotopyGroup.map_congr hmap.symm (slotSp_s3Base 1 0) hbase a
  rw [heq]; exact (HomotopyGroup.homeomorphEquivOfEq s3HomeoSpOne hbase).injective

private theorem blockSuccHom_comp_slotSp (k : ℕ) (r : Fin (k + 1)) :
    (⟨quatUnitaryBlockSuccHom (k + 1), continuous_quatUnitaryBlockSuccHom (k + 1)⟩ :
      C(SpGroup (k + 1), SpGroup (k + 2))).comp (slotSp (k + 1) r) =
      slotSp (k + 2) r.succ := by
  refine ContinuousMap.ext fun q ↦ Subtype.ext (_root_.Matrix.ext fun i j ↦ ?_)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, quatUnitaryBlockSuccHom_apply]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [unitaryProdBlockSucc_apply_zero_zero, slotSp, (Fin.succ_ne_zero r).symm]
  · simp [unitaryProdBlockSucc_apply_zero_succ, slotSp, (Fin.succ_ne_zero j').symm]
  · simp [unitaryProdBlockSucc_apply_succ_zero, slotSp, Fin.succ_ne_zero i']
  · rw [unitaryProdBlockSucc_apply_succ_succ]
    by_cases hij : i' = j'
    · subst hij; by_cases hir : i' = r <;> simp [slotSp, hir, Fin.succ_inj]
    · simp [slotSp, hij, Fin.succ_inj.ne.mpr hij]

private theorem injective_homotopyGroupMap_slotSp_last :
    ∀ m : ℕ, Function.Injective
      (HomotopyGroup.map (N := Fin 3) (slotSp (m + 1) (Fin.last m))
        (slotSp_s3Base (m + 1) (Fin.last m)))
  | 0 => injective_homotopyGroupMap_slotSp_zero_one
  | m + 1 => by
    have hcomp :
        HomotopyGroup.map (N := Fin 3) (slotSp (m + 2) (Fin.last (m + 1)))
            (slotSp_s3Base (m + 2) (Fin.last (m + 1))) =
          HomotopyGroup.map (N := Fin 3)
              ⟨quatUnitaryBlockSuccHom (m + 1), continuous_quatUnitaryBlockSuccHom (m + 1)⟩
              (map_one (quatUnitaryBlockSuccHom (m + 1))) ∘
            HomotopyGroup.map (N := Fin 3) (slotSp (m + 1) (Fin.last m))
              (slotSp_s3Base (m + 1) (Fin.last m)) := by
      simpa [Fin.succ_last] using (HomotopyGroup.map_comp_map_of_comp_eq
        (blockSuccHom_comp_slotSp m (Fin.last m)) (map_one (quatUnitaryBlockSuccHom (m + 1)))
        (slotSp_s3Base (m + 1) (Fin.last m)) (slotSp_s3Base (m + 2) (Fin.last (m + 1)))).symm
    rw [hcomp]
    exact (injective_homotopyGroupMap_quatUnitaryBlockSuccHom (m + 1)).comp
      (injective_homotopyGroupMap_slotSp_last m)

private def rotReal {d : ℕ} (r s : Fin d) (θ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  _root_.Matrix.of fun i j ↦
    if i = r then (if j = r then Real.cos θ else if j = s then -Real.sin θ else 0)
    else if i = s then (if j = r then Real.sin θ else if j = s then Real.cos θ else 0)
    else if i = j then 1 else 0

private theorem rotReal_transpose {d : ℕ} {r s : Fin d} (hrs : r ≠ s) (θ : ℝ) :
    (rotReal r s θ)ᵀ = rotReal r s (-θ) := by
  ext i j
  simp only [transpose_apply, rotReal, of_apply, Real.cos_neg, Real.sin_neg, neg_neg]
  by_cases hir : i = r <;> by_cases his : i = s <;> by_cases hjr : j = r <;> by_cases hjs : j = s
  all_goals first
    | exact (hrs (hir.symm.trans his)).elim
    | exact (hrs (hjr.symm.trans hjs)).elim
    | simp [hir, his, hjr, hjs, hrs.symm, eq_comm]

private theorem rotReal_mul_transpose {d : ℕ} {r s : Fin d} (hrs : r ≠ s) (θ : ℝ) :
    rotReal r s θ * (rotReal r s θ)ᵀ = 1 := by
  ext i j
  have hs : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
  rw [_root_.Matrix.mul_apply, _root_.Matrix.one_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase (Finset.univ.erase r) _ hs]
  simp only [transpose_apply]
  have htail : ∑ k ∈ (Finset.univ.erase r).erase s, rotReal r s θ i k * rotReal r s θ j k =
      if i ≠ r ∧ i ≠ s ∧ i = j then 1 else 0 := by
    by_cases hir : i = r
    · subst hir; split_ifs with h; · exact (h.1 rfl).elim
      exact Finset.sum_eq_zero fun k hk ↦ by
        simp [rotReal, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
          (Finset.mem_erase.mp hk).1]
    · by_cases his : i = s
      · subst his; split_ifs with h; · exact (h.2.1 rfl).elim
        exact Finset.sum_eq_zero fun k hk ↦ by
          simp [rotReal, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
            (Finset.mem_erase.mp hk).1, hrs.symm]
      · by_cases hij : i = j
        · subst hij; split_ifs with h
          · rw [Finset.sum_eq_single i]
            · simp [rotReal, hir, his]
            · intro k _ hki; simp [rotReal, hir, his, hki.symm]
            · intro hi; exact (hi (Finset.mem_erase.mpr
                ⟨his, Finset.mem_erase.mpr ⟨hir, Finset.mem_univ i⟩⟩)).elim
          · exact (h ⟨hir, his, rfl⟩).elim
        · split_ifs with h; · exact (hij h.2.2).elim
          exact Finset.sum_eq_zero fun k _ ↦ by
            by_cases hki : i = k
            · subst hki; simp [rotReal, hir, his, Ne.symm hij]
            · simp [rotReal, hir, his, hki]
  rw [htail]
  by_cases hir : i = r
  · by_cases hjr : j = r
    · simp only [hir, hjr, rotReal, of_apply, ↓reduceIte, hrs.symm, ne_eq,
        not_true_eq_false, false_and, add_zero]
      simpa [sq] using Real.cos_sq_add_sin_sq θ
    · by_cases hjs : j = s
      · simp only [hir, hjs, rotReal, of_apply, ↓reduceIte, hrs, hrs.symm, ne_eq,
          not_true_eq_false, false_and, add_zero]
        ring
      · simp [hir, rotReal, hjr, hjs, Ne.symm hjr]
  · by_cases his : i = s
    · by_cases hjr : j = r
      · simp only [his, hjr, rotReal, of_apply, ↓reduceIte, hrs.symm, ne_eq,
          not_true_eq_false, and_false, add_zero]
        ring
      · by_cases hjs : j = s
        · simp only [his, hjs, rotReal, of_apply, ↓reduceIte, hrs.symm, ne_eq]
          simpa [sq] using Real.sin_sq_add_cos_sq θ
        · simp [his, rotReal, hrs.symm, hjr, hjs, Ne.symm hjs]
    · by_cases hjr : j = r
      · simp [rotReal, hir, his, hjr]
      · by_cases hjs : j = s
        · simp [rotReal, hir, his, hjs, hrs.symm]
        · by_cases hij : i = j <;> simp [rotReal, hir, his, hjr, hjs, hij]

private def rotSp {d : ℕ} {r s : Fin d} (hrs : r ≠ s) (θ : ℝ) : SpGroup d :=
  ⟨(rotReal r s θ).map ((↑) : ℝ → ℍ[ℝ]), by
    rw [Unitary.mem_iff, star_eq_conjTranspose]
    have hconj : ((rotReal r s θ).map ((↑) : ℝ → ℍ[ℝ]))ᴴ =
        (rotReal r s θ)ᵀ.map ((↑) : ℝ → ℍ[ℝ]) :=
      _root_.Matrix.ext fun i j ↦ by simp
    have h1 : rotReal r s (-θ) * rotReal r s θ = 1 := by
      simpa [rotReal_transpose hrs (-θ)] using rotReal_mul_transpose hrs (-θ)
    have h2 : rotReal r s θ * rotReal r s (-θ) = 1 := by
      simpa [rotReal_transpose hrs θ] using rotReal_mul_transpose hrs θ
    rw [hconj, map_coe_mul_map_coe_local, rotReal_transpose hrs θ, map_coe_mul_map_coe_local,
      h1, h2]
    refine ⟨?_, ?_⟩ <;>
      (refine _root_.Matrix.ext fun i j ↦ ?_; by_cases hij : i = j
       · subst hij; simp [one_apply_eq]
       · simp [one_apply_ne hij])⟩

private theorem rotSp_conj_slotSp_pi_div_two {d : ℕ} {r s : Fin d} (hrs : r ≠ s) (q : S3) :
    rotSp hrs (Real.pi / 2) * slotSp d s q * (rotSp hrs (Real.pi / 2))⁻¹ = slotSp d r q := by
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (_root_.Matrix.ext fun i j ↦ ?_)
  change ((rotReal r s (Real.pi / 2)).map ((↑) : ℝ → ℍ[ℝ]) *
      diagonal (fun k ↦ if k = s then (q : ℍ[ℝ]) else 1)) i j =
    (diagonal (fun k ↦ if k = r then (q : ℍ[ℝ]) else 1) *
      (rotReal r s (Real.pi / 2)).map ((↑) : ℝ → ℍ[ℝ])) i j
  rw [_root_.Matrix.mul_diagonal, _root_.Matrix.diagonal_mul, map_apply]
  by_cases hir : i = r <;> by_cases his : i = s <;> by_cases hjr : j = r <;> by_cases hjs : j = s
  all_goals first
    | exact (hrs (hir.symm.trans his)).elim
    | exact (hrs (hjr.symm.trans hjs)).elim
    | simp [rotReal, hir, his, hjr, hjs, hrs, hrs.symm, Real.cos_pi_div_two, Real.sin_pi_div_two]

private theorem homotopyGroup_map_slotSp_eq {d : ℕ} (r s : Fin d) :
    HomotopyGroup.map (N := Fin 3) (slotSp d s) (slotSp_s3Base d s) =
      HomotopyGroup.map (N := Fin 3) (slotSp d r) (slotSp_s3Base d r) := by
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  · have : ContinuousInv (SpGroup d) := continuousInv_spGroup d
    have h_coe : Continuous ((↑) : ℝ → ℍ[ℝ]) :=
      (Algebra.linearMap ℝ ℍ[ℝ]).continuous_of_finiteDimensional
    let γ : I → SpGroup d := fun t ↦ rotSp hrs (Real.pi / 2 * (t : ℝ))
    have hγ_cont : Continuous γ := Continuous.subtype_mk (continuous_matrix fun i j ↦
      h_coe.comp (by dsimp [rotReal]; split_ifs <;> fun_prop)) _
    let H : C(I × S3, SpGroup d) :=
      ⟨fun p ↦ γ p.1 * slotSp d s p.2 * (γ p.1)⁻¹,
        ((hγ_cont.comp continuous_fst).mul ((slotSp d s).continuous.comp continuous_snd)).mul
          ((hγ_cont.comp continuous_fst).inv)⟩
    have h0 : H.curry 0 = slotSp d s := ContinuousMap.ext fun q ↦ by
      have hγ0 : γ 0 = 1 := Subtype.ext (_root_.Matrix.ext fun a b ↦ by
        change (rotReal r s (Real.pi / 2 * (0 : ℝ)) a b : ℍ[ℝ]) = (1 : Matrix _ _ ℍ[ℝ]) a b
        rw [mul_zero]
        by_cases hab : a = b
        · subst hab
          by_cases har : a = r
          · subst har; simp [rotReal, one_apply_eq]
          · by_cases has : a = s
            · subst has; simp [rotReal, hrs.symm, one_apply_eq]
            · simp [rotReal, har, has, one_apply_eq]
        · rcases eq_or_ne a r with rfl | har
          · simp [rotReal, Ne.symm hab, one_apply_ne hab]
          · rcases eq_or_ne a s with rfl | has
            · simp [rotReal, hrs.symm, Ne.symm hab, one_apply_ne hab]
            · simp [rotReal, har, has, hab, one_apply_ne hab])
      change γ 0 * slotSp d s q * (γ 0)⁻¹ = slotSp d s q; rw [hγ0, inv_one, one_mul, mul_one]
    have h1 : H.curry 1 = slotSp d r := ContinuousMap.ext fun q ↦ by
      change γ 1 * slotSp d s q * (γ 1)⁻¹ = slotSp d r q
      have hγ1 : γ 1 = rotSp hrs (Real.pi / 2) := by simp [γ]
      rw [hγ1]; exact rotSp_conj_slotSp_pi_div_two hrs q
    have hbase : ∀ t : I, H (t, s3Base) = 1 := fun t ↦ by
      change γ t * slotSp d s s3Base * (γ t)⁻¹ = 1; rw [slotSp_s3Base, mul_one, mul_inv_cancel]
    ext a
    induction a using Quotient.inductionOn with
    | h α =>
      rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk]
      refine Quotient.sound (GenLoop.homotopic_of_continuousMap
        ⟨fun p ↦ H (p.1, α.val p.2),
          H.continuous.comp (continuous_fst.prodMk (α.val.continuous.comp continuous_snd))⟩
        (fun z ↦ by rw [GenLoop.map_apply]; change H.curry 0 (α.val z) = _; rw [h0]; rfl)
        (fun z ↦ by rw [GenLoop.map_apply]; change H.curry 1 (α.val z) = _; rw [h1]; rfl)
        (fun t z hz ↦ by simp [GenLoop.boundary α z hz, hbase t]))

private def pwMulLoop {N G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (α β : Ω^ N G 1) : Ω^ N G 1 :=
  ⟨⟨fun t ↦ α.val t * β.val t, α.val.continuous.mul β.val.continuous⟩,
    fun t ht ↦ by simp [GenLoop.boundary α t ht, GenLoop.boundary β t ht]⟩

private theorem pwMulLoop_transAt_const_eq {N G : Type*} [DecidableEq N] [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] (i : N) (α β : Ω^ N G 1) :
    pwMulLoop (GenLoop.transAt i GenLoop.const α) (GenLoop.transAt i β GenLoop.const) =
      GenLoop.transAt i β α := by
  refine GenLoop.ext _ _ fun t ↦ ?_
  change (GenLoop.transAt i GenLoop.const α) t * (GenLoop.transAt i β GenLoop.const) t =
    (GenLoop.transAt i β α) t
  have ht := (t i).property
  by_cases h : (t i : ℝ) ≤ 1 / 2
  · have ha : (⟨2 * (t i : ℝ), ⟨by linarith [ht.1], by linarith⟩⟩ : I).val = 2 * t i := rfl
    rw [GenLoop.transAt_apply_of_le i GenLoop.const α h ha,
      GenLoop.transAt_apply_of_le i β GenLoop.const h ha,
      GenLoop.transAt_apply_of_le i β α h ha]; simp
  · push Not at h
    have ha : (⟨2 * (t i : ℝ) - 1, ⟨by linarith, by linarith [ht.2]⟩⟩ : I).val = 2 * t i - 1 := rfl
    rw [GenLoop.transAt_apply_of_lt i GenLoop.const α h ha,
      GenLoop.transAt_apply_of_lt i β GenLoop.const h ha,
      GenLoop.transAt_apply_of_lt i β α h ha]; simp

private def mulSphereMap {d : ℕ} (f g : C(S3, SpGroup d)) : C(S3, SpGroup d) where
  toFun q := f q * g q
  continuous_toFun := f.continuous.mul g.continuous

private theorem mulSphereMap_s3Base {d : ℕ} {f g : C(S3, SpGroup d)}
    (hf : f s3Base = 1) (hg : g s3Base = 1) : mulSphereMap f g s3Base = 1 := by
  change f s3Base * g s3Base = 1; rw [hf, hg, one_mul]

private theorem homotopyGroup_map_mulSphereMap {d : ℕ} {f g : C(S3, SpGroup d)}
    (hf : f s3Base = 1) (hg : g s3Base = 1) (a : HomotopyGroup (Fin 3) S3 s3Base) :
    HomotopyGroup.map (mulSphereMap f g) (mulSphereMap_s3Base hf hg) a =
      HomotopyGroup.map f hf a * HomotopyGroup.map g hg a := by
  have : ContinuousInv (SpGroup d) := continuousInv_spGroup d
  have : IsTopologicalGroup (SpGroup d) := {}
  induction a using Quotient.inductionOn with
  | h γ =>
    let α := GenLoop.map f hf γ; let β := GenLoop.map g hg γ
    let x : HomotopyGroup (Fin 3) (SpGroup d) 1 := ⟦α⟧
    let y : HomotopyGroup (Fin 3) (SpGroup d) 1 := ⟦β⟧
    have h1 : (⟦GenLoop.transAt (0 : Fin 3) GenLoop.const α⟧ :
        HomotopyGroup (Fin 3) (SpGroup d) 1) = x :=
      (HomotopyGroup.mul_spec (i := (0 : Fin 3)) (p := α) (q := GenLoop.const)).symm.trans
        (mul_one x)
    have h2 : (⟦GenLoop.transAt (0 : Fin 3) β GenLoop.const⟧ :
        HomotopyGroup (Fin 3) (SpGroup d) 1) = y :=
      (HomotopyGroup.mul_spec (i := (0 : Fin 3)) (p := GenLoop.const) (q := β)).symm.trans
        (one_mul y)
    have h3 : (⟦GenLoop.transAt (0 : Fin 3) β α⟧ : HomotopyGroup (Fin 3) (SpGroup d) 1) = x * y :=
      (HomotopyGroup.mul_spec (i := (0 : Fin 3)) (p := α) (q := β)).symm
    obtain ⟨K1⟩ := Quotient.exact (s := GenLoop.Homotopic.setoid (Fin 3) (1 : SpGroup d)) h1
    obtain ⟨K2⟩ := Quotient.exact (s := GenLoop.Homotopic.setoid (Fin 3) (1 : SpGroup d)) h2
    have hpw : (⟦pwMulLoop (GenLoop.transAt (0 : Fin 3) GenLoop.const α)
        (GenLoop.transAt (0 : Fin 3) β GenLoop.const)⟧ :
        HomotopyGroup (Fin 3) (SpGroup d) 1) = ⟦pwMulLoop α β⟧ :=
      Quotient.sound (GenLoop.homotopic_of_continuousMap
        ⟨fun p ↦ K1 p * K2 p, K1.continuous.mul K2.continuous⟩
        (fun z ↦ by change K1 (0, z) * K2 (0, z) = _; rw [K1.apply_zero, K2.apply_zero]; rfl)
        (fun z ↦ by change K1 (1, z) * K2 (1, z) = _; rw [K1.apply_one, K2.apply_one]; rfl)
        (fun t z hz ↦ by
          change K1 (t, z) * K2 (t, z) = 1
          rw [K1.eq_fst t hz, K2.eq_fst t hz,
            (GenLoop.transAt (0 : Fin 3) GenLoop.const α).property z hz,
            (GenLoop.transAt (0 : Fin 3) β GenLoop.const).property z hz, mul_one]))
    have heq : GenLoop.map (mulSphereMap f g) (mulSphereMap_s3Base hf hg) γ = pwMulLoop α β :=
      GenLoop.ext _ _ fun t ↦ Subtype.ext (_root_.Matrix.ext fun i j ↦ by
        simp [α, β, GenLoop.map_apply, pwMulLoop, mulSphereMap])
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk, HomotopyGroup.map_mk, heq, ← hpw,
      pwMulLoop_transAt_const_eq, h3]

private def prodFirstSlots (d : ℕ) : (k : ℕ) → k ≤ d → C(S3, SpGroup d)
  | 0, _ => ContinuousMap.const S3 1
  | k + 1, hk => mulSphereMap (prodFirstSlots d k (Nat.le_of_succ_le hk)) (slotSp d ⟨k, hk⟩)

private theorem prodFirstSlots_s3Base (d : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ d), prodFirstSlots d k hk s3Base = 1
  | 0, _ => rfl
  | k + 1, hk =>
    mulSphereMap_s3Base (prodFirstSlots_s3Base d k (Nat.le_of_succ_le hk)) (slotSp_s3Base d ⟨k, hk⟩)

private theorem prodFirstSlots_apply_val (d : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ d) (q : S3),
      (prodFirstSlots d k hk q).val =
        diagonal fun i : Fin d ↦ if i.val < k then (q : ℍ[ℝ]) else 1
  | 0, _, _ => _root_.Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [prodFirstSlots, hij]
  | k + 1, hk, q => by
    have ih := prodFirstSlots_apply_val d k (Nat.le_of_succ_le hk) q
    change (prodFirstSlots d k (Nat.le_of_succ_le hk) q).val * (slotSp d ⟨k, hk⟩ q).val = _
    rw [ih]; dsimp [slotSp]; rw [diagonal_mul_diagonal]; congr 1; funext i
    by_cases hik : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
      simp [hik, Nat.lt_succ_of_lt hik, hne]
    · by_cases heq : i = ⟨k, hk⟩
      · subst heq; simp
      · have hval : i.val ≠ k := fun h ↦ heq (Fin.ext h)
        have hik1 : ¬ i.val < k + 1 := by omega
        simp [hik, hik1, heq]

private theorem homotopyGroup_map_prodFirstSlots (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m + 1) (a : HomotopyGroup (Fin 3) S3 s3Base),
      HomotopyGroup.map (prodFirstSlots (m + 1) k hk) (prodFirstSlots_s3Base (m + 1) k hk) a =
        (HomotopyGroup.map (slotSp (m + 1) (Fin.last m))
          (slotSp_s3Base (m + 1) (Fin.last m)) a) ^ k
  | 0, hk, a => by
    have h0 : prodFirstSlots (m + 1) 0 hk = ContinuousMap.const S3 1 := rfl
    rw [HomotopyGroup.map_congr h0 (prodFirstSlots_s3Base (m + 1) 0 hk) rfl,
      HomotopyGroup.map_continuousMap_const_apply_eq_one 1 rfl a, pow_zero]
  | k + 1, hk, a => by
    have ih := homotopyGroup_map_prodFirstSlots m k (Nat.le_of_succ_le hk) a
    have hsucc : prodFirstSlots (m + 1) (k + 1) hk =
        mulSphereMap (prodFirstSlots (m + 1) k (Nat.le_of_succ_le hk))
          (slotSp (m + 1) ⟨k, hk⟩) := rfl
    rw [HomotopyGroup.map_congr hsucc (prodFirstSlots_s3Base (m + 1) (k + 1) hk)
      (mulSphereMap_s3Base (prodFirstSlots_s3Base (m + 1) k (Nat.le_of_succ_le hk))
        (slotSp_s3Base (m + 1) ⟨k, hk⟩)),
      homotopyGroup_map_mulSphereMap (prodFirstSlots_s3Base (m + 1) k (Nat.le_of_succ_le hk))
        (slotSp_s3Base (m + 1) ⟨k, hk⟩) a, ih,
      homotopyGroup_map_slotSp_eq (Fin.last m) ⟨k, hk⟩, pow_succ]

/-- **Wood's theorem (1985)**: every square quaternionic matrix $A \in M_n(\mathbb{H})$ on a
nonempty finite index type $n$ has nonempty left spectrum $\sigma_{\mathrm{L}}(A)$. -/
theorem nonempty_quatLeftSpectrum {n : Type*} [Fintype n] [Nonempty n] (A : Matrix n n ℍ[ℝ]) :
    A.quatLeftSpectrum.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  -- Step 1: reindex `A` to `Fin (m + 1)` while preserving empty left spectrum.
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := n)).ne'
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℍ[ℝ] :=
    reindex (Fintype.equivFinOfCardEq hm) (Fintype.equivFinOfCardEq hm) A
  have hB_empty : B.quatLeftSpectrum = ∅ := by rw [quatLeftSpectrum_reindex, hempty]
  -- Step 2: take a generator `g0` of `π₃(S³) ≅ ℤ`; `(slotHom g0) ^ (m + 1)` is nontrivial.
  let φ := TauCeti.homotopyGroupSphereAddEquiv (n := 1) Quaternion.orthonormalBasisOneIJK s3Base
  let g0 : HomotopyGroup (Fin 3) S3 s3Base := Additive.toMul (φ.symm 1)
  have hg0_pow_ne : g0 ^ (m + 1) ≠ 1 := fun hpow ↦ by
    have h1 := congr_arg (fun x : HomotopyGroup (Fin 3) S3 s3Base ↦ φ (Additive.ofMul x)) hpow
    have h_lhs : φ (Additive.ofMul (g0 ^ (m + 1))) = ((m + 1 : ℕ) : ℤ) := by
      change φ ((m + 1) • φ.symm 1) = _
      rw [map_nsmul, AddEquiv.apply_symm_apply, nsmul_eq_mul, mul_one]
    have h_rhs : φ (Additive.ofMul (1 : HomotopyGroup (Fin 3) S3 s3Base)) = 0 := map_zero φ
    rw [h_lhs, h_rhs] at h1; omega
  let slotHom := HomotopyGroup.mapHom (N := Fin 3)
    (slotSp (m + 1) (Fin.last m)) (slotSp_s3Base (m + 1) (Fin.last m))
  have h_ne_one : slotHom (g0 ^ (m + 1)) ≠ 1 := fun h1 ↦
    hg0_pow_ne (injective_homotopyGroupMap_slotSp_last m (h1.trans (map_one slotHom).symm))
  -- Step 3: Eckmann--Hilton factors `(δ_{m+1})_*(g0)` as `(slotHom g0) ^ (m + 1)`.
  have hprod : prodFirstSlots (m + 1) (m + 1) le_rfl = scalarDiagSp (m + 1) :=
    ContinuousMap.ext fun q ↦ Subtype.ext (by
      rw [prodFirstSlots_apply_val]; dsimp [scalarDiagSp]; congr 1; funext i; simp [i.isLt])
  have h_eq_one : slotHom (g0 ^ (m + 1)) = 1 := by
    calc slotHom (g0 ^ (m + 1)) = (slotHom g0) ^ (m + 1) := map_pow slotHom g0 (m + 1)
      _ = HomotopyGroup.map (prodFirstSlots (m + 1) (m + 1) le_rfl) _ g0 :=
          (homotopyGroup_map_prodFirstSlots m (m + 1) le_rfl g0).symm
      _ = HomotopyGroup.map (scalarDiagSp (m + 1)) (scalarDiagSp_s3Base (m + 1)) g0 :=
          HomotopyGroup.map_congr hprod _ _ g0
      _ = 1 := homotopyGroup_scalarDiagSp_eq_one_of_empty hB_empty g0
  exact h_ne_one h_eq_one

/-- **Wood's theorem (1985), eigenpair form**: every square quaternionic matrix
$A \in M_n(\mathbb{H})$ on a nonempty finite index type $n$ admits a left eigenpair $(\mu, x)$
with $x \neq 0$ and $A x = \mu x$. -/
theorem exists_isQuatLeftEigenpair {n : Type*} [Fintype n] [Nonempty n] (A : Matrix n n ℍ[ℝ]) :
    ∃ μ x, A.IsQuatLeftEigenpair μ x := by
  obtain ⟨μ, hμ⟩ := nonempty_quatLeftSpectrum A
  exact ⟨μ, mem_quatLeftSpectrum_iff.mp hμ⟩

end

end PaperLib.Matrix

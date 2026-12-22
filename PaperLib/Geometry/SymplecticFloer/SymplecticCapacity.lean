module

public import PaperLib.Geometry.SymplecticFloer.NonSqueezing
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import PaperLib.Geometry.SymplecticFloer.CylinderOrbits
import PaperLib.Geometry.SymplecticFloer.HoferCocycle.SymplecticAction
import Mathlib.Analysis.ODE.ExistUnique
import TauCeti.Geometry.Symplectic.Darboux.Basis

/-!
# Euclidean Symplectic Capacities, Hofer–Zehnder Capacity, and Viterbo Conjectures

Axiomatic and variational theory of Euclidean symplectic capacities on
$(\mathbb{R}^n \times \mathbb{R}^n, \omega_0)$ ($n \ge 1$) under standard Lean axioms, built from
`TauCeti.gromov_nonSqueezing` and `TauCeti.exists_nonconst_periodic_orbit_cylinder`.

## Main declarations

* `TauCeti.gromovWidth_smul`, `TauCeti.gromovWidth_pow_div_factorial_le_volume`,
  `TauCeti.cylindricalCapacity`, `TauCeti.cylindricalCapacity_symplecticCylinder`,
  `TauCeti.cylindricalCapacity_symplecticBall`: conformality, volume bound, and cylindrical
  capacity $c_Z(U)$.
* `TauCeti.SymplecticCapacity`, `TauCeti.SymplecticCapacity.IsNormalized`,
  `TauCeti.gromovWidthCapacity`, `TauCeti.cylindricalSymplecticCapacity`: Euclidean symplectic
  capacities, normalization, $c_G \le c \le c_Z$ on open sets, and extremal capacities.
* `TauCeti.IsHZAdmissible`, `TauCeti.hoferZehnderCapacity`,
  `TauCeti.hoferZehnderSymplecticCapacity`: concrete Euclidean Hofer–Zehnder capacity,
  monotonicity, conformality, disjoint-closure union law, and exact ball/cylinder values.
* `TauCeti.ViterboVolumeConjectureFor`, `TauCeti.ViterboVolumeConjecture`,
  `TauCeti.StrongViterboConjectureFor`, `TauCeti.StrongViterboConjecture`,
  `TauCeti.SymmetricMahlerConjecture`, `TauCeti.twoDisjointBallsOne`: canonical standard Lean axioms
  open
  conjecture predicates, equivalences, implications, and planar non-convex refutation witness.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Nat Pointwise

namespace TauCeti

/-! ### 1. Gromov width rescaling, volume bound, and cylindrical capacity -/

section GromovAndCylindrical

private lemma smul_symplecticBall {n : ℕ} {c : ℝ} (hc : 0 < c) (R : ℝ) :
    c • symplecticBall n R = symplecticBall n (c * R) := by
  ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_symplecticBall_iff,
    mem_symplecticBall_iff]
  have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hnorm : ‖(c⁻¹ • x).1‖ ^ 2 + ‖(c⁻¹ • x).2‖ ^ 2 = c⁻¹ ^ 2 * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_inv,
      mul_pow, ← mul_add]
  rw [hnorm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_inv]
  exact ⟨fun h ↦ by simpa [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left h hc,
    fun h ↦ by simpa [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left h (inv_pos.mpr hc)⟩

private lemma smul_symplecticCylinder {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c) (r : ℝ) :
    c • symplecticCylinder n r = symplecticCylinder n (c * r) := by
  ext x; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_symplecticCylinder_iff,
    mem_symplecticCylinder_iff]
  have hc_inv : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  have hcoord : ((c⁻¹ • x).1 0) ^ 2 + ((c⁻¹ • x).2 0) ^ 2 =
      c⁻¹ ^ 2 * ((x.1 0) ^ 2 + (x.2 0) ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
  rw [hcoord, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_inv]
  exact ⟨fun h ↦ by simpa [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left h hc,
    fun h ↦ by simpa [inv_mul_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left h (inv_pos.mpr hc)⟩

private lemma isSymplecticEmbeddingOn_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {σ : SymplecticForm V} {U W : Set V} {f : V → V} {c : ℝ} (hc : c ≠ 0)
    (hf : σ.IsSymplecticEmbeddingOn U W f) :
    σ.IsSymplecticEmbeddingOn (c • U) (c • W) (fun x ↦ c • f (c⁻¹ • x)) := by
  rw [SymplecticForm.isSymplecticEmbeddingOn_iff] at hf ⊢
  let e : V ≃L[ℝ] V := Units.mk0 c hc • ContinuousLinearEquiv.refl ℝ V
  have hmaps : Set.MapsTo (fun x : V ↦ c⁻¹ • x) (c • U) U := fun x hx ↦
    (Set.mem_smul_set_iff_inv_smul_mem₀ hc U x).mp hx
  refine ⟨e.contDiff.contDiffOn.comp (hf.1.comp e.symm.contDiff.contDiffOn hmaps)
      (Set.mapsTo_univ _ _), fun x hx ↦ Set.smul_mem_smul_set (hf.2.1 (hmaps hx)),
    fun x₁ hx₁ x₂ hx₂ heq ↦ ?_, fun x hx u v ↦ ?_⟩
  · have h1 : f (c⁻¹ • x₁) = f (c⁻¹ • x₂) := by
      simpa [inv_smul_smul₀ hc] using congrArg (c⁻¹ • ·) heq
    simpa [smul_inv_smul₀ hc] using congrArg (c • ·) (hf.2.2.1 (hmaps hx₁) (hmaps hx₂) h1)
  · have hfn : (fun y : V ↦ c • f (c⁻¹ • y)) = ⇑e ∘ f ∘ ⇑e.symm := rfl
    have hfderiv : fderiv ℝ (fun y : V ↦ c • f (c⁻¹ • y)) x = fderiv ℝ f (c⁻¹ • x) := by
      rw [hfn, e.comp_fderiv, e.symm.comp_right_fderiv]; ext w; simp [e, inv_smul_smul₀ hc]
    rw [hfderiv]; exact hf.2.2.2 (c⁻¹ • x) (hmaps hx) u v

private lemma injective_of_preserves_symplecticForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (σ : SymplecticForm V) {L : V →ₗ[ℝ] V} (hL : ∀ u v, σ (L u) (L v) = σ u v) : Injective L := by
  rw [injective_iff_map_eq_zero]; intro u hu; refine σ.nondegenerate.1 u fun v ↦ ?_
  have h := hL u v; rw [hu] at h; dsimp only at h; rw [map_zero, LinearMap.zero_apply] at h
  exact h.symm

private lemma volume_le_of_isSymplecticEmbeddingOn {n : ℕ} {U W f} (hU : IsOpen U)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f) :
    volume U ≤ volume W := by
  rw [SymplecticForm.isSymplecticEmbeddingOn_iff] at hf
  have hhaar : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hf' : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x := fun x hx ↦
    ((hf.1.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hdet : ∀ x ∈ U, (fderiv ℝ f x).det = 1 := fun x hx ↦ by
    let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
    let e := LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap
      (injective_of_preserves_symplecticForm σ₀ (hf.2.2.2 x hx))
    have he : σ₀.IsSymplectomorphism σ₀ e :=
      SymplecticForm.isSymplectomorphism_iff.mpr (hf.2.2.2 x hx)
    have hcoe : (e : _ →ₗ[ℝ] _) = (fderiv ℝ f x).toLinearMap := LinearMap.ext fun _ ↦ rfl
    change LinearMap.det (fderiv ℝ f x).toLinearMap = 1; rw [← hcoe]; exact he.det_eq_one
  have hvol_eq : volume (f '' U) = volume U := by
    have hlint := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      volume hU.measurableSet hf' hf.2.2.1 (fun _ ↦ 1)
    rw [setLIntegral_one] at hlint; rw [hlint, ← setLIntegral_one (s := U)]
    refine setLIntegral_congr_fun hU.measurableSet fun x hx ↦ ?_
    rw [hdet x hx, abs_one, ENNReal.ofReal_one, one_mul]
  exact hvol_eq ▸ measure_mono hf.2.1.image_subset

private lemma eq_mul_of_le_smul {α : Type*} [MulAction ℝ α] {Φ : Set α → ℝ≥0∞} {c : ℝ}
    {U : Set α} (hc : 0 < c) (h1 : ENNReal.ofReal (c ^ 2) * Φ U ≤ Φ (c • U))
    (h2 : ENNReal.ofReal ((c⁻¹) ^ 2) * Φ (c • U) ≤ Φ (c⁻¹ • (c • U))) :
    Φ (c • U) = ENNReal.ofReal (c ^ 2) * Φ U := by
  refine le_antisymm ?_ h1
  rw [inv_smul_smul₀ hc.ne'] at h2
  have hprod : ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((c⁻¹) ^ 2) = 1 := by
    rw [← ENNReal.ofReal_mul (sq_nonneg c), ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow,
      ENNReal.ofReal_one]
  calc Φ (c • U) = ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal ((c⁻¹) ^ 2) * Φ (c • U)) := by
        rw [← mul_assoc, hprod, one_mul]
    _ ≤ ENNReal.ofReal (c ^ 2) * Φ U := by gcongr

private lemma le_gromovWidth_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    ENNReal.ofReal (c ^ 2) * gromovWidth n U ≤ gromovWidth n (c • U) := by
  rw [gromovWidth_def, ENNReal.mul_iSup]; refine iSup_le fun R ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun hR ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun ⟨f, hf⟩ ↦ ?_
  have hf' := smul_symplecticBall hc R ▸ isSymplecticEmbeddingOn_smul hc.ne' hf
  rw [← ENNReal.ofReal_mul (sq_nonneg c), show c ^ 2 * (Real.pi * R ^ 2) = Real.pi * (c * R) ^ 2
    by ring]
  exact le_gromovWidth_of_isSymplecticEmbeddingOn (mul_pos hc hR) hf'

/-- Positive scalar dilation scales the Gromov width quadratically:
$c_G(c \cdot U) = c^2 c_G(U)$. -/
theorem gromovWidth_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    gromovWidth n (c • U) = ENNReal.ofReal (c ^ 2) * gromovWidth n U :=
  eq_mul_of_le_smul hc (le_gromovWidth_smul hc U) (le_gromovWidth_smul (inv_pos.mpr hc) (c • U))

/-- **Liouville–Jacobian volume bound:** $c_G(U)^n / n! \le \mathrm{vol}(U)$ for $n \ge 1$. -/
theorem gromovWidth_pow_div_factorial_le_volume {n : ℕ} [NeZero n]
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    gromovWidth n U ^ n / (n : ℕ)! ≤ volume U := by
  have hfac_pos : 0 < (n ! : ℕ) := Nat.factorial_pos n
  have hfac_ne0 : ((n ! : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hfac_pos.ne'
  have hfac_top : ((n ! : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_le_iff_le_mul (Or.inl hfac_ne0) (Or.inl hfac_top)]
  set B : ℝ≥0∞ := volume U * (n ! : ℕ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hle_root : gromovWidth n U ≤ B ^ ((n : ℝ)⁻¹) := by
    rw [gromovWidth_def]; refine iSup₂_le fun R hR ↦ iSup_le fun ⟨f, hf⟩ ↦ ?_
    have hvol := volume_le_of_isSymplecticEmbeddingOn (isOpen_symplecticBall n R) hf
    have hball_eq : ENNReal.ofReal (Real.pi * R ^ 2) ^ n =
        volume (symplecticBall n R) * (n ! : ℕ) := by
      rw [volume_symplecticBall n R, ENNReal.ofReal_mul Real.pi_nonneg,
        ENNReal.ofReal_pow hR.le, mul_pow, ← pow_mul, mul_comm 2 n,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hfac_pos), ENNReal.ofReal_pow Real.pi_nonneg,
        ENNReal.ofReal_natCast, mul_assoc, ENNReal.div_mul_cancel hfac_ne0 hfac_top, mul_comm]
    have hpow_le : (ENNReal.ofReal (Real.pi * R ^ 2)) ^ (n : ℝ) ≤ B := by
      rw [ENNReal.rpow_natCast, hball_eq]; dsimp [B]; gcongr
    rw [show ENNReal.ofReal (Real.pi * R ^ 2) =
      ((ENNReal.ofReal (Real.pi * R ^ 2)) ^ (n : ℝ)) ^ ((n : ℝ)⁻¹) by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hn_pos.ne', ENNReal.rpow_one]]
    exact ENNReal.rpow_le_rpow hpow_le (inv_nonneg.mpr hn_pos.le)
  calc gromovWidth n U ^ n = (gromovWidth n U) ^ (n : ℝ) := (ENNReal.rpow_natCast _ n).symm
    _ ≤ (B ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := ENNReal.rpow_le_rpow hle_root hn_pos.le
    _ = B := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hn_pos.ne', ENNReal.rpow_one]

/-- The **cylindrical capacity** $c_Z(U) \in [0, \infty]$ on $\mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def cylindricalCapacity (n : ℕ) [NeZero n]
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 < r) (_ : ∃ f, (stdSymplecticForm
    (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U (symplecticCylinder n r) f),
    ENNReal.ofReal (Real.pi * r ^ 2)

/-- Definitional characterization of `cylindricalCapacity`. -/
theorem cylindricalCapacity_def (n : ℕ) [NeZero n]
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    cylindricalCapacity n U = ⨅ (r : ℝ) (_ : 0 < r) (_ : ∃ f, (stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U (symplecticCylinder n r) f),
      ENNReal.ofReal (Real.pi * r ^ 2) := by rfl

/-- The cylindrical capacity is monotone under set inclusion. -/
theorem cylindricalCapacity_mono {n : ℕ} [NeZero n]
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (h : U ⊆ W) :
    cylindricalCapacity n U ≤ cylindricalCapacity n W :=
  le_iInf₂ fun r hr ↦ le_iInf fun ⟨f, hf⟩ ↦
    iInf₂_le_of_le r hr (iInf_le_of_le ⟨f, hf.mono_left h⟩ le_rfl)

/-- Symplectic embeddings between open subsets preserve cylindrical-capacity order. -/
theorem cylindricalCapacity_le_of_isSymplecticEmbeddingOn {n : ℕ} [NeZero n]
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hW : IsOpen W)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f) :
    cylindricalCapacity n U ≤ cylindricalCapacity n W :=
  le_iInf₂ fun r hr ↦ le_iInf fun ⟨g, hg⟩ ↦
    iInf₂_le_of_le r hr (iInf_le_of_le ⟨g ∘ f, hg.comp hU hW hf⟩ le_rfl)

private lemma le_cylindricalCapacity_smul {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    ENNReal.ofReal (c ^ 2) * cylindricalCapacity n U ≤ cylindricalCapacity n (c • U) := by
  refine le_iInf₂ fun r hr ↦ le_iInf fun ⟨f, hf⟩ ↦ ?_
  have hf' := isSymplecticEmbeddingOn_smul (inv_ne_zero hc.ne') hf
  rw [inv_smul_smul₀ hc.ne', smul_symplecticCylinder (inv_pos.mpr hc) r] at hf'
  have hle : cylindricalCapacity n U ≤ ENNReal.ofReal (Real.pi * (c⁻¹ * r) ^ 2) :=
    iInf₂_le_of_le (c⁻¹ * r) (mul_pos (inv_pos.mpr hc) hr) (iInf_le_of_le ⟨_, hf'⟩ le_rfl)
  calc ENNReal.ofReal (c ^ 2) * cylindricalCapacity n U
      ≤ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (Real.pi * (c⁻¹ * r) ^ 2) := by gcongr
    _ = ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg c)]; congr 1; field_simp [hc.ne']

/-- Positive scalar dilation scales the cylindrical capacity quadratically:
$c_Z(c \cdot U) = c^2 c_Z(U)$. -/
theorem cylindricalCapacity_smul {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    cylindricalCapacity n (c • U) = ENNReal.ofReal (c ^ 2) * cylindricalCapacity n U :=
  eq_mul_of_le_smul hc (le_cylindricalCapacity_smul hc U)
    (le_cylindricalCapacity_smul (inv_pos.mpr hc) (c • U))

/-- The cylindrical capacity of $Z^{2n}(r)$ ($n \ge 1$, $r > 0$) is $\pi r^2$. -/
theorem cylindricalCapacity_symplecticCylinder {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) :
    cylindricalCapacity n (symplecticCylinder n r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  refine le_antisymm
    (iInf₂_le_of_le r hr (iInf_le_of_le ⟨id, SymplecticForm.IsSymplecticEmbeddingOn.id⟩ le_rfl)) ?_
  refine le_iInf₂ fun r' hr' ↦ le_iInf fun ⟨f, hf⟩ ↦ ?_
  have hRr := gromov_nonSqueezing hr hr'
    (hf.mono_left (symplecticBall_subset_symplecticCylinder_of_le le_rfl))
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hRr) Real.pi_nonneg)

/-- The cylindrical capacity of $B^{2n}(R)$ ($n \ge 1$, $R > 0$) is $\pi R^2$. -/
theorem cylindricalCapacity_symplecticBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    cylindricalCapacity n (symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  refine le_antisymm
    ((cylindricalCapacity_mono (symplecticBall_subset_symplecticCylinder_of_le le_rfl)).trans_eq
      (cylindricalCapacity_symplecticCylinder hR)) ?_
  refine le_iInf₂ fun r' hr' ↦ le_iInf fun ⟨f, hf⟩ ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [gromov_nonSqueezing hR hr' hf]) (gromov_nonSqueezing hR hr' hf))
      Real.pi_nonneg)

end GromovAndCylindrical

/-! ### 2. Axiomatic Euclidean symplectic capacities and normalized capacities -/

section SymplecticCapacities

/-- An axiomatic **Euclidean symplectic capacity** on
$(\mathbb{R}^n \times \mathbb{R}^n, \omega_0)$. -/
structure SymplecticCapacity (n : ℕ) [NeZero n] where
  /-- The underlying capacity functional on subsets of $\mathbb{R}^n \times \mathbb{R}^n$. -/
  toFun : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞
  /-- Monotonicity under symplectic embeddings between open subsets. -/
  mono : ∀ {V U}, IsOpen V → IsOpen U →
    (∃ f, (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn V U f) →
    toFun V ≤ toFun U
  /-- Conformality under positive scalar dilations of open subsets. -/
  rescaling : ∀ (r : ℝ) (U), IsOpen U → 0 < r → toFun (r • U) = ENNReal.ofReal (r ^ 2) * toFun U
  /-- Strict positivity on the unit symplectic ball $B^{2n}(1)$. -/
  ball_pos : 0 < toFun (symplecticBall n 1)
  /-- Monotonicity bound between the unit ball and the unit cylinder. -/
  ball_le_cylinder : toFun (symplecticBall n 1) ≤ toFun (symplecticCylinder n 1)
  /-- Finiteness on the unit symplectic cylinder $Z^{2n}(1)$. -/
  cylinder_lt_top : toFun (symplecticCylinder n 1) < ⊤

/-- Coercion of a `SymplecticCapacity` to a function on subsets. -/
instance (n : ℕ) [NeZero n] : CoeFun (SymplecticCapacity n)
    (fun _ ↦ Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞) :=
  ⟨SymplecticCapacity.toFun⟩

namespace SymplecticCapacity

variable {n : ℕ} [NeZero n]

/-- Two Euclidean symplectic capacities are equal if they agree on all subsets. -/
@[ext] theorem ext {c₁ c₂ : SymplecticCapacity n} (h : ∀ U, c₁ U = c₂ U) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact funext h

/-- A symplectic capacity $c$ is **normalized** if $c(B^{2n}(1)) = c(Z^{2n}(1)) = \pi$. -/
def IsNormalized (c : SymplecticCapacity n) : Prop :=
  c (symplecticBall n 1) = ENNReal.ofReal Real.pi ∧
    c (symplecticCylinder n 1) = ENNReal.ofReal Real.pi

/-- Definitional unfolding of `SymplecticCapacity.IsNormalized`. -/
theorem isNormalized_def (c : SymplecticCapacity n) :
    c.IsNormalized = (c (symplecticBall n 1) = ENNReal.ofReal Real.pi ∧
      c (symplecticCylinder n 1) = ENNReal.ofReal Real.pi) := by rfl

@[simp] theorem isNormalized_iff {c : SymplecticCapacity n} :
    c.IsNormalized ↔ c (symplecticBall n 1) = ENNReal.ofReal Real.pi ∧
      c (symplecticCylinder n 1) = ENNReal.ofReal Real.pi := Iff.rfl

/-- Every normalized symplectic capacity evaluates to $\pi R^2$ on $B^{2n}(R)$ ($R > 0$). -/
theorem IsNormalized.apply_symplecticBall {c : SymplecticCapacity n} (hc : c.IsNormalized)
    {R : ℝ} (hR : 0 < R) : c (symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hsmul : R • symplecticBall n 1 = symplecticBall n R := by
    simpa using smul_symplecticBall hR 1
  rw [← hsmul, c.rescaling R (symplecticBall n 1) (isOpen_symplecticBall n 1) hR, hc.1,
    ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]

/-- Every normalized symplectic capacity evaluates to $\pi r^2$ on $Z^{2n}(r)$ ($r > 0$). -/
theorem IsNormalized.apply_symplecticCylinder {c : SymplecticCapacity n} (hc : c.IsNormalized)
    {r : ℝ} (hr : 0 < r) : c (symplecticCylinder n r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hsmul : r • symplecticCylinder n 1 = symplecticCylinder n r := by
    simpa using smul_symplecticCylinder hr 1
  rw [← hsmul, c.rescaling r (symplecticCylinder n 1) (isOpen_symplecticCylinder n 1) hr, hc.2,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

/-- The Gromov width is a lower bound for every normalized symplectic capacity on open sets. -/
theorem gromovWidth_le_apply {c : SymplecticCapacity n} (hc : c.IsNormalized)
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    gromovWidth n U ≤ c U := by
  rw [gromovWidth_def]; refine iSup₂_le fun R hR ↦ iSup_le fun ⟨f, hf⟩ ↦ ?_
  rw [← hc.apply_symplecticBall hR]; exact c.mono (isOpen_symplecticBall n R) hU ⟨f, hf⟩

/-- The cylindrical capacity is an upper bound for every normalized symplectic capacity on open
sets. -/
theorem apply_le_cylindricalCapacity {c : SymplecticCapacity n} (hc : c.IsNormalized)
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    c U ≤ cylindricalCapacity n U := by
  rw [cylindricalCapacity_def]; refine le_iInf₂ fun r hr ↦ le_iInf fun ⟨f, hf⟩ ↦ ?_
  rw [← hc.apply_symplecticCylinder hr]; exact c.mono hU (isOpen_symplecticCylinder n r) ⟨f, hf⟩

end SymplecticCapacity

/-- The **Gromov width** packaged as a Euclidean symplectic capacity ($n \ge 1$). -/
noncomputable def gromovWidthCapacity (n : ℕ) [NeZero n] : SymplecticCapacity n where
  toFun := gromovWidth n
  mono hV _ := fun ⟨_, hf⟩ ↦ gromovWidth_le_of_isSymplecticEmbeddingOn hV hf
  rescaling r U _ hr := gromovWidth_smul hr U
  ball_pos := by
    rw [gromovWidth_symplecticBall zero_lt_one, one_pow, mul_one]
    exact ENNReal.ofReal_pos.mpr Real.pi_pos
  ball_le_cylinder := gromovWidth_mono (symplecticBall_subset_symplecticCylinder_of_le le_rfl)
  cylinder_lt_top := by rw [gromovWidth_symplecticCylinder zero_lt_one]; exact ENNReal.ofReal_lt_top

@[simp] theorem gromovWidthCapacity_apply {n : ℕ} [NeZero n]
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    gromovWidthCapacity n U = gromovWidth n U := by rfl

/-- The Gromov width capacity is normalized. -/
theorem isNormalized_gromovWidthCapacity (n : ℕ) [NeZero n] :
    (gromovWidthCapacity n).IsNormalized := by
  simp [gromovWidth_symplecticBall zero_lt_one, gromovWidth_symplecticCylinder zero_lt_one]

/-- The **cylindrical capacity** packaged as a Euclidean symplectic capacity ($n \ge 1$). -/
noncomputable def cylindricalSymplecticCapacity (n : ℕ) [NeZero n] : SymplecticCapacity n where
  toFun := cylindricalCapacity n
  mono hV hU := fun ⟨_, hf⟩ ↦ cylindricalCapacity_le_of_isSymplecticEmbeddingOn hV hU hf
  rescaling r U _ hr := cylindricalCapacity_smul hr U
  ball_pos := by
    rw [cylindricalCapacity_symplecticBall zero_lt_one, one_pow, mul_one]
    exact ENNReal.ofReal_pos.mpr Real.pi_pos
  ball_le_cylinder :=
    cylindricalCapacity_mono (symplecticBall_subset_symplecticCylinder_of_le le_rfl)
  cylinder_lt_top := by
    rw [cylindricalCapacity_symplecticCylinder zero_lt_one]; exact ENNReal.ofReal_lt_top

@[simp] theorem cylindricalSymplecticCapacity_apply {n : ℕ} [NeZero n]
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    cylindricalSymplecticCapacity n U = cylindricalCapacity n U := by rfl

/-- The cylindrical symplectic capacity is normalized. -/
theorem isNormalized_cylindricalSymplecticCapacity (n : ℕ) [NeZero n] :
    (cylindricalSymplecticCapacity n).IsNormalized := by
  simp [cylindricalCapacity_symplecticBall zero_lt_one,
    cylindricalCapacity_symplecticCylinder zero_lt_one]

end SymplecticCapacities

/-! ### 3. Concrete Euclidean Hofer–Zehnder capacity -/

section HoferZehnderCapacity

/-- A smooth compactly supported Hamiltonian $F \colon \mathbb{R}^n \times \mathbb{R}^n \to
\mathbb{R}$ is **Hofer–Zehnder admissible** at level $m \in \mathbb{R}$ on $U$. -/
structure IsHZAdmissible (n : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (F : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ) (m : ℝ) : Prop where
  /-- Smoothness of the Hamiltonian on $\mathbb{R}^n \times \mathbb{R}^n$. -/
  contDiff : ContDiff ℝ ∞ F
  /-- Compact topological support of $F$. -/
  hasCompactSupport : HasCompactSupport F
  /-- Inclusion of the topological support of $F$ into the interior of $U$. -/
  tsupport_subset : tsupport F ⊆ interior U
  /-- Pointwise nonnegativity $F \ge 0$. -/
  nonneg : ∀ x, 0 ≤ F x
  /-- Pointwise upper bound $F \le m$. -/
  le_max : ∀ x, F x ≤ m
  /-- Existence of a nonempty open plateau in $U$ on which $F = m$. -/
  exists_open_eq_max : ∃ V₀, IsOpen V₀ ∧ V₀.Nonempty ∧ V₀ ⊆ U ∧ ∀ x ∈ V₀, F x = m
  /-- Absence of nonconstant periodic Hamiltonian trajectories of period $0 < T \le 1$. -/
  no_fast_periodic_orbit :
    ∀ (γ : ℝ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (T : ℝ),
      0 < T → T ≤ 1 →
      (∀ t, HasDerivAt γ
        ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField F (γ t)) t) →
      Function.Periodic γ T → ∀ t₁ t₂, γ t₁ = γ t₂

/-- The **Hofer–Zehnder capacity** $c_{\mathrm{HZ}}(U) \in [0, \infty]$ of a subset
$U \subseteq \mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def hoferZehnderCapacity (n : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (F) (m) (_ : IsHZAdmissible n U F m), ENNReal.ofReal m

/-- Definitional characterization of `hoferZehnderCapacity`. -/
theorem hoferZehnderCapacity_def (n : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    hoferZehnderCapacity n U = ⨆ (F) (m) (_ : IsHZAdmissible n U F m), ENNReal.ofReal m := by rfl

private lemma IsHZAdmissible.max_nonneg {n : ℕ} {U F m} (hF : IsHZAdmissible n U F m) : 0 ≤ m :=
  let ⟨_, _, ⟨x₀, hx₀⟩, _, hmax⟩ := hF.exists_open_eq_max; hmax x₀ hx₀ ▸ hF.nonneg x₀

/-- The Hofer–Zehnder capacity is monotone under set inclusion. -/
theorem hoferZehnderCapacity_mono {n : ℕ}
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (h : U ⊆ W) :
    hoferZehnderCapacity n U ≤ hoferZehnderCapacity n W :=
  iSup₂_le fun F m ↦ iSup_le fun hF ↦ le_iSup₂_of_le F m <| le_iSup_of_le
    { hF with
      tsupport_subset := hF.tsupport_subset.trans (interior_mono h)
      exists_open_eq_max := let ⟨V₀, ho, hne, hs, hm⟩ := hF.exists_open_eq_max
        ⟨V₀, ho, hne, hs.trans h, hm⟩ } le_rfl

private lemma const_of_hasDerivAt_hamiltonianVectorField_of_eq_zero {n : ℕ} {G} {η : ℝ → _}
    (hG_diff : Differentiable ℝ G) (hG_nn : ∀ y, 0 ≤ G y)
    (hη : ∀ t, HasDerivAt η
      ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField G (η t)) t)
    (h0 : G (η 0) = 0) : ∀ t₁ t₂, η t₁ = η t₂ := by
  let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hconstG : ∀ t, G (η t) = 0 := fun t ↦
    (σ₀.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField isPreconnected_univ
      (fun s _ ↦ (hη s).hasDerivWithinAt) (fun s _ ↦ hG_diff (η s))
      (mem_univ 0) (mem_univ t)).trans h0
  refine is_const_of_deriv_eq_zero (fun t ↦ (hη t).differentiableAt) fun t ↦ ?_
  have hmin : IsLocalMin G (η t) := Eventually.of_forall fun y ↦ by rw [hconstG t]; exact hG_nn y
  have hX0 := (σ₀.hamiltonianVectorField_eq_zero_iff G (η t)).mpr hmin.fderiv_eq_zero
  have hd := (hη t).deriv; rwa [hX0] at hd

private lemma exists_localInverse_of_isSymplecticEmbeddingOn {n : ℕ} {U W f x} (hU : IsOpen U)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f)
    (hx : x ∈ U) :
    ∃ gInv : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      ContDiffAt ℝ ∞ gInv (f x) ∧ Tendsto gInv (𝓝 (f x)) (𝓝 x) ∧
        ∀ᶠ y in 𝓝 (f x), f (gInv y) = y := by
  rw [SymplecticForm.isSymplecticEmbeddingOn_iff] at hf
  have hf_at : ContDiffAt ℝ ∞ f x := hf.1.contDiffAt (hU.mem_nhds hx)
  let eL := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f x).toLinearMap
    (injective_of_preserves_symplecticForm
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))) (hf.2.2.2 x hx))).toContinuousLinearEquiv
  have heL : (eL : _ →L[ℝ] _) = fderiv ℝ f x := ContinuousLinearMap.ext fun _ ↦ rfl
  have hf_fd : HasFDerivAt f (eL : _ →L[ℝ] _) x :=
    heL ▸ (hf_at.differentiableAt (by simp)).hasFDerivAt
  have hstrict := hf_at.hasStrictFDerivAt hf_fd (by simp)
  exact ⟨hf_at.localInverse hf_fd (by simp), hf_at.to_localInverse hf_fd (by simp),
    hstrict.localInverse_tendsto, hstrict.eventually_right_inverse⟩

private lemma isOpen_image_of_isSymplecticEmbeddingOn {n : ℕ} {U W V f}
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f) :
    IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, hxV, rfl⟩
  obtain ⟨gInv, _, htend, hrinv⟩ := exists_localInverse_of_isSymplecticEmbeddingOn hU hf (hVU hxV)
  filter_upwards [htend (hV.mem_nhds hxV), hrinv] with y hyV hy_eq using ⟨gInv y, hyV, hy_eq⟩

/-- **Symplectic monotonicity of Hofer–Zehnder capacity** between open subsets. -/
theorem hoferZehnderCapacity_le_of_isSymplecticEmbeddingOn {n : ℕ}
    {U W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hW : IsOpen W)
    (hf : (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U W f) :
    hoferZehnderCapacity n U ≤ hoferZehnderCapacity n W := by
  classical
  let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  have hf_iff := SymplecticForm.isSymplecticEmbeddingOn_iff.mp hf
  refine iSup₂_le fun F m ↦ iSup_le fun hF ↦ ?_
  let K := tsupport F; have hKU : K ⊆ U := hU.interior_eq ▸ hF.tsupport_subset
  have hfK_compact := hF.hasCompactSupport.image_of_continuousOn (hf_iff.1.continuousOn.mono hKU)
  let ι : U → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun x ↦ f x.val
  have hι_inj : Injective ι := fun x₁ x₂ h ↦ Subtype.ext (hf_iff.2.2.1 x₁.property x₂.property h)
  let G := Function.extend ι (fun x : U ↦ F x.val) (fun _ ↦ (0 : ℝ))
  have hG_comp : ∀ x ∈ U, G (f x) = F x := fun x hx ↦
    hι_inj.extend_apply (fun z : U ↦ F z.val) (fun _ ↦ 0) ⟨x, hx⟩
  have hG_out : ∀ y ∉ f '' U, G y = 0 := fun y hy ↦
    Function.extend_apply' _ _ y fun ⟨⟨x, hx⟩, hfx⟩ ↦ hy ⟨x, hx, hfx⟩
  have hG_out_fK : ∀ y ∉ f '' K, G y = 0 := fun y hy ↦ by
    by_cases hyU : y ∈ f '' U
    · rcases hyU with ⟨x, hxU, rfl⟩
      exact (hG_comp x hxU).trans (image_eq_zero_of_notMem_tsupport fun hxK ↦ hy ⟨x, hxK, rfl⟩)
    · exact hG_out y hyU
  have hG_smooth : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hyU : y ∈ f '' U
    · rcases hyU with ⟨x, hxU, rfl⟩
      obtain ⟨gInv, hcd, htend, hrinv⟩ := exists_localInverse_of_isSymplecticEmbeddingOn hU hf hxU
      refine (hF.contDiff.contDiffAt.comp (f x) hcd).congr_of_eventuallyEq ?_
      filter_upwards [htend (hU.mem_nhds hxU), hrinv] with z hzU hz_eq
      exact (congrArg G hz_eq.symm).trans (hG_comp (gInv z) hzU)
    · have hyK : y ∈ (f '' K)ᶜ := fun hyfK ↦ hyU (Set.image_mono hKU hyfK)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hfK_compact.isClosed.isOpen_compl.mem_nhds hyK] with z hz using hG_out_fK z hz
  have hsupp_sub : tsupport G ⊆ f '' K :=
    closure_minimal (fun y hy ↦ by by_contra hnot; exact hy (hG_out_fK y hnot)) hfK_compact.isClosed
  have hG_nn : ∀ y, 0 ≤ G y := fun y ↦ by
    by_cases hyU : y ∈ f '' U
    · rcases hyU with ⟨x, hxU, rfl⟩; exact hG_comp x hxU ▸ hF.nonneg x
    · rw [hG_out y hyU]
  have hfU_open : IsOpen (f '' U) := isOpen_image_of_isSymplecticEmbeddingOn hU hU Subset.rfl hf
  let ψ := fun y ↦ if h : ∃ x ∈ U, f x = y then Classical.choose h else 0
  have hψ_spec : ∀ y ∈ f '' U, ψ y ∈ U ∧ f (ψ y) = y := fun y hy ↦ by
    have hex : ∃ x ∈ U, f x = y := hy
    dsimp [ψ]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
  have hψ_left : ∀ x ∈ U, ψ (f x) = x := fun x hx ↦
    hf_iff.2.2.1 (hψ_spec (f x) ⟨x, hx, rfl⟩).1 hx (hψ_spec (f x) ⟨x, hx, rfl⟩).2
  have hG_adm : IsHZAdmissible n W G m :=
    { contDiff := hG_smooth
      hasCompactSupport := .of_isClosed_subset hfK_compact (isClosed_tsupport G) hsupp_sub
      tsupport_subset := by
        rw [hW.interior_eq]
        exact hsupp_sub.trans ((Set.image_mono hKU).trans hf_iff.2.1.image_subset)
      nonneg := hG_nn
      le_max := fun y ↦ by
        by_cases hyU : y ∈ f '' U
        · rcases hyU with ⟨x, hxU, rfl⟩; exact hG_comp x hxU ▸ hF.le_max x
        · rw [hG_out y hyU]; exact hF.max_nonneg
      exists_open_eq_max := by
        obtain ⟨V₀, hV₀_open, hV₀_ne, hV₀_sub, hV₀_max⟩ := hF.exists_open_eq_max
        refine ⟨f '' V₀, isOpen_image_of_isSymplecticEmbeddingOn hU hV₀_open hV₀_sub hf,
          hV₀_ne.image f, (Set.image_mono hV₀_sub).trans hf_iff.2.1.image_subset, ?_⟩
        rintro _ ⟨x, hxV₀, rfl⟩; exact (hG_comp x (hV₀_sub hxV₀)).trans (hV₀_max x hxV₀)
      no_fast_periodic_orbit := fun η T hT0 hT1 hη hper ↦ by
        rcases eq_or_lt_of_le (hG_nn (η 0)) with h0 | hpos
        · exact const_of_hasDerivAt_hamiltonianVectorField_of_eq_zero
            (hG_smooth.differentiable (by simp)) hG_nn hη h0.symm
        · have hmem : ∀ t, η t ∈ f '' U := fun t ↦ by
            by_contra hout
            have hGt := σ₀.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField isPreconnected_univ
              (fun s _ ↦ (hη s).hasDerivWithinAt)
              (fun s _ ↦ hG_smooth.differentiable (by simp) (η s)) (mem_univ 0) (mem_univ t)
            linarith [hG_out (η t) hout]
          let γ := fun t ↦ ψ (η t)
          have hγ_deriv : ∀ t, HasDerivAt γ (σ₀.hamiltonianVectorField F (γ t)) t := fun t ↦ by
            obtain ⟨hxU, hfx⟩ := hψ_spec (η t) (hmem t)
            obtain ⟨gInv, hcd, htend, hrinv⟩ :=
              exists_localInverse_of_isSymplecticEmbeddingOn hU hf hxU
            have hψ_ev : ψ =ᶠ[𝓝 (η t)] gInv := by
              rw [← hfx]; filter_upwards [htend (hU.mem_nhds hxU), hrinv] with z hzU hz_eq
              simpa [hz_eq] using hψ_left (gInv z) hzU
            have hψ_diff := ((hfx ▸ hcd).congr_of_eventuallyEq hψ_ev).differentiableAt (by simp)
            have hf_diff := (hf_iff.1.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
            have hcomp_id : fderiv ℝ f (ψ (η t)) ∘L fderiv ℝ ψ (η t) =
                ContinuousLinearMap.id ℝ _ := by
              rw [← fderiv_comp (η t) hf_diff hψ_diff]
              have fid : (f ∘ ψ) =ᶠ[𝓝 (η t)] id := by
                filter_upwards [hfU_open.mem_nhds (hmem t)] with z hz using (hψ_spec z hz).2
              exact fid.fderiv_eq.trans fderiv_fun_id
            have hω_ψ : ∀ u v, σ₀ (fderiv ℝ ψ (η t) u) (fderiv ℝ ψ (η t) v) = σ₀ u v := fun u v ↦ by
              have h := hf_iff.2.2.2 (ψ (η t)) hxU (fderiv ℝ ψ (η t) u) (fderiv ℝ ψ (η t) v)
              have hu := congrArg (fun L : _ →L[ℝ] _ ↦ L u) hcomp_id
              have hv := congrArg (fun L : _ →L[ℝ] _ ↦ L v) hcomp_id
              dsimp at hu hv; rw [hu, hv] at h; exact h.symm
            have hFG_ev : (F ∘ ψ) =ᶠ[𝓝 (η t)] G := by
              filter_upwards [hfU_open.mem_nhds (hmem t)] with z hz
              exact (hG_comp (ψ z) (hψ_spec z hz).1).symm.trans (congrArg G (hψ_spec z hz).2)
            have hpull := σ₀.fderiv_hamiltonianVectorField_comp hψ_diff hω_ψ
              (hF.contDiff.differentiable (by simp) (ψ (η t)))
            rw [σ₀.hamiltonianVectorField_congr_of_eventuallyEq hFG_ev] at hpull
            exact hpull ▸ hψ_diff.hasFDerivAt.comp_hasDerivAt t (hη t)
          have hγ_const := hF.no_fast_periodic_orbit γ T hT0 hT1 hγ_deriv fun t ↦
            congrArg ψ (hper t)
          intro t₁ t₂; rw [← (hψ_spec (η t₁) (hmem t₁)).2, ← (hψ_spec (η t₂) (hmem t₂)).2]
          exact congrArg f (hγ_const t₁ t₂) }
  exact le_iSup₂_of_le G m (le_iSup_of_le hG_adm le_rfl)

private lemma le_hoferZehnderCapacity_smul {n : ℕ} {U} (hU : IsOpen U) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ 2) * hoferZehnderCapacity n U ≤ hoferZehnderCapacity n (r • U) := by
  let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  rw [hoferZehnderCapacity_def, ENNReal.mul_iSup]; refine iSup_le fun F ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun m ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_le fun hF ↦ ?_
  let Fr := fun x ↦ r ^ 2 * F (r⁻¹ • x)
  have hK_compact := hF.hasCompactSupport.image (r • ContinuousLinearMap.id ℝ _).continuous
  have hsupp_sub : tsupport Fr ⊆ r • tsupport F :=
    closure_minimal (fun x hx ↦ (Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne' _ _).mpr <|
      subset_tsupport F fun h0 ↦ hx (by simp [Fr, h0])) hK_compact.isClosed
  have hX_scale : ∀ x, σ₀.hamiltonianVectorField Fr x =
      r • σ₀.hamiltonianVectorField F (r⁻¹ • x) := fun x ↦ by
    symm; rw [σ₀.eq_hamiltonianVectorField_iff]; intro v
    have hdF := (hF.contDiff.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt
    have hdFr : HasFDerivAt Fr (r ^ 2 • (fderiv ℝ F (r⁻¹ • x)).comp
        (r⁻¹ • ContinuousLinearMap.id ℝ _)) x :=
      (hdF.comp x (r⁻¹ • ContinuousLinearMap.id ℝ _).hasFDerivAt).const_mul (r ^ 2)
    rw [hdFr.fderiv]; change σ₀.toBilinForm (r • σ₀.hamiltonianVectorField F (r⁻¹ • x)) v = _
    rw [map_smul σ₀.toBilinForm, LinearMap.smul_apply]
    change r • σ₀ (σ₀.hamiltonianVectorField F (r⁻¹ • x)) v = _
    rw [σ₀.apply_hamiltonianVectorField]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul]; field_simp [hr.ne']
  have hFr_adm : IsHZAdmissible n (r • U) Fr (r ^ 2 * m) :=
    { contDiff := contDiff_const.mul (hF.contDiff.comp (r⁻¹ • ContinuousLinearMap.id ℝ _).contDiff)
      hasCompactSupport := .of_isClosed_subset hK_compact (isClosed_tsupport Fr) hsupp_sub
      tsupport_subset := by
        have hts := hF.tsupport_subset; rw [hU.interior_eq] at hts
        rw [(hU.smul₀ hr.ne').interior_eq]; exact hsupp_sub.trans (Set.smul_set_mono hts)
      nonneg := fun _ ↦ mul_nonneg (sq_nonneg r) (hF.nonneg _)
      le_max := fun _ ↦ mul_le_mul_of_nonneg_left (hF.le_max _) (sq_nonneg r)
      exists_open_eq_max := by
        obtain ⟨V₀, ho, hne, hs, hm⟩ := hF.exists_open_eq_max
        refine ⟨r • V₀, ho.smul₀ hr.ne', hne.smul_set, Set.smul_set_mono hs, ?_⟩
        rintro _ ⟨x, hxV₀, rfl⟩; simp [Fr, inv_smul_smul₀ hr.ne', hm x hxV₀]
      no_fast_periodic_orbit := fun η T hT0 hT1 hη hper ↦ by
        let Lr :=
          r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        let γ := ⇑Lr ∘ η
        have hγ_deriv : ∀ t, HasDerivAt γ (σ₀.hamiltonianVectorField F (γ t)) t := fun t ↦
          (Lr.hasFDerivAt.comp_hasDerivAt t (hη t)).congr_deriv <| by
            dsimp [Lr, γ]; change r⁻¹ • σ₀.hamiltonianVectorField Fr (η t) = _
            rw [hX_scale (η t), inv_smul_smul₀ hr.ne']; rfl
        have hconst := hF.no_fast_periodic_orbit γ T hT0 hT1 hγ_deriv fun t ↦ congrArg Lr (hper t)
        intro t₁ t₂; have hc := hconst t₁ t₂; dsimp [Lr, γ] at hc
        simpa [smul_inv_smul₀ hr.ne'] using congrArg (r • ·) hc }
  rw [← ENNReal.ofReal_mul (sq_nonneg r)]
  exact le_iSup₂_of_le Fr (r ^ 2 * m) (le_iSup_of_le hFr_adm le_rfl)

/-- Positive scalar dilation scales the Hofer–Zehnder capacity quadratically on open sets. -/
theorem hoferZehnderCapacity_smul {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {r : ℝ} (hr : 0 < r) :
    hoferZehnderCapacity n (r • U) = ENNReal.ofReal (r ^ 2) * hoferZehnderCapacity n U :=
  eq_mul_of_le_smul hr (le_hoferZehnderCapacity_smul hU hr)
    (le_hoferZehnderCapacity_smul (hU.smul₀ hr.ne') (inv_pos.mpr hr))

private lemma exists_isHZAdmissible_left_of_mem {n : ℕ} {U₁ U₂ V₀ F m x₀}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hdisj : Disjoint (closure U₁) (closure U₂))
    (hF : IsHZAdmissible n (U₁ ∪ U₂) F m)
    (hV₀_open : IsOpen V₀) (hx₀V₀ : x₀ ∈ V₀) (hx₀U₁ : x₀ ∈ U₁) (hV₀_max : ∀ x ∈ V₀, F x = m) :
    ∃ F₁, IsHZAdmissible n U₁ F₁ m := by
  classical
  let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let F₁ := fun x ↦ if x ∈ U₁ then F x else 0
  have htsupp_union : tsupport F ⊆ U₁ ∪ U₂ := (hU₁.union hU₂).interior_eq ▸ hF.tsupport_subset
  have hF₁_smooth : ContDiff ℝ ∞ F₁ := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx₁ : x ∈ U₁
    · refine hF.contDiff.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU₁.mem_nhds hx₁] with y hy; simp [F₁, hy]
    · by_cases hcl₁ : x ∈ closure U₁
      · have hx_not_supp : x ∉ tsupport F := fun hxs ↦
          (htsupp_union hxs).elim hx₁ fun h2 ↦ Set.disjoint_left.mp hdisj hcl₁ (subset_closure h2)
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport F).isOpen_compl.mem_nhds hx_not_supp] with y hy
        simp [F₁, image_eq_zero_of_notMem_tsupport hy]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl₁] with y hy
        simp [F₁, show y ∉ U₁ from fun h ↦ hy (subset_closure h)]
  let K₁ := tsupport F ∩ closure U₁
  have hsupp_K₁ : tsupport F₁ ⊆ K₁ := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_tsupport F).inter isClosed_closure)
    by_cases hx₁ : x ∈ U₁
    · exact ⟨subset_tsupport F (by simpa [F₁, hx₁] using hx), subset_closure hx₁⟩
    · exact absurd (by simp [F₁, hx₁]) hx
  have hK₁_sub : K₁ ⊆ U₁ := fun y ⟨hy_supp, hy_cl⟩ ↦
    (htsupp_union hy_supp).elim id fun hy₂ ↦
      False.elim (Set.disjoint_left.mp hdisj hy_cl (subset_closure hy₂))
  have hF₁_nn : ∀ x, 0 ≤ F₁ x := fun x ↦ by dsimp [F₁]; split_ifs; exacts [hF.nonneg x, le_rfl]
  refine ⟨F₁,
    { contDiff := hF₁_smooth
      hasCompactSupport := .of_isClosed_subset
        (hF.hasCompactSupport.inter_right isClosed_closure) (isClosed_tsupport F₁) hsupp_K₁
      tsupport_subset := by rw [hU₁.interior_eq]; exact hsupp_K₁.trans hK₁_sub
      nonneg := hF₁_nn
      le_max := fun x ↦ by dsimp [F₁]; split_ifs; exacts [hF.le_max x, hF.max_nonneg]
      exists_open_eq_max := ⟨V₀ ∩ U₁, hV₀_open.inter hU₁, ⟨x₀, hx₀V₀, hx₀U₁⟩,
        inter_subset_right, fun x ⟨hxV₀, hx₁⟩ ↦ by simp [F₁, hx₁, hV₀_max x hxV₀]⟩
      no_fast_periodic_orbit := fun γ T hT0 hT1 hγ hper ↦ by
        rcases eq_or_lt_of_le (hF₁_nn (γ 0)) with h0 | hpos
        · exact const_of_hasDerivAt_hamiltonianVectorField_of_eq_zero
            (hF₁_smooth.differentiable (by simp)) hF₁_nn hγ h0.symm
        · have hγ_mem : ∀ t, γ t ∈ U₁ := fun t ↦ by
            by_contra hnot
            have hFt := σ₀.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField isPreconnected_univ
              (fun s _ ↦ (hγ s).hasDerivWithinAt)
              (fun s _ ↦ hF₁_smooth.differentiable (by simp) (γ s)) (mem_univ 0) (mem_univ t)
            have : F₁ (γ t) = 0 := by simp [F₁, hnot]
            linarith
          have hγF : ∀ t, HasDerivAt γ (σ₀.hamiltonianVectorField F (γ t)) t := fun t ↦ by
            have hev : F₁ =ᶠ[𝓝 (γ t)] F := by
              filter_upwards [hU₁.mem_nhds (hγ_mem t)] with y hy; simp [F₁, hy]
            have h := hγ t; rwa [σ₀.hamiltonianVectorField_congr_of_eventuallyEq hev] at h
          exact hF.no_fast_periodic_orbit γ T hT0 hT1 hγF hper }⟩

/-- For open sets $U_1, U_2 \subseteq \mathbb{R}^n \times \mathbb{R}^n$ with disjoint closures,
$c_{\mathrm{HZ}}(U_1 \cup U_2) = \max\{c_{\mathrm{HZ}}(U_1), c_{\mathrm{HZ}}(U_2)\}$. -/
theorem hoferZehnderCapacity_union_of_disjoint_closure {n : ℕ}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hdisj : Disjoint (closure U₁) (closure U₂)) :
    hoferZehnderCapacity n (U₁ ∪ U₂) =
      max (hoferZehnderCapacity n U₁) (hoferZehnderCapacity n U₂) := by
  refine le_antisymm ?_ (max_le (hoferZehnderCapacity_mono subset_union_left)
    (hoferZehnderCapacity_mono subset_union_right))
  refine iSup₂_le fun F m ↦ iSup_le fun hF ↦ ?_
  obtain ⟨V₀, hV₀_open, ⟨x₀, hx₀V₀⟩, hV₀_sub, hV₀_max⟩ := hF.exists_open_eq_max
  rcases hV₀_sub hx₀V₀ with hx₀₁ | hx₀₂
  · obtain ⟨F₁, hF₁⟩ :=
      exists_isHZAdmissible_left_of_mem hU₁ hU₂ hdisj hF hV₀_open hx₀V₀ hx₀₁ hV₀_max
    exact le_max_of_le_left (le_iSup₂_of_le F₁ m (le_iSup_of_le hF₁ le_rfl))
  · obtain ⟨F₂, hF₂⟩ := exists_isHZAdmissible_left_of_mem hU₂ hU₁ hdisj.symm
      (union_comm U₁ U₂ ▸ hF) hV₀_open hx₀V₀ hx₀₂ hV₀_max
    exact le_max_of_le_right (le_iSup₂_of_le F₂ m (le_iSup_of_le hF₂ le_rfl))

private noncomputable def toComplexEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ WithLp.toLp 2 (fun j : Fin n ↦ (⟨u.1 j, u.2 j⟩ : ℂ))
      invFun := fun z ↦
        (WithLp.toLp 2 (fun j : Fin n ↦ (z j).re), WithLp.toLp 2 (fun j : Fin n ↦ (z j).im))
      map_add' := fun _ _ ↦ by ext j; exact Complex.ext (by simp) (by simp)
      map_smul' := fun _ _ ↦ by ext j; exact Complex.ext (by simp) (by simp)
      left_inv := fun _ ↦ by ext j <;> simp
      right_inv := fun _ ↦ by ext j; exact Complex.ext (by simp) (by simp) }

private lemma toComplexEquiv_apply {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    toComplexEquiv n u j = ⟨u.1 j, u.2 j⟩ := rfl

private lemma norm_sq_toComplexEquiv {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖toComplexEquiv n u‖ ^ 2 = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, toComplexEquiv_apply, Complex.sq_norm, Complex.normSq_mk,
    Real.norm_eq_abs, sq_abs, ← sq, Finset.sum_add_distrib]

private lemma firstSq_toComplexEquiv {n : ℕ} [NeZero n]
    (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    firstSq (toComplexEquiv n u) = (u.1 0) ^ 2 + (u.2 0) ^ 2 := by
  rw [firstSq_def, toComplexEquiv_apply, Complex.sq_norm, Complex.normSq_mk, ← sq, ← sq]

private lemma realInnerC_I_smul_toComplexEquiv {n : ℕ}
    (u v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    realInnerC (Complex.I • toComplexEquiv n u) (toComplexEquiv n v) = stdSymplecticForm u v := by
  rw [realInnerC_eq_sum, stdSymplecticForm_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [PiLp.smul_apply, toComplexEquiv_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Pi.star_apply, star_trivial]; ring

private lemma toComplexEquiv_hamiltonianVectorField {n : ℕ} {H : EuclideanSpace ℂ (Fin n) → ℝ}
    (hH : Differentiable ℝ H) (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    toComplexEquiv n ((stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
      (H ∘ toComplexEquiv n) u) = -(Complex.I • gradC H (toComplexEquiv n u)) := by
  let eC := toComplexEquiv n
  suffices h : eC.symm (-(Complex.I • gradC H (eC u))) =
      (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField (H ∘ eC) u by
    simpa using congrArg eC h.symm
  rw [(stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).eq_hamiltonianVectorField_iff]; intro v
  rw [← realInnerC_I_smul_toComplexEquiv, eC.apply_symm_apply, smul_neg, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_neg, realInnerC_gradC_eq_fderiv,
    fderiv_comp u (hH (eC u)) eC.differentiableAt, eC.fderiv, ContinuousLinearMap.comp_apply]
  rfl

private lemma exists_radial_bump_profile {R m : ℝ} (hm_pos : 0 < m) (hm_lt : m < Real.pi * R ^ 2) :
    ∃ a b : ℝ, ∃ g : ℝ → ℝ,
      0 < a ∧ a < b ∧ b < R ^ 2 ∧ ContDiff ℝ ∞ g ∧ (∀ s ≤ a, g s = m) ∧ (∀ s, b ≤ s → g s = 0) ∧
      (∀ s, 0 ≤ g s ∧ g s ≤ m) ∧ (∀ s, -Real.pi < deriv g s ∧ deriv g s ≤ 0) := by
  have hm_div : m / Real.pi < R ^ 2 := (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  have hm_div_pos : 0 < m / Real.pi := div_pos hm_pos Real.pi_pos
  let δ : ℝ := (R ^ 2 - m / Real.pi) / 6; have hδ : 0 < δ := by dsimp [δ]; linarith
  let a : ℝ := δ; let b : ℝ := R ^ 2 - δ
  have hspan : 0 < b - a - δ := by dsimp [a, b, δ]; linarith
  let S : ℝ := m / (b - a - δ); have hS_pos : 0 < S := div_pos hm_pos hspan
  have hS_lt : S < Real.pi := (div_lt_iff₀ hspan).mpr <| by
    have hmul := mul_lt_mul_of_pos_right (show m / Real.pi < b - a - δ by dsimp [a, b, δ]; linarith)
      Real.pi_pos
    rwa [div_mul_cancel₀ m Real.pi_ne_zero, mul_comm] at hmul
  obtain ⟨β₁, hβ₁_cd, hβ₁_le, hβ₁_dle, hβ₁_dge, hβ₁_ge, hβ₁_dbds, _, _, _, _, _⟩ :=
    exists_smooth_convex_hinge (base := 0) (show a < a + δ by linarith) hS_pos
  obtain ⟨β₂, hβ₂_cd, hβ₂_le, hβ₂_dle, hβ₂_dge, hβ₂_ge, hβ₂_dbds, _, _, _, _, _⟩ :=
    exists_smooth_convex_hinge (base := 0) (show b - δ < b by linarith) hS_pos
  let g : ℝ → ℝ := fun s ↦ m - (β₁ s - β₂ s)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_const.sub (hβ₁_cd.sub hβ₂_cd)
  have hg_deriv : ∀ s, deriv g s = -(deriv β₁ s - deriv β₂ s) := fun s ↦
    (((hβ₁_cd.differentiable (by simp) s).hasDerivAt.sub
      (hβ₂_cd.differentiable (by simp) s).hasDerivAt).const_sub m).deriv
  have hg_dbds : ∀ s, -Real.pi < deriv g s ∧ deriv g s ≤ 0 := fun s ↦ by
    rw [hg_deriv s]; by_cases hs : s ≤ a + δ
    · rw [hβ₂_dle s (by dsimp [a, b, δ] at hs ⊢; linarith)]
      exact ⟨by linarith [(hβ₁_dbds s).2], by linarith [(hβ₁_dbds s).1]⟩
    · rw [hβ₁_dge s (le_of_not_ge hs)]
      exact ⟨by linarith [(hβ₂_dbds s).1], by linarith [(hβ₂_dbds s).2]⟩
  have hg_le_a : ∀ s ≤ a, g s = m := fun s hs ↦ by
    simp [g, hβ₁_le s hs, hβ₂_le s (by dsimp [a, b, δ] at hs ⊢; linarith)]
  have hg_ge_b : ∀ s, b ≤ s → g s = 0 := fun s hs ↦ by
    have hdiff : β₁ s - β₂ s = S * (b - a - δ) := by
      rw [hβ₁_ge s (by dsimp [a, b, δ] at hs ⊢; linarith), hβ₂_ge s hs]; ring
    dsimp [g]; rw [hdiff, div_mul_cancel₀ m hspan.ne', sub_self]
  have hg_anti := antitone_of_deriv_nonpos (hg_cd.differentiable (by simp)) fun s ↦ (hg_dbds s).2
  refine ⟨a, b, g, hδ, by dsimp [a, b, δ]; linarith, by dsimp [b]; linarith, hg_cd, hg_le_a,
    hg_ge_b, fun s ↦ ⟨?_, ?_⟩, hg_dbds⟩
  · by_cases hs : s ≤ b
    · exact hg_ge_b b le_rfl ▸ hg_anti hs
    · rw [hg_ge_b s (le_of_not_ge hs)]
  · by_cases hs : a ≤ s
    · exact hg_le_a a le_rfl ▸ hg_anti hs
    · rw [hg_le_a s (le_of_not_ge hs)]

private lemma ofReal_pi_mul_sq_le_hoferZehnderCapacity_symplecticBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (Real.pi * R ^ 2) ≤ hoferZehnderCapacity n (symplecticBall n R) := by
  let eC := toComplexEquiv n; let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  refine le_of_forall_lt fun q hq ↦ ?_
  have hA_pos : 0 < Real.pi * R ^ 2 := by positivity
  have hq_top : q ≠ ⊤ := ne_top_of_lt hq
  have hq' : ENNReal.ofReal q.toReal < ENNReal.ofReal (Real.pi * R ^ 2) := by
    rwa [ENNReal.ofReal_toReal hq_top]
  have hq_lt : q.toReal < Real.pi * R ^ 2 := (ENNReal.ofReal_lt_ofReal_iff hA_pos).mp hq'
  let m := (q.toReal + Real.pi * R ^ 2) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith [ENNReal.toReal_nonneg (a := q)]
  obtain ⟨a, b, g, ha_pos, hab, hb_lt, hg_smooth, hg_le_a, hg_ge_b, hg_bounds, hg_deriv⟩ :=
    exists_radial_bump_profile (R := R) hm_pos (by dsimp [m]; linarith)
  let G : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ g (‖w‖ ^ 2); let F := G ∘ eC
  have hG_smooth : ContDiff ℝ ∞ G := hg_smooth.comp contDiff_norm_sq_complex
  have hF_smooth : ContDiff ℝ ∞ F := hG_smooth.comp eC.contDiff
  let Kb := eC ⁻¹' Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (Real.sqrt b)
  have hKb_compact := eC.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 (Real.sqrt b))
  have hsupp_Kb : tsupport F ⊆ Kb := by
    refine closure_minimal (fun u hu ↦ ?_) ((Metric.isClosed_closedBall
      (x := (0 : EuclideanSpace ℂ (Fin n))) (ε := Real.sqrt b)).preimage eC.continuous)
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push Not at hgt
    have hb_le : b ≤ ‖eC u‖ ^ 2 := by
      simpa [Real.sq_sqrt (ha_pos.trans hab).le] using
        pow_le_pow_left₀ (Real.sqrt_nonneg b) hgt.le 2
    exact hu (hg_ge_b _ hb_le)
  have hKb_ball : Kb ⊆ symplecticBall n R := fun u hu ↦ by
    rw [mem_symplecticBall_iff_sq hR, ← norm_sq_toComplexEquiv]
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right] at hu
    have hsq : ‖eC u‖ ^ 2 ≤ b := by
      simpa [Real.sq_sqrt (ha_pos.trans hab).le] using pow_le_pow_left₀ (norm_nonneg _) hu 2
    exact hsq.trans_lt hb_lt
  have hF_compact : HasCompactSupport F :=
    .of_isClosed_subset hKb_compact (isClosed_tsupport F) hsupp_Kb
  have hadm : IsHZAdmissible n (symplecticBall n R) F m :=
    { contDiff := hF_smooth
      hasCompactSupport := hF_compact
      tsupport_subset := by
        rw [(isOpen_symplecticBall n R).interior_eq]; exact hsupp_Kb.trans hKb_ball
      nonneg := fun _ ↦ (hg_bounds _).1
      le_max := fun _ ↦ (hg_bounds _).2
      exists_open_eq_max := by
        let r₀ := min (Real.sqrt a) R; have hr₀ : 0 < r₀ := lt_min (Real.sqrt_pos.mpr ha_pos) hR
        refine ⟨symplecticBall n r₀, isOpen_symplecticBall n r₀, ⟨0, zero_mem_symplecticBall hr₀⟩,
          symplecticBall_mono (min_le_right _ _), fun u hu ↦ hg_le_a _ ?_⟩
        rw [mem_symplecticBall_iff_sq hr₀, ← norm_sq_toComplexEquiv] at hu
        have hle : r₀ ^ 2 ≤ a := by
          simpa [Real.sq_sqrt ha_pos.le] using
            pow_le_pow_left₀ hr₀.le (min_le_left (Real.sqrt a) R) 2
        exact hu.le.trans hle
      no_fast_periodic_orbit := fun γ T hT0 hT1 hγ hper ↦ by
        obtain ⟨K_lip, hlip⟩ :=
          σ₀.exists_lipschitzWith_hamiltonianVectorField (hF_smooth.of_le (by simp)) hF_compact
        have hG_grad : ∀ w, gradC G w = (2 * deriv g (‖w‖ ^ 2)) • w := fun w ↦ by
          have hfd := ((hg_smooth.differentiable (by simp) (‖w‖ ^ 2)).hasDerivAt).comp_hasFDerivAt
            w (hasFDerivAt_norm_sq_complex w)
          refine gradC_eq_of_hasFDerivAt (hfd.congr_fderiv ?_); ext v; simp [realInnerCLM_apply]
          ring
        let w₀ := eC (γ 0); let θ := -(2 * deriv g (‖w₀‖ ^ 2))
        have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith [(hg_deriv (‖w₀‖ ^ 2)).2]
        have hθ_lt : θ < 2 * Real.pi := by dsimp [θ]; linarith [(hg_deriv (‖w₀‖ ^ 2)).1]
        let w : ℝ → EuclideanSpace ℂ (Fin n) := fun t ↦
          Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) • w₀
        have hw_norm : ∀ t, ‖w t‖ = ‖w₀‖ := fun t ↦ by
          dsimp [w]
          rw [norm_smul, show Complex.I * ((θ * t : ℝ) : ℂ) = ((θ * t : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        have hw_ode : ∀ t, HasDerivAt (⇑eC.symm ∘ w)
            (σ₀.hamiltonianVectorField F (eC.symm (w t))) t := fun t ↦ by
          have hmul : HasDerivAt (fun s : ℝ ↦ θ * s) (θ * 1) t := (hasDerivAt_id t).const_mul θ
          rw [mul_one] at hmul
          have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * ((θ * s : ℝ) : ℂ))
              (Complex.I * (θ : ℂ)) t :=
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hmul).const_mul Complex.I
          have hrot : HasDerivAt w (Complex.I • (θ • w t)) t := by
            convert h1.cexp.smul_const w₀ using 1
            rw [(Complex.coe_smul θ (w t)).symm, smul_smul, smul_smul]; congr 1; ring
          have hXF := toComplexEquiv_hamiltonianVectorField
            (hG_smooth.differentiable (by simp)) (eC.symm (w t))
          rw [eC.apply_symm_apply, hG_grad, hw_norm t] at hXF
          have hvec : Complex.I • (θ • w t) = eC (σ₀.hamiltonianVectorField F (eC.symm (w t))) := by
            rw [hXF]; dsimp [θ]; rw [neg_smul, smul_neg]
          rw [hvec] at hrot
          exact (eC.symm.hasFDerivAt.comp_hasDerivAt t hrot).congr_deriv (eC.symm_apply_apply _)
        have hγ_eq : γ = ⇑eC.symm ∘ w :=
          ODE_solution_unique_univ (v := fun _ u ↦ σ₀.hamiltonianVectorField F u)
            (s := fun _ ↦ Set.univ) (K := K_lip) (fun _ ↦ hlip.lipschitzOnWith)
            (fun t ↦ ⟨hγ t, trivial⟩) (fun t ↦ ⟨hw_ode t, trivial⟩) (t₀ := 0) (by simp [w, w₀])
        have hw_per : w T = w 0 := by
          have h := congrArg eC (hper 0); rw [zero_add, hγ_eq] at h; simpa using h
        by_cases hw0 : w₀ = 0
        · intro t₁ t₂; simp [hγ_eq, w, hw0]
        · have hexp1 : Complex.exp (Complex.I * ((θ * T : ℝ) : ℂ)) = 1 := by
            have hsub : (Complex.exp (Complex.I * ((θ * T : ℝ) : ℂ)) - 1) • w₀ = 0 := by
              rw [sub_smul, one_smul]; simpa [w] using sub_eq_zero.mpr hw_per
            exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw0)
          obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
          have hθT : θ * T = 2 * Real.pi * (k : ℝ) := Complex.ofReal_injective <|
            mul_left_cancel₀ Complex.I_ne_zero (by rw [hk]; push_cast; ring)
          have hk0 : k = 0 := by
            have hlo : (0 : ℝ) ≤ (k : ℝ) := by
              have := mul_nonneg hθ_nn hT0.le; nlinarith [Real.pi_pos]
            have hle_θ : θ * T ≤ θ := by nlinarith
            have hhi : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
            have : (0 : ℤ) ≤ k := by exact_mod_cast hlo
            have : k < 1 := by exact_mod_cast hhi
            omega
          have hθ0 : θ = 0 := (mul_eq_zero.mp (by rw [hθT, hk0]; simp)).resolve_right hT0.ne'
          intro t₁ t₂; simp [hγ_eq, w, hθ0] }
  have hq_lt_m : q < ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_toReal hq_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr (by dsimp [m]; linarith)
  exact lt_of_lt_of_le hq_lt_m (le_iSup₂_of_le F m (le_iSup_of_le hadm le_rfl))

private lemma hoferZehnderCapacity_symplecticCylinder_le {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) :
    hoferZehnderCapacity n (symplecticCylinder n r) ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  let eC := toComplexEquiv n; let σ₀ := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  refine iSup₂_le fun F m ↦ iSup_le fun hF ↦ ?_
  suffices hle : m ≤ Real.pi * r ^ 2 from ENNReal.ofReal_le_ofReal hle
  by_contra hgt; push Not at hgt; have hm_pos : 0 < m := lt_trans (by positivity) hgt
  obtain ⟨V₀, hV₀_open, ⟨u₀, hu₀⟩, _, hV₀_max⟩ := hF.exists_open_eq_max
  have hu₀_supp : u₀ ∈ tsupport F :=
    subset_tsupport F (Function.mem_support.mpr (by rw [hV₀_max u₀ hu₀]; exact hm_pos.ne'))
  let KC := eC '' tsupport F; have hKC_compact := hF.hasCompactSupport.image eC.continuous
  have hKC_ne : KC.Nonempty := ⟨eC u₀, u₀, hu₀_supp, rfl⟩
  obtain ⟨_, ⟨u₁, hu₁_supp, rfl⟩, hw₁_max⟩ :=
    hKC_compact.exists_isMaxOn hKC_ne contDiff_firstSq.continuous.continuousOn
  obtain ⟨w₂, _, hw₂_max⟩ :=
    hKC_compact.exists_isMaxOn hKC_ne contDiff_restSq.continuous.continuousOn
  have hu₁_cyl : u₁ ∈ symplecticCylinder n r :=
    (isOpen_symplecticCylinder n r).interior_eq ▸ hF.tsupport_subset hu₁_supp
  have hfs_lt : firstSq (eC u₁) < r ^ 2 := by
    rw [firstSq_toComplexEquiv]; exact (mem_symplecticCylinder_iff_sq hr).mp hu₁_cyl
  let r₁ := Real.sqrt ((firstSq (eC u₁) + r ^ 2) / 2)
  have hr₁_sq_pos : 0 < (firstSq (eC u₁) + r ^ 2) / 2 := by
    linarith [firstSq_nonneg (eC u₁), sq_pos_of_pos hr]
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hr₁_sq_pos
  have hr₁_sq : r₁ ^ 2 = (firstSq (eC u₁) + r ^ 2) / 2 := Real.sq_sqrt hr₁_sq_pos.le
  have hm_gt : Real.pi * r₁ ^ 2 < m :=
    lt_trans (mul_lt_mul_of_pos_left (by linarith : r₁ ^ 2 < r ^ 2) Real.pi_pos) hgt
  let M := Real.sqrt (restSq w₂ + 1)
  have hM_sq_pos : 0 < restSq w₂ + 1 := by linarith [restSq_nonneg w₂]
  have hM_pos : 0 < M := Real.sqrt_pos.mpr hM_sq_pos
  have hM_sq : M ^ 2 = restSq w₂ + 1 := Real.sq_sqrt hM_sq_pos.le
  let H : EuclideanSpace ℂ (Fin n) → ℝ := F ∘ eC.symm
  have hH_smooth : ContDiff ℝ ∞ H := hF.contDiff.comp eC.symm.contDiff
  have hH_supp : ∀ z, r₁ ^ 2 < firstSq z ∨ M ^ 2 < restSq z → H z = 0 := fun z hfar ↦ by
    change F (eC.symm z) = 0; refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hzKC : z ∈ KC := ⟨eC.symm z, hmem, eC.apply_symm_apply z⟩
    have hmax1 : firstSq z ≤ firstSq (eC u₁) := hw₁_max hzKC
    have hmax2 : restSq z ≤ restSq w₂ := hw₂_max hzKC
    rcases hfar with h1 | h2 <;> linarith
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.isOpen_iff.mp (hV₀_open.preimage eC.symm.continuous)
    (eC u₀) (by simpa using hu₀)
  obtain ⟨x, hx_ode, hx_per, t₁, t₂, hne⟩ := exists_nonconst_periodic_orbit_cylinder
    hr₁_pos hM_pos hm_gt hδ₀_pos (hH_smooth.of_le (by simp))
    (fun _ ↦ ⟨hF.nonneg _, hF.le_max _⟩) hH_supp
    (fun z hz ↦ hV₀_max (eC.symm z) (hball (by simpa [dist_eq_norm] using hz)))
  let γ := ⇑eC.symm ∘ x
  have hγ_ode : ∀ t, HasDerivAt γ (σ₀.hamiltonianVectorField F (γ t)) t := fun t ↦ by
    have hF_eq : H ∘ eC = F := funext fun u ↦ congrArg F (eC.symm_apply_apply u)
    have hXF := toComplexEquiv_hamiltonianVectorField (hH_smooth.differentiable (by simp)) (γ t)
    change eC (σ₀.hamiltonianVectorField (H ∘ eC) (γ t)) = -(Complex.I • gradC H (eC (γ t))) at hXF
    rw [hF_eq, show eC (γ t) = x t from eC.apply_symm_apply (x t)] at hXF
    exact (eC.symm.hasFDerivAt.comp_hasDerivAt t ((hx_ode t).congr_deriv hXF.symm)).congr_deriv
      (eC.symm_apply_apply _)
  exact hne (eC.symm.injective (hF.no_fast_periodic_orbit γ 1 zero_lt_one le_rfl hγ_ode
    (fun t ↦ congrArg eC.symm (hx_per t)) t₁ t₂))

/-- The Hofer–Zehnder capacity of $Z^{2n}(r)$ ($n \ge 1$, $r > 0$) is $\pi r^2$. -/
theorem hoferZehnderCapacity_symplecticCylinder {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r) :
    hoferZehnderCapacity n (symplecticCylinder n r) = ENNReal.ofReal (Real.pi * r ^ 2) :=
  le_antisymm (hoferZehnderCapacity_symplecticCylinder_le hr)
    ((ofReal_pi_mul_sq_le_hoferZehnderCapacity_symplecticBall hr).trans
      (hoferZehnderCapacity_mono (symplecticBall_subset_symplecticCylinder_of_le le_rfl)))

/-- The Hofer–Zehnder capacity of $B^{2n}(R)$ ($n \ge 1$, $R > 0$) is $\pi R^2$. -/
theorem hoferZehnderCapacity_symplecticBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    hoferZehnderCapacity n (symplecticBall n R) = ENNReal.ofReal (Real.pi * R ^ 2) :=
  le_antisymm
    ((hoferZehnderCapacity_mono (symplecticBall_subset_symplecticCylinder_of_le le_rfl)).trans
      (hoferZehnderCapacity_symplecticCylinder_le hR))
    (ofReal_pi_mul_sq_le_hoferZehnderCapacity_symplecticBall hR)

/-- The **Hofer–Zehnder capacity** packaged as a Euclidean symplectic capacity ($n \ge 1$). -/
noncomputable def hoferZehnderSymplecticCapacity (n : ℕ) [NeZero n] : SymplecticCapacity n where
  toFun := hoferZehnderCapacity n
  mono hV hU := fun ⟨_, hf⟩ ↦ hoferZehnderCapacity_le_of_isSymplecticEmbeddingOn hV hU hf
  rescaling _ _ hU hr := hoferZehnderCapacity_smul hU hr
  ball_pos := by
    rw [hoferZehnderCapacity_symplecticBall zero_lt_one, one_pow, mul_one]
    exact ENNReal.ofReal_pos.mpr Real.pi_pos
  ball_le_cylinder :=
    hoferZehnderCapacity_mono (symplecticBall_subset_symplecticCylinder_of_le le_rfl)
  cylinder_lt_top := by
    rw [hoferZehnderCapacity_symplecticCylinder zero_lt_one]; exact ENNReal.ofReal_lt_top

@[simp] theorem hoferZehnderSymplecticCapacity_apply {n : ℕ} [NeZero n]
    (U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    hoferZehnderSymplecticCapacity n U = hoferZehnderCapacity n U := by rfl

/-- The Hofer–Zehnder symplectic capacity is normalized. -/
theorem isNormalized_hoferZehnderSymplecticCapacity (n : ℕ) [NeZero n] :
    (hoferZehnderSymplecticCapacity n).IsNormalized := by
  simp [hoferZehnderCapacity_symplecticBall zero_lt_one,
    hoferZehnderCapacity_symplecticCylinder zero_lt_one]

end HoferZehnderCapacity

/-! ### 4. Canonical standard Lean axioms Viterbo and symmetric Mahler conjectures -/

section ViterboConjectures

/-- **Viterbo's volume conjecture for $X \subseteq \mathbb{R}^n \times \mathbb{R}^n$:**
$c(X)^n / n! \le \mathrm{vol}(X)$ for every normalized Euclidean symplectic capacity $c$. -/
def ViterboVolumeConjectureFor (n : ℕ) [NeZero n]
    (X : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ c : SymplecticCapacity n, c.IsNormalized → c X ^ n / (n : ℕ)! ≤ volume X

/-- Definitional unfolding of `ViterboVolumeConjectureFor`. -/
theorem viterboVolumeConjectureFor_def (n : ℕ) [NeZero n]
    (X : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    ViterboVolumeConjectureFor n X =
      (∀ c : SymplecticCapacity n, c.IsNormalized → c X ^ n / (n : ℕ)! ≤ volume X) := by rfl

@[simp] theorem viterboVolumeConjectureFor_iff {n : ℕ} [NeZero n]
    {X : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    ViterboVolumeConjectureFor n X ↔
      ∀ c : SymplecticCapacity n, c.IsNormalized → c X ^ n / (n : ℕ)! ≤ volume X := Iff.rfl

/-- **Viterbo's volume conjecture in dimension $2n$** ($n \ge 1$). -/
def ViterboVolumeConjecture (n : ℕ) [NeZero n] : Prop :=
  ∀ X, IsOpen X → Convex ℝ X → ViterboVolumeConjectureFor n X

/-- Definitional unfolding of `ViterboVolumeConjecture`. -/
theorem viterboVolumeConjecture_def (n : ℕ) [NeZero n] :
    ViterboVolumeConjecture n =
      (∀ X, IsOpen X → Convex ℝ X → ViterboVolumeConjectureFor n X) := by rfl

@[simp] theorem viterboVolumeConjecture_iff {n : ℕ} [NeZero n] :
    ViterboVolumeConjecture n ↔
      ∀ X, IsOpen X → Convex ℝ X → ViterboVolumeConjectureFor n X := Iff.rfl

/-- **Strong Viterbo conjecture for $X \subseteq \mathbb{R}^n \times \mathbb{R}^n$:** all
normalized Euclidean symplectic capacities coincide on $X$. -/
def StrongViterboConjectureFor (n : ℕ) [NeZero n]
    (X : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ c₁ c₂ : SymplecticCapacity n, c₁.IsNormalized → c₂.IsNormalized → c₁ X = c₂ X

/-- Definitional unfolding of `StrongViterboConjectureFor`. -/
theorem strongViterboConjectureFor_def (n : ℕ) [NeZero n]
    (X : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    StrongViterboConjectureFor n X =
      (∀ c₁ c₂ : SymplecticCapacity n, c₁.IsNormalized → c₂.IsNormalized → c₁ X = c₂ X) := by rfl

@[simp] theorem strongViterboConjectureFor_iff {n : ℕ} [NeZero n]
    {X : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    StrongViterboConjectureFor n X ↔
      ∀ c₁ c₂ : SymplecticCapacity n, c₁.IsNormalized → c₂.IsNormalized → c₁ X = c₂ X := Iff.rfl

/-- **Strong Viterbo conjecture in dimension $2n$** ($n \ge 1$). -/
def StrongViterboConjecture (n : ℕ) [NeZero n] : Prop :=
  ∀ X, IsOpen X → Convex ℝ X → StrongViterboConjectureFor n X

/-- Definitional unfolding of `StrongViterboConjecture`. -/
theorem strongViterboConjecture_def (n : ℕ) [NeZero n] :
    StrongViterboConjecture n =
      (∀ X, IsOpen X → Convex ℝ X → StrongViterboConjectureFor n X) := by rfl

@[simp] theorem strongViterboConjecture_iff {n : ℕ} [NeZero n] :
    StrongViterboConjecture n ↔
      ∀ X, IsOpen X → Convex ℝ X → StrongViterboConjectureFor n X := Iff.rfl

/-- **Symmetric Mahler conjecture in dimension $n$.** -/
def SymmetricMahlerConjecture (n : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsOpen K → K.Nonempty → Bornology.IsBounded K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      (4 : ℝ≥0∞) ^ n / (n : ℕ)! ≤ volume (K ×ˢ {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1})

/-- Definitional unfolding of `SymmetricMahlerConjecture`. -/
theorem symmetricMahlerConjecture_def (n : ℕ) :
    SymmetricMahlerConjecture n =
      (∀ K : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen K → K.Nonempty → Bornology.IsBounded K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
          (4 : ℝ≥0∞) ^ n / (n : ℕ)! ≤ volume (K ×ˢ {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1})) := by rfl

@[simp] theorem symmetricMahlerConjecture_iff {n : ℕ} :
    SymmetricMahlerConjecture n ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen K → K.Nonempty → Bornology.IsBounded K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
          (4 : ℝ≥0∞) ^ n / (n : ℕ)! ≤ volume (K ×ˢ {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}) := Iff.rfl

/-- On open $X$, `StrongViterboConjectureFor` holds iff $c_G(X) = c_Z(X)$. -/
theorem strongViterboConjectureFor_iff_gromovWidth_eq_cylindricalCapacity {n : ℕ} [NeZero n]
    {X : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hX : IsOpen X) :
    StrongViterboConjectureFor n X ↔ gromovWidth n X = cylindricalCapacity n X := by
  refine ⟨fun h ↦ h (gromovWidthCapacity n) (cylindricalSymplecticCapacity n)
    (isNormalized_gromovWidthCapacity n) (isNormalized_cylindricalSymplecticCapacity n),
    fun heq c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  have h₁ := le_antisymm (heq ▸ SymplecticCapacity.apply_le_cylindricalCapacity hc₁ hX)
    (SymplecticCapacity.gromovWidth_le_apply hc₁ hX)
  have h₂ := le_antisymm (heq ▸ SymplecticCapacity.apply_le_cylindricalCapacity hc₂ hX)
    (SymplecticCapacity.gromovWidth_le_apply hc₂ hX)
  exact h₁.trans h₂.symm

/-- `StrongViterboConjecture n` holds iff $c_G(X) = c_Z(X)$ for every open convex $X$. -/
theorem strongViterboConjecture_iff_gromovWidth_eq_cylindricalCapacity {n : ℕ} [NeZero n] :
    StrongViterboConjecture n ↔
      ∀ X, IsOpen X → Convex ℝ X → gromovWidth n X = cylindricalCapacity n X := by
  rw [strongViterboConjecture_def]
  exact forall_congr' fun X ↦ imp_congr_right fun hX ↦ imp_congr_right fun _ ↦
    strongViterboConjectureFor_iff_gromovWidth_eq_cylindricalCapacity hX

/-- Every open subset satisfying `StrongViterboConjectureFor` satisfies
`ViterboVolumeConjectureFor`. -/
theorem viterboVolumeConjectureFor_of_strongViterboConjectureFor {n : ℕ} [NeZero n]
    {X : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} (hX : IsOpen X)
    (hS : StrongViterboConjectureFor n X) : ViterboVolumeConjectureFor n X := by
  have hGZ := (strongViterboConjectureFor_iff_gromovWidth_eq_cylindricalCapacity hX).mp hS
  intro c hc
  have hc_eq := le_antisymm (hGZ ▸ SymplecticCapacity.apply_le_cylindricalCapacity hc hX)
    (SymplecticCapacity.gromovWidth_le_apply hc hX)
  exact hc_eq ▸ gromovWidth_pow_div_factorial_le_volume X

/-- `StrongViterboConjecture n` implies `ViterboVolumeConjecture n`. -/
theorem viterboVolumeConjecture_of_strongViterboConjecture {n : ℕ} [NeZero n]
    (h : StrongViterboConjecture n) : ViterboVolumeConjecture n :=
  fun X hX hconv ↦ viterboVolumeConjectureFor_of_strongViterboConjectureFor hX (h X hX hconv)

/-- Every open symplectic ball $B^{2n}(R)$ ($R > 0$) satisfies `StrongViterboConjectureFor`. -/
theorem strongViterboConjectureFor_symplecticBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    StrongViterboConjectureFor n (symplecticBall n R) :=
  fun _ _ hc₁ hc₂ ↦ (hc₁.apply_symplecticBall hR).trans (hc₂.apply_symplecticBall hR).symm

/-- Every open symplectic ball $B^{2n}(R)$ ($R > 0$) satisfies `ViterboVolumeConjectureFor`. -/
theorem viterboVolumeConjectureFor_symplecticBall {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 < R) :
    ViterboVolumeConjectureFor n (symplecticBall n R) :=
  viterboVolumeConjectureFor_of_strongViterboConjectureFor (isOpen_symplecticBall n R)
    (strongViterboConjectureFor_symplecticBall hR)

private noncomputable def pLeft : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (-EuclideanSpace.single (0 : Fin 1) (5 : ℝ), 0)

private noncomputable def pRight : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.single (0 : Fin 1) (5 : ℝ), 0)

/-- Disconnected bounded open union $B^2((-5, 0), 1) \cup B^2((5, 0), 1) \subseteq \mathbb{R}^2$
refuting `StrongViterboConjectureFor` without convexity. -/
noncomputable def twoDisjointBallsOne :
    Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  ((-EuclideanSpace.single (0 : Fin 1) (5 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) +ᵥ
    symplecticBall 1 1) ∪
    ((EuclideanSpace.single (0 : Fin 1) (5 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) +ᵥ
      symplecticBall 1 1)

/-- Definitional unfolding of `twoDisjointBallsOne`. -/
theorem twoDisjointBallsOne_def :
    twoDisjointBallsOne =
      ((-EuclideanSpace.single (0 : Fin 1) (5 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) +ᵥ
        symplecticBall 1 1) ∪
        ((EuclideanSpace.single (0 : Fin 1) (5 : ℝ), (0 : EuclideanSpace ℝ (Fin 1))) +ᵥ
          symplecticBall 1 1) := by rfl

private lemma twoDisjointBallsOne_eq_parts :
    twoDisjointBallsOne = (pLeft +ᵥ symplecticBall 1 1) ∪ (pRight +ᵥ symplecticBall 1 1) := rfl

/-- `twoDisjointBallsOne` is open in $\mathbb{R}^2$. -/
theorem isOpen_twoDisjointBallsOne : IsOpen twoDisjointBallsOne :=
  ((isOpen_symplecticBall 1 1).vadd _).union ((isOpen_symplecticBall 1 1).vadd _)

/-- `twoDisjointBallsOne` is nonempty. -/
theorem nonempty_twoDisjointBallsOne : twoDisjointBallsOne.Nonempty :=
  ⟨pLeft, Or.inl ⟨0, zero_mem_symplecticBall zero_lt_one, by simp [pLeft]⟩⟩

/-- `twoDisjointBallsOne` is bounded in $\mathbb{R}^2$. -/
theorem isBounded_twoDisjointBallsOne : Bornology.IsBounded twoDisjointBallsOne := by
  have hball_bdd : Bornology.IsBounded (symplecticBall 1 1) := by
    refine (Metric.isBounded_ball (r := 1)
      (x := (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))).subset fun x hx ↦ ?_
    rw [mem_symplecticBall_iff_sq zero_lt_one, one_pow] at hx
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨by nlinarith [norm_nonneg x.1, sq_nonneg ‖x.2‖],
      by nlinarith [norm_nonneg x.2, sq_nonneg ‖x.1‖]⟩
  exact (hball_bdd.vadd _).union (hball_bdd.vadd _)

private lemma closure_twoDisjointBallsOne_bounds :
    closure (pLeft +ᵥ symplecticBall 1 1) ⊆ {y | y.1 0 ≤ -4} ∧
    closure (pRight +ᵥ symplecticBall 1 1) ⊆ {y | 4 ≤ y.1 0} := by
  have hπ₀ : Continuous (fun y : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ y.1 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
  refine ⟨closure_minimal ?_ (isClosed_le hπ₀ continuous_const),
    closure_minimal ?_ (isClosed_le continuous_const hπ₀)⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_symplecticBall_iff_sq zero_lt_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hx
    have hx1 : x.1 0 ≤ 1 := by nlinarith [sq_nonneg (x.1 0 - 1), sq_nonneg ‖x.2‖]
    change (-EuclideanSpace.single (0 : Fin 1) (5 : ℝ) + x.1) 0 ≤ -4
    simpa [PiLp.add_apply] using by linarith
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_symplecticBall_iff_sq zero_lt_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hx
    have hx1 : -1 ≤ x.1 0 := by nlinarith [sq_nonneg (x.1 0 + 1), sq_nonneg ‖x.2‖]
    change 4 ≤ (EuclideanSpace.single (0 : Fin 1) (5 : ℝ) + x.1) 0
    simpa [PiLp.add_apply] using by linarith

private lemma disjoint_closure_twoDisjointBallsOne_parts :
    Disjoint (closure (pLeft +ᵥ symplecticBall 1 1)) (closure (pRight +ᵥ symplecticBall 1 1)) :=
  Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    have h₁ : y.1 0 ≤ -4 := closure_twoDisjointBallsOne_bounds.1 hy₁
    have h₂ : 4 ≤ y.1 0 := closure_twoDisjointBallsOne_bounds.2 hy₂
    linarith

/-- `twoDisjointBallsOne` is not convex. -/
theorem not_convex_twoDisjointBallsOne : ¬ Convex ℝ twoDisjointBallsOne := by
  intro hconv
  have hp₁ : pLeft ∈ twoDisjointBallsOne :=
    Or.inl ⟨0, zero_mem_symplecticBall zero_lt_one, by simp [pLeft]⟩
  have hp₂ : pRight ∈ twoDisjointBallsOne :=
    Or.inr ⟨0, zero_mem_symplecticBall zero_lt_one, by simp [pRight]⟩
  have hmid : (1 / 2 : ℝ) • pLeft + (1 / 2 : ℝ) • pRight = 0 := by ext i <;> simp [pLeft, pRight]
  have h0 : (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∈ twoDisjointBallsOne :=
    hmid ▸ hconv hp₁ hp₂ (by positivity) (by positivity) (by ring)
  rcases twoDisjointBallsOne_eq_parts ▸ h0 with hL | hR
  · have : (0 : ℝ) ≤ -4 := by simpa using closure_twoDisjointBallsOne_bounds.1 (subset_closure hL)
    linarith
  · have : (4 : ℝ) ≤ 0 := by simpa using closure_twoDisjointBallsOne_bounds.2 (subset_closure hR)
    linarith

private lemma isSymplecticEmbeddingOn_vadd {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (U : Set _) :
    (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).IsSymplecticEmbeddingOn U (a +ᵥ U)
      (fun x ↦ a + x) := by
  rw [SymplecticForm.isSymplecticEmbeddingOn_iff]
  refine ⟨(contDiff_const.add contDiff_id).contDiffOn, fun x hx ↦ ⟨x, hx, rfl⟩,
    (add_right_injective a).injOn, fun x _ u v ↦ ?_⟩
  have hfd : HasFDerivAt (fun y ↦ a + y) (0 + ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_const a x).add (hasFDerivAt_id x)
  rw [zero_add] at hfd; rw [hfd.fderiv]; simp

/-- The Hofer–Zehnder capacity of `twoDisjointBallsOne` is $\pi$. -/
theorem hoferZehnderCapacity_twoDisjointBallsOne :
    hoferZehnderCapacity 1 twoDisjointBallsOne = ENNReal.ofReal Real.pi := by
  have hshift : ∀ a : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      hoferZehnderCapacity 1 (a +ᵥ symplecticBall 1 1) = ENNReal.ofReal Real.pi := fun a ↦ by
    have hle₁ := hoferZehnderCapacity_le_of_isSymplecticEmbeddingOn (isOpen_symplecticBall 1 1)
      ((isOpen_symplecticBall 1 1).vadd a) (isSymplecticEmbeddingOn_vadd a (symplecticBall 1 1))
    have hle₂ : hoferZehnderCapacity 1 (a +ᵥ symplecticBall 1 1) ≤
        hoferZehnderCapacity 1 (symplecticBall 1 1) := by
      simpa [neg_vadd_vadd] using hoferZehnderCapacity_le_of_isSymplecticEmbeddingOn
        ((isOpen_symplecticBall 1 1).vadd a) (((isOpen_symplecticBall 1 1).vadd a).vadd (-a))
        (isSymplecticEmbeddingOn_vadd (-a) (a +ᵥ symplecticBall 1 1))
    simpa [hoferZehnderCapacity_symplecticBall zero_lt_one] using le_antisymm hle₂ hle₁
  rw [twoDisjointBallsOne_eq_parts, hoferZehnderCapacity_union_of_disjoint_closure
    ((isOpen_symplecticBall 1 1).vadd _) ((isOpen_symplecticBall 1 1).vadd _)
    disjoint_closure_twoDisjointBallsOne_parts, hshift, hshift, max_self]

/-- The cylindrical capacity of `twoDisjointBallsOne` is at least $2\pi$. -/
theorem two_pi_le_cylindricalCapacity_twoDisjointBallsOne :
    ENNReal.ofReal (2 * Real.pi) ≤ cylindricalCapacity 1 twoDisjointBallsOne := by
  have hhaar : Measure.IsAddHaarMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hdisj := disjoint_closure_twoDisjointBallsOne_parts.mono subset_closure subset_closure
  have hvol_two : volume twoDisjointBallsOne = ENNReal.ofReal (2 * Real.pi) := by
    rw [twoDisjointBallsOne_eq_parts, measure_union hdisj
      (((isOpen_symplecticBall 1 1).vadd _).measurableSet), measure_vadd, measure_vadd,
      volume_symplecticBall 1 1]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one, ← ENNReal.ofReal_add Real.pi_nonneg Real.pi_nonneg, two_mul]
  rw [cylindricalCapacity_def]; refine le_iInf₂ fun r hr ↦ le_iInf fun ⟨f, hf⟩ ↦ ?_
  have hle := volume_le_of_isSymplecticEmbeddingOn isOpen_twoDisjointBallsOne hf
  rw [hvol_two, symplecticCylinder_one_eq_symplecticBall_one r, volume_symplecticBall 1 r] at hle
  simpa [mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm] using hle

/-- **Non-convex refutation witness in $\mathbb{R}^2$:** `twoDisjointBallsOne` violates
`StrongViterboConjectureFor 1`. -/
theorem not_strongViterboConjectureFor_twoDisjointBallsOne :
    ¬ StrongViterboConjectureFor 1 twoDisjointBallsOne := by
  rw [strongViterboConjectureFor_iff_gromovWidth_eq_cylindricalCapacity isOpen_twoDisjointBallsOne]
  intro heq
  have hle_pi : gromovWidth 1 twoDisjointBallsOne ≤ ENNReal.ofReal Real.pi :=
    hoferZehnderCapacity_twoDisjointBallsOne ▸
      SymplecticCapacity.gromovWidth_le_apply (isNormalized_hoferZehnderSymplecticCapacity 1)
        isOpen_twoDisjointBallsOne
  have hge_2pi : ENNReal.ofReal (2 * Real.pi) ≤ gromovWidth 1 twoDisjointBallsOne :=
    heq.symm ▸ two_pi_le_cylindricalCapacity_twoDisjointBallsOne
  have hlt : ENNReal.ofReal Real.pi < ENNReal.ofReal (2 * Real.pi) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [Real.pi_pos])
  exact not_lt_of_ge (hle_pi.trans' hge_2pi) hlt

end ViterboConjectures

end TauCeti

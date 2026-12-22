module

public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic

import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smooth Diagonal Riemannian Metrics and Orthonormal-Frame Levi-Civita Connections

Smooth diagonal Riemannian metrics $g = \sum_{i=1}^d a_i(x)^2 \, (dx^i)^2$ with smooth
nowhere-vanishing scale functions $a_i$ on `EuclideanSpace ℝ (Fin d)` and on open submanifolds
`U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))`, together with their canonical orthonormal
frames $e_i = a_i(x)^{-1} \partial_{x^i}$, coordinate partial derivative calculus, Riemannian
gradients, closed-form Levi-Civita connection formulas, three-dimensional specializations, and
polar and hyperbolic horospherical examples.

## Main declarations

* `Bundle.ContMDiffRiemannianMetric.diagonalRiemannianMetric`, `diagonalFrame`, `coordPartial`,
  `leviCivitaConnection_diagonalFrame_of_ne`, `leviCivitaConnection_diagonalFrame_self`,
  `mgradient_diagonalRiemannianMetric`
* `Bundle.ContMDiffRiemannianMetric.openDiagonalRiemannianMetric`, `openDiagonalFrame`,
  `openCoordPartial`, `leviCivitaConnection_openDiagonalFrame_of_ne`,
  `leviCivitaConnection_openDiagonalFrame_self`, `mgradient_openDiagonalRiemannianMetric`
* `Bundle.ContMDiffRiemannianMetric.polarHalfPlaneMetric`, `leviCivitaConnection_polarRadialField`,
  `hyperbolicHorosphericalMetric`, `leviCivitaConnection_hyperbolicConcircularField`

## References

* Beldjilali Gherici, Benaoumeur Bayour, Habib Bouzir, *Torse-forming vector field with certain
  deformations*, arXiv:2602.00112 (2026) (source licensed under CC BY 4.0).
-/

public section

open Bornology Bundle CovariantDerivative Function Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold Topology

noncomputable section

namespace Bundle.ContMDiffRiemannianMetric

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Pointwise Diagonal Forms and Orthonormal-Frame Koszul Engine -/

private def pointDiagForm {d : ℕ} (s : Fin d → ℝ) : E[d] →L[ℝ] E[d] →L[ℝ] ℝ :=
  ∑ i : Fin d,
    ((s i) ^ 2 • (EuclideanSpace.proj i : E[d] →L[ℝ] ℝ)).smulRight (EuclideanSpace.proj i)

private lemma pointDiagForm_apply {d : ℕ} (s : Fin d → ℝ) (v w : E[d]) :
    pointDiagForm s v w = ∑ i : Fin d, (s i) ^ 2 * (v i * w i) := by
  simp only [pointDiagForm, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, mul_assoc]

private lemma pointDiagForm_symm {d : ℕ} (s : Fin d → ℝ) (v w : E[d]) :
    pointDiagForm s v w = pointDiagForm s w v := by
  simp only [pointDiagForm_apply, mul_comm (v _) (w _)]

private lemma contDiff_pointDiagForm {d : ℕ} : ContDiff ℝ ∞ (pointDiagForm (d := d)) := by
  unfold pointDiagForm; refine ContDiff.sum fun i _ ↦ ?_
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff (n := ∞)
  exact ((hp.pow 2).smul_const (EuclideanSpace.proj i)).smulRight contDiff_const

private lemma isCoercive_pointDiagForm {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, s i ≠ 0) :
    IsCoercive (pointDiagForm s) := by
  rcases isEmpty_or_nonempty (Fin d) with _ | _
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩; rw [Subsingleton.elim v 0]; simp
  · let S : Finset ℝ := Finset.univ.image (fun i : Fin d ↦ (s i) ^ 2)
    have hSne : S.Nonempty := Finset.univ_nonempty.image _
    obtain ⟨i₀, _, hiC⟩ := Finset.mem_image.mp (S.min'_mem hSne)
    refine ⟨S.min' hSne, hiC ▸ sq_pos_of_ne_zero (hs i₀), fun v ↦ ?_⟩
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d ↦ ℝ) v
    have hnorm : ‖v‖ * ‖v‖ = ∑ i : Fin d, v i * v i := by
      rw [sq] at hsq; refine hsq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Real.norm_eq_abs, sq, abs_mul_abs_self]
    rw [mul_assoc, hnorm, Finset.mul_sum, pointDiagForm_apply]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (mul_self_nonneg (v i))

private lemma pointDiagForm_scaledSingle {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, s i ≠ 0)
    (i j : Fin d) : ∑ k : Fin d, (s k) ^ 2 * ((((s i)⁻¹ • EuclideanSpace.single i (1 : ℝ)) k) *
      (((s j)⁻¹ • EuclideanSpace.single j (1 : ℝ)) k)) = if i = j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp only [PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
      have hne := hs i; field_simp
    · simp [hij]
  · intro k _ hki; simp [PiLp.single_apply, hki]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma eq_sum_scaledSingle {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i, s i ≠ 0) (v : E[d]) :
    v = ∑ k : Fin d, ((s k)⁻¹ • ∑ i : Fin d, (s i) ^ 2 * (v i *
      (EuclideanSpace.single k (1 : ℝ)) i)) • ((s k)⁻¹ • EuclideanSpace.single k (1 : ℝ)) := by
  ext m; have happ := map_sum (EuclideanSpace.proj m : E[d] →L[ℝ] ℝ)
    (fun k : Fin d ↦ ((s k)⁻¹ • ∑ i : Fin d, (s i) ^ 2 * (v i *
      (EuclideanSpace.single k (1 : ℝ)) i)) • ((s k)⁻¹ • EuclideanSpace.single k (1 : ℝ))) .univ
  simp only [EuclideanSpace.coe_proj] at happ; rw [happ, Finset.sum_eq_single m]
  · simp only [PiLp.smul_apply, smul_eq_mul]; rw [Finset.sum_eq_single m]
    · simp only [PiLp.single_apply, ↓reduceIte, mul_one]; have hne := hs m; field_simp
    · intro i _ him; simp [him]
    · intro hm; exact (hm (Finset.mem_univ m)).elim
  · intro k _ hkm; simp [PiLp.single_apply, Ne.symm hkm]
  · intro hm; exact (hm (Finset.mem_univ m)).elim

section KoszulEngine
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E[d] M] [IsManifold (𝓡 d) ∞ M]

private lemma mlieBracket_inv_smul_commuting {a : Fin d → M → ℝ}
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : M), a i x ≠ 0)
    (cField : Fin d → Π y : M, TangentSpace (𝓡 d) y)
    (hc_diff : ∀ r (x : M), MDiffAt (T% (cField r)) x)
    (hbr_c : ∀ i j (x : M), mlieBracket (𝓡 d) (cField i) (cField j) x = 0)
    (e : Fin d → Π y : M, TangentSpace (𝓡 d) y) (he_eq : ∀ r, e r = (fun y ↦ (a r y)⁻¹) • cField r)
    (part : Fin d → (M → ℝ) → M → ℝ) (hd_inv : ∀ r s (x : M),
      mvfderiv (𝓡 d) (fun y ↦ (a r y)⁻¹) x (cField s x) = -part s (a r) x / (a r x) ^ 2)
    (i j : Fin d) (x : M) : mlieBracket (𝓡 d) (e i) (e j) x =
      (part j (a i) x / (a i x * a j x)) • e i x - (part i (a j) x / (a i x * a j x)) • e j x := by
  have hinv_diff (r : Fin d) : MDiffAt (fun y ↦ (a r y)⁻¹) x :=
    (((ha r).inv₀ (ha_ne r)) x).mdifferentiableAt (by simp)
  have hc_eq (r : Fin d) : cField r x = a r x • e r x := by
    rw [he_eq r, Pi.smul_apply', smul_smul, mul_inv_cancel₀ (ha_ne r x), one_smul]
  conv_lhs => rw [he_eq i, he_eq j, mlieBracket_smul_right (hinv_diff j) (hc_diff j x),
    mlieBracket_smul_left (hinv_diff i) (hc_diff i x), hbr_c i j x, smul_zero, add_zero,
    Pi.smul_apply', map_smul, smul_eq_mul, hd_inv j i x, hd_inv i j x, hc_eq j, hc_eq i]
  simp only [smul_smul]; have hai := ha_ne i x; have haj := ha_ne j x
  rw [sub_eq_add_neg, add_comm]; congr 1
  · congr 1; field_simp
  · rw [← neg_smul]; congr 1; field_simp

section FrameKoszul
variable (g : ContMDiffRiemannianMetric (𝓡 d) ∞ E[d] (fun x : M ↦ TangentSpace (𝓡 d) x))
  (e : Fin d → Π x : M, TangentSpace (𝓡 d) x) (he_diff : ∀ i (x : M), MDiffAt (T% (e i)) x)
  (he_orth : ∀ (x : M) (i j : Fin d), g.inner x (e i x) (e j x) = if i = j then 1 else 0)
  (γ : Fin d → Fin d → M → ℝ) (he_br : ∀ (i j : Fin d) (x : M),
    mlieBracket (𝓡 d) (e i) (e j) x = γ j i x • e i x - γ i j x • e j x)
include he_diff he_orth he_br

private lemma koszul_orthonormalFrame_inner (i j k : Fin d) (x : M) :
    (let _ : RiemannianBundle _ := ⟨g.toRiemannianMetric⟩;
      g.inner x (leviCivitaConnection (𝓡 d) M (e j) x (e i x)) (e k x)) =
      (if i = k then γ j i x else 0) - (if i = j then γ k i x else 0) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 d) y) := ⟨g.toRiemannianMetric⟩
  have h2 := two_inner_leviCivitaConnection_eq_koszul (I := 𝓡 d) (M := M)
    (he_diff i x) (he_diff j x) (he_diff k x)
  have hc (r s : Fin d) : (fun y : M ↦ Inner.inner ℝ (e r y) (e s y)) =
      fun _ ↦ if r = s then (1 : ℝ) else 0 := funext fun y ↦ he_orth y r s
  rw [TauCeti.Manifold.koszul_apply, hc j k, hc k i, hc i j] at h2
  simp only [mvfderiv_const, zero_apply, add_zero, sub_zero, zero_add] at h2
  change 2 * g.inner x (leviCivitaConnection (𝓡 d) M (e j) x (e i x)) (e k x) =
    g.inner x (mlieBracket (𝓡 d) (e i) (e j) x) (e k x) -
      g.inner x (mlieBracket (𝓡 d) (e i) (e k) x) (e j x) -
      g.inner x (mlieBracket (𝓡 d) (e j) (e k) x) (e i x) at h2
  rw [he_br i j x, he_br i k x, he_br j k x] at h2
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, he_orth] at h2
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i k with rfl | hik <;> simp [*, Ne.symm] at h2 ⊢ <;> linarith
  · rcases eq_or_ne i k with rfl | hik
    · simp [hij, Ne.symm hij] at h2 ⊢; linarith
    · rcases eq_or_ne j k with rfl | hjk
      · simp [hij, Ne.symm hij] at h2 ⊢; linarith
      · simp [hij, Ne.symm hij, hik, Ne.symm hik, hjk, Ne.symm hjk] at h2 ⊢; linarith

private lemma koszul_orthonormalFrame_of_ne
    (he_sum : ∀ (x : M) (v : TangentSpace (𝓡 d) x), v = ∑ k : Fin d, g.inner x v (e k x) • e k x)
    {i j : Fin d} (hij : i ≠ j) (x : M) : (let _ : RiemannianBundle _ := ⟨g.toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) M (e j) x (e i x)) = γ j i x • e i x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 d) y) := ⟨g.toRiemannianMetric⟩
  rw [he_sum x (leviCivitaConnection (𝓡 d) M (e j) x (e i x)), Finset.sum_eq_single i]
  · rw [koszul_orthonormalFrame_inner g e he_diff he_orth γ he_br i j i x]; simp [hij]
  · intro k _ hki; rw [koszul_orthonormalFrame_inner g e he_diff he_orth γ he_br i j k x]
    simp [Ne.symm hki, hij]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma koszul_orthonormalFrame_self
    (he_sum : ∀ (x : M) (v : TangentSpace (𝓡 d) x), v = ∑ k : Fin d, g.inner x v (e k x) • e k x)
    (i : Fin d) (x : M) : (let _ : RiemannianBundle _ := ⟨g.toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) M (e i) x (e i x)) =
      -∑ k ∈ Finset.univ.erase i, γ k i x • e k x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 d) y) := ⟨g.toRiemannianMetric⟩
  rw [he_sum x (leviCivitaConnection (𝓡 d) M (e i) x (e i x)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hself : g.inner x (leviCivitaConnection (𝓡 d) M (e i) x (e i x)) (e i x) = 0 := by
    rw [koszul_orthonormalFrame_inner g e he_diff he_orth γ he_br i i i x]; simp
  rw [hself, zero_smul, zero_add, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [koszul_orthonormalFrame_inner g e he_diff he_orth γ he_br i i k x]
  simp [Ne.symm (Finset.ne_of_mem_erase hk), neg_smul]
end FrameKoszul

private lemma mgradient_orthonormalFrame {a : Fin d → M → ℝ}
    (g : ContMDiffRiemannianMetric (𝓡 d) ∞ E[d] (fun x : M ↦ TangentSpace (𝓡 d) x))
    (e : Fin d → Π x : M, TangentSpace (𝓡 d) x)
    (he_sum : ∀ (x : M) (v : TangentSpace (𝓡 d) x), v = ∑ k : Fin d, g.inner x v (e k x) • e k x)
    (part : Fin d → (M → ℝ) → M → ℝ)
    (hd_e : ∀ r (φ : M → ℝ) (x : M), mvfderiv (𝓡 d) φ x (e r x) = (a r x)⁻¹ * part r φ x)
    (φ : M → ℝ) (x : M) : (let _ : RiemannianBundle _ := ⟨g.toRiemannianMetric⟩;
      TauCeti.Manifold.mgradient (𝓡 d) φ x) = ∑ i : Fin d, (part i φ x / a i x) • e i x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 d) y) := ⟨g.toRiemannianMetric⟩
  rw [he_sum x (TauCeti.Manifold.mgradient (𝓡 d) φ x)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hin : g.inner x (TauCeti.Manifold.mgradient (𝓡 d) φ x) (e i x) =
      mvfderiv (𝓡 d) φ x (e i x) := TauCeti.Manifold.inner_mgradient (e i x)
  rw [hin, hd_e, div_eq_mul_inv, mul_comm]

private lemma leibniz_smul_frame_of_ne {a : Fin d → M → ℝ}
    {e : Fin d → Π x : M, TangentSpace (𝓡 d) x} (he_diff : ∀ r (x : M), MDiffAt (T% (e r)) x)
    (part : Fin d → (M → ℝ) → M → ℝ)
    (hd_e : ∀ r (φ : M → ℝ) (x : M), mvfderiv (𝓡 d) φ x (e r x) = (a r x)⁻¹ * part r φ x)
    (cov : CovariantDerivative (𝓡 d) E[d] (fun x : M ↦ TangentSpace (𝓡 d) x))
    {c : M → ℝ} {x : M} (hc : MDiffAt c x) {i m : Fin d}
    (hcov_ne : cov (e m) x (e i x) = (part m (a i) x / (a i x * a m x)) • e i x) :
    cov (fun y ↦ c y • e m y) x (e i x) =
      (part i c x / a i x) • e m x + (c x * part m (a i) x / (a i x * a m x)) • e i x := by
  have happ := DFunLike.congr_fun
    (cov.isCovariantDerivativeOnUniv.leibniz (he_diff m x) hc (mem_univ x)) (e i x)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at happ
  rw [show (fun y ↦ c y • e m y) = c • e m from rfl, happ, hd_e, hcov_ne, smul_smul, add_comm]
  congr 2 <;> ring

private lemma leibniz_smul_frame_self {a : Fin d → M → ℝ}
    {e : Fin d → Π x : M, TangentSpace (𝓡 d) x} (he_diff : ∀ r (x : M), MDiffAt (T% (e r)) x)
    (part : Fin d → (M → ℝ) → M → ℝ)
    (hd_e : ∀ r (φ : M → ℝ) (x : M), mvfderiv (𝓡 d) φ x (e r x) = (a r x)⁻¹ * part r φ x)
    (cov : CovariantDerivative (𝓡 d) E[d] (fun x : M ↦ TangentSpace (𝓡 d) x))
    {c : M → ℝ} {x : M} (hc : MDiffAt c x) (m : Fin d)
    (hcov_self : cov (e m) x (e m x) =
      -∑ k ∈ Finset.univ.erase m, (part k (a m) x / (a m x * a k x)) • e k x) :
    cov (fun y ↦ c y • e m y) x (e m x) = (part m c x / a m x) • e m x -
      c x • ∑ k ∈ Finset.univ.erase m, (part k (a m) x / (a m x * a k x)) • e k x := by
  have happ := DFunLike.congr_fun
    (cov.isCovariantDerivativeOnUniv.leibniz (he_diff m x) hc (mem_univ x)) (e m x)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at happ
  rw [show (fun y ↦ c y • e m y) = c • e m from rfl, happ, hd_e, hcov_self, smul_neg, add_comm,
    ← sub_eq_add_neg, div_eq_mul_inv, mul_comm (part m c x)]

private lemma fin3_sum_erase_zero {V : Type*} [AddCommGroup V] (f : Fin 3 → V) :
    -∑ k ∈ Finset.univ.erase (0 : Fin 3), f k = -f 1 - f 2 := by
  rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.sum_pair (by decide),
    neg_add, sub_eq_add_neg]

private lemma fin3_sum_erase_one {V : Type*} [AddCommGroup V] (f : Fin 3 → V) :
    -∑ k ∈ Finset.univ.erase (1 : Fin 3), f k = -f 0 - f 2 := by
  rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide, Finset.sum_pair (by decide),
    neg_add, sub_eq_add_neg]

private lemma fin3_sum_erase_two {V : Type*} [AddCommGroup V] (f : Fin 3 → V) :
    -∑ k ∈ Finset.univ.erase (2 : Fin 3), f k = -f 0 - f 1 := by
  rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide, Finset.sum_pair (by decide),
    neg_add, sub_eq_add_neg]
end KoszulEngine

/-! ### 2. Diagonal Metric, Frame, and Coordinate Calculus on `EuclideanSpace ℝ (Fin d)` -/

section ModelSpace
variable {d : ℕ}

/-- Smooth diagonal Riemannian metric $\sum_{i=1}^d a_i(x)^2 (dx^i)^2$ on `E[d]`. -/
def diagonalRiemannianMetric (a : Fin d → E[d] → ℝ) (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i))
    (ha_ne : ∀ i x, a i x ≠ 0) :
    ContMDiffRiemannianMetric (𝓡 d) ∞ E[d] (fun x : E[d] ↦ TangentSpace (𝓡 d) x) :=
  TauCeti.coerciveRiemannianMetric (fun x ↦ pointDiagForm (fun i ↦ a i x))
    (contDiff_pointDiagForm.comp (contDiff_pi.mpr fun i ↦ contMDiff_iff_contDiff.mp (ha i)))
    (fun x v w ↦ pointDiagForm_symm (fun i ↦ a i x) v w)
    (fun x ↦ isCoercive_pointDiagForm (fun i ↦ ha_ne i x))

@[simp, grind =] theorem diagonalRiemannianMetric_inner (a : Fin d → E[d] → ℝ)
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i x, a i x ≠ 0)
    (x : E[d]) (u w : TangentSpace (𝓡 d) x) :
    (diagonalRiemannianMetric a ha ha_ne).inner x u w = ∑ i : Fin d, (a i x) ^ 2 *
      ((tangentSpaceCastModel (𝓡 d) x u) i * (tangentSpaceCastModel (𝓡 d) x w) i) :=
  (TauCeti.coerciveRiemannianMetric_inner _ _ _ _ x u w).trans
    (pointDiagForm_apply (fun i ↦ a i x) _ _)

/-- Canonical orthonormal frame $e_i(x) = a_i(x)^{-1} \partial_{x^i}$ on `E[d]`. -/
def diagonalFrame (a : Fin d → E[d] → ℝ) (i : Fin d) (x : E[d]) : TangentSpace (𝓡 d) x :=
  (tangentSpaceCastModel (𝓡 d) x).symm ((a i x)⁻¹ • EuclideanSpace.single i 1)

theorem diagonalFrame_def (a : Fin d → E[d] → ℝ) (i : Fin d) (x : E[d]) : diagonalFrame a i x =
    (tangentSpaceCastModel (𝓡 d) x).symm ((a i x)⁻¹ • EuclideanSpace.single i 1) := by rfl

/-- Smoothness of `diagonalFrame a i` as a tangent-bundle section. -/
theorem contMDiff_diagonalFrame {a : Fin d → E[d] → ℝ} (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i))
    (ha_ne : ∀ i x, a i x ≠ 0) (i : Fin d) : ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun x ↦ (⟨x, diagonalFrame a i x⟩ : TangentBundle (𝓡 d) E[d])) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := diagonalFrame a i)).2
    (((contMDiff_iff_contDiff.mp (ha i)).inv (ha_ne i)).smul contDiff_const)

/-- Manifold differentiability of `diagonalFrame a i` at `x`. -/
theorem mdifferentiableAt_diagonalFrame {a : Fin d → E[d] → ℝ}
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i x, a i x ≠ 0) (i : Fin d) (x : E[d]) :
    MDiffAt (T% (diagonalFrame a i)) x :=
  ((contMDiff_diagonalFrame ha ha_ne i) x).mdifferentiableAt (by simp)

@[simp high, grind =] theorem diagonalRiemannianMetric_inner_diagonalFrame (a : Fin d → E[d] → ℝ)
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i x, a i x ≠ 0) (x : E[d]) (i j : Fin d) :
    (diagonalRiemannianMetric a ha ha_ne).inner x (diagonalFrame a i x) (diagonalFrame a j x) =
      if i = j then 1 else 0 := by
  rw [diagonalRiemannianMetric_inner, diagonalFrame_def, diagonalFrame_def,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact pointDiagForm_scaledSingle (fun k ↦ ha_ne k x) i j

/-- Orthonormal expansion of any tangent vector in `diagonalFrame`. -/
theorem eq_sum_diagonalFrame (a : Fin d → E[d] → ℝ) (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i))
    (ha_ne : ∀ i x, a i x ≠ 0) (x : E[d]) (v : TangentSpace (𝓡 d) x) : v = ∑ k : Fin d,
      (diagonalRiemannianMetric a ha ha_ne).inner x v (diagonalFrame a k x) •
        diagonalFrame a k x := by
  apply (tangentSpaceCastModel (𝓡 d) x).injective
  simp only [map_sum, map_smul, diagonalRiemannianMetric_inner, diagonalFrame_def,
    ContinuousLinearEquiv.apply_symm_apply]
  exact eq_sum_scaledSingle (fun k ↦ ha_ne k x) (tangentSpaceCastModel (𝓡 d) x v)

/-- Continuous linear map extensionality along `diagonalFrame`. -/
theorem clm_ext_diagonalFrame {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {a : Fin d → E[d] → ℝ} (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i x, a i x ≠ 0)
    {x : E[d]} {L₁ L₂ : TangentSpace (𝓡 d) x →L[ℝ] F}
    (h : ∀ i : Fin d, L₁ (diagonalFrame a i x) = L₂ (diagonalFrame a i x)) : L₁ = L₂ := by
  ext v; rw [eq_sum_diagonalFrame a ha ha_ne x v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h i]

/-- The $i$-th coordinate partial derivative $\partial \varphi / \partial x^i$ on `E[d]`. -/
def coordPartial (i : Fin d) (φ : E[d] → ℝ) (x : E[d]) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

theorem coordPartial_def (i : Fin d) (φ : E[d] → ℝ) (x : E[d]) :
    coordPartial i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by rfl

/-- Directional derivative of `φ` along `diagonalFrame a i x`. -/
theorem mvfderiv_diagonalFrame (a : Fin d → E[d] → ℝ) (i : Fin d) (φ : E[d] → ℝ) (x : E[d]) :
    mvfderiv (𝓡 d) φ x (diagonalFrame a i x) = (a i x)⁻¹ * coordPartial i φ x := by
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    diagonalFrame_def]
  change fderiv ℝ φ x ((a i x)⁻¹ • EuclideanSpace.single i 1) = (a i x)⁻¹ * coordPartial i φ x
  rw [map_smul, smul_eq_mul, coordPartial_def]

@[simp] theorem coordPartial_const (i : Fin d) (c : ℝ) (x : E[d]) :
    coordPartial i (fun _ ↦ c) x = 0 := by simp [coordPartial_def]

@[simp] theorem coordPartial_coord (i j : Fin d) (x : E[d]) :
    coordPartial i (fun y : E[d] ↦ y j) x = if i = j then 1 else 0 := by
  rw [coordPartial_def]
  change fderiv ℝ (EuclideanSpace.proj j : E[d] →L[ℝ] ℝ) x (EuclideanSpace.single i 1) =
    if i = j then 1 else 0
  rw [ContinuousLinearMap.fderiv]
  change (EuclideanSpace.single i (1 : ℝ)) j = if i = j then 1 else 0
  rw [PiLp.single_apply]; rcases eq_or_ne i j with rfl | hij <;> simp [*, Ne.symm]

section CoordCalculus
variable {i j : Fin d} {ψ : ℝ → ℝ} {φ θ : E[d] → ℝ} {x : E[d]}
/-- Chain rule for `coordPartial` of `ψ ∘ φ`. -/
theorem coordPartial_comp (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    coordPartial i (fun y ↦ ψ (φ y)) x = deriv ψ (φ x) * coordPartial i φ x := by
  have h := hψ.hasDerivAt.comp_hasFDerivAt x hφ.hasFDerivAt
  change fderiv ℝ (ψ ∘ φ) x (EuclideanSpace.single i 1) = deriv ψ (φ x) * coordPartial i φ x
  rw [h.fderiv, smul_apply, smul_eq_mul, coordPartial_def]

/-- Chain rule for `coordPartial` of `fun y ↦ ψ (y j)`. -/
theorem coordPartial_comp_coord_eq (hψ : DifferentiableAt ℝ ψ (x j)) :
    coordPartial i (fun y : E[d] ↦ ψ (y j)) x = if i = j then deriv ψ (x j) else 0 := by
  have hproj : DifferentiableAt ℝ (fun y : E[d] ↦ y j) x :=
    (EuclideanSpace.proj j : E[d] →L[ℝ] ℝ).differentiableAt
  rw [coordPartial_comp hψ hproj, coordPartial_coord]; by_cases hij : i = j <;> simp [hij]

/-- Sum rule for `coordPartial`. -/
theorem coordPartial_add (hφ : DifferentiableAt ℝ φ x) (hθ : DifferentiableAt ℝ θ x) :
    coordPartial i (fun y ↦ φ y + θ y) x = coordPartial i φ x + coordPartial i θ x := by
  rw [coordPartial_def, fderiv_fun_add hφ hθ, add_apply, coordPartial_def, coordPartial_def]

@[simp] theorem coordPartial_const_mul (i : Fin d) (c : ℝ) (φ : E[d] → ℝ) (x : E[d]) :
    coordPartial i (fun y ↦ c * φ y) x = c * coordPartial i φ x := by
  rw [coordPartial_def, show (fun y ↦ c * φ y) = c • φ from rfl, fderiv_const_smul_field,
    Pi.smul_apply, smul_apply, smul_eq_mul, coordPartial_def]

/-- Product rule for `coordPartial`. -/
theorem coordPartial_mul (hφ : DifferentiableAt ℝ φ x) (hθ : DifferentiableAt ℝ θ x) :
    coordPartial i (fun y ↦ φ y * θ y) x =
      coordPartial i φ x * θ x + φ x * coordPartial i θ x := by
  rw [coordPartial_def, fderiv_fun_mul hφ hθ, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, coordPartial_def, coordPartial_def]; ring

/-- Reciprocal rule for `coordPartial`. -/
theorem coordPartial_inv (hφ : DifferentiableAt ℝ φ x) (hne : φ x ≠ 0) :
    coordPartial i (fun y ↦ (φ y)⁻¹) x = -coordPartial i φ x / (φ x) ^ 2 := by
  rw [coordPartial_comp (differentiableAt_inv hne) hφ, deriv_inv]; ring

/-- Quotient rule for `coordPartial`. -/
theorem coordPartial_div (hφ : DifferentiableAt ℝ φ x) (hθ : DifferentiableAt ℝ θ x)
    (hne : θ x ≠ 0) : coordPartial i (fun y ↦ φ y / θ y) x =
      (coordPartial i φ x * θ x - φ x * coordPartial i θ x) / (θ x) ^ 2 := by
  have hdiv : (fun y ↦ φ y / θ y) = fun y ↦ φ y * (θ y)⁻¹ := funext fun _ ↦ div_eq_mul_inv _ _
  rw [hdiv, coordPartial_mul hφ (hθ.fun_inv hne), coordPartial_inv hθ hne]; field_simp; ring

/-- Exponential rule for `coordPartial`. -/
theorem coordPartial_exp (hφ : DifferentiableAt ℝ φ x) :
    coordPartial i (fun y ↦ Real.exp (φ y)) x = Real.exp (φ x) * coordPartial i φ x := by
  rw [coordPartial_comp Real.differentiableAt_exp hφ, Real.deriv_exp]
end CoordCalculus

/-! ### 3. Lie Bracket, Levi-Civita Connection, and Gradient on `EuclideanSpace ℝ (Fin d)` -/

section ModelConnection
variable {a : Fin d → E[d] → ℝ}
  (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i x, a i x ≠ 0)
include ha ha_ne

/-- Manifold Lie bracket of two canonical diagonal frame fields on `E[d]`. -/
theorem mlieBracket_diagonalFrame (i j : Fin d) (x : E[d]) :
    mlieBracket (𝓡 d) (diagonalFrame a i) (diagonalFrame a j) x =
      (coordPartial j (a i) x / (a i x * a j x)) • diagonalFrame a i x -
        (coordPartial i (a j) x / (a i x * a j x)) • diagonalFrame a j x :=
  mlieBracket_inv_smul_commuting ha ha_ne
    (fun r y ↦ (tangentSpaceCastModel (𝓡 d) y).symm (EuclideanSpace.single r 1))
    (fun _ _ ↦ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2
      (differentiableAt_const _))
    (fun r s y ↦ mlieBracket_const_model_space (EuclideanSpace.single r 1)
      (EuclideanSpace.single s 1) y) (diagonalFrame a)
    (fun r ↦ funext fun y ↦ by simp only [diagonalFrame_def, Pi.smul_apply', map_smul])
    coordPartial (fun r s y ↦ by
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      exact coordPartial_inv ((contMDiff_iff_contDiff.mp (ha r)).differentiable (by simp) y)
        (ha_ne r y)) i j x

/-- Closed-form `leviCivitaConnection` derivative $\nabla_{e_i} e_j$ (`hij : i ≠ j`) on `E[d]`. -/
theorem leviCivitaConnection_diagonalFrame_of_ne {i j : Fin d} (hij : i ≠ j) (x : E[d]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) E[d] (diagonalFrame a j) x (diagonalFrame a i x)) =
      (coordPartial j (a i) x / (a i x * a j x)) • diagonalFrame a i x :=
  koszul_orthonormalFrame_of_ne (diagonalRiemannianMetric a ha ha_ne) (diagonalFrame a)
    (mdifferentiableAt_diagonalFrame ha ha_ne)
    (diagonalRiemannianMetric_inner_diagonalFrame a ha ha_ne)
    (fun r s y ↦ coordPartial r (a s) y / (a s y * a r y))
    (fun r s y ↦ by rw [mlieBracket_diagonalFrame ha ha_ne r s y, mul_comm (a s y) (a r y)])
    (eq_sum_diagonalFrame a ha ha_ne) hij x

/-- Closed-form `leviCivitaConnection` derivative $\nabla_{e_i} e_i$ on `E[d]`. -/
theorem leviCivitaConnection_diagonalFrame_self (i : Fin d) (x : E[d]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) E[d] (diagonalFrame a i) x (diagonalFrame a i x)) =
      -∑ k ∈ Finset.univ.erase i,
        (coordPartial k (a i) x / (a i x * a k x)) • diagonalFrame a k x :=
  koszul_orthonormalFrame_self (diagonalRiemannianMetric a ha ha_ne) (diagonalFrame a)
    (mdifferentiableAt_diagonalFrame ha ha_ne)
    (diagonalRiemannianMetric_inner_diagonalFrame a ha ha_ne)
    (fun r s y ↦ coordPartial r (a s) y / (a s y * a r y))
    (fun r s y ↦ by rw [mlieBracket_diagonalFrame ha ha_ne r s y, mul_comm (a s y) (a r y)])
    (eq_sum_diagonalFrame a ha ha_ne) i x

/-- Expansion of the Riemannian gradient of `φ` in `diagonalFrame`. -/
theorem mgradient_diagonalRiemannianMetric (φ : E[d] → ℝ) (x : E[d]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      TauCeti.Manifold.mgradient (𝓡 d) φ x) =
      ∑ i : Fin d, (coordPartial i φ x / a i x) • diagonalFrame a i x :=
  mgradient_orthonormalFrame (diagonalRiemannianMetric a ha ha_ne) (diagonalFrame a)
    (eq_sum_diagonalFrame a ha ha_ne) coordPartial (mvfderiv_diagonalFrame a) φ x

/-- Covariant derivative $\nabla_{e_i} (c \cdot e_m)$ along `diagonalFrame a i x` (`i ≠ m`). -/
theorem leviCivitaConnection_smul_diagonalFrame_of_ne {c : E[d] → ℝ} {x : E[d]}
    (hc : DifferentiableAt ℝ c x) {i m : Fin d} (him : i ≠ m) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) E[d]
        (fun y ↦ c y • diagonalFrame a m y) x (diagonalFrame a i x)) =
      (coordPartial i c x / a i x) • diagonalFrame a m x +
        (c x * coordPartial m (a i) x / (a i x * a m x)) • diagonalFrame a i x :=
  leibniz_smul_frame_of_ne (mdifferentiableAt_diagonalFrame ha ha_ne) coordPartial
    (mvfderiv_diagonalFrame a)
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) E[d])
    hc.mdifferentiableAt (leviCivitaConnection_diagonalFrame_of_ne ha ha_ne him x)

/-- Covariant derivative $\nabla_{e_m} (c \cdot e_m)$ along `diagonalFrame a m x`. -/
theorem leviCivitaConnection_smul_diagonalFrame_self {c : E[d] → ℝ} {x : E[d]}
    (hc : DifferentiableAt ℝ c x) (m : Fin d) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) E[d]
        (fun y ↦ c y • diagonalFrame a m y) x (diagonalFrame a m x)) =
      (coordPartial m c x / a m x) • diagonalFrame a m x -
        c x • ∑ k ∈ Finset.univ.erase m,
          (coordPartial k (a m) x / (a m x * a k x)) • diagonalFrame a k x :=
  leibniz_smul_frame_self (mdifferentiableAt_diagonalFrame ha ha_ne) coordPartial
    (mvfderiv_diagonalFrame a)
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) E[d])
    hc.mdifferentiableAt m (leviCivitaConnection_diagonalFrame_self ha ha_ne m x)
end ModelConnection
end ModelSpace

/-! ### 4. Three-Dimensional Specializations on `EuclideanSpace ℝ (Fin 3)` -/

section ModelSpaceFin3
variable {a : Fin 3 → E[3] → ℝ}
  (ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i x, a i x ≠ 0)
include ha ha_ne
local notation "df" => diagonalFrame a
local notation "cp" => coordPartial

/-- $\nabla_{e_0} e_0$ on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_zero_zero (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (diagonalFrame a 0) x (df 0 x)) =
      -((cp 1 (a 0) x / (a 0 x * a 1 x)) • df 1 x) -
        (cp 2 (a 0) x / (a 0 x * a 2 x)) • df 2 x := by
  rw [leviCivitaConnection_diagonalFrame_self ha ha_ne 0 x, fin3_sum_erase_zero]

/-- $\nabla_{e_1} e_0$ (`cov (diagonalFrame a 0) x (diagonalFrame a 1 x)`) on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_zero_one (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (df 0) x (df 1 x)) =
      (cp 0 (a 1) x / (a 1 x * a 0 x)) • df 1 x :=
  leviCivitaConnection_diagonalFrame_of_ne ha ha_ne (by decide) x

/-- $\nabla_{e_2} e_0$ (`cov (diagonalFrame a 0) x (diagonalFrame a 2 x)`) on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_zero_two (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (df 0) x (df 2 x)) =
      (cp 0 (a 2) x / (a 2 x * a 0 x)) • df 2 x :=
  leviCivitaConnection_diagonalFrame_of_ne ha ha_ne (by decide) x

/-- $\nabla_{e_0} e_1$ (`cov (diagonalFrame a 1) x (diagonalFrame a 0 x)`) on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_one_zero (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (df 1) x (df 0 x)) =
      (cp 1 (a 0) x / (a 0 x * a 1 x)) • df 0 x :=
  leviCivitaConnection_diagonalFrame_of_ne ha ha_ne (by decide) x

/-- $\nabla_{e_1} e_1$ on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_one_one (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (diagonalFrame a 1) x (df 1 x)) =
      -((cp 0 (a 1) x / (a 1 x * a 0 x)) • df 0 x) -
        (cp 2 (a 1) x / (a 1 x * a 2 x)) • df 2 x := by
  rw [leviCivitaConnection_diagonalFrame_self ha ha_ne 1 x, fin3_sum_erase_one]

/-- $\nabla_{e_2} e_1$ (`cov (diagonalFrame a 1) x (diagonalFrame a 2 x)`) on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_one_two (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (df 1) x (df 2 x)) =
      (cp 1 (a 2) x / (a 2 x * a 1 x)) • df 2 x :=
  leviCivitaConnection_diagonalFrame_of_ne ha ha_ne (by decide) x

/-- $\nabla_{e_0} e_2$ (`cov (diagonalFrame a 2) x (diagonalFrame a 0 x)`) on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_two_zero (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (df 2) x (df 0 x)) =
      (cp 2 (a 0) x / (a 0 x * a 2 x)) • df 0 x :=
  leviCivitaConnection_diagonalFrame_of_ne ha ha_ne (by decide) x

/-- $\nabla_{e_1} e_2$ (`cov (diagonalFrame a 2) x (diagonalFrame a 1 x)`) on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_two_one (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (df 2) x (df 1 x)) =
      (cp 2 (a 1) x / (a 1 x * a 2 x)) • df 1 x :=
  leviCivitaConnection_diagonalFrame_of_ne ha ha_ne (by decide) x

/-- $\nabla_{e_2} e_2$ on `E[3]`. -/
theorem leviCivitaConnection_diagonalFrame_two_two (x : E[3]) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (diagonalFrame a 2) x (df 2 x)) =
      -((cp 0 (a 2) x / (a 2 x * a 0 x)) • df 0 x) -
        (cp 1 (a 2) x / (a 2 x * a 1 x)) • df 1 x := by
  rw [leviCivitaConnection_diagonalFrame_self ha ha_ne 2 x, fin3_sum_erase_two]

/-- Covariant derivative $\nabla_{e_i} (c \cdot e_0)$ along `diagonalFrame a i x` on `E[3]`. -/
theorem leviCivitaConnection_smul_diagonalFrame_zero
    {c : E[3] → ℝ} {x : E[3]} (hc : DifferentiableAt ℝ c x) (i : Fin 3) :
    (let _ : RiemannianBundle _ := ⟨(diagonalRiemannianMetric a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3] (fun y ↦ c y • df 0 y) x (df i x)) =
      if i = 0 then (cp 0 c x / a 0 x) • df 0 x -
        (c x * cp 1 (a 0) x / (a 0 x * a 1 x)) • df 1 x -
        (c x * cp 2 (a 0) x / (a 0 x * a 2 x)) • df 2 x
      else (cp i c x / a i x) • df 0 x + (c x * cp 0 (a i) x / (a i x * a 0 x)) • df i x := by
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]
    rw [leviCivitaConnection_smul_diagonalFrame_self ha ha_ne hc 0,
      show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.sum_pair (by decide),
      smul_add, sub_sub]; simp only [smul_smul, mul_div_assoc]
  · simp only [hi, ↓reduceIte]; exact leviCivitaConnection_smul_diagonalFrame_of_ne ha ha_ne hc hi
end ModelSpaceFin3

/-! ### 5. Open-Submanifold Diagonal Metric, Frame, and Connection -/

section OpenSubmanifold
variable {d : ℕ} (U : Opens E[d])

private def openConstField (v : E[d]) (x : U) : TangentSpace (𝓡 d) x :=
  (tangentSpaceCastModel (𝓡 d) x).symm v

private lemma mpullback_subtypeVal_const (v : E[d]) :
    mpullback (𝓡 d) (𝓡 d) (Subtype.val : U → E[d])
      (fun _ : E[d] ↦ v : ∀ z : E[d], TangentSpace (𝓡 d) z) = openConstField U v := by
  let A : ∀ z : E[d], TangentSpace (𝓡 d) z := fun _ ↦ v
  change mpullback (𝓡 d) (𝓡 d) (Subtype.val : U → E[d]) A = openConstField U v
  funext x; rw [mpullback_apply, TauCeti.Manifold.mfderiv_subtype_val (I := 𝓡 d) x,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]; rfl

private lemma contMDiff_openConstField (v : E[d]) : ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun y : U ↦ (⟨y, openConstField U v y⟩ : TangentBundle (𝓡 d) U)) := by
  rw [← mpullback_subtypeVal_const]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 (contDiff_const (c := v)))
    |>.mpullback_vectorField (contMDiff_subtypeVal (I := 𝓡 d) (U := U) (n := ∞))
      (fun x ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val]; exact ContinuousLinearMap.isInvertible_equiv)
      le_rfl

private lemma mlieBracket_openConstField (u v : E[d]) (x : U) :
    mlieBracket (𝓡 d) (openConstField U u) (openConstField U v) x = 0 := by
  rw [← mpullback_subtypeVal_const, ← mpullback_subtypeVal_const]
  have h := mpullback_mlieBracket (I := 𝓡 d) (I' := 𝓡 d) (f := (Subtype.val : U → E[d]))
    (V := fun _ ↦ u) (W := fun _ ↦ v)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
      one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2 contDiffAt_const).mdifferentiableAt
      one_ne_zero)
    ((contMDiff_subtypeVal (I := 𝓡 d) (U := U) (n := 2)) x) (by simp)
  rw [← h]; simp only [mpullback, mlieBracket_const_model_space, map_zero]

/-- Smooth diagonal Riemannian metric $\sum_{i=1}^d a_i(x)^2 (dx^i)^2$ on `U : Opens E[d]`. -/
def openDiagonalRiemannianMetric (a : Fin d → U → ℝ)
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0) :
    ContMDiffRiemannianMetric (𝓡 d) ∞ E[d] (fun x : U ↦ TangentSpace (𝓡 d) x) where
  inner x := (tangentSpaceCastModel (𝓡 d) x).symm.arrowCongr
    ((tangentSpaceCastModel (𝓡 d) x).symm.arrowCongr (.refl ℝ ℝ)) (pointDiagForm (fun i ↦ a i x))
  symm x v w := by
    simpa [ContinuousLinearEquiv.arrowCongr_apply] using pointDiagForm_symm (fun i ↦ a i x) _ _
  pos x v hv := by
    simpa [ContinuousLinearEquiv.arrowCongr_apply] using
      (isCoercive_pointDiagForm (fun i ↦ ha_ne i x)).apply_self_pos
        (v := tangentSpaceCastModel (𝓡 d) x v) (by simpa using hv)
  isVonNBounded x := by
    obtain ⟨C, hC, h⟩ := isCoercive_pointDiagForm (fun i ↦ ha_ne i x)
    let e := tangentSpaceCastModel (𝓡 d) x
    refine ((NormedSpace.isVonNBounded_ball ℝ E[d] √(1 / C)).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv; refine ⟨e v, ?_, e.symm_apply_apply v⟩
    replace hv : pointDiagForm (fun i ↦ a i x) (e v) (e v) < 1 := by
      simpa [ContinuousLinearEquiv.arrowCongr_apply, e] using hv
    rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hC]
    linarith [h (e v), sq ‖e v‖]
  contMDiff := by
    intro x; rw [contMDiffAt_section_iff]
    refine ((contDiff_pointDiagForm.contMDiff.comp (contMDiff_pi_module_iff.2 ha))
      x).congr_of_eventuallyEq ?_
    filter_upwards [
      (trivializationAt E[d] (TangentSpace (𝓡 d) : U → Type _) x).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt E[d] (TangentSpace (𝓡 d) : U → Type _) x),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := 𝓡 d) x]
      with y hyU hsymm
    have hsymm' (z : E[d]) : (trivializationAt E[d] (TangentSpace (𝓡 d) : U → Type _) x).symm y z =
        (tangentSpaceCastModel (𝓡 d) y).symm z := by
      have hz := hsymm z; rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
        TangentBundle.symmL_model_space, Trivialization.symmL_apply _ hyU] at hz; exact hz
    ext v w; simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ hyU hyU (mem_univ y)]
    simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization, hsymm',
      ContinuousLinearEquiv.arrowCongr_apply]

@[simp, grind =] theorem openDiagonalRiemannianMetric_inner (a : Fin d → U → ℝ)
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0)
    (x : U) (u w : TangentSpace (𝓡 d) x) :
    (openDiagonalRiemannianMetric U a ha ha_ne).inner x u w = ∑ i : Fin d, (a i x) ^ 2 *
      ((tangentSpaceCastModel (𝓡 d) x u) i * (tangentSpaceCastModel (𝓡 d) x w) i) :=
  pointDiagForm_apply (fun i ↦ a i x) _ _

/-- Canonical orthonormal frame $e_i(x) = a_i(x)^{-1} \partial_{x^i}$ on `U : Opens E[d]`. -/
def openDiagonalFrame (a : Fin d → U → ℝ) (i : Fin d) (x : U) : TangentSpace (𝓡 d) x :=
  (tangentSpaceCastModel (𝓡 d) x).symm ((a i x)⁻¹ • EuclideanSpace.single i 1)

theorem openDiagonalFrame_def (a : Fin d → U → ℝ) (i : Fin d) (x : U) : openDiagonalFrame U a i x =
    (tangentSpaceCastModel (𝓡 d) x).symm ((a i x)⁻¹ • EuclideanSpace.single i 1) := by rfl

/-- Smoothness of `openDiagonalFrame U a i` as a section of `TangentBundle (𝓡 d) U`. -/
theorem contMDiff_openDiagonalFrame {a : Fin d → U → ℝ}
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0) (i : Fin d) :
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞
      (fun x : U ↦ (⟨x, openDiagonalFrame U a i x⟩ : TangentBundle (𝓡 d) U)) := by
  have heq : openDiagonalFrame U a i =
      (fun x : U ↦ (a i x)⁻¹) • openConstField U (EuclideanSpace.single i 1) := by
    funext x; simp only [openDiagonalFrame_def, Pi.smul_apply', openConstField, map_smul]
  rw [heq]; exact ((ha i).inv₀ (ha_ne i)).smul_section (contMDiff_openConstField U _)

/-- Manifold differentiability of `openDiagonalFrame U a i` at `x : U`. -/
theorem mdifferentiableAt_openDiagonalFrame {a : Fin d → U → ℝ}
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0)
    (i : Fin d) (x : U) : MDiffAt (T% (openDiagonalFrame U a i)) x :=
  ((contMDiff_openDiagonalFrame U ha ha_ne i) x).mdifferentiableAt (by simp)

@[simp high, grind =] theorem openDiagonalRiemannianMetric_inner_openDiagonalFrame
    (a : Fin d → U → ℝ) (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0)
    (x : U) (i j : Fin d) : (openDiagonalRiemannianMetric U a ha ha_ne).inner x
      (openDiagonalFrame U a i x) (openDiagonalFrame U a j x) = if i = j then 1 else 0 := by
  rw [openDiagonalRiemannianMetric_inner, openDiagonalFrame_def, openDiagonalFrame_def,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact pointDiagForm_scaledSingle (fun k ↦ ha_ne k x) i j

/-- Orthonormal expansion of any tangent vector on `U` in `openDiagonalFrame`. -/
theorem eq_sum_openDiagonalFrame (a : Fin d → U → ℝ)
    (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0)
    (x : U) (v : TangentSpace (𝓡 d) x) : v = ∑ k : Fin d,
      (openDiagonalRiemannianMetric U a ha ha_ne).inner x v (openDiagonalFrame U a k x) •
        openDiagonalFrame U a k x := by
  apply (tangentSpaceCastModel (𝓡 d) x).injective
  simp only [map_sum, map_smul, openDiagonalRiemannianMetric_inner, openDiagonalFrame_def,
    ContinuousLinearEquiv.apply_symm_apply]
  exact eq_sum_scaledSingle (fun k ↦ ha_ne k x) (tangentSpaceCastModel (𝓡 d) x v)

/-- Continuous linear map extensionality along `openDiagonalFrame`. -/
theorem clm_ext_openDiagonalFrame {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
    {a : Fin d → U → ℝ} (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0)
    {x : U} {L₁ L₂ : TangentSpace (𝓡 d) x →L[ℝ] F}
    (h : ∀ i : Fin d, L₁ (openDiagonalFrame U a i x) = L₂ (openDiagonalFrame U a i x)) :
    L₁ = L₂ := by
  ext v; rw [eq_sum_openDiagonalFrame U a ha ha_ne x v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, h i]

/-- The $i$-th coordinate partial derivative $\partial \varphi / \partial x^i$ on `U`. -/
def openCoordPartial (i : Fin d) (φ : U → ℝ) (x : U) : ℝ :=
  mvfderiv (𝓡 d) φ x ((tangentSpaceCastModel (𝓡 d) x).symm (EuclideanSpace.single i 1))

theorem openCoordPartial_def (i : Fin d) (φ : U → ℝ) (x : U) : openCoordPartial U i φ x =
    mvfderiv (𝓡 d) φ x ((tangentSpaceCastModel (𝓡 d) x).symm (EuclideanSpace.single i 1)) := by rfl

/-- Directional derivative of `φ : U → ℝ` along `openDiagonalFrame U a i x`. -/
theorem mvfderiv_openDiagonalFrame (a : Fin d → U → ℝ) (i : Fin d) (φ : U → ℝ) (x : U) :
    mvfderiv (𝓡 d) φ x (openDiagonalFrame U a i x) = (a i x)⁻¹ * openCoordPartial U i φ x := by
  rw [openDiagonalFrame_def, map_smul, map_smul, smul_eq_mul, openCoordPartial_def]

@[simp] theorem openCoordPartial_comp_subtypeVal (i : Fin d) (Φ : E[d] → ℝ) (x : U) :
    openCoordPartial U i (fun y : U ↦ Φ y.val) x = coordPartial i Φ x.val := by
  by_cases hΦ : DifferentiableAt ℝ Φ x.val
  · rw [openCoordPartial_def, show (fun y : U ↦ Φ y.val) = Φ ∘ Subtype.val from rfl,
      mvfderiv_comp_apply x hΦ.mdifferentiableAt
        (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
      TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]; rfl
  · have hnot : ¬MDifferentiableAt (𝓡 d) 𝓘(ℝ) (Φ ∘ (Subtype.val : U → E[d])) x := fun hm ↦
      hΦ <| mdifferentiableAt_iff_differentiableAt.mp <|
        ((differentiableWithinAt_localInvariantProp (I := 𝓡 d) (I' := 𝓘(ℝ)))
          |>.liftPropAt_iff_comp_subtypeVal (U := U) Φ x).mpr hm
    rw [openCoordPartial_def, show (fun y : U ↦ Φ y.val) = Φ ∘ Subtype.val from rfl,
      mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnot, ContinuousLinearMap.comp_zero,
      zero_apply, coordPartial_def, fderiv_zero_of_not_differentiableAt hΦ, zero_apply]

@[simp] theorem openCoordPartial_const (i : Fin d) (c : ℝ) (x : U) :
    openCoordPartial U i (fun _ ↦ c) x = 0 := by
  rw [openCoordPartial_def, mvfderiv_const, zero_apply]

@[simp] theorem openCoordPartial_coord (i j : Fin d) (x : U) :
    openCoordPartial U i (fun y : U ↦ y.val j) x = if i = j then 1 else 0 := by
  rw [openCoordPartial_comp_subtypeVal U i (fun z ↦ z j) x, coordPartial_coord]

section OpenCoordCalculus
variable {i j : Fin d} {ψ : ℝ → ℝ} {φ θ : U → ℝ} {x : U}
/-- Chain rule for `openCoordPartial` of `fun y ↦ ψ (y.1 j)`. -/
theorem openCoordPartial_comp_coord_eq (hψ : DifferentiableAt ℝ ψ (x.val j)) :
    openCoordPartial U i (fun y : U ↦ ψ (y.val j)) x = if i = j then deriv ψ (x.val j) else 0 := by
  rw [openCoordPartial_comp_subtypeVal U i (fun z ↦ ψ (z j)) x, coordPartial_comp_coord_eq hψ]

/-- Chain rule for `openCoordPartial` of `ψ ∘ φ` on `U`. -/
theorem openCoordPartial_comp (hψ : DifferentiableAt ℝ ψ (φ x)) (hφ : MDiffAt φ x) :
    openCoordPartial U i (fun y ↦ ψ (φ y)) x = deriv ψ (φ x) * openCoordPartial U i φ x := by
  rw [openCoordPartial_def, show (fun y ↦ ψ (φ y)) = ψ ∘ φ from rfl,
    TauCeti.mvfderiv_scalar_comp hφ hψ, smul_apply, smul_eq_mul, openCoordPartial_def]

@[simp] theorem openCoordPartial_const_mul (i : Fin d) (c : ℝ) (φ : U → ℝ) (x : U) :
    openCoordPartial U i (fun y ↦ c * φ y) x = c * openCoordPartial U i φ x := by
  rw [openCoordPartial_def, show (fun y ↦ c * φ y) = c • φ from rfl,
    TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul, openCoordPartial_def]

/-- Product rule for `openCoordPartial`. -/
theorem openCoordPartial_mul (hφ : MDiffAt φ x) (hθ : MDiffAt θ x) :
    openCoordPartial U i (fun y ↦ φ y * θ y) x =
      openCoordPartial U i φ x * θ x + φ x * openCoordPartial U i θ x := by
  rw [openCoordPartial_def, mvfderiv_fun_mul hφ hθ, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, openCoordPartial_def, openCoordPartial_def]; ring

/-- Reciprocal rule for `openCoordPartial`. -/
theorem openCoordPartial_inv (hφ : MDiffAt φ x) (hne : φ x ≠ 0) :
    openCoordPartial U i (fun y ↦ (φ y)⁻¹) x = -openCoordPartial U i φ x / (φ x) ^ 2 := by
  rw [openCoordPartial_comp U (differentiableAt_inv hne) hφ, deriv_inv]; ring

/-- Exponential rule for `openCoordPartial`. -/
theorem openCoordPartial_exp (hφ : MDiffAt φ x) :
    openCoordPartial U i (fun y ↦ Real.exp (φ y)) x =
      Real.exp (φ x) * openCoordPartial U i φ x := by
  rw [openCoordPartial_comp U Real.differentiableAt_exp hφ, Real.deriv_exp]
end OpenCoordCalculus

section OpenConnection
variable {a : Fin d → U → ℝ}
  (ha : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0)
include ha ha_ne

/-- Manifold Lie bracket of two canonical diagonal frame fields on `U : Opens E[d]`. -/
theorem mlieBracket_openDiagonalFrame (i j : Fin d) (x : U) :
    mlieBracket (𝓡 d) (openDiagonalFrame U a i) (openDiagonalFrame U a j) x =
      (openCoordPartial U j (a i) x / (a i x * a j x)) • openDiagonalFrame U a i x -
        (openCoordPartial U i (a j) x / (a i x * a j x)) • openDiagonalFrame U a j x :=
  mlieBracket_inv_smul_commuting ha ha_ne (fun r ↦ openConstField U (EuclideanSpace.single r 1))
    (fun r y ↦ ((contMDiff_openConstField U (EuclideanSpace.single r 1)) y).mdifferentiableAt
      (by simp))
    (fun r s y ↦ mlieBracket_openConstField U (EuclideanSpace.single r 1)
      (EuclideanSpace.single s 1) y) (openDiagonalFrame U a)
    (fun r ↦ funext fun y ↦ by
      simp only [openDiagonalFrame_def, Pi.smul_apply', openConstField, map_smul])
    (openCoordPartial U)
    (fun r s y ↦ openCoordPartial_inv U (((ha r) y).mdifferentiableAt (by simp)) (ha_ne r y)) i j x

/-- Closed-form `leviCivitaConnection` derivative $\nabla_{e_i} e_j$ (`hij : i ≠ j`) on `U`. -/
theorem leviCivitaConnection_openDiagonalFrame_of_ne {i j : Fin d} (hij : i ≠ j) (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) U (openDiagonalFrame U a j) x (openDiagonalFrame U a i x)) =
      (openCoordPartial U j (a i) x / (a i x * a j x)) • openDiagonalFrame U a i x :=
  koszul_orthonormalFrame_of_ne (openDiagonalRiemannianMetric U a ha ha_ne) (openDiagonalFrame U a)
    (mdifferentiableAt_openDiagonalFrame U ha ha_ne)
    (openDiagonalRiemannianMetric_inner_openDiagonalFrame U a ha ha_ne)
    (fun r s y ↦ openCoordPartial U r (a s) y / (a s y * a r y))
    (fun r s y ↦ by rw [mlieBracket_openDiagonalFrame U ha ha_ne r s y, mul_comm (a s y) (a r y)])
    (eq_sum_openDiagonalFrame U a ha ha_ne) hij x

/-- Closed-form `leviCivitaConnection` derivative $\nabla_{e_i} e_i$ on `U`. -/
theorem leviCivitaConnection_openDiagonalFrame_self (i : Fin d) (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) U (openDiagonalFrame U a i) x (openDiagonalFrame U a i x)) =
      -∑ k ∈ Finset.univ.erase i,
        (openCoordPartial U k (a i) x / (a i x * a k x)) • openDiagonalFrame U a k x :=
  koszul_orthonormalFrame_self (openDiagonalRiemannianMetric U a ha ha_ne) (openDiagonalFrame U a)
    (mdifferentiableAt_openDiagonalFrame U ha ha_ne)
    (openDiagonalRiemannianMetric_inner_openDiagonalFrame U a ha ha_ne)
    (fun r s y ↦ openCoordPartial U r (a s) y / (a s y * a r y))
    (fun r s y ↦ by rw [mlieBracket_openDiagonalFrame U ha ha_ne r s y, mul_comm (a s y) (a r y)])
    (eq_sum_openDiagonalFrame U a ha ha_ne) i x

/-- Expansion of the Riemannian gradient of `φ : U → ℝ` in `openDiagonalFrame`. -/
theorem mgradient_openDiagonalRiemannianMetric (φ : U → ℝ) (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      TauCeti.Manifold.mgradient (𝓡 d) φ x) =
      ∑ i : Fin d, (openCoordPartial U i φ x / a i x) • openDiagonalFrame U a i x :=
  mgradient_orthonormalFrame (openDiagonalRiemannianMetric U a ha ha_ne) (openDiagonalFrame U a)
    (eq_sum_openDiagonalFrame U a ha ha_ne) (openCoordPartial U) (mvfderiv_openDiagonalFrame U a)
    φ x

/-- Covariant derivative $\nabla_{e_i} (c \cdot e_m)$ along `openDiagonalFrame U a i x`
(`i ≠ m`). -/
theorem leviCivitaConnection_smul_openDiagonalFrame_of_ne {c : U → ℝ} {x : U} (hc : MDiffAt c x)
    {i m : Fin d} (him : i ≠ m) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) U
        (fun y ↦ c y • openDiagonalFrame U a m y) x (openDiagonalFrame U a i x)) =
      (openCoordPartial U i c x / a i x) • openDiagonalFrame U a m x +
        (c x * openCoordPartial U m (a i) x / (a i x * a m x)) • openDiagonalFrame U a i x :=
  leibniz_smul_frame_of_ne (mdifferentiableAt_openDiagonalFrame U ha ha_ne) (openCoordPartial U)
    (mvfderiv_openDiagonalFrame U a)
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) U)
    hc (leviCivitaConnection_openDiagonalFrame_of_ne U ha ha_ne him x)

/-- Covariant derivative $\nabla_{e_m} (c \cdot e_m)$ along `openDiagonalFrame U a m x`. -/
theorem leviCivitaConnection_smul_openDiagonalFrame_self {c : U → ℝ} {x : U} (hc : MDiffAt c x)
    (m : Fin d) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) U
        (fun y ↦ c y • openDiagonalFrame U a m y) x (openDiagonalFrame U a m x)) =
      (openCoordPartial U m c x / a m x) • openDiagonalFrame U a m x -
        c x • ∑ k ∈ Finset.univ.erase m,
          (openCoordPartial U k (a m) x / (a m x * a k x)) • openDiagonalFrame U a k x :=
  leibniz_smul_frame_self (mdifferentiableAt_openDiagonalFrame U ha ha_ne) (openCoordPartial U)
    (mvfderiv_openDiagonalFrame U a)
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 d) U)
    hc m (leviCivitaConnection_openDiagonalFrame_self U ha ha_ne m x)
end OpenConnection
end OpenSubmanifold

/-! ### 6. Three-Dimensional Specializations on Open Submanifolds of `EuclideanSpace ℝ (Fin 3)` -/

section OpenSubmanifoldFin3
variable (U : Opens E[3]) {a : Fin 3 → U → ℝ}
  (ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a i)) (ha_ne : ∀ i (x : U), a i x ≠ 0)
include ha ha_ne
local notation "odf" => openDiagonalFrame U a
local notation "ocp" => openCoordPartial U

/-- $\nabla_{e_0} e_0$ on `U : Opens E[3]`. -/
theorem leviCivitaConnection_openDiagonalFrame_zero_zero (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (openDiagonalFrame U a 0) x (odf 0 x)) =
      -((ocp 1 (a 0) x / (a 0 x * a 1 x)) • odf 1 x) -
        (ocp 2 (a 0) x / (a 0 x * a 2 x)) • odf 2 x := by
  rw [leviCivitaConnection_openDiagonalFrame_self U ha ha_ne 0 x, fin3_sum_erase_zero]

/-- $\nabla_{e_1} e_0$ (`cov (openDiagonalFrame U a 0) x (openDiagonalFrame U a 1 x)`) on `U`. -/
theorem leviCivitaConnection_openDiagonalFrame_zero_one (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (odf 0) x (odf 1 x)) =
      (ocp 0 (a 1) x / (a 1 x * a 0 x)) • odf 1 x :=
  leviCivitaConnection_openDiagonalFrame_of_ne U ha ha_ne (by decide) x

/-- $\nabla_{e_2} e_0$ (`cov (openDiagonalFrame U a 0) x (openDiagonalFrame U a 2 x)`) on `U`. -/
theorem leviCivitaConnection_openDiagonalFrame_zero_two (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (odf 0) x (odf 2 x)) =
      (ocp 0 (a 2) x / (a 2 x * a 0 x)) • odf 2 x :=
  leviCivitaConnection_openDiagonalFrame_of_ne U ha ha_ne (by decide) x

/-- $\nabla_{e_0} e_1$ (`cov (openDiagonalFrame U a 1) x (openDiagonalFrame U a 0 x)`) on `U`. -/
theorem leviCivitaConnection_openDiagonalFrame_one_zero (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (odf 1) x (odf 0 x)) =
      (ocp 1 (a 0) x / (a 0 x * a 1 x)) • odf 0 x :=
  leviCivitaConnection_openDiagonalFrame_of_ne U ha ha_ne (by decide) x

/-- $\nabla_{e_1} e_1$ on `U : Opens E[3]`. -/
theorem leviCivitaConnection_openDiagonalFrame_one_one (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (openDiagonalFrame U a 1) x (odf 1 x)) =
      -((ocp 0 (a 1) x / (a 1 x * a 0 x)) • odf 0 x) -
        (ocp 2 (a 1) x / (a 1 x * a 2 x)) • odf 2 x := by
  rw [leviCivitaConnection_openDiagonalFrame_self U ha ha_ne 1 x, fin3_sum_erase_one]

/-- $\nabla_{e_2} e_1$ (`cov (openDiagonalFrame U a 1) x (openDiagonalFrame U a 2 x)`) on `U`. -/
theorem leviCivitaConnection_openDiagonalFrame_one_two (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (odf 1) x (odf 2 x)) =
      (ocp 1 (a 2) x / (a 2 x * a 1 x)) • odf 2 x :=
  leviCivitaConnection_openDiagonalFrame_of_ne U ha ha_ne (by decide) x

/-- $\nabla_{e_0} e_2$ (`cov (openDiagonalFrame U a 2) x (openDiagonalFrame U a 0 x)`) on `U`. -/
theorem leviCivitaConnection_openDiagonalFrame_two_zero (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (odf 2) x (odf 0 x)) =
      (ocp 2 (a 0) x / (a 0 x * a 2 x)) • odf 0 x :=
  leviCivitaConnection_openDiagonalFrame_of_ne U ha ha_ne (by decide) x

/-- $\nabla_{e_1} e_2$ (`cov (openDiagonalFrame U a 2) x (openDiagonalFrame U a 1 x)`) on `U`. -/
theorem leviCivitaConnection_openDiagonalFrame_two_one (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (odf 2) x (odf 1 x)) =
      (ocp 2 (a 1) x / (a 1 x * a 2 x)) • odf 1 x :=
  leviCivitaConnection_openDiagonalFrame_of_ne U ha ha_ne (by decide) x

/-- $\nabla_{e_2} e_2$ on `U : Opens E[3]`. -/
theorem leviCivitaConnection_openDiagonalFrame_two_two (x : U) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (openDiagonalFrame U a 2) x (odf 2 x)) =
      -((ocp 0 (a 2) x / (a 2 x * a 0 x)) • odf 0 x) -
        (ocp 1 (a 2) x / (a 2 x * a 1 x)) • odf 1 x := by
  rw [leviCivitaConnection_openDiagonalFrame_self U ha ha_ne 2 x, fin3_sum_erase_two]

/-- Covariant derivative $\nabla_{e_i} (c \cdot e_0)$ along `openDiagonalFrame U a i x` on `U`. -/
theorem leviCivitaConnection_smul_openDiagonalFrame_zero
    {c : U → ℝ} {x : U} (hc : MDiffAt c x) (i : Fin 3) :
    (let _ : RiemannianBundle _ := ⟨(openDiagonalRiemannianMetric U a ha ha_ne).toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) U (fun y ↦ c y • odf 0 y) x (odf i x)) =
      if i = 0 then (ocp 0 c x / a 0 x) • odf 0 x -
        (c x * ocp 1 (a 0) x / (a 0 x * a 1 x)) • odf 1 x -
        (c x * ocp 2 (a 0) x / (a 0 x * a 2 x)) • odf 2 x
      else (ocp i c x / a i x) • odf 0 x + (c x * ocp 0 (a i) x / (a i x * a 0 x)) • odf i x := by
  by_cases hi : i = 0
  · subst hi; simp only [↓reduceIte]
    rw [leviCivitaConnection_smul_openDiagonalFrame_self U ha ha_ne hc 0,
      show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide, Finset.sum_pair (by decide),
      smul_add, sub_sub]; simp only [smul_smul, mul_div_assoc]
  · simp only [hi, ↓reduceIte]
    exact leviCivitaConnection_smul_openDiagonalFrame_of_ne U ha ha_ne hc hi
end OpenSubmanifoldFin3

/-! ### 7. Concrete Geometric Benchmarks -/

section Benchmarks
/-- The open right half-plane $\{x \in \mathbb{R}^2 \mid 0 < x_0\}$, domain of polar coordinates. -/
def polarHalfPlaneOpens : Opens E[2] :=
  ⟨{x | 0 < x 0},
    isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 2) : E[2] →L[ℝ] ℝ).continuous)⟩

/-- `polarHalfPlaneOpens` is nonempty (inhabited by $(1, 0)$). -/
theorem nonempty_polarHalfPlaneOpens : (polarHalfPlaneOpens : Set E[2]).Nonempty :=
  ⟨EuclideanSpace.single 0 1, by simp [polarHalfPlaneOpens]⟩

/-- Scale functions $(1, x_0)$ of the polar metric $dr^2 + r^2 d\theta^2$. -/
def polarScale (i : Fin 2) (x : polarHalfPlaneOpens) : ℝ := if i = 0 then 1 else x.val 0

private lemma contMDiff_polarScale (i : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (polarScale i) := by
  fin_cases i
  · exact contMDiff_const
  · exact (EuclideanSpace.proj (0 : Fin 2) : E[2] →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_subtypeVal

private lemma polarScale_ne_zero (i : Fin 2) (x : polarHalfPlaneOpens) : polarScale i x ≠ 0 := by
  fin_cases i
  · simp [polarScale]
  · exact (show 0 < x.val 0 from x.property).ne'

/-- Smooth polar Riemannian metric $dr^2 + r^2 d\theta^2$ on `polarHalfPlaneOpens`. -/
def polarHalfPlaneMetric :
    ContMDiffRiemannianMetric (𝓡 2) ∞ E[2]
      (fun x : polarHalfPlaneOpens ↦ TangentSpace (𝓡 2) x) :=
  openDiagonalRiemannianMetric polarHalfPlaneOpens polarScale
    contMDiff_polarScale polarScale_ne_zero

/-- The radial vector field $V(r, \theta) = r \, e_0 = r \partial_r$ on the polar half-plane is
concurrent ($\nabla_u V = u$ for every tangent vector $u$). -/
theorem leviCivitaConnection_polarRadialField (x : polarHalfPlaneOpens)
    (u : TangentSpace (𝓡 2) x) :
    (let _ : RiemannianBundle _ := ⟨polarHalfPlaneMetric.toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 2) polarHalfPlaneOpens
        (fun y ↦ y.val 0 • openDiagonalFrame polarHalfPlaneOpens polarScale 0 y) x u) = u := by
  unfold polarHalfPlaneMetric
  let gP := openDiagonalRiemannianMetric polarHalfPlaneOpens polarScale
    contMDiff_polarScale polarScale_ne_zero
  refine DFunLike.congr_fun
    (clm_ext_openDiagonalFrame polarHalfPlaneOpens contMDiff_polarScale polarScale_ne_zero
      (L₁ := (let _ : RiemannianBundle _ := ⟨gP.toRiemannianMetric⟩;
        leviCivitaConnection (𝓡 2) polarHalfPlaneOpens
          (fun y ↦ y.val 0 • openDiagonalFrame polarHalfPlaneOpens polarScale 0 y) x))
      (L₂ := ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x)) fun i ↦ ?_) u
  have hc : MDiffAt (fun y : polarHalfPlaneOpens ↦ y.val 0) x :=
    (((EuclideanSpace.proj (0 : Fin 2) : E[2] →L[ℝ] ℝ).contDiff.contMDiff.comp
      (contMDiff_subtypeVal (n := ∞))) x).mdifferentiableAt (by simp)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, ContinuousLinearMap.id_apply]
  · rw [leviCivitaConnection_smul_openDiagonalFrame_self polarHalfPlaneOpens
      contMDiff_polarScale polarScale_ne_zero hc 0,
      show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.sum_singleton]
    have hp0 : polarScale 0 = fun _ ↦ 1 := rfl; simp [hp0, polarScale]
  · rw [leviCivitaConnection_smul_openDiagonalFrame_of_ne polarHalfPlaneOpens
      contMDiff_polarScale polarScale_ne_zero hc (by decide : (1 : Fin 2) ≠ 0)]
    have hp1 : polarScale 1 = fun y : polarHalfPlaneOpens ↦ y.val 0 := rfl
    have hx0 : x.val 0 ≠ 0 := (show 0 < x.val 0 from x.property).ne'
    rw [hp1, openCoordPartial_coord, openCoordPartial_coord]; simp [polarScale, hx0]

/-- Scale functions $(1, e^{x_0}, e^{x_0})$ of hyperbolic 3-space in horospherical coordinates. -/
def hyperbolicHorosphericalScale (i : Fin 3) (x : E[3]) : ℝ :=
  if i = 0 then 1 else Real.exp (x 0)

private lemma contMDiff_hyperbolicHorosphericalScale (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (hyperbolicHorosphericalScale i) := by
  have hp : ContDiff ℝ ∞ (fun x : E[3] ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : E[3] →L[ℝ] ℝ).contDiff
  fin_cases i <;> first | exact contMDiff_const | exact hp.exp.contMDiff

private lemma hyperbolicHorosphericalScale_ne_zero (i : Fin 3) (x : E[3]) :
    hyperbolicHorosphericalScale i x ≠ 0 := by
  fin_cases i <;> simp [hyperbolicHorosphericalScale, Real.exp_ne_zero]

/-- Smooth hyperbolic horospherical metric $dx_0^2 + e^{2 x_0}(dx_1^2 + dx_2^2)$ on `E[3]`. -/
def hyperbolicHorosphericalMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ E[3] (fun x : E[3] ↦ TangentSpace (𝓡 3) x) :=
  diagonalRiemannianMetric hyperbolicHorosphericalScale
    contMDiff_hyperbolicHorosphericalScale hyperbolicHorosphericalScale_ne_zero

/-- On $(\mathbb{R}^3, dx_0^2 + e^{2 x_0}(dx_1^2 + dx_2^2))$, the globally non-vanishing field
$V(x) = e^{x_0} e_0(x)$ is concircular with factor $e^{x_0}$:
$\nabla_u V(x) = e^{x_0} \cdot u$ for every tangent vector $u$. -/
theorem leviCivitaConnection_hyperbolicConcircularField (x : E[3]) (u : TangentSpace (𝓡 3) x) :
    (let _ : RiemannianBundle _ := ⟨hyperbolicHorosphericalMetric.toRiemannianMetric⟩;
      leviCivitaConnection (𝓡 3) E[3]
        (fun y ↦ Real.exp (y 0) • diagonalFrame hyperbolicHorosphericalScale 0 y) x u) =
      Real.exp (x 0) • u := by
  unfold hyperbolicHorosphericalMetric
  let gH := diagonalRiemannianMetric hyperbolicHorosphericalScale
    contMDiff_hyperbolicHorosphericalScale hyperbolicHorosphericalScale_ne_zero
  refine DFunLike.congr_fun
    (clm_ext_diagonalFrame contMDiff_hyperbolicHorosphericalScale
      hyperbolicHorosphericalScale_ne_zero
      (L₁ := (let _ : RiemannianBundle _ := ⟨gH.toRiemannianMetric⟩;
        leviCivitaConnection (𝓡 3) E[3]
          (fun y ↦ Real.exp (y 0) • diagonalFrame hyperbolicHorosphericalScale 0 y) x))
      (L₂ := Real.exp (x 0) • ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x)) fun i ↦ ?_) u
  have hc : DifferentiableAt ℝ (fun y : E[3] ↦ Real.exp (y 0)) x :=
    ((EuclideanSpace.proj (0 : Fin 3) : E[3] →L[ℝ] ℝ).differentiableAt).exp
  rw [leviCivitaConnection_smul_diagonalFrame_zero contMDiff_hyperbolicHorosphericalScale
    hyperbolicHorosphericalScale_ne_zero hc i]
  have hexp (j : Fin 3) :
      coordPartial j (fun y : E[3] ↦ Real.exp (y 0)) x = if j = 0 then Real.exp (x 0) else 0 := by
    rw [coordPartial_comp_coord_eq Real.differentiableAt_exp, Real.deriv_exp]
  have hs0 : hyperbolicHorosphericalScale 0 = fun _ ↦ 1 := rfl
  have hs1 : hyperbolicHorosphericalScale 1 = fun y ↦ Real.exp (y 0) := rfl
  have hs2 : hyperbolicHorosphericalScale 2 = fun y ↦ Real.exp (y 0) := rfl
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · simp [hs0, hexp 0]
  · simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, hs0, hs1, hexp 1, hexp 0]
    simp [Real.exp_ne_zero]
  · simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, hs0, hs2, hexp 2, hexp 0]
    simp [Real.exp_ne_zero]
end Benchmarks

end Bundle.ContMDiffRiemannianMetric

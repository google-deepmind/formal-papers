module

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import PaperLib.NumberTheory.Padics.PadicCircle.Orbit

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Orbit Difference Energy and Discrete $L^2$--$L^4$ Circle Extension Estimates

This module develops the additive difference energy $E_r(\mathbf{m}, \mathbf{z})$ of
$\mathrm{SO}_2(\mathbb{Z}/p^r\mathbb{Z})$-orbits in $(\mathbb{Z}/p^r\mathbb{Z})^2$, the surface
extension operator $(f\,d\sigma_{V_{\mathbf{m}}})^\vee$ on the discrete torus, normalized $L^2$
norms on orbits, pointwise energy bounds in both the non-isotropic and isotropic regimes, exact
fourth-moment energy identities, and discrete $L^2$--$L^4$ extension estimates.

## Main declarations

- `PaperLib.ZMod.orbitDiffCount`, `PaperLib.ZMod.orbitDiffCount_def`,
  `PaperLib.ZMod.orbitDiffCount_eq`, `PaperLib.ZMod.orbitDiffCount_eq_card_filter`,
  `PaperLib.ZMod.orbitDiffCount_zero`, `PaperLib.ZMod.orbitDiffCount_le_card_so2Orbit`,
  `PaperLib.ZMod.orbitDiffCount_primePowScaleVec_eq`,
  `PaperLib.ZMod.orbitDiffCount_primePowScaleVec_eq_zero`:
  orbit difference multiplicity and scaling.
- `PaperLib.ZMod.orbitSurfaceExt`, `PaperLib.ZMod.orbitSurfaceExt_def`,
  `PaperLib.ZMod.orbitSurfaceExt_apply`, `PaperLib.ZMod.orbitSurfaceExt_congr`,
  `PaperLib.ZMod.orbitSurfaceExt_zero`, `PaperLib.ZMod.orbitSurfaceExt_add`,
  `PaperLib.ZMod.orbitSurfaceExt_smul`:
  normalized surface extension operator on `PaperLib.ZMod.so2Orbit`.
- `PaperLib.ZMod.orbitL2NormSq`, `PaperLib.ZMod.orbitL2NormSq_def`,
  `PaperLib.ZMod.orbitL2NormSq_nonneg`, `PaperLib.ZMod.orbitL2Norm`,
  `PaperLib.ZMod.orbitL2Norm_def`, `PaperLib.ZMod.orbitL2Norm_nonneg`,
  `PaperLib.ZMod.orbitL2Norm_sq`, `PaperLib.ZMod.orbitL2Norm_pow_four`:
  normalized orbit $L^2$ norm and squared norm.
- `PaperLib.ZMod.orbitDiffCount_le_two_mul_of_isUnit_sqNorm`,
  `PaperLib.ZMod.orbitDiffCount_le_two_mul_of_mod_four_eq_three`, `PaperLib.ZMod.orbitDiffCount_le`,
  `PaperLib.ZMod.orbitDiffCount_zero_of_mod_four_eq_three`,
  `PaperLib.ZMod.orbitDiffCount_zero_of_mod_four_eq_one`:
  pointwise energy bounds and diagonal counts.
- `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_eq`,
  `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_le_of_forall_orbitDiffCount_le`,
  `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_le_sum_of_forall_orbitDiffCount_le`,
  `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm`,
  `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_three`,
  `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_three_sum`,
  `PaperLib.ZMod.sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_three`,
  `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_one`,
  `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_one_sum`,
  `PaperLib.ZMod.sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_one`,
  `PaperLib.ZMod.sqrt_sum_norm_orbitSurfaceExt_pow_four_le_three_of_mod_four_eq_one`,
  `PaperLib.ZMod.sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm_of_mod_four_eq_one`,
  `PaperLib.ZMod.sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm_of_mod_four_eq_one`,
  `PaperLib.ZMod.sqrt_sum_norm_orbitSurfaceExt_pow_four_le_three_of_isUnit_sqNorm`:
  fourth-moment energy identity and discrete $L^2$--$L^4$ extension inequalities.

## References

- A. Iosevich and D. Koh, *Extension theorems for the Fourier transform associated with
  nondegenerate quadratic surfaces in vector spaces over finite fields*, Illinois J. Math. **52**
  (2008), no. 2, 611–628, `doi:10.1215/ijm/1248355353`.
- V. S. Vladimirov, I. V. Volovich, and E. I. Zelenov, *$p$-Adic Analysis and Mathematical Physics*,
  World Scientific, 1994, `doi:10.1142/1581`.
- A. M. Robert, *A Course in $p$-adic Analysis*, Springer, New York, 2000,
  `doi:10.1007/978-1-4757-3254-2`.
- N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Springer, New York, 1984,
  `doi:10.1007/978-1-4612-1112-9`.
* Boqing Xue, Thang Pham, Le Q. Hung, Le Q. Ham, Nguyen D. Phuong, *On a theorem of Mattila in
  the p-adic setting*, arXiv:2502.05818 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset Matrix

namespace PaperLib.ZMod

open _root_.ZMod

section Definitions

/-- The orbit difference count $E_r(\mathbf{m}, \mathbf{z}) =
\#\{(\mathbf{x}, \mathbf{y}) \in \mathrm{orb}_r(\mathbf{m})^2 : \mathbf{x} - \mathbf{y} =
\mathbf{z}\}$ on $(\mathbb{Z}/p^r\mathbb{Z})^2$. -/
@[expose] def orbitDiffCount (p r : ℕ) [NeZero p] (m z : Fin 2 → ZMod (p ^ r)) : ℕ :=
  ((so2Orbit p r m ×ˢ so2Orbit p r m).filter fun xy ↦ xy.1 - xy.2 = z).card

/-- Definitional expansion of `PaperLib.ZMod.orbitDiffCount`. -/
lemma orbitDiffCount_def (p r : ℕ) [NeZero p] (m z : Fin 2 → ZMod (p ^ r)) :
    orbitDiffCount p r m z =
      ((so2Orbit p r m ×ˢ so2Orbit p r m).filter fun xy ↦ xy.1 - xy.2 = z).card := rfl

/-- Evaluation formula for `PaperLib.ZMod.orbitDiffCount`. -/
@[grind =]
theorem orbitDiffCount_eq (p r : ℕ) [NeZero p] (m z : Fin 2 → ZMod (p ^ r)) :
    orbitDiffCount p r m z =
      ((so2Orbit p r m ×ˢ so2Orbit p r m).filter fun xy ↦ xy.1 - xy.2 = z).card := rfl

/-- Single-variable filter representation of `PaperLib.ZMod.orbitDiffCount`. -/
theorem orbitDiffCount_eq_card_filter (p r : ℕ) [NeZero p] (m z : Fin 2 → ZMod (p ^ r)) :
    orbitDiffCount p r m z =
      ((so2Orbit p r m).filter fun x ↦ x - z ∈ so2Orbit p r m).card := by
  rw [orbitDiffCount_def]
  refine (Finset.card_bij (fun x _ ↦ (x, x - z))
    (fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1, hx.2⟩, sub_sub_cancel x z⟩)
    (fun _ _ _ _ heq ↦ congrArg Prod.fst heq)
    (fun xy hxy ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hxy
      exact ⟨xy.1, Finset.mem_filter.mpr ⟨hxy.1.1, by rw [← hxy.2, sub_sub_cancel]; exact hxy.1.2⟩,
        Prod.ext rfl (by rw [← hxy.2, sub_sub_cancel])⟩)).symm

/-- At zero shift, `PaperLib.ZMod.orbitDiffCount p r m 0 = #(PaperLib.ZMod.so2Orbit p r m)`. -/
@[simp]
theorem orbitDiffCount_zero (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r)) :
    orbitDiffCount p r m 0 = #(so2Orbit p r m) := by
  rw [orbitDiffCount_eq_card_filter]
  have hf : ((so2Orbit p r m).filter fun x ↦ x - 0 ∈ so2Orbit p r m) = so2Orbit p r m := by
    ext x; simp only [Finset.mem_filter, sub_zero, and_self_iff]
  rw [hf]

/-- Pointwise trivial bound:
`PaperLib.ZMod.orbitDiffCount p r m z ≤ #(PaperLib.ZMod.so2Orbit p r m)`. -/
theorem orbitDiffCount_le_card_so2Orbit (p r : ℕ) [NeZero p] (m z : Fin 2 → ZMod (p ^ r)) :
    orbitDiffCount p r m z ≤ #(so2Orbit p r m) := by
  rw [orbitDiffCount_eq_card_filter]; exact Finset.card_filter_le _ _

/-- Scaling equivariance for `PaperLib.ZMod.orbitDiffCount`:
$E_r(p^v u, p^v z) = E_{r - v}(u, z)$. -/
theorem orbitDiffCount_primePowScaleVec_eq {p r v : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hv : v < r) (u z : Fin 2 → ZMod (p ^ (r - v))) :
    orbitDiffCount p r (primePowScaleVec p r v u) (primePowScaleVec p r v z) =
      orbitDiffCount p (r - v) u z := by
  rw [orbitDiffCount_def, orbitDiffCount_def, so2Orbit_primePowScaleVec hp2 hv u]
  refine (Finset.card_bij (fun xy _ ↦ (primePowScaleVec p r v xy.1, primePowScaleVec p r v xy.2))
    (fun xy hxy ↦ by
      rw [Finset.mem_filter, Finset.mem_product] at hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ hxy.1.1, Finset.mem_image_of_mem _ hxy.1.2⟩,
        by rw [← primePowScaleVec_sub hv.le, hxy.2]⟩)
    (fun _ _ _ _ heq ↦ Prod.ext (primePowScaleVec_injective hv.le (congrArg Prod.fst heq))
      (primePowScaleVec_injective hv.le (congrArg Prod.snd heq)))
    (fun pq hpq ↦ by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_image] at hpq
      rcases hpq with ⟨⟨⟨x, hx, hx_eq⟩, ⟨y, hy, hy_eq⟩⟩, hsub⟩
      rw [← hx_eq, ← hy_eq, ← primePowScaleVec_sub hv.le] at hsub
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩,
        primePowScaleVec_injective hv.le hsub⟩, Prod.ext hx_eq hy_eq⟩)).symm

/-- Vanishing of `PaperLib.ZMod.orbitDiffCount` off the scaled sublattice
$\mathrm{range}(\mu_{p^v})$. -/
theorem orbitDiffCount_primePowScaleVec_eq_zero {p r v : ℕ} [NeZero p] (hv : v ≤ r)
    (u : Fin 2 → ZMod (p ^ (r - v))) {z : Fin 2 → ZMod (p ^ r)}
    (hz : z ∉ Set.range (primePowScaleVec p r v)) :
    orbitDiffCount p r (primePowScaleVec p r v u) z = 0 := by
  rw [orbitDiffCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro xy hxy
  rw [Finset.mem_filter, Finset.mem_product, mem_so2Orbit_iff, mem_so2Orbit_iff] at hxy
  rcases hxy with ⟨⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩, hsub⟩
  rw [← hg₁, ← hg₂, mulVec_primePowScaleVec_so2CastHom hv, mulVec_primePowScaleVec_so2CastHom hv,
    ← primePowScaleVec_sub hv] at hsub
  exact hz ⟨_, hsub⟩

/-- The normalized surface extension operator $(f\,d\sigma_{V_{\mathbf{m}}})^\vee$ on
$(\mathbb{Z}/p^r\mathbb{Z})^2$. -/
@[expose] noncomputable def orbitSurfaceExt (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) (y : Fin 2 → ZMod (p ^ r)) : ℂ :=
  (#(so2Orbit p r m) : ℂ)⁻¹ * ∑ x ∈ so2Orbit p r m, f x * piAddChar (p ^ r) y x

/-- Definitional expansion of `PaperLib.ZMod.orbitSurfaceExt`. -/
lemma orbitSurfaceExt_def (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    orbitSurfaceExt p r m f =
      fun y ↦ (#(so2Orbit p r m) : ℂ)⁻¹ * ∑ x ∈ so2Orbit p r m, f x * piAddChar (p ^ r) y x := rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.orbitSurfaceExt`. -/
@[grind =]
theorem orbitSurfaceExt_apply (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) (y : Fin 2 → ZMod (p ^ r)) :
    orbitSurfaceExt p r m f y =
      (#(so2Orbit p r m) : ℂ)⁻¹ * ∑ x ∈ so2Orbit p r m, f x * piAddChar (p ^ r) y x := rfl

/-- Congruence on `so2Orbit p r m` for `PaperLib.ZMod.orbitSurfaceExt`. -/
theorem orbitSurfaceExt_congr {p r : ℕ} [NeZero p] {m : Fin 2 → ZMod (p ^ r)}
    {f g : (Fin 2 → ZMod (p ^ r)) → ℂ} (h : ∀ x ∈ so2Orbit p r m, f x = g x) :
    orbitSurfaceExt p r m f = orbitSurfaceExt p r m g := by
  ext y; simp only [orbitSurfaceExt_apply]; congr 1
  exact Finset.sum_congr rfl fun x hx ↦ by rw [h x hx]

/-- The surface extension of the zero function vanishes. -/
@[simp]
theorem orbitSurfaceExt_zero (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r)) :
    orbitSurfaceExt p r m 0 = 0 := by ext y; simp [orbitSurfaceExt_apply]

/-- Additivity of `PaperLib.ZMod.orbitSurfaceExt` in the signal function. -/
theorem orbitSurfaceExt_add (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f g : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    orbitSurfaceExt p r m (f + g) = orbitSurfaceExt p r m f + orbitSurfaceExt p r m g := by
  ext y; simp only [orbitSurfaceExt_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

/-- Complex scalar homogeneity of `PaperLib.ZMod.orbitSurfaceExt`. -/
theorem orbitSurfaceExt_smul (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r)) (c : ℂ)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    orbitSurfaceExt p r m (c • f) = c • orbitSurfaceExt p r m f := by
  ext y; simp only [orbitSurfaceExt_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- The normalized squared $L^2$ norm $\|f\|_{L^2(d\sigma_{V_{\mathbf{m}}})}^2$. -/
@[expose] noncomputable def orbitL2NormSq (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) : ℝ :=
  (#(so2Orbit p r m) : ℝ)⁻¹ * ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2

/-- Definitional expansion of `PaperLib.ZMod.orbitL2NormSq`. -/
lemma orbitL2NormSq_def (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    orbitL2NormSq p r m f = (#(so2Orbit p r m) : ℝ)⁻¹ * ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 := rfl

/-- Nonnegativity of `PaperLib.ZMod.orbitL2NormSq`. -/
theorem orbitL2NormSq_nonneg (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) : 0 ≤ orbitL2NormSq p r m f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The normalized $L^2$ norm $\|f\|_{L^2(d\sigma_{V_{\mathbf{m}}})}$. -/
@[expose] noncomputable def orbitL2Norm (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) : ℝ :=
  Real.sqrt (orbitL2NormSq p r m f)

/-- Definitional expansion of `PaperLib.ZMod.orbitL2Norm`. -/
lemma orbitL2Norm_def (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    orbitL2Norm p r m f = Real.sqrt (orbitL2NormSq p r m f) := rfl

/-- Nonnegativity of `PaperLib.ZMod.orbitL2Norm`. -/
theorem orbitL2Norm_nonneg (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) : 0 ≤ orbitL2Norm p r m f := Real.sqrt_nonneg _

/-- Squaring `PaperLib.ZMod.orbitL2Norm` recovers `PaperLib.ZMod.orbitL2NormSq`. -/
theorem orbitL2Norm_sq (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    orbitL2Norm p r m f ^ 2 = orbitL2NormSq p r m f := Real.sq_sqrt (orbitL2NormSq_nonneg p r m f)

/-- Fourth power of `PaperLib.ZMod.orbitL2Norm` equals the square of
`PaperLib.ZMod.orbitL2NormSq`. -/
theorem orbitL2Norm_pow_four (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    orbitL2Norm p r m f ^ 4 = orbitL2NormSq p r m f ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, orbitL2Norm_sq]

end Definitions

section EnergyBounds

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  fun h0 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp h0))

private lemma castHom_prime_pow_ne_zero_of_not_dvd {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {z : ZMod (p ^ s)} (hz : ¬ p ∣ z.val) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z ≠ 0 := fun h0 ↦ by
  have h1 : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z = (z.val : ZMod p) := by
    conv_lhs => rw [← z.natCast_zmod_val, map_natCast]
  rw [h1] at h0; exact hz ((ZMod.natCast_eq_zero_iff z.val p).mp h0)

private lemma isUnit_sqNorm_primPart_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) {x : Fin 2 → ZMod (p ^ r)} (hx : x ≠ 0) :
    IsUnit (sqNorm (primPart p r x)) := by
  have hp : p.Prime := Fact.out
  have hv_lt : vecPadicVal p r x < r := vecPadicVal_lt_of_ne_zero hx
  have hs1 : 1 ≤ r - vecPadicVal p r x := by omega
  let π : ZMod (p ^ (r - vecPadicVal p r x)) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  rw [isUnit_iff_castHom_prime_pow hp hs1, isUnit_iff_ne_zero]; intro h0
  have hsq_p : π (primPart p r x 0) ^ 2 = -(π (primPart p r x 1)) ^ 2 := by
    simp only [sqNorm_apply, map_add, map_pow] at h0; exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨i, hi⟩ := (vecPadicVal_eq_zero_iff hs1 (primPart p r x)).mp (vecPadicVal_primPart x)
  fin_cases i
  · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq
      (castHom_prime_pow_ne_zero_of_not_dvd hs1 hi) hsq_p hp4
  · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq'
      (castHom_prime_pow_ne_zero_of_not_dvd hs1 hi) hsq_p hp4

private lemma orbitDiffCount_eq_card_filter_circleFinset {p s : ℕ} [NeZero p]
    {m z : Fin 2 → ZMod (p ^ s)} (hz : z ≠ 0) (hsq : IsUnit (sqNorm m)) :
    ∃ Δ : Fin 2 → ZMod (p ^ s), Δ ≠ 0 ∧
      orbitDiffCount p s m z =
        ((circleFinset p s 1).filter fun x ↦ x - Δ ∈ circleFinset p s 1).card := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod (p ^ s)) := Matrix.of ![![m 0, -m 1], ![m 1, m 0]]
  have hdet : IsUnit M.det := by
    have hm_det : M.det = sqNorm m := by
      simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, sqNorm_apply]; ring
    exact hm_det ▸ hsq
  let Δ : Fin 2 → ZMod (p ^ s) := M⁻¹ *ᵥ z
  have hMΔ : M *ᵥ Δ = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  have hMinv : ∀ u v : Fin 2 → ZMod (p ^ s), M *ᵥ u = v ↔ u = M⁻¹ *ᵥ v := fun u v ↦
    ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec],
     fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]⟩
  have hM_mul : ∀ (x : circleFinset p s 1),
      M *ᵥ x.val = ((so2EquivCircle p s).symm x).val *ᵥ m := fun x ↦ by
    ext i; simp only [M, so2EquivCircle_symm_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply]; fin_cases i <;> simp <;> ring
  refine ⟨Δ, fun h0 ↦ hz (by rw [← hMΔ, h0, Matrix.mulVec_zero]), ?_⟩
  rw [orbitDiffCount_def]
  refine (Finset.card_bij (fun x _ ↦ (M *ᵥ x, M *ᵥ (x - Δ)))
    (fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_so2Orbit_iff.mpr ⟨_, (hM_mul ⟨x, hx.1⟩).symm⟩,
         mem_so2Orbit_iff.mpr ⟨_, (hM_mul ⟨x - Δ, hx.2⟩).symm⟩⟩,
        by rw [← Matrix.mulVec_sub, sub_sub_cancel, hMΔ]⟩)
    (fun x₁ _ x₂ _ heq ↦ by
      have h1 := (hMinv x₁ (M *ᵥ x₂)).mp (congrArg Prod.fst heq)
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at h1)
    (fun pq hpq ↦ by
      rw [Finset.mem_filter, Finset.mem_product, mem_so2Orbit_iff, mem_so2Orbit_iff] at hpq
      rcases hpq with ⟨⟨⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩, hsub⟩
      have hMx₁ : M *ᵥ (so2EquivCircle p s g₁).val = pq.1 := by
        simpa [Equiv.symm_apply_apply, hg₁] using hM_mul (so2EquivCircle p s g₁)
      have hMx₂ : M *ᵥ (so2EquivCircle p s g₂).val = pq.2 := by
        simpa [Equiv.symm_apply_apply, hg₂] using hM_mul (so2EquivCircle p s g₂)
      have hx₂_eq : (so2EquivCircle p s g₂).val = (so2EquivCircle p s g₁).val - Δ := by
        have h := (hMinv ((so2EquivCircle p s g₁).val - (so2EquivCircle p s g₂).val) z).mp
          (by rw [Matrix.mulVec_sub, hMx₁, hMx₂, hsub])
        change (so2EquivCircle p s g₁).val - (so2EquivCircle p s g₂).val = Δ at h
        rw [← h, sub_sub_cancel]
      exact ⟨(so2EquivCircle p s g₁).val, Finset.mem_filter.mpr
        ⟨(so2EquivCircle p s g₁).property, hx₂_eq ▸ (so2EquivCircle p s g₂).property⟩,
        Prod.ext hMx₁ (hx₂_eq ▸ hMx₂)⟩)).symm

private lemma card_filter_red_circleFinset_le {p s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs : 1 ≤ s) (u : Fin 2 → ZMod p) :
    ((circleFinset p s 1).filter fun x ↦
        (fun i ↦ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) (x i)) = u).card ≤
      p ^ (s - 1) := by
  let πs : ZMod (p ^ s) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  let S := (circleFinset p s 1).filter fun x ↦ (fun i ↦ πs (x i)) = u
  by_cases hu : u 0 ^ 2 + u 1 ^ 2 = 1
  · let e₁ : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
    let u₁ : Fin 2 → ZMod (p ^ 1) := ![e₁.symm (u 0), e₁.symm (u 1)]
    have hu₁ : u₁ ∈ circleFinset p 1 1 := by
      rw [mem_circleFinset_iff, sqNorm_apply]
      exact e₁.injective (by simpa [u₁, map_add, map_pow, map_one] using hu)
    let g₀ := (so2EquivCircle p 1).symm ⟨u₁, hu₁⟩
    obtain ⟨g₁, hg₁⟩ := so2CastHom_surjective hp2 le_rfl hs g₀
    let φ : S → (so2CastHom p s 1 hs).ker := fun x ↦
      ⟨g₁⁻¹ * (so2EquivCircle p s).symm ⟨x.val, (Finset.mem_filter.mp x.property).1⟩, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hg₁]
        have hcoord : ∀ i : Fin 2,
            ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ 1)) (x.val i) = u₁ i := fun i ↦ by
          apply e₁.injective
          have hπ : ∀ a : ZMod (p ^ s),
              e₁ (ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ 1)) a) = πs a := fun a ↦ by
            have h1 : ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ 1)) a =
                (a.val : ZMod (p ^ 1)) := by
              conv_lhs => rw [← a.natCast_zmod_val, map_natCast]
            have h2 : πs a = (a.val : ZMod p) := by
              conv_lhs => rw [← a.natCast_zmod_val, map_natCast]
            rw [h1, map_natCast, h2]
          rw [hπ]; have hi := congrFun (Finset.mem_filter.mp x.property).2 i
          fin_cases i <;> simpa [u₁] using hi
        have heq : so2CastHom p s 1 hs
            ((so2EquivCircle p s).symm ⟨x.val, (Finset.mem_filter.mp x.property).1⟩) = g₀ := by
          apply Subtype.ext; ext i j
          fin_cases i <;> fin_cases j <;>
            [simpa [g₀, so2CastHom_apply] using hcoord 0;
             simpa [g₀, so2CastHom_apply, map_neg] using congrArg Neg.neg (hcoord 1);
             simpa [g₀, so2CastHom_apply] using hcoord 1;
             simpa [g₀, so2CastHom_apply] using hcoord 0]
        rw [heq, inv_mul_cancel]⟩
    have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦
      Subtype.ext (congrArg (fun z : circleFinset p s 1 ↦ z.val)
        ((so2EquivCircle p s).symm.injective (mul_left_cancel (congrArg Subtype.val h))))
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Fintype.card (so2CastHom p s 1 hs).ker := Fintype.card_le_of_injective φ hφ_inj
      _ = p ^ (s - 1) := card_so2CastHom_ker hp2 le_rfl hs
  · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      rw [Finset.mem_filter, mem_circleFinset_iff, sqNorm_apply] at hx
      have hcast := congrArg πs hx.1
      rw [map_add, map_pow, map_pow, map_one, congrFun hx.2 0, congrFun hx.2 1] at hcast
      exact hu hcast
    change S.card ≤ p ^ (s - 1); rw [hS, Finset.card_empty]; exact Nat.zero_le _

private lemma card_circleFinset_sub_filter_le_aux {p s k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : k < s) {δ : Fin 2 → ZMod (p ^ (s - k))} (hδ1 : ¬ p ∣ (δ 1).val) :
    ((circleFinset p s 1).filter fun x ↦
        x - primePowScaleVec p s k δ ∈ circleFinset p s 1).card ≤ 2 * p ^ (s - 1) := by
  classical
  have hp : p.Prime := Fact.out; have hs : 1 ≤ s := by omega
  let Δ := primePowScaleVec p s k δ
  let S := (circleFinset p s 1).filter fun x ↦ x - Δ ∈ circleFinset p s 1
  let πs : ZMod (p ^ s) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  let red : (Fin 2 → ZMod (p ^ s)) → (Fin 2 → ZMod p) := fun x i ↦ πs (x i)
  let δ₀ : ZMod p := ((δ 0).val : ZMod p); let δ₁ : ZMod p := ((δ 1).val : ZMod p)
  have hδ₁_ne : δ₁ ≠ 0 := by dsimp only [δ₁]; rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hp2
  let c : ZMod p := (((p : ℤ) ^ k * (((δ 0).val : ℤ) ^ 2 + ((δ 1).val : ℤ) ^ 2) : ℤ) : ZMod p)
  let Q : Polynomial (ZMod p) :=
    Polynomial.C (4 * (δ₀ ^ 2 + δ₁ ^ 2)) * Polynomial.X ^ 2 -
      Polynomial.C (4 * c * δ₀) * Polynomial.X + Polynomial.C (c ^ 2 - 4 * δ₁ ^ 2)
  have hred_eq : ∀ x ∈ S, red x 0 ^ 2 + red x 1 ^ 2 = 1 ∧
      2 * δ₀ * red x 0 + 2 * δ₁ * red x 1 = c := fun x hx ↦ by
    rw [Finset.mem_filter, mem_circleFinset_iff, mem_circleFinset_iff, sqNorm_apply,
      sqNorm_apply] at hx
    have hsq1 : red x 0 ^ 2 + red x 1 ^ 2 = 1 := by
      simpa [red, map_add, map_pow, map_one] using congrArg πs hx.1
    have hΔi : ∀ i : Fin 2, Δ i = (p : ZMod (p ^ s)) ^ k * ((δ i).val : ZMod (p ^ s)) :=
      fun i ↦ by
        rw [← (Δ i).natCast_zmod_val]; dsimp only [Δ]
        rw [primePowScaleVec_apply, val_primePowScale hk.le]; push_cast; rfl
    have hint : (((p : ℤ) ^ k * (2 * ((δ 0).val : ℤ) * ((x 0).val : ℤ) +
        2 * ((δ 1).val : ℤ) * ((x 1).val : ℤ) -
        (p : ℤ) ^ k * (((δ 0).val : ℤ) ^ 2 + ((δ 1).val : ℤ) ^ 2)) : ℤ) : ZMod (p ^ s)) = 0 := by
      push_cast
      calc (p : ZMod (p ^ s)) ^ k * (2 * ((δ 0).val : ZMod (p ^ s)) * ((x 0).val : ZMod (p ^ s)) +
            2 * ((δ 1).val : ZMod (p ^ s)) * ((x 1).val : ZMod (p ^ s)) -
            (p : ZMod (p ^ s)) ^ k *
              (((δ 0).val : ZMod (p ^ s)) ^ 2 + ((δ 1).val : ZMod (p ^ s)) ^ 2))
          = 2 * Δ 0 * x 0 + 2 * Δ 1 * x 1 - (Δ 0 ^ 2 + Δ 1 ^ 2) := by
            rw [hΔi 0, hΔi 1, (x 0).natCast_zmod_val, (x 1).natCast_zmod_val]; ring
        _ = 0 := by
            have hx0 : (x - Δ) 0 = x 0 - Δ 0 := rfl; have hx1 : (x - Δ) 1 = x 1 - Δ 1 := rfl
            rw [hx0, hx1] at hx; linear_combination hx.1 - hx.2
    have hdvd_k1 : (p : ℤ) ^ k * (p : ℤ) ∣ (p : ℤ) ^ k * (2 * ((δ 0).val : ℤ) * ((x 0).val : ℤ) +
        2 * ((δ 1).val : ℤ) * ((x 1).val : ℤ) -
        (p : ℤ) ^ k * (((δ 0).val : ℤ) ^ 2 + ((δ 1).val : ℤ) ^ 2)) :=
      dvd_trans (by rw [← pow_succ]; exact_mod_cast pow_dvd_pow p hk)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hint)
    have hmod_p := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      ((Int.mul_dvd_mul_iff_left (pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero))).mp hdvd_k1)
    have hπx : ∀ i : Fin 2, ((x i).val : ZMod p) = red x i := fun i ↦ by
      dsimp only [red, πs]; conv_rhs => rw [← (x i).natCast_zmod_val, map_natCast]
    push_cast at hmod_p
    exact ⟨hsq1, sub_eq_zero.mp (by simpa [c, δ₀, δ₁, hπx 0, hπx 1] using hmod_p)⟩
  have hQ_eval : ∀ x ∈ S, Q.eval (red x 0) = 0 := fun x hx ↦ by
    obtain ⟨hsq1, hlin⟩ := hred_eq x hx
    have hid : Q.eval (red x 0) = 4 * δ₁ ^ 2 * (red x 0 ^ 2 + red x 1 ^ 2 - 1) +
        (c - 2 * δ₀ * red x 0 + 2 * δ₁ * red x 1) *
          (c - 2 * δ₀ * red x 0 - 2 * δ₁ * red x 1) := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
    rw [hid, hsq1, sub_self, mul_zero, zero_add, ← hlin]; ring
  by_cases hsum : δ₀ ^ 2 + δ₁ ^ 2 = 0
  · have hc0 : c = 0 := by
      dsimp only [c]; push_cast
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simpa [δ₀, δ₁] using hsum
      · rw [ZMod.natCast_self p, zero_pow hk_pos.ne', zero_mul]
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
      have h0 := hQ_eval x hx
      have hval : Q.eval (red x 0) = -((2 * δ₁) ^ 2) := by
        simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, hsum, hc0]; ring
      rw [hval, neg_eq_zero, sq_eq_zero_iff] at h0; exact mul_ne_zero h2_ne hδ₁_ne h0
    change S.card ≤ 2 * p ^ (s - 1); rw [hS, Finset.card_empty]; exact Nat.zero_le _
  · have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      have hcoeff := congrArg (fun P : Polynomial (ZMod p) ↦ P.coeff 2) h0
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C, OfNat.ofNat_ne_zero, ↓reduceIte,
        show (2 : ℕ) ≠ 1 by decide, sub_zero, add_zero, Polynomial.coeff_zero] at hcoeff
      rw [show (4 : ZMod p) = 2 * 2 by norm_num] at hcoeff
      exact mul_ne_zero (mul_ne_zero h2_ne h2_ne) hsum hcoeff
    have hdeg1 : (Polynomial.C (4 * c * δ₀) * Polynomial.X).natDegree ≤ 2 := by
      rw [← pow_one Polynomial.X]; exact (Polynomial.natDegree_C_mul_X_pow_le _ 1).trans (by decide)
    have hdeg : Q.natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans le_rfl) hdeg1))
        (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 2))
    have himg_le : (S.image red).card ≤ Q.roots.toFinset.card :=
      Finset.card_le_card_of_injOn (fun u ↦ u 0)
        (fun u hu ↦ by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot]
          exact hQ_eval x hx)
        (fun u₁ hu₁ u₂ hu₂ heq ↦ by
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨x₂, hx₂, rfl⟩
          have h1 : red x₁ 1 = red x₂ 1 := mul_left_cancel₀ (mul_ne_zero h2_ne hδ₁_ne) (by
            linear_combination (hred_eq x₁ hx₁).2 - (hred_eq x₂ hx₂).2 - 2 * δ₀ * heq)
          ext i; fin_cases i <;> assumption)
    calc S.card = ∑ u ∈ S.image red, (S.filter fun x ↦ red x = u).card :=
          Finset.card_eq_sum_card_fiberwise (fun x hx ↦ Finset.mem_image_of_mem red hx)
      _ ≤ ∑ u ∈ S.image red, ((circleFinset p s 1).filter fun x ↦ red x = u).card :=
          Finset.sum_le_sum fun u _ ↦
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      _ ≤ ∑ _u ∈ S.image red, p ^ (s - 1) :=
          Finset.sum_le_sum fun u _ ↦ card_filter_red_circleFinset_le hp2 hs u
      _ = (S.image red).card * p ^ (s - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * p ^ (s - 1) := Nat.mul_le_mul_right _ (himg_le.trans
          ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hdeg)))

private lemma orbitDiffCount_le_two_mul_of_primitive {p s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m z : Fin 2 → ZMod (p ^ s)} (hz : z ≠ 0) (hsq : IsUnit (sqNorm m)) :
    orbitDiffCount p s m z ≤ 2 * p ^ (s - 1) := by
  obtain ⟨Δ, hΔ, hcard⟩ := orbitDiffCount_eq_card_filter_circleFinset hz hsq
  rw [hcard]
  set k := vecPadicVal p s Δ; have hk : k < s := vecPadicVal_lt_of_ne_zero hΔ
  set δ := primPart p s Δ; have hΔ_eq : primePowScaleVec p s k δ = Δ := primePowScaleVec_primPart Δ
  obtain ⟨i, hi⟩ := (vecPadicVal_eq_zero_iff (by omega : 0 < s - k) δ).mp (vecPadicVal_primPart Δ)
  fin_cases i
  · let δ' : Fin 2 → ZMod (p ^ (s - k)) := ![δ 1, δ 0]
    have hδ'1 : ¬ p ∣ (δ' 1).val := by simpa [δ'] using hi
    have hΔ' : primePowScaleVec p s k δ' = ![Δ 1, Δ 0] := by
      ext j; fin_cases j <;> simp [primePowScaleVec_apply, δ', ← hΔ_eq]
    have hswap : ((circleFinset p s 1).filter fun x ↦ x - Δ ∈ circleFinset p s 1).card =
        ((circleFinset p s 1).filter fun x ↦
          x - primePowScaleVec p s k δ' ∈ circleFinset p s 1).card :=
      Finset.card_bij (fun x _ ↦ ![x 1, x 0])
        (fun x hx ↦ by
          rw [Finset.mem_filter, mem_circleFinset_iff, mem_circleFinset_iff, sqNorm_apply,
            sqNorm_apply] at hx ⊢
          refine ⟨by simpa [add_comm] using hx.1, ?_⟩
          rw [hΔ', show (![x 1, x 0] - ![Δ 1, Δ 0]) 0 = (x - Δ) 1 from rfl,
            show (![x 1, x 0] - ![Δ 1, Δ 0]) 1 = (x - Δ) 0 from rfl, add_comm]
          exact hx.2)
        (fun _ _ _ _ heq ↦ by ext j; fin_cases j <;> [exact congrFun heq 1; exact congrFun heq 0])
        (fun y hy ↦ by
          rw [Finset.mem_filter, mem_circleFinset_iff, mem_circleFinset_iff, sqNorm_apply,
            sqNorm_apply] at hy
          refine ⟨![y 1, y 0], Finset.mem_filter.mpr ⟨by
              rw [mem_circleFinset_iff, sqNorm_apply]; simpa [add_comm] using hy.1, by
              rw [mem_circleFinset_iff, sqNorm_apply, show (![y 1, y 0] - Δ) 0 =
                (y - ![Δ 1, Δ 0]) 1 from rfl, show (![y 1, y 0] - Δ) 1 =
                (y - ![Δ 1, Δ 0]) 0 from rfl, add_comm, ← hΔ']; exact hy.2⟩,
            by ext j; fin_cases j <;> rfl⟩)
    rw [hswap]; exact card_circleFinset_sub_filter_le_aux hp2 hk hδ'1
  · rw [← hΔ_eq]; exact card_circleFinset_sub_filter_le_aux hp2 hk hi

/-- **Non-isotropic orbit difference energy bound**:
$E_r(\mathbf{m}, \mathbf{z}) \le 2 p^{r - v_{\mathbf{m}} - 1}$ when $\|\tilde{\mathbf{m}}\|$
is a unit modulo $p^{r - v_{\mathbf{m}}}$. -/
theorem orbitDiffCount_le_two_mul_of_isUnit_sqNorm {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (_hr : 1 ≤ r) {m z : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) (hz : z ≠ 0)
    (hsq : IsUnit (sqNorm (primPart p r m))) :
    orbitDiffCount p r m z ≤ 2 * p ^ (r - vecPadicVal p r m - 1) := by
  set v := vecPadicVal p r m; have hv_lt : v < r := vecPadicVal_lt_of_ne_zero hm
  have hv_le : v ≤ r := by
    by_cases hv0 : v = 0
    · rw [hv0]; exact Nat.zero_le r
    · exact hv_lt.le
  by_cases hz_mem : z ∈ Set.range (primePowScaleVec p r v)
  · rcases hz_mem with ⟨z', rfl⟩
    have hz' : z' ≠ 0 := fun h0 ↦ hz (by rw [h0, primePowScaleVec_zero])
    calc orbitDiffCount p r m (primePowScaleVec p r v z')
        = orbitDiffCount p r (primePowScaleVec p r v (primPart p r m))
            (primePowScaleVec p r v z') := by rw [primePowScaleVec_primPart]
      _ = orbitDiffCount p (r - v) (primPart p r m) z' :=
        orbitDiffCount_primePowScaleVec_eq hp2 (lt_of_lt_of_le hv_lt (by omega))
          (primPart p r m) z'
      _ ≤ 2 * p ^ (r - v - 1) := orbitDiffCount_le_two_mul_of_primitive hp2 hz' hsq
  · rw [← primePowScaleVec_primPart m, orbitDiffCount_primePowScaleVec_eq_zero hv_le _ hz_mem]
    exact Nat.zero_le _

/-- **Non-isotropic orbit difference energy bound for $p \equiv 3 \pmod 4$**. -/
theorem orbitDiffCount_le_two_mul_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hr : 1 ≤ r) {m z : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) (hz : z ≠ 0) :
    orbitDiffCount p r m z ≤ 2 * p ^ (r - vecPadicVal p r m - 1) :=
  orbitDiffCount_le_two_mul_of_isUnit_sqNorm (by omega) hr hm hz
    (isUnit_sqNorm_primPart_of_mod_four_eq_three hp4 hm)

/-- **Unconditional orbit difference energy bound**. -/
theorem orbitDiffCount_le {p r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hr : 1 ≤ r)
    {m z : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) (hz : z ≠ 0) :
    orbitDiffCount p r m z ≤ p ^ (r - vecPadicVal p r m) := by
  have hp : p.Prime := Fact.out
  have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm
  have hp_odd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with hp4 | hp4
  · calc orbitDiffCount p r m z ≤ #(so2Orbit p r m) := orbitDiffCount_le_card_so2Orbit p r m z
      _ = p ^ (r - vecPadicVal p r m - 1) * (p - 1) := card_so2Orbit_of_mod_four_eq_one hp4 hr hm
      _ ≤ p ^ (r - vecPadicVal p r m - 1) * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p ^ (r - vecPadicVal p r m) := by
        rw [← pow_succ, show r - vecPadicVal p r m - 1 + 1 = r - vecPadicVal p r m by omega]
  · calc orbitDiffCount p r m z ≤ 2 * p ^ (r - vecPadicVal p r m - 1) :=
        orbitDiffCount_le_two_mul_of_mod_four_eq_three hp4 hr hm hz
      _ ≤ p * p ^ (r - vecPadicVal p r m - 1) := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (r - vecPadicVal p r m) := by
        rw [← pow_succ', show r - vecPadicVal p r m - 1 + 1 = r - vecPadicVal p r m by omega]

/-- Diagonal orbit difference count for $p \equiv 3 \pmod 4$. -/
theorem orbitDiffCount_zero_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) :
    orbitDiffCount p r m 0 = p ^ (r - vecPadicVal p r m - 1) * (p + 1) := by
  rw [orbitDiffCount_zero, card_so2Orbit_of_mod_four_eq_three hp4 hr hm]

/-- Diagonal orbit difference count for $p \equiv 1 \pmod 4$. -/
theorem orbitDiffCount_zero_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0) :
    orbitDiffCount p r m 0 = p ^ (r - vecPadicVal p r m - 1) * (p - 1) := by
  rw [orbitDiffCount_zero, card_so2Orbit_of_mod_four_eq_one hp4 hr hm]

end EnergyBounds

section ExtensionEstimates

private lemma card_so2Orbit_pos (p r : ℕ) [NeZero p] (m : Fin 2 → ZMod (p ^ r)) :
    0 < #(so2Orbit p r m) := Finset.card_pos.mpr ⟨m, mem_so2Orbit_iff.mpr ⟨1, by simp⟩⟩

private lemma sum_piAddChar_eq_ite {p r : ℕ} [NeZero p] (w : Fin 2 → ZMod (p ^ r)) :
    ∑ y : Fin 2 → ZMod (p ^ r), piAddChar (p ^ r) y w =
      if w = 0 then ((p ^ (2 * r) : ℕ) : ℂ) else 0 := by
  have hsum : ∑ y : Fin 2 → ZMod (p ^ r), piAddChar (p ^ r) y w =
      ∑ ψ : AddChar (Fin 2 → ZMod (p ^ r)) ℂ, ψ w :=
    Fintype.sum_equiv (piAddCharEquiv (Fin 2) (p ^ r)).toEquiv _ _ fun y ↦
      (congrArg (fun χ : AddChar (Fin 2 → ZMod (p ^ r)) ℂ ↦ χ w)
        (piAddCharEquiv_apply (Fin 2) (p ^ r) y)).symm
  rw [hsum, AddChar.sum_apply_eq_ite w, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-- **Exact fourth-moment energy identity**. -/
theorem sum_norm_orbitSurfaceExt_pow_four_eq (p r : ℕ) [NeZero p]
    (m : Fin 2 → ZMod (p ^ r)) (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 =
      ((p ^ (2 * r) : ℝ) / (#(so2Orbit p r m) : ℝ) ^ 4) *
        ∑ ζ : Fin 2 → ZMod (p ^ r),
          ‖∑ xy ∈ (so2Orbit p r m ×ˢ so2Orbit p r m).filter fun xy ↦ xy.1 - xy.2 = ζ,
            f xy.1 * star (f xy.2)‖ ^ 2 := by
  let V := so2Orbit p r m
  let P : (Fin 2 → ZMod (p ^ r)) → Finset ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r))) :=
    fun ζ ↦ (V ×ˢ V).filter fun xy ↦ xy.1 - xy.2 = ζ
  let S : (Fin 2 → ZMod (p ^ r)) → ℂ := fun y ↦ ∑ x ∈ V, f x * piAddChar (p ^ r) y x
  let g : (Fin 2 → ZMod (p ^ r)) → ℂ := fun ζ ↦ ∑ xy ∈ P ζ, f xy.1 * star (f xy.2)
  have hS_norm : ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 =
      (#V : ℝ)⁻¹ ^ 4 * ∑ y : Fin 2 → ZMod (p ^ r), ‖S y‖ ^ 4 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [orbitSurfaceExt_apply, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  have hchar : ∀ (y x₁ x₂ : Fin 2 → ZMod (p ^ r)),
      piAddChar (p ^ r) y x₁ * star (piAddChar (p ^ r) y x₂) =
        piAddChar (p ^ r) y (x₁ - x₂) := fun y x₁ x₂ ↦ by
    rw [star_piAddChar, piAddChar_apply, piAddChar_apply, piAddChar_apply,
      neg_dotProduct, ← dotProduct_neg, ← AddChar.map_add_eq_mul, ← dotProduct_add,
      sub_eq_add_neg]
  have hS2 : ∀ y : Fin 2 → ZMod (p ^ r), ((‖S y‖ ^ 2 : ℝ) : ℂ) =
      ∑ ζ : Fin 2 → ZMod (p ^ r), g ζ * piAddChar (p ^ r) y ζ := fun y ↦ by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    have hprod : S y * star (S y) =
        ∑ xy ∈ V ×ˢ V, f xy.1 * star (f xy.2) * piAddChar (p ^ r) y (xy.1 - xy.2) := by
      dsimp only [S]; rw [star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun xy _ ↦ by rw [star_mul, ← hchar y xy.1 xy.2]; ring
    rw [hprod]
    have hfib := Finset.sum_fiberwise_eq_sum_filter (V ×ˢ V) Finset.univ (fun xy ↦ xy.1 - xy.2)
      fun xy ↦ f xy.1 * star (f xy.2) * piAddChar (p ^ r) y (xy.1 - xy.2)
    simp only [Finset.mem_univ, Finset.filter_true] at hfib; rw [← hfib]
    exact Finset.sum_congr rfl fun ζ _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun xy hxy ↦ by rw [(Finset.mem_filter.mp hxy).2]
  have hC : ((∑ y : Fin 2 → ZMod (p ^ r), ‖S y‖ ^ 4 : ℝ) : ℂ) =
      (((p ^ (2 * r) : ℕ) * ∑ ζ : Fin 2 → ZMod (p ^ r), ‖g ζ‖ ^ 2 : ℝ) : ℂ) := by
    have h4 : ∀ y : Fin 2 → ZMod (p ^ r), ((‖S y‖ ^ 4 : ℝ) : ℂ) =
        ((‖S y‖ ^ 2 : ℝ) : ℂ) * star ((‖S y‖ ^ 2 : ℝ) : ℂ) := fun y ↦ by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 1; ring
    simp only [Complex.ofReal_sum, h4, hS2, star_sum]
    have hterm : ∑ y : Fin 2 → ZMod (p ^ r),
        (∑ ζ₁ : Fin 2 → ZMod (p ^ r), g ζ₁ * piAddChar (p ^ r) y ζ₁) *
        (∑ ζ₂ : Fin 2 → ZMod (p ^ r), star (g ζ₂ * piAddChar (p ^ r) y ζ₂)) =
        ∑ ζ₁ : Fin 2 → ZMod (p ^ r), ∑ ζ₂ : Fin 2 → ZMod (p ^ r), g ζ₁ * star (g ζ₂) *
          ∑ y : Fin 2 → ZMod (p ^ r), piAddChar (p ^ r) y (ζ₁ - ζ₂) := by
      calc ∑ y, (∑ ζ₁, g ζ₁ * piAddChar (p ^ r) y ζ₁) *
            (∑ ζ₂, star (g ζ₂ * piAddChar (p ^ r) y ζ₂))
          = ∑ y, ∑ ζ₁, ∑ ζ₂, g ζ₁ * star (g ζ₂) * piAddChar (p ^ r) y (ζ₁ - ζ₂) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ζ₁ _ ↦ ?_; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ζ₂ _ ↦ ?_; rw [star_mul, ← hchar y ζ₁ ζ₂]; ring
        _ = ∑ ζ₁, ∑ y, ∑ ζ₂, g ζ₁ * star (g ζ₂) * piAddChar (p ^ r) y (ζ₁ - ζ₂) := Finset.sum_comm
        _ = ∑ ζ₁, ∑ ζ₂, ∑ y, g ζ₁ * star (g ζ₂) * piAddChar (p ^ r) y (ζ₁ - ζ₂) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.mul_sum _ _ _).symm
    rw [hterm]; simp_rw [sum_piAddChar_eq_ite, sub_eq_zero]
    have hdiag : ∀ ζ₁ : Fin 2 → ZMod (p ^ r),
        ∑ ζ₂ : Fin 2 → ZMod (p ^ r), g ζ₁ * star (g ζ₂) *
          (if ζ₁ = ζ₂ then ((p ^ (2 * r) : ℕ) : ℂ) else 0) =
        ((p ^ (2 * r) : ℕ) : ℂ) * ((‖g ζ₁‖ ^ 2 : ℝ) : ℂ) := fun ζ₁ ↦ by
      rw [Finset.sum_eq_single ζ₁]
      · simp only [↓reduceIte, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
        ring
      · intro ζ₂ _ hne; simp [hne.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [Finset.sum_congr rfl fun ζ₁ _ ↦ hdiag ζ₁, ← Finset.mul_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_sum]
  rw [hS_norm, Complex.ofReal_injective hC]; push_cast; ring

/-- Master fourth-moment counting-sum inequality from any uniform off-diagonal difference energy
bound $E_r(\mathbf{m}, \boldsymbol{\zeta}) \le M$. -/
theorem sum_norm_orbitSurfaceExt_pow_four_le_sum_of_forall_orbitDiffCount_le (p r : ℕ) [NeZero p]
    {m : Fin 2 → ZMod (p ^ r)} (f : (Fin 2 → ZMod (p ^ r)) → ℂ) {M : ℕ}
    (hM : ∀ ζ : Fin 2 → ZMod (p ^ r), ζ ≠ 0 → orbitDiffCount p r m ζ ≤ M) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      ((p ^ (2 * r) : ℝ) * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 4) *
        (∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2) ^ 2 := by
  let V := so2Orbit p r m
  let P : (Fin 2 → ZMod (p ^ r)) → Finset ((Fin 2 → ZMod (p ^ r)) × (Fin 2 → ZMod (p ^ r))) :=
    fun ζ ↦ (V ×ˢ V).filter fun xy ↦ xy.1 - xy.2 = ζ
  let S : ℝ := ∑ x ∈ V, ‖f x‖ ^ 2
  have hzero : ‖∑ xy ∈ P 0, f xy.1 * star (f xy.2)‖ ^ 2 = S ^ 2 := by
    have hbij : ∑ xy ∈ P 0, f xy.1 * star (f xy.2) = ∑ x ∈ V, f x * star (f x) :=
      (Finset.sum_bij (fun x _ ↦ (x, x))
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, sub_self x⟩)
        (fun _ _ _ _ heq ↦ congrArg Prod.fst heq)
        (fun xy hxy ↦ by
          rw [Finset.mem_filter, Finset.mem_product] at hxy
          exact ⟨xy.1, hxy.1.1, Prod.ext rfl (sub_eq_zero.mp hxy.2)⟩) fun _ _ ↦ rfl).symm
    have hdiag : ∑ xy ∈ P 0, f xy.1 * star (f xy.2) = ((S : ℝ) : ℂ) := by
      rw [hbij]; simp only [S, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    rw [hdiag, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hnz : ∀ ζ ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
      ‖∑ xy ∈ P ζ, f xy.1 * star (f xy.2)‖ ^ 2 ≤
        (M : ℝ) * ∑ xy ∈ P ζ, ‖f xy.1‖ ^ 2 * ‖f xy.2‖ ^ 2 := fun ζ hζ ↦ by
    have htri : ‖∑ xy ∈ P ζ, f xy.1 * star (f xy.2)‖ ≤
        ∑ xy ∈ P ζ, (1 : ℝ) * (‖f xy.1‖ * ‖f xy.2‖) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun xy _ ↦ by rw [one_mul, norm_mul, norm_star])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (P ζ) (fun _ ↦ (1 : ℝ))
      (fun xy ↦ ‖f xy.1‖ * ‖f xy.2‖)
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow] at hcs
    have hcard : ((P ζ).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (hM ζ (Finset.mem_erase.mp hζ).1)
    calc ‖∑ xy ∈ P ζ, f xy.1 * star (f xy.2)‖ ^ 2
        ≤ (∑ xy ∈ P ζ, (1 : ℝ) * (‖f xy.1‖ * ‖f xy.2‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ ((P ζ).card : ℝ) * ∑ xy ∈ P ζ, ‖f xy.1‖ ^ 2 * ‖f xy.2‖ ^ 2 := hcs
      _ ≤ (M : ℝ) * ∑ xy ∈ P ζ, ‖f xy.1‖ ^ 2 * ‖f xy.2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
          (sq_nonneg _))
  have hfib_sq : ∑ ζ : Fin 2 → ZMod (p ^ r), ∑ xy ∈ P ζ, ‖f xy.1‖ ^ 2 * ‖f xy.2‖ ^ 2 = S ^ 2 := by
    have hfib := Finset.sum_fiberwise_eq_sum_filter (V ×ˢ V) Finset.univ (fun xy ↦ xy.1 - xy.2)
      fun xy ↦ ‖f xy.1‖ ^ 2 * ‖f xy.2‖ ^ 2
    simp only [Finset.mem_univ, Finset.filter_true] at hfib
    dsimp only [P]; rw [hfib, Finset.sum_product (s := V) (t := V)]; dsimp only
    rw [← Finset.sum_mul_sum, ← sq]
  have hsum_nz : ∑ ζ ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
      ‖∑ xy ∈ P ζ, f xy.1 * star (f xy.2)‖ ^ 2 ≤ (M : ℝ) * S ^ 2 :=
    calc ∑ ζ ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
          ‖∑ xy ∈ P ζ, f xy.1 * star (f xy.2)‖ ^ 2
        ≤ (M : ℝ) * ∑ ζ ∈ Finset.univ.erase (0 : Fin 2 → ZMod (p ^ r)),
            ∑ xy ∈ P ζ, ‖f xy.1‖ ^ 2 * ‖f xy.2‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hnz
      _ ≤ (M : ℝ) * ∑ ζ : Fin 2 → ZMod (p ^ r), ∑ xy ∈ P ζ, ‖f xy.1‖ ^ 2 * ‖f xy.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
      _ = (M : ℝ) * S ^ 2 := by rw [hfib_sq]
  have htot : ∑ ζ : Fin 2 → ZMod (p ^ r), ‖∑ xy ∈ P ζ, f xy.1 * star (f xy.2)‖ ^ 2 ≤
      (1 + (M : ℝ)) * S ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), hzero]; linarith
  rw [sum_norm_orbitSurfaceExt_pow_four_eq]
  calc ((p ^ (2 * r) : ℝ) / (#V : ℝ) ^ 4) *
        ∑ ζ : Fin 2 → ZMod (p ^ r), ‖∑ xy ∈ P ζ, f xy.1 * star (f xy.2)‖ ^ 2
      ≤ ((p ^ (2 * r) : ℝ) / (#V : ℝ) ^ 4) * ((1 + (M : ℝ)) * S ^ 2) :=
        mul_le_mul_of_nonneg_left htot (div_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
          (pow_nonneg (Nat.cast_nonneg _) _))
    _ = ((p ^ (2 * r) : ℝ) * (1 + (M : ℝ)) / (#V : ℝ) ^ 4) * S ^ 2 := by ring

/-- Master fourth-moment $L^2$--$L^4$ extension inequality from any uniform off-diagonal
difference energy bound $E_r(\mathbf{m}, \boldsymbol{\zeta}) \le M$. -/
theorem sum_norm_orbitSurfaceExt_pow_four_le_of_forall_orbitDiffCount_le (p r : ℕ) [NeZero p]
    {m : Fin 2 → ZMod (p ^ r)} (f : (Fin 2 → ZMod (p ^ r)) → ℂ) {M : ℕ}
    (hM : ∀ ζ : Fin 2 → ZMod (p ^ r), ζ ≠ 0 → orbitDiffCount p r m ζ ≤ M) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      ((p ^ (2 * r) : ℝ) * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 2) *
        orbitL2Norm p r m f ^ 4 := by
  have hV_ne : (#(so2Orbit p r m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_so2Orbit_pos p r m).ne'
  have hrewrite : ((p ^ (2 * r) : ℝ) * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 4) *
      (∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2) ^ 2 =
      ((p ^ (2 * r) : ℝ) * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 2) *
        orbitL2Norm p r m f ^ 4 := by
    rw [orbitL2Norm_pow_four, orbitL2NormSq_def]; field_simp [hV_ne]
  rw [← hrewrite]
  exact sum_norm_orbitSurfaceExt_pow_four_le_sum_of_forall_orbitDiffCount_le p r f hM

/-- Fourth-moment $L^2$--$L^4$ extension estimate for non-isotropic orbits. -/
theorem sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm {p r : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (hsq : IsUnit (sqNorm (primPart p r m))) (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      ((p ^ (2 * r) : ℝ) * (1 + 2 * (p : ℝ) ^ (r - vecPadicVal p r m - 1)) /
          (#(so2Orbit p r m) : ℝ) ^ 2) *
        orbitL2Norm p r m f ^ 4 := by
  have h := sum_norm_orbitSurfaceExt_pow_four_le_of_forall_orbitDiffCount_le p r f
    (M := 2 * p ^ (r - vecPadicVal p r m - 1))
    (fun ζ hζ ↦ orbitDiffCount_le_two_mul_of_isUnit_sqNorm hp2 hr hm hζ hsq)
  simpa using h

private lemma orbit_const_factor_eq {p r v : ℕ} (hp_ne : (p : ℝ) ≠ 0) (hv : v < r)
    (N d c : ℝ) (hcard : N = (p : ℝ) ^ (r - v - 1) * d) :
    (p ^ (2 * r) : ℝ) * c / N ^ 2 = (p : ℝ) ^ (2 * v + 2) * c / d ^ 2 := by
  have hexp : 2 * r = 2 * (r - v - 1) + (2 * v + 2) := by omega
  rw [hcard, mul_pow, ← pow_mul', hexp, pow_add]; field_simp [hp_ne]

private lemma orbit_const_factor_le_three {p r v : ℕ} (hp : p.Prime) (hv : v < r) (d : ℝ) :
    (p : ℝ) ^ (2 * v + 2) * (1 + 2 * (p : ℝ) ^ (r - v - 1)) / d ^ 2 ≤
      3 * (p : ℝ) ^ (r + v + 1) / d ^ 2 := by
  have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (r - v - 1) := one_le_pow₀ (by exact_mod_cast hp.one_le)
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  calc (p : ℝ) ^ (2 * v + 2) * (1 + 2 * (p : ℝ) ^ (r - v - 1))
      ≤ (p : ℝ) ^ (2 * v + 2) * (3 * (p : ℝ) ^ (r - v - 1)) := by gcongr; linarith
    _ = 3 * (p : ℝ) ^ (r + v + 1) := by
      rw [mul_left_comm, ← pow_add, show 2 * v + 2 + (r - v - 1) = r + v + 1 by omega]

private lemma sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm_card {p r : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (hsq : IsUnit (sqNorm (primPart p r m))) (f : (Fin 2 → ZMod (p ^ r)) → ℂ) (d : ℝ)
    (hcard : (#(so2Orbit p r m) : ℝ) = (p : ℝ) ^ (r - vecPadicVal p r m - 1) * d) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      (3 * (p : ℝ) ^ (r + vecPadicVal p r m + 1) / d ^ 2) * orbitL2Norm p r m f ^ 4 := by
  have hp : p.Prime := Fact.out
  have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm
  have h1 := sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm hp2 hr hm hsq f
  rw [orbit_const_factor_eq (Nat.cast_ne_zero.mpr hp.ne_zero) hv_lt _ _ _ hcard] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (orbit_const_factor_le_three hp hv_lt d)
    (pow_nonneg (orbitL2Norm_nonneg p r m f) 4))

private lemma sum_norm_orbitSurfaceExt_pow_four_le_sum_scaled {p r : ℕ} [Fact p.Prime]
    {m : Fin 2 → ZMod (p ^ r)} (f : (Fin 2 → ZMod (p ^ r)) → ℂ)
    {M a : ℕ} (hM : ∀ ζ, ζ ≠ 0 → orbitDiffCount p r m ζ ≤ M)
    {c ratio : ℝ} (hratio : 0 < ratio)
    (hcard : (#(so2Orbit p r m) : ℝ) = (p : ℝ) ^ (r - vecPadicVal p r m) * ratio)
    (hnum : 1 + (M : ℝ) ≤ c * (p : ℝ) ^ a) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      c * ratio⁻¹ ^ 4 *
        (p : ℝ) ^ ((2 * r + a : ℤ) - 4 * ((r - vecPadicVal p r m : ℕ) : ℤ)) *
        (∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h1 := sum_norm_orbitSurfaceExt_pow_four_le_sum_of_forall_orbitDiffCount_le p r f hM
  have hden : (#(so2Orbit p r m) : ℝ) ^ 4 =
      (p : ℝ) ^ (4 * (r - vecPadicVal p r m)) * ratio ^ 4 := by rw [hcard, mul_pow, ← pow_mul']
  have hconst : (p ^ (2 * r) : ℝ) * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 4 ≤
      c * ratio⁻¹ ^ 4 *
        (p : ℝ) ^ ((2 * r + a : ℤ) - 4 * ((r - vecPadicVal p r m : ℕ) : ℤ)) := by
    calc (p ^ (2 * r) : ℝ) * (1 + (M : ℝ)) / (#(so2Orbit p r m) : ℝ) ^ 4
        ≤ (p ^ (2 * r) : ℝ) * (c * (p : ℝ) ^ a) /
            ((p : ℝ) ^ (4 * (r - vecPadicVal p r m)) * ratio ^ 4) := by
          rw [hden]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity))
            (mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg hratio.le 4))
      _ = c * ratio⁻¹ ^ 4 *
            ((p : ℝ) ^ (2 * r + a) / (p : ℝ) ^ (4 * (r - vecPadicVal p r m))) := by
          rw [inv_pow, pow_add]; field_simp [hp_pos.ne', hratio.ne']
      _ = c * ratio⁻¹ ^ 4 *
            (p : ℝ) ^ ((2 * r + a : ℤ) - 4 * ((r - vecPadicVal p r m : ℕ) : ℤ)) := by
          rw [← zpow_natCast (p : ℝ), ← zpow_natCast (p : ℝ), ← zpow_sub₀ hp_pos.ne']; congr 3
  exact h1.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg _))

/-- Fourth-moment $L^2$--$L^4$ extension estimate for $p \equiv 3 \pmod 4$. -/
theorem sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      (3 * (p : ℝ) ^ (r + vecPadicVal p r m + 1) / ((p : ℝ) + 1) ^ 2) *
        orbitL2Norm p r m f ^ 4 :=
  sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm_card (by omega) hr hm
    (isUnit_sqNorm_primPart_of_mod_four_eq_three hp4 hm) f ((p : ℝ) + 1)
    (by rw [card_so2Orbit_of_mod_four_eq_three hp4 hr hm]; push_cast; rfl)

/-- Exact fourth-moment counting-sum estimate for $p \equiv 3 \pmod 4$. -/
theorem sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_three_sum {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      3 * (p : ℝ) ^ (-(r : ℤ) + 3 * (vecPadicVal p r m : ℤ) - 1) *
        (∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2) ^ 2 := by
  have hp : p.Prime := Fact.out; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm
  have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (r - vecPadicVal p r m - 1) :=
    one_le_pow₀ (by exact_mod_cast hp.one_le)
  have hnum : 1 + ((2 * p ^ (r - vecPadicVal p r m - 1) : ℕ) : ℝ) ≤
      (3 : ℝ) * (p : ℝ) ^ (r - vecPadicVal p r m - 1) := by push_cast; linarith
  have h1 := sum_norm_orbitSurfaceExt_pow_four_le_sum_scaled f
    (fun ζ hζ ↦ orbitDiffCount_le_two_mul_of_mod_four_eq_three hp4 hr hm hζ)
    (by positivity : 0 < 1 + (p : ℝ)⁻¹)
    (card_so2Orbit_of_mod_four_eq_three_real hp4 hr hm) hnum
  have hratio_le : (1 + (p : ℝ)⁻¹)⁻¹ ^ 4 ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr (by positivity))
      (inv_le_one_of_one_le₀ (by linarith [inv_pos.mpr hp_pos]))
  have hexp : (2 * (r : ℤ) + ((r - vecPadicVal p r m - 1 : ℕ) : ℤ)) -
      4 * ((r - vecPadicVal p r m : ℕ) : ℤ) = -(r : ℤ) + 3 * (vecPadicVal p r m : ℤ) - 1 := by
    omega
  rw [hexp] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (zpow_nonneg hp_pos.le _)) (sq_nonneg _))
  simpa using mul_le_mul_of_nonneg_left hratio_le (by norm_num : (0 : ℝ) ≤ 3)

private lemma sqrt_mul_zpow_sq_sum_eq {p : ℕ} (hp_pos : (0 : ℝ) < p) (c : ℝ) (hc : 0 ≤ c)
    (k : ℤ) (S : ℝ) (hS : 0 ≤ S) :
    Real.sqrt (c * (p : ℝ) ^ k * S ^ 2) = Real.sqrt c * (p : ℝ) ^ ((k : ℝ) / 2) * S := by
  rw [Real.sqrt_mul (mul_nonneg hc (zpow_nonneg hp_pos.le k)),
    Real.sqrt_mul hc, Real.sqrt_sq hS, ← Real.rpow_intCast (p : ℝ) k]
  nth_rw 2 [Real.sqrt_eq_rpow]; rw [← Real.rpow_mul hp_pos.le, mul_one_div]

private lemma sqrt_sum_of_zpow_bound {p r : ℕ} [Fact p.Prime] {m : Fin 2 → ZMod (p ^ r)}
    {f : (Fin 2 → ZMod (p ^ r)) → ℂ} {c : ℝ} (hc0 : 0 ≤ c) (k : ℤ) (e : ℝ)
    (he : (k : ℝ) / 2 = e)
    (hle : ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      c * (p : ℝ) ^ k * (∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2) ^ 2) :
    Real.sqrt (∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4) ≤
      Real.sqrt c * (p : ℝ) ^ e * ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h := Real.sqrt_le_sqrt hle
  rw [sqrt_mul_zpow_sq_sum_eq hp_pos c hc0 k _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), he] at h
  exact h

/-- Square-root counting-sum $L^2$--$L^4$ extension estimate for $p \equiv 3 \pmod 4$. -/
theorem sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_three {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    Real.sqrt (∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4) ≤
      Real.sqrt 3 * (p : ℝ) ^ (-((r : ℝ) - 3 * (vecPadicVal p r m : ℝ) + 1) / 2) *
        ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 :=
  sqrt_sum_of_zpow_bound (by norm_num) _ _ (by push_cast; ring)
    (sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_three_sum hp4 hr hm f)

/-- Fourth-moment $L^2$--$L^4$ extension estimate for $p \equiv 1 \pmod 4$
( (c)). -/
theorem sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      ((p : ℝ) ^ (2 * vecPadicVal p r m + 2) * (1 + (p : ℝ) ^ (r - vecPadicVal p r m)) /
          ((p : ℝ) - 1) ^ 2) *
        orbitL2Norm p r m f ^ 4 := by
  have hp : p.Prime := Fact.out
  have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm
  have hcard : (#(so2Orbit p r m) : ℝ) =
      (p : ℝ) ^ (r - vecPadicVal p r m - 1) * ((p : ℝ) - 1) := by
    rw [card_so2Orbit_of_mod_four_eq_one hp4 hr hm, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.one_le, Nat.cast_one]
  have h1 := sum_norm_orbitSurfaceExt_pow_four_le_of_forall_orbitDiffCount_le p r f
    (M := p ^ (r - vecPadicVal p r m)) (fun ζ hζ ↦ orbitDiffCount_le (by omega) hr hm hζ)
  rw [orbit_const_factor_eq (Nat.cast_ne_zero.mpr hp.ne_zero) hv_lt _ _ _ hcard] at h1
  simpa using h1

private lemma one_sub_inv_pos_and_inv_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    0 < 1 - (p : ℝ)⁻¹ ∧ (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) ∧
      (p : ℝ) / ((p : ℝ) - 1) ≤ 5 / 4 := by
  have hp_ge5 : (5 : ℝ) ≤ p := by
    exact_mod_cast (show 5 ≤ p by have := (Fact.out : p.Prime).two_le; omega)
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  refine ⟨by rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr (by linarith),
    by field_simp [hp_ne], by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩

/-- Exact fourth-moment counting-sum estimate for $p \equiv 1 \pmod 4$. -/
theorem sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_one_sum {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      2 * ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 * (p : ℝ) ^ (-(r : ℤ) + 3 * (vecPadicVal p r m : ℤ)) *
        (∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2) ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hpos, hinv, _⟩ := one_sub_inv_pos_and_inv_eq hp4
  have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm
  have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (r - vecPadicVal p r m) :=
    one_le_pow₀ (by exact_mod_cast hp.one_le)
  have hnum : 1 + ((p ^ (r - vecPadicVal p r m) : ℕ) : ℝ) ≤
      (2 : ℝ) * (p : ℝ) ^ (r - vecPadicVal p r m) := by push_cast; linarith
  have h1 := sum_norm_orbitSurfaceExt_pow_four_le_sum_scaled f
    (fun ζ hζ ↦ orbitDiffCount_le (by omega) hr hm hζ)
    hpos (card_so2Orbit_of_mod_four_eq_one_real hp4 hr hm) hnum
  have hexp : (2 * (r : ℤ) + ((r - vecPadicVal p r m : ℕ) : ℤ)) -
      4 * ((r - vecPadicVal p r m : ℕ) : ℤ) = -(r : ℤ) + 3 * (vecPadicVal p r m : ℤ) := by omega
  rwa [hinv, hexp] at h1

private lemma sqrt_mul_ratio_sq_le_three {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc3 : c ≤ 3) :
    Real.sqrt c * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 ≤ 3 := by
  obtain ⟨hpos, hinv, hrat⟩ := one_sub_inv_pos_and_inv_eq hp4
  have hrat0 : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := hinv ▸ inv_nonneg.mpr hpos.le
  have hsq : (Real.sqrt c * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) ^ 2 ≤ 3 ^ 2 := by
    calc (Real.sqrt c * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) ^ 2
        = c * ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 := by rw [mul_pow, Real.sq_sqrt hc0, ← pow_mul]
      _ ≤ 3 * (5 / 4 : ℝ) ^ 4 := by gcongr
      _ ≤ 3 ^ 2 := by norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

private lemma sqrt_mul_ratio_pow_four_eq {p : ℕ} (c : ℝ) (hc0 : 0 ≤ c) :
    Real.sqrt (c * ((p : ℝ) / ((p : ℝ) - 1)) ^ 4) =
      Real.sqrt c * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
  rw [Real.sqrt_mul hc0, show ((p : ℝ) / ((p : ℝ) - 1)) ^ 4 =
    (((p : ℝ) / ((p : ℝ) - 1)) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]

/-- Square-root counting-sum $L^2$--$L^4$ extension estimate for $p \equiv 1 \pmod 4$. -/
theorem sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_one {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    Real.sqrt (∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4) ≤
      Real.sqrt 2 * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 *
        (p : ℝ) ^ (-((r : ℝ) - 3 * (vecPadicVal p r m : ℝ)) / 2) *
        ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 := by
  obtain ⟨hpos, hinv, _⟩ := one_sub_inv_pos_and_inv_eq hp4
  have hrat0 : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := hinv ▸ inv_nonneg.mpr hpos.le
  have h := sqrt_sum_of_zpow_bound (mul_nonneg (by norm_num) (pow_nonneg hrat0 4)) _ _
    (by push_cast; ring : ((-(r : ℤ) + 3 * (vecPadicVal p r m : ℤ) : ℤ) : ℝ) / 2 =
      -((r : ℝ) - 3 * (vecPadicVal p r m : ℝ)) / 2)
    (sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_one_sum hp4 hr hm f)
  rwa [sqrt_mul_ratio_pow_four_eq 2 (by norm_num)] at h

/-- Uniform constant-$3$ square-root counting-sum $L^2$--$L^4$ extension estimate for
$p \equiv 1 \pmod 4$. -/
theorem sqrt_sum_norm_orbitSurfaceExt_pow_four_le_three_of_mod_four_eq_one {p r : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 1) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    Real.sqrt (∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4) ≤
      3 * (p : ℝ) ^ (-((r : ℝ) - 3 * (vecPadicVal p r m : ℝ)) / 2) *
        ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 := by
  have h := sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_mod_four_eq_one hp4 hr hm f
  refine h.trans ?_; gcongr; exact sqrt_mul_ratio_sq_le_three hp4 (by norm_num) (by norm_num)

/-- Improved fourth-moment $L^2$--$L^4$ extension estimate for non-isotropic orbits with
$p \equiv 1 \pmod 4$ ( (c)). -/
theorem sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm_of_mod_four_eq_one {p r : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 1) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (hsq : IsUnit (sqNorm (primPart p r m))) (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    ∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4 ≤
      (3 * (p : ℝ) ^ (r + vecPadicVal p r m + 1) / ((p : ℝ) - 1) ^ 2) *
        orbitL2Norm p r m f ^ 4 :=
  sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm_card (by omega) hr hm hsq f ((p : ℝ) - 1)
    (by rw [card_so2Orbit_of_mod_four_eq_one hp4 hr hm, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Fact.out : p.Prime).one_le, Nat.cast_one])

/-- Improved square-root counting-sum $L^2$--$L^4$ extension estimate for non-isotropic orbits
with $p \equiv 1 \pmod 4$. -/
theorem sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm_of_mod_four_eq_one
    {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)}
    (hm : m ≠ 0) (hsq : IsUnit (sqNorm (primPart p r m)))
    (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    Real.sqrt (∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4) ≤
      Real.sqrt 3 * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 *
        (p : ℝ) ^ (-((r : ℝ) - 3 * (vecPadicVal p r m : ℝ) + 1) / 2) *
        ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hpos, hinv, _⟩ := one_sub_inv_pos_and_inv_eq hp4
  have hrat0 : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) := hinv ▸ inv_nonneg.mpr hpos.le
  have hv_lt : vecPadicVal p r m < r := vecPadicVal_lt_of_ne_zero hm
  have h1_le : (1 : ℝ) ≤ (p : ℝ) ^ (r - vecPadicVal p r m - 1) :=
    one_le_pow₀ (by exact_mod_cast hp.one_le)
  have hnum : 1 + ((2 * p ^ (r - vecPadicVal p r m - 1) : ℕ) : ℝ) ≤
      (3 : ℝ) * (p : ℝ) ^ (r - vecPadicVal p r m - 1) := by push_cast; linarith
  have h1 := sum_norm_orbitSurfaceExt_pow_four_le_sum_scaled f
    (fun ζ hζ ↦ orbitDiffCount_le_two_mul_of_isUnit_sqNorm (by omega) hr hm hζ hsq)
    hpos (card_so2Orbit_of_mod_four_eq_one_real hp4 hr hm) hnum
  have hexp : (2 * (r : ℤ) + ((r - vecPadicVal p r m - 1 : ℕ) : ℤ)) -
      4 * ((r - vecPadicVal p r m : ℕ) : ℤ) = -(r : ℤ) + 3 * (vecPadicVal p r m : ℤ) - 1 := by
    omega
  rw [hinv, hexp] at h1
  have h := sqrt_sum_of_zpow_bound (mul_nonneg (by norm_num) (pow_nonneg hrat0 4)) _ _
    (by push_cast; ring : ((-(r : ℤ) + 3 * (vecPadicVal p r m : ℤ) - 1 : ℤ) : ℝ) / 2 =
      -((r : ℝ) - 3 * (vecPadicVal p r m : ℝ) + 1) / 2) h1
  rwa [sqrt_mul_ratio_pow_four_eq 3 (by norm_num)] at h

/-- Uniform constant-$3$ square-root counting-sum $L^2$--$L^4$ extension estimate for
non-isotropic orbits with $p \equiv 1 \pmod 4$. -/
theorem sqrt_sum_norm_orbitSurfaceExt_pow_four_le_three_of_isUnit_sqNorm {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) {m : Fin 2 → ZMod (p ^ r)} (hm : m ≠ 0)
    (hsq : IsUnit (sqNorm (primPart p r m))) (f : (Fin 2 → ZMod (p ^ r)) → ℂ) :
    Real.sqrt (∑ y : Fin 2 → ZMod (p ^ r), ‖orbitSurfaceExt p r m f y‖ ^ 4) ≤
      3 * (p : ℝ) ^ (-((r : ℝ) - 3 * (vecPadicVal p r m : ℝ) + 1) / 2) *
        ∑ x ∈ so2Orbit p r m, ‖f x‖ ^ 2 := by
  have h := sqrt_sum_norm_orbitSurfaceExt_pow_four_le_of_isUnit_sqNorm_of_mod_four_eq_one
    hp4 hr hm hsq f
  refine h.trans ?_; gcongr; exact sqrt_mul_ratio_sq_le_three hp4 (by norm_num) le_rfl

end ExtensionEstimates

section SharpnessWitnesses

private lemma so2Orbit_isotropic_eq_image_unitFinset {p r : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) (hr : 1 ≤ r) (i : ZMod (p ^ r)) (hi : i ^ 2 = -1) :
    so2Orbit p r ![1, i] = (unitFinset (p ^ r)).image (fun u ↦ u • ![1, i]) ∧
      #(so2Orbit p r ![1, i]) = p ^ (r - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out; let m : Fin 2 → ZMod (p ^ r) := ![1, i]
  have h1_lt : 1 < p ^ r := one_lt_pow₀ hp.one_lt (by omega)
  have hm0 : m ≠ 0 := by
    have : Nontrivial (ZMod (p ^ r)) := ZMod.nontrivial_iff.mpr h1_lt.ne'
    exact fun h ↦ one_ne_zero (congrFun h 0)
  have hv : vecPadicVal p r m = 0 := by
    refine (vecPadicVal_eq_zero_iff hr m).mpr ⟨0, ?_⟩
    have hval1 : (1 : ZMod (p ^ r)).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt h1_lt]
    simpa [m, hval1] using Nat.not_dvd_of_pos_of_lt Nat.one_pos hp.one_lt
  have hcard_orb : #(so2Orbit p r m) = p ^ (r - 1) * (p - 1) := by
    have hc := card_so2Orbit_of_mod_four_eq_one hp4 hr hm0; rwa [hv, Nat.sub_zero] at hc
  have hsub : so2Orbit p r m ⊆ (unitFinset (p ^ r)).image (fun u ↦ u • m) := by
    intro x hx; obtain ⟨g, rfl⟩ := mem_so2Orbit_iff.mp hx
    let a := g.val 0 0; let b := g.val 1 0
    obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.prop
    have hab : a ^ 2 + b ^ 2 = 1 := by simpa [a, b, h01] using hsq
    have hmul : g.val *ᵥ m = (a - i * b) • m := by
      have hg01 : g.val 0 1 = -b := by simpa [b] using h01
      have hg11 : g.val 1 1 = a := by simpa [a] using h00.symm
      ext k; fin_cases k
      · simp only [m, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change a * 1 + g.val 0 1 * i = (a - i * b) * 1; rw [hg01]; ring
      · simp only [m, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        change b * 1 + g.val 1 1 * i = (a - i * b) * i; rw [hg11]
        calc b * 1 + a * i = i * a - (-1) * b := by ring
          _ = i * a - i ^ 2 * b := by rw [hi]
          _ = (a - i * b) * i := by ring
    have hunit : IsUnit (a - i * b) := IsUnit.of_mul_eq_one (a + i * b) (by
      calc (a - i * b) * (a + i * b) = a ^ 2 - i ^ 2 * b ^ 2 := by ring
        _ = a ^ 2 - (-1) * b ^ 2 := by rw [hi]
        _ = a ^ 2 + b ^ 2 := by ring
        _ = 1 := hab)
    rw [hmul]; exact Finset.mem_image_of_mem _ (mem_unitFinset.mpr hunit)
  have hcard_img : #((unitFinset (p ^ r)).image (fun u ↦ u • m)) = p ^ (r - 1) * (p - 1) := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa [m] using congrFun h 0),
      card_unitFinset, Nat.totient_prime_pow hp hr]
  exact ⟨Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_orb]), hcard_orb⟩

private lemma orbitDiffCount_isotropic_eq_card {p r : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hr : 1 ≤ r) (i : ZMod (p ^ r)) (hi : i ^ 2 = -1) :
    orbitDiffCount p r ![1, i] ((p : ZMod (p ^ r)) • ![1, i]) = p ^ (r - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out; let m : Fin 2 → ZMod (p ^ r) := ![1, i]
  obtain ⟨horb, hcard⟩ := so2Orbit_isotropic_eq_image_unitFinset hp4 hr i hi
  rw [orbitDiffCount_eq_card_filter]
  have hf : ((so2Orbit p r m).filter fun x ↦ x - (p : ZMod (p ^ r)) • m ∈ so2Orbit p r m) =
      so2Orbit p r m := by
    rw [Finset.filter_eq_self]; intro x hx; rw [horb, Finset.mem_image] at hx ⊢
    rcases hx with ⟨u, hu, rfl⟩
    refine ⟨u - p, mem_unitFinset.mpr ?_, by rw [sub_smul]⟩
    rw [isUnit_iff_castHom_prime_pow hp hr, map_sub, map_natCast, ZMod.natCast_self, sub_zero,
      ← isUnit_iff_castHom_prime_pow hp hr]
    exact mem_unitFinset.mp hu
  rw [hf, hcard]

private theorem orbitDiffCount_mod_three_sharp_witness :
    let m : Fin 2 → ZMod (3 ^ 2) := ![1, 0]
    let z : Fin 2 → ZMod (3 ^ 2) := ![3, 0]
    orbitDiffCount 3 2 m z = 6 := by
  intro m z
  have hsq : IsUnit (sqNorm m) := by rw [sqNorm_apply]; simp [m]
  have horb : so2Orbit 3 2 m = circleFinset 3 2 1 := by
    rw [so2Orbit_eq_circleFinset_of_isUnit_sqNorm hsq]
    have hm1 : sqNorm m = 1 := by rw [sqNorm_apply]; simp [m]
    rw [hm1]
  rw [orbitDiffCount_eq_card_filter, horb]
  have ha_mem : ∀ a : ZMod (3 ^ 2), 6 * a = 0 → a = 0 ∨ a = 3 ∨ a = 6 := by decide
  have hb_mem : ∀ b : ZMod (3 ^ 2), b ^ 2 = 1 → b = 1 ∨ b = 8 := by decide
  have hcard : ((circleFinset 3 2 1).filter fun x ↦ x - z ∈ circleFinset 3 2 1).card =
      ((Finset.univ : Finset (Fin 3 × Fin 2))).card := by
    refine (Finset.card_bij
      (fun ab _ ↦ ![(3 : ZMod (3 ^ 2)) * ab.1.val, if ab.2 = 0 then 1 else 8])
      (fun ab _ ↦ by
        rcases ab with ⟨a, b⟩
        rw [Finset.mem_filter, mem_circleFinset_iff, mem_circleFinset_iff, sqNorm_apply,
          sqNorm_apply]
        have ha2 : ((3 : ZMod (3 ^ 2)) * a.val) ^ 2 = 0 := by fin_cases a <;> decide
        have ha3 : ((3 : ZMod (3 ^ 2)) * a.val - 3) ^ 2 = 0 := by fin_cases a <;> decide
        have hb2 : (if b = 0 then (1 : ZMod (3 ^ 2)) else 8) ^ 2 = 1 := by fin_cases b <;> decide
        rw [show (![(3 : ZMod (3 ^ 2)) * a.val, if b = 0 then 1 else 8] - z) 0 =
              (3 : ZMod (3 ^ 2)) * a.val - 3 from rfl,
            show (![(3 : ZMod (3 ^ 2)) * a.val, if b = 0 then 1 else 8] - z) 1 =
              if b = 0 then 1 else 8 from sub_zero _]
        exact ⟨by simp [ha2, hb2], by simp [ha3, hb2]⟩)
      (fun ab₁ _ ab₂ _ heq ↦ by
        rcases ab₁ with ⟨a₁, b₁⟩; rcases ab₂ with ⟨a₂, b₂⟩
        have h0 := congrFun heq 0; have h1 := congrFun heq 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hval : 3 * a₁.val = 3 * a₂.val := by
          have hv := congrArg ZMod.val h0
          have hc : ∀ a : Fin 3, (3 : ZMod (3 ^ 2)) * a.val = ((3 * a.val : ℕ) : ZMod (3 ^ 2)) :=
            fun a ↦ by push_cast; rfl
          rwa [hc a₁, hc a₂, ZMod.val_natCast_of_lt (by have := a₁.isLt; omega),
            ZMod.val_natCast_of_lt (by have := a₂.isLt; omega)] at hv
        have hsnd : b₁ = b₂ := by
          fin_cases b₁ <;> fin_cases b₂
          · rfl
          · exfalso; exact (by decide : (1 : ZMod (3 ^ 2)) ≠ 8) (by simpa using h1)
          · exfalso; exact (by decide : (8 : ZMod (3 ^ 2)) ≠ 1) (by simpa using h1)
          · rfl
        exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide) hval)) hsnd)
      (fun x hx ↦ by
        rw [Finset.mem_filter, mem_circleFinset_iff, mem_circleFinset_iff, sqNorm_apply,
          sqNorm_apply] at hx
        rw [show (x - z) 0 = x 0 - 3 from rfl, show (x - z) 1 = x 1 from sub_zero _] at hx
        have h9 : (9 : ZMod (3 ^ 2)) = 0 := by decide
        have h6 : 6 * x 0 = 0 := by linear_combination hx.1 - hx.2 + h9
        have ha_sq : x 0 ^ 2 = 0 := by rcases ha_mem (x 0) h6 with h | h | h <;> rw [h] <;> decide
        have hb_sq : x 1 ^ 2 = 1 := by simpa [ha_sq] using hx.1
        obtain ⟨i, hi⟩ : ∃ i : Fin 3, (3 : ZMod (3 ^ 2)) * i.val = x 0 := by
          rcases ha_mem (x 0) h6 with h | h | h
          · exact ⟨0, by simp [h]⟩
          · exact ⟨1, by simp [h]⟩
          · exact ⟨2, by rw [h]; decide⟩
        obtain ⟨j, hj⟩ : ∃ j : Fin 2, (if j = 0 then (1 : ZMod (3 ^ 2)) else 8) = x 1 := by
          rcases hb_mem (x 1) hb_sq with h | h
          · exact ⟨0, by simp [h]⟩
          · exact ⟨1, by simp [h]⟩
        exact ⟨(i, j), Finset.mem_univ _, by ext k; fin_cases k <;> assumption⟩)).symm
  rw [hcard]; decide

private theorem orbitDiffCount_mod_five_isotropic_sharp_witness :
    let m : Fin 2 → ZMod (5 ^ 2) := ![1, 7]
    let z : Fin 2 → ZMod (5 ^ 2) := ![5, 10]
    orbitDiffCount 5 2 m z = 20 := by
  intro m z
  have hp5 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hz : z = ((5 : ℕ) : ZMod (5 ^ 2)) • m := by
    ext i; fin_cases i
    · simp [z, m]
    · change (10 : ZMod (5 ^ 2)) = 5 * 7; decide
  rw [hz]
  simpa [m] using
    @orbitDiffCount_isotropic_eq_card 5 2 hp5 (by decide) (by decide) 7 (by decide)

end SharpnessWitnesses

end PaperLib.ZMod

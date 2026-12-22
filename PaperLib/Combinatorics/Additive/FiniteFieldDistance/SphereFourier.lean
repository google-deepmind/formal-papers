module

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import Mathlib.NumberTheory.GaussSum

import PaperLib.Combinatorics.PlanarDistance.Fourier
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Sphere Fourier Deviation, Unconditional `L²` Variance, and Quotient Lower Bounds

This module develops higher-dimensional discrete Fourier analysis of finite-field spheres and
distance-pair counts on `Fin d → F` over a finite field `F` of odd characteristic:

1. **Exact sphere Fourier deviation (`sphereFourierDeviation`)**:
   expresses `vecFourier e (sphereIndicator d t) m` as the main term `|F|⁻¹ · δ₀(m)` plus
   `sphereFourierDeviation d e t m`, extending the `d = 2` Gauss–Kloosterman identity to arbitrary
   dimension `d : ℕ` with quadratic-character twist `χ(-s) ^ d` and Gauss-sum factor `G ^ d`.
2. **Distance-count Fourier representation, 1D Plancherel, and unconditional `L²` variance**:
   proves the Fourier identity for `distCount t U V`, exact radial Parseval identity
   `∑ t, ‖sphereFourierDeviation d e t m‖ ^ 2 = (|F| - 1) / |F| ^ (d + 1)`, and the
   unconditional variance bound
   `∑ t, (distCount t U V - |U| |V| / |F|) ^ 2 ≤ ((|F| - 1) / |F|) * |F| ^ d * |U| |V|`.
3. **Odd-dimensional (`d = 2k + 1`) zero-distance estimate and IKR quotient bound**:
   evaluates `sphereFourierDeviation (2 * k + 1) e 0 m` in closed form, proving
   `|distCount 0 E E - |E|² / |F|| ≤ |F|^k |E|` and the Iosevich–Koh–Rakhmonov quotient lower
   bound `∑_{t ≠ 0} distCount (r * t) E E * distCount t E E ≥ (2 / 363) |E|⁴ / |F|` for
   `|E| ≥ (11 / 6) |F|^(k + 1)` and `r ≠ 0`.
4. **Even-dimensional (`d = 2k`, `1 ≤ k`) spectral decomposition and IKR quotient bound**:
   defines `sphereSpectralMass e E j`, proves the exact zero-distance formula
   `distCount 0 E E = |E|² / |F| + χ(-1)^k (α - β)` with
   `α = |F|^(3k) * sphereSpectralMass e E 0` and `β = |F|^(k - 1) * |E|`, the all-`t` lower
   bound `≥ |E|⁴ / |F| - |F|^(2k - 1) |E|² + α²`, and the IKR quotient lower bound
   `≥ (5 / 48) |E|⁴ / |F|` for `|E| ≥ 4 |F|^k` and `r ≠ 0`.
5. **Concrete witnesses and sharpness**:
   verifies positive quotient sums on proper subsets of `(ZMod 3)^3` and `(ZMod 5)^2`,
   plus a characteristic-`2` sharpness witness in `(ZMod 2)^5`.

## Main declarations

- `PaperLib.FiniteFieldDistance.sphereFourierDeviation`,
  `PaperLib.FiniteFieldDistance.sphereFourierDeviation_def`,
  `PaperLib.FiniteFieldDistance.vecFourier_sphereIndicator_eq_add_sphereFourierDeviation`.
- `PaperLib.FiniteFieldDistance.distCount_eq_fourier_sum`,
  `PaperLib.FiniteFieldDistance.distCount_sub_eq_fourier_sum`,
  `PaperLib.FiniteFieldDistance.sum_norm_sphereFourierDeviation_sq_eq`,
  `PaperLib.FiniteFieldDistance.sum_distCount_sub_sq_le`.
- `PaperLib.FiniteFieldDistance.sphereFourierDeviation_zero_odd`,
  `PaperLib.FiniteFieldDistance.norm_sphereFourierDeviation_zero_odd_le`,
  `PaperLib.FiniteFieldDistance.abs_distCount_zero_sub_le_odd`,
  `PaperLib.FiniteFieldDistance.sum_ne_zero_distCount_mul_odd_ge`.
- `PaperLib.FiniteFieldDistance.sphereSpectralMass`,
  `PaperLib.FiniteFieldDistance.sphereSpectralMass_def`,
  `PaperLib.FiniteFieldDistance.sphereSpectralMass_nonneg`,
  `PaperLib.FiniteFieldDistance.sum_sphereSpectralMass_eq`,
  `PaperLib.FiniteFieldDistance.sphereSpectralMass_le_card_div`,
  `PaperLib.FiniteFieldDistance.distCount_zero_eq_even`,
  `PaperLib.FiniteFieldDistance.sum_distCount_mul_even_ge`,
  `PaperLib.FiniteFieldDistance.sum_ne_zero_distCount_mul_even_ge`.
- `PaperLib.FiniteFieldDistance.pos_sum_ne_zero_distCount_mul_zmod_three`,
  `PaperLib.FiniteFieldDistance.pos_sum_ne_zero_distCount_mul_zmod_five`,
  `PaperLib.FiniteFieldDistance.sum_ne_zero_distCount_mul_zmod_two_eq_zero`.

## References

* Will Burstein, *Group Action Approaches in Erdos Quotient Set Problem*, arXiv:2402.17141
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FiniteFieldDistance

/-! ### Sphere Fourier deviation and Gauss-sum factorization -/

section SphereDeviation

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The non-main-term Fourier deviation of the `d`-dimensional sphere indicator
`sphereIndicator d t` relative to an additive character `e : AddChar F ℂ`. -/
@[expose]
noncomputable def sphereFourierDeviation (d : ℕ) (e : AddChar F ℂ) (t : F)
    (m : Fin d → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ *
    (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) ^ d *
    ∑ s ∈ Finset.univ.erase (0 : F),
      ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * e (t * s + quadNormSq m / (4 * s))

theorem sphereFourierDeviation_def (d : ℕ) (e : AddChar F ℂ) (t : F) (m : Fin d → F) :
    sphereFourierDeviation d e t m =
      ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ *
        (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) ^ d *
        ∑ s ∈ Finset.univ.erase (0 : F),
          ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * e (t * s + quadNormSq m / (4 * s)) := rfl

omit [Fintype F] [DecidableEq F] in
private lemma four_ne_zero (hF : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2

omit [DecidableEq F] in
private lemma three_le_card (hF : ringChar F ≠ 2) : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  exact_mod_cast (by omega : 3 ≤ Fintype.card F)

private lemma norm_quadGaussSum_sq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    ‖gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e‖ ^ 2 =
      (Fintype.card F : ℝ) := by
  have hχ : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  rw [TauCeti.norm_gaussSum hχ he, Real.sq_sqrt (Nat.cast_nonneg _)]

private lemma quadGaussSum_sq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ 2 =
      ((quadraticChar F (-1) : ℤ) : ℂ) * (Fintype.card F : ℂ) := by
  have hχ₁ : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  have hχ₂ : ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)).IsQuadratic :=
    (quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)
  simpa [MulChar.ringHomComp_apply] using gaussSum_sq hχ₁ hχ₂ he

private lemma quadraticChar_inv {x : F} (hx : x ≠ 0) :
    quadraticChar F x⁻¹ = quadraticChar F x := by
  rw [← one_mul (quadraticChar F x⁻¹), ← quadraticChar_sq_one' hx, ← map_mul, pow_two,
    mul_assoc, mul_inv_cancel₀ hx, mul_one]

private def invFourMulEquiv (hF : ringChar F ≠ 2) : F ≃ F where
  toFun x := (4 * x)⁻¹
  invFun u := (4 * u)⁻¹
  left_inv x := by
    dsimp only
    have h4 : (4 : F) ≠ 0 := four_ne_zero hF
    rw [mul_inv_rev, inv_inv, mul_comm (4 : F) x, mul_assoc, mul_inv_cancel₀ h4, mul_one]
  right_inv u := by
    dsimp only
    have h4 : (4 : F) ≠ 0 := four_ne_zero hF
    rw [mul_inv_rev, inv_inv, mul_comm (4 : F) u, mul_assoc, mul_inv_cancel₀ h4, mul_one]

omit [Fintype F] [DecidableEq F] in
private lemma invFourMulEquiv_zero (hF : ringChar F ≠ 2) : invFourMulEquiv hF 0 = 0 := by
  simp [invFourMulEquiv]

private lemma sum_erase_zero_equiv {M : Type*} [AddCommGroup M] (φ : F ≃ F)
    (hφ : φ 0 = 0) (g : F → M) :
    ∑ s ∈ Finset.univ.erase (0 : F), g (φ s) = ∑ u ∈ Finset.univ.erase (0 : F), g u := by
  have h1 : g (φ 0) + ∑ s ∈ Finset.univ.erase (0 : F), g (φ s) = ∑ s : F, g (φ s) :=
    Finset.add_sum_erase (Finset.univ : Finset F) (fun s ↦ g (φ s)) (Finset.mem_univ 0)
  have h2 : g 0 + ∑ u ∈ Finset.univ.erase (0 : F), g u = ∑ u : F, g u :=
    Finset.add_sum_erase (Finset.univ : Finset F) g (Finset.mem_univ 0)
  rw [hφ, φ.sum_comp g] at h1
  exact add_left_cancel (h1.trans h2.symm)

private lemma sum_addChar_neg_mul_quadNormSq_sub_dotProduct (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) {s : F} (hs : s ≠ 0) :
    ∀ (d : ℕ) (m : Fin d → F),
      ∑ x : Fin d → F, e (-(s * quadNormSq x) - x ⬝ᵥ m) =
        (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) ^ d *
          ((quadraticChar F (-s) : ℤ) : ℂ) ^ d *
          e (quadNormSq m / (4 * s))
  | 0, m => by
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    simp
  | d + 1, m => by
    have h4 : (4 : F) ≠ 0 := four_ne_zero hF
    have hfac : ∑ x : Fin (d + 1) → F, e (-(s * quadNormSq x) - x ⬝ᵥ m) =
        (∑ a : F, e ((-s) * a ^ 2 + (-m 0) * a)) *
          (∑ y : Fin d → F, e (-(s * quadNormSq y) - y ⬝ᵥ Fin.tail m)) := by
      rw [← (Fin.consEquiv (fun _ ↦ F)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      have hdot : (Fin.cons a y : Fin (d + 1) → F) ⬝ᵥ m = a * m 0 + y ⬝ᵥ Fin.tail m := by
        simp [dotProduct, Fin.sum_univ_succ, Fin.tail]
      rw [Fin.consEquiv_apply, quadNormSq_cons, hdot, ← e.map_add_eq_mul]
      congr 1
      ring
    rw [hfac, PlanarDistance.sum_addChar_mul_sq_add_mul_eq_gaussSum hF he (neg_ne_zero.mpr hs)
        (-m 0),
      sum_addChar_neg_mul_quadNormSq_sub_dotProduct hF he hs d (Fin.tail m)]
    have hphase : e (-(-m 0) ^ 2 / (4 * -s)) * e (quadNormSq (Fin.tail m) / (4 * s)) =
        e (quadNormSq m / (4 * s)) := by
      rw [← e.map_add_eq_mul]
      congr 1
      rw [quadNormSq_succ m]
      field_simp [hs, h4]
    calc (e (-(-m 0) ^ 2 / (4 * -s)) * ((quadraticChar F (-s) : ℤ) : ℂ) *
            gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) *
          (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ d *
            ((quadraticChar F (-s) : ℤ) : ℂ) ^ d *
            e (quadNormSq (Fin.tail m) / (4 * s)))
        = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ (d + 1) *
            ((quadraticChar F (-s) : ℤ) : ℂ) ^ (d + 1) *
            (e (-(-m 0) ^ 2 / (4 * -s)) * e (quadNormSq (Fin.tail m) / (4 * s))) := by
          rw [pow_succ', pow_succ']
          ring
      _ = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ (d + 1) *
            ((quadraticChar F (-s) : ℤ) : ℂ) ^ (d + 1) * e (quadNormSq m / (4 * s)) := by
          rw [hphase]

/-- **Sphere Fourier identity**: over a finite field of odd characteristic, for a primitive
additive character `e : AddChar F ℂ`,
`vecFourier e (sphereIndicator d t) m = (if m = 0 then |F|⁻¹ else 0) + dev`,
where `dev = sphereFourierDeviation d e t m`. -/
theorem vecFourier_sphereIndicator_eq_add_sphereFourierDeviation (hF : ringChar F ≠ 2)
    {e : AddChar F ℂ} (he : e.IsPrimitive) (d : ℕ) (t : F) (m : Fin d → F) :
    vecFourier e (sphereIndicator d t) m =
      (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) + sphereFourierDeviation d e t m := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hind (x : Fin d → F) :
      sphereIndicator d t x = (Fintype.card F : ℂ)⁻¹ * ∑ s : F, e (s * (t - quadNormSq x)) := by
    rw [sphereIndicator_eq_ite, AddChar.sum_mulShift (t - quadNormSq x) he]
    by_cases hx : quadNormSq x = t
    · simp [hx, hq]
    · simp [hx, sub_ne_zero.mpr (Ne.symm hx)]
  rw [vecFourier_def]
  simp_rw [hind]
  have hswap :
      ((Fintype.card F : ℂ) ^ d)⁻¹ *
          ∑ x : Fin d → F, ((Fintype.card F : ℂ)⁻¹ * ∑ s : F, e (s * (t - quadNormSq x))) *
            e (-(x ⬝ᵥ m)) =
        ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ *
          ∑ s : F, e (t * s) * ∑ x : Fin d → F, e (-(s * quadNormSq x) - x ⬝ᵥ m) := by
    have hterm (x : Fin d → F) :
        ((Fintype.card F : ℂ)⁻¹ * ∑ s : F, e (s * (t - quadNormSq x))) * e (-(x ⬝ᵥ m)) =
          (Fintype.card F : ℂ)⁻¹ *
            ∑ s : F, e (t * s) * e (-(s * quadNormSq x) - x ⬝ᵥ m) := by
      rw [mul_assoc]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← e.map_add_eq_mul, ← e.map_add_eq_mul,
        show s * (t - quadNormSq x) + -(x ⬝ᵥ m) = t * s + (-(s * quadNormSq x) - x ⬝ᵥ m) by
          ring]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc, ← mul_inv, pow_succ]
  rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), mul_add]
  congr 1
  · have hzero : ∑ x : Fin d → F, e (-(0 * quadNormSq x) - x ⬝ᵥ m) =
        if m = 0 then (Fintype.card F : ℂ) ^ d else 0 := by
      have hre : ∑ x : Fin d → F, e (-(0 * quadNormSq x) - x ⬝ᵥ m) =
          ∑ x : Fin d → F, e (x ⬝ᵥ (-m)) :=
        Finset.sum_congr rfl fun x _ ↦ by simp [dotProduct_neg]
      rw [hre, sum_addChar_dotProduct_eq_ite he (-m)]
      simp
    simp only [mul_zero, e.map_zero_eq_one, one_mul, hzero]
    split_ifs with hm
    · rw [pow_succ', mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hq), mul_one]
    · simp
  · rw [sphereFourierDeviation_def]
    have hsum_nz :
        ∑ s ∈ Finset.univ.erase (0 : F),
            e (t * s) * ∑ x : Fin d → F, e (-(s * quadNormSq x) - x ⬝ᵥ m) =
          (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) ^ d *
            ∑ s ∈ Finset.univ.erase (0 : F),
              ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * e (t * s + quadNormSq m / (4 * s)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      rw [sum_addChar_neg_mul_quadNormSq_sub_dotProduct hF he hs0 d m]
      calc e (t * s) * (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ d *
              ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * e (quadNormSq m / (4 * s)))
          = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ d *
              (((quadraticChar F (-s) : ℤ) : ℂ) ^ d *
                (e (t * s) * e (quadNormSq m / (4 * s)))) := by ring
        _ = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ d *
              (((quadraticChar F (-s) : ℤ) : ℂ) ^ d * e (t * s + quadNormSq m / (4 * s))) := by
            rw [← e.map_add_eq_mul]
    rw [hsum_nz, mul_assoc]

end SphereDeviation

/-! ### Distance-count Fourier representation, 1D Plancherel, and unconditional `L²` bound -/

section DistanceL2

/-- Fourier representation of bipartite distance counts `distCount t U V` over any finite
commutative ring `F` with a primitive additive character `e : AddChar F ℂ`. -/
theorem distCount_eq_fourier_sum {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (d : ℕ) (t : F) (U V : Finset (Fin d → F)) :
    (distCount t U V : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F,
          vecFourier e (finsetIndicator U) (-m) *
            vecFourier e (finsetIndicator V) m *
            vecFourier e (sphereIndicator d t) m := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqd : ((Fintype.card F : ℂ) ^ d) ≠ 0 := pow_ne_zero d hq
  rw [← sum_sphereIndicator_sub_eq_distCount]
  have hU_ind (g : (Fin d → F) → ℂ) (S : Finset (Fin d → F)) :
      ∑ x ∈ S, g x = ∑ x : Fin d → F, finsetIndicator S x * g x := by
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (fun x _ hx ↦ by simp [finsetIndicator_apply, hx])]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [finsetIndicator_apply, hx]
  have hsum_all :
      ∑ x ∈ U, ∑ y ∈ V, sphereIndicator d t (x - y) =
        ∑ x : Fin d → F, ∑ y : Fin d → F,
          finsetIndicator U x * finsetIndicator V y * sphereIndicator d t (x - y) := by
    rw [hU_ind _ U]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hU_ind _ V, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsum_all]
  have hinv (x y : Fin d → F) :
      sphereIndicator d t (x - y) =
        ∑ m : Fin d → F, e (m ⬝ᵥ (x - y)) * vecFourier e (sphereIndicator d t) m :=
    (vecFourier_inversion he (sphereIndicator d t) (x - y)).symm
  simp_rw [hinv]
  have hterm (x y m : Fin d → F) :
      finsetIndicator U x * finsetIndicator V y *
          (e (m ⬝ᵥ (x - y)) * vecFourier e (sphereIndicator d t) m) =
        (finsetIndicator U x * e (-(x ⬝ᵥ (-m)))) *
          (finsetIndicator V y * e (-(y ⬝ᵥ m))) * vecFourier e (sphereIndicator d t) m := by
    rw [dotProduct_sub, sub_eq_add_neg, e.map_add_eq_mul, dotProduct_neg, neg_neg,
      dotProduct_comm m x, dotProduct_comm m y]
    ring
  calc ∑ x : Fin d → F, ∑ y : Fin d → F,
          finsetIndicator U x * finsetIndicator V y *
            ∑ m : Fin d → F, e (m ⬝ᵥ (x - y)) * vecFourier e (sphereIndicator d t) m
      = ∑ x : Fin d → F, ∑ y : Fin d → F, ∑ m : Fin d → F,
          (finsetIndicator U x * e (-(x ⬝ᵥ (-m)))) *
            (finsetIndicator V y * e (-(y ⬝ᵥ m))) * vecFourier e (sphereIndicator d t) m := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ hterm x y m
    _ = ∑ m : Fin d → F,
          (∑ x : Fin d → F, finsetIndicator U x * e (-(x ⬝ᵥ (-m)))) *
            (∑ y : Fin d → F, finsetIndicator V y * e (-(y ⬝ᵥ m))) *
            vecFourier e (sphereIndicator d t) m := by
        have hinner (x : Fin d → F) :
            ∑ y : Fin d → F, ∑ m : Fin d → F,
                (finsetIndicator U x * e (-(x ⬝ᵥ (-m)))) *
                  (finsetIndicator V y * e (-(y ⬝ᵥ m))) * vecFourier e (sphereIndicator d t) m =
              ∑ m : Fin d → F, ∑ y : Fin d → F,
                (finsetIndicator U x * e (-(x ⬝ᵥ (-m)))) *
                  (finsetIndicator V y * e (-(y ⬝ᵥ m))) * vecFourier e (sphereIndicator d t) m :=
          Finset.sum_comm
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = (Fintype.card F : ℂ) ^ (2 * d) *
          ∑ m : Fin d → F,
            vecFourier e (finsetIndicator U) (-m) * vecFourier e (finsetIndicator V) m *
              vecFourier e (sphereIndicator d t) m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [vecFourier_def, two_mul, pow_add]
        field_simp [hqd]

section FieldPlancherel

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Fourier representation of the distance-count discrepancy `distCount t U V - |U| |V| / |F|` in
terms of `sphereFourierDeviation`. -/
theorem distCount_sub_eq_fourier_sum (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (d : ℕ) (t : F) (U V : Finset (Fin d → F)) :
    (distCount t U V : ℂ) - (U.card : ℂ) * (V.card : ℂ) / (Fintype.card F : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F,
          vecFourier e (finsetIndicator U) (-m) *
            vecFourier e (finsetIndicator V) m *
            sphereFourierDeviation d e t m := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hqd : ((Fintype.card F : ℂ) ^ d) ≠ 0 := pow_ne_zero d hq
  rw [distCount_eq_fourier_sum he d t U V]
  have hsplit :
      ∑ m : Fin d → F,
          vecFourier e (finsetIndicator U) (-m) * vecFourier e (finsetIndicator V) m *
            vecFourier e (sphereIndicator d t) m =
        ∑ m : Fin d → F,
          (vecFourier e (finsetIndicator U) (-m) * vecFourier e (finsetIndicator V) m *
            (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) +
          vecFourier e (finsetIndicator U) (-m) * vecFourier e (finsetIndicator V) m *
            sphereFourierDeviation d e t m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [vecFourier_sphereIndicator_eq_add_sphereFourierDeviation hF he d t m, mul_add]
  rw [hsplit, Finset.sum_add_distrib, mul_add]
  have hmain :
      (Fintype.card F : ℂ) ^ (2 * d) *
          ∑ m : Fin d → F,
            vecFourier e (finsetIndicator U) (-m) * vecFourier e (finsetIndicator V) m *
              (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) =
        (U.card : ℂ) * (V.card : ℂ) / (Fintype.card F : ℂ) := by
    have h0 :
        ∑ m : Fin d → F,
            vecFourier e (finsetIndicator U) (-m) * vecFourier e (finsetIndicator V) m *
              (if m = 0 then (Fintype.card F : ℂ)⁻¹ else 0) =
          vecFourier e (finsetIndicator U) 0 * vecFourier e (finsetIndicator V) 0 *
            (Fintype.card F : ℂ)⁻¹ := by
      simp [mul_ite]
    rw [h0, vecFourier_finsetIndicator_zero, vecFourier_finsetIndicator_zero, two_mul, pow_add]
    field_simp [hq, hqd]
  rw [hmain]
  ring

private lemma distCount_sub_self_eq_fourier_sum (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (d : ℕ) (t : F) (E : Finset (Fin d → F)) :
    ((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F,
          (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
            sphereFourierDeviation d e t m := by
  have h := distCount_sub_eq_fourier_sum hF he d t E E
  rw [← sq] at h
  have h' : ((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ (2 * d) *
        ∑ m : Fin d → F,
          vecFourier e (finsetIndicator E) (-m) * vecFourier e (finsetIndicator E) m *
            sphereFourierDeviation d e t m := by
    push_cast
    exact h
  rw [h']
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← star_vecFourier_finsetIndicator e E m, mul_comm (star _), RCLike.star_def, RCLike.mul_conj]
  simp

omit [DecidableEq F] in
private lemma sum_mul_addChar_linear {e : AddChar F ℂ} (he : e.IsPrimitive) (f g : F → ℂ)
    (r : F) :
    ∑ t : F, (∑ s : F, f s * e ((r * s) * t)) * (∑ s : F, g s * e (-(s * t))) =
      (Fintype.card F : ℂ) * ∑ s : F, f s * g (r * s) := by
  classical
  have hprod (t : F) :
      (∑ s₁ : F, f s₁ * e ((r * s₁) * t)) * (∑ s₂ : F, g s₂ * e (-(s₂ * t))) =
        ∑ s₁ : F, ∑ s₂ : F, (f s₁ * g s₂) * e (t * (r * s₁ - s₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hemul : e ((r * s₁) * t) * e (-(s₂ * t)) = e (t * (r * s₁ - s₂)) := by
      rw [← e.map_add_eq_mul]
      congr 1
      ring
    calc (f s₁ * e ((r * s₁) * t)) * (g s₂ * e (-(s₂ * t)))
        = (f s₁ * g s₂) * (e ((r * s₁) * t) * e (-(s₂ * t))) := by ring
      _ = (f s₁ * g s₂) * e (t * (r * s₁ - s₂)) := by rw [hemul]
  simp_rw [hprod]
  rw [Finset.sum_comm]
  have hsw (s₁ : F) :
      ∑ t : F, ∑ s₂ : F, (f s₁ * g s₂) * e (t * (r * s₁ - s₂)) =
        ∑ s₂ : F, (f s₁ * g s₂) *
          (if r * s₁ - s₂ = 0 then (Fintype.card F : ℂ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [← Finset.mul_sum]
    have hc : ∑ t : F, e (t * (r * s₁ - s₂)) =
        if r * s₁ - s₂ = 0 then (Fintype.card F : ℂ) else 0 := by
      simpa using AddChar.sum_mulShift (r * s₁ - s₂) he
    rw [hc]
  simp_rw [hsw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  simp [sub_eq_zero, mul_comm]

omit [DecidableEq F] in
private lemma sum_mul_star_addChar_eq {e : AddChar F ℂ} (he : e.IsPrimitive) (a b : F → ℂ) :
    ∑ t : F, (∑ s : F, a s * e (t * s)) * star (∑ s : F, b s * e (t * s)) =
      (Fintype.card F : ℂ) * ∑ s : F, a s * star (b s) := by
  have hstar (t : F) :
      star (∑ s : F, b s * e (t * s)) = ∑ s : F, star (b s) * e (-(s * t)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [star_mul', RCLike.star_def, ← AddChar.map_neg_eq_conj, mul_comm s t]
  have h1 (t : F) : ∑ s : F, a s * e (t * s) = ∑ s : F, a s * e ((1 * s) * t) := by
    simp only [one_mul, mul_comm t]
  simp_rw [hstar, h1]
  simpa using sum_mul_addChar_linear he a (fun s ↦ star (b s)) 1

/-- **Exact radial Parseval identity for `sphereFourierDeviation`**:
`∑ t : F, ‖sphereFourierDeviation d e t m‖ ^ 2 = (|F| - 1) / |F| ^ (d + 1)`. -/
theorem sum_norm_sphereFourierDeviation_sq_eq (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (d : ℕ) (m : Fin d → F) :
    ∑ t : F, ‖sphereFourierDeviation d e t m‖ ^ 2 =
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) ^ (d + 1) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let G := gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e
  let coeff : ℂ := ((Fintype.card F : ℂ) ^ (d + 1))⁻¹ * G ^ d
  let a : F → ℂ := fun s ↦
    if s = 0 then 0 else ((quadraticChar F (-s) : ℤ) : ℂ) ^ d * e (quadNormSq m / (4 * s))
  have hdev (t : F) :
      sphereFourierDeviation d e t m = coeff * ∑ s : F, a s * e (t * s) := by
    rw [sphereFourierDeviation_def]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), show a 0 * e (t * 0) = 0 by simp [a],
      zero_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
    simp only [a, hs0, ite_false, e.map_add_eq_mul]
    ring
  have hsum_t : ∑ t : F, ‖∑ s : F, a s * e (t * s)‖ ^ 2 = q * (q - 1) := by
    have hpl := sum_mul_star_addChar_eq he a a
    have hnorm (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, RCLike.mul_conj]
      simp
    simp_rw [hnorm] at hpl
    have ha_sum : ∑ s : F, ‖a s‖ ^ 2 = q - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), show ‖a 0‖ ^ 2 = 0 by simp [a],
        zero_add]
      have hterm (s : F) (hs : s ∈ Finset.univ.erase (0 : F)) : ‖a s‖ ^ 2 = 1 := by
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        simp only [a, hs0, ite_false, norm_mul, norm_pow, e.norm_apply, mul_one]
        rcases quadraticChar_dichotomy (neg_ne_zero.mpr hs0) with h | h <;> simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul, mul_one]
      have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
      push_cast [h1]
      rfl
    have hreal : ∑ t : F, ‖∑ s : F, a s * e (t * s)‖ ^ 2 = q * ∑ s : F, ‖a s‖ ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      exact hpl
    rw [hreal, ha_sum]
  have hcoeff_norm : ‖coeff‖ ^ 2 = ((q ^ (d + 1)) ^ 2)⁻¹ * q ^ d := by
    simp only [coeff, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow, inv_pow]
    have hG : ‖G‖ ^ 2 = q := norm_quadGaussSum_sq hF he
    rw [show (‖G‖ ^ d) ^ 2 = (‖G‖ ^ 2) ^ d by rw [← pow_mul, ← pow_mul, mul_comm], hG]
  calc ∑ t : F, ‖sphereFourierDeviation d e t m‖ ^ 2
      = ‖coeff‖ ^ 2 * ∑ t : F, ‖∑ s : F, a s * e (t * s)‖ ^ 2 := by
        simp_rw [hdev, norm_mul, mul_pow, ← Finset.mul_sum]
    _ = (((q ^ (d + 1)) ^ 2)⁻¹ * q ^ d) * (q * (q - 1)) := by
        rw [hcoeff_norm, hsum_t]
    _ = (q - 1) / q ^ (d + 1) := by
        rw [pow_two (q ^ (d + 1))]
        field_simp [hq_pos.ne']
        rw [← pow_succ]

/-- **Unconditional `L²` distance variance bound**: over a finite field `F` of odd characteristic,
for arbitrary subsets `U, V ⊆ F^d`,
`∑ t : F, (distCount t U V - |U| |V| / |F|) ^ 2 ≤ ((|F| - 1) / |F|) * |F| ^ d * |U| |V|`. -/
theorem sum_distCount_sub_sq_le (hF : ringChar F ≠ 2) (d : ℕ) (U V : Finset (Fin d → F)) :
    ∑ t : F,
        ((distCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 ≤
      ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ d *
        ((U.card : ℝ) * (V.card : ℝ)) := by
  let e := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := three_le_card hF
  have hq_pos : 0 < q := by linarith
  let a : (Fin d → F) → ℝ := fun m ↦
    ‖vecFourier e (finsetIndicator U) (-m)‖ * ‖vecFourier e (finsetIndicator V) m‖
  have ha_nonneg (m : Fin d → F) : 0 ≤ a m := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ha_sq_sum :
      (∑ m : Fin d → F, a m) ^ 2 ≤ (U.card : ℝ) * (V.card : ℝ) / q ^ (2 * d) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → F))
      (fun m ↦ ‖vecFourier e (finsetIndicator U) (-m)‖)
      (fun m ↦ ‖vecFourier e (finsetIndicator V) m‖)
    have hU : ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator U) (-m)‖ ^ 2 =
        (U.card : ℝ) / q ^ d := by
      have hre : ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator U) (-m)‖ ^ 2 =
          ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator U) m‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.neg (Fin d → F)) _ _ fun _ ↦ rfl
      rw [hre, sum_norm_vecFourier_finsetIndicator_sq he U]
    rw [hU, sum_norm_vecFourier_finsetIndicator_sq he V, div_mul_div_comm, ← pow_add,
      ← two_mul] at hcs
    exact hcs
  have hpoint (t : F) :
      ((distCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / q) ^ 2 ≤
        q ^ (4 * d) * (∑ m : Fin d → F, a m) *
          ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖ ^ 2 := by
    have hbound :
        |(distCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / q| ≤
          q ^ (2 * d) * ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖ := by
      have hid' :
          (((distCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / q : ℝ) : ℂ) =
            (Fintype.card F : ℂ) ^ (2 * d) *
              ∑ m : Fin d → F,
                vecFourier e (finsetIndicator U) (-m) * vecFourier e (finsetIndicator V) m *
                  sphereFourierDeviation d e t m := by
        push_cast
        exact distCount_sub_eq_fourier_sum hF he d t U V
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hid', norm_mul, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_))
        (by positivity)
      rw [norm_mul, norm_mul]
    have hcs_m :
        (∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖) ^ 2 ≤
          (∑ m : Fin d → F, a m) *
            ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖ ^ 2 := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → F))
        (fun m ↦ Real.sqrt (a m))
        (fun m ↦ Real.sqrt (a m) * ‖sphereFourierDeviation d e t m‖)
      have h1 : (∑ m : Fin d → F, Real.sqrt (a m) *
          (Real.sqrt (a m) * ‖sphereFourierDeviation d e t m‖)) =
          ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖ :=
        Finset.sum_congr rfl fun m _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (ha_nonneg m)]
      have h2 : (∑ m : Fin d → F, Real.sqrt (a m) ^ 2) = ∑ m : Fin d → F, a m :=
        Finset.sum_congr rfl fun m _ ↦ Real.sq_sqrt (ha_nonneg m)
      have h3 : (∑ m : Fin d → F, (Real.sqrt (a m) * ‖sphereFourierDeviation d e t m‖) ^ 2) =
          ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖ ^ 2 :=
        Finset.sum_congr rfl fun m _ ↦ by rw [mul_pow, Real.sq_sqrt (ha_nonneg m)]
      rwa [h1, h2, h3] at hsq
    calc ((distCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / q) ^ 2
        = |(distCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / q| ^ 2 := (sq_abs _).symm
      _ ≤ (q ^ (2 * d) * ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖) ^ 2 := by gcongr
      _ = q ^ (4 * d) * (∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 2 * d * 2 = 4 * d by ring]
      _ ≤ q ^ (4 * d) * ((∑ m : Fin d → F, a m) *
            ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖ ^ 2) := by gcongr
      _ = q ^ (4 * d) * (∑ m : Fin d → F, a m) *
            ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖ ^ 2 := by ring
  calc ∑ t : F, ((distCount t U V : ℝ) - (U.card : ℝ) * (V.card : ℝ) / q) ^ 2
      ≤ ∑ t : F, (q ^ (4 * d) * (∑ m : Fin d → F, a m) *
          ∑ m : Fin d → F, a m * ‖sphereFourierDeviation d e t m‖ ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hpoint t
    _ = q ^ (4 * d) * (∑ m : Fin d → F, a m) ^ 2 * ((q - 1) / q ^ (d + 1)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hr : ∑ m : Fin d → F, ∑ t : F, a m * ‖sphereFourierDeviation d e t m‖ ^ 2 =
            (∑ m : Fin d → F, a m) * ((q - 1) / q ^ (d + 1)) := by
          simp_rw [← Finset.mul_sum, sum_norm_sphereFourierDeviation_sq_eq hF he d,
            ← Finset.sum_mul]
          rfl
        rw [hr]
        ring
    _ ≤ q ^ (4 * d) * ((U.card : ℝ) * (V.card : ℝ) / q ^ (2 * d)) * ((q - 1) / q ^ (d + 1)) := by
        have hq1 : 0 ≤ (q - 1) / q ^ (d + 1) := div_nonneg (by linarith) (by positivity)
        gcongr
    _ = (q - 1) / q * q ^ d * ((U.card : ℝ) * (V.card : ℝ)) := by
        have hpow4 : q ^ (4 * d) = q ^ d * q ^ (2 * d) * q ^ d := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [hpow4, pow_succ]
        field_simp [hq_pos.ne']

end FieldPlancherel

end DistanceL2

/-! ### Odd-dimensional zero-distance estimate and IKR quotient lower bound -/

section OddDimension

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_dev_eq_zero {d : ℕ} (E : Finset (Fin d → F)) :
    ∑ t : F, ((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) = 0 := by
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htot : ∑ t : F, (distCount t E E : ℝ) = (E.card : ℝ) ^ 2 := by
    exact_mod_cast (sum_distCount_eq_mul E E).trans (by rw [sq])
  simp only [Finset.sum_sub_distrib, htot, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hq_pos.ne']
  ring

private lemma sum_distCount_mul_eq_add_sum_dev {d : ℕ} (E : Finset (Fin d → F))
    {r : F} (hr : r ≠ 0) :
    ∑ t : F, (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) =
      (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) +
        ∑ t : F, ((distCount (r * t) E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) *
          ((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let M : ℝ := (E.card : ℝ) ^ 2 / q
  let Δ : F → ℝ := fun t ↦ (distCount t E E : ℝ) - M
  have hsum_Δ : ∑ t : F, Δ t = 0 := sum_dev_eq_zero E
  have hsum_Δ_r : ∑ t : F, Δ (r * t) = 0 := by
    rw [Fintype.sum_equiv (Equiv.mulLeft₀ r hr) (fun t ↦ Δ (r * t)) Δ (fun _ ↦ rfl), hsum_Δ]
  have hterm (t : F) :
      (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) =
        M ^ 2 + M * Δ (r * t) + M * Δ t + Δ (r * t) * Δ t := by
    simp only [Δ]; ring
  calc ∑ t : F, (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ)
      = ∑ t : F, (M ^ 2 + M * Δ (r * t) + M * Δ t + Δ (r * t) * Δ t) :=
        Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) + ∑ t : F, Δ (r * t) * Δ t := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, hsum_Δ, hsum_Δ_r]
        simp only [M, q]
        field_simp [hq_pos.ne']
        ring

/-- Closed-form evaluation of `sphereFourierDeviation (2 * k + 1) e 0 m` in odd dimension
`d = 2 * k + 1`. -/
theorem sphereFourierDeviation_zero_odd (hF : ringChar F ≠ 2) (e : AddChar F ℂ)
    (k : ℕ) (m : Fin (2 * k + 1) → F) :
    sphereFourierDeviation (2 * k + 1) e 0 m =
      ((Fintype.card F : ℂ) ^ (2 * k + 2))⁻¹ *
        (gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e) ^ (2 * k + 2) *
        ((quadraticChar F (-1) : ℤ) : ℂ) * ((quadraticChar F (quadNormSq m) : ℤ) : ℂ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hχ4 : quadraticChar F (4 : F) = 1 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, quadraticChar_sq_one' h2]
  have hχ_s (s : F) (hs : s ≠ 0) :
      ((quadraticChar F (-s) : ℤ) : ℂ) ^ (2 * k + 1) =
        ((quadraticChar F (-1) : ℤ) : ℂ) * ((quadraticChar F s : ℤ) : ℂ) := by
    have hsq : ((quadraticChar F (-s) : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr hs)
    rw [pow_add, pow_one, pow_mul, hsq, one_pow, one_mul, show -s = -1 * s by ring, map_mul]
    push_cast
    rfl
  have hsum :
      ∑ s ∈ Finset.univ.erase (0 : F),
          ((quadraticChar F (-s) : ℤ) : ℂ) ^ (2 * k + 1) * e (0 * s + quadNormSq m / (4 * s)) =
        ((quadraticChar F (-1) : ℤ) : ℂ) * ((quadraticChar F (quadNormSq m) : ℤ) : ℂ) *
          gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e := by
    have hrew :
        ∑ s ∈ Finset.univ.erase (0 : F),
            ((quadraticChar F (-s) : ℤ) : ℂ) ^ (2 * k + 1) * e (0 * s + quadNormSq m / (4 * s)) =
          ((quadraticChar F (-1) : ℤ) : ℂ) *
            ∑ s ∈ Finset.univ.erase (0 : F),
              ((quadraticChar F s : ℤ) : ℂ) * e (quadNormSq m * (4 * s)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hχ_s s (Finset.mem_erase.mp hs).1, zero_mul, zero_add, div_eq_mul_inv]
      ring
    have hχ_inv (u : F) : quadraticChar F ((4 * u)⁻¹) = quadraticChar F u := by
      by_cases hu : u = 0
      · simp [hu]
      · rw [quadraticChar_inv (mul_ne_zero (four_ne_zero hF) hu), map_mul, hχ4, one_mul]
    have hre :
        ∑ s ∈ Finset.univ.erase (0 : F),
            ((quadraticChar F s : ℤ) : ℂ) * e (quadNormSq m * (4 * s)⁻¹) =
          ∑ u ∈ Finset.univ.erase (0 : F),
            ((quadraticChar F u : ℤ) : ℂ) * e (quadNormSq m * u) := by
      have hsub :
          ∑ s ∈ Finset.univ.erase (0 : F),
              ((quadraticChar F s : ℤ) : ℂ) * e (quadNormSq m * (4 * s)⁻¹) =
            ∑ s ∈ Finset.univ.erase (0 : F),
              ((quadraticChar F (invFourMulEquiv hF s) : ℤ) : ℂ) *
                e (quadNormSq m * invFourMulEquiv hF s) :=
        Finset.sum_congr rfl fun s _ ↦ by dsimp [invFourMulEquiv]; rw [hχ_inv s]
      rw [hsub]
      exact sum_erase_zero_equiv (invFourMulEquiv hF) (invFourMulEquiv_zero hF)
        (fun u ↦ ((quadraticChar F u : ℤ) : ℂ) * e (quadNormSq m * u))
    have hfull :
        ∑ u ∈ Finset.univ.erase (0 : F),
            ((quadraticChar F u : ℤ) : ℂ) * e (quadNormSq m * u) =
          ∑ u : F, ((quadraticChar F u : ℤ) : ℂ) * e (quadNormSq m * u) := by
      have h0 := Finset.add_sum_erase (Finset.univ : Finset F)
        (fun u ↦ ((quadraticChar F u : ℤ) : ℂ) * e (quadNormSq m * u)) (Finset.mem_univ (0 : F))
      simpa only [mul_zero, e.map_zero_eq_one, mul_one, MulChar.map_zero, Int.cast_zero, zero_mul,
        zero_add] using h0
    have hgauss :
        ∑ u : F, ((quadraticChar F u : ℤ) : ℂ) * e (quadNormSq m * u) =
          ((quadraticChar F (quadNormSq m) : ℤ) : ℂ) *
            gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e := by
      by_cases hm : quadNormSq m = 0
      · have hzero : ∑ u : F, ((quadraticChar F u : ℤ) : ℂ) = 0 := by
          simpa [← Int.cast_sum] using congrArg (Int.cast : ℤ → ℂ) (quadraticChar_sum_zero hF)
        simpa [hm] using hzero
      · have hbi :
            ∑ u : F, ((quadraticChar F u : ℤ) : ℂ) * e (quadNormSq m * u) =
              ∑ v : F, ((quadraticChar F (v * (quadNormSq m)⁻¹) : ℤ) : ℂ) * e v := by
          refine Fintype.sum_equiv (Equiv.mulRight₀ (quadNormSq m) hm) _ _ fun u ↦ ?_
          simp [mul_comm (quadNormSq m) u, mul_assoc, mul_inv_cancel₀ hm]
        rw [hbi, gaussSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [map_mul, quadraticChar_inv hm]
        simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom, Int.cast_mul]
        ring
    rw [hrew, hre, hfull, hgauss]
    ring
  rw [sphereFourierDeviation_def, hsum, show 2 * k + 1 + 1 = 2 * k + 2 by ring, pow_succ]
  ring

/-- In odd dimension `d = 2 * k + 1`,
`‖sphereFourierDeviation (2 * k + 1) e 0 m‖ ≤ |F| ^ (-(k + 1))`. -/
theorem norm_sphereFourierDeviation_zero_odd_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (k : ℕ) (m : Fin (2 * k + 1) → F) :
    ‖sphereFourierDeviation (2 * k + 1) e 0 m‖ ≤ ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [sphereFourierDeviation_zero_odd hF e k m, norm_mul, norm_mul, norm_mul, norm_inv,
    norm_pow, Complex.norm_natCast, norm_pow]
  have hG : ‖gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e‖ ^ (2 * k + 2) =
      q ^ (k + 1) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, norm_quadGaussSum_sq hF he]
  have hχ1 : ‖((quadraticChar F (-1) : ℤ) : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' F)) with h | h <;> simp [h]
  have hχm : ‖((quadraticChar F (quadNormSq m) : ℤ) : ℂ)‖ ≤ 1 := by
    by_cases hm : quadNormSq m = 0
    · simp [hm]
    · rcases quadraticChar_dichotomy hm with h | h <;> simp [h]
  rw [hG, hχ1, mul_one]
  calc (q ^ (2 * k + 2))⁻¹ * q ^ (k + 1) * ‖((quadraticChar F (quadNormSq m) : ℤ) : ℂ)‖
      ≤ (q ^ (2 * k + 2))⁻¹ * q ^ (k + 1) * 1 := by gcongr
    _ = (q ^ (k + 1))⁻¹ := by
        rw [show 2 * k + 2 = (k + 1) + (k + 1) by ring, pow_add]
        field_simp [hq_pos.ne']

/-- **Odd-dimensional zero-distance discrepancy bound**: for `E ⊆ F ^ (2 * k + 1)`,
`|distCount 0 E E - |E| ^ 2 / |F|| ≤ |F| ^ k * |E|`. -/
theorem abs_distCount_zero_sub_le_odd (hF : ringChar F ≠ 2) (k : ℕ)
    (E : Finset (Fin (2 * k + 1) → F)) :
    |(distCount (0 : F) E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)| ≤
      (Fintype.card F : ℝ) ^ k * (E.card : ℝ) := by
  let e := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hid' :
      (((distCount (0 : F) E E : ℝ) - (E.card : ℝ) ^ 2 / q : ℝ) : ℂ) =
        (Fintype.card F : ℂ) ^ (2 * (2 * k + 1)) *
          ∑ m : Fin (2 * k + 1) → F,
            (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
              sphereFourierDeviation (2 * k + 1) e 0 m := by
    simpa [q] using distCount_sub_self_eq_fourier_sum hF he (2 * k + 1) 0 E
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hid', norm_mul, norm_pow, Complex.norm_natCast]
  have hsum :
      ‖∑ m : Fin (2 * k + 1) → F,
          (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
            sphereFourierDeviation (2 * k + 1) e 0 m‖ ≤
        (q ^ (k + 1))⁻¹ * ((E.card : ℝ) / q ^ (2 * k + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m : Fin (2 * k + 1) → F,
            ‖(‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
              sphereFourierDeviation (2 * k + 1) e 0 m‖
        ≤ ∑ m : Fin (2 * k + 1) → F,
            ‖vecFourier e (finsetIndicator E) m‖ ^ 2 * (q ^ (k + 1))⁻¹ := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          exact mul_le_mul_of_nonneg_left (norm_sphereFourierDeviation_zero_odd_le hF he k m)
            (sq_nonneg _)
      _ = (q ^ (k + 1))⁻¹ * ((E.card : ℝ) / q ^ (2 * k + 1)) := by
          rw [← Finset.sum_mul, mul_comm, sum_norm_vecFourier_finsetIndicator_sq he E]
  calc q ^ (2 * (2 * k + 1)) *
        ‖∑ m : Fin (2 * k + 1) → F,
            (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
              sphereFourierDeviation (2 * k + 1) e 0 m‖
      ≤ q ^ (2 * (2 * k + 1)) * ((q ^ (k + 1))⁻¹ * ((E.card : ℝ) / q ^ (2 * k + 1))) := by gcongr
    _ = q ^ k * (E.card : ℝ) := by
        have hpow : q ^ (2 * (2 * k + 1)) = q ^ k * q ^ (k + 1) * q ^ (2 * k + 1) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [hpow]
        field_simp [hq_pos.ne']

/-- **Iosevich–Koh–Rakhmonov odd-dimensional quotient lower bound**: in odd dimension
`d = 2 * k + 1` over a finite field `F` of odd characteristic, if `|E| ≥ (11 / 6) * |F| ^ (k + 1)`
and `r ≠ 0`, then
`∑ t ≠ 0, distCount (r * t) E E * distCount t E E ≥ (2 / 363) * |E| ^ 4 / |F|`. -/
theorem sum_ne_zero_distCount_mul_odd_ge (hF : ringChar F ≠ 2) (k : ℕ)
    (E : Finset (Fin (2 * k + 1) → F))
    (hE : (11 / 6 : ℝ) * (Fintype.card F : ℝ) ^ (k + 1) ≤ (E.card : ℝ)) {r : F} (hr : r ≠ 0) :
    (2 / 363 : ℝ) * (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ≤
      ∑ t ∈ Finset.univ.erase (0 : F),
        (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := three_le_card hF
  have hq_pos : 0 < q := by linarith
  have hE_nonneg : 0 ≤ (E.card : ℝ) := Nat.cast_nonneg _
  let M : ℝ := (E.card : ℝ) ^ 2 / q
  let Δ : F → ℝ := fun t ↦ (distCount t E E : ℝ) - M
  have hsplit :
      ∑ t ∈ Finset.univ.erase (0 : F), (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) =
        (q - 1) * M ^ 2 - 2 * M * Δ 0 +
          ∑ t ∈ Finset.univ.erase (0 : F), Δ (r * t) * Δ t := by
    have hfull := sum_distCount_mul_eq_add_sum_dev E hr
    have h1 := Finset.add_sum_erase (Finset.univ : Finset F)
      (fun t ↦ (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ)) (Finset.mem_univ (0 : F))
    have h2 := Finset.add_sum_erase (Finset.univ : Finset F)
      (fun t ↦ Δ (r * t) * Δ t) (Finset.mem_univ (0 : F))
    have h0 : (distCount (r * 0) E E : ℝ) * (distCount 0 E E : ℝ) = (M + Δ 0) ^ 2 := by
      simp only [mul_zero, Δ]; ring
    have hΔ0' : Δ (r * 0) * Δ 0 = Δ 0 ^ 2 := by simp [mul_zero, sq]
    have hM : (E.card : ℝ) ^ 4 / q = q * M ^ 2 := by
      simp only [M]; field_simp [hq_pos.ne']
    rw [h0] at h1
    rw [hΔ0'] at h2
    dsimp only [q, M, Δ] at *
    linarith
  have hL2 : ∑ t : F, Δ t ^ 2 ≤ q ^ (2 * k + 1) * (E.card : ℝ) ^ 2 := by
    have h := sum_distCount_sub_sq_le hF (2 * k + 1) E E
    have hq_le : (q - 1) / q ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
    calc ∑ t : F, Δ t ^ 2
        ≤ (q - 1) / q * q ^ (2 * k + 1) * ((E.card : ℝ) * (E.card : ℝ)) := by
          simpa [Δ, M, q, sq] using h
      _ ≤ 1 * q ^ (2 * k + 1) * ((E.card : ℝ) * (E.card : ℝ)) := by gcongr
      _ = q ^ (2 * k + 1) * (E.card : ℝ) ^ 2 := by ring
  have hcross : -(q ^ (2 * k + 1) * (E.card : ℝ) ^ 2) ≤
      ∑ t ∈ Finset.univ.erase (0 : F), Δ (r * t) * Δ t := by
    have hre_sq := sum_erase_zero_equiv (Equiv.mulLeft₀ r hr) (by simp) (fun t ↦ Δ t ^ 2)
    simp only [Equiv.mulLeft₀_apply] at hre_sq
    have hsum_pt := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ.erase (0 : F)) ↦
      show -(Δ (r * t) ^ 2 + Δ t ^ 2) / 2 ≤ Δ (r * t) * Δ t by
        nlinarith [sq_nonneg (Δ (r * t) + Δ t)]
    have hlhs : ∑ t ∈ Finset.univ.erase (0 : F), -(Δ (r * t) ^ 2 + Δ t ^ 2) / 2 =
        -∑ t ∈ Finset.univ.erase (0 : F), Δ t ^ 2 := by
      simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hre_sq]
      ring
    have hsub_all : ∑ t ∈ Finset.univ.erase (0 : F), Δ t ^ 2 ≤ ∑ t : F, Δ t ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
    linarith
  have hqk_le : q ^ (k + 1) ≤ (6 / 11 : ℝ) * (E.card : ℝ) := by linarith
  have hΔ0 : Δ 0 ≤ (6 / 11 : ℝ) * M := by
    have h0 := (abs_le.mp (abs_distCount_zero_sub_le_odd hF k E)).2
    have hmul : q ^ k * (E.card : ℝ) ≤ (6 / 11 : ℝ) * M := by
      refine le_of_mul_le_mul_left ?_ hq_pos
      calc q * (q ^ k * (E.card : ℝ)) = q ^ (k + 1) * (E.card : ℝ) := by
            rw [← mul_assoc, ← pow_succ']
        _ ≤ ((6 / 11 : ℝ) * (E.card : ℝ)) * (E.card : ℝ) := by gcongr
        _ = q * ((6 / 11 : ℝ) * M) := by simp only [M]; field_simp [hq_pos.ne']
    exact le_trans h0 hmul
  have hL2_bound :
      q ^ (2 * k + 1) * (E.card : ℝ) ^ 2 ≤ (36 / 121 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by
    have hsq : q ^ (2 * k + 2) ≤ (36 / 121 : ℝ) * (E.card : ℝ) ^ 2 := by
      rw [show 2 * k + 2 = (k + 1) * 2 by ring, pow_mul]
      calc (q ^ (k + 1)) ^ 2 ≤ ((6 / 11 : ℝ) * (E.card : ℝ)) ^ 2 := by gcongr
        _ = (36 / 121 : ℝ) * (E.card : ℝ) ^ 2 := by ring
    rw [show (36 / 121 : ℝ) * ((E.card : ℝ) ^ 4 / q) =
        (36 / 121 : ℝ) * (E.card : ℝ) ^ 4 / q by ring, le_div_iff₀ hq_pos]
    calc q ^ (2 * k + 1) * (E.card : ℝ) ^ 2 * q = q ^ (2 * k + 2) * (E.card : ℝ) ^ 2 := by
          rw [pow_succ']; ring
      _ ≤ (36 / 121 : ℝ) * (E.card : ℝ) ^ 2 * (E.card : ℝ) ^ 2 := by gcongr
      _ = (36 / 121 : ℝ) * (E.card : ℝ) ^ 4 := by ring
  have hmain_term : (2 / 3 : ℝ) * ((E.card : ℝ) ^ 4 / q) ≤ (q - 1) * M ^ 2 := by
    have hq_inv : (2 / 3 : ℝ) ≤ (q - 1) / q := (le_div_iff₀ hq_pos).mpr (by linarith)
    calc (2 / 3 : ℝ) * ((E.card : ℝ) ^ 4 / q)
        ≤ (q - 1) / q * ((E.card : ℝ) ^ 4 / q) := by gcongr
      _ = (q - 1) * M ^ 2 := by simp only [M]; ring
  have hlin_term : 2 * M * Δ 0 ≤ (4 / 11 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by
    have hq_inv : (1 / q : ℝ) ≤ 1 / 3 := (one_div_le_one_div hq_pos (by norm_num)).mpr hq3
    calc 2 * M * Δ 0 ≤ 2 * M * ((6 / 11 : ℝ) * M) :=
          mul_le_mul_of_nonneg_left hΔ0 (by positivity)
      _ = (12 / 11 : ℝ) * ((E.card : ℝ) ^ 4 / q) * (1 / q) := by simp only [M]; ring
      _ ≤ (12 / 11 : ℝ) * ((E.card : ℝ) ^ 4 / q) * (1 / 3) := by gcongr
      _ = (4 / 11 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by ring
  rw [hsplit, mul_div_assoc]
  change (2 / 363 : ℝ) * ((E.card : ℝ) ^ 4 / q) ≤ _
  linarith

end OddDimension

/-! ### Even-dimensional spectral mass and IKR quotient lower bound -/

section EvenDimension

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Spectral mass of `finsetIndicator E` on the frequency sphere of quadratic radius `j` in
`Fin d → F`. -/
@[expose]
noncomputable def sphereSpectralMass {d : ℕ} (e : AddChar F ℂ) (E : Finset (Fin d → F))
    (j : F) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ quadNormSq m = j),
    ‖vecFourier e (finsetIndicator E) m‖ ^ 2

theorem sphereSpectralMass_def {d : ℕ} (e : AddChar F ℂ) (E : Finset (Fin d → F)) (j : F) :
    sphereSpectralMass e E j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin d → F ↦ quadNormSq m = j),
        ‖vecFourier e (finsetIndicator E) m‖ ^ 2 := rfl

theorem sphereSpectralMass_nonneg {d : ℕ} (e : AddChar F ℂ) (E : Finset (Fin d → F)) (j : F) :
    0 ≤ sphereSpectralMass e E j := by
  rw [sphereSpectralMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Summing `sphereSpectralMass e E j` over `j : F` recovers the Parseval total `|E| / |F| ^ d`. -/
theorem sum_sphereSpectralMass_eq {d : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    (E : Finset (Fin d → F)) :
    ∑ j : F, sphereSpectralMass e E j = (E.card : ℝ) / (Fintype.card F : ℝ) ^ d := by
  simp_rw [sphereSpectralMass_def]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin d → F))) (t := (Finset.univ : Finset F))
    (g := fun m : Fin d → F ↦ quadNormSq m) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun m ↦ ‖vecFourier e (finsetIndicator E) m‖ ^ 2)
  rw [hfib, sum_norm_vecFourier_finsetIndicator_sq he E]

/-- Upper bound `sphereSpectralMass e E j ≤ |E| / |F| ^ d` for every radius `j : F`. -/
theorem sphereSpectralMass_le_card_div {d : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive)
    (E : Finset (Fin d → F)) (j : F) :
    sphereSpectralMass e E j ≤ (E.card : ℝ) / (Fintype.card F : ℝ) ^ d := by
  rw [← sum_sphereSpectralMass_eq he E]
  exact Finset.single_le_sum (fun i _ ↦ sphereSpectralMass_nonneg e E i) (Finset.mem_univ j)

private lemma sphereFourierDeviation_even (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) (k : ℕ) (t : F) (m : Fin (2 * k) → F) :
    sphereFourierDeviation (2 * k) e t m =
      ((quadraticChar F (-1) : ℤ) : ℂ) ^ k * ((Fintype.card F : ℂ) ^ (k + 1))⁻¹ *
        ∑ s ∈ Finset.univ.erase (0 : F), e (t * s + quadNormSq m / (4 * s)) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sphereFourierDeviation_def]
  have hG : gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) e ^ (2 * k) =
      ((quadraticChar F (-1) : ℤ) : ℂ) ^ k * (Fintype.card F : ℂ) ^ k := by
    rw [pow_mul, quadGaussSum_sq hF he, mul_pow]
  have hsum :
      ∑ s ∈ Finset.univ.erase (0 : F),
          ((quadraticChar F (-s) : ℤ) : ℂ) ^ (2 * k) * e (t * s + quadNormSq m / (4 * s)) =
        ∑ s ∈ Finset.univ.erase (0 : F), e (t * s + quadNormSq m / (4 * s)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsq : ((quadraticChar F (-s) : ℤ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (Finset.mem_erase.mp hs).1)
    rw [pow_mul, hsq, one_pow, one_mul]
  have hpow : (Fintype.card F : ℂ) ^ (2 * k + 1) =
      (Fintype.card F : ℂ) ^ k * (Fintype.card F : ℂ) ^ (k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hG, hsum, hpow, mul_inv]
  field_simp [hq]

private lemma distCount_sub_self_even_eq (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {k : ℕ} (hk : 1 ≤ k) (E : Finset (Fin (2 * k) → F)) (t : F) :
    ((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) : ℂ) =
      ((quadraticChar F (-1) : ℤ) : ℂ) ^ k * (Fintype.card F : ℂ) ^ (3 * k - 1) *
        ∑ s ∈ Finset.univ.erase (0 : F),
          e (t * s) * ∑ j : F, (sphereSpectralMass e E j : ℂ) * e (j / (4 * s)) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [distCount_sub_self_eq_fourier_sum hF he (2 * k) t E]
  simp_rw [sphereFourierDeviation_even hF he k t]
  have hpow : (Fintype.card F : ℂ) ^ (2 * (2 * k)) * ((Fintype.card F : ℂ) ^ (k + 1))⁻¹ =
      (Fintype.card F : ℂ) ^ (3 * k - 1) := by
    rw [show 2 * (2 * k) = (3 * k - 1) + (k + 1) by omega, pow_add]
    field_simp [hq]
  have hterm (m : Fin (2 * k) → F) :
      (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
          (((quadraticChar F (-1) : ℤ) : ℂ) ^ k * ((Fintype.card F : ℂ) ^ (k + 1))⁻¹ *
            ∑ s ∈ Finset.univ.erase (0 : F), e (t * s + quadNormSq m / (4 * s))) =
        ((quadraticChar F (-1) : ℤ) : ℂ) ^ k * ((Fintype.card F : ℂ) ^ (k + 1))⁻¹ *
          ∑ s ∈ Finset.univ.erase (0 : F),
            (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
              e (t * s) * e (quadNormSq m / (4 * s)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [e.map_add_eq_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  calc (Fintype.card F : ℂ) ^ (2 * (2 * k)) *
        (((quadraticChar F (-1) : ℤ) : ℂ) ^ k * ((Fintype.card F : ℂ) ^ (k + 1))⁻¹ *
          ∑ m : Fin (2 * k) → F, ∑ s ∈ Finset.univ.erase (0 : F),
            (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
              e (t * s) * e (quadNormSq m / (4 * s)))
      = ((quadraticChar F (-1) : ℤ) : ℂ) ^ k *
          ((Fintype.card F : ℂ) ^ (2 * (2 * k)) * ((Fintype.card F : ℂ) ^ (k + 1))⁻¹) *
          ∑ s ∈ Finset.univ.erase (0 : F), ∑ m : Fin (2 * k) → F,
            (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 *
              e (t * s) * e (quadNormSq m / (4 * s)) := by
        rw [Finset.sum_comm]
        ring
    _ = ((quadraticChar F (-1) : ℤ) : ℂ) ^ k * (Fintype.card F : ℂ) ^ (3 * k - 1) *
          ∑ s ∈ Finset.univ.erase (0 : F),
            e (t * s) * ∑ j : F, (sphereSpectralMass e E j : ℂ) * e (j / (4 * s)) := by
        rw [hpow]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin (2 * k) → F))) (t := (Finset.univ : Finset F))
          (g := fun m : Fin (2 * k) → F ↦ quadNormSq m) (fun _ _ ↦ Finset.mem_univ _)
          (f := fun m ↦ (‖vecFourier e (finsetIndicator E) m‖ : ℂ) ^ 2 * e (t * s) *
            e (quadNormSq m / (4 * s)))
        rw [← hfib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sphereSpectralMass_def]
        push_cast
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [(Finset.mem_filter.mp hm).2]
        ring

/-- **Even-dimensional exact zero-distance identity**: for `d = 2 * k` with `1 ≤ k`,
`distCount 0 E E = |E| ^ 2 / |F| + (χ(-1) ^ k) * (α - β)`, where
`α = |F| ^ (3 * k) * sphereSpectralMass e E 0` and `β = |F| ^ (k - 1) * |E|`. -/
theorem distCount_zero_eq_even (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {k : ℕ} (hk : 1 ≤ k) (E : Finset (Fin (2 * k) → F)) :
    (distCount (0 : F) E E : ℝ) =
      (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) +
        (quadraticChar F (-1) : ℝ) ^ k *
          ((Fintype.card F : ℝ) ^ (3 * k) * sphereSpectralMass e E 0 -
            (Fintype.card F : ℝ) ^ (k - 1) * (E.card : ℝ)) := by
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hid := distCount_sub_self_even_eq hF he hk E 0
  have hswap :
      ∑ s ∈ Finset.univ.erase (0 : F),
          e (0 * s) * ∑ j : F, (sphereSpectralMass e E j : ℂ) * e (j / (4 * s)) =
        ∑ j : F, (sphereSpectralMass e E j : ℂ) *
          ((if j = 0 then (Fintype.card F : ℂ) else 0) - 1) := by
    have h0 :
        ∑ s ∈ Finset.univ.erase (0 : F),
            e (0 * s) * ∑ j : F, (sphereSpectralMass e E j : ℂ) * e (j / (4 * s)) =
          ∑ j : F, (sphereSpectralMass e E j : ℂ) *
            ∑ s ∈ Finset.univ.erase (0 : F), e (j * (4 * s)⁻¹) := by
      simp_rw [zero_mul, e.map_zero_eq_one, one_mul, div_eq_mul_inv]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    rw [h0]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hre :
        ∑ s ∈ Finset.univ.erase (0 : F), e (j * (4 * s)⁻¹) =
          ∑ u ∈ Finset.univ.erase (0 : F), e (j * u) := by
      simpa [invFourMulEquiv] using
        sum_erase_zero_equiv (invFourMulEquiv hF) (invFourMulEquiv_zero hF) (fun u ↦ e (j * u))
    have hfull := Finset.add_sum_erase (Finset.univ : Finset F) (fun u ↦ e (j * u))
      (Finset.mem_univ (0 : F))
    rw [mul_zero, e.map_zero_eq_one] at hfull
    have hchar : ∑ u : F, e (j * u) = if j = 0 then (Fintype.card F : ℂ) else 0 := by
      simpa [mul_comm j] using AddChar.sum_mulShift j he
    rw [hchar] at hfull
    rw [hre]
    exact eq_sub_of_add_eq' hfull
  have hsplit :
      ∑ j : F, (sphereSpectralMass e E j : ℂ) *
          ((if j = 0 then (Fintype.card F : ℂ) else 0) - 1) =
        (Fintype.card F : ℂ) * (sphereSpectralMass e E 0 : ℂ) -
          ∑ j : F, (sphereSpectralMass e E j : ℂ) := by
    have hterm (j : F) :
        (sphereSpectralMass e E j : ℂ) * ((if j = 0 then (Fintype.card F : ℂ) else 0) - 1) =
          (if j = 0 then (Fintype.card F : ℂ) * (sphereSpectralMass e E j : ℂ) else 0) -
            (sphereSpectralMass e E j : ℂ) := by
      split_ifs with hj <;> ring
    simp [hterm]
  have htot : ∑ j : F, (sphereSpectralMass e E j : ℂ) =
      (E.card : ℂ) / (Fintype.card F : ℂ) ^ (2 * k) := by
    have hC := congrArg Complex.ofReal (sum_sphereSpectralMass_eq he E)
    push_cast at hC
    exact hC
  rw [hswap, hsplit, htot] at hid
  have hreal :
      (distCount (0 : F) E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ) =
        (quadraticChar F (-1) : ℝ) ^ k *
          ((Fintype.card F : ℝ) ^ (3 * k) * sphereSpectralMass e E 0 -
            (Fintype.card F : ℝ) ^ (k - 1) * (E.card : ℝ)) := by
    apply Complex.ofReal_injective
    have hid' := hid
    push_cast at hid' ⊢
    rw [hid']
    have hexp1 : 3 * k - 1 + 1 = 3 * k := by omega
    have hexp2 : 3 * k - 1 = (k - 1) + 2 * k := by omega
    calc ((quadraticChar F (-1) : ℤ) : ℂ) ^ k * (Fintype.card F : ℂ) ^ (3 * k - 1) *
          ((Fintype.card F : ℂ) * (sphereSpectralMass e E 0 : ℂ) -
            (E.card : ℂ) / (Fintype.card F : ℂ) ^ (2 * k))
        = ((quadraticChar F (-1) : ℤ) : ℂ) ^ k *
            ((Fintype.card F : ℂ) ^ (3 * k - 1) * (Fintype.card F : ℂ) *
              (sphereSpectralMass e E 0 : ℂ) -
            (Fintype.card F : ℂ) ^ (3 * k - 1) *
              ((E.card : ℂ) / (Fintype.card F : ℂ) ^ (2 * k))) := by ring
      _ = ((quadraticChar F (-1) : ℤ) : ℂ) ^ k *
            ((Fintype.card F : ℂ) ^ (3 * k) * (sphereSpectralMass e E 0 : ℂ) -
            (Fintype.card F : ℂ) ^ (k - 1) * (E.card : ℂ)) := by
          congr 2
          · rw [← pow_succ, hexp1]
          · rw [hexp2, pow_add]
            field_simp [hqC]
  linarith

private lemma sum_dev_mul_even_eq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {k : ℕ} (hk : 1 ≤ k) (E : Finset (Fin (2 * k) → F)) {r : F} (hr : r ≠ 0) :
    ∑ t : F,
        ((distCount (r * t) E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) *
          ((distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / (Fintype.card F : ℝ)) =
      (Fintype.card F : ℝ) ^ (6 * k) *
          ∑ j : F, sphereSpectralMass e E j * sphereSpectralMass e E (r * j) -
        (Fintype.card F : ℝ) ^ (2 * k - 1) * (E.card : ℝ) ^ 2 := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let Δ : F → ℝ := fun t ↦ (distCount t E E : ℝ) - (E.card : ℝ) ^ 2 / q
  let εC : ℂ := ((quadraticChar F (-1) : ℤ) : ℂ) ^ k
  let a : F → ℂ := fun s ↦
    if s = 0 then 0 else
      εC * (Fintype.card F : ℂ) ^ (3 * k - 1) *
        ∑ j : F, (sphereSpectralMass e E j : ℂ) * e (j / (4 * s))
  have hΔ_eq (t : F) : (Δ t : ℂ) = ∑ s : F, a s * e (t * s) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), show a 0 * e (t * 0) = 0 by simp [a],
      zero_add]
    have hid : (Δ t : ℂ) =
        εC * (Fintype.card F : ℂ) ^ (3 * k - 1) *
          ∑ s ∈ Finset.univ.erase (0 : F),
            e (t * s) * ∑ j : F, (sphereSpectralMass e E j : ℂ) * e (j / (4 * s)) := by
      simpa [Δ, q, εC] using distCount_sub_self_even_eq hF he hk E t
    rw [hid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [a, (Finset.mem_erase.mp hs).1, ite_false]
    ring
  have hΔ_r_eq (t : F) : (Δ (r * t) : ℂ) = ∑ s : F, a (r⁻¹ * s) * e (t * s) := by
    rw [hΔ_eq (r * t)]
    refine (Fintype.sum_equiv (Equiv.mulLeft₀ r⁻¹ (inv_ne_zero hr)) _ _ fun s ↦ ?_).symm
    simp only [Equiv.mulLeft₀_apply]
    congr 2
    calc t * s = (r * r⁻¹) * t * s := by rw [mul_inv_cancel₀ hr, one_mul]
      _ = r * t * (r⁻¹ * s) := by ring
  have hPlanch :
      ((∑ t : F, Δ (r * t) * Δ t : ℝ) : ℂ) =
        (Fintype.card F : ℂ) * ∑ s : F, a (r⁻¹ * s) * star (a s) := by
    have hC : ((∑ t : F, Δ (r * t) * Δ t : ℝ) : ℂ) =
        ∑ t : F, (Δ (r * t) : ℂ) * star (Δ t : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun t _ ↦ by simp [RCLike.star_def]
    rw [hC]
    simp_rw [hΔ_r_eq, hΔ_eq]
    exact sum_mul_star_addChar_eq he (fun s ↦ a (r⁻¹ * s)) a
  have ha_prod :
      ∑ s : F, a (r⁻¹ * s) * star (a s) =
        (Fintype.card F : ℂ) ^ (2 * (3 * k - 1)) *
          ((Fintype.card F : ℂ) *
              ∑ j : F, (sphereSpectralMass e E j : ℂ) * (sphereSpectralMass e E (r * j) : ℂ) -
            (E.card : ℂ) ^ 2 / (Fintype.card F : ℂ) ^ (4 * k)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
      show a (r⁻¹ * 0) * star (a 0) = 0 by simp [a], zero_add]
    have hε : εC * star εC = 1 := by
      have h1 : ((quadraticChar F (-1) : ℤ) : ℂ) * star ((quadraticChar F (-1) : ℤ) : ℂ) = 1 := by
        rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' F)) with h | h <;> simp [h]
      simp only [εC, star_pow, ← mul_pow, h1, one_pow]
    have hterm (s : F) (hs : s ∈ Finset.univ.erase (0 : F)) :
        a (r⁻¹ * s) * star (a s) =
          (Fintype.card F : ℂ) ^ (2 * (3 * k - 1)) *
            ((∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * (4 * s)⁻¹)) *
              (∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * (4 * s)⁻¹)))) := by
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      have hrs0 : r⁻¹ * s ≠ 0 := mul_ne_zero (inv_ne_zero hr) hs0
      simp only [a, hs0, hrs0, ite_false, star_mul, star_pow, star_natCast, star_sum]
      have hstar_s :
          ∑ j : F, star (e (j / (4 * s))) * star (sphereSpectralMass e E j : ℂ) =
            ∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * (4 * s)⁻¹)) := by
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        have hconj : star (e (j₂ / (4 * s))) = e (-(j₂ * (4 * s)⁻¹)) := by
          change starRingEnd ℂ (e (j₂ / (4 * s))) = _
          rw [← AddChar.map_neg_eq_conj, div_eq_mul_inv]
        rw [hconj, RCLike.star_def, Complex.conj_ofReal, mul_comm]
      have hj1 :
          ∑ j : F, (sphereSpectralMass e E j : ℂ) * e (j / (4 * (r⁻¹ * s))) =
            ∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * (4 * s)⁻¹) := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        congr 2
        have h4 : (4 : F) ≠ 0 := four_ne_zero hF
        field_simp [hr, hs0, h4]
      rw [hstar_s, hj1]
      have hpow2 : ((Fintype.card F : ℂ) ^ (3 * k - 1)) ^ 2 =
          (Fintype.card F : ℂ) ^ (2 * (3 * k - 1)) := by
        rw [← pow_mul, mul_comm]
      calc (εC * (Fintype.card F : ℂ) ^ (3 * k - 1) *
              ∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * (4 * s)⁻¹)) *
            ((∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * (4 * s)⁻¹))) *
              ((Fintype.card F : ℂ) ^ (3 * k - 1) * star εC))
          = (εC * star εC) * ((Fintype.card F : ℂ) ^ (3 * k - 1)) ^ 2 *
              ((∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * (4 * s)⁻¹)) *
                (∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * (4 * s)⁻¹)))) := by ring
        _ = _ := by rw [hε, one_mul, hpow2]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hre :
        ∑ s ∈ Finset.univ.erase (0 : F),
            (∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * (4 * s)⁻¹)) *
              (∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * (4 * s)⁻¹))) =
          ∑ u ∈ Finset.univ.erase (0 : F),
            (∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * u)) *
              (∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * u))) := by
      simpa [invFourMulEquiv] using
        sum_erase_zero_equiv (invFourMulEquiv hF) (invFourMulEquiv_zero hF)
          (fun u ↦ (∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * u)) *
            (∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * u))))
    have hfull := Finset.add_sum_erase (Finset.univ : Finset F)
      (fun u ↦ (∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * u)) *
        (∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * u))))
      (Finset.mem_univ (0 : F))
    have hu0 :
        (∑ j₁ : F, (sphereSpectralMass e E j₁ : ℂ) * e ((r * j₁) * 0)) *
            (∑ j₂ : F, (sphereSpectralMass e E j₂ : ℂ) * e (-(j₂ * 0))) =
          (E.card : ℂ) ^ 2 / (Fintype.card F : ℂ) ^ (4 * k) := by
      have htot : ∑ j : F, (sphereSpectralMass e E j : ℂ) =
          (E.card : ℂ) / (Fintype.card F : ℂ) ^ (2 * k) := by
        have hC := congrArg Complex.ofReal (sum_sphereSpectralMass_eq he E)
        push_cast at hC
        exact hC
      simp only [mul_zero, neg_zero, e.map_zero_eq_one, mul_one, htot]
      rw [← sq, div_pow, ← pow_mul, show 2 * k * 2 = 4 * k by ring]
    have hall := sum_mul_addChar_linear he (fun j ↦ (sphereSpectralMass e E j : ℂ))
      (fun j ↦ (sphereSpectralMass e E j : ℂ)) r
    rw [hre]
    rw [hu0, hall] at hfull
    exact eq_sub_of_add_eq' hfull
  apply Complex.ofReal_injective
  have hexp1 : 2 * (3 * k - 1) + 1 + 1 = 6 * k := by omega
  have hexp2 : 2 * (3 * k - 1) + 1 = (2 * k - 1) + 4 * k := by omega
  have h1 : (Fintype.card F : ℂ) *
        ((Fintype.card F : ℂ) ^ (2 * (3 * k - 1)) * (Fintype.card F : ℂ)) =
      (Fintype.card F : ℂ) ^ (6 * k) := by
    rw [← pow_succ, mul_comm (Fintype.card F : ℂ), ← pow_succ, hexp1]
  have h2 : (Fintype.card F : ℂ) * (Fintype.card F : ℂ) ^ (2 * (3 * k - 1)) *
        ((E.card : ℂ) ^ 2 / (Fintype.card F : ℂ) ^ (4 * k)) =
      (Fintype.card F : ℂ) ^ (2 * k - 1) * (E.card : ℂ) ^ 2 := by
    rw [← pow_succ', hexp2, pow_add]
    field_simp [hqC]
  have hC : ((∑ t : F, Δ (r * t) * Δ t : ℝ) : ℂ) =
      (Fintype.card F : ℂ) ^ (6 * k) *
          ∑ j : F, (sphereSpectralMass e E j : ℂ) * (sphereSpectralMass e E (r * j) : ℂ) -
        (Fintype.card F : ℂ) ^ (2 * k - 1) * (E.card : ℂ) ^ 2 := by
    rw [hPlanch, ha_prod, ← h1, ← h2]
    ring
  simpa [Δ, q] using hC

/-- **Even-dimensional full second-moment lower bound**: for `d = 2 * k` (`1 ≤ k`) and `r ≠ 0`,
`∑ t, distCount (r * t) E E * distCount t E E ≥ |E|⁴ / |F| - |F|^(2k - 1) |E|² + α²`,
where `α = |F| ^ (3 * k) * sphereSpectralMass e E 0`. -/
theorem sum_distCount_mul_even_ge (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {k : ℕ} (hk : 1 ≤ k) (E : Finset (Fin (2 * k) → F)) {r : F} (hr : r ≠ 0) :
    (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) -
        (Fintype.card F : ℝ) ^ (2 * k - 1) * (E.card : ℝ) ^ 2 +
        ((Fintype.card F : ℝ) ^ (3 * k) * sphereSpectralMass e E 0) ^ 2 ≤
      ∑ t : F, (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) := by
  let q : ℝ := (Fintype.card F : ℝ)
  have hsingle :
      sphereSpectralMass e E 0 ^ 2 ≤
        ∑ j : F, sphereSpectralMass e E j * sphereSpectralMass e E (r * j) := by
    simpa [sq] using Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (sphereSpectralMass_nonneg e E j)
        (sphereSpectralMass_nonneg e E (r * j)))
      (Finset.mem_univ (0 : F))
  have hα : (q ^ (3 * k) * sphereSpectralMass e E 0) ^ 2 =
      q ^ (6 * k) * sphereSpectralMass e E 0 ^ 2 := by rw [mul_pow, ← pow_mul]; congr 1; ring
  have hle : q ^ (6 * k) * sphereSpectralMass e E 0 ^ 2 ≤
      q ^ (6 * k) * ∑ j : F, sphereSpectralMass e E j * sphereSpectralMass e E (r * j) :=
    mul_le_mul_of_nonneg_left hsingle (by positivity)
  rw [sum_distCount_mul_eq_add_sum_dev E hr, sum_dev_mul_even_eq hF he hk E hr]
  change _ ≤ _ + (q ^ (6 * k) * _ - q ^ (2 * k - 1) * _)
  linarith

/-- **Iosevich–Koh–Rakhmonov even-dimensional quotient lower bound**: in even dimension
`d = 2 * k` (`1 ≤ k`) over a finite field `F` of odd characteristic, if `|E| ≥ 4 * |F| ^ k` and
`r ≠ 0`, then
`∑ t ≠ 0, distCount (r * t) E E * distCount t E E ≥ (5 / 48) * |E| ^ 4 / |F|`. -/
theorem sum_ne_zero_distCount_mul_even_ge (hF : ringChar F ≠ 2) {k : ℕ} (hk : 1 ≤ k)
    (E : Finset (Fin (2 * k) → F)) (hE : 4 * (Fintype.card F : ℝ) ^ k ≤ (E.card : ℝ))
    {r : F} (hr : r ≠ 0) :
    (5 / 48 : ℝ) * (E.card : ℝ) ^ 4 / (Fintype.card F : ℝ) ≤
      ∑ t ∈ Finset.univ.erase (0 : F),
        (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) := by
  let e := AddChar.FiniteField.stdAddChar F
  have he : e.IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F
  let q : ℝ := (Fintype.card F : ℝ)
  have hq3 : (3 : ℝ) ≤ q := three_le_card hF
  have hq_pos : 0 < q := by linarith
  have hE_nonneg : 0 ≤ (E.card : ℝ) := Nat.cast_nonneg _
  let α : ℝ := q ^ (3 * k) * sphereSpectralMass e E 0
  let β : ℝ := q ^ (k - 1) * (E.card : ℝ)
  have hα_nonneg : 0 ≤ α := mul_nonneg (by positivity) (sphereSpectralMass_nonneg e E 0)
  have hα_le : α ≤ q ^ k * (E.card : ℝ) := by
    have hspec := sphereSpectralMass_le_card_div he E 0
    calc α = q ^ (3 * k) * sphereSpectralMass e E 0 := rfl
      _ ≤ q ^ (3 * k) * ((E.card : ℝ) / q ^ (2 * k)) := by gcongr
      _ = q ^ k * (E.card : ℝ) := by
          rw [show 3 * k = k + 2 * k by ring, pow_add]
          field_simp [hq_pos.ne']
  have hβ_nonneg : 0 ≤ β := by positivity
  have hsum_all := sum_distCount_mul_even_ge hF he hk E hr
  have hsplit :
      ∑ t ∈ Finset.univ.erase (0 : F), (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) =
        ∑ t : F, (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) -
          (distCount (0 : F) E E : ℝ) ^ 2 := by
    have h0 := Finset.add_sum_erase (Finset.univ : Finset F)
      (fun t ↦ (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ)) (Finset.mem_univ (0 : F))
    rw [mul_zero, ← sq] at h0; linarith
  have hN0_eq : (distCount (0 : F) E E : ℝ) =
      (E.card : ℝ) ^ 2 / q + (quadraticChar F (-1) : ℝ) ^ k * (α - β) := by
    simpa [q, α, β] using distCount_zero_eq_even hF he hk E
  have hN0_nonneg : 0 ≤ (distCount (0 : F) E E : ℝ) := Nat.cast_nonneg _
  have hε_sq : ((quadraticChar F (-1) : ℝ) ^ k) ^ 2 = 1 := by
    have h1 : (quadraticChar F (-1) : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero' F))
    rw [← pow_mul, mul_comm k 2, pow_mul, h1, one_pow]
  have hM_sq : ((E.card : ℝ) ^ 2 / q) ^ 2 ≤ (1 / 3 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by
    have hq_inv : (1 / q : ℝ) ≤ 1 / 3 := (one_div_le_one_div hq_pos (by norm_num)).mpr hq3
    calc ((E.card : ℝ) ^ 2 / q) ^ 2 = ((E.card : ℝ) ^ 4 / q) * (1 / q) := by ring
      _ ≤ ((E.card : ℝ) ^ 4 / q) * (1 / 3) := by gcongr
      _ = (1 / 3 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by ring
  have hα_N0 : -(5 / 6 : ℝ) * ((E.card : ℝ) ^ 4 / q) ≤
      α ^ 2 - (distCount (0 : F) E E : ℝ) ^ 2 := by
    rcases sq_eq_one_iff.mp hε_sq with hε | hε
    · have hN0_le : (distCount (0 : F) E E : ℝ) ≤ (E.card : ℝ) ^ 2 / q + α := by
        rw [hN0_eq, hε, one_mul]; linarith
      have hN0_sq : (distCount (0 : F) E E : ℝ) ^ 2 ≤ ((E.card : ℝ) ^ 2 / q + α) ^ 2 := by gcongr
      have hα_E2 : α ≤ (1 / 4 : ℝ) * (E.card : ℝ) ^ 2 := by
        calc α ≤ q ^ k * (E.card : ℝ) := hα_le
          _ ≤ ((1 / 4 : ℝ) * (E.card : ℝ)) * (E.card : ℝ) := by gcongr; linarith
          _ = (1 / 4 : ℝ) * (E.card : ℝ) ^ 2 := by ring
      have hMα : 2 * ((E.card : ℝ) ^ 2 / q) * α ≤ (1 / 2 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by
        calc 2 * ((E.card : ℝ) ^ 2 / q) * α
            ≤ 2 * ((E.card : ℝ) ^ 2 / q) * ((1 / 4 : ℝ) * (E.card : ℝ) ^ 2) := by gcongr
          _ = (1 / 2 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by ring
      nlinarith
    · have hβ_le : β ≤ (1 / 4 : ℝ) * ((E.card : ℝ) ^ 2 / q) := by
        rw [show (1 / 4 : ℝ) * ((E.card : ℝ) ^ 2 / q) = (E.card : ℝ) ^ 2 / (4 * q) by ring,
          le_div_iff₀ (by positivity)]
        have hqβ : q * β = q ^ k * (E.card : ℝ) := by
          simp only [β]; rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
        calc β * (4 * q) = (4 * q ^ k) * (E.card : ℝ) := by linarith
          _ ≤ (E.card : ℝ) * (E.card : ℝ) := by gcongr
          _ = (E.card : ℝ) ^ 2 := (sq _).symm
      have hN0_le : (distCount (0 : F) E E : ℝ) ≤ (5 / 4 : ℝ) * ((E.card : ℝ) ^ 2 / q) := by
        rw [hN0_eq, hε]; linarith
      have hN0_sq : (distCount (0 : F) E E : ℝ) ^ 2 ≤ (25 / 48 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by
        calc (distCount (0 : F) E E : ℝ) ^ 2
            ≤ ((5 / 4 : ℝ) * ((E.card : ℝ) ^ 2 / q)) ^ 2 := by gcongr
          _ = (25 / 16 : ℝ) * ((E.card : ℝ) ^ 2 / q) ^ 2 := by ring
          _ ≤ (25 / 16 : ℝ) * ((1 / 3 : ℝ) * ((E.card : ℝ) ^ 4 / q)) := by gcongr
          _ = (25 / 48 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by ring
      nlinarith [sq_nonneg α, div_nonneg (pow_nonneg (Nat.cast_nonneg E.card) 4) hq_pos.le]
  have hsub_term : q ^ (2 * k - 1) * (E.card : ℝ) ^ 2 ≤ (1 / 16 : ℝ) * ((E.card : ℝ) ^ 4 / q) := by
    have hq2k : q ^ (2 * k) ≤ (1 / 16 : ℝ) * (E.card : ℝ) ^ 2 := by
      conv_lhs => rw [mul_comm 2 k, pow_mul]
      calc (q ^ k) ^ 2 ≤ ((1 / 4 : ℝ) * (E.card : ℝ)) ^ 2 := by gcongr; linarith
        _ = (1 / 16 : ℝ) * (E.card : ℝ) ^ 2 := by ring
    rw [show (1 / 16 : ℝ) * ((E.card : ℝ) ^ 4 / q) = (1 / 16 : ℝ) * (E.card : ℝ) ^ 4 / q by ring,
      le_div_iff₀ hq_pos]
    calc q ^ (2 * k - 1) * (E.card : ℝ) ^ 2 * q = q ^ (2 * k) * (E.card : ℝ) ^ 2 := by
          rw [mul_assoc, mul_comm ((E.card : ℝ) ^ 2) q, ← mul_assoc, ← pow_succ,
            show 2 * k - 1 + 1 = 2 * k by omega]
      _ ≤ (1 / 16 : ℝ) * (E.card : ℝ) ^ 2 * (E.card : ℝ) ^ 2 := by gcongr
      _ = (1 / 16 : ℝ) * (E.card : ℝ) ^ 4 := by ring
  rw [hsplit, mul_div_assoc]
  change (5 / 48 : ℝ) * ((E.card : ℝ) ^ 4 / q) ≤ _
  linarith

end EvenDimension

/-! ### Concrete witnesses and characteristic-2 sharpness -/

section Witnesses

/-- Over `ZMod 3` in dimension `3`, the proper subset `{x | x 0 ≠ 0}` has cardinality `18`
(`≥ (11 / 6) * 3 ^ 2`) and strictly positive quotient sum for every `r ≠ 0`. -/
theorem pos_sum_ne_zero_distCount_mul_zmod_three {r : ZMod 3} (hr : r ≠ 0) :
    let E : Finset (Fin 3 → ZMod 3) := Finset.univ.filter (fun x ↦ x 0 ≠ 0)
    (0 : ℝ) < ∑ t ∈ Finset.univ.erase (0 : ZMod 3),
      (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) := by
  intro E
  have hcard : E.card = 18 := by decide
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have hE : (11 / 6 : ℝ) * (Fintype.card (ZMod 3) : ℝ) ^ (1 + 1) ≤ (E.card : ℝ) := by
    rw [hcard, ZMod.card]; norm_num
  have hbound := sum_ne_zero_distCount_mul_odd_ge hchar 1 E hE hr
  have hpos : (0 : ℝ) < (2 / 363 : ℝ) * (E.card : ℝ) ^ 4 / (Fintype.card (ZMod 3) : ℝ) := by
    rw [hcard, ZMod.card]; norm_num
  exact lt_of_lt_of_le hpos hbound

/-- Over `ZMod 5` in dimension `2`, the proper subset `{x | x 0 ≠ 0}` has cardinality `20`
(`≥ 4 * 5 ^ 1`) and strictly positive quotient sum for every `r ≠ 0`. -/
theorem pos_sum_ne_zero_distCount_mul_zmod_five {r : ZMod 5} (hr : r ≠ 0) :
    let E : Finset (Fin 2 → ZMod 5) := Finset.univ.filter (fun x ↦ x 0 ≠ 0)
    (0 : ℝ) < ∑ t ∈ Finset.univ.erase (0 : ZMod 5),
      (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) := by
  intro E
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : E.card = 20 := by decide
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; norm_num
  have hE : 4 * (Fintype.card (ZMod 5) : ℝ) ^ 1 ≤ (E.card : ℝ) := by
    rw [hcard, ZMod.card]; norm_num
  have hbound := sum_ne_zero_distCount_mul_even_ge hchar (le_refl 1) E hE hr
  have hpos : (0 : ℝ) < (5 / 48 : ℝ) * (E.card : ℝ) ^ 4 / (Fintype.card (ZMod 5) : ℝ) := by
    rw [hcard, ZMod.card]; norm_num
  exact lt_of_lt_of_le hpos hbound

/-- **Characteristic-2 sharpness witness**: over `ZMod 2` in dimension `5 = 2 * 2 + 1`, the
even-parity hyperplane `E = {x : Fin 5 → ZMod 2 | ∑ i, x i = 0}` satisfies
`|E| = 16 ≥ (11 / 6) * 2 ^ 3`, yet every pair in `E × E` has `quadNormSq (x - y) = 0`, so
`∑_{t ≠ 0} N_{r t} N_t = 0` for all `r : ZMod 2`. This shows `ringChar F ≠ 2` in
`sum_ne_zero_distCount_mul_odd_ge` cannot be omitted. -/
theorem sum_ne_zero_distCount_mul_zmod_two_eq_zero :
    let E : Finset (Fin 5 → ZMod 2) := Finset.univ.filter (fun x ↦ ∑ i : Fin 5, x i = 0)
    (11 / 6 : ℝ) * (Fintype.card (ZMod 2) : ℝ) ^ (2 + 1) ≤ (E.card : ℝ) ∧
      ∀ r : ZMod 2,
        ∑ t ∈ Finset.univ.erase (0 : ZMod 2),
          (distCount (r * t) E E : ℝ) * (distCount t E E : ℝ) = 0 := by
  intro E
  have hcard : E.card = 16 := by decide
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [hcard, ZMod.card]; norm_num
  · have hsq_sub (a b : ZMod 2) : (a - b) ^ 2 = a + b := by revert a b; decide
    have hnorm0 {x y : Fin 5 → ZMod 2} (hx : x ∈ E) (hy : y ∈ E) :
        quadNormSq (x - y) = 0 := by
      have hx0 : ∑ i : Fin 5, x i = 0 := (Finset.mem_filter.mp hx).2
      have hy0 : ∑ i : Fin 5, y i = 0 := (Finset.mem_filter.mp hy).2
      simp only [quadNormSq_def, Pi.sub_apply, hsq_sub, Finset.sum_add_distrib, hx0, hy0,
        add_zero]
    have hcnt0 {t : ZMod 2} (ht : t ≠ 0) : distCount t E E = 0 := by
      rw [distCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [mem_distPairs_iff] at hp
      exact ht ((hnorm0 hp.1 hp.2.1).symm.trans hp.2.2).symm
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [hcnt0 (Finset.mem_erase.mp ht).1, Nat.cast_zero, mul_zero]

end Witnesses

end PaperLib.FiniteFieldDistance

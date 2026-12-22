module

public import PaperLib.Analysis.Fourier.CyclicDecimation
public import Mathlib.Analysis.InnerProductSpace.Basic

import PaperLib.Analysis.Fourier.CyclicPlancherel
import TauCeti.Data.ZMod.FinEquiv

/-!
# Rectangular Two-Dimensional DFT and Reduced Ray Projections on `ZMod N₁ × ZMod N₂`

Two-dimensional discrete Fourier analysis on $\mathbb{Z}/N_1\mathbb{Z} \times
\mathbb{Z}/N_2\mathbb{Z}$ (`ZMod N₁ × ZMod N₂`, `[NeZero N₁] [NeZero N₂]`) and reduction along
cyclic frequency rays: `ZMod.dft2D` with explicit inverse, iterated 1D factorization, conjugate
symmetry, 2D Parseval–Plancherel identity, and finite-range exponential sums; `ZMod.rayPeriod` and
the canonical surjective ray projection `ZMod.rayIndexHom` with uniform fiber cardinality
$N_1 N_2 / D$, character factorization, and decimation compatibility; `ZMod.reducedRaySignal` with
its ray DFT identity, pullback scaling, Parseval off-ray vanishing, and ray decimation law; and
concrete `[Nontrivial]` witnesses on $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$ and
$\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$.

## Main declarations

* `ZMod.dft2D`, `ZMod.dft2D_def`, `ZMod.dft2D_apply`, `ZMod.dft2D_symm_def`,
  `ZMod.dft2D_symm_apply`, `ZMod.dft2D_eq_iterated_dft`, `ZMod.dft2D_zero`,
  `ZMod.dft2D_apply_zero`, `ZMod.dft2D_real_neg`, `ZMod.dft2D_intCast_neg`,
  `ZMod.sum_norm_dft2D_sq_eq`, `ZMod.dft2D_eq_sum_Ico`, `ZMod.dft2D_symm_eq_sum_Ico`
* `ZMod.rayPeriod`, `ZMod.rayPeriod_def`, `ZMod.rayPeriod_pos`, `ZMod.instNeZeroRayPeriod`,
  `ZMod.rayPeriod_dvd_lcm`, `ZMod.rayPeriod_dvd_mul`, `ZMod.rayPeriod_eq_addOrderOf`,
  `ZMod.rayPeriod_zero_zero`, `ZMod.rayPeriod_nsmul_of_dvd`
* `ZMod.rayIndexHom`, `ZMod.rayIndexHom_def`, `ZMod.rayIndexHom_apply`, `ZMod.rayIndexHom_eq_iff`,
  `ZMod.rayIndexHom_surjective`, `ZMod.card_filter_rayIndexHom_eq`, `ZMod.stdAddChar_rayIndexHom`,
  `ZMod.cast_rayIndexHom_nsmul`
* `ZMod.reducedRaySignal`, `ZMod.reducedRaySignal_def`, `ZMod.reducedRaySignal_apply`,
  `ZMod.reducedRaySignal_zero`, `ZMod.reducedRaySignal_add`, `ZMod.reducedRaySignal_smul`,
  `ZMod.reducedRaySignal_map`, `ZMod.dft_reducedRaySignal`,
  `ZMod.reducedRaySignal_comp_rayIndexHom`, `ZMod.dft2D_comp_rayIndexHom_nsmul`,
  `ZMod.dft2D_comp_rayIndexHom_eq_zero_of_not_mem_zmultiples`,
  `ZMod.cyclicPeriodize_reducedRaySignal`
* `ZMod.rayPeriod_two_three_one_one`, `ZMod.card_filter_rayIndexHom_two_three`,
  `ZMod.rayIndexHom_two_three_values`, `ZMod.rayPeriod_four_six_two_two`,
  `ZMod.card_filter_rayIndexHom_four_six`, `ZMod.rayIndexHom_four_six_two_two_apply`,
  `ZMod.rayIndexHom_four_six_two_two_collision`

## References

* Arda Sahiner, Tolga Ergen, Batu Ozturkler, John Pauly, Morteza Mardani, et al., *Unraveling
  Attention via Convex Duality: Analysis and Interpretations of Vision Transformers*,
  arXiv:2205.08078 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ZMod

namespace ZMod

/-! ### Rectangular Two-Dimensional Discrete Fourier Transform -/

section RectangularDFT2D

variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

private lemma star_stdAddChar_aux {N : ℕ} [NeZero N] (a : ZMod N) :
    star (stdAddChar a) = stdAddChar (-a) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    Complex.star_def]

private lemma sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ x : ZMod N, f x = ∑ i ∈ Finset.range N, f (i : ZMod N) := by
  rw [show ∑ x : ZMod N, f x = ∑ x : ZMod N, f (x.val : ZMod N) by simp_rw [natCast_zmod_val],
    sum_val_eq_sum_range (fun i ↦ f (i : ZMod N))]

private lemma stdAddChar_natCast_mul_exp {N : ℕ} [NeZero N] (a b : ℕ) :
    stdAddChar (-((a : ZMod N) * (b : ZMod N))) =
      Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (N : ℂ))) := by
  rw [show -((a : ZMod N) * (b : ZMod N)) = (((-((a * b : ℕ) : ℤ)) : ℤ) : ZMod N) by
    push_cast; ring, stdAddChar_coe]; congr 1; push_cast; ring

private lemma stdAddChar_natCast_mul_exp_pos {N : ℕ} [NeZero N] (a b : ℕ) :
    stdAddChar ((a : ZMod N) * (b : ZMod N)) =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (N : ℂ))) := by
  rw [show ((a : ZMod N) * (b : ZMod N)) = (((a * b : ℕ) : ℤ) : ZMod N) by push_cast; rfl,
    stdAddChar_coe]; congr 1; push_cast; ring

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

private lemma aux_dft2D_eq_iterated (X : ZMod N₁ × ZMod N₂ → E) (k : ZMod N₁) (l : ZMod N₂) :
    (∑ p : ZMod N₁ × ZMod N₂, (stdAddChar (-(p.1 * k)) * stdAddChar (-(p.2 * l))) • X p) =
      𝓕 (fun m ↦ 𝓕 (fun n ↦ X (m, n)) l) k := by
  rw [Fintype.sum_prod_type, dft_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [dft_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun n _ ↦ mul_smul _ _ _

private lemma aux_dft2D_eq_iterated_right (X : ZMod N₁ × ZMod N₂ → E) (k : ZMod N₁) (l : ZMod N₂) :
    (∑ p : ZMod N₁ × ZMod N₂, (stdAddChar (-(p.1 * k)) * stdAddChar (-(p.2 * l))) • X p) =
      𝓕 (fun n ↦ 𝓕 (fun m ↦ X (m, n)) k) l := by
  rw [Fintype.sum_prod_type_right, dft_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dft_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [mul_comm (stdAddChar (-(m * k))), mul_smul]

private lemma aux_invDFT2D_eq_iterated (Y : ZMod N₁ × ZMod N₂ → E) (m : ZMod N₁) (n : ZMod N₂) :
    (((N₁ * N₂ : ℕ) : ℂ)⁻¹ • ∑ q : ZMod N₁ × ZMod N₂,
      (stdAddChar (m * q.1) * stdAddChar (n * q.2)) • Y q) =
        𝓕⁻ (fun k ↦ 𝓕⁻ (fun l ↦ Y (k, l)) n) m := by
  rw [Fintype.sum_prod_type, invDFT_apply]
  simp_rw [invDFT_apply, smul_comm (stdAddChar (_ * m)) (N₂ : ℂ)⁻¹, ← Finset.smul_sum, smul_smul]
  rw [show ((N₁ * N₂ : ℕ) : ℂ)⁻¹ = (N₁ : ℂ)⁻¹ * (N₂ : ℂ)⁻¹ by push_cast; ring]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_smul, mul_comm k m, mul_comm l n]

private lemma aux_invDFT2D_eq_iterated_right (Y : ZMod N₁ × ZMod N₂ → E) (m : ZMod N₁)
    (n : ZMod N₂) :
    (((N₁ * N₂ : ℕ) : ℂ)⁻¹ • ∑ q : ZMod N₁ × ZMod N₂,
      (stdAddChar (m * q.1) * stdAddChar (n * q.2)) • Y q) =
        𝓕⁻ (fun l ↦ 𝓕⁻ (fun k ↦ Y (k, l)) m) n := by
  rw [Fintype.sum_prod_type_right, invDFT_apply]
  simp_rw [invDFT_apply, smul_comm (stdAddChar (_ * n)) (N₁ : ℂ)⁻¹, ← Finset.smul_sum, smul_smul]
  rw [show ((N₁ * N₂ : ℕ) : ℂ)⁻¹ = (N₂ : ℂ)⁻¹ * (N₁ : ℂ)⁻¹ by push_cast; ring]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_comm (stdAddChar (m * k)), mul_smul, mul_comm l n, mul_comm k m]

/-- The rectangular two-dimensional discrete Fourier transform on
$\mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$, bundled as a $\mathbb{C}$-linear
equivalence. -/
noncomputable def dft2D : (ZMod N₁ × ZMod N₂ → E) ≃ₗ[ℂ] (ZMod N₁ × ZMod N₂ → E) where
  toFun X q :=
    ∑ p : ZMod N₁ × ZMod N₂, (stdAddChar (-(p.1 * q.1)) * stdAddChar (-(p.2 * q.2))) • X p
  invFun Y p :=
    ((N₁ * N₂ : ℕ) : ℂ)⁻¹ •
      ∑ q : ZMod N₁ × ZMod N₂, (stdAddChar (p.1 * q.1) * stdAddChar (p.2 * q.2)) • Y q
  map_add' _ _ := by ext q; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    ext q; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]
  left_inv X := by
    ext ⟨m, n⟩; dsimp only; rw [aux_invDFT2D_eq_iterated]
    have hinner : (fun k ↦ 𝓕⁻ (fun l ↦ ∑ p : ZMod N₁ × ZMod N₂,
        (stdAddChar (-(p.1 * k)) * stdAddChar (-(p.2 * l))) • X p) n) = 𝓕 (fun m' ↦ X (m', n)) := by
      ext k; simp_rw [aux_dft2D_eq_iterated_right X k]; exact congrFun (dft.symm_apply_apply _) n
    rw [hinner, dft.symm_apply_apply]
  right_inv Y := by
    ext ⟨k, l⟩; dsimp only; rw [aux_dft2D_eq_iterated]
    have hinner : (fun m ↦ 𝓕 (fun n ↦ ((N₁ * N₂ : ℕ) : ℂ)⁻¹ • ∑ q : ZMod N₁ × ZMod N₂,
        (stdAddChar (m * q.1) * stdAddChar (n * q.2)) • Y q) l) = 𝓕⁻ (fun k' ↦ Y (k', l)) := by
      ext m; simp_rw [aux_invDFT2D_eq_iterated_right Y m]; exact congrFun (dft.apply_symm_apply _) l
    rw [hinner, dft.apply_symm_apply]

/-- Function-level definitional formula for `ZMod.dft2D`. -/
theorem dft2D_def (X : ZMod N₁ × ZMod N₂ → E) :
    dft2D X = fun q ↦ ∑ p, (stdAddChar (-(p.1 * q.1)) * stdAddChar (-(p.2 * q.2))) • X p := by rfl

/-- Pointwise evaluation formula for `ZMod.dft2D`. -/
@[simp, grind =]
theorem dft2D_apply (X : ZMod N₁ × ZMod N₂ → E) (q : ZMod N₁ × ZMod N₂) :
    dft2D X q = ∑ p, (stdAddChar (-(p.1 * q.1)) * stdAddChar (-(p.2 * q.2))) • X p := by rfl

/-- Function-level definitional formula for `ZMod.dft2D.symm`. -/
theorem dft2D_symm_def (Y : ZMod N₁ × ZMod N₂ → E) :
    dft2D.symm Y = fun p ↦ ((N₁ * N₂ : ℕ) : ℂ)⁻¹ •
      ∑ q, (stdAddChar (p.1 * q.1) * stdAddChar (p.2 * q.2)) • Y q := by rfl

/-- Pointwise evaluation formula for `ZMod.dft2D.symm`. -/
@[simp, grind =]
theorem dft2D_symm_apply (Y : ZMod N₁ × ZMod N₂ → E) (p : ZMod N₁ × ZMod N₂) :
    dft2D.symm Y p = ((N₁ * N₂ : ℕ) : ℂ)⁻¹ •
      ∑ q, (stdAddChar (p.1 * q.1) * stdAddChar (p.2 * q.2)) • Y q := by rfl

/-- Separable factorization of `ZMod.dft2D` into iterated one-dimensional `ZMod.dft`. -/
theorem dft2D_eq_iterated_dft (X : ZMod N₁ × ZMod N₂ → E) (k : ZMod N₁) (l : ZMod N₂) :
    dft2D X (k, l) = 𝓕 (fun m ↦ 𝓕 (fun n ↦ X (m, n)) l) k := aux_dft2D_eq_iterated X k l

/-- The 2D DFT of the zero array vanishes identically. -/
theorem dft2D_zero : dft2D (0 : ZMod N₁ × ZMod N₂ → E) = 0 := dft2D.map_zero

/-- Evaluation of `ZMod.dft2D` at the zero frequency sums all array entries. -/
theorem dft2D_apply_zero (X : ZMod N₁ × ZMod N₂ → E) :
    dft2D X 0 = ∑ p : ZMod N₁ × ZMod N₂, X p := by simp [dft2D_apply]

/-- Finite-range complex-exponential sum representation of `ZMod.dft2D`. -/
theorem dft2D_eq_sum_Ico (X : ZMod N₁ × ZMod N₂ → E) (k : ZMod N₁) (l : ZMod N₂) :
    dft2D X (k, l) = ∑ m ∈ Finset.range N₁, ∑ n ∈ Finset.range N₂,
      Complex.exp (-2 * Real.pi * Complex.I *
        ((m : ℂ) * (k.val : ℂ) / (N₁ : ℂ) + (n : ℂ) * (l.val : ℂ) / (N₂ : ℂ))) • X (m, n) := by
  rw [dft2D_apply, Fintype.sum_prod_type, sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_zmod_eq_sum_range]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only; conv_lhs => rw [← natCast_zmod_val k, ← natCast_zmod_val l]
  rw [stdAddChar_natCast_mul_exp, stdAddChar_natCast_mul_exp, ← Complex.exp_add]; congr 2; ring

/-- Finite-range complex-exponential sum representation of `ZMod.dft2D.symm`. -/
theorem dft2D_symm_eq_sum_Ico (Y : ZMod N₁ × ZMod N₂ → E) (m : ZMod N₁) (n : ZMod N₂) :
    dft2D.symm Y (m, n) = ((N₁ * N₂ : ℕ) : ℂ)⁻¹ • ∑ k ∈ Finset.range N₁, ∑ l ∈ Finset.range N₂,
      Complex.exp (2 * Real.pi * Complex.I *
        ((m.val : ℂ) * (k : ℂ) / (N₁ : ℂ) + (n.val : ℂ) * (l : ℂ) / (N₂ : ℂ))) • Y (k, l) := by
  rw [dft2D_symm_apply, Fintype.sum_prod_type]; congr 1; rw [sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_zmod_eq_sum_range]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only; conv_lhs => rw [← natCast_zmod_val m, ← natCast_zmod_val n]
  rw [stdAddChar_natCast_mul_exp_pos, stdAddChar_natCast_mul_exp_pos, ← Complex.exp_add]
  congr 2; ring

end VectorSpace

/-- Conjugate symmetry of `ZMod.dft2D` for real-valued rectangular arrays. -/
theorem dft2D_real_neg (X : ZMod N₁ × ZMod N₂ → ℝ) (q : ZMod N₁ × ZMod N₂) :
    dft2D (fun p ↦ (X p : ℂ)) (-q) = star (dft2D (fun p ↦ (X p : ℂ)) q) := by
  rw [dft2D_apply, dft2D_apply, star_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, star_mul', star_mul', star_stdAddChar_aux, star_stdAddChar_aux,
    Complex.star_def, Complex.conj_ofReal, Prod.fst_neg, Prod.snd_neg, mul_neg, mul_neg, neg_neg,
    neg_neg]

/-- Conjugate symmetry of `ZMod.dft2D` for integer-valued rectangular arrays. -/
theorem dft2D_intCast_neg (X : ZMod N₁ × ZMod N₂ → ℤ) (q : ZMod N₁ × ZMod N₂) :
    dft2D (fun p ↦ (X p : ℂ)) (-q) = star (dft2D (fun p ↦ (X p : ℂ)) q) := by
  simpa only [Complex.ofReal_intCast] using dft2D_real_neg (fun p ↦ (X p : ℝ)) q

/-- Exact two-dimensional Parseval–Plancherel identity for `ZMod.dft2D` on any complex inner
product space. -/
theorem sum_norm_dft2D_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : ZMod N₁ × ZMod N₂ → E) :
    ∑ q : ZMod N₁ × ZMod N₂, ‖dft2D X q‖ ^ 2 =
      (N₁ * N₂ : ℝ) * ∑ p : ZMod N₁ × ZMod N₂, ‖X p‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right]
  have hl (l : ZMod N₂) : ∑ k : ZMod N₁, ‖dft2D X (k, l)‖ ^ 2 =
      (N₁ : ℝ) * ∑ m : ZMod N₁, ‖𝓕 (fun n ↦ X (m, n)) l‖ ^ 2 := by
    simp_rw [dft2D_eq_iterated_dft]; exact sum_norm_dft_sq_eq (fun m ↦ 𝓕 (fun n ↦ X (m, n)) l)
  simp_rw [hl, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hm (m : ZMod N₁) :
      ∑ l : ZMod N₂, ‖𝓕 (fun n ↦ X (m, n)) l‖ ^ 2 = (N₂ : ℝ) * ∑ n : ZMod N₂, ‖X (m, n)‖ ^ 2 :=
    sum_norm_dft_sq_eq (fun n ↦ X (m, n))
  simp_rw [hm, ← Finset.mul_sum, ← mul_assoc, Fintype.sum_prod_type]

end RectangularDFT2D

/-! ### Ray Period and Canonical Ray Projection Homomorphism -/

section RayPeriodAndProjection

/-- The ray period of $(k, l) \in \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$:
$D = \mathrm{lcm}(N_1/\gcd(\bar{k}, N_1), N_2/\gcd(\bar{l}, N_2))$. -/
def rayPeriod {N₁ N₂ : ℕ} (k : ZMod N₁) (l : ZMod N₂) : ℕ :=
  Nat.lcm (N₁ / Nat.gcd k.val N₁) (N₂ / Nat.gcd l.val N₂)

/-- Definitional formula for `ZMod.rayPeriod`. -/
theorem rayPeriod_def {N₁ N₂ : ℕ} (k : ZMod N₁) (l : ZMod N₂) :
    rayPeriod k l = Nat.lcm (N₁ / Nat.gcd k.val N₁) (N₂ / Nat.gcd l.val N₂) := by rfl

/-- The ray period $D = \mathrm{rayPeriod}(k, l)$ divides $\mathrm{lcm}(N_1, N_2)$. -/
theorem rayPeriod_dvd_lcm {N₁ N₂ : ℕ} (k : ZMod N₁) (l : ZMod N₂) :
    rayPeriod k l ∣ Nat.lcm N₁ N₂ :=
  Nat.lcm_dvd
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k.val N₁)).trans (Nat.dvd_lcm_left N₁ N₂))
    ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right l.val N₂)).trans (Nat.dvd_lcm_right N₁ N₂))

/-- The ray period $D = \mathrm{rayPeriod}(k, l)$ divides $N_1 N_2$. -/
theorem rayPeriod_dvd_mul {N₁ N₂ : ℕ} (k : ZMod N₁) (l : ZMod N₂) : rayPeriod k l ∣ N₁ * N₂ :=
  (rayPeriod_dvd_lcm k l).trans (Nat.lcm_dvd (dvd_mul_right N₁ N₂) (dvd_mul_left N₂ N₁))

private lemma lcm_eq_mul_div_gcd_right {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) :
    N₁ * (N₂ / Nat.gcd N₁ N₂) = Nat.lcm N₁ N₂ :=
  Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left N₂ hN₁) <| by
    rw [show Nat.gcd N₁ N₂ * (N₁ * (N₂ / Nat.gcd N₁ N₂)) =
      N₁ * (Nat.gcd N₁ N₂ * (N₂ / Nat.gcd N₁ N₂)) by ring,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right N₁ N₂), Nat.gcd_mul_lcm]

private lemma lcm_eq_mul_div_gcd_left {N₁ N₂ : ℕ} (hN₂ : 0 < N₂) :
    N₂ * (N₁ / Nat.gcd N₁ N₂) = Nat.lcm N₁ N₂ := by
  rw [Nat.lcm_comm, Nat.gcd_comm]; exact lcm_eq_mul_div_gcd_right hN₂

section RayPeriodProps

variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

private lemma div_gcd_pos {N : ℕ} [NeZero N] (k : ZMod N) : 0 < N / Nat.gcd k.val N :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.gcd_dvd_right k.val N))
    (Nat.gcd_pos_of_pos_right k.val (NeZero.pos N))

/-- The ray period of any frequency $(k, l)$ on a nontrivial torus is strictly positive. -/
theorem rayPeriod_pos (k : ZMod N₁) (l : ZMod N₂) : 0 < rayPeriod k l :=
  Nat.lcm_pos (div_gcd_pos k) (div_gcd_pos l)

/-- `NeZero` instance for `ZMod.rayPeriod k l`. -/
instance instNeZeroRayPeriod (k : ZMod N₁) (l : ZMod N₂) : NeZero (rayPeriod k l) :=
  ⟨(rayPeriod_pos k l).ne'⟩

private lemma nsmul_eq_zero_iff_div_gcd_dvd {N : ℕ} [NeZero N] (k : ZMod N) (r : ℕ) :
    r • k = 0 ↔ N / Nat.gcd k.val N ∣ r := by
  set d := Nat.gcd k.val N
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right k.val (NeZero.pos N)
  have hd_N := Nat.gcd_dvd_right k.val N; have hd_k := Nat.gcd_dvd_left k.val N
  rw [nsmul_eq_mul, ← natCast_zmod_val k, ← Nat.cast_mul, natCast_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨t * (k.val / d), ?_⟩⟩
  · have h1 : d * (N / d) ∣ d * (r * (k.val / d)) := by
      rwa [Nat.mul_div_cancel' hd_N, ← mul_assoc, mul_comm d r, mul_assoc, Nat.mul_div_cancel' hd_k]
    exact (Nat.coprime_div_gcd_div_gcd hd_pos).symm.dvd_of_dvd_mul_right
      ((Nat.mul_dvd_mul_iff_left hd_pos).mp h1)
  · rw [ht]
    calc N / d * t * k.val = N / d * t * (d * (k.val / d)) := by rw [Nat.mul_div_cancel' hd_k]
      _ = d * (N / d) * (t * (k.val / d)) := by ring
      _ = N * (t * (k.val / d)) := by rw [Nat.mul_div_cancel' hd_N]

/-- The ray period of $(k, l)$ equals the additive order of $(k, l)$ in
$\mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z}$. -/
theorem rayPeriod_eq_addOrderOf (k : ZMod N₁) (l : ZMod N₂) :
    rayPeriod k l = addOrderOf (k, l) := by
  have hiff (r : ℕ) : r • (k, l) = 0 ↔ rayPeriod k l ∣ r := by
    rw [Prod.smul_mk, Prod.mk_eq_zero, nsmul_eq_zero_iff_div_gcd_dvd,
      nsmul_eq_zero_iff_div_gcd_dvd, rayPeriod_def, Nat.lcm_dvd_iff]
  exact Nat.dvd_antisymm ((hiff _).mp (addOrderOf_nsmul_eq_zero (k, l)))
    (addOrderOf_dvd_of_nsmul_eq_zero ((hiff _).mpr (dvd_refl _)))

/-- The zero frequency $(0, 0)$ has ray period $1$. -/
@[simp]
theorem rayPeriod_zero_zero : rayPeriod (0 : ZMod N₁) (0 : ZMod N₂) = 1 := by
  rw [rayPeriod_def, val_zero, val_zero, Nat.gcd_zero_left, Nat.gcd_zero_left,
    Nat.div_self (NeZero.pos N₁), Nat.div_self (NeZero.pos N₂), Nat.lcm_self]

/-- Scaling $(k, l)$ by a divisor $d' \mid \mathrm{rayPeriod}(k, l)$ divides the ray period by
$d'$. -/
theorem rayPeriod_nsmul_of_dvd (k : ZMod N₁) (l : ZMod N₂) {d' : ℕ} (hd' : d' ∣ rayPeriod k l) :
    rayPeriod (d' • k) (d' • l) = rayPeriod k l / d' := by
  have hord := addOrderOf_nsmul' (k, l) (ne_zero_of_dvd_ne_zero (rayPeriod_pos k l).ne' hd')
  rw [rayPeriod_eq_addOrderOf, ← Prod.smul_mk, hord, ← rayPeriod_eq_addOrderOf,
    Nat.gcd_eq_right hd']

private lemma lcm_div_rayPeriod_eq_gcd (k : ZMod N₁) (l : ZMod N₂) :
    Nat.lcm N₁ N₂ / rayPeriod k l =
      Nat.gcd ((N₁ / Nat.gcd N₁ N₂) * Nat.gcd l.val N₂)
        ((N₂ / Nat.gcd N₁ N₂) * Nat.gcd k.val N₁) := by
  set g := Nat.gcd N₁ N₂; set d₁ := Nat.gcd k.val N₁; set d₂ := Nat.gcd l.val N₂
  set D₁ := N₁ / d₁; set D₂ := N₂ / d₂; let D := rayPeriod k l
  have hN₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right k.val N₁)
  have hN₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right l.val N₂)
  have hgN₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left N₁ N₂)
  have hgN₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right N₁ N₂)
  refine Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left N₂ (NeZero.pos N₁)) (rayPeriod_pos k l)) ?_
  calc g * D * (Nat.lcm N₁ N₂ / D)
      = N₁ * N₂ := by
          rw [mul_assoc, Nat.mul_div_cancel' (rayPeriod_dvd_lcm k l), Nat.gcd_mul_lcm]
    _ = D * (d₁ * d₂ * Nat.gcd D₁ D₂) := by
          have : d₁ * d₂ * (Nat.gcd D₁ D₂ * Nat.lcm D₁ D₂) = N₁ * N₂ := by
            rw [Nat.gcd_mul_lcm D₁ D₂, ← hN₁, ← hN₂]; ring
          change _ = Nat.lcm D₁ D₂ * _; linarith
    _ = D * Nat.gcd (N₁ * d₂) (N₂ * d₁) := by
          rw [← Nat.gcd_mul_left, show d₁ * d₂ * D₁ = N₁ * d₂ by rw [← hN₁]; ring,
            show d₁ * d₂ * D₂ = N₂ * d₁ by rw [← hN₂]; ring]
    _ = g * D * Nat.gcd (N₁ / g * d₂) (N₂ / g * d₁) := by
          rw [show D * Nat.gcd (N₁ * d₂) (N₂ * d₁) =
            D * (g * Nat.gcd (N₁ / g * d₂) (N₂ / g * d₁)) by
              rw [← Nat.gcd_mul_left g, ← mul_assoc, hgN₁, ← mul_assoc, hgN₂]]; ring

private lemma lcm_div_rayPeriod_pos (k : ZMod N₁) (l : ZMod N₂) :
    0 < Nat.lcm N₁ N₂ / rayPeriod k l :=
  Nat.div_pos
    (Nat.le_of_dvd (Nat.lcm_pos (NeZero.pos N₁) (NeZero.pos N₂)) (rayPeriod_dvd_lcm k l))
    (rayPeriod_pos k l)

private lemma lcm_div_rayPeriod_dvd_fst (k : ZMod N₁) (l : ZMod N₂) :
    Nat.lcm N₁ N₂ / rayPeriod k l ∣ k.val * (N₂ / Nat.gcd N₁ N₂) := by
  rw [lcm_div_rayPeriod_eq_gcd]
  exact (Nat.gcd_dvd_right _ _).trans
    (by rw [mul_comm]; exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left k.val N₁) _)

private lemma lcm_div_rayPeriod_dvd_snd (k : ZMod N₁) (l : ZMod N₂) :
    Nat.lcm N₁ N₂ / rayPeriod k l ∣ l.val * (N₁ / Nat.gcd N₁ N₂) := by
  rw [lcm_div_rayPeriod_eq_gcd]
  exact (Nat.gcd_dvd_left _ _).trans
    (by rw [mul_comm]; exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left l.val N₂) _)

private lemma rayCoeff_mul_mod_aux {N M D d v : ℕ} (hd_pos : 0 < d) (hd : d ∣ v * M)
    (hNM : N * M = d * D) : N * (v * M / d) = v * D :=
  Nat.eq_of_mul_eq_mul_left hd_pos <| by
    rw [show d * (N * (v * M / d)) = N * (d * (v * M / d)) by ring, Nat.mul_div_cancel' hd,
      show N * (v * M) = v * (N * M) by ring, hNM]; ring

private lemma rayCoeff_fst_mul_mod (k : ZMod N₁) (l : ZMod N₂) :
    N₁ * (k.val * (N₂ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / rayPeriod k l)) =
      k.val * rayPeriod k l :=
  rayCoeff_mul_mod_aux (lcm_div_rayPeriod_pos k l) (lcm_div_rayPeriod_dvd_fst k l)
    ((lcm_eq_mul_div_gcd_right (NeZero.pos N₁)).trans
      (Nat.div_mul_cancel (rayPeriod_dvd_lcm k l)).symm)

private lemma rayCoeff_snd_mul_mod (k : ZMod N₁) (l : ZMod N₂) :
    N₂ * (l.val * (N₁ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / rayPeriod k l)) =
      l.val * rayPeriod k l :=
  rayCoeff_mul_mod_aux (lcm_div_rayPeriod_pos k l) (lcm_div_rayPeriod_dvd_snd k l)
    ((lcm_eq_mul_div_gcd_left (NeZero.pos N₂)).trans
      (Nat.div_mul_cancel (rayPeriod_dvd_lcm k l)).symm)

private lemma rayIndex_div_eq_linear (k : ZMod N₁) (l : ZMod N₂) (m : ZMod N₁) (n : ZMod N₂) :
    (m.val * k.val * (N₂ / Nat.gcd N₁ N₂) + n.val * l.val * (N₁ / Nat.gcd N₁ N₂)) /
        (Nat.lcm N₁ N₂ / rayPeriod k l) =
      m.val * (k.val * (N₂ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / rayPeriod k l)) +
        n.val * (l.val * (N₁ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / rayPeriod k l)) := by
  let d := Nat.lcm N₁ N₂ / rayPeriod k l
  have h1 := Nat.mul_div_cancel' (lcm_div_rayPeriod_dvd_fst k l)
  have h2 := Nat.mul_div_cancel' (lcm_div_rayPeriod_dvd_snd k l)
  have hnum : m.val * k.val * (N₂ / Nat.gcd N₁ N₂) + n.val * l.val * (N₁ / Nat.gcd N₁ N₂) =
      d * (m.val * (k.val * (N₂ / Nat.gcd N₁ N₂) / d) +
        n.val * (l.val * (N₁ / Nat.gcd N₁ N₂) / d)) := by
    conv_lhs =>
      rw [show m.val * k.val * (N₂ / Nat.gcd N₁ N₂) = m.val * (k.val * (N₂ / Nat.gcd N₁ N₂)) by
        ring,
        show n.val * l.val * (N₁ / Nat.gcd N₁ N₂) = n.val * (l.val * (N₁ / Nat.gcd N₁ N₂)) by ring,
        ← h1, ← h2]
    ring
  exact hnum ▸ Nat.mul_div_cancel_left _ (lcm_div_rayPeriod_pos k l)

private lemma zmod_add_val_mul_eq {N D a : ℕ} [NeZero N] (hD : D ∣ N * a) (x y : ZMod N) :
    (((x + y).val * a : ℕ) : ZMod D) = ((x.val * a : ℕ) : ZMod D) + ((y.val * a : ℕ) : ZMod D) := by
  rw [← Nat.cast_add, ← add_mul, val_add, ZMod.natCast_eq_natCast_iff]
  obtain ⟨c, hc⟩ := hD
  have heq : (x.val + y.val) % N * a + D * (c * ((x.val + y.val) / N)) = (x.val + y.val) * a := by
    rw [show (x.val + y.val) % N * a + D * (c * ((x.val + y.val) / N)) =
      (x.val + y.val) % N * a + (D * c) * ((x.val + y.val) / N) by ring, ← hc,
      show (x.val + y.val) % N * a + N * a * ((x.val + y.val) / N) =
        ((x.val + y.val) % N + N * ((x.val + y.val) / N)) * a by ring, Nat.mod_add_div]
  rw [Nat.ModEq, ← heq, Nat.add_mul_mod_self_left]

/-- The canonical ray projection homomorphism
$\varphi_{k, l} \colon \mathbb{Z}/N_1\mathbb{Z} \times \mathbb{Z}/N_2\mathbb{Z} \to
\mathbb{Z}/\mathrm{rayPeriod}(k, l)\mathbb{Z}$, sending $(m, n)$ to
$((\bar{m}\bar{k} N_2' + \bar{n}\bar{l} N_1') / d) \bmod D$. -/
def rayIndexHom (k : ZMod N₁) (l : ZMod N₂) : (ZMod N₁ × ZMod N₂) →+ ZMod (rayPeriod k l) where
  toFun p :=
    (((p.1.val * k.val * (N₂ / Nat.gcd N₁ N₂) + p.2.val * l.val * (N₁ / Nat.gcd N₁ N₂)) /
        (Nat.lcm N₁ N₂ / rayPeriod k l) : ℕ) : ZMod (rayPeriod k l))
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, rayIndex_div_eq_linear, Nat.cast_add]
    have hD₁ : rayPeriod k l ∣
        N₁ * (k.val * (N₂ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / rayPeriod k l)) :=
      ⟨k.val, by rw [rayCoeff_fst_mul_mod, mul_comm]⟩
    have hD₂ : rayPeriod k l ∣
        N₂ * (l.val * (N₁ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / rayPeriod k l)) :=
      ⟨l.val, by rw [rayCoeff_snd_mul_mod, mul_comm]⟩
    rw [zmod_add_val_mul_eq hD₁, zmod_add_val_mul_eq hD₂]; ring

/-- Function-level definitional formula for `ZMod.rayIndexHom`. -/
theorem rayIndexHom_def (k : ZMod N₁) (l : ZMod N₂) :
    (rayIndexHom k l : ZMod N₁ × ZMod N₂ → ZMod (rayPeriod k l)) = fun p ↦
      (((p.1.val * k.val * (N₂ / Nat.gcd N₁ N₂) + p.2.val * l.val * (N₁ / Nat.gcd N₁ N₂)) /
          (Nat.lcm N₁ N₂ / rayPeriod k l) : ℕ) : ZMod (rayPeriod k l)) := by rfl

/-- Pointwise evaluation formula for `ZMod.rayIndexHom`. -/
@[simp, grind =]
theorem rayIndexHom_apply (k : ZMod N₁) (l : ZMod N₂) (p : ZMod N₁ × ZMod N₂) :
    rayIndexHom k l p =
      (((p.1.val * k.val * (N₂ / Nat.gcd N₁ N₂) + p.2.val * l.val * (N₁ / Nat.gcd N₁ N₂)) /
          (Nat.lcm N₁ N₂ / rayPeriod k l) : ℕ) : ZMod (rayPeriod k l)) := by rfl

/-- Equivalence between `ZMod.rayIndexHom k l (m, n) = j` and the linear congruence
$\bar{m}\bar{k} N_2' + \bar{n}\bar{l} N_1' \equiv \bar{j} d \pmod{\mathrm{lcm}(N_1, N_2)}$. -/
theorem rayIndexHom_eq_iff (k : ZMod N₁) (l : ZMod N₂) (p : ZMod N₁ × ZMod N₂)
    (j : ZMod (rayPeriod k l)) :
    rayIndexHom k l p = j ↔
      ((p.1.val * k.val * (N₂ / Nat.gcd N₁ N₂) +
          p.2.val * l.val * (N₁ / Nat.gcd N₁ N₂) : ℕ) : ZMod (Nat.lcm N₁ N₂)) =
        ((j.val * (Nat.lcm N₁ N₂ / rayPeriod k l) : ℕ) : ZMod (Nat.lcm N₁ N₂)) := by
  let num := p.1.val * k.val * (N₂ / Nat.gcd N₁ N₂) + p.2.val * l.val * (N₁ / Nat.gcd N₁ N₂)
  let D := rayPeriod k l; let d := Nat.lcm N₁ N₂ / D
  have hd_dvd : d ∣ num :=
    dvd_add (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (lcm_div_rayPeriod_dvd_fst k l) _)
      (by rw [mul_assoc]; exact dvd_mul_of_dvd_right (lcm_div_rayPeriod_dvd_snd k l) _)
  rw [rayIndexHom_apply]; conv_lhs => rw [← natCast_zmod_val j]
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff]
  change num / d ≡ j.val [MOD D] ↔ num ≡ j.val * d [MOD Nat.lcm N₁ N₂]
  rw [show Nat.lcm N₁ N₂ = D * d from (Nat.mul_div_cancel' (rayPeriod_dvd_lcm k l)).symm,
    Nat.ModEq, Nat.ModEq]
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.eq_of_mul_eq_mul_right (lcm_div_rayPeriod_pos k l) ?_⟩
  · rw [← Nat.div_mul_cancel hd_dvd, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, h]
  · rwa [← Nat.mul_mod_mul_right, ← Nat.mul_mod_mul_right, Nat.div_mul_cancel hd_dvd]

private lemma zmod_one_val_mul_eq {N a : ℕ} [NeZero N] (h1 : N = 1 → a = 0) :
    (1 : ZMod N).val * a = a := by
  rcases eq_or_ne N 1 with rfl | hN
  · simp [h1 rfl]
  · have : Fact (1 < N) := ⟨by have := NeZero.pos N; omega⟩; simp [ZMod.val_one]

private lemma rayIndexHom_intCast (k : ZMod N₁) (l : ZMod N₂) (z₁ z₂ : ℤ) :
    rayIndexHom k l ((z₁ : ZMod N₁), (z₂ : ZMod N₂)) =
      (z₁ : ZMod (rayPeriod k l)) *
          ((k.val * (N₂ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / rayPeriod k l) : ℕ) :
            ZMod (rayPeriod k l)) +
        (z₂ : ZMod (rayPeriod k l)) *
          ((l.val * (N₁ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / rayPeriod k l) : ℕ) :
            ZMod (rayPeriod k l)) := by
  have hpair : ((z₁ : ZMod N₁), (z₂ : ZMod N₂)) =
      z₁ • ((1 : ZMod N₁), (0 : ZMod N₂)) + z₂ • ((0 : ZMod N₁), (1 : ZMod N₂)) := by ext <;> simp
  rw [hpair, map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, rayIndexHom_apply,
    rayIndexHom_apply, rayIndex_div_eq_linear, rayIndex_div_eq_linear]
  simp only [val_zero, zero_mul, add_zero, zero_add]
  rw [zmod_one_val_mul_eq (fun h ↦ by have := k.val_lt; subst h; simp [show k.val = 0 by omega]),
    zmod_one_val_mul_eq (fun h ↦ by have := l.val_lt; subst h; simp [show l.val = 0 by omega])]

private lemma rayCoeff_factor_aux {v N M D d u : ℕ} (hd_pos : 0 < d) (hdv : d ∣ v * M)
    (hdu : d * u = M * Nat.gcd v N) (hNM : N * M = d * D) :
    v * M / d = v / Nat.gcd v N * u ∧ (N / Nat.gcd v N) * u = D := by
  refine ⟨Nat.eq_of_mul_eq_mul_left hd_pos ?_, Nat.eq_of_mul_eq_mul_left hd_pos ?_⟩
  · rw [Nat.mul_div_cancel' hdv,
      show d * (v / Nat.gcd v N * u) = v / Nat.gcd v N * (d * u) by ring, hdu,
      show v / Nat.gcd v N * (M * Nat.gcd v N) = v / Nat.gcd v N * Nat.gcd v N * M by ring,
      Nat.div_mul_cancel (Nat.gcd_dvd_left v N)]
  · rw [show d * (N / Nat.gcd v N * u) = N / Nat.gcd v N * (d * u) by ring, hdu,
      show N / Nat.gcd v N * (M * Nat.gcd v N) = Nat.gcd v N * (N / Nat.gcd v N) * M by ring,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right v N), hNM]

/-- Surjectivity of `ZMod.rayIndexHom`: every residue in $\mathbb{Z}/\mathrm{rayPeriod}(k, l)
\mathbb{Z}$ is attained by some $(m, n) \in \mathbb{Z}/N_1\mathbb{Z} \times
\mathbb{Z}/N_2\mathbb{Z}$. -/
theorem rayIndexHom_surjective (k : ZMod N₁) (l : ZMod N₂) :
    Function.Surjective (rayIndexHom k l) := by
  let g := Nat.gcd N₁ N₂; let d₁ := Nat.gcd k.val N₁; let d₂ := Nat.gcd l.val N₂
  let D := rayPeriod k l; let d := Nat.lcm N₁ N₂ / D
  let a₁ := k.val * (N₂ / g) / d; let a₂ := l.val * (N₁ / g) / d
  let u₁ := N₂ / g * d₁ / d; let u₂ := N₁ / g * d₂ / d
  have hd_pos : 0 < d := lcm_div_rayPeriod_pos k l
  have hd_eq : d = Nat.gcd (N₁ / g * d₂) (N₂ / g * d₁) := lcm_div_rayPeriod_eq_gcd k l
  have hu_cop : Nat.Coprime u₁ u₂ := by
    change Nat.Coprime (N₂ / g * d₁ / d) (N₁ / g * d₂ / d)
    rw [hd_eq]; exact (Nat.coprime_div_gcd_div_gcd (hd_eq ▸ hd_pos)).symm
  have hdD : Nat.lcm N₁ N₂ = d * D := (Nat.div_mul_cancel (rayPeriod_dvd_lcm k l)).symm
  obtain ⟨ha₁, hDu₁⟩ := rayCoeff_factor_aux hd_pos (lcm_div_rayPeriod_dvd_fst k l)
    (Nat.mul_div_cancel' (hd_eq ▸ Nat.gcd_dvd_right _ _))
    ((lcm_eq_mul_div_gcd_right (NeZero.pos N₁)).trans hdD)
  obtain ⟨ha₂, hDu₂⟩ := rayCoeff_factor_aux hd_pos (lcm_div_rayPeriod_dvd_snd k l)
    (Nat.mul_div_cancel' (hd_eq ▸ Nat.gcd_dvd_left _ _))
    ((lcm_eq_mul_div_gcd_left (NeZero.pos N₂)).trans hdD)
  have hgcd1 : Nat.gcd (Nat.gcd a₁ a₂) D = 1 := by
    by_contra hne; obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hcontra {v N a u : ℕ} (hN : 0 < N) (ha : a = v / Nat.gcd v N * u)
        (hDu : N / Nat.gcd v N * u = D) (hpa : p ∣ a) (hpD : p ∣ D) (hpu : ¬ p ∣ u) : False := by
      have hpQ : p ∣ N / Nat.gcd v N := (hp.dvd_mul.mp (hDu.symm ▸ hpD)).resolve_right hpu
      have hpv : ¬ p ∣ v / Nat.gcd v N := fun hv ↦ hp.not_dvd_one
        ((Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right v hN)).gcd_eq_one ▸
          Nat.dvd_gcd hv hpQ)
      exact (hp.dvd_mul.mp (ha ▸ hpa)).elim hpv hpu
    have hpD := hpdvd.trans (Nat.gcd_dvd_right _ _)
    by_cases hpu₁ : p ∣ u₁
    · exact hcontra (NeZero.pos N₂) ha₂ hDu₂
        (hpdvd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))) hpD
        fun h2 ↦ hp.not_dvd_one (hu_cop.gcd_eq_one ▸ Nat.dvd_gcd hpu₁ h2)
    · exact hcontra (NeZero.pos N₁) ha₁ hDu₁
        (hpdvd.trans ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))) hpD hpu₁
  let m₁ := Nat.gcd a₁ a₂; have hbez₁ := Nat.gcd_eq_gcd_ab a₁ a₂
  have hbez₂ : (1 : ℤ) = (m₁ : ℤ) * Nat.gcdA m₁ D + (D : ℤ) * Nat.gcdB m₁ D := by
    have h := Nat.gcd_eq_gcd_ab m₁ D; rwa [hgcd1, Nat.cast_one] at h
  let z₁ : ℤ := Nat.gcdA a₁ a₂ * Nat.gcdA m₁ D; let z₂ : ℤ := Nat.gcdB a₁ a₂ * Nat.gcdA m₁ D
  have h1 : rayIndexHom k l ((z₁ : ZMod N₁), (z₂ : ZMod N₂)) = 1 := by
    rw [rayIndexHom_intCast]
    have hcast := congrArg (fun t : ℤ ↦ (t : ZMod D)) hbez₂
    rw [hbez₁] at hcast; push_cast at hcast; rw [natCast_self, zero_mul, add_zero] at hcast
    rw [hcast]; push_cast [z₁, z₂]; ring
  intro j; refine ⟨j.val • ((z₁ : ZMod N₁), (z₂ : ZMod N₂)), ?_⟩
  rw [map_nsmul, h1, nsmul_eq_mul, mul_one, natCast_zmod_val]

/-- Every fiber of `ZMod.rayIndexHom k l` has cardinality $N_1 N_2 / \mathrm{rayPeriod}(k, l)$. -/
theorem card_filter_rayIndexHom_eq (k : ZMod N₁) (l : ZMod N₂) (j : ZMod (rayPeriod k l)) :
    (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ ↦ rayIndexHom k l p = j).card =
      N₁ * N₂ / rayPeriod k l := by
  have hsame (j' : ZMod (rayPeriod k l)) :
      (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ ↦ rayIndexHom k l p = j').card =
        (Finset.univ.filter fun p : ZMod N₁ × ZMod N₂ ↦ rayIndexHom k l p = 0).card := by
    obtain ⟨p₀, hp₀⟩ := rayIndexHom_surjective k l j'
    refine Finset.card_bij (fun p _ ↦ p - p₀) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [map_sub, hp, hp₀, sub_self]
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p + p₀, ?_, add_sub_cancel_right p p₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [map_add, hp, hp₀, zero_add]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (ZMod N₁ × ZMod N₂)))
    (t := Finset.univ) (f := rayIndexHom k l) fun _ _ ↦ Finset.mem_univ _
  simp_rw [hsame] at hsum
  rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card, Finset.sum_const, Finset.card_univ,
    ZMod.card, smul_eq_mul] at hsum
  rw [hsame j, hsum, Nat.mul_div_cancel_left _ (rayPeriod_pos k l)]

private lemma neg_mul_nsmul_eq {N : ℕ} [NeZero N] (a b : ZMod N) (t : ℕ) :
    -(a * (t • b)) = (((-((a.val * (t * b.val) : ℕ) : ℤ)) : ℤ) : ZMod N) := by
  conv_lhs => rw [nsmul_eq_mul, ← natCast_zmod_val a, ← natCast_zmod_val b]
  push_cast; rfl

/-- Character factorization along a frequency ray: pulling back the 1D Fourier character on
$\mathbb{Z}/\mathrm{rayPeriod}(k, l)\mathbb{Z}$ along `ZMod.rayIndexHom k l` equals the 2D product
character at $(rk, rl)$. -/
theorem stdAddChar_rayIndexHom (k : ZMod N₁) (l : ZMod N₂) (p : ZMod N₁ × ZMod N₂)
    (r : ZMod (rayPeriod k l)) :
    stdAddChar (-(rayIndexHom k l p * r)) =
      stdAddChar (-(p.1 * (r.val • k))) * stdAddChar (-(p.2 * (r.val • l))) := by
  let D := rayPeriod k l
  let a₁ := k.val * (N₂ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / D)
  let a₂ := l.val * (N₁ / Nat.gcd N₁ N₂) / (Nat.lcm N₁ N₂ / D)
  have hD : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rayPeriod_pos k l).ne'
  have hlhs : -(rayIndexHom k l p * r) =
      (((-((p.1.val * a₁ + p.2.val * a₂) * r.val : ℕ) : ℤ)) : ZMod D) := by
    rw [rayIndexHom_apply, rayIndex_div_eq_linear]; conv_lhs => rw [← natCast_zmod_val r]
    push_cast; rfl
  rw [hlhs, neg_mul_nsmul_eq p.1 k r.val, neg_mul_nsmul_eq p.2 l r.val, stdAddChar_coe,
    stdAddChar_coe, stdAddChar_coe, ← Complex.exp_add]; congr 1
  have ha₁_div : (a₁ : ℂ) / (D : ℂ) = (k.val : ℂ) / (N₁ : ℂ) := by
    rw [div_eq_div_iff hD (Nat.cast_ne_zero.mpr (NeZero.ne N₁)), mul_comm (a₁ : ℂ)]
    exact_mod_cast rayCoeff_fst_mul_mod k l
  have ha₂_div : (a₂ : ℂ) / (D : ℂ) = (l.val : ℂ) / (N₂ : ℂ) := by
    rw [div_eq_div_iff hD (Nat.cast_ne_zero.mpr (NeZero.ne N₂)), mul_comm (a₂ : ℂ)]
    exact_mod_cast rayCoeff_snd_mul_mod k l
  push_cast
  calc 2 * ↑Real.pi * Complex.I * -(((↑p.1.val * ↑a₁ + ↑p.2.val * ↑a₂) * ↑r.val)) / ↑D
      = 2 * ↑Real.pi * Complex.I *
          (-(↑p.1.val * ↑r.val * (↑a₁ / ↑D)) + -(↑p.2.val * ↑r.val * (↑a₂ / ↑D))) := by ring
    _ = 2 * ↑Real.pi * Complex.I * -(↑p.1.val * (↑r.val * ↑k.val)) / ↑N₁ +
          2 * ↑Real.pi * Complex.I * -(↑p.2.val * (↑r.val * ↑l.val)) / ↑N₂ := by
        rw [ha₁_div, ha₂_div]; ring

private lemma rayCoeff_cast_nsmul_aux {N M D' d d' e : ℕ} [NeZero N] (x : ZMod N)
    (hd_pos : 0 < d) (hd'_pos : 0 < d') (he : e = d * d') (hNM : N * M = e * D')
    (hd : d ∣ x.val * M) (he_dvd : e ∣ (d' • x).val * M) :
    ((x.val * M / d : ℕ) : ZMod D') = (((d' • x).val * M / e : ℕ) : ZMod D') := by
  have hval : (d' • x).val = d' * x.val % N := by
    rw [nsmul_eq_mul]; conv_lhs => rw [← natCast_zmod_val x]
    rw [← Nat.cast_mul, val_natCast]
  have hmod : (d' • x).val + N * (d' * x.val / N) = d' * x.val := hval ▸ Nat.mod_add_div _ _
  have heq : x.val * M / d = (d' • x).val * M / e + D' * (d' * x.val / N) :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_pos hd'_pos) <| by
      calc d * d' * (x.val * M / d) = d' * x.val * M := by
            rw [show d * d' * (x.val * M / d) = d' * (d * (x.val * M / d)) by ring,
              Nat.mul_div_cancel' hd]; ring
        _ = ((d' • x).val + N * (d' * x.val / N)) * M := by rw [hmod]
        _ = (d' • x).val * M + (N * M) * (d' * x.val / N) := by ring
        _ = e * ((d' • x).val * M / e) + (e * D') * (d' * x.val / N) := by
              rw [Nat.mul_div_cancel' he_dvd, hNM]
        _ = d * d' * ((d' • x).val * M / e + D' * (d' * x.val / N)) := by rw [he]; ring
  rw [heq, Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul, add_zero]

/-- Decimation compatibility of `ZMod.rayIndexHom`: reducing `ZMod.rayIndexHom k l p` modulo
$\mathrm{rayPeriod}(d' k, d' l) = \mathrm{rayPeriod}(k, l) / d'$ (for $d' \mid
\mathrm{rayPeriod}(k, l)$) recovers `ZMod.rayIndexHom (d' • k) (d' • l) p`. -/
theorem cast_rayIndexHom_nsmul (k : ZMod N₁) (l : ZMod N₂) {d' : ℕ}
    (hd' : d' ∣ rayPeriod k l) (p : ZMod N₁ × ZMod N₂) :
    (ZMod.cast (rayIndexHom k l p) : ZMod (rayPeriod (d' • k) (d' • l))) =
      rayIndexHom (d' • k) (d' • l) p := by
  let D := rayPeriod k l; let D' := rayPeriod (d' • k) (d' • l)
  let d := Nat.lcm N₁ N₂ / D; let e := Nat.lcm N₁ N₂ / D'
  have hD' : D' = D / d' := rayPeriod_nsmul_of_dvd k l hd'
  have hd'_pos : 0 < d' := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (rayPeriod_pos k l).ne' hd')
  have hD'_dvd : D' ∣ D := hD' ▸ Nat.div_dvd_of_dvd hd'
  have he : e = d * d' := Nat.eq_of_mul_eq_mul_right (rayPeriod_pos (d' • k) (d' • l)) <| by
    calc e * D' = Nat.lcm N₁ N₂ := Nat.div_mul_cancel (rayPeriod_dvd_lcm (d' • k) (d' • l))
      _ = d * D := (Nat.div_mul_cancel (rayPeriod_dvd_lcm k l)).symm
      _ = d * d' * D' := by rw [hD', mul_assoc, Nat.mul_div_cancel' hd']
  have heD' : Nat.lcm N₁ N₂ = e * D' :=
    (Nat.div_mul_cancel (rayPeriod_dvd_lcm (d' • k) (d' • l))).symm
  have hcoeff1 := rayCoeff_cast_nsmul_aux k (lcm_div_rayPeriod_pos k l) hd'_pos he
    ((lcm_eq_mul_div_gcd_right (NeZero.pos N₁)).trans heD')
    (lcm_div_rayPeriod_dvd_fst k l) (lcm_div_rayPeriod_dvd_fst (d' • k) (d' • l))
  have hcoeff2 := rayCoeff_cast_nsmul_aux l (lcm_div_rayPeriod_pos k l) hd'_pos he
    ((lcm_eq_mul_div_gcd_left (NeZero.pos N₂)).trans heD')
    (lcm_div_rayPeriod_dvd_snd k l) (lcm_div_rayPeriod_dvd_snd (d' • k) (d' • l))
  rw [rayIndexHom_apply, rayIndexHom_apply, cast_natCast hD'_dvd, rayIndex_div_eq_linear,
    rayIndex_div_eq_linear, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, hcoeff1, hcoeff2]

end RayPeriodProps
end RayPeriodAndProjection

/-! ### Reduced Ray Signal, Ray DFT Identity, Off-Ray Vanishing, and Ray Decimation -/

section ReducedRaySignal

variable {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]

section Basic

variable {M : Type*} [AddCommMonoid M]

/-- The reduced ray signal ($(k, l)$-subsignal) of $X \colon \mathbb{Z}/N_1\mathbb{Z} \times
\mathbb{Z}/N_2\mathbb{Z} \to M$, summing $X$ over each fiber of `ZMod.rayIndexHom k l`. -/
def reducedRaySignal (X : ZMod N₁ × ZMod N₂ → M) (k : ZMod N₁) (l : ZMod N₂)
    (j : ZMod (rayPeriod k l)) : M :=
  ∑ p ∈ Finset.univ.filter (fun p ↦ rayIndexHom k l p = j), X p

/-- Function-level definitional formula for `ZMod.reducedRaySignal`. -/
theorem reducedRaySignal_def (X : ZMod N₁ × ZMod N₂ → M) (k : ZMod N₁) (l : ZMod N₂) :
    reducedRaySignal X k l =
      fun j ↦ ∑ p ∈ Finset.univ.filter (fun p ↦ rayIndexHom k l p = j), X p := by rfl

/-- Pointwise evaluation formula for `ZMod.reducedRaySignal`. -/
@[simp, grind =]
theorem reducedRaySignal_apply (X : ZMod N₁ × ZMod N₂ → M) (k : ZMod N₁) (l : ZMod N₂)
    (j : ZMod (rayPeriod k l)) :
    reducedRaySignal X k l j =
      ∑ p ∈ Finset.univ.filter (fun p ↦ rayIndexHom k l p = j), X p := by rfl

/-- The reduced ray signal of the zero array vanishes identically. -/
@[simp]
theorem reducedRaySignal_zero (k : ZMod N₁) (l : ZMod N₂) :
    reducedRaySignal (0 : ZMod N₁ × ZMod N₂ → M) k l = 0 := by ext j; simp

/-- `ZMod.reducedRaySignal` is additive in the 2D array. -/
theorem reducedRaySignal_add (X Y : ZMod N₁ × ZMod N₂ → M) (k : ZMod N₁) (l : ZMod N₂) :
    reducedRaySignal (X + Y) k l = reducedRaySignal X k l + reducedRaySignal Y k l := by
  ext j; simp [Finset.sum_add_distrib]

/-- `ZMod.reducedRaySignal` commutes with distributive scalar multiplication. -/
theorem reducedRaySignal_smul {R : Type*} [DistribSMul R M] (r : R)
    (X : ZMod N₁ × ZMod N₂ → M) (k : ZMod N₁) (l : ZMod N₂) :
    reducedRaySignal (r • X) k l = r • reducedRaySignal X k l := by ext j; simp [Finset.smul_sum]

/-- `ZMod.reducedRaySignal` commutes with every additive monoid homomorphism. -/
theorem reducedRaySignal_map {M' : Type*} [AddCommMonoid M'] (f : M →+ M')
    (X : ZMod N₁ × ZMod N₂ → M) (k : ZMod N₁) (l : ZMod N₂) (j : ZMod (rayPeriod k l)) :
    reducedRaySignal (fun p ↦ f (X p)) k l j = f (reducedRaySignal X k l j) := by simp [map_sum]

/-- Pullback scaling: the reduced ray signal of $x \circ \varphi_{k, l}$ equals
$(N_1 N_2 / \mathrm{rayPeriod}(k, l)) \cdot x$. -/
theorem reducedRaySignal_comp_rayIndexHom (k : ZMod N₁) (l : ZMod N₂)
    (x : ZMod (rayPeriod k l) → M) (j : ZMod (rayPeriod k l)) :
    reducedRaySignal (fun p ↦ x (rayIndexHom k l p)) k l j = (N₁ * N₂ / rayPeriod k l) • x j := by
  rw [reducedRaySignal_apply,
    Finset.sum_congr rfl (g := fun _ ↦ x j) fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2],
    Finset.sum_const, card_filter_rayIndexHom_eq]

/-- Ray decimation law: cyclic periodization by $d' \mid \mathrm{rayPeriod}(k, l)$ of the
$(k, l)$-reduced ray signal equals the $(d' k, d' l)$-reduced ray signal. -/
theorem cyclicPeriodize_reducedRaySignal (X : ZMod N₁ × ZMod N₂ → M) (k : ZMod N₁) (l : ZMod N₂)
    {d' : ℕ} (hd' : d' ∣ rayPeriod k l) (j : ZMod (rayPeriod k l / d')) :
    cyclicPeriodize hd' (reducedRaySignal X k l) j =
      reducedRaySignal X (d' • k) (d' • l) (ZMod.cast j) := by
  have hD' := rayPeriod_nsmul_of_dvd k l hd'
  have : NeZero (rayPeriod k l / d') := hD' ▸ instNeZeroRayPeriod (d' • k) (d' • l)
  rw [cyclicPeriodize_def]; dsimp only; simp_rw [reducedRaySignal_apply]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨r, hr, hp⟩ ↦ ?_, fun hp ↦ ⟨rayIndexHom k l p, ?_, rfl⟩⟩
    · rw [← cast_rayIndexHom_nsmul k l hd' p, hp, ← hr, castHom_apply]
      rw [← natCast_val, ← natCast_val, ← natCast_val, val_natCast,
        ZMod.natCast_eq_natCast_iff, hD']
      exact (Nat.mod_modEq r.val (rayPeriod k l / d')).symm
    · rw [← cast_rayIndexHom_nsmul k l hd' p] at hp; rw [castHom_apply, ← natCast_val]
      have hval := congrArg ZMod.val hp
      rw [← natCast_val, ← natCast_val, val_natCast, val_natCast, hD',
        Nat.mod_eq_of_lt j.val_lt] at hval
      rw [← natCast_zmod_val j, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
        Nat.mod_eq_of_lt j.val_lt, hval]
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

end Basic

/-- Ray DFT identity: the 1D DFT of `ZMod.reducedRaySignal X k l` at frequency $r$ equals the 2D
DFT of $X$ at frequency $(rk, rl)$. -/
theorem dft_reducedRaySignal {E : Type*} [AddCommGroup E] [Module ℂ E]
    (X : ZMod N₁ × ZMod N₂ → E) (k : ZMod N₁) (l : ZMod N₂) (r : ZMod (rayPeriod k l)) :
    𝓕 (reducedRaySignal X k l) r = dft2D X (r.val • k, r.val • l) := by
  rw [dft_apply, dft2D_apply]; simp_rw [reducedRaySignal_apply, Finset.smul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := rayIndexHom k l) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hp ↦ ?_
  rw [← (Finset.mem_filter.mp hp).2, stdAddChar_rayIndexHom]

/-- On-ray DFT evaluation of $x \circ \varphi_{k, l}$:
$(\mathcal{F}_{\mathrm{2D}}(x \circ \varphi_{k, l}))(rk, rl) = (N_1 N_2 / D) (\mathcal{F} x)(r)$. -/
theorem dft2D_comp_rayIndexHom_nsmul (k : ZMod N₁) (l : ZMod N₂)
    (x : ZMod (rayPeriod k l) → ℂ) (r : ZMod (rayPeriod k l)) :
    dft2D (fun p ↦ x (rayIndexHom k l p)) (r.val • k, r.val • l) =
      ((N₁ * N₂ / rayPeriod k l : ℕ) : ℂ) * 𝓕 x r := by
  rw [← dft_reducedRaySignal]
  have hfn : reducedRaySignal (fun p ↦ x (rayIndexHom k l p)) k l =
      ((N₁ * N₂ / rayPeriod k l : ℕ) : ℂ) • x := by
    ext j; rw [reducedRaySignal_comp_rayIndexHom, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  rw [hfn, dft.map_smul, Pi.smul_apply, smul_eq_mul]

/-- Off-ray vanishing via 2D Parseval: the 2D DFT of $x \circ \varphi_{k, l}$ vanishes at every
frequency $q \notin \langle (k, l) \rangle$. -/
theorem dft2D_comp_rayIndexHom_eq_zero_of_not_mem_zmultiples (k : ZMod N₁) (l : ZMod N₂)
    (x : ZMod (rayPeriod k l) → ℂ) {q : ZMod N₁ × ZMod N₂}
    (hq : q ∉ AddSubgroup.zmultiples (k, l)) :
    dft2D (fun p ↦ x (rayIndexHom k l p)) q = 0 := by
  let D := rayPeriod k l; let M := N₁ * N₂ / D
  let X : ZMod N₁ × ZMod N₂ → ℂ := fun p ↦ x (rayIndexHom k l p)
  let f : ZMod D → ZMod N₁ × ZMod N₂ := fun r ↦ (r.val • k, r.val • l)
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
    have hdvd : (rayPeriod k l : ℤ) ∣ (r₁.val : ℤ) - (r₂.val : ℤ) := by
      rw [rayPeriod_eq_addOrderOf, addOrderOf_dvd_iff_zsmul_eq_zero, sub_zsmul, natCast_zsmul,
        natCast_zsmul, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr h
    have heq : (r₁.val : ZMod D) = (r₂.val : ZMod D) := by
      rw [← sub_eq_zero]; simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rwa [natCast_zmod_val, natCast_zmod_val] at heq
  let S : Finset (ZMod N₁ × ZMod N₂) := Finset.univ.image f
  have hqS : q ∉ S := fun hmem ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hmem; exact hq ⟨(r.val : ℤ), by simp [f]⟩
  have hsum_S : ∑ q' ∈ S, ‖dft2D X q'‖ ^ 2 = ((M : ℝ) ^ 2 * (D : ℝ)) * ∑ j : ZMod D, ‖x j‖ ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    have hterm (r : ZMod D) : ‖dft2D X (f r)‖ ^ 2 = (M : ℝ) ^ 2 * ‖𝓕 x r‖ ^ 2 := by
      change ‖dft2D X (r.val • k, r.val • l)‖ ^ 2 = _
      rw [dft2D_comp_rayIndexHom_nsmul, norm_mul, mul_pow, Complex.norm_natCast]
    simp_rw [hterm, ← Finset.mul_sum, sum_norm_dft_sq_eq]; ring
  have hsum_all : ∑ q' : ZMod N₁ × ZMod N₂, ‖dft2D X q'‖ ^ 2 =
      ((M : ℝ) ^ 2 * (D : ℝ)) * ∑ j : ZMod D, ‖x j‖ ^ 2 := by
    rw [sum_norm_dft2D_sq_eq, ← Finset.sum_fiberwise_of_maps_to (g := rayIndexHom k l)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    have hfib (j : ZMod D) : ∑ p ∈ Finset.univ.filter (fun p ↦ rayIndexHom k l p = j),
        ‖X p‖ ^ 2 = (M : ℝ) * ‖x j‖ ^ 2 := by
      simpa [reducedRaySignal_apply, X, nsmul_eq_mul] using
        reducedRaySignal_comp_rayIndexHom k l (fun j' ↦ ‖x j'‖ ^ 2) j
    have hMD : (N₁ * N₂ : ℝ) = (D : ℝ) * (M : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (rayPeriod_dvd_mul k l)).symm
    simp_rw [hfib, ← Finset.mul_sum, hMD]; ring
  have hcomp : ∑ q' ∈ Finset.univ \ S, ‖dft2D X q'‖ ^ 2 = 0 := by
    linarith [Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
      (f := fun q' ↦ ‖dft2D X q'‖ ^ 2), hsum_S, hsum_all]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hcomp q
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqS⟩)))

end ReducedRaySignal

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- On $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$, $(1, 1)$ has full ray period $6$. -/
theorem rayPeriod_two_three_one_one : rayPeriod (1 : ZMod 2) (1 : ZMod 3) = 6 := by decide

/-- Every fiber of `ZMod.rayIndexHom (1 : ZMod 2) (1 : ZMod 3)` has cardinality $1$. -/
theorem card_filter_rayIndexHom_two_three (j : ZMod (rayPeriod (1 : ZMod 2) (1 : ZMod 3))) :
    (Finset.univ.filter fun p : ZMod 2 × ZMod 3 ↦
      rayIndexHom (1 : ZMod 2) (1 : ZMod 3) p = j).card = 1 := by
  rw [card_filter_rayIndexHom_eq, rayPeriod_two_three_one_one]

/-- Explicit values of `ZMod.rayIndexHom (1 : ZMod 2) (1 : ZMod 3)` matching $3m + 2n \bmod 6$. -/
theorem rayIndexHom_two_three_values :
    rayIndexHom (1 : ZMod 2) (1 : ZMod 3) (0, 0) = 0 ∧
      rayIndexHom (1 : ZMod 2) (1 : ZMod 3) (0, 1) = 2 ∧
      rayIndexHom (1 : ZMod 2) (1 : ZMod 3) (0, 2) = 4 ∧
      rayIndexHom (1 : ZMod 2) (1 : ZMod 3) (1, 0) = 3 ∧
      rayIndexHom (1 : ZMod 2) (1 : ZMod 3) (1, 1) = 5 ∧
      rayIndexHom (1 : ZMod 2) (1 : ZMod 3) (1, 2) = 1 := by decide

/-- On $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$, $(2, 2)$ has ray period $6$. -/
theorem rayPeriod_four_six_two_two : rayPeriod (2 : ZMod 4) (2 : ZMod 6) = 6 := by decide

/-- Every fiber of `ZMod.rayIndexHom (2 : ZMod 4) (2 : ZMod 6)` has cardinality $4$. -/
theorem card_filter_rayIndexHom_four_six (j : ZMod (rayPeriod (2 : ZMod 4) (2 : ZMod 6))) :
    (Finset.univ.filter fun p : ZMod 4 × ZMod 6 ↦
      rayIndexHom (2 : ZMod 4) (2 : ZMod 6) p = j).card = 4 := by
  rw [card_filter_rayIndexHom_eq, rayPeriod_four_six_two_two]

/-- Closed-form evaluation of `ZMod.rayIndexHom (2 : ZMod 4) (2 : ZMod 6)` as
$(3\bar{m} + 2\bar{n}) \bmod 6$. -/
theorem rayIndexHom_four_six_two_two_apply (m : ZMod 4) (n : ZMod 6) :
    rayIndexHom (2 : ZMod 4) (2 : ZMod 6) (m, n) =
      ((3 * m.val + 2 * n.val : ℕ) : ZMod (rayPeriod (2 : ZMod 4) (2 : ZMod 6))) := by
  rw [rayIndexHom_apply, rayPeriod_four_six_two_two]
  congr 1; change (m.val * 2 * 3 + n.val * 2 * 2) / 2 = 3 * m.val + 2 * n.val; omega

/-- Non-injectivity witness: $(2, 3) \neq (0, 0)$ lies in the kernel fiber of
`ZMod.rayIndexHom (2 : ZMod 4) (2 : ZMod 6)`. -/
theorem rayIndexHom_four_six_two_two_collision :
    rayIndexHom (2 : ZMod 4) (2 : ZMod 6) (2, 3) =
      rayIndexHom (2 : ZMod 4) (2 : ZMod 6) (0, 0) := by decide

end Witnesses
end ZMod

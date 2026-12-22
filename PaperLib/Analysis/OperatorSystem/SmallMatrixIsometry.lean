module

public import PaperLib.Analysis.OperatorSystem.MatrixIsometry

import PaperLib.Analysis.OperatorSystem.MatrixIsometryCayley
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Small-Size Rigidity of Hermitian Matrix Order Isomorphisms

Dimension-threshold rigidity theorem for unital Hermitian order isomorphisms
$\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$: whenever $d \ge 2$ and
$r \le 2d - 2$, every unital Hermitian order isomorphism (and hence every unital `⋆`-preserving
spectral-norm isometry) is an easy matrix isometry, unitarily conjugate to
$A \mapsto A \oplus \psi(A)$ or $A \mapsto A^{\mathsf{T}} \oplus \psi(A)$.

## Main declarations

- `Matrix.IsHermitianOrderIso.isEasyMatrixIsometry_of_le_two_mul_sub_two`: for $d \ge 2$ and
  $r \le 2d - 2$, every unital Hermitian order isomorphism
  $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ is an easy matrix isometry.
- `Matrix.isEasyMatrixIsometry_of_cstarNorm_eq_of_le_two_mul_sub_two`: for $d \ge 2$ and
  $r \le 2d - 2$, every unital `⋆`-preserving `ℂ`-linear map preserving the C⋆-spectral norm on
  Hermitian matrices is an easy matrix isometry.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Matrix

section SmallSizeRigidity

private lemma mulVec_eq_zero_of_psd_dotProduct_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) {u : Fin n → ℂ}
    (hu : star u ⬝ᵥ (M *ᵥ u) = 0) : M *ᵥ u = 0 := by
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (show 0 ≤ CStarMatrix.ofMatrix M by rwa [CStarMatrix.nonneg_iff_posSemidef])
  let S : Matrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix.symm R
  have hMS : M = Sᴴ * S := by simpa [S] using congrArg CStarMatrix.ofMatrix.symm hR
  have h0 : star (S *ᵥ u) ⬝ᵥ (S *ᵥ u) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hMS]; exact hu
  rw [hMS, ← mulVec_mulVec, dotProduct_star_self_eq_zero.mp h0, mulVec_zero]

private lemma vecMulVec_self_mulVec' {n : ℕ} (u x : Fin n → ℂ) :
    vecMulVec u (star u) *ᵥ x = (star u ⬝ᵥ x) • u := by
  ext i
  change ∑ j : Fin n, u i * star (u j) * x j = (∑ j : Fin n, star (u j) * x j) * u i
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isHermitian_vecMulVec_self' {n : ℕ} (u : Fin n → ℂ) :
    (vecMulVec u (star u)).IsHermitian := by
  ext i j; simp [vecMulVec_apply, mul_comm]

private lemma posSemidef_vecMulVec_self' {n : ℕ} (u : Fin n → ℂ) :
    (vecMulVec u (star u)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_vecMulVec_self' u, fun x ↦ ?_⟩
  rw [vecMulVec_self_mulVec', dotProduct_smul, smul_eq_mul,
    show star x ⬝ᵥ u = star (star u ⬝ᵥ x) by simp [dotProduct, star_sum, mul_comm]]
  exact mul_star_self_nonneg (star u ⬝ᵥ x)

private lemma posSemidef_one_sub_two_vecMulVec' {n : ℕ} {u w : Fin n → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hw : star w ⬝ᵥ w = 1) (huw : star u ⬝ᵥ w = 0) :
    (1 - vecMulVec u (star u) - vecMulVec w (star w)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_one.sub (isHermitian_vecMulVec_self' u)).sub
    (isHermitian_vecMulVec_self' w), fun x ↦ ?_⟩
  have hwu : star w ⬝ᵥ u = 0 := by simpa [dotProduct, star_sum, mul_comm] using congrArg star huw
  let z : Fin n → ℂ := x - (star u ⬝ᵥ x) • u - (star w ⬝ᵥ x) • w
  have huz : star u ⬝ᵥ z = 0 := by simp [z, dotProduct_sub, dotProduct_smul, hu, huw]
  have hwz : star w ⬝ᵥ z = 0 := by simp [z, dotProduct_sub, dotProduct_smul, hw, hwu]
  have hxz : star x ⬝ᵥ z = star z ⬝ᵥ z := by
    conv_lhs => rw [show x = (star u ⬝ᵥ x) • u + (star w ⬝ᵥ x) • w + z by simp [z]]
    simp [star_add, star_smul, add_dotProduct, smul_dotProduct, huz, hwz]
  rw [sub_mulVec, sub_mulVec, one_mulVec, vecMulVec_self_mulVec', vecMulVec_self_mulVec', hxz]
  exact dotProduct_star_self_nonneg z

private lemma vecMulVec_single_star_single {d : ℕ} (i j : Fin d) :
    vecMulVec (Pi.single i (1 : ℂ)) (star (Pi.single j (1 : ℂ))) = Matrix.single i j 1 := by
  rw [Matrix.single_eq_single_vecMulVec_single]
  congr 1; ext b; by_cases h : b = j <;> simp [h]

private lemma conjTranspose_single_one {d : ℕ} (i j : Fin d) :
    (Matrix.single i j (1 : ℂ))ᴴ = Matrix.single j i 1 := by
  ext a b
  by_cases ha : j = a <;> by_cases hb : i = b <;>
    simp [conjTranspose_apply, Matrix.single, ha, hb]

private lemma star_dotProduct_comm {n : ℕ} (u v : Fin n → ℂ) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp [dotProduct, star_sum, mul_comm]

private lemma star_dotProduct_hermitian_mulVec {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.IsHermitian) (u v : Fin r → ℂ) :
    star (star u ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ u) := by
  have h : ∀ a b : Fin r, star (M a b) = M b a := fun a b ↦ congrArg (fun X ↦ X b a) hM.eq
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum, h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma star_mulVec_dotProduct_mulVec {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.IsHermitian) (x y : Fin r → ℂ) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (M *ᵥ y) := by
  have h : ∀ a b : Fin r, star (M a b) = M b a := fun a b ↦ congrArg (fun X ↦ X b a) hM.eq
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum, h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma eq_of_one_and_I_comb {x y a b : ℂ}
    (h1 : x + y = a) (hI : -Complex.I * x + Complex.I * y = b) :
    x = (a + Complex.I * b) / 2 ∧ y = (a - Complex.I * b) / 2 := by
  have hIb : Complex.I * (-Complex.I * x + Complex.I * y) = Complex.I * b :=
    congrArg (Complex.I * ·) hI
  have hdiff : x - y = Complex.I * b := by
    calc x - y = -(Complex.I * Complex.I) * x + (Complex.I * Complex.I) * y := by
          rw [Complex.I_mul_I]; ring
      _ = Complex.I * (-Complex.I * x + Complex.I * y) := by ring
      _ = Complex.I * b := hIb
  exact ⟨by linear_combination (h1 + hdiff) / 2, by linear_combination (h1 - hdiff) / 2⟩

private lemma eq_of_one_and_I_linear {x y u v : ℂ}
    (h1 : x + y = u + v) (hI : -Complex.I * x + Complex.I * y = -Complex.I * u + Complex.I * v) :
    x = u ∧ y = v := by
  obtain ⟨hx, hy⟩ := eq_of_one_and_I_comb h1 hI
  have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
  exact ⟨by rw [hx]; linear_combination -((u - v) / 2) * hII,
    by rw [hy]; linear_combination ((u - v) / 2) * hII⟩

private lemma phase_dichotomy {p q : ℂ}
    (h : ∀ ζ : ℂ, star ζ * ζ = 1 → star (star ζ * p + ζ * q) * (star ζ * p + ζ * q) = 1) :
    (star p * p = 1 ∧ q = 0) ∨ (p = 0 ∧ star q * q = 1) := by
  have hexp : ∀ {ζ : ℂ}, star ζ * ζ = 1 →
      star (star ζ * p + ζ * q) * (star ζ * p + ζ * q) =
        star p * p + star q * q + (star ζ * star ζ) * (p * star q) + (ζ * ζ) * (star p * q) := by
    intro ζ hζ
    simp only [star_add, star_mul, star_star]
    linear_combination (p * star p + q * star q) * hζ
  have h1 := h 1 (by simp)
  rw [hexp (by simp)] at h1
  simp only [star_one, mul_one, one_mul] at h1
  have hI_unit : star Complex.I * Complex.I = 1 := by simp
  have hI := h Complex.I hI_unit
  rw [hexp hI_unit, show star Complex.I = -Complex.I by simp, neg_mul_neg, Complex.I_mul_I] at hI
  have hsum : star p * p + star q * q = 1 := by linear_combination (h1 + hI) / 2
  have hre0 : p * star q + star p * q = 0 := by linear_combination (h1 - hI) / 2
  let c : ℝ := 1 / Real.sqrt 2
  have hc2_real : c * c = 1 / 2 := by
    dsimp only [c]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hc2 : (c : ℂ) * (c : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, hc2_real]; simp
  let ω : ℂ := (c : ℂ) + Complex.I * (c : ℂ)
  have hω_sq : ω * ω = Complex.I := by
    calc ω * ω = (c : ℂ) * (c : ℂ) * (1 + Complex.I * Complex.I) +
          2 * ((c : ℂ) * (c : ℂ)) * Complex.I := by dsimp only [ω]; ring
      _ = Complex.I := by rw [Complex.I_mul_I, hc2]; ring
  have hω_unit : star ω * ω = 1 := by
    have hstar_ω : star ω = (c : ℂ) - Complex.I * (c : ℂ) := by simp [ω, sub_eq_add_neg]
    calc star ω * ω = (c : ℂ) * (c : ℂ) * (1 - Complex.I * Complex.I) := by
          rw [hstar_ω]; dsimp only [ω]; ring
      _ = 1 := by rw [Complex.I_mul_I, hc2]; ring
  have hω := h ω hω_unit
  rw [hexp hω_unit, ← star_mul, hω_sq, show star Complex.I = -Complex.I by simp, hsum] at hω
  have him_comb : -Complex.I * (p * star q) + Complex.I * (star p * q) = 0 := by
    linear_combination hω
  have hpq0 : star p * q = 0 := by simpa using (eq_of_one_and_I_comb hre0 him_comb).2
  rcases mul_eq_zero.mp hpq0 with hp0 | hq0
  · right; have hp : p = 0 := star_eq_zero.mp hp0; refine ⟨hp, by simpa [hp] using hsum⟩
  · left; refine ⟨by simpa [hq0] using hsum, hq0⟩

private lemma off_diag_quadratic_eq_zero {d r : ℕ}
    {ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hψ_iso : IsHermitianOrderIso ψ)
    {ξ : Fin d → EuclideanSpace ℂ (Fin r)}
    (hξ_dot : ∀ j k : Fin d, star (ξ j).ofLp ⬝ᵥ (ξ k).ofLp = if j = k then 1 else 0)
    (hψ_diag : ∀ i s : Fin d,
      ψ (Matrix.single i i 1) *ᵥ (ξ s).ofLp = if i = s then (ξ i).ofLp else 0)
    {i j : Fin d} (hij : i ≠ j) (m : Fin d) :
    star (ξ m).ofLp ⬝ᵥ (ψ (Matrix.single i j 1) *ᵥ (ξ m).ofLp) = 0 := by
  suffices hH0 : ∀ ζ : ℂ, star ζ * ζ = 1 →
      star (ξ m).ofLp ⬝ᵥ
        (ψ (star ζ • Matrix.single i j 1 + ζ • Matrix.single j i 1) *ᵥ (ξ m).ofLp) = 0 by
    have h1 := hH0 1 (by simp)
    have hI := hH0 Complex.I (by simp)
    rw [star_one, one_smul, one_smul, map_add, add_mulVec, dotProduct_add] at h1
    rw [show star Complex.I = -Complex.I by simp, map_add, map_smul, map_smul, add_mulVec,
      smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hI
    simpa using (eq_of_one_and_I_comb h1 hI).1
  intro ζ hζ
  let H := star ζ • Matrix.single i j (1 : ℂ) + ζ • Matrix.single j i 1
  have hpsd_t : ∀ t : ℝ, 0 < t →
      ((t : ℂ) • Matrix.single i i (1 : ℂ) + ((t⁻¹ : ℝ) : ℂ) • Matrix.single j j 1 - H).PosSemidef ∧
      ((t : ℂ) • Matrix.single i i (1 : ℂ) +
        ((t⁻¹ : ℝ) : ℂ) • Matrix.single j j 1 + H).PosSemidef := by
    intro t ht
    let s := Real.sqrt t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
    have hs2_real : s * s = t := Real.mul_self_sqrt ht.le
    have hs2 : (s : ℂ) * (s : ℂ) = (t : ℂ) := by exact_mod_cast hs2_real
    have hsi2 : (s⁻¹ : ℂ) * (s⁻¹ : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
      have hreal : s⁻¹ * s⁻¹ = t⁻¹ := by rw [← mul_inv, hs2_real]
      exact_mod_cast hreal
    have hssi : (s : ℂ) * (s⁻¹ : ℂ) = 1 :=
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    let um : Fin d → ℂ := (s : ℂ) • Pi.single i 1 - ((s⁻¹ : ℂ) * ζ) • Pi.single j 1
    let up : Fin d → ℂ := (s : ℂ) • Pi.single i 1 + ((s⁻¹ : ℂ) * ζ) • Pi.single j 1
    have hm_eq :
        (t : ℂ) • Matrix.single i i (1 : ℂ) + ((t⁻¹ : ℝ) : ℂ) • Matrix.single j j 1 - H =
          vecMulVec um (star um) := by
      symm
      calc vecMulVec um (star um)
          = ((s : ℂ) * (s : ℂ)) • vecMulVec (Pi.single i 1) (star (Pi.single i 1)) -
            ((s : ℂ) * (s⁻¹ : ℂ) * star ζ) • vecMulVec (Pi.single i 1) (star (Pi.single j 1)) -
            ((s⁻¹ : ℂ) * (s : ℂ) * ζ) • vecMulVec (Pi.single j 1) (star (Pi.single i 1)) +
            ((s⁻¹ : ℂ) * (s⁻¹ : ℂ) * (star ζ * ζ)) •
              vecMulVec (Pi.single j 1) (star (Pi.single j 1)) := by
            ext a b
            simp only [um, Pi.sub_apply, Pi.smul_apply, star_sub, star_smul, star_mul, star_inv₀,
              vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal]
            ring
        _ = (t : ℂ) • Matrix.single i i 1 + ((t⁻¹ : ℝ) : ℂ) • Matrix.single j j 1 - H := by
            rw [vecMulVec_single_star_single, vecMulVec_single_star_single,
              vecMulVec_single_star_single, vecMulVec_single_star_single,
              hs2, hsi2, hssi, show (s⁻¹ : ℂ) * (s : ℂ) = 1 by rw [mul_comm, hssi], hζ]
            ext a b; simp [H, Matrix.add_apply, Matrix.sub_apply]; ring
    have hp_eq :
        (t : ℂ) • Matrix.single i i (1 : ℂ) + ((t⁻¹ : ℝ) : ℂ) • Matrix.single j j 1 + H =
          vecMulVec up (star up) := by
      symm
      calc vecMulVec up (star up)
          = ((s : ℂ) * (s : ℂ)) • vecMulVec (Pi.single i 1) (star (Pi.single i 1)) +
            ((s : ℂ) * (s⁻¹ : ℂ) * star ζ) • vecMulVec (Pi.single i 1) (star (Pi.single j 1)) +
            ((s⁻¹ : ℂ) * (s : ℂ) * ζ) • vecMulVec (Pi.single j 1) (star (Pi.single i 1)) +
            ((s⁻¹ : ℂ) * (s⁻¹ : ℂ) * (star ζ * ζ)) •
              vecMulVec (Pi.single j 1) (star (Pi.single j 1)) := by
            ext a b
            simp only [up, Pi.add_apply, Pi.smul_apply, star_add, star_smul, star_mul, star_inv₀,
              vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal]
            ring
        _ = (t : ℂ) • Matrix.single i i 1 + ((t⁻¹ : ℝ) : ℂ) • Matrix.single j j 1 + H := by
            rw [vecMulVec_single_star_single, vecMulVec_single_star_single,
              vecMulVec_single_star_single, vecMulVec_single_star_single,
              hs2, hsi2, hssi, show (s⁻¹ : ℂ) * (s : ℂ) = 1 by rw [mul_comm, hssi], hζ]
            ext a b; simp [H, Matrix.add_apply]; ring
    exact ⟨hm_eq ▸ posSemidef_vecMulVec_self' um, hp_eq ▸ posSemidef_vecMulVec_self' up⟩
  have hH_herm : H.IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_single_one, conjTranspose_single_one, star_star, add_comm]
  have hq_real : (star (ξ m).ofLp ⬝ᵥ (ψ H *ᵥ (ξ m).ofLp)).im = 0 := by
    have hself :=
      star_dotProduct_hermitian_mulVec (hψ_iso.isHermitian_map hH_herm) (ξ m).ofLp (ξ m).ofLp
    have him := congrArg Complex.im hself
    simp only [Complex.star_def, Complex.conj_im] at him; linarith
  suffices hre0 : |(star (ξ m).ofLp ⬝ᵥ (ψ H *ᵥ (ξ m).ofLp)).re| ≤ 0 by
    exact Complex.ext (abs_nonpos_iff.mp hre0) hq_real
  by_contra hpos; push Not at hpos
  set r0 := |(star (ξ m).ofLp ⬝ᵥ (ψ H *ᵥ (ξ m).ofLp)).re|
  by_cases hmi : m = i
  · subst hmi
    obtain ⟨hpm, hpp⟩ := hpsd_t (r0 / 2) (by linarith)
    have h1 := ((hψ_iso.posSemidef_iff_of_all _).mp hpm).dotProduct_mulVec_nonneg (ξ m).ofLp
    have h2 := ((hψ_iso.posSemidef_iff_of_all _).mp hpp).dotProduct_mulVec_nonneg (ξ m).ofLp
    simp only [map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec, hψ_diag,
      hij.symm, ↓reduceIte, smul_zero, add_zero, dotProduct_sub, dotProduct_add, dotProduct_smul,
      hξ_dot, smul_eq_mul, mul_one] at h1 h2
    have hr1 := (Complex.nonneg_iff.mp h1).1
    have hr2 := (Complex.nonneg_iff.mp h2).1
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hr1 hr2
    have habs : r0 ≤ r0 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · by_cases hmj : m = j
    · subst hmj
      obtain ⟨hpm, hpp⟩ := hpsd_t ((r0 / 2)⁻¹) (inv_pos.mpr (by linarith))
      have h1 := ((hψ_iso.posSemidef_iff_of_all _).mp hpm).dotProduct_mulVec_nonneg (ξ m).ofLp
      have h2 := ((hψ_iso.posSemidef_iff_of_all _).mp hpp).dotProduct_mulVec_nonneg (ξ m).ofLp
      simp only [inv_inv, map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec,
        hψ_diag, hij, ↓reduceIte, smul_zero, zero_add, dotProduct_sub, dotProduct_add,
        dotProduct_smul, hξ_dot, smul_eq_mul, mul_one] at h1 h2
      have hr1 := (Complex.nonneg_iff.mp h1).1
      have hr2 := (Complex.nonneg_iff.mp h2).1
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hr1 hr2
      have habs : r0 ≤ r0 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · obtain ⟨hpm, hpp⟩ := hpsd_t 1 one_pos
      have h1 := ((hψ_iso.posSemidef_iff_of_all _).mp hpm).dotProduct_mulVec_nonneg (ξ m).ofLp
      have h2 := ((hψ_iso.posSemidef_iff_of_all _).mp hpp).dotProduct_mulVec_nonneg (ξ m).ofLp
      simp only [inv_one, Complex.ofReal_one, one_smul, map_sub, map_add, sub_mulVec, add_mulVec,
        hψ_diag, Ne.symm hmi, Ne.symm hmj, ↓reduceIte, add_zero, zero_sub, zero_add] at h1 h2
      have hr1 := (Complex.nonneg_iff.mp h1).1
      have hr2 := (Complex.nonneg_iff.mp h2).1
      simp only [dotProduct_neg, Complex.neg_re] at hr1
      have habs : r0 ≤ 0 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith

private lemma pair_matrixUnit_structure {d r : ℕ}
    {ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hψ_iso : IsHermitianOrderIso ψ)
    {ξ : Fin d → EuclideanSpace ℂ (Fin r)}
    (hξ_ortho : Orthonormal ℂ ξ)
    (hξ_dot : ∀ j k : Fin d, star (ξ j).ofLp ⬝ᵥ (ξ k).ofLp = if j = k then 1 else 0)
    (hψ_diag : ∀ i s : Fin d,
      ψ (Matrix.single i i 1) *ᵥ (ξ s).ofLp = if i = s then (ξ i).ofLp else 0)
    {j k : Fin d} (hjk : j < k)
    (hψ2_jk :
      Module.finrank ℂ (eigenspaceOne (ψ (Matrix.single j j 1 + Matrix.single k k 1))) = 2) :
    let p_jk := star (ξ j).ofLp ⬝ᵥ (ψ (Matrix.single j k 1) *ᵥ (ξ k).ofLp)
    let q_jk := star (ξ j).ofLp ⬝ᵥ (ψ (Matrix.single k j 1) *ᵥ (ξ k).ofLp)
    ((star p_jk * p_jk = 1 ∧ q_jk = 0) ∨ (p_jk = 0 ∧ star q_jk * q_jk = 1)) ∧
    (∀ s : Fin d, ψ (Matrix.single j k 1) *ᵥ (ξ s).ofLp =
      if s = k then p_jk • (ξ j).ofLp else if s = j then star q_jk • (ξ k).ofLp else 0) ∧
    (∀ s : Fin d, ψ (Matrix.single k j 1) *ᵥ (ξ s).ofLp =
      if s = k then q_jk • (ξ j).ofLp else if s = j then star p_jk • (ξ k).ofLp else 0) := by
  dsimp only
  let p_jk := star (ξ j).ofLp ⬝ᵥ (ψ (Matrix.single j k 1) *ᵥ (ξ k).ofLp)
  let q_jk := star (ξ j).ofLp ⬝ᵥ (ψ (Matrix.single k j 1) *ᵥ (ξ k).ofLp)
  have hjk_ne : j ≠ k := ne_of_lt hjk
  have hsingle_vec : ∀ i : Fin d,
      Matrix.single i i (1 : ℂ) = vecMulVec (Pi.single i 1) (star (Pi.single i 1)) :=
    fun i ↦ (vecMulVec_single_star_single i i).symm
  let E2 := eigenspaceOne (ψ (Matrix.single j j 1 + Matrix.single k k 1))
  let S2 : Submodule ℂ (EuclideanSpace ℂ (Fin r)) :=
    Submodule.span ℂ ({ξ j, ξ k} : Set (EuclideanSpace ℂ (Fin r)))
  have hS2_le : S2 ≤ E2 := by
    rw [Submodule.span_le]; rintro x (rfl | rfl)
    · exact mem_eigenspaceOne_iff.mpr (by
        rw [map_add, add_mulVec, hψ_diag j j, hψ_diag k j]; simp [hjk_ne.symm])
    · exact mem_eigenspaceOne_iff.mpr (by
        rw [map_add, add_mulVec, hψ_diag j k, hψ_diag k k]; simp [hjk_ne])
  have hS2_eq : S2 = E2 := Submodule.eq_of_le_of_finrank_eq hS2_le (by
    rw [hψ2_jk]
    have hli2 : LinearIndependent ℂ ![ξ j, ξ k] := by
      refine (orthonormal_iff_ite.mpr fun a b ↦ ?_).linearIndependent
      fin_cases a <;> fin_cases b
      · simpa using orthonormal_iff_ite.mp hξ_ortho j j
      · simpa [hjk_ne] using orthonormal_iff_ite.mp hξ_ortho j k
      · simpa [hjk_ne.symm] using orthonormal_iff_ite.mp hξ_ortho k j
      · simpa using orthonormal_iff_ite.mp hξ_ortho k k
    have hrange : Set.range ![ξ j, ξ k] = ({ξ j, ξ k} : Set _) := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    have hfin := finrank_span_eq_card hli2
    rwa [hrange, Fintype.card_fin] at hfin)
  have hH_bound : ∀ ζ : ℂ, star ζ * ζ = 1 →
      let H := star ζ • Matrix.single j k (1 : ℂ) + ζ • Matrix.single k j 1
      let P := Matrix.single j j (1 : ℂ) + Matrix.single k k 1
      H.IsHermitian ∧ (P - H).PosSemidef ∧ (P + H).PosSemidef := by
    intro ζ hζ; dsimp only
    let u_plus : Fin d → ℂ := Pi.single j 1 + ζ • Pi.single k 1
    let u_minus : Fin d → ℂ := Pi.single j 1 - ζ • Pi.single k 1
    have hp_eq : Matrix.single j j (1 : ℂ) + Matrix.single k k 1 +
        (star ζ • Matrix.single j k 1 + ζ • Matrix.single k j 1) =
        vecMulVec u_plus (star u_plus) := by
      symm
      calc vecMulVec u_plus (star u_plus)
          = vecMulVec (Pi.single j 1) (star (Pi.single j 1)) +
            (star ζ * ζ) • vecMulVec (Pi.single k 1) (star (Pi.single k 1)) +
            star ζ • vecMulVec (Pi.single j 1) (star (Pi.single k 1)) +
            ζ • vecMulVec (Pi.single k 1) (star (Pi.single j 1)) := by
            ext a b
            simp only [u_plus, Pi.add_apply, Pi.smul_apply, star_add, star_smul,
              vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = _ := by
            rw [vecMulVec_single_star_single, vecMulVec_single_star_single,
              vecMulVec_single_star_single, vecMulVec_single_star_single, hζ, one_smul]
            abel
    have hm_eq : Matrix.single j j (1 : ℂ) + Matrix.single k k 1 -
        (star ζ • Matrix.single j k 1 + ζ • Matrix.single k j 1) =
        vecMulVec u_minus (star u_minus) := by
      symm
      calc vecMulVec u_minus (star u_minus)
          = vecMulVec (Pi.single j 1) (star (Pi.single j 1)) +
            (star ζ * ζ) • vecMulVec (Pi.single k 1) (star (Pi.single k 1)) -
            (star ζ • vecMulVec (Pi.single j 1) (star (Pi.single k 1)) +
              ζ • vecMulVec (Pi.single k 1) (star (Pi.single j 1))) := by
            ext a b
            simp only [u_minus, Pi.sub_apply, Pi.smul_apply, star_sub, star_smul,
              vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = _ := by
            rw [vecMulVec_single_star_single, vecMulVec_single_star_single,
              vecMulVec_single_star_single, vecMulVec_single_star_single, hζ, one_smul]
    refine ⟨?_, hm_eq ▸ posSemidef_vecMulVec_self' u_minus,
      hp_eq ▸ posSemidef_vecMulVec_self' u_plus⟩
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
      conjTranspose_single_one, conjTranspose_single_one, star_star, add_comm]
  have hH_action : ∀ ζ : ℂ, star ζ * ζ = 1 →
      let γ := star ζ * p_jk + ζ * q_jk
      let H := star ζ • Matrix.single j k (1 : ℂ) + ζ • Matrix.single k j 1
      star γ * γ = 1 ∧
      (∀ s : Fin d, ψ H *ᵥ (ξ s).ofLp =
        if s = k then γ • (ξ j).ofLp else if s = j then star γ • (ξ k).ofLp else 0) := by
    intro ζ hζ; dsimp only
    let γ := star ζ * p_jk + ζ * q_jk
    let H := star ζ • Matrix.single j k (1 : ℂ) + ζ • Matrix.single k j 1
    obtain ⟨hH_herm_dom, hPM_dom, hPP_dom⟩ := hH_bound ζ hζ
    have hH_herm : (ψ H).IsHermitian := hψ_iso.isHermitian_map hH_herm_dom
    let c : ℝ := 1 / Real.sqrt 2
    have hc2_real : c * c = 1 / 2 := by
      dsimp only [c]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    have hc2 : (c : ℂ) * (c : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, hc2_real]; simp
    let u : Fin d → ℂ := (c : ℂ) • (Pi.single j 1 + ζ • Pi.single k 1)
    have hu_unit : star u ⬝ᵥ u = 1 := by
      simp only [u, star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct,
        dotProduct_add, Complex.star_def, Complex.conj_ofReal]
      have hj1 : star (Pi.single j (1 : ℂ)) ⬝ᵥ Pi.single j 1 = 1 := by simp
      have hk1 : star (Pi.single k (1 : ℂ)) ⬝ᵥ Pi.single k 1 = 1 := by simp
      have hjk0 : star (Pi.single j (1 : ℂ)) ⬝ᵥ Pi.single k 1 = 0 := by simp [hjk_ne]
      have hkj0 : star (Pi.single k (1 : ℂ)) ⬝ᵥ Pi.single j 1 = 0 := by simp [hjk_ne.symm]
      rw [hj1, hk1, hjk0, hkj0]; simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
      calc (c : ℂ) * ((c : ℂ) + ζ * ((c : ℂ) * (starRingEnd ℂ) ζ))
          = (c : ℂ) * (c : ℂ) * (1 + star ζ * ζ) := by rw [Complex.star_def]; ring
        _ = 1 := by rw [hζ, hc2]; ring
    have huu : vecMulVec u (star u) =
        (1 / 2 : ℂ) • (Matrix.single j j 1 + Matrix.single k k 1 + H) := by
      calc vecMulVec u (star u)
          = ((c : ℂ) * (c : ℂ)) •
              (vecMulVec (Pi.single j 1) (star (Pi.single j 1)) +
               (star ζ * ζ) • vecMulVec (Pi.single k 1) (star (Pi.single k 1)) +
               (star ζ • vecMulVec (Pi.single j 1) (star (Pi.single k 1)) +
                 ζ • vecMulVec (Pi.single k 1) (star (Pi.single j 1)))) := by
            ext a b
            simp only [u, Pi.add_apply, Pi.smul_apply, star_add, star_smul, vecMulVec_apply,
              Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal]
            ring
        _ = (1 / 2 : ℂ) • (Matrix.single j j 1 + Matrix.single k k 1 + H) := by
            rw [hc2, vecMulVec_single_star_single, vecMulVec_single_star_single,
              vecMulVec_single_star_single, vecMulVec_single_star_single, hζ, one_smul]
    have hle_P : (Matrix.single j j (1 : ℂ) + Matrix.single k k 1 -
        vecMulVec u (star u)).PosSemidef := by
      rw [huu, show Matrix.single j j (1 : ℂ) + Matrix.single k k 1 -
          (1 / 2 : ℂ) • (Matrix.single j j 1 + Matrix.single k k 1 + H) =
          (1 / 2 : ℂ) • (Matrix.single j j 1 + Matrix.single k k 1 - H) by
          ext a b
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring]
      exact hPM_dom.smul (by simp : (0 : ℂ) ≤ 1 / 2)
    have h1P : (1 - (Matrix.single j j (1 : ℂ) + Matrix.single k k 1)).PosSemidef := by
      rw [hsingle_vec j, hsingle_vec k, ← sub_sub]
      exact posSemidef_one_sub_two_vecMulVec' (by simp) (by simp) (by simp [hjk_ne])
    obtain ⟨w, hw_norm, hw_mem⟩ := hψ_iso.exists_unit_mem_eigenspaceOne_vecMulVec hu_unit
    have hw_S2 : w ∈ S2 := hS2_eq.symm ▸ hψ_iso.eigenspaceOne_mono hle_P h1P hw_mem
    rw [Submodule.mem_span_pair] at hw_S2
    obtain ⟨α, β, rfl⟩ := hw_S2
    have hnorm_ab : star α * α + star β * β = 1 := by
      have hw1 : star (α • ξ j + β • ξ k).ofLp ⬝ᵥ (α • ξ j + β • ξ k).ofLp = 1 := by
        have hi : @inner ℂ _ _ (α • ξ j + β • ξ k) (α • ξ j + β • ξ k) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hw_norm]; simp
        rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hi
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, star_add, star_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, hξ_dot, hjk_ne, hjk_ne.symm,
        ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hw1
      linear_combination hw1
    have hψH_exp : ψ H = star ζ • ψ (Matrix.single j k 1) + ζ • ψ (Matrix.single k j 1) := by
      dsimp only [H]; rw [map_add, map_smul, map_smul]
    have hjk_H : star (ξ j).ofLp ⬝ᵥ (ψ H *ᵥ (ξ k).ofLp) = γ := by
      rw [hψH_exp, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hkj_H : star (ξ k).ofLp ⬝ᵥ (ψ H *ᵥ (ξ j).ofLp) = star γ := by
      rw [← hjk_H, ← star_dotProduct_hermitian_mulVec hH_herm]
    have hoff := fun {a b : Fin d} (hab : a ≠ b) (m : Fin d) ↦
      off_diag_quadratic_eq_zero hψ_iso hξ_dot hψ_diag hab m
    have hdd_H : ∀ m : Fin d, star (ξ m).ofLp ⬝ᵥ (ψ H *ᵥ (ξ m).ofLp) = 0 := fun m ↦ by
      rw [hψH_exp, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, hoff hjk_ne m, hoff hjk_ne.symm m, smul_zero, smul_zero, add_zero]
    have hw_eq := mem_eigenspaceOne_iff.mp hw_mem
    rw [huu, map_smul, map_add, smul_mulVec, add_mulVec] at hw_eq
    have hP_w : ψ (Matrix.single j j 1 + Matrix.single k k 1) *ᵥ
        (α • ξ j + β • ξ k).ofLp = (α • ξ j + β • ξ k).ofLp :=
      mem_eigenspaceOne_iff.mp (hS2_le (Submodule.mem_span_pair.mpr ⟨α, β, rfl⟩))
    have hH_w : ψ H *ᵥ (α • ξ j + β • ξ k).ofLp = (α • ξ j + β • ξ k).ofLp := by
      rw [hP_w] at hw_eq; ext a; have ha := congrFun hw_eq a
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at ha; linear_combination 2 * ha
    have hα_eq : β * γ = α := by
      have hHj : star (ξ j).ofLp ⬝ᵥ (ψ H *ᵥ (α • ξ j + β • ξ k).ofLp) = α := by
        rw [hH_w]; simp [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
          hξ_dot, hjk_ne]
      simpa [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, dotProduct_add,
        dotProduct_smul, hdd_H j, hjk_H] using hHj
    have hβ_eq : α * star γ = β := by
      have hHk : star (ξ k).ofLp ⬝ᵥ (ψ H *ᵥ (α • ξ j + β • ξ k).ofLp) = β := by
        rw [hH_w]; simp [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul,
          hξ_dot, hjk_ne.symm]
      simpa [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, dotProduct_add,
        dotProduct_smul, hdd_H k, hkj_H] using hHk
    have hγ_unit : star γ * γ = 1 := by
      have hβ_ne : β ≠ 0 := fun hb0 ↦ by
        have ha0 : α = 0 := by rw [← hα_eq, hb0, zero_mul]
        simp [ha0, hb0] at hnorm_ab
      have h1 : β * (γ * star γ - 1) = 0 := by
        calc β * (γ * star γ - 1) = (β * γ) * star γ - β := by ring
          _ = 0 := by rw [hα_eq, hβ_eq, sub_self]
      rw [mul_comm]; exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hβ_ne)
    refine ⟨hγ_unit, fun s ↦ ?_⟩
    have h1H : (1 - ψ H).PosSemidef ∧ (1 + ψ H).PosSemidef := by
      refine ⟨?_, ?_⟩
      · rw [← hψ_iso.map_one, ← map_sub]
        refine (hψ_iso.posSemidef_iff_of_all _).mp ?_
        have h1 : 1 - H = (1 - (Matrix.single j j 1 + Matrix.single k k 1)) +
            (Matrix.single j j 1 + Matrix.single k k 1 - H) := by abel
        rw [h1]; exact h1P.add hPM_dom
      · rw [← hψ_iso.map_one, ← map_add]
        refine (hψ_iso.posSemidef_iff_of_all _).mp ?_
        have h2 : 1 + H = (1 - (Matrix.single j j 1 + Matrix.single k k 1)) +
            (Matrix.single j j 1 + Matrix.single k k 1 + H) := by abel
        rw [h2]; exact h1P.add hPP_dom
    have hsq_le1 : ∀ x : Fin r → ℂ, star (ψ H *ᵥ x) ⬝ᵥ (ψ H *ᵥ x) ≤ star x ⬝ᵥ x := by
      intro x
      let U := (hH_herm.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
      let Λ : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun a ↦ (hH_herm.eigenvalues a : ℂ))
      have hH_sp : ψ H = U * Λ * Uᴴ := by
        simpa [U, Λ, Unitary.conjStarAlgAut_apply, Function.comp_def,
          Matrix.star_eq_conjTranspose] using hH_herm.spectral_theorem
      have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hH_herm.eigenvectorUnitary.property
      have hUU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hH_herm.eigenvectorUnitary.property
      have heig_sq : ∀ a : Fin r, hH_herm.eigenvalues a ^ 2 ≤ 1 := fun a ↦ by
        let va := (hH_herm.eigenvectorBasis a).ofLp
        have hva : star va ⬝ᵥ va = 1 := by
          have hi : @inner ℂ _ _ (hH_herm.eigenvectorBasis a)
              (hH_herm.eigenvectorBasis a) = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hH_herm.eigenvectorBasis.orthonormal.1 a]; simp
          rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm va] at hi
        have hq1 := h1H.1.dotProduct_mulVec_nonneg va
        have hq2 := h1H.2.dotProduct_mulVec_nonneg va
        rw [sub_mulVec, one_mulVec, hH_herm.mulVec_eigenvectorBasis, dotProduct_sub,
          dotProduct_smul, hva, Complex.real_smul, mul_one, ← Complex.ofReal_one,
          ← Complex.ofReal_sub, Complex.nonneg_iff, Complex.ofReal_re] at hq1
        rw [add_mulVec, one_mulVec, hH_herm.mulVec_eigenvectorBasis, dotProduct_add,
          dotProduct_smul, hva, Complex.real_smul, mul_one, ← Complex.ofReal_one,
          ← Complex.ofReal_add, Complex.nonneg_iff, Complex.ofReal_re] at hq2
        nlinarith [hq1.1, hq2.1]
      have h1sq_psd : (1 - ψ H * ψ H).PosSemidef := by
        let D2 : Matrix (Fin r) (Fin r) ℂ :=
          Matrix.diagonal (fun a ↦ ((1 - hH_herm.eigenvalues a ^ 2 : ℝ) : ℂ))
        have hD2 : D2.PosSemidef := by
          rw [posSemidef_iff_dotProduct_mulVec]
          refine ⟨by ext a b; by_cases hab : a = b <;> simp [D2, hab, eq_comm], fun y ↦ ?_⟩
          simp only [D2, dotProduct, mulVec_diagonal, Pi.star_apply]
          refine Finset.sum_nonneg fun a _ ↦ ?_
          rw [mul_left_comm]
          have hnn : (0 : ℂ) ≤ ((1 - hH_herm.eigenvalues a ^ 2 : ℝ) : ℂ) := by
            exact_mod_cast sub_nonneg.mpr (heig_sq a)
          exact mul_nonneg hnn (star_mul_self_nonneg (y a))
        have hdecomp : 1 - ψ H * ψ H = U * D2 * Uᴴ := by
          have hH2 : ψ H * ψ H =
              U * Matrix.diagonal (fun a ↦ ((hH_herm.eigenvalues a ^ 2 : ℝ) : ℂ)) * Uᴴ := by
            calc ψ H * ψ H = U * Λ * (Uᴴ * U) * Λ * Uᴴ := by
                  conv_lhs => rw [hH_sp]
                  simp only [Matrix.mul_assoc]
              _ = _ := by
                  rw [hUU', Matrix.mul_one, Matrix.mul_assoc U]
                  dsimp only [Λ]
                  rw [Matrix.diagonal_mul_diagonal]
                  congr 2; ext a; simp [sq]
          rw [hH2, show (1 : Matrix (Fin r) (Fin r) ℂ) = U * 1 * Uᴴ by rw [Matrix.mul_one, hUU],
            ← Matrix.sub_mul, ← Matrix.mul_sub,
            show 1 - Matrix.diagonal (fun a ↦ ((hH_herm.eigenvalues a ^ 2 : ℝ) : ℂ)) = D2 by
              ext a b; by_cases hab : a = b <;> simp [D2, hab]]
        rw [hdecomp]; exact hD2.mul_mul_conjTranspose_same U
      have hq := h1sq_psd.dotProduct_mulVec_nonneg x
      rw [sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg, ← mulVec_mulVec,
        ← star_mulVec_dotProduct_mulVec hH_herm] at hq
      exact hq
    by_cases hsk : s = k
    · subst hsk; simp only [↓reduceIte]
      let diff := ψ H *ᵥ (ξ s).ofLp - γ • (ξ j).ofLp
      have hdiff : star diff ⬝ᵥ diff ≤ 0 := by
        have hexp : star diff ⬝ᵥ diff =
            star (ψ H *ᵥ (ξ s).ofLp) ⬝ᵥ (ψ H *ᵥ (ξ s).ofLp) - 1 := by
          simp only [diff, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
            dotProduct_smul, hjk_H, hξ_dot, ↓reduceIte, smul_eq_mul, mul_one]
          have hrev : star (ψ H *ᵥ (ξ s).ofLp) ⬝ᵥ (ξ j).ofLp = star γ := by
            rw [← star_dotProduct_comm, hjk_H]
          rw [hrev]; linear_combination -hγ_unit
        rw [hexp, sub_nonpos]
        simpa [hξ_dot] using hsq_le1 (ξ s).ofLp
      exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
        (le_antisymm hdiff (dotProduct_star_self_nonneg diff)))
    · by_cases hsj : s = j
      · subst hsj; simp only [hjk_ne, ↓reduceIte]
        let diff := ψ H *ᵥ (ξ s).ofLp - star γ • (ξ k).ofLp
        have hdiff : star diff ⬝ᵥ diff ≤ 0 := by
          have hexp : star diff ⬝ᵥ diff =
              star (ψ H *ᵥ (ξ s).ofLp) ⬝ᵥ (ψ H *ᵥ (ξ s).ofLp) - 1 := by
            simp only [diff, star_sub, star_smul, star_star, sub_dotProduct, dotProduct_sub,
              smul_dotProduct, dotProduct_smul, hkj_H, hξ_dot, ↓reduceIte, smul_eq_mul, mul_one]
            have hrev : star (ψ H *ᵥ (ξ s).ofLp) ⬝ᵥ (ξ k).ofLp = γ := by
              rw [← star_dotProduct_comm, hkj_H, star_star]
            rw [hrev]; linear_combination -hγ_unit
          rw [hexp, sub_nonpos]
          simpa [hξ_dot] using hsq_le1 (ξ s).ofLp
        exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp
          (le_antisymm hdiff (dotProduct_star_self_nonneg diff)))
      · simp only [hsk, hsj, ↓reduceIte]
        have hpm := (hψ_iso.posSemidef_iff_of_all _).mp hPM_dom
        have h0_dot : star (ξ s).ofLp ⬝ᵥ
            (ψ (Matrix.single j j 1 + Matrix.single k k 1 - H) *ᵥ (ξ s).ofLp) = 0 := by
          rw [map_sub, map_add, sub_mulVec, add_mulVec, hψ_diag j s, hψ_diag k s]
          simp only [Ne.symm hsj, Ne.symm hsk, ↓reduceIte, add_zero, zero_sub, dotProduct_neg,
            hdd_H s, neg_zero]
        have h0_vec := mulVec_eq_zero_of_psd_dotProduct_eq_zero hpm h0_dot
        rw [map_sub, map_add, sub_mulVec, add_mulVec, hψ_diag j s, hψ_diag k s] at h0_vec
        simpa only [Ne.symm hsj, Ne.symm hsk, ↓reduceIte, add_zero, zero_sub, neg_eq_zero]
          using h0_vec
  have hboth : ∀ s : Fin d,
      (ψ (Matrix.single j k 1) *ᵥ (ξ s).ofLp =
        if s = k then p_jk • (ξ j).ofLp
        else if s = j then star q_jk • (ξ k).ofLp else 0) ∧
      (ψ (Matrix.single k j 1) *ᵥ (ξ s).ofLp =
        if s = k then q_jk • (ξ j).ofLp
        else if s = j then star p_jk • (ξ k).ofLp else 0) := by
    intro s
    have h1 := (hH_action 1 (by simp)).2 s
    have hI := (hH_action Complex.I (by simp)).2 s
    rw [star_one, one_smul, one_smul, one_mul, one_mul, map_add, add_mulVec] at h1
    rw [show star Complex.I = -Complex.I by simp, map_add, map_smul, map_smul, add_mulVec,
      smul_mulVec, smul_mulVec] at hI
    have hentry : ∀ a : Fin r,
        (ψ (Matrix.single j k 1) *ᵥ (ξ s).ofLp) a =
          (if s = k then p_jk • (ξ j).ofLp
            else if s = j then star q_jk • (ξ k).ofLp else 0) a ∧
        (ψ (Matrix.single k j 1) *ᵥ (ξ s).ofLp) a =
          (if s = k then q_jk • (ξ j).ofLp
            else if s = j then star p_jk • (ξ k).ofLp else 0) a := by
      intro a
      have ha1 := congrFun h1 a
      have haI := congrFun hI a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 haI
      by_cases hsk : s = k
      · subst hsk; simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul] at ha1 haI ⊢
        exact eq_of_one_and_I_linear
          (by linear_combination ha1) (by linear_combination haI)
      · by_cases hsj : s = j
        · subst hsj
          simp only [hjk_ne, ↓reduceIte, Pi.smul_apply, smul_eq_mul, star_add, star_mul, star_neg,
            show star Complex.I = -Complex.I by simp] at ha1 haI ⊢
          exact eq_of_one_and_I_linear
            (by linear_combination ha1) (by linear_combination haI)
        · simp only [hsk, hsj, ↓reduceIte, Pi.zero_apply] at ha1 haI ⊢
          exact eq_of_one_and_I_linear
            (by linear_combination ha1) (by linear_combination haI)
    exact ⟨funext fun a ↦ (hentry a).1, funext fun a ↦ (hentry a).2⟩
  exact ⟨phase_dichotomy fun ζ hζ ↦ (hH_action ζ hζ).1,
    fun s ↦ (hboth s).1, fun s ↦ (hboth s).2⟩

private lemma isEasyMatrixIsometry_of_finrank_two {d r : ℕ}
    {ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hψ_iso : IsHermitianOrderIso ψ) (hd : 2 ≤ d)
    (hψ2 : ∀ j k : Fin d, j < k →
      Module.finrank ℂ (eigenspaceOne (ψ (Matrix.single j j 1 + Matrix.single k k 1))) = 2) :
    IsEasyMatrixIsometry ψ := by
  have hsingle_vec : ∀ i : Fin d,
      Matrix.single i i (1 : ℂ) = vecMulVec (Pi.single i 1) (star (Pi.single i 1)) :=
    fun i ↦ (vecMulVec_single_star_single i i).symm
  choose ξ hξ_norm hξ_mem using fun i : Fin d ↦
    (hsingle_vec i ▸ hψ_iso.exists_unit_mem_eigenspaceOne_vecMulVec (by simp) :
      ∃ v, ‖v‖ = 1 ∧ v ∈ eigenspaceOne (ψ (Matrix.single i i 1)))
  have hξ_ortho : Orthonormal ℂ ξ := by
    rw [orthonormal_iff_ite]; intro j k
    by_cases hjk : j = k
    · subst hjk; simp [inner_self_eq_norm_sq_to_K, hξ_norm j]
    · simp only [hjk, ↓reduceIte]
      exact (Submodule.isOrtho_iff_inner_eq.mp (hψ_iso.eigenspaceOne_orthogonal
        (by rw [hsingle_vec k]; exact posSemidef_vecMulVec_self' _)
        (by rw [hsingle_vec j, hsingle_vec k]
            exact posSemidef_one_sub_two_vecMulVec' (by simp) (by simp) (by simp [hjk]))))
        (ξ j) (hξ_mem j) (ξ k) (hξ_mem k)
  have hξ_dot : ∀ j k : Fin d, star (ξ j).ofLp ⬝ᵥ (ξ k).ofLp = if j = k then 1 else 0 :=
    fun j k ↦ by
      have hi := orthonormal_iff_ite.mp hξ_ortho j k
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hi
  have hψ_diag : ∀ i s : Fin d,
      ψ (Matrix.single i i 1) *ᵥ (ξ s).ofLp = if i = s then (ξ i).ofLp else 0 := fun i s ↦ by
    by_cases his : i = s
    · subst his; simp [mem_eigenspaceOne_iff.mp (hξ_mem i)]
    · simp only [his, ↓reduceIte]
      have h1sub : (1 - Matrix.single s s (1 : ℂ) - Matrix.single i i 1).PosSemidef := by
        rw [hsingle_vec s, hsingle_vec i]
        exact posSemidef_one_sub_two_vecMulVec' (by simp) (by simp) (by simp [Ne.symm his])
      have hψP : (ψ (Matrix.single i i 1)).PosSemidef := (hψ_iso.posSemidef_iff_of_all _).mp
        (by rw [hsingle_vec i]; exact posSemidef_vecMulVec_self' _)
      have hψsum : (1 - ψ (Matrix.single s s 1) - ψ (Matrix.single i i 1)).PosSemidef := by
        rw [← hψ_iso.map_one, ← map_sub, ← map_sub]
        exact (hψ_iso.posSemidef_iff_of_all _).mp h1sub
      have hq := hψsum.dotProduct_mulVec_nonneg (ξ s).ofLp
      rw [sub_mulVec, sub_mulVec, one_mulVec, mem_eigenspaceOne_iff.mp (hξ_mem s),
        dotProduct_sub, dotProduct_sub, sub_self, zero_sub, Left.nonneg_neg_iff] at hq
      exact mulVec_eq_zero_of_psd_dotProduct_eq_zero hψP
        (le_antisymm hq (hψP.dotProduct_mulVec_nonneg _))
  let p_val (j k : Fin d) : ℂ := star (ξ j).ofLp ⬝ᵥ (ψ (Matrix.single j k 1) *ᵥ (ξ k).ofLp)
  let q_val (j k : Fin d) : ℂ := star (ξ j).ofLp ⬝ᵥ (ψ (Matrix.single k j 1) *ᵥ (ξ k).ofLp)
  have hpq_pair : ∀ (j k : Fin d), j < k →
      ((star (p_val j k) * p_val j k = 1 ∧ q_val j k = 0) ∨
        (p_val j k = 0 ∧ star (q_val j k) * q_val j k = 1)) ∧
      (∀ s : Fin d, ψ (Matrix.single j k 1) *ᵥ (ξ s).ofLp =
        if s = k then p_val j k • (ξ j).ofLp
        else if s = j then star (q_val j k) • (ξ k).ofLp else 0) ∧
      (∀ s : Fin d, ψ (Matrix.single k j 1) *ᵥ (ξ s).ofLp =
        if s = k then q_val j k • (ξ j).ofLp
        else if s = j then star (p_val j k) • (ξ k).ofLp else 0) :=
    fun j k hjk ↦ pair_matrixUnit_structure hψ_iso hξ_ortho hξ_dot hψ_diag hjk (hψ2 j k hjk)
  have htriple : ∀ {i j k : Fin d}, i < j → j < k →
      ((star (p_val i j) * p_val i j = 1 ∧ q_val i j = 0 ∧
        star (p_val j k) * p_val j k = 1 ∧ q_val j k = 0 ∧
        star (p_val i k) * p_val i k = 1 ∧ q_val i k = 0 ∧
        p_val i k = p_val i j * p_val j k) ∨
       (p_val i j = 0 ∧ star (q_val i j) * q_val i j = 1 ∧
        p_val j k = 0 ∧ star (q_val j k) * q_val j k = 1 ∧
        p_val i k = 0 ∧ star (q_val i k) * q_val i k = 1 ∧
        q_val i k = q_val j k * q_val i j)) := by
    intro i j k hij hjk
    have hik : i < k := hij.trans hjk
    have hij_ne : i ≠ j := ne_of_lt hij
    have hjk_ne : j ≠ k := ne_of_lt hjk
    have hik_ne : i ≠ k := ne_of_lt hik
    have hrel : ∀ z1 z2 : ℂ, star z1 * z1 = 1 → star z2 * z2 = 1 →
        star z2 * p_val i k + z2 * q_val i k =
          (star z1 * p_val i j + z1 * q_val i j) *
            (z1 * star z2 * p_val j k + star z1 * z2 * q_val j k) := by
      intro z1 z2 hz1 hz2
      let x : Fin d → ℂ := Pi.single i 1 + z1 • Pi.single j 1 + z2 • Pi.single k 1
      let P3 := vecMulVec x (star x)
      have hP3_exp : P3 = Matrix.single i i 1 + Matrix.single j j 1 + Matrix.single k k 1 +
          (star z1 • Matrix.single i j 1 + z1 • Matrix.single j i 1) +
          (star z2 • Matrix.single i k 1 + z2 • Matrix.single k i 1) +
          ((z1 * star z2) • Matrix.single j k 1 + (star z1 * z2) • Matrix.single k j 1) := by
        calc P3
            = vecMulVec (Pi.single i 1) (star (Pi.single i 1)) +
              (star z1 * z1) • vecMulVec (Pi.single j 1) (star (Pi.single j 1)) +
              (star z2 * z2) • vecMulVec (Pi.single k 1) (star (Pi.single k 1)) +
              (star z1 • vecMulVec (Pi.single i 1) (star (Pi.single j 1)) +
                z1 • vecMulVec (Pi.single j 1) (star (Pi.single i 1))) +
              (star z2 • vecMulVec (Pi.single i 1) (star (Pi.single k 1)) +
                z2 • vecMulVec (Pi.single k 1) (star (Pi.single i 1))) +
              ((z1 * star z2) • vecMulVec (Pi.single j 1) (star (Pi.single k 1)) +
                (star z1 * z2) • vecMulVec (Pi.single k 1) (star (Pi.single j 1))) := by
              ext a b
              simp only [P3, x, Pi.add_apply, Pi.smul_apply, star_add, star_smul,
                vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
          _ = _ := by
              simp only [vecMulVec_single_star_single, hz1, hz2, one_smul]
      have hψP3_psd : (ψ P3).PosSemidef :=
        (hψ_iso.posSemidef_iff_of_all P3).mp (posSemidef_vecMulVec_self' x)
      let u12 := star z1 * p_val i j + z1 * q_val i j
      let u13 := star z2 * p_val i k + z2 * q_val i k
      let u23 := z1 * star z2 * p_val j k + star z1 * z2 * q_val j k
      have hu12_unit : star u12 * u12 = 1 := by
        rcases (hpq_pair i j hij).1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · calc star u12 * u12 = (star z1 * z1) * (star (p_val i j) * p_val i j) := by
                simp only [u12, hq, mul_zero, add_zero, star_mul, star_star]; ring
            _ = 1 := by rw [hz1, hp, mul_one]
        · calc star u12 * u12 = (star z1 * z1) * (star (q_val i j) * q_val i j) := by
                simp only [u12, hp, mul_zero, zero_add, star_mul]; ring
            _ = 1 := by rw [hz1, hq, mul_one]
      have hP3_i : ψ P3 *ᵥ (ξ i).ofLp =
          (ξ i).ofLp + star u12 • (ξ j).ofLp + star u13 • (ξ k).ofLp := by
        simp only [hP3_exp, map_add, map_smul, add_mulVec, smul_mulVec, hψ_diag,
          (hpq_pair i j hij).2.1, (hpq_pair i j hij).2.2,
          (hpq_pair i k hik).2.1, (hpq_pair i k hik).2.2,
          (hpq_pair j k hjk).2.1, (hpq_pair j k hjk).2.2,
          hij_ne, hij_ne.symm, hik_ne, hik_ne.symm, ↓reduceIte,
          smul_zero, add_zero, smul_smul]
        ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u12, u13, star_add, star_mul,
          star_star]; ring
      have hP3_j : ψ P3 *ᵥ (ξ j).ofLp =
          u12 • (ξ i).ofLp + (ξ j).ofLp + star u23 • (ξ k).ofLp := by
        simp only [hP3_exp, map_add, map_smul, add_mulVec, smul_mulVec, hψ_diag,
          (hpq_pair i j hij).2.1, (hpq_pair i j hij).2.2,
          (hpq_pair i k hik).2.1, (hpq_pair i k hik).2.2,
          (hpq_pair j k hjk).2.1, (hpq_pair j k hjk).2.2,
          hij_ne, hij_ne.symm, hjk_ne, hjk_ne.symm, ↓reduceIte,
          smul_zero, add_zero, zero_add, smul_smul]
        ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u12, u23, star_add, star_mul,
          star_star]; ring
      let w : Fin r → ℂ := (ξ i).ofLp - star u12 • (ξ j).ofLp
      have hw_mul : ψ P3 *ᵥ w = (star u13 - star u12 * star u23) • (ξ k).ofLp := by
        have hw_step : ψ P3 *ᵥ w =
            (1 - star u12 * u12) • (ξ i).ofLp + (star u13 - star u12 * star u23) • (ξ k).ofLp := by
          rw [show w = (ξ i).ofLp - star u12 • (ξ j).ofLp from rfl, mulVec_sub, mulVec_smul,
            hP3_i, hP3_j]
          ext a; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hw_step, hu12_unit, sub_self, zero_smul, zero_add]
      have hw_dot : star w ⬝ᵥ (ψ P3 *ᵥ w) = 0 := by
        rw [hw_mul]; simp [w, star_sub, star_smul, sub_dotProduct, smul_dotProduct,
          dotProduct_smul, hξ_dot, hik_ne, hjk_ne]
      have hw0 := mulVec_eq_zero_of_psd_dotProduct_eq_zero hψP3_psd hw_dot
      rw [hw_mul] at hw0
      have hk_dot := congrArg (star (ξ k).ofLp ⬝ᵥ ·) hw0
      simp only [dotProduct_smul, hξ_dot, ↓reduceIte, smul_eq_mul, mul_one,
        dotProduct_zero] at hk_dot
      have hst := congrArg star (sub_eq_zero.mp hk_dot)
      rw [star_star, star_mul, star_star, star_star, mul_comm] at hst
      exact hst
    have hstarI : star Complex.I = -Complex.I := by simp
    rcases (hpq_pair i j hij).1 with ⟨hpij, hqij⟩ | ⟨hpij, hqij⟩
    · left
      rcases (hpq_pair j k hjk).1 with ⟨hpjk, hqjk⟩ | ⟨hpjk, hqjk⟩
      · have h11 := hrel 1 1 (by simp) (by simp)
        have h1I := hrel 1 Complex.I (by simp) (by simp)
        simp only [hqij, hqjk, star_one, hstarI, mul_zero, add_zero, one_mul, mul_one] at h11 h1I
        have hqik : q_val i k = 0 := by
          obtain ⟨_, hq⟩ := eq_of_one_and_I_comb h11 h1I
          rw [hq]
          linear_combination (p_val i j * p_val j k / 2) * Complex.I_mul_I
        have hpik_eq : p_val i k = p_val i j * p_val j k := by simpa [hqik] using h11
        rcases (hpq_pair i k hik).1 with ⟨hpik, _⟩ | ⟨_, hqik1⟩
        · exact ⟨hpij, hqij, hpjk, hqjk, hpik, hqik, hpik_eq⟩
        · simp [hqik] at hqik1
      · exfalso
        have h11 := hrel 1 1 (by simp) (by simp)
        have hI1 := hrel Complex.I 1 (by simp) (by simp)
        simp only [hqij, hpjk, star_one, hstarI, mul_zero, add_zero, zero_add, one_mul,
          mul_one] at h11 hI1
        have h0 : p_val i j * q_val j k = 0 := by
          have hrhs : (-Complex.I * p_val i j) * (-Complex.I * q_val j k) =
              -1 * (p_val i j * q_val j k) := by
            calc (-Complex.I * p_val i j) * (-Complex.I * q_val j k)
                = (Complex.I * Complex.I) * (p_val i j * q_val j k) := by ring
              _ = -1 * (p_val i j * q_val j k) := by rw [Complex.I_mul_I]
          rw [hrhs] at hI1
          linear_combination -(h11 - hI1) / 2
        rcases mul_eq_zero.mp h0 with hp0 | hq0
        · simp [hp0] at hpij
        · simp [hq0] at hqjk
    · right
      rcases (hpq_pair j k hjk).1 with ⟨hpjk, hqjk⟩ | ⟨hpjk, hqjk⟩
      · exfalso
        have h11 := hrel 1 1 (by simp) (by simp)
        have hI1 := hrel Complex.I 1 (by simp) (by simp)
        simp only [hpij, hqjk, star_one, hstarI, mul_zero, zero_add, add_zero, one_mul,
          mul_one] at h11 hI1
        have h0 : q_val i j * p_val j k = 0 := by
          have hrhs : (Complex.I * q_val i j) * (Complex.I * p_val j k) =
              -1 * (q_val i j * p_val j k) := by
            calc (Complex.I * q_val i j) * (Complex.I * p_val j k)
                = (Complex.I * Complex.I) * (q_val i j * p_val j k) := by ring
              _ = -1 * (q_val i j * p_val j k) := by rw [Complex.I_mul_I]
          rw [hrhs] at hI1
          linear_combination -(h11 - hI1) / 2
        rcases mul_eq_zero.mp h0 with hq0 | hp0
        · simp [hq0] at hqij
        · simp [hp0] at hpjk
      · have h11 := hrel 1 1 (by simp) (by simp)
        have h1I := hrel 1 Complex.I (by simp) (by simp)
        simp only [hpij, hpjk, star_one, hstarI, mul_zero, zero_add, one_mul, mul_one] at h11 h1I
        have hpik : p_val i k = 0 := by
          obtain ⟨hp, _⟩ := eq_of_one_and_I_comb h11 h1I
          rw [hp]
          linear_combination (q_val i j * q_val j k / 2) * Complex.I_mul_I
        have hqik_eq : q_val i k = q_val j k * q_val i j := by
          rw [mul_comm]; simpa [hpik] using h11
        rcases (hpq_pair i k hik).1 with ⟨hpik1, _⟩ | ⟨_, hqik⟩
        · simp [hpik] at hpik1
        · exact ⟨hpij, hqij, hpjk, hqjk, hpik, hqik, hqik_eq⟩
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  have hex_units : ∃ h : Fin d → EuclideanSpace ℂ (Fin r),
      (∀ s : Fin d, ‖h s‖ = 1) ∧
      ((∀ i j s : Fin d,
          Matrix.toEuclideanLin (ψ (Matrix.single i j 1)) (h s) = if j = s then h i else 0) ∨
       (∀ i j s : Fin d,
          Matrix.toEuclideanLin (ψ (Matrix.single i j 1)) (h s) = if i = s then h j else 0)) := by
    rcases (hpq_pair i0 i1 hi01).1 with ⟨hp01, hq01⟩ | ⟨hp01, hq01⟩
    · have hall_I : ∀ j : Fin d, i0 < j →
          star (p_val i0 j) * p_val i0 j = 1 ∧ q_val i0 j = 0 := by
        intro j hj
        by_cases hj1 : j = i1
        · subst hj1; exact ⟨hp01, hq01⟩
        · have hj_gt : i1 < j :=
            lt_of_le_of_ne (Nat.succ_le_of_lt hj) fun h ↦ hj1 h.symm
          rcases htriple hi01 hj_gt with ⟨_, _, _, _, hp0j, hq0j, _⟩ | ⟨hp01_0, _⟩
          · exact ⟨hp0j, hq0j⟩
          · simp [hp01_0] at hp01
      let c_phase : Fin d → ℂ := fun s ↦ if s = i0 then 1 else star (p_val i0 s)
      have hc_unit : ∀ s : Fin d, star (c_phase s) * c_phase s = 1 := fun s ↦ by
        by_cases hs0 : s = i0
        · simp [c_phase, hs0]
        · have hs_gt : i0 < s := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hs0)
          simp only [c_phase, hs0, ↓reduceIte, star_star]
          rw [mul_comm]; exact (hall_I s hs_gt).1
      have hpair_I : ∀ {j k : Fin d}, j < k →
          q_val j k = 0 ∧ p_val j k * c_phase k = c_phase j := by
        intro j k hjk
        by_cases hj0 : j = i0
        · subst hj0
          obtain ⟨hp, hq⟩ := hall_I k hjk
          refine ⟨hq, ?_⟩
          simp only [c_phase, ne_of_gt hjk, ↓reduceIte]
          rw [mul_comm]; exact hp
        · have hj_gt : i0 < j := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hj0)
          rcases htriple hj_gt hjk with ⟨_, _, _, hqjk, _, _, hcoc⟩ | ⟨hp0j_0, _⟩
          · refine ⟨hqjk, ?_⟩
            calc p_val j k * c_phase k
                = star (p_val i0 j) * (star (p_val j k) * p_val j k) := by
                  simp only [c_phase, ne_of_gt (hj_gt.trans hjk), ↓reduceIte, hcoc, star_mul]
                  ring
              _ = c_phase j := by
                  simp only [c_phase, hj0, ↓reduceIte]
                  rcases (hpq_pair j k hjk).1 with ⟨hpjk, _⟩ | ⟨_, hqjk1⟩
                  · rw [hpjk, mul_one]
                  · simp [hqjk] at hqjk1
          · exfalso; have := (hall_I j hj_gt).1; simp [hp0j_0] at this
      refine ⟨fun s ↦ c_phase s • ξ s, fun s ↦ ?_, Or.inl fun i j s ↦ ?_⟩
      · rw [norm_smul, hξ_norm s, mul_one]
        have hsq : ‖c_phase s‖ ^ 2 = 1 := by
          have hc : ((Complex.normSq (c_phase s) : ℝ) : ℂ) = 1 := by
            rw [← Complex.mul_conj, mul_comm]; exact hc_unit s
          rw [← Complex.normSq_eq_norm_sq]
          exact_mod_cast hc
        nlinarith [norm_nonneg (c_phase s)]
      · ext a; change (ψ (Matrix.single i j 1) *ᵥ (c_phase s • (ξ s).ofLp)) a = _
        rw [mulVec_smul]
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [(hpq_pair i j hij).2.1 s]
          obtain ⟨hq0, hpc⟩ := hpair_I hij
          by_cases hjs : j = s
          · subst hjs
            simp only [↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← hpc]
            ring
          · simp [hjs, Ne.symm hjs, hq0]
        · rw [hψ_diag i s]
          by_cases his : i = s
          · subst his; simp
          · simp [his]
        · rw [(hpq_pair j i hji).2.2 s]
          obtain ⟨hq0, hpc⟩ := hpair_I hji
          by_cases hjs : j = s
          · subst hjs
            have hcp : c_phase j * star (p_val j i) = c_phase i := by
              calc c_phase j * star (p_val j i)
                  = (p_val j i * c_phase i) * star (p_val j i) := by rw [hpc]
                _ = c_phase i * (star (p_val j i) * p_val j i) := by ring
                _ = c_phase i := by
                    rcases (hpq_pair j i hji).1 with ⟨hpji, _⟩ | ⟨_, hqji1⟩
                    · rw [hpji, mul_one]
                    · simp [hq0] at hqji1
            simp only [ne_of_lt hji, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              ← hcp]
            ring
          · simp [hjs, Ne.symm hjs, hq0]
    · have hall_T : ∀ j : Fin d, i0 < j →
          p_val i0 j = 0 ∧ star (q_val i0 j) * q_val i0 j = 1 := by
        intro j hj
        by_cases hj1 : j = i1
        · subst hj1; exact ⟨hp01, hq01⟩
        · have hj_gt : i1 < j :=
            lt_of_le_of_ne (Nat.succ_le_of_lt hj) fun h ↦ hj1 h.symm
          rcases htriple hi01 hj_gt with ⟨_, hq01_0, _⟩ | ⟨_, _, _, _, hp0j, hq0j, _⟩
          · simp [hq01_0] at hq01
          · exact ⟨hp0j, hq0j⟩
      let c_phase : Fin d → ℂ := fun s ↦ if s = i0 then 1 else star (q_val i0 s)
      have hc_unit : ∀ s : Fin d, star (c_phase s) * c_phase s = 1 := fun s ↦ by
        by_cases hs0 : s = i0
        · simp [c_phase, hs0]
        · have hs_gt : i0 < s := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hs0)
          simp only [c_phase, hs0, ↓reduceIte, star_star]
          rw [mul_comm]; exact (hall_T s hs_gt).2
      have hpair_T : ∀ {j k : Fin d}, j < k →
          p_val j k = 0 ∧ q_val j k * c_phase k = c_phase j := by
        intro j k hjk
        by_cases hj0 : j = i0
        · subst hj0
          obtain ⟨hp, hq⟩ := hall_T k hjk
          refine ⟨hp, ?_⟩
          simp only [c_phase, ne_of_gt hjk, ↓reduceIte]
          rw [mul_comm]; exact hq
        · have hj_gt : i0 < j := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hj0)
          rcases htriple hj_gt hjk with ⟨_, hq0j_0, _⟩ | ⟨_, _, hpjk, hqjk, _, _, hcoc⟩
          · exfalso; have := (hall_T j hj_gt).2; simp [hq0j_0] at this
          · refine ⟨hpjk, ?_⟩
            calc q_val j k * c_phase k
                = star (q_val i0 j) * (star (q_val j k) * q_val j k) := by
                  simp only [c_phase, ne_of_gt (hj_gt.trans hjk), ↓reduceIte, hcoc, star_mul]
                  ring
              _ = c_phase j := by
                  simp only [c_phase, hj0, ↓reduceIte, hqjk, mul_one]
      refine ⟨fun s ↦ c_phase s • ξ s, fun s ↦ ?_, Or.inr fun i j s ↦ ?_⟩
      · rw [norm_smul, hξ_norm s, mul_one]
        have hsq : ‖c_phase s‖ ^ 2 = 1 := by
          have hc : ((Complex.normSq (c_phase s) : ℝ) : ℂ) = 1 := by
            rw [← Complex.mul_conj, mul_comm]; exact hc_unit s
          rw [← Complex.normSq_eq_norm_sq]
          exact_mod_cast hc
        nlinarith [norm_nonneg (c_phase s)]
      · ext a; change (ψ (Matrix.single i j 1) *ᵥ (c_phase s • (ξ s).ofLp)) a = _
        rw [mulVec_smul]
        rcases lt_trichotomy i j with hij | rfl | hji
        · rw [(hpq_pair i j hij).2.1 s]
          obtain ⟨hp0, hqc⟩ := hpair_T hij
          by_cases his : i = s
          · subst his
            have hcq : c_phase i * star (q_val i j) = c_phase j := by
              calc c_phase i * star (q_val i j)
                  = (q_val i j * c_phase j) * star (q_val i j) := by rw [hqc]
                _ = c_phase j * (star (q_val i j) * q_val i j) := by ring
                _ = c_phase j := by
                    rcases (hpq_pair i j hij).1 with ⟨hpij, _⟩ | ⟨_, hqij⟩
                    · simp [hp0] at hpij
                    · rw [hqij, mul_one]
            simp only [ne_of_lt hij, ↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
              ← hcq]
            ring
          · simp [his, Ne.symm his, hp0]
        · rw [hψ_diag i s]
          by_cases his : i = s
          · subst his; simp
          · simp [his]
        · rw [(hpq_pair j i hji).2.2 s]
          obtain ⟨hp0, hqc⟩ := hpair_T hji
          by_cases his : i = s
          · subst his
            simp only [↓reduceIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← hqc]
            ring
          · simp [his, Ne.symm his, hp0]
  exact ((hψ_iso.easyMatrixIsometry_euclidean_tfae).out 4 3).mp hex_units

/-- **Cheung–Li–Poon small-size rigidity theorem**: for $d \ge 2$ and $r \le 2d - 2$, every unital
Hermitian order isomorphism $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$
is an easy matrix isometry. -/
theorem IsHermitianOrderIso.isEasyMatrixIsometry_of_le_two_mul_sub_two {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : IsHermitianOrderIso φ) (hd : 2 ≤ d) (hr : r ≤ 2 * d - 2) :
    IsEasyMatrixIsometry φ := by
  obtain ⟨W, _, hall2⟩ := hφ.exists_unitary_all_rankOne_and_rankTwo hd hr
  let ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ :=
    { toFun := fun A ↦ φ (W.val * A * W.valᴴ)
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun c A ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, map_smul]; rfl }
  have hWW : W.val * W.valᴴ = 1 := mem_unitaryGroup_iff.mp W.property
  have hWW' : W.valᴴ * W.val = 1 := mem_unitaryGroup_iff'.mp W.property
  have hψ_iso : IsHermitianOrderIso ψ :=
    ⟨by change φ (W.val * 1 * W.valᴴ) = 1; rw [Matrix.mul_one, hWW, hφ.map_one],
     fun A ↦ by
       change φ (W.val * Aᴴ * W.valᴴ) = (φ (W.val * A * W.valᴴ))ᴴ
       rw [← hφ.map_conjTranspose]; simp [conjTranspose_mul, Matrix.mul_assoc],
     fun A _ ↦ by
       change A.PosSemidef ↔ (φ (W.val * A * W.valᴴ)).PosSemidef
       rw [← hφ.posSemidef_iff_of_all]
       refine ⟨fun h ↦ h.mul_mul_conjTranspose_same W.val, fun h ↦ ?_⟩
       have h' := h.mul_mul_conjTranspose_same W.valᴴ
       have heq : W.valᴴ * (W.val * A * W.valᴴ) * (W.valᴴ)ᴴ = A := by
         calc W.valᴴ * (W.val * A * W.valᴴ) * (W.valᴴ)ᴴ
             = (W.valᴴ * W.val) * A * (W.valᴴ * W.val) := by
               simp only [conjTranspose_conjTranspose, Matrix.mul_assoc]
           _ = A := by rw [hWW', Matrix.one_mul, Matrix.mul_one]
       rwa [heq] at h'⟩
  have hsingle_conj : ∀ i : Fin d,
      W.val * Matrix.single i i 1 * W.valᴴ = vecMulVec (W.val.col i) (star (W.val.col i)) :=
          fun i ↦ by
    ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [Matrix.mul_apply, Matrix.single, conjTranspose_apply, vecMulVec_apply]
    · intro x _ hxi; simp [Matrix.mul_apply, Matrix.single, Ne.symm hxi]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hψ2 : ∀ j k : Fin d, j < k →
      Module.finrank ℂ (eigenspaceOne (ψ (Matrix.single j j 1 + Matrix.single k k 1))) = 2 :=
    fun j k hjk ↦ by
      change Module.finrank ℂ (eigenspaceOne (φ _)) = 2
      rw [Matrix.mul_add, Matrix.add_mul, hsingle_conj, hsingle_conj]; exact hall2 j k hjk
  have hψ_easy := isEasyMatrixIsometry_of_finrank_two hψ_iso hd hψ2
  rw [hφ.isEasyMatrixIsometry_iff_exists_compression]
  obtain ⟨V, hV | hV⟩ := hψ_iso.isEasyMatrixIsometry_iff_exists_compression.mp hψ_easy
  · refine ⟨V * W.valᴴ, Or.inl fun B ↦ ?_⟩
    have hB : W.val * (W.valᴴ * B * W.val) * W.valᴴ = B := by
      calc W.val * (W.valᴴ * B * W.val) * W.valᴴ = (W.val * W.valᴴ) * B * (W.val * W.valᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = B := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
    have hstep := congrArg (fun M ↦ W.val * M * W.valᴴ) (hV (W.valᴴ * B * W.val))
    change W.val * (Vᴴ * φ (W.val * (W.valᴴ * B * W.val) * W.valᴴ) * V) * W.valᴴ =
      W.val * (W.valᴴ * B * W.val) * W.valᴴ at hstep
    rw [hB] at hstep
    calc (V * W.valᴴ)ᴴ * φ B * (V * W.valᴴ)
        = W.val * (Vᴴ * φ B * V) * W.valᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = B := hstep
  · refine ⟨V * W.valᵀ, Or.inr fun B ↦ ?_⟩
    let U : Matrix (Fin d) (Fin d) ℂ := W.val.map star
    have hUh : (W.valᵀ)ᴴ = U := by ext i j; simp [U, conjTranspose_apply, transpose_apply]
    have hUU : U * W.valᵀ = 1 := by
      have htr_one := congrArg Matrix.transpose hWW
      rw [Matrix.transpose_mul, Matrix.transpose_one,
        show (W.valᴴ)ᵀ = U by ext i j; simp [U, transpose_apply, conjTranspose_apply]] at htr_one
      exact htr_one
    have hB : W.val * (W.valᴴ * B * W.val) * W.valᴴ = B := by
      calc W.val * (W.valᴴ * B * W.val) * W.valᴴ = (W.val * W.valᴴ) * B * (W.val * W.valᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = B := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
    have htr : (W.valᴴ * B * W.val)ᵀ = W.valᵀ * Bᵀ * U := by
      ext i j; simp [U, Matrix.mul_apply, transpose_apply, conjTranspose_apply, mul_assoc, mul_comm]
    have hstep := congrArg (fun M ↦ U * M * W.valᵀ) (hV (W.valᴴ * B * W.val))
    change U * (Vᴴ * φ (W.val * (W.valᴴ * B * W.val) * W.valᴴ) * V) * W.valᵀ =
      U * (W.valᴴ * B * W.val)ᵀ * W.valᵀ at hstep
    rw [hB, htr] at hstep
    calc (V * W.valᵀ)ᴴ * φ B * (V * W.valᵀ)
        = U * (Vᴴ * φ B * V) * W.valᵀ := by
          simp only [conjTranspose_mul, hUh, Matrix.mul_assoc]
      _ = (U * W.valᵀ) * Bᵀ * (U * W.valᵀ) := by
          simpa only [Matrix.mul_assoc] using hstep
      _ = Bᵀ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

/-- For $d \ge 2$ and $r \le 2d - 2$, every unital `⋆`-preserving `ℂ`-linear map
$\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$ preserving the C⋆-spectral
norm on Hermitian matrices is an easy matrix isometry. -/
theorem isEasyMatrixIsometry_of_cstarNorm_eq_of_le_two_mul_sub_two {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (h1 : φ 1 = 1) (hstar : ∀ A, φ Aᴴ = (φ A)ᴴ)
    (hnorm : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      A.IsHermitian → ‖CStarMatrix.ofMatrix (φ A)‖ = ‖CStarMatrix.ofMatrix A‖)
    (hd : 2 ≤ d) (hr : r ≤ 2 * d - 2) :
    IsEasyMatrixIsometry φ :=
  ((isHermitianOrderIso_iff_cstarNorm_eq h1 hstar).mpr
    hnorm).isEasyMatrixIsometry_of_le_two_mul_sub_two hd hr

end SmallSizeRigidity

end Matrix
